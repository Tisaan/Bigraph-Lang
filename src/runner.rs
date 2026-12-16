//! Dynamic runner: executes rules against the bigraph heap.
//! Safety here is enforced by the matcher itself (§4): drop only fires
//! when the link is exactly {own(x), selfOf(s)}.
//!
//! Functions: `call fn` pushes a frame with a return address; `ret` pops.
//! Vars are frame-scoped (name interned per frame depth).
//! Labels are first-class values: `x = @foo; goto *x`.

use crate::ast::*;
use crate::compile::CompiledPlan;
use crate::heap::{Heap, Name, Port};
use crate::opt::ProgramIndex;
use std::collections::HashMap;

pub struct Runner {
    pub heap: Heap,
    /// Program counter: (rule label, op index within the rule's effect).
    pub pc: (String, usize),
    /// (frame_depth, name) -> heap var id
    pub vars: HashMap<(usize, String), u32>,
    pub steps: usize,
    /// (frame depth, label, rule) whose selection is pinned across its ops.
    /// Comptime analysis proved no guard input changes during the rule body.
    active: Option<(usize, String, String)>,
}

impl Runner {
    pub fn new(entry: &str) -> Self {
        Runner {
            heap: Heap::new(),
            pc: (entry.to_string(), 0),
            vars: HashMap::new(),
            steps: 0,
            active: None,
        }
    }

    fn var_num(&mut self, name: &str) -> u32 {
        let depth = self.heap.frames.len() - 1;
        if let Some(&n) = self.vars.get(&(depth, name.to_string())) {
            return n;
        }
        let n = self.heap.fresh();
        self.vars.insert((depth, name.to_string()), n);
        n
    }

    /// Declared sort of field `f` of the object behind obj_id: ADT variant
    /// payload fields when the object is tagged, else the product type's
    /// effective fields (incl. inherited ones). Cached field lists.
    fn field_sort_of(&self, index: &ProgramIndex, obj_id: Name, f: &str) -> Option<FieldSort> {
        let obj = self.heap.objs.get(&obj_id)?;
        if let Some((adt, variant)) = &obj.tag {
            return index
                .variant_fields(adt, variant)
                .iter()
                .find(|(n, _)| n == f)
                .map(|(_, s)| s.clone());
        }
        let tname = obj.type_name.as_ref()?;
        index
            .effective_fields(tname)
            .iter()
            .find(|(n, _)| n == f)
            .map(|(_, s)| s.clone())
    }

    /// Element sort of an array object, from the heap (arrays have no type name).
    fn array_elem_sort(&self, obj_id: Name) -> Option<FieldSort> {
        self.heap
            .objs
            .get(&obj_id)?
            .array
            .as_ref()
            .map(|(elem, _)| elem.clone())
    }

    /// Is field `f` of obj_id a pointer field (declared `@T`)?
    fn field_is_ptr(&self, index: &ProgramIndex, obj_id: Name, f: &str) -> bool {
        matches!(
            self.field_sort_of(index, obj_id, f),
            Some(FieldSort::Ptr(_))
        )
    }

    pub fn run(&mut self, program: &Program, max_steps: usize) -> Result<String, String> {
        // Precompute rule/priority/type indexes and the comptime dispatch plan
        // once; every step reuses them.
        let index = ProgramIndex::new(program);
        let plan = CompiledPlan::build(program);
        let trace = std::env::var("LB_TRACE").is_ok();
        self.active = None; // re-established when a rule is selected at op #0
        loop {
            if self.steps >= max_steps {
                return Err(format!(
                    "step limit exceeded after {max_steps} steps at pc=({},{}) — possible non-termination",
                    self.pc.0, self.pc.1
                ));
            }
            self.steps += 1;
            let (label, opidx) = self.pc.clone();
            if label == "end" || label == "done" {
                return Ok(format!("halted at {label}"));
            }
            // Comptime dispatch plan: a label whose guard is decided at
            // compile time skips both guard evaluation and priority sorting.
            // Other labels use pruned candidates (if facts were known) or the
            // full index, then the ordinary dynamic matcher.
            let fixed = plan.fixed_rule(&label);
            let candidates: Vec<&Rule> = if let Some(ri) = fixed {
                vec![&program.rules[ri]]
            } else if let Some(live) = plan.live_rules(&label) {
                live.iter().map(|&i| &program.rules[i]).collect()
            } else {
                index
                    .candidates(&label)
                    .iter()
                    .map(|&i| &program.rules[i])
                    .collect()
            };
            if trace && self.steps < 6 {
                eprintln!(
                    "pc=({label},{opidx}) candidates={:?} fixed={:?}",
                    candidates
                        .iter()
                        .map(|r| (&r.name, format!("{:?}", r.guard)))
                        .collect::<Vec<_>>(),
                    fixed
                );
            }
            if candidates.is_empty() {
                let known: Vec<&str> = program
                    .rules
                    .iter()
                    .filter_map(|r| guard_at_label(&r.guard))
                    .collect();
                return Err(format!(
                    "no rule guards at({label}) — stuck at pc=({label},{opidx}); labels with rules: {}",
                    if known.is_empty() {
                        "(none)".to_string()
                    } else {
                        known.join(", ")
                    }
                ));
            }
            let depth = self.heap.frames.len() - 1;
            let pinned_name = if opidx > 0 {
                match &self.active {
                    Some((d, l, name)) if *d == depth && l == &label => Some(name.clone()),
                    _ => None,
                }
            } else {
                None
            };
            let pinned = pinned_name
                .as_deref()
                .and_then(|n| program.rules.iter().find(|r| r.name == n));
            let rule = if let Some(r) = pinned {
                r
            } else if let Some(ri) = fixed {
                &program.rules[ri]
            } else {
                // Firing order is precomputed at comptime. Evaluate guards in
                // that order, stopping at the first true one; cache shared
                // atoms so repeated sub-guards are evaluated only once.
                let mut cache: Vec<(Guard, bool)> = Vec::new();
                let mut chosen = None;
                if let Some(order) = plan.dispatch_order(&label) {
                    for &ri in order {
                        let r = &program.rules[ri];
                        if self.eval_guard_cached(&index, &r.guard, &mut cache) {
                            chosen = Some(r);
                            break;
                        }
                    }
                } else {
                    let mut ordered: Vec<&Rule> = candidates.clone();
                    ordered.sort_by_key(|r| index.priority_of(&label, &r.name));
                    for r in ordered {
                        if self.eval_guard_cached(&index, &r.guard, &mut cache) {
                            chosen = Some(r);
                            break;
                        }
                    }
                }
                match chosen {
                    Some(r) => r,
                    None => {
                        if trace {
                            for c in &candidates {
                                eprintln!(
                                    "  candidate {} guard={:?} eval={}",
                                    c.name,
                                    c.guard,
                                    self.eval_guard(&index, &c.guard)
                                );
                            }
                        }
                        return Ok(format!(
                            "halted at {label} (no guard true among {} candidate rule(s))",
                            candidates.len()
                        ));
                    }
                }
            };
            if opidx == 0 && plan.is_pinned(&label, &rule.name) {
                self.active = Some((depth, label.clone(), rule.name.clone()));
            }
            if opidx >= rule.effect.len() {
                // rule exhausted: advance to the rule's final goto target, or halt
                if let Some(Op::Goto(l)) = rule.effect.last() {
                    self.pc = (l.clone(), 0);
                } else {
                    return Ok(format!("halted at {label} (rule end)"));
                }
                continue;
            }
            // A statically resolved `goto *x` / `call *x` runs as a direct op.
            let op = plan
                .replacement_op(&label, &rule.name, opidx)
                .cloned()
                .unwrap_or_else(|| rule.effect[opidx].clone());
            if trace {
                eprintln!("step {}: {} op#{opidx} {op:?}", self.steps, rule.name);
            }
            // execute one op; ops that change control set pc themselves.
            // Errors are annotated with the pc and op for traceability.
            let mut next_pc = (label.clone(), opidx + 1);
            if let Err(e) = self.exec_op(&op, program, &index, rule, &mut next_pc) {
                return Err(format!(
                    "at pc=({label},{opidx}) in rule '{}' op {:?}: {e}",
                    rule.name, op
                ));
            }
            self.pc = next_pc;
        }
    }

    fn eval_guard(&mut self, index: &ProgramIndex, g: &Guard) -> bool {
        match g {
            Guard::At(l) => self.pc.0 == *l,
            Guard::And(a, b) => self.eval_guard(index, a) && self.eval_guard(index, b),
            Guard::IsNull(v) => {
                // v may be a plain var or a dotted field path "h.next.val".
                if v.contains('.') {
                    let parts: Vec<&str> = v.split('.').collect();
                    let on = self.var_num(parts[0]);
                    match self.heap.obj_of_var(on) {
                        None => true, // head var null → whole path null
                        Some(mut obj_id) => {
                            // walk pointer fields; the last segment is the tested field
                            for seg in &parts[1..parts.len() - 1] {
                                match self.heap.follow_ptr_field(obj_id, seg) {
                                    Some(next) => obj_id = next,
                                    None => return true, // intermediate null → null
                                }
                            }
                            let last = parts[parts.len() - 1];
                            // a pointer field is null when no SelfOf sits on its link;
                            // a data field is null when no value was written
                            if self.field_is_ptr(index, obj_id, last) {
                                !self.heap.field_ptr_nonnull(obj_id, last)
                            } else {
                                self.heap.read_field(obj_id, last).is_none()
                            }
                        }
                    }
                } else {
                    let n = self.var_num(v);
                    self.heap.link_of(&Port::Ref(n)).is_none()
                        && self.heap.link_of(&Port::Own(n)).is_none()
                        && self.heap.get_value(n).is_none()
                }
            }
            Guard::NotNull(v) => {
                if v.contains('.') {
                    !self.eval_guard(index, &Guard::IsNull(v.clone()))
                } else {
                    let n = self.var_num(v);
                    self.heap.link_of(&Port::Ref(n)).is_some()
                        || self.heap.link_of(&Port::Own(n)).is_some()
                        || self.heap.get_value(n).is_some()
                }
            }
            Guard::Cmp(v, op, n) => {
                let vn = self.var_num(v);
                let cur = self
                    .heap
                    .get_value(vn)
                    .and_then(|x| x.as_num())
                    .unwrap_or(0.0);
                let n = n.as_num().unwrap_or(0.0);
                match op {
                    CmpOp::Lt => cur < n,
                    CmpOp::Le => cur <= n,
                    CmpOp::Gt => cur > n,
                    CmpOp::Ge => cur >= n,
                }
            }
            Guard::Eq(v, val) => {
                let n = self.var_num(v);
                self.heap.get_value(n) == Some(val)
            }
            Guard::Ne(v, val) => !self.eval_guard(index, &Guard::Eq(v.clone(), val.clone())),
            Guard::IsCtor(v, c) => {
                let n = self.var_num(v);
                match self.heap.tag_of_var(n) {
                    Some((_, variant)) => &variant == c,
                    None => false, // not an ADT object (or null) → test fails
                }
            }
            Guard::Not(inner) => !self.eval_guard(index, inner),
        }
    }

    /// Guard evaluation with common atoms cached for one dispatch step.
    fn eval_guard_cached(
        &mut self,
        index: &ProgramIndex,
        g: &Guard,
        cache: &mut Vec<(Guard, bool)>,
    ) -> bool {
        match g {
            Guard::At(l) => self.pc.0 == *l,
            Guard::And(a, b) => {
                self.eval_guard_cached(index, a, cache) && self.eval_guard_cached(index, b, cache)
            }
            Guard::Not(inner) => !self.eval_guard_cached(index, inner, cache),
            atom => {
                if let Some((_, v)) = cache.iter().find(|(k, _)| k == atom) {
                    return *v;
                }
                let v = self.eval_guard(index, atom);
                cache.push((atom.clone(), v));
                v
            }
        }
    }

    /// Push a frame, bind arguments into it (copying values, moving own
    /// handles, sharing refs) and jump to the function's unguarded body.
    #[allow(clippy::too_many_arguments)]
    fn do_call(
        &mut self,
        fname: &str,
        args: &[Arg],
        dst: &Option<String>,
        rule: &Rule,
        next_pc: &mut (String, usize),
        index: &ProgramIndex,
    ) -> Result<(), String> {
        let decl = index.fn_decl(fname).ok_or_else(|| {
            let known: Vec<&str> = index.fn_names().collect();
            format!(
                "call: unknown fn '{fname}' — declared fns: {}",
                if known.is_empty() {
                    "(none)".to_string()
                } else {
                    known.join(", ")
                }
            )
        })?;
        if decl.sig.params.len() != args.len() {
            return Err(format!(
                "call({fname}): expects {} argument(s), got {}",
                decl.sig.params.len(),
                args.len()
            ));
        }
        // Caller var ids must be resolved before the frame push changes depth.
        let caller_ids: Vec<Option<u32>> = args
            .iter()
            .map(|a| match a {
                Arg::Var(v) => Some(self.var_num(v)),
                Arg::Lit(_) => None,
            })
            .collect();
        let params: Vec<(String, VarKind)> = decl
            .sig
            .params
            .iter()
            .map(|(n, k, _)| (n.clone(), *k))
            .collect();
        self.heap.call(
            format!("{}#{}", rule.name, next_pc.1),
            dst.clone(),
            fname.to_string(),
        );
        for (i, (pname, kind)) in params.iter().enumerate() {
            let to = self.var_num(pname);
            match (&args[i], caller_ids[i]) {
                (Arg::Lit(v), _) => {
                    if matches!(kind, VarKind::Own | VarKind::Ref) {
                        return Err(format!(
                            "call({fname}): parameter '{pname}' needs a handle variable, not a literal"
                        ));
                    }
                    self.heap.set_value(to, v.clone());
                }
                (Arg::Var(name), Some(from)) => match kind {
                    VarKind::Own => self.heap.transfer_own(from, to)?,
                    VarKind::Ref => self
                        .heap
                        .borrow(to, from)
                        .map_err(|e| format!("call({fname}): argument '{name}': {e}"))?,
                    VarKind::Const | VarKind::Label | VarKind::Fn => {
                        if let Some(v) = self.heap.get_value(from).cloned() {
                            self.heap.set_value(to, v);
                        }
                    }
                },
                (Arg::Var(_), None) => unreachable!(),
            }
        }
        *next_pc = (crate::ast::fn_label(fname), 0);
        Ok(())
    }

    /// Return from a function frame, optionally binding a result in the caller.
    fn do_ret(
        &mut self,
        rv: &Option<RetVal>,
        index: &ProgramIndex,
        next_pc: &mut (String, usize),
    ) -> Result<(), String> {
        let Some(frame) = self.heap.frames.last() else {
            *next_pc = ("end".to_string(), 0);
            return Ok(());
        };
        let fname = frame.fn_name.clone();
        let ret_dst = frame.ret_dst.clone();

        // Determine the returned kind/sort from the function signature.
        let kind = match fname.as_deref().and_then(|n| index.fn_decl(n)) {
            Some(decl) => decl.sig.ret.map(|(k, _)| k),
            None => None,
        };
        let has_value = rv.is_some();
        if has_value != kind.is_some() {
            return Err(format!(
                "ret in fn '{}': return value does not match the signature",
                fname.as_deref().unwrap_or("?")
            ));
        }

        let depth = self.heap.frames.len() - 1;
        // Resolve/bind the caller's destination var at caller depth (before pop).
        let dst_id = if depth >= 1 {
            ret_dst.as_ref().map(|d| {
                if let Some(&n) = self.vars.get(&(depth - 1, d.clone())) {
                    n
                } else {
                    let n = self.heap.fresh();
                    self.vars.insert((depth - 1, d.clone()), n);
                    n
                }
            })
        } else {
            None
        };

        let mut value: Option<Value> = None;
        if let Some(rv) = rv {
            match rv {
                RetVal::Lit(v) => value = Some(v.clone()),
                RetVal::Var(v) => {
                    let src = *self
                        .vars
                        .get(&(depth, v.clone()))
                        .ok_or_else(|| format!("ret {v}: no variable '{v}' in this frame"))?;
                    match kind {
                        Some(VarKind::Own) => {
                            let d = dst_id.ok_or_else(|| {
                                "returning an own handle requires `dst = call(...)`".to_string()
                            })?;
                            self.heap.transfer_own(src, d)?;
                        }
                        Some(VarKind::Ref) => {
                            return Err(
                                "cannot return a borrow from a function (it would dangle)".into()
                            );
                        }
                        _ => value = self.heap.get_value(src).cloned(),
                    }
                }
                RetVal::Field(obj, field) => {
                    let sn = self.var_num(obj);
                    let v = self.heap.resolve_field(sn, field).cloned().ok_or_else(|| {
                        format!("ret {obj}.{field}: field holds no value (null or pointer)")
                    })?;
                    value = Some(v);
                }
            }
        }

        let ret = self.heap.ret();
        if let (Some(v), Some(d)) = (value, dst_id) {
            self.heap.set_value(d, v);
        }
        match ret {
            Some(ret) => {
                let (l, i) = ret.split_once('#').ok_or_else(|| {
                    format!("internal: bad return address '{ret}' (expected 'label#opidx')")
                })?;
                let i: usize = i
                    .parse()
                    .map_err(|_| format!("internal: bad op index in return address '{ret}'"))?;
                *next_pc = (l.to_string(), i);
            }
            None => *next_pc = ("end".to_string(), 0),
        }
        Ok(())
    }

    fn array_index(&mut self, idx: &Index) -> Result<i64, String> {
        match idx {
            Index::Lit(i) => Ok(*i),
            Index::Var(v) => {
                let n = self.var_num(v);
                match self.heap.get_value(n) {
                    Some(Value::Int(i)) => Ok(*i),
                    Some(other) => Err(format!("array index '{v}' holds {other:?}, not an int")),
                    None => Err(format!("array index '{v}' has no value")),
                }
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn exec_op(
        &mut self,
        op: &Op,
        program: &Program,
        index: &ProgramIndex,
        rule: &Rule,
        next_pc: &mut (String, usize),
    ) -> Result<(), String> {
        match op {
            Op::Match { .. } => {
                return Err("internal: match sugar op reached the runner (desugar first)".into());
            }
            Op::Goto(l) => *next_pc = (l.clone(), 0),
            Op::GotoVar(x) => {
                let n = self.var_num(x);
                match self.heap.get_value(n) {
                    Some(Value::Label(l)) => *next_pc = (l.clone(), 0),
                    Some(other) => {
                        return Err(format!(
                            "goto *{x}: {x} holds {other:?}, not a @label value"
                        ));
                    }
                    None => {
                        return Err(format!(
                            "goto *{x}: {x} has no value — assign it with '{x} = @label' first"
                        ));
                    }
                }
            }
            Op::Call { name, args, dst } => self.do_call(name, args, dst, rule, next_pc, index)?,
            Op::CallVar { var, args, dst } => {
                let n = self.var_num(var);
                let fname = match self.heap.get_value(n) {
                    Some(Value::Fn(f)) => f.clone(),
                    Some(other) => {
                        return Err(format!(
                            "call *{var}: {var} holds {other:?} ({}), not a fn value — assign it with '{var} = fn name' first",
                            other.sort_name()
                        ));
                    }
                    None => {
                        return Err(format!(
                            "call *{var}: {var} has no value — assign it with '{var} = fn name' first"
                        ));
                    }
                };
                self.do_call(&fname, args, dst, rule, next_pc, index)?;
            }
            Op::Ret(rv) => self.do_ret(rv, index, next_pc)?,
            Op::Alloc2(v, fields) => {
                let n = self.var_num(v);
                self.heap.alloc(n, fields.clone());
            }
            Op::AllocTyped(v, tname) => {
                let n = self.var_num(v);
                if !index.has_type(tname) {
                    let known: Vec<&str> = program.types.iter().map(|t| t.name.as_str()).collect();
                    return Err(format!(
                        "alloc({v}, {tname}): unknown type '{tname}' — declared types: {}",
                        if known.is_empty() {
                            "(none — add 'type {tname} = {{ … }}')".to_string()
                        } else {
                            known.join(", ")
                        }
                    ));
                }
                // Effective fields (inherited + own), from the cached index.
                let fields: Vec<String> = index
                    .effective_fields(tname)
                    .iter()
                    .map(|(f, _)| f.clone())
                    .collect();
                self.heap.alloc_typed(n, fields, Some(tname.clone()));
            }
            Op::AllocTypedCtor(v, ctor) => {
                let Some((adt, variant)) = index.ctor_of(ctor) else {
                    return Err(format!(
                        "alloc({v}, {ctor}): '{ctor}' is not a declared type or ADT constructor"
                    ));
                };
                let n = self.var_num(v);
                let fields: Vec<String> = index
                    .variant_fields(adt, variant)
                    .iter()
                    .map(|(f, _)| f.clone())
                    .collect();
                self.heap.alloc_tagged(
                    n,
                    fields,
                    Some(variant.to_string()),
                    Some((adt.to_string(), variant.to_string())),
                );
            }
            Op::AllocArray(v, sort) => {
                let FieldSort::Array(elem, len) = sort else {
                    return Err(format!("alloc({v}, {}): expected [sort; n]", sort.name()));
                };
                let n = self.var_num(v);
                self.heap.alloc_array(n, (**elem).clone(), *len);
            }
            Op::ArrayLen { dst, arr } => {
                let n = self.var_num(arr);
                let len = self
                    .heap
                    .array_len(n)
                    .ok_or_else(|| format!("len({arr}): {arr} is not an array"))?;
                let d = self.var_num(dst);
                self.heap.set_value(d, Value::Int(len as i64));
            }
            Op::ArrayRead { dst, arr, idx } => {
                let i = self.array_index(idx)?;
                let n = self.var_num(arr);
                // Pointer element: bind dst as a ref to the element's link.
                let obj = self.heap.obj_of_var(n).ok_or("array is null")?;
                if let Some(FieldSort::Ptr(_)) = self.array_elem_sort(obj) {
                    let d = self.var_num(dst);
                    self.heap
                        .borrow_field(d, obj, &i.to_string())
                        .map_err(|e| format!("{arr}[{i}]: {e}"))?;
                } else {
                    let v = self
                        .heap
                        .array_get(n, i)
                        .map_err(|e| format!("{arr}[{i}]: {e}"))?
                        .cloned()
                        .ok_or_else(|| format!("{arr}[{i}]: element has no value (unwritten)"))?;
                    let d = self.var_num(dst);
                    self.heap.set_value(d, v);
                }
            }
            Op::ArrayWrite { arr, idx, src } => {
                let i = self.array_index(idx)?;
                let n = self.var_num(arr);
                let obj = self.heap.obj_of_var(n).ok_or("array is null")?;
                let sn = self.var_num(src);
                if let Some(FieldSort::Ptr(pt)) = self.array_elem_sort(obj) {
                    if !self.heap.target_alive(sn, "own") {
                        return Err(format!("{arr}[{i}] = {src}: source is dangling"));
                    }
                    if let Some(o) = self.heap.obj_of_var(sn)
                        && let Some(t) = self.heap.objs.get(&o).and_then(|ob| ob.type_name.clone())
                        && !index.object_matches_ptr(&t, &pt)
                    {
                        return Err(format!(
                            "{arr}[{i}] = {src}: element expects @{pt}, but {src} holds {t}"
                        ));
                    }
                    self.heap
                        .array_set_ptr(n, i, sn)
                        .map_err(|e| format!("{arr}[{i}] = {src}: {e}"))?;
                } else if let Some(v) = self.heap.get_value(sn).cloned() {
                    self.heap
                        .array_set(n, i, v)
                        .map_err(|e| format!("{arr}[{i}] = {src}: {e}"))?;
                }
            }
            Op::ArrayWriteLit { arr, idx, val } => {
                let i = self.array_index(idx)?;
                let n = self.var_num(arr);
                self.heap
                    .array_set(n, i, val.clone())
                    .map_err(|e| format!("{arr}[{i}] = {val:?}: {e}"))?;
            }
            Op::ArrayWriteNull { arr, idx } => {
                let i = self.array_index(idx)?;
                let n = self.var_num(arr);
                self.heap
                    .array_clear_ptr(n, i)
                    .map_err(|e| format!("{arr}[{i}] = null: {e}"))?;
            }
            Op::Borrow(y, x) => {
                let xn = self.var_num(x);
                let yn = self.var_num(y);
                self.heap
                    .borrow(yn, xn)
                    .map_err(|e| format!("borrow({y}, {x}): {e}"))?;
            }
            Op::Drop(x) => {
                let n = self.var_num(x);
                // matcher-enforced: fails if refs exist or the port is null
                self.heap.drop(n).map_err(|e| format!("drop({x}): {e}"))?;
            }
            Op::Read(dst, src, f) => {
                let sn = self.var_num(src);
                if self.heap.obj_of_var(sn).is_none() {
                    return Err(format!(
                        "read {dst} = {src}.{f}: {src} is null or dangling — no live object (use-after-free blocked)"
                    ));
                }
                // pointer-field read: dst becomes a ref sharing the field's link
                let last_seg = f.rsplit('.').next().unwrap_or(f);
                if let Some(obj_id) = self.heap.obj_of_var(sn)
                    && self.field_is_ptr(index, obj_id, last_seg)
                {
                    let dn = self.var_num(dst);
                    self.heap
                        .borrow_field(dn, obj_id, last_seg)
                        .map_err(|e| format!("read {dst} = {src}.{f}: {e}"))?;
                    return Ok(());
                }
                match self.heap.resolve_field(sn, f).cloned() {
                    Some(v) => {
                        let dn = self.var_num(dst);
                        self.heap.set_value(dn, v);
                    }
                    None => {
                        return Err(format!(
                            "read {dst} = {src}.{f}: no value in field '{f}' (null or unwritten)"
                        ));
                    }
                }
            }
            Op::Write(dst, f, src) => {
                let dn = self.var_num(dst);
                if !self.heap.target_alive(dn, "own") {
                    return Err(format!(
                        "write {dst}.{f} = {src}: {dst} is dangling — no live object (use-after-free blocked)"
                    ));
                }
                let obj_id = self
                    .heap
                    .obj_of_var(dn)
                    .ok_or_else(|| format!("write {dst}.{f} = {src}: no object behind {dst}"))?;
                // pointer field? (type says @T and the field is the last path
                // segment — paths are single-segment here, f may be dotted)
                let last_seg = f.rsplit('.').next().unwrap_or(f);
                if let Some(FieldSort::Ptr(pt)) = self.field_sort_of(index, obj_id, last_seg) {
                    let sn = self.var_num(src);
                    if !self.heap.target_alive(sn, "own") {
                        return Err(format!(
                            "write {dst}.{f} = {src}: {src} is dangling — cannot link a dead object"
                        ));
                    }
                    // runtime subtype check: pointee's type must be <: @pt
                    let src_type = self
                        .heap
                        .obj_of_var(sn)
                        .and_then(|o| self.heap.objs.get(&o).and_then(|ob| ob.type_name.clone()));
                    if let Some(tname) = src_type
                        && !index.object_matches_ptr(&tname, &pt)
                    {
                        return Err(format!(
                            "write {dst}.{f} = {src}: field '{last_seg}' expects @{pt} (or a subtype) but {src} holds an object of type {tname}"
                        ));
                    }
                    self.heap.set_ptr_field(obj_id, last_seg, sn);
                } else {
                    let sn = self.var_num(src);
                    if let Some(v) = self.heap.get_value(sn).cloned() {
                        // sort check at runtime
                        if let Some(decl) = self.field_sort_of(index, obj_id, last_seg)
                            && !decl.matches_value(&v)
                        {
                            return Err(format!(
                                "write {dst}.{f} = {v:?}: field '{last_seg}' has sort {}, value has sort {}",
                                decl.name(),
                                v.sort_name()
                            ));
                        }
                        self.heap.write_field(obj_id, last_seg, v);
                    }
                }
            }
            Op::WriteLit(dst, f, val) => {
                let dn = self.var_num(dst);
                if !self.heap.target_alive(dn, "own") {
                    return Err(format!(
                        "write {dst}.{f} = {val:?}: {dst} is dangling — no live object (use-after-free blocked)"
                    ));
                }
                let obj_id = self
                    .heap
                    .obj_of_var(dn)
                    .ok_or_else(|| format!("write {dst}.{f} = {val:?}: no object behind {dst}"))?;
                let last_seg = f.rsplit('.').next().unwrap_or(f);
                if let Some(sort @ FieldSort::Ptr(_)) = self.field_sort_of(index, obj_id, last_seg)
                {
                    return Err(format!(
                        "write {dst}.{f} = {val:?}: field '{last_seg}' is a pointer ({}), assign an object var or null",
                        sort.name()
                    ));
                }
                if let Some(decl) = self.field_sort_of(index, obj_id, last_seg)
                    && !decl.matches_value(val)
                {
                    return Err(format!(
                        "write {dst}.{f} = {val:?}: field '{last_seg}' has sort {}, value has sort {}",
                        decl.name(),
                        val.sort_name()
                    ));
                }
                self.heap.write_field(obj_id, last_seg, val.clone());
            }
            Op::WriteNull(dst, f) => {
                let dn = self.var_num(dst);
                if !self.heap.target_alive(dn, "own") {
                    return Err(format!(
                        "write {dst}.{f} = null: {dst} is dangling — no live object (use-after-free blocked)"
                    ));
                }
                let obj_id = self
                    .heap
                    .obj_of_var(dn)
                    .ok_or_else(|| format!("write {dst}.{f} = null: no object behind {dst}"))?;
                let last_seg = f.rsplit('.').next().unwrap_or(f);
                if !self.field_is_ptr(index, obj_id, last_seg) {
                    return Err(format!(
                        "write {dst}.{f} = null: field '{last_seg}' is a data field, not a pointer — null only applies to @T fields"
                    ));
                }
                self.heap.clear_ptr_field(obj_id, last_seg);
            }
            Op::Move(dst, src) => {
                let sn = self.var_num(src);
                let dn = self.var_num(dst);
                self.heap.rewire_own(sn, dn);
            }
            Op::MoveField(dst, src, path) => {
                let sn = self.var_num(src);
                let dn = self.var_num(dst);
                self.heap
                    .move_field(sn, path, dn)
                    .map_err(|e| format!("{dst} = move {src}.{path}: {e}"))?;
            }
            Op::Set(v, val) => {
                let n = self.var_num(v);
                self.heap.set_value(n, val.clone());
            }
            Op::Add(v, val) => {
                let n = self.var_num(v);
                let cur = self
                    .heap
                    .get_value(n)
                    .and_then(|x| x.as_num())
                    .unwrap_or(0.0);
                let add = val.as_num().ok_or_else(|| {
                    format!("add {v} += {val:?}: rhs must be a number (int or float)")
                })?;
                let sum = cur + add;
                let new = if sum.fract() == 0.0 && sum.abs() < 9.0e15 {
                    Value::Int(sum as i64)
                } else {
                    Value::Float(sum)
                };
                self.heap.set_value(n, new);
            }
            Op::AddVar(v, src) => {
                let n = self.var_num(v);
                let sn = self.var_num(src);
                let cur = self
                    .heap
                    .get_value(n)
                    .and_then(|x| x.as_num())
                    .unwrap_or(0.0);
                let add = self
                    .heap
                    .get_value(sn)
                    .and_then(|x| x.as_num())
                    .ok_or_else(|| format!("add {v} += {src}: {src} holds no numeric value"))?;
                let sum = cur + add;
                let new = if sum.fract() == 0.0 && sum.abs() < 9.0e15 {
                    Value::Int(sum as i64)
                } else {
                    Value::Float(sum)
                };
                self.heap.set_value(n, new);
            }
            Op::AddFieldConst(v, src, f) => {
                let n = self.var_num(v);
                let sn = self.var_num(src);
                if self.heap.obj_of_var(sn).is_none() {
                    return Err(format!(
                        "add {v} += {src}.{f}: {src} is null or dangling — no live object to read '{f}' from (use-after-free blocked)"
                    ));
                }
                let cur = self
                    .heap
                    .get_value(n)
                    .and_then(|x| x.as_num())
                    .unwrap_or(0.0);
                let add = match self.heap.resolve_field(sn, f).and_then(|x| x.as_num()) {
                    Some(x) => x,
                    None => {
                        return Err(format!(
                            "add {v} += {src}.{f}: field '{f}' of {src} holds no numeric value (null or non-numeric)"
                        ));
                    }
                };
                let sum = cur + add;
                let new = if sum.fract() == 0.0 && sum.abs() < 9.0e15 {
                    Value::Int(sum as i64)
                } else {
                    Value::Float(sum)
                };
                self.heap.set_value(n, new);
            }
            // sugar ops never reach the runner — desugar first
            Op::If { .. } | Op::While { .. } => {
                return Err(
                    "internal: if/while sugar op reached the runner (desugar first)".into(),
                );
            }
        }
        Ok(())
    }
}

/// Extract the at(label) string, if any.
fn guard_at_label(g: &Guard) -> Option<&str> {
    match g {
        Guard::At(l) => Some(l),
        Guard::And(a, _) => guard_at_label(a),
        _ => None,
    }
}
