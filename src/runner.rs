//! Dynamic runner on the flat bytecode IR (`src/bytecode.rs`).
//!
//! Safety here is enforced by the matcher itself (§2/§4): drop only fires
//! when the link is exactly {own(x), selfOf(s)} — an O(1) counter check on
//! the dense link. The pc stays a logical `(label_id, opidx)` pair (the
//! semantic unit guards and error messages refer to); the instruction arena
//! makes each op fetch a flat array index instead of a vector walk.
//!
//! - labels, vars, fields and paths are interned `u32` symbols (`src/sym.rs`)
//! - the comptime plan is re-keyed to interned ids once per run
//! - guards compile to a postfix atom pool, evaluated with a per-candidate
//!   cache (CSE within one guard)
//!
//! Error messages and `LB_TRACE` stay identical to the AST-level runner:
//! every block keeps its source `(label, opidx)` per instruction.
//!
//! Functions: `call fn` pushes a frame with a `(rule_name_id, opidx)` return
//! address; `ret` pops. Vars are frame-scoped (interned name per depth).
//! Labels are first-class values: `x = @foo; goto *x`.

use crate::ast::*;
use crate::bytecode::{self, ArgI, Atom, Bytecode, IndexI, Ins, RetValI};
use crate::compile::CompiledPlan;
use crate::heap::{self, Heap, Name, Port};
use crate::opt::ProgramIndex;
use crate::sym;
use std::collections::{HashMap, HashSet};

pub struct Runner {
    pub heap: Heap,
    /// Logical program counter: (interned label id, op index within the
    /// selected rule's effect).
    pub pc: (u32, usize),
    /// (frame_depth, interned var name) -> heap var id
    pub vars: HashMap<(usize, u32), u32>,
    pub steps: usize,
    /// (frame depth, label id, interned rule name) whose selection is pinned
    /// across its ops. Comptime analysis proved no guard input changes
    /// during the rule body.
    active: Option<(usize, u32, u32)>,
}

impl Runner {
    pub fn new(entry: &str) -> Self {
        Runner {
            heap: Heap::new(),
            pc: (sym::intern(entry), 0),
            vars: HashMap::new(),
            steps: 0,
            active: None,
        }
    }

    fn var_num(&mut self, sid: u32) -> u32 {
        let depth = self.heap.frames.len() - 1;
        if let Some(&n) = self.vars.get(&(depth, sid)) {
            return n;
        }
        let n = self.heap.fresh();
        self.vars.insert((depth, sid), n);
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
        let index = ProgramIndex::new(program);
        let plan = CompiledPlan::build(program);
        let bc = bytecode::lower(program);
        self.run_bc(&bc, &index, &plan, max_steps)
    }

    pub fn run_bc(
        &mut self,
        bc: &Bytecode,
        index: &ProgramIndex,
        plan: &CompiledPlan,
        max_steps: usize,
    ) -> Result<String, String> {
        let trace = std::env::var("LB_TRACE").is_ok();
        self.active = None; // re-established when a rule is selected at op #0

        // Re-keyed dispatch tables (interned label id -> data), built once.
        let fixed: HashMap<u32, usize> = plan
            .fixed_all()
            .iter()
            .map(|(l, &r)| (sym::intern(l), r))
            .collect();
        let live: HashMap<u32, Vec<usize>> = plan
            .live_all()
            .iter()
            .map(|(l, v)| (sym::intern(l), v.clone()))
            .collect();
        let dispatch: HashMap<u32, Vec<usize>> = plan
            .dispatch_all()
            .iter()
            .map(|(l, v)| (sym::intern(l), v.clone()))
            .collect();
        let pinned: HashSet<(u32, u32)> = plan
            .pinned_all()
            .iter()
            .map(|(l, r)| (sym::intern(l), sym::intern(r)))
            .collect();
        // (label id, block idx, op idx) -> replacement ins for statically
        // resolved indirect control flow.
        let repl: HashMap<(u32, usize, usize), Ins> = plan
            .repl_all()
            .iter()
            .filter_map(|((l, r, op), o)| {
                let &bi = bc.block_index.get(r)?;
                Some(((sym::intern(l), bi, *op), bytecode::lower_op_shim(o)))
            })
            .collect();

        loop {
            if self.steps >= max_steps {
                let (label, opidx) = self.pc;
                return Err(format!(
                    "step limit exceeded after {max_steps} steps at pc=({},{}) — possible non-termination",
                    sym::name(label),
                    opidx
                ));
            }
            self.steps += 1;
            let (label, opidx) = self.pc;
            let label_str = sym::name(label);
            if bc.end_labels.contains(&label) {
                return Ok(format!("halted at {label_str}"));
            }
            // block index of the rule selected at this label (or pinned)
            let depth = self.heap.frames.len() - 1;
            let pinned_bi = if opidx > 0 {
                match &self.active {
                    Some((d, l, r)) if *d == depth && *l == label => {
                        bc.block_index.get(&sym::name(*r)).copied()
                    }
                    _ => None,
                }
            } else {
                None
            };
            let bi: usize = if let Some(b) = pinned_bi {
                b
            } else if let Some(&ri) = fixed.get(&label) {
                ri
            } else {
                let candidates: &[usize] = live
                    .get(&label)
                    .map(Vec::as_slice)
                    .unwrap_or_else(|| bc.by_label.get(&label).map(Vec::as_slice).unwrap_or(&[]));
                if candidates.is_empty() {
                    let mut known: Vec<String> = Vec::new();
                    for b in &bc.blocks {
                        let n = sym::name(b.label);
                        if !known.contains(&n) {
                            known.push(n);
                        }
                    }
                    return Err(format!(
                        "no rule guards at({label_str}) — stuck at pc=({label_str},{opidx}); labels with rules: {}",
                        if known.is_empty() {
                            "(none)".to_string()
                        } else {
                            known.join(", ")
                        }
                    ));
                }
                if trace && self.steps < 6 {
                    eprintln!(
                        "pc=({label_str},{opidx}) candidates={:?} fixed={:?}",
                        candidates
                            .iter()
                            .map(|&i| (&bc.blocks[i].name, format!("{:?}", bc.blocks[i].guard)))
                            .collect::<Vec<_>>(),
                        fixed.get(&label)
                    );
                }
                // Firing order is precomputed at comptime. Evaluate guards in
                // that order, stopping at the first true one; shared atoms
                // within one guard are cached.
                let order: Vec<usize> = match dispatch.get(&label) {
                    Some(o) => o
                        .iter()
                        .copied()
                        .filter(|ri| candidates.contains(ri))
                        .collect(),
                    None => {
                        let mut v = candidates.to_vec();
                        v.sort_by_key(|&i| index.priority_of(&label_str, &bc.blocks[i].name));
                        v
                    }
                };
                let mut chosen = None;
                for ri in order {
                    let b = &bc.blocks[ri];
                    let mut cache: Vec<Option<bool>> = Vec::new();
                    if self.eval_guard_pool(index, &b.guard, b.guard.len() - 1, &mut cache, label) {
                        chosen = Some(ri);
                        break;
                    }
                }
                match chosen {
                    Some(c) => c,
                    None => {
                        if trace {
                            for &ci in candidates {
                                let b = &bc.blocks[ci];
                                let mut cache: Vec<Option<bool>> = Vec::new();
                                eprintln!(
                                    "  candidate {} guard={:?} eval={}",
                                    b.name,
                                    b.guard,
                                    self.eval_guard_pool(
                                        index,
                                        &b.guard,
                                        b.guard.len() - 1,
                                        &mut cache,
                                        label
                                    )
                                );
                            }
                        }
                        return Ok(format!(
                            "halted at {label_str} (no guard true among {} candidate rule(s))",
                            candidates.len()
                        ));
                    }
                }
            };
            let block = &bc.blocks[bi];
            let rule_name = block.name.clone();
            let rule_name_id = sym::intern(&rule_name);
            if opidx == 0 && pinned.contains(&(label, rule_name_id)) {
                self.active = Some((depth, label, rule_name_id));
            }
            if opidx >= block.code.len() {
                // rule exhausted: advance to the rule's final goto target, or halt
                if !block.code.is_empty()
                    && let Ins::Goto(t) = &bc.ins[block.code.end - 1]
                {
                    self.pc = (*t, 0);
                } else {
                    return Ok(format!("halted at {label_str} (rule end)"));
                }
                continue;
            }
            // A statically resolved `goto *x` / `call *x` runs as a direct op.
            let op: Ins = match repl.get(&(label, bi, opidx)) {
                Some(o) => o.clone(),
                None => bc.ins[block.code.start + opidx].clone(),
            };
            let op_dbg = bytecode::op_to_ast(&op);
            if trace {
                eprintln!("step {}: {} op#{opidx} {op_dbg:?}", self.steps, rule_name);
            }
            // execute one op; control-flow ops set the pc themselves.
            // Errors are annotated with the pc and op for traceability.
            let mut next_pc = (label, opidx + 1);
            if let Err(e) = self.exec_ins(&op, bc, index, rule_name_id, &mut next_pc) {
                return Err(format!(
                    "at pc=({label_str},{opidx}) in rule '{rule_name}' op {op_dbg:?}: {e}"
                ));
            }
            self.pc = next_pc;
        }
    }

    /// Evaluate a postfix guard pool (root = last element), caching atoms
    /// within this guard (shared sub-guards evaluate once).
    fn eval_guard_pool(
        &mut self,
        index: &ProgramIndex,
        pool: &[Atom],
        i: usize,
        cache: &mut Vec<Option<bool>>,
        label: u32,
    ) -> bool {
        if let Some(Some(v)) = cache.get(i) {
            return *v;
        }
        let v = match &pool[i] {
            Atom::At(l) => self.pc.0 == *l || label == *l,
            Atom::And(a, b) => {
                self.eval_guard_pool(index, pool, *a, cache, label)
                    && self.eval_guard_pool(index, pool, *b, cache, label)
            }
            Atom::Not(x) => !self.eval_guard_pool(index, pool, *x, cache, label),
            Atom::IsNull(p) => self.eval_isnull(index, *p),
            Atom::NotNull(p) => !self.eval_isnull(index, *p),
            Atom::Cmp(v, op, n) => {
                let vn = self.var_num(*v);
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
            Atom::Eq(v, val) => {
                let n = self.var_num(*v);
                self.heap.get_value(n) == Some(val)
            }
            Atom::Ne(v, val) => {
                let n = self.var_num(*v);
                self.heap.get_value(n) != Some(val)
            }
            Atom::IsCtor(v, c) => {
                let n = self.var_num(*v);
                match self.heap.tag_of_var(n) {
                    Some((_, variant)) => &variant == c,
                    None => false, // not an ADT object (or null) → test fails
                }
            }
        };
        if cache.len() <= i {
            cache.resize(i + 1, None);
        }
        cache[i] = Some(v);
        v
    }

    /// IsNull on an interned var-or-path id (dotted paths contain '.').
    fn eval_isnull(&mut self, index: &ProgramIndex, pid: u32) -> bool {
        let name = sym::name(pid);
        if name.contains('.') {
            let path_ids = heap::intern_path(&name);
            let head = self.var_num(path_ids[0]);
            match self.heap.obj_of_var(head) {
                None => true, // head var null → whole path null
                Some(mut obj_id) => {
                    // walk pointer fields; the last segment is the tested field
                    for seg in &path_ids[1..path_ids.len() - 1] {
                        match self.heap.follow_ptr_field_id(obj_id, *seg) {
                            Some(next) => obj_id = next,
                            None => return true, // intermediate null → null
                        }
                    }
                    let last = path_ids[path_ids.len() - 1];
                    let last_name = sym::name(last);
                    // a pointer field is null when no SelfOf sits on its link;
                    // a data field is null when no value was written
                    if self.field_is_ptr(index, obj_id, &last_name) {
                        !self.heap.field_ptr_nonnull(obj_id, &last_name)
                    } else {
                        self.heap
                            .read_field(obj_id, heap::intern_field(&last_name))
                            .is_none()
                    }
                }
            }
        } else {
            let n = self.var_num(pid);
            self.heap.link_of(&Port::Ref(n)).is_none()
                && self.heap.link_of(&Port::Own(n)).is_none()
                && self.heap.get_value(n).is_none()
        }
    }

    /// Push a frame, bind arguments into it (copying values, moving own
    /// handles, sharing refs) and jump to the function's unguarded body.
    #[allow(clippy::too_many_arguments)]
    fn do_call(
        &mut self,
        fname: &str,
        args: &[ArgI],
        dst: &Option<u32>,
        ret_label: u32,
        next_pc: &mut (u32, usize),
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
                ArgI::Var(v) => Some(self.var_num(*v)),
                ArgI::Lit(_) => None,
            })
            .collect();
        let params: Vec<(String, VarKind)> = decl
            .sig
            .params
            .iter()
            .map(|(n, k, _)| (n.clone(), *k))
            .collect();
        // return address: the calling rule's name id + the op index after
        // the call (the logical pc is keyed by rule name, as in the AST runner)
        self.heap
            .call(ret_label, next_pc.1, dst.map(sym::name), fname.to_string());
        for (i, (pname, kind)) in params.iter().enumerate() {
            let to = self.var_num(sym::intern(pname));
            match (&args[i], caller_ids[i]) {
                (ArgI::Lit(v), _) => {
                    if matches!(kind, VarKind::Own | VarKind::Ref) {
                        return Err(format!(
                            "call({fname}): parameter '{pname}' needs a handle variable, not a literal"
                        ));
                    }
                    self.heap.set_value(to, v.clone());
                }
                (ArgI::Var(v), Some(from)) => match kind {
                    VarKind::Own => self.heap.transfer_own(from, to)?,
                    VarKind::Ref => self
                        .heap
                        .borrow(to, from)
                        .map_err(|e| format!("call({fname}): argument '{}': {e}", sym::name(*v)))?,
                    VarKind::Const | VarKind::Label | VarKind::Fn => {
                        if let Some(v) = self.heap.get_value(from).cloned() {
                            self.heap.set_value(to, v);
                        }
                    }
                },
                (ArgI::Var(_), None) => unreachable!(),
            }
        }
        *next_pc = (sym::intern(&fn_label(fname)), 0);
        Ok(())
    }

    /// Return from a function frame, optionally binding a result in the caller.
    fn do_ret(
        &mut self,
        rv: &Option<RetValI>,
        index: &ProgramIndex,
        next_pc: &mut (u32, usize),
    ) -> Result<(), String> {
        let Some(frame) = self.heap.frames.last() else {
            *next_pc = (sym::intern("end"), 0);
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
                let sid = sym::intern(d);
                if let Some(&n) = self.vars.get(&(depth - 1, sid)) {
                    n
                } else {
                    let n = self.heap.fresh();
                    self.vars.insert((depth - 1, sid), n);
                    n
                }
            })
        } else {
            None
        };

        let mut value: Option<Value> = None;
        if let Some(rv) = rv {
            match rv {
                RetValI::Lit(v) => value = Some(v.clone()),
                RetValI::Var(v) => {
                    let vn = sym::name(*v);
                    let src = *self
                        .vars
                        .get(&(depth, *v))
                        .ok_or_else(|| format!("ret {vn}: no variable '{vn}' in this frame"))?;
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
                RetValI::Field(obj, path) => {
                    let sn = self.var_num(*obj);
                    let pname = sym::name(*path);
                    let oname = sym::name(*obj);
                    let v = self
                        .heap
                        .resolve_field(sn, &pname)
                        .cloned()
                        .ok_or_else(|| {
                            format!("ret {oname}.{pname}: field holds no value (null or pointer)")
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
            Some((l, i)) => *next_pc = (l, i),
            None => *next_pc = (sym::intern("end"), 0),
        }
        Ok(())
    }

    fn array_index(&mut self, idx: &IndexI) -> Result<i64, String> {
        match idx {
            IndexI::Lit(i) => Ok(*i),
            IndexI::Var(v) => {
                let n = self.var_num(*v);
                let vn = sym::name(*v);
                match self.heap.get_value(n) {
                    Some(Value::Int(i)) => Ok(*i),
                    Some(other) => Err(format!("array index '{vn}' holds {other:?}, not an int")),
                    None => Err(format!("array index '{vn}' has no value")),
                }
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn exec_ins(
        &mut self,
        op: &Ins,
        bc: &Bytecode,
        index: &ProgramIndex,
        rule_name_id: u32,
        next_pc: &mut (u32, usize),
    ) -> Result<(), String> {
        match op {
            Ins::Goto(l) => *next_pc = (*l, 0),
            Ins::GotoVar(x) => {
                let n = self.var_num(*x);
                let xn = sym::name(*x);
                match self.heap.get_value(n) {
                    Some(Value::Label(l)) => *next_pc = (sym::intern(l), 0),
                    Some(other) => {
                        return Err(format!(
                            "goto *{xn}: {xn} holds {other:?}, not a @label value"
                        ));
                    }
                    None => {
                        return Err(format!(
                            "goto *{xn}: {xn} has no value — assign it with '{xn} = @label' first"
                        ));
                    }
                }
            }
            Ins::Call { fn_id, args, dst } => {
                let fname = sym::name(*fn_id);
                self.do_call(&fname, args, dst, rule_name_id, next_pc, index)?
            }
            Ins::CallVar { var, args, dst } => {
                let n = self.var_num(*var);
                let vn = sym::name(*var);
                let fname = match self.heap.get_value(n) {
                    Some(Value::Fn(f)) => f.clone(),
                    Some(other) => {
                        return Err(format!(
                            "call *{vn}: {vn} holds {other:?} ({}), not a fn value — assign it with '{vn} = fn name' first",
                            other.sort_name()
                        ));
                    }
                    None => {
                        return Err(format!(
                            "call *{vn}: {vn} has no value — assign it with '{vn} = fn name' first"
                        ));
                    }
                };
                self.do_call(&fname, args, dst, rule_name_id, next_pc, index)?;
            }
            Ins::Ret(rv) => self.do_ret(rv, index, next_pc)?,
            Ins::Alloc2(v, fields) => {
                let n = self.var_num(*v);
                let fnames: Vec<String> = fields.iter().map(|&f| sym::name(f)).collect();
                self.heap.alloc(n, fnames);
            }
            Ins::AllocTyped(v, tname) => {
                let n = self.var_num(*v);
                let vn = sym::name(*v);
                if !index.has_type(tname) {
                    let known: Vec<&str> = bc.types.iter().map(|t| t.name.as_str()).collect();
                    return Err(format!(
                        "alloc({vn}, {tname}): unknown type '{tname}' — declared types: {}",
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
            Ins::AllocTypedCtor(v, ctor) => {
                let vn = sym::name(*v);
                let Some((adt, variant)) = index.ctor_of(ctor) else {
                    return Err(format!(
                        "alloc({vn}, {ctor}): '{ctor}' is not a declared type or ADT constructor"
                    ));
                };
                let n = self.var_num(*v);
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
            Ins::AllocArray(v, sort) => {
                let vn = sym::name(*v);
                let FieldSort::Array(elem, len) = sort else {
                    return Err(format!("alloc({vn}, {}): expected [sort; n]", sort.name()));
                };
                let n = self.var_num(*v);
                self.heap.alloc_array(n, (**elem).clone(), *len);
            }
            Ins::ArrayLen { dst, arr } => {
                let n = self.var_num(*arr);
                let an = sym::name(*arr);
                let len = self
                    .heap
                    .array_len(n)
                    .ok_or_else(|| format!("len({an}): {an} is not an array"))?;
                let d = self.var_num(*dst);
                self.heap.set_value(d, Value::Int(len as i64));
            }
            Ins::ArrayRead { dst, arr, idx } => {
                let i = self.array_index(idx)?;
                let n = self.var_num(*arr);
                let an = sym::name(*arr);
                // Pointer element: bind dst as a ref to the element's link.
                let obj = self.heap.obj_of_var(n).ok_or("array is null")?;
                if let Some(FieldSort::Ptr(_)) = self.array_elem_sort(obj) {
                    let d = self.var_num(*dst);
                    let key = heap::intern_field(&i.to_string());
                    self.heap
                        .borrow_field(d, obj, &sym::name(key))
                        .map_err(|e| format!("{an}[{i}]: {e}"))?;
                } else {
                    let v = self
                        .heap
                        .array_get(n, i)
                        .map_err(|e| format!("{an}[{i}]: {e}"))?
                        .cloned()
                        .ok_or_else(|| format!("{an}[{i}]: element has no value (unwritten)"))?;
                    let d = self.var_num(*dst);
                    self.heap.set_value(d, v);
                }
            }
            Ins::ArrayWrite { arr, idx, src } => {
                let i = self.array_index(idx)?;
                let n = self.var_num(*arr);
                let an = sym::name(*arr);
                let obj = self.heap.obj_of_var(n).ok_or("array is null")?;
                let sn = self.var_num(*src);
                let sname = sym::name(*src);
                if let Some(FieldSort::Ptr(pt)) = self.array_elem_sort(obj) {
                    if !self.heap.target_alive(sn, "own") {
                        return Err(format!("{an}[{i}] = {sname}: source is dangling"));
                    }
                    if let Some(o) = self.heap.obj_of_var(sn)
                        && let Some(t) = self.heap.objs.get(&o).and_then(|ob| ob.type_name.clone())
                        && !index.object_matches_ptr(&t, &pt)
                    {
                        return Err(format!(
                            "{an}[{i}] = {sname}: element expects @{pt}, but {sname} holds {t}"
                        ));
                    }
                    self.heap
                        .array_set_ptr(n, i, sn)
                        .map_err(|e| format!("{an}[{i}] = {sname}: {e}"))?;
                } else if let Some(v) = self.heap.get_value(sn).cloned() {
                    self.heap
                        .array_set(n, i, v)
                        .map_err(|e| format!("{an}[{i}] = {sname}: {e}"))?;
                }
            }
            Ins::ArrayWriteLit { arr, idx, val } => {
                let i = self.array_index(idx)?;
                let n = self.var_num(*arr);
                let an = sym::name(*arr);
                self.heap
                    .array_set(n, i, val.clone())
                    .map_err(|e| format!("{an}[{i}] = {val:?}: {e}"))?;
            }
            Ins::ArrayWriteNull { arr, idx } => {
                let i = self.array_index(idx)?;
                let n = self.var_num(*arr);
                let an = sym::name(*arr);
                self.heap
                    .array_clear_ptr(n, i)
                    .map_err(|e| format!("{an}[{i}] = null: {e}"))?;
            }
            Ins::Borrow(y, x) => {
                let xn = self.var_num(*x);
                let yn = self.var_num(*y);
                self.heap
                    .borrow(yn, xn)
                    .map_err(|e| format!("borrow({}, {}): {e}", sym::name(*y), sym::name(*x)))?;
            }
            Ins::Drop(x) => {
                let n = self.var_num(*x);
                // matcher-enforced: fails if refs exist or the port is null
                self.heap
                    .drop(n)
                    .map_err(|e| format!("drop({}): {e}", sym::name(*x)))?;
            }
            Ins::Read(dst, src, path) => {
                let sn = self.var_num(*src);
                let pname = sym::name(*path);
                let sname = sym::name(*src);
                let dname = sym::name(*dst);
                if self.heap.obj_of_var(sn).is_none() {
                    return Err(format!(
                        "read {dname} = {sname}.{pname}: {sname} is null or dangling — no live object (use-after-free blocked)"
                    ));
                }
                // pointer-field read: dst becomes a ref sharing the field's link
                let last_seg = pname.rsplit('.').next().unwrap_or(&pname).to_string();
                if let Some(obj_id) = self.heap.obj_of_var(sn)
                    && self.field_is_ptr(index, obj_id, &last_seg)
                {
                    let dn = self.var_num(*dst);
                    self.heap
                        .borrow_field(dn, obj_id, &last_seg)
                        .map_err(|e| format!("read {dname} = {sname}.{pname}: {e}"))?;
                    return Ok(());
                }
                match self.heap.resolve_field(sn, &pname).cloned() {
                    Some(v) => {
                        let dn = self.var_num(*dst);
                        self.heap.set_value(dn, v);
                    }
                    None => {
                        return Err(format!(
                            "read {dname} = {sname}.{pname}: no value in field '{pname}' (null or unwritten)"
                        ));
                    }
                }
            }
            Ins::Write(dst, path, src) => {
                let dn = self.var_num(*dst);
                let pname = sym::name(*path);
                let dname = sym::name(*dst);
                let sname = sym::name(*src);
                if !self.heap.target_alive(dn, "own") {
                    return Err(format!(
                        "write {dname}.{pname} = {sname}: {dname} is dangling — no live object (use-after-free blocked)"
                    ));
                }
                let obj_id = self.heap.obj_of_var(dn).ok_or_else(|| {
                    format!("write {dname}.{pname} = {sname}: no object behind {dname}")
                })?;
                // pointer field? (type says @T; the field is the last path
                // segment — f may be dotted)
                let last_seg = pname.rsplit('.').next().unwrap_or(&pname).to_string();
                if let Some(FieldSort::Ptr(pt)) = self.field_sort_of(index, obj_id, &last_seg) {
                    let sn = self.var_num(*src);
                    if !self.heap.target_alive(sn, "own") {
                        return Err(format!(
                            "write {dname}.{pname} = {sname}: {sname} is dangling — cannot link a dead object"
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
                            "write {dname}.{pname} = {sname}: field '{last_seg}' expects @{pt} (or a subtype) but {sname} holds an object of type {tname}"
                        ));
                    }
                    self.heap.set_ptr_field(obj_id, &last_seg, sn);
                } else {
                    let sn = self.var_num(*src);
                    if let Some(v) = self.heap.get_value(sn).cloned() {
                        // sort check at runtime
                        if let Some(decl) = self.field_sort_of(index, obj_id, &last_seg)
                            && !decl.matches_value(&v)
                        {
                            return Err(format!(
                                "write {dname}.{pname} = {v:?}: field '{last_seg}' has sort {}, value has sort {}",
                                decl.name(),
                                v.sort_name()
                            ));
                        }
                        self.heap
                            .write_field(obj_id, heap::intern_field(&last_seg), v);
                    }
                }
            }
            Ins::WriteLit(dst, path, val) => {
                let dn = self.var_num(*dst);
                let pname = sym::name(*path);
                let dname = sym::name(*dst);
                if !self.heap.target_alive(dn, "own") {
                    return Err(format!(
                        "write {dname}.{pname} = {val:?}: {dname} is dangling — no live object (use-after-free blocked)"
                    ));
                }
                let obj_id = self.heap.obj_of_var(dn).ok_or_else(|| {
                    format!("write {dname}.{pname} = {val:?}: no object behind {dname}")
                })?;
                let last_seg = pname.rsplit('.').next().unwrap_or(&pname).to_string();
                if let Some(sort @ FieldSort::Ptr(_)) = self.field_sort_of(index, obj_id, &last_seg)
                {
                    return Err(format!(
                        "write {dname}.{pname} = {val:?}: field '{last_seg}' is a pointer ({}), assign an object var or null",
                        sort.name()
                    ));
                }
                if let Some(decl) = self.field_sort_of(index, obj_id, &last_seg)
                    && !decl.matches_value(val)
                {
                    return Err(format!(
                        "write {dname}.{pname} = {val:?}: field '{last_seg}' has sort {}, value has sort {}",
                        decl.name(),
                        val.sort_name()
                    ));
                }
                self.heap
                    .write_field(obj_id, heap::intern_field(&last_seg), val.clone());
            }
            Ins::WriteNull(dst, path) => {
                let dn = self.var_num(*dst);
                let pname = sym::name(*path);
                let dname = sym::name(*dst);
                if !self.heap.target_alive(dn, "own") {
                    return Err(format!(
                        "write {dname}.{pname} = null: {dname} is dangling — no live object (use-after-free blocked)"
                    ));
                }
                let obj_id = self.heap.obj_of_var(dn).ok_or_else(|| {
                    format!("write {dname}.{pname} = null: no object behind {dname}")
                })?;
                let last_seg = pname.rsplit('.').next().unwrap_or(&pname).to_string();
                if !self.field_is_ptr(index, obj_id, &last_seg) {
                    return Err(format!(
                        "write {dname}.{pname} = null: field '{last_seg}' is a data field, not a pointer — null only applies to @T fields"
                    ));
                }
                self.heap.clear_ptr_field(obj_id, &last_seg);
            }
            Ins::Move(dst, src) => {
                let sn = self.var_num(*src);
                let dn = self.var_num(*dst);
                self.heap.rewire_own(sn, dn);
            }
            Ins::MoveField(dst, src, path) => {
                let sn = self.var_num(*src);
                let dn = self.var_num(*dst);
                let pname = sym::name(*path);
                let dname = sym::name(*dst);
                let sname = sym::name(*src);
                self.heap
                    .move_field(sn, &pname, dn)
                    .map_err(|e| format!("{dname} = move {sname}.{pname}: {e}"))?;
            }
            Ins::Set(v, val) => {
                let n = self.var_num(*v);
                self.heap.set_value(n, val.clone());
            }
            Ins::Add(v, val) => {
                let n = self.var_num(*v);
                let vn = sym::name(*v);
                let cur = self
                    .heap
                    .get_value(n)
                    .and_then(|x| x.as_num())
                    .unwrap_or(0.0);
                let add = val.as_num().ok_or_else(|| {
                    format!("add {vn} += {val:?}: rhs must be a number (int or float)")
                })?;
                let sum = cur + add;
                let new = if sum.fract() == 0.0 && sum.abs() < 9.0e15 {
                    Value::Int(sum as i64)
                } else {
                    Value::Float(sum)
                };
                self.heap.set_value(n, new);
            }
            Ins::AddVar(v, src) => {
                let n = self.var_num(*v);
                let sn = self.var_num(*src);
                let vn = sym::name(*v);
                let sname = sym::name(*src);
                let cur = self
                    .heap
                    .get_value(n)
                    .and_then(|x| x.as_num())
                    .unwrap_or(0.0);
                let add = self
                    .heap
                    .get_value(sn)
                    .and_then(|x| x.as_num())
                    .ok_or_else(|| {
                        format!("add {vn} += {sname}: {sname} holds no numeric value")
                    })?;
                let sum = cur + add;
                let new = if sum.fract() == 0.0 && sum.abs() < 9.0e15 {
                    Value::Int(sum as i64)
                } else {
                    Value::Float(sum)
                };
                self.heap.set_value(n, new);
            }
            Ins::AddFieldConst(v, src, path) => {
                let n = self.var_num(*v);
                let sn = self.var_num(*src);
                let pname = sym::name(*path);
                let vn = sym::name(*v);
                let sname = sym::name(*src);
                if self.heap.obj_of_var(sn).is_none() {
                    return Err(format!(
                        "add {vn} += {sname}.{pname}: {sname} is null or dangling — no live object to read '{pname}' from (use-after-free blocked)"
                    ));
                }
                let cur = self
                    .heap
                    .get_value(n)
                    .and_then(|x| x.as_num())
                    .unwrap_or(0.0);
                let add = match self.heap.resolve_field(sn, &pname).and_then(|x| x.as_num()) {
                    Some(x) => x,
                    None => {
                        return Err(format!(
                            "add {vn} += {sname}.{pname}: field '{pname}' of {sname} holds no numeric value (null or non-numeric)"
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
        }
        Ok(())
    }
}
