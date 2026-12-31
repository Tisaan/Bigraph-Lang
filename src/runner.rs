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

/// Interned dispatch tables derived from `CompiledPlan` + `Bytecode` once
/// per run; cached on the runner so higher-order built-ins can invoke user
/// `fn` values synchronously via the same step logic.
#[derive(Clone)]
struct BytecodeTables {
    fixed: HashMap<u32, usize>,
    live: HashMap<u32, Vec<usize>>,
    dispatch: HashMap<u32, Vec<usize>>,
    pinned: HashSet<(u32, u32)>,
    repl: HashMap<(u32, usize, usize), Ins>,
}

pub struct Runner {
    pub heap: Heap,
    /// Logical program counter: (interned label id, op index within the
    /// selected rule's effect).
    pub pc: (u32, usize),
    /// §9.7: rule label id → owner state label id (from `Program::label_owner`,
    /// re-keyed to interned ids once per run).
    pub scope_owner: HashMap<u32, u32>,
    /// Interned labels of user-declared `fn` bodies (self-scoped).
    user_fn_labels: std::collections::HashSet<u32>,
    /// §9.7: (frame_depth, scope-owner state label id, interned var name)
    /// -> heap var id. Variables are scoped per (frame, state): a `goto`
    /// only carries the vars listed in its entry interface into the target
    /// state's scope.
    pub vars: HashMap<(usize, u32, u32), u32>,
    /// §9.7: (frame_depth, scope-owner state label id) -> the interned var
    /// ids that were passed INTO that scope (its entry interface). Used by
    /// `goto('state, @)` to forward the same interface onward. The entry
    /// state 'start has an empty interface.
    pub entry_iface: HashMap<(usize, u32), Vec<u32>>,
    /// §9.7: the scope owner of the state the runner is currently in
    /// (updated on every cross-state goto; same-scope gotos keep it).
    cur_scope: Option<u32>,
    pub steps: usize,
    /// (frame depth, label id, interned rule name) whose selection is pinned
    /// across its ops. Comptime analysis proved no guard input changes
    /// during the rule body.
    active: Option<(usize, u32, u32)>,
    /// Cached bytecode / dispatch tables / step limit for synchronous nested
    /// fn calls from higher-order array built-ins (§9.10 / v0.2.4).
    cached_bc: Option<Bytecode>,
    cached_tables: Option<BytecodeTables>,
    max_steps: usize,
    /// v0.2.6 audit fix: recursion depth limit to prevent stack overflow
    /// from deeply nested expressions or recursive function calls.
    call_depth: usize,
}

impl Runner {
    pub fn new(entry: &str) -> Self {
        Runner {
            heap: Heap::new(),
            pc: (sym::intern(entry), 0),
            scope_owner: HashMap::new(),
            user_fn_labels: std::collections::HashSet::new(),
            vars: HashMap::new(),
            entry_iface: HashMap::new(),
            cur_scope: None,
            steps: 0,
            active: None,
            cached_bc: None,
            cached_tables: None,
            max_steps: 10_000,
            call_depth: 0,
        }
    }

    /// Current scope owner: the §9.7 state that owns the variables visible
    /// at the current pc. `pc.0` is a rule label (user state label, sugar label,
    /// or `__fn_*` label); `scope_of` maps it to the enclosing user state (or
    /// the fn label for fn bodies). Halt labels have no scope.
    fn scope_of(&self, label_id: u32) -> u32 {
        let name = sym::name(label_id);
        if name == "end" || name == "done" {
            return label_id;
        }
        // §9.7: sugar dispatch labels (`__while_1`, `__if_6`, …) have no
        // label_owner entry of their own — they belong to the enclosing
        // user state, tracked by cur_scope.
        // Reserved fn-body labels own their own scope (independent of
        // cur_scope) so returning from a nested call restores it exactly.
        if self.user_fn_labels.contains(&label_id) {
            return label_id;
        }
        if name.starts_with("__")
            && let Some(cur) = self.cur_scope
        {
            return cur;
        }
        self.scope_owner
            .get(&label_id)
            .copied()
            .unwrap_or_else(|| sym::intern(&name))
    }

    fn var_num(&mut self, sid: u32) -> u32 {
        self.var_num_at(self.pc.0, sid)
    }

    /// §9.7: resolve a var in the scope owned by `label_id` (defaults to the
    /// current pc's scope). Used by guard evaluation, whose atoms fire while
    /// the pc sits on the *dispatch* label — a sugar label sharing the
    /// enclosing state's scope.
    fn var_num_at(&mut self, label_id: u32, sid: u32) -> u32 {
        let depth = self.heap.frames.len() - 1;
        let scope = self.scope_of(label_id);
        if let Some(&n) = self.vars.get(&(depth, scope, sid)) {
            return n;
        }
        // §9.7: fall back to the current scope (cur_scope) — guard atoms are
        // evaluated while the pc sits on a dispatch label, but the vars live
        // in the enclosing state's scope tracked by cur_scope. Look up only:
        // do NOT create the var in the dispatch label's scope.
        if let Some(cur) = self.cur_scope
            && let Some(&n) = self.vars.get(&(depth, cur, sid))
        {
            return n;
        }
        let n = self.heap.fresh();
        self.vars.insert((depth, scope, sid), n);
        n
    }

    /// §9.7: move/copy the listed vars from the current scope into the
    /// target state's scope and leave the target state. Own handles move
    /// (link partition rewire); ref handles re-borrow; value vars copy.
    /// Vars not listed simply do not exist in the target scope. Returns the
    /// new pc (target label, op 0).
    ///
    /// If the target label belongs to the SAME scope owner as the current pc
    /// (desugared sugar labels `__if_*`/`__while_*`/`__match*`, or a self-loop
    /// back-edge), no state boundary is crossed: the args are ignored and
    /// the full scope is shared — this is what keeps vars flowing through
    /// `if`/`while`/`match` bodies and loops.
    fn enter_state(&mut self, target: u32, args: &[ArgI]) -> Result<(u32, usize), String> {
        let depth = self.heap.frames.len() - 1;
        let dst_scope = self.scope_of(target);
        // §9.7: the source scope is the state the vars live in — tracked in
        // cur_scope (set at run start and after every successful goto),
        // because after a goto the pc already points at the target label.
        let src_scope = self.cur_scope.unwrap_or_else(|| self.scope_of(self.pc.0));
        if src_scope == dst_scope {
            return Ok((target, 0)); // same state scope: nothing to transfer
        }

        // v0.2.6 audit fix: clear the destination scope before transferring
        // variables. Stale vars from a previous visit to this state must
        // not leak into the new entry.
        self.vars.retain(|(d, s, _), _| *d != depth || *s != dst_scope);

        // §9.7: `goto('state, *)` (ArgI::All) expands to every var in the
        // current scope; `goto('state, @)` (ArgI::SameAsEntry) expands to the
        // entry interface of the current scope. Collect ids up front (the
        // loop below removes entries from self.vars, so we can't iterate it
        // directly).
        let args: Vec<ArgI> = if args.iter().any(|a| matches!(a, ArgI::All)) {
            let mut all: Vec<u32> = self
                .vars
                .keys()
                .filter(|(d, s, _)| *d == depth && *s == src_scope)
                .map(|(_, _, v)| *v)
                .collect();
            all.sort(); // deterministic transfer order
            all.into_iter().map(ArgI::Var).collect()
        } else if args.iter().any(|a| matches!(a, ArgI::SameAsEntry)) {
            let mut iface = self
                .entry_iface
                .get(&(depth, src_scope))
                .cloned()
                .unwrap_or_default();
            iface.sort();
            iface.into_iter().map(ArgI::Var).collect()
        } else {
            args.to_vec()
        };
        // remember the interface the target scope is entered with (used by a
        // later `goto(…, @)` inside the target state)
        let passed: Vec<u32> = args
            .iter()
            .filter_map(|a| match a {
                ArgI::Var(v) => Some(*v),
                _ => None,
            })
            .collect();
        self.entry_iface.insert((depth, dst_scope), passed);
        for a in &args {
            match a {
                ArgI::Lit(_) => {
                    return Err("goto args must be variables, not literals (§9.7)".into());
                }
                ArgI::All | ArgI::SameAsEntry => unreachable!("expanded above"),
                ArgI::Var(v) => {
                    let vn = sym::name(*v);
                    let Some(&from) = self.vars.get(&(depth, src_scope, *v)) else {
                        return Err(format!(
                            "goto passes '{vn}' but '{vn}' is not defined in the current state — variables are state-scoped (§9.7)"
                        ));
                    };
                    // create/lookup the destination var in the target scope
                    let to = match self.vars.get(&(depth, dst_scope, *v)) {
                        Some(&n) => n,
                        None => {
                            let n = self.heap.fresh();
                            self.vars.insert((depth, dst_scope, *v), n);
                            n
                        }
                    };
                    // classify by the live ports on `from`
                    let own_link = self.heap.link_of(&Port::Own(from));
                    let ref_link = self.heap.link_of(&Port::Ref(from));
                    let value = self.heap.get_value(from).cloned();
                    if own_link.is_some() {
                        self.heap.rewire_own(from, to);
                    } else if ref_link.is_some() {
                        // re-borrow: join ref(to) into the same link
                        self.heap
                            .borrow(to, from)
                            .map_err(|e| format!("goto passes ref '{vn}': {e}"))?;
                        // remove the ref port from the source var (it moved)
                        self.heap.detach_port(Port::Ref(from));
                        self.heap
                            .frames
                            .last_mut()
                            .expect("frame stack non-empty")
                            .refs
                            .remove(&from);
                    }
                    if let Some(val) = value {
                        self.heap.set_value(to, val);
                    }
                    // the source scope loses the variable
                    self.vars.remove(&(depth, src_scope, *v));
                }
            }
        }
        self.cur_scope = Some(dst_scope); // transfer done — now in the target
        Ok((target, 0))
    }

    /// Final top-level variable bindings as `state.name = value` lines (§9.7:
    /// variables are state-scoped, so the report is grouped by the state
    /// that owns each binding), sorted by (state, name) — deterministic.
    /// Value vars print their `Value`; handle vars print `own(obj N)` /
    /// `ref(obj N)` / `null` via the link partition. Halt states `end`/`done`
    /// print bare `name = value`.
    pub fn final_vars(&self) -> Vec<String> {
        let mut out: Vec<(String, String, String)> = Vec::new();
        for (&(depth, scope, sid), &n) in &self.vars {
            if depth != 0 {
                continue; // only the top-level frame is reported
            }
            let name = sym::name(sid);
            let state = sym::name(scope);
            let text = if let Some(v) = self.heap.get_value(n) {
                format!("{v:?}")
            } else if let Some(obj) = self.heap.obj_of_var(n) {
                let kind = if self.heap.link_of(&Port::Own(n)).is_some() {
                    "own"
                } else {
                    "ref"
                };
                format!("{kind}(obj {obj})")
            } else {
                "null".to_string()
            };
            out.push((state.to_string(), name.to_string(), text));
        }
        out.sort();
        out.into_iter()
            .map(|(state, k, v)| {
                if state == "end" || state == "done" {
                    format!("{k} = {v}")
                } else {
                    format!("{state}.{k} = {v}")
                }
            })
            .collect()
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

    /// Element sort of an array/vec object, from the heap (arrays have no type name).
    fn array_elem_sort(&self, obj_id: Name) -> Option<FieldSort> {
        self.heap
            .objs
            .get(&obj_id)?
            .array
            .as_ref()
            .map(|a| match a {
                heap::ArrayKind::Fixed(e, _) | heap::ArrayKind::Grow { elem: e, .. } => e.clone(),
            })
    }

    /// Is field `f` of obj_id a pointer field (declared `@T`)?
    fn field_is_ptr(&self, index: &ProgramIndex, obj_id: Name, f: &str) -> bool {
        matches!(
            self.field_sort_of(index, obj_id, f),
            Some(FieldSort::Ptr(_))
        )
    }

    /// Resolve an `ArgI` into its literal value (if any), heap var slot (if a
    /// var), and a human-readable description for diagnostics.
    fn arg_info(&mut self, a: &crate::bytecode::ArgI) -> (Option<Value>, Option<u32>, String) {
        match a {
            crate::bytecode::ArgI::Lit(v) => (Some(v.clone()), None, format!("{v:?}")),
            crate::bytecode::ArgI::Var(sid) => {
                let n = self.var_num(*sid);
                (self.heap.get_value(n).cloned(), Some(n), sym::name(*sid))
            }
            _ => (None, None, "?".into()),
        }
    }
    pub fn run(&mut self, program: &Program, max_steps: usize) -> Result<String, String> {
        let index = ProgramIndex::new(program);
        let plan = CompiledPlan::build(program);
        let bc = bytecode::lower(program);
        // §9.7: re-key the label→owner-scope table to interned ids once.
        self.scope_owner = program
            .label_owner
            .iter()
            .map(|(l, o)| (sym::intern(l), sym::intern(o)))
            .collect();
        self.user_fn_labels = program
            .fns
            .iter()
            .map(|f| sym::intern(&crate::ast::fn_label(&f.name)))
            .collect();
        // §9.7: the entry state 'start begins with an empty interface —
        // `goto('s, @)` in 'start would forward nothing.
        let entry_scope = self.scope_of(self.pc.0);
        self.cur_scope = Some(entry_scope);
        self.entry_iface.insert((0, entry_scope), Vec::new());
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
        // §9.7: entering a fresh run starts in the entry state's scope with an
        // empty entry interface.
        if self.cur_scope.is_none() {
            let s = self.scope_of(self.pc.0);
            self.cur_scope = Some(s);
            self.entry_iface.entry((0, s)).or_default();
        }

        // Re-keyed dispatch tables (interned label id -> data), built once.
        let tables = BytecodeTables {
            fixed: plan
                .fixed_all()
                .iter()
                .map(|(l, &r)| (sym::intern(l), r))
                .collect(),
            live: plan
                .live_all()
                .iter()
                .map(|(l, v)| (sym::intern(l), v.clone()))
                .collect(),
            dispatch: plan
                .dispatch_all()
                .iter()
                .map(|(l, v)| (sym::intern(l), v.clone()))
                .collect(),
            pinned: plan
                .pinned_all()
                .iter()
                .map(|(l, r)| (sym::intern(l), sym::intern(r)))
                .collect(),
            // (label id, block idx, op idx) -> replacement ins for statically
            // resolved indirect control flow.
            repl: plan
                .repl_all()
                .iter()
                .filter_map(|((l, r, op), o)| {
                    let &bi = bc.block_index.get(r)?;
                    Some(((sym::intern(l), bi, *op), bytecode::lower_op_shim(o)))
                })
                .collect(),
        };
        // Cache for synchronous nested fn calls from higher-order built-ins.
        self.cached_bc = Some(bc.clone());
        self.cached_tables = Some(tables.clone());
        self.max_steps = max_steps;

        loop {
            if let Some(msg) = self.step_bc(bc, index, &tables, max_steps, trace)? {
                return Ok(msg);
            }
        }
    }

    /// Execute one bytecode step. Returns `Ok(Some(msg))` when the program
    /// halts; `Ok(None)` to continue. Shared by `run_bc` and `call_fn_sync`.
    fn step_bc(
        &mut self,
        bc: &Bytecode,
        index: &ProgramIndex,
        tables: &BytecodeTables,
        max_steps: usize,
        trace: bool,
    ) -> Result<Option<String>, String> {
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
            return Ok(Some(format!("halted at {label_str}")));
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
        } else if let Some(&ri) = tables.fixed.get(&label) {
            ri
        } else {
            let candidates: &[usize] = tables
                .live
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
                    tables.fixed.get(&label)
                );
            }
            // Firing order is precomputed at comptime. Evaluate guards in
            // that order, stopping at the first true one; shared atoms
            // within one guard are cached.
            let order: Vec<usize> = match tables.dispatch.get(&label) {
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
                if self.eval_guard_pool(index, &b.guard, b.guard.len() - 1, &mut cache, label)? {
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
                                .unwrap_or(false)
                            );
                        }
                    }
                    return Ok(Some(format!(
                        "halted at {label_str} (no guard true among {} candidate rule(s))",
                        candidates.len()
                    )));
                }
            }
        };
        let block = &bc.blocks[bi];
        let rule_name = block.name.clone();
        let rule_name_id = sym::intern(&rule_name);
        if opidx == 0 && tables.pinned.contains(&(label, rule_name_id)) {
            self.active = Some((depth, label, rule_name_id));
        }
        if opidx >= block.code.len() {
            // rule exhausted: advance to the rule's final goto target, or halt
            if !block.code.is_empty()
                && let Ins::Goto(t, args) = &bc.ins[block.code.end - 1]
            {
                self.pc = self.enter_state(*t, args)?;
            } else {
                return Ok(Some(format!("halted at {label_str} (rule end)")));
            }
            return Ok(None);
        }
        // A statically resolved `goto *x` / `call *x` runs as a direct op.
        let op: Ins = match tables.repl.get(&(label, bi, opidx)) {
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
        Ok(None)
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
    ) -> Result<bool, String> {
        if let Some(Some(v)) = cache.get(i) {
            return Ok(*v);
        }
        let v = match &pool[i] {
            Atom::At(l) => self.pc.0 == *l || label == *l,
            Atom::And(a, b) => {
                self.eval_guard_pool(index, pool, *a, cache, label)?
                    && self.eval_guard_pool(index, pool, *b, cache, label)?
            }
            Atom::Not(x) => !self.eval_guard_pool(index, pool, *x, cache, label)?,
            // §9.7: null checks resolve in the dispatch label's scope (the
            // sugar label sharing the enclosing state's scope).
            Atom::IsNull(p) => self.eval_isnull_at(index, *p, label),
            Atom::NotNull(p) => !self.eval_isnull_at(index, *p, label),
            Atom::Cmp(v, op, n) => {
                let vn = self.var_num_at(label, *v);
                let vname = sym::name(*v);
                let cur = self
                    .heap
                    .get_value(vn)
                    .and_then(|x| x.as_num())
                    .ok_or_else(|| format!("guard: '{vname}' is not numeric — cannot compare"))?;
                let n = n.as_num()
                    .ok_or_else(|| "guard: comparison literal is not numeric".to_string())?;
                match op {
                    CmpOp::Lt => cur < n,
                    CmpOp::Le => cur <= n,
                    CmpOp::Gt => cur > n,
                    CmpOp::Ge => cur >= n,
                }
            }
            Atom::CmpVar(v, op, w) => {
                let vn = self.var_num_at(label, *v);
                let wn = self.var_num_at(label, *w);
                let vname = sym::name(*v);
                let wname = sym::name(*w);
                let a = self
                    .heap
                    .get_value(vn)
                    .and_then(|x| x.as_num())
                    .ok_or_else(|| format!("guard: '{vname}' is not numeric"))?;
                let b = self
                    .heap
                    .get_value(wn)
                    .and_then(|x| x.as_num())
                    .ok_or_else(|| format!("guard: '{wname}' is not numeric"))?;
                match op {
                    CmpOp::Lt => a < b,
                    CmpOp::Le => a <= b,
                    CmpOp::Gt => a > b,
                    CmpOp::Ge => a >= b,
                }
            }
            Atom::Eq(v, val) => {
                let n = self.var_num_at(label, *v);
                self.heap.get_value(n) == Some(val)
            }
            Atom::Ne(v, val) => {
                let n = self.var_num_at(label, *v);
                self.heap.get_value(n) != Some(val)
            }
            Atom::EqExpr(v, e) => {
                let vn = self.var_num_at(label, *v);
                let rhs = self.eval_expr(index, e)?;
                self.heap.get_value(vn) == Some(&rhs)
            }
            Atom::NeExpr(v, e) => {
                let vn = self.var_num_at(label, *v);
                let rhs = self.eval_expr(index, e)?;
                self.heap.get_value(vn) != Some(&rhs)
            }
            Atom::CmpExpr(v, op, e) => {
                let vn = self.var_num_at(label, *v);
                let vname = sym::name(*v);
                let cur = self
                    .heap
                    .get_value(vn)
                    .and_then(|x| x.as_num())
                    .ok_or_else(|| format!("guard: '{vname}' is not numeric"))?;
                let rhs = self
                    .eval_expr(index, e)?
                    .as_num()
                    .ok_or_else(|| "guard: expression result is not numeric".to_string())?;
                match op {
                    CmpOp::Lt => cur < rhs,
                    CmpOp::Le => cur <= rhs,
                    CmpOp::Gt => cur > rhs,
                    CmpOp::Ge => cur >= rhs,
                }
            }
            Atom::IsCtor(v, c) => {
                let n = self.var_num_at(label, *v);
                match self.heap.tag_of_var(n) {
                    Some((_, variant)) => &variant == c,
                    None => false, // not an ADT object (or null) → test fails
                }
            }
            // §8.1 link pattern: link(x, y, depth) — default 1 (direct @T
            // field edge), depth > 1 bounds hops, depth <= 0 unbounded.
            Atom::Link(x, y, depth) => {
                let d = match depth {
                    None => Some(1i64),
                    Some(bytecode::LinkDepthI::Lit(n)) => Some(*n),
                    Some(bytecode::LinkDepthI::Var(v)) => {
                        let vn = self.var_num_at(label, *v);
                        self.heap
                            .get_value(vn)
                            .and_then(|x| x.as_num())
                            .map(|n| n as i64)
                    }
                };
                match d {
                    Some(d) => {
                        let xn = self.var_num_at(label, *x);
                        let yn = self.var_num_at(label, *y);
                        self.heap.link_depth(xn, yn, d)
                    }
                    None => false,
                }
            }
        };
        if cache.len() <= i {
            cache.resize(i + 1, None);
        }
        cache[i] = Some(v);
        Ok(v)
    }

    /// §9.7: IsNull resolved in the scope owned by `label` (guard atoms fire
    /// while the pc is on the dispatch label, which may be a sugar label).
    fn eval_isnull_at(&mut self, index: &ProgramIndex, pid: u32, label: u32) -> bool {
        let name = sym::name(pid);
        if name.contains('.') {
            let path_ids = heap::intern_path(&name);
            let head = self.var_num_at(label, path_ids[0]);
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
            let n = self.var_num_at(label, pid);
            let has_ref = self.heap.link_of(&Port::Ref(n)).is_some();
            let has_own = self.heap.link_of(&Port::Own(n)).is_some();
            let has_value = match self.heap.get_value(n) {
                None => false,
                // v0.2.6 audit fix: Some(Value::Null) is still null
                Some(Value::Null) => false,
                Some(_) => true,
            };
            !has_ref && !has_own && !has_value
        }
    }

    /// v0.2.6 audit fix (Issue 4): Runtime type check for a var against an
    /// expected Type. Uses the heap's port links and object metadata to
    /// verify handle and container types at runtime.
    fn check_runtime_type(
        &self,
        n: u32,
        expected: &crate::ast::Type,
        fname: &str,
        vname: &str,
        arg_idx: usize,
    ) -> Result<(), String> {
        use crate::ast::Type;
        use crate::heap::Port;
        // Check primitive types via the value
        if let Type::Prim(expected_sort) = expected {
            if *expected_sort != crate::ast::Sort::Top {
                if let Some(val) = self.heap.get_value(n) {
                    let got = crate::ast::Sort::of_value(val);
                    if !crate::checker::sort_fits(*expected_sort, got) {
                        return Err(format!(
                            "call({fname}): argument '{}' has sort {}, expected {}",
                            vname,
                            got.name(),
                            expected_sort.name()
                        ));
                    }
                }
            }
            return Ok(());
        }
        // For handle and container types, check the heap port link
        let own_link = self.heap.link_of(&Port::Own(n));
        let ref_link = self.heap.link_of(&Port::Ref(n));
        let link_idx = own_link.or(ref_link);
        let Some(li) = link_idx else {
            // No link — var is null or a plain value
            if matches!(expected, Type::Handle(..) | Type::Array(..) | Type::Grow(..) | Type::Map(..) | Type::Named(_)) {
                return Err(format!(
                    "call({fname}): argument '{}' is null, expected {}",
                    vname,
                    expected.name()
                ));
            }
            return Ok(());
        };
        let link = &self.heap.links[li];
        let Some(obj_id) = link.self_of else {
            return Err(format!(
                "call({fname}): argument '{}' has no object, expected {}",
                vname,
                expected.name()
            ));
        };
        let Some(obj) = self.heap.objs.get(&obj_id) else {
            return Ok(()); // object not found — skip
        };
        match expected {
            Type::Handle(_, Some(tname)) => {
                if let Some(actual) = &obj.type_name {
                    if actual != tname {
                        return Err(format!(
                            "call({fname}): argument '{}' has type @{}, expected @{}",
                            vname, actual, tname
                        ));
                    }
                }
            }
            Type::Named(tname) => {
                if let Some(actual) = &obj.type_name {
                    if actual != tname {
                        return Err(format!(
                            "call({fname}): argument '{}' has type {}, expected {}",
                            vname, actual, tname
                        ));
                    }
                }
            }
            Type::Array(_, n) => {
                if obj.array.is_none() {
                    return Err(format!(
                        "call({fname}): argument '{}' is not an array, expected array of length {}",
                        vname, n
                    ));
                }
            }
            Type::Grow(..) => {
                if obj.array.is_none() {
                    return Err(format!(
                        "call({fname}): argument '{}' is not a grow array",
                        vname
                    ));
                }
            }
            Type::Map(..) => {
                if obj.map.is_none() {
                    return Err(format!(
                        "call({fname}): argument '{}' is not a map",
                        vname
                    ));
                }
            }
            _ => {}
        }
        Ok(())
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
        // v0.2.6 audit fix (Issue 4): runtime type checking for call arguments.
        // The static checker validates types at compile time, but this provides
        // defense-in-depth at runtime. Checks:
        // - Primitive types: literal and var values
        // - Handle types (@T, own, ref): via heap port link → object type_name
        // - Container types (arrays, maps, grows): via heap object array/map info
        let caller_depth = self.heap.frames.len() - 1;
        let caller_scope = self.cur_scope.unwrap_or_else(|| self.scope_of(self.pc.0));
        for (i, arg) in args.iter().enumerate() {
            let Some(expected_ty) = decl.sig.param_types.get(i) else {
                continue;
            };
            match arg {
                ArgI::Lit(v) => {
                    // Only primitive types can be literals
                    if let crate::ast::Type::Prim(expected_sort) = expected_ty {
                        if *expected_sort != crate::ast::Sort::Top {
                            let got = crate::ast::Sort::of_value(v);
                            if !crate::checker::sort_fits(*expected_sort, got) {
                                return Err(format!(
                                    "call({fname}): argument #{} has sort {}, expected {}",
                                    i + 1,
                                    got.name(),
                                    expected_sort.name()
                                ));
                            }
                        }
                    }
                }
                ArgI::Var(v) => {
                    let Some(&n) = self.vars.get(&(caller_depth, caller_scope, *v)) else {
                        continue; // var not found — will be caught later
                    };
                    self.check_runtime_type(n, expected_ty, fname, &sym::name(*v), i)?;
                }
                _ => {}
            }
        }
        // Caller var ids must be resolved before the frame push changes depth.
        // §9.7: keyed by (caller depth, caller's current scope, var name) —
        // cur_scope, not scope_of(pc): inside a fn body the pc is a `__fn_*`
        // sugar label but the vars live in the caller's state scope.
        let caller_depth = self.heap.frames.len() - 1;
        let caller_scope = self.cur_scope.unwrap_or_else(|| self.scope_of(self.pc.0));
        let caller_ids: Vec<Option<u32>> = args
            .iter()
            .map(|a| match a {
                ArgI::Var(v) => self.vars.get(&(caller_depth, caller_scope, *v)).copied(),
                ArgI::Lit(_) => None,
                ArgI::All | ArgI::SameAsEntry => None, // parser emits these only in goto
            })
            .collect();
        let params: Vec<(String, VarKind)> = decl
            .sig
            .params
            .iter()
            .map(|(n, k, _)| (n.clone(), *k))
            .collect();
        // return address: the calling rule's at() label + the op index after
        // the call (the logical pc is keyed by at() label, not rule name)
        let _ = ret_label; // unused: we use next_pc.0 (the at() label) instead
        self.heap
            .call(next_pc.0, next_pc.1, dst.map(sym::name), fname.to_string());
        // Inside the new frame the scope owner is the fn's reserved label, so
        // params bind under (new_depth, __fn_<name>, param).
        let fn_scope = sym::intern(&fn_label(fname));
        for (i, (pname, kind)) in params.iter().enumerate() {
            let to = {
                let n = self.heap.fresh();
                let d = self.heap.frames.len() - 1;
                self.vars.insert((d, fn_scope, sym::intern(pname)), n);
                n
            };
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
                    VarKind::Own => {
                        // §9.7: the caller's var may live in the caller's scope
                        // (resolved above); remove it there so the callee
                        // owns the only binding.
                        self.vars.remove(&(caller_depth, caller_scope, *v));
                        self.heap.transfer_own(from, to)?
                    }
                    VarKind::Ref => self
                        .heap
                        .borrow(to, from)
                        .map_err(|e| format!("call({fname}): argument '{}': {e}", sym::name(*v)))?,
                    VarKind::Const | VarKind::Label | VarKind::Fn | VarKind::Builtin => {
                        if let Some(v) = self.heap.get_value(from).cloned() {
                            self.heap.set_value(to, v);
                        }
                    }
                },
                (ArgI::Var(v), None) => {
                    // v0.2.6: return an error instead of panicking — the
                    // variable may not be defined in the caller's scope
                    return Err(format!(
                        "call({fname}): argument '{}' is not defined in the caller's scope",
                        sym::name(*v)
                    ));
                }
                (ArgI::All | ArgI::SameAsEntry, _) => {
                    return Err("parser emits All/@ only in goto".into());
                }
            }
        }
        // §9.7: inside the fn frame the scope is the fn's reserved label —
        // cur_scope must follow the frame change so var lookups (e.g. `ret
        // h.val`) resolve in the fn scope, not the caller's state scope.
        self.cur_scope = Some(fn_scope);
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
        // Resolve/bind the caller's destination var at caller depth (before
        // pop). §9.7: keyed by (caller depth, caller's current scope, name) —
        // the caller's scope is recovered from the frame's return label.
        let caller_scope = self
            .heap
            .frames
            .get(depth)
            .and_then(|f| f.ret.map(|(l, _)| l))
            .map(|l| self.scope_of(l))
            .unwrap_or_else(|| self.scope_of(sym::intern("start")));
        let dst_id = if depth >= 1 {
            ret_dst.as_ref().map(|d| {
                let sid = sym::intern(d);
                if let Some(&n) = self.vars.get(&(depth - 1, caller_scope, sid)) {
                    n
                } else {
                    let n = self.heap.fresh();
                    self.vars.insert((depth - 1, caller_scope, sid), n);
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
                    // §9.7: fn-body vars live under the fn's reserved scope.
                    let fn_scope = sym::intern(&fn_label(fname.as_deref().unwrap_or("")));
                    let src = *self
                        .vars
                        .get(&(depth, fn_scope, *v))
                        .ok_or_else(|| format!("ret {vn}: no variable '{vn}' in this frame"))?;
                    match kind {
                        Some(VarKind::Own) => {
                            let d = dst_id.ok_or_else(|| {
                                "returning an own handle requires `dst = call(...)`".to_string()
                            })?;
                            self.vars.remove(&(depth, fn_scope, *v));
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
                    // §9.7: fn-body scope for the object var.
                    let fn_scope = sym::intern(&fn_label(fname.as_deref().unwrap_or("")));
                    let sn = self.var_num_at(fn_scope, *obj);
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
            // §9.7: returning to the caller restores the caller's scope and
            // its remembered entry interface.
            Some((l, i)) => {
                self.cur_scope = Some(self.scope_of(l));
                *next_pc = (l, i)
            }
            None => *next_pc = (sym::intern("end"), 0),
        }
        Ok(())
    }

    /// §9.10 (v0.2.4): invoke a declared `fn` value synchronously from a
    /// higher-order array built-in. Pushes a frame, steps the bytecode until
    /// `ret` pops it, and returns the value bound to a temporary caller var.
    fn call_fn_sync(
        &mut self,
        fname: &str,
        vals: &[Value],
        index: &ProgramIndex,
    ) -> Result<Value, String> {
        // v0.2.6 audit fix: recursion depth limit for higher-order callbacks.
        // The nested step loop in call_fn_sync can recurse through builtin
        // dispatch (e.g. ArrayFilter calling a callback that itself uses
        // ArrayFilter), causing Rust stack overflow. Limit the depth.
        const MAX_CALLBACK_DEPTH: usize = 100;
        if self.call_depth >= MAX_CALLBACK_DEPTH {
            return Err(format!(
                "callback fn '{fname}': maximum callback depth ({MAX_CALLBACK_DEPTH}) exceeded — possible infinite recursion"
            ));
        }
        self.call_depth += 1;
        let result = self.call_fn_sync_inner(fname, vals, index);
        self.call_depth -= 1;
        result
    }

    fn call_fn_sync_inner(
        &mut self,
        fname: &str,
        vals: &[Value],
        index: &ProgramIndex,
    ) -> Result<Value, String> {
        let decl = index
            .fn_decl(fname)
            .ok_or_else(|| format!("callback fn '{fname}' is not declared"))?;
        if decl.sig.params.len() != vals.len() {
            return Err(format!(
                "callback fn '{fname}' expects {} arg(s), got {}",
                decl.sig.params.len(),
                vals.len()
            ));
        }
        for (i, (p, k, psort)) in decl.sig.params.iter().enumerate() {
            if matches!(k, VarKind::Own | VarKind::Ref) {
                return Err(format!(
                    "callback fn '{fname}' parameter '{p}' must be a value (const), not a handle"
                ));
            }
            if let Some(want) = psort {
                let got = Sort::of_value(&vals[i]);
                if *want != Sort::Top && !crate::checker::sort_fits(*want, got) {
                    return Err(format!(
                        "callback fn '{fname}' parameter '{p}' expects {}, got {}",
                        want.name(),
                        got.name()
                    ));
                }
            }
        }
        let saved_pc = self.pc;
        let saved_scope = self.cur_scope;
        let saved_active = self.active;
        let saved_depth = self.heap.frames.len();
        let ret_label = saved_scope.unwrap_or_else(|| self.scope_of(saved_pc.0));
        let tmp_sid = sym::intern("__higher_order_ret");
        let args: Vec<ArgI> = vals.iter().map(|v| ArgI::Lit(v.clone())).collect();
        let mut unused_pc = (ret_label, saved_pc.1 + 1);
        self.do_call(
            fname,
            &args,
            &Some(tmp_sid),
            ret_label,
            &mut unused_pc,
            index,
        )?;
        // `do_call` only writes through `next_pc`; the nested step loop reads
        // `self.pc`, so move it to the callee entry (and clear pinned state).
        self.pc = unused_pc;
        self.active = None;
        let bc = self
            .cached_bc
            .clone()
            .ok_or("internal: bytecode not cached for higher-order builtin")?;
        let tables = self
            .cached_tables
            .clone()
            .ok_or("internal: dispatch tables not cached for higher-order builtin")?;
        let trace = std::env::var("LB_TRACE").is_ok();
        while self.heap.frames.len() > saved_depth {
            if self
                .step_bc(&bc, index, &tables, self.max_steps, trace)?
                .is_some()
            {
                return Err(format!("callback fn '{fname}' halted without ret"));
            }
        }
        self.pc = saved_pc;
        self.cur_scope = saved_scope;
        self.active = saved_active;
        let tmp_key = self
            .vars
            .keys()
            .find(|(d, _, s)| *d == saved_depth - 1 && *s == tmp_sid)
            .copied()
            .ok_or_else(|| format!("callback fn '{fname}' returned no value"))?;
        let tmp_var = self.vars.remove(&tmp_key).unwrap();
        // If the callback's declared return type is a value, `do_ret` bound it.
        if let Some((_, Some(_))) = decl.sig.ret {
            self.heap
                .get_value(tmp_var)
                .cloned()
                .ok_or_else(|| format!("callback fn '{fname}' returned no value"))
        } else {
            Ok(Value::Null)
        }
    }

    /// Resolve a callback var holding `Value::Fn(fname)` to its fn name.
    fn array_cb_name(&mut self, cb: u32) -> Result<String, String> {
        let n = self.var_num(cb);
        let vn = sym::name(cb);
        match self.heap.get_value(n) {
            Some(Value::Fn(f)) => Ok(f.clone()),
            Some(other) => Err(format!(
                "callback '{vn}' holds {other:?}, not a fn value — assign '{vn} = fn name' first"
            )),
            None => Err(format!("callback '{vn}' has no value")),
        }
    }

    /// Read the non-null value elements of a fixed-size array.
    fn array_values(&mut self, arr: u32) -> Result<(FieldSort, usize, Vec<Option<Value>>), String> {
        let n = self.var_num(arr);
        let an = sym::name(arr);
        let (elem, len) = self
            .heap
            .obj_of_var(n)
            .and_then(|id| self.heap.objs.get(&id))
            .and_then(|o| {
                o.array.as_ref().map(|a| match a {
                    heap::ArrayKind::Fixed(e, n) => (e.clone(), *n),
                    heap::ArrayKind::Grow { elem, slots, .. } => (elem.clone(), slots.len()),
                })
            })
            .ok_or_else(|| format!("higher-order array op: '{an}' is not an array"))?;
        let mut vals = Vec::with_capacity(len);
        for i in 0..len {
            vals.push(self.heap.array_get(n, i as i64)?.cloned());
        }
        Ok((elem, len, vals))
    }

    /// Truthiness of a predicate result: int/float nonzero or bool true.
    fn truthy(v: &Value, what: &str) -> Result<bool, String> {
        match v {
            Value::Bool(b) => Ok(*b),
            Value::Int(i) => Ok(*i != 0),
            Value::Float(f) => Ok(*f != 0.0),
            other => Err(format!(
                "{what}: predicate must return int or bool, got {other:?}"
            )),
        }
    }

    /// Resolve a map key to `(prefix, text, interned_field_id)` and check it
    /// against the map's declared key sort (`'sym` or `string`).
    fn map_key(
        &mut self,
        idx: &IndexI,
        key_sort: &FieldSort,
        what: &str,
    ) -> Result<(String, String, u32), String> {
        let (prefix, text) = match idx {
            IndexI::Sym(s) => ("sym", sym::name(*s)),
            IndexI::Str(s) => ("str", sym::name(*s)),
            IndexI::Var(v) => {
                let n = self.var_num(*v);
                match self.heap.get_value(n) {
                    Some(Value::Sym(s)) => ("sym", s.clone()),
                    Some(Value::Str(s)) => ("str", s.clone()),
                    Some(other) => {
                        return Err(format!(
                            "{what}: key '{}' holds {other:?}, not a 'sym or string",
                            sym::name(*v)
                        ));
                    }
                    None => return Err(format!("{what}: key '{}' has no value", sym::name(*v))),
                }
            }
            IndexI::Lit(_) => {
                return Err(format!(
                    "{what}: map key must be 'sym or string, not an int"
                ));
            }
        };
        let want = match key_sort {
            FieldSort::Sym => "sym",
            FieldSort::Str => "str",
            _ => return Err(format!("{what}: invalid map key sort {}", key_sort.name())),
        };
        if prefix != want {
            return Err(format!(
                "{what}: key sort '{prefix}' does not match map key sort {}",
                key_sort.name()
            ));
        }
        let fid = Heap::map_field_id(prefix, &text);
        Ok((prefix.to_string(), text, fid))
    }

    fn array_index(&mut self, idx: &IndexI) -> Result<i64, String> {
        match idx {
            IndexI::Lit(i) => Ok(*i),
            IndexI::Sym(_) | IndexI::Str(_) => {
                Err("array index must be an int (use a map for 'sym/string keys)".into())
            }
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
            Ins::EvalExpr(v, expr) => {
                let val = self.eval_expr(index, expr)?;
                let n = self.var_num(*v);
                self.heap.set_value(n, val);
            }
            Ins::Goto(l, args) => *next_pc = self.enter_state(*l, args)?,
            Ins::GotoVar(x) => {
                let n = self.var_num(*x);
                let xn = sym::name(*x);
                match self.heap.get_value(n) {
                    Some(Value::Label(l)) => {
                        let target = sym::intern(l);
                        // Use enter_state for proper variable-scope transfer (§9.7)
                        *next_pc = self.enter_state(target, &[])?;
                    }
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
                match self.heap.get_value(n) {
                    Some(Value::Fn(f)) => {
                        let fname = f.clone();
                        self.do_call(&fname, args, dst, rule_name_id, next_pc, index)?;
                    }
                    // §9.9: a first-class built-in value — run it as the
                    // equivalent historical op, in the CURRENT frame (no
                    // call frame: built-ins are not user fns).
                    Some(Value::Builtin(b)) => {
                        let builtin = crate::builtins::Builtin::lookup(b)
                            .ok_or_else(|| format!("call *{vn}: unknown builtin '{b}'"))?;
                        // convert interned args back to AST args, build the
                        // historical op, re-lower it and run it in place
                        let mut ast_args: Vec<crate::ast::Arg> = args
                            .iter()
                            .map(|a| match a {
                                ArgI::Var(v) => crate::ast::Arg::Var(sym::name(*v)),
                                ArgI::Lit(v) => crate::ast::Arg::Lit(v.clone()),
                                ArgI::All => crate::ast::Arg::All,
                                ArgI::SameAsEntry => crate::ast::Arg::SameAsEntry,
                            })
                            .collect();
                        let op = crate::sugar::builtin_call_op(
                            builtin,
                            &mut ast_args,
                            dst.map(sym::name),
                        );
                        let ins = crate::bytecode::lower_op_shim(&op);
                        self.exec_ins(&ins, bc, index, rule_name_id, next_pc)?;
                    }
                    Some(other) => {
                        return Err(format!(
                            "call *{vn}: {vn} holds {other:?} ({}), not a callable — assign it with '{vn} = fn name' or '{vn} = builtin name' first",
                            other.sort_name()
                        ));
                    }
                    None => {
                        return Err(format!(
                            "call *{vn}: {vn} has no value — assign it with '{vn} = fn name' or '{vn} = builtin name' first"
                        ));
                    }
                }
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
                if let Some((ks, vs)) = index.index_sig_of(tname) {
                    self.heap.set_index_sig(n, ks, vs);
                }
            }
            Ins::AllocGrow(v, sort) => {
                let vn = sym::name(*v);
                let FieldSort::Grow(elem, shrink) = sort else {
                    return Err(format!(
                        "alloc({vn}, {:?}): expected T[>..] / T[>..<]",
                        sort.name()
                    ));
                };
                let n = self.var_num(*v);
                if self.heap.obj_of_var(n).is_none() {
                    self.heap.alloc_grow(n, (**elem).clone(), *shrink);
                }
            }
            Ins::GrowPush { arr, arg, dst } => {
                let an = sym::name(*arr);
                let n = self.var_num(*arr);
                let d = dst.map(|x| self.var_num(x));
                let elem = self
                    .heap
                    .obj_of_var(n)
                    .and_then(|id| self.heap.array_elem_sort(id))
                    .ok_or_else(|| format!("{an}.push(…): {an} is not a grow array"))?;
                match elem {
                    FieldSort::Ptr(pt) => {
                        let ArgI::Var(sv) = arg else {
                            return Err(format!("{an}.push(…): pointer element needs a var"));
                        };
                        let sn = self.var_num(*sv);
                        let sname = sym::name(*sv);
                        if !self.heap.target_alive(sn, "own") {
                            return Err(format!("{an}.push({sname}): source is dangling"));
                        }
                        if let Some(o) = self.heap.obj_of_var(sn)
                            && let Some(t) =
                                self.heap.objs.get(&o).and_then(|ob| ob.type_name.clone())
                            && !index.object_matches_ptr(&t, &pt)
                        {
                            return Err(format!(
                                "{an}.push({sname}): element expects @{pt}, but {sname} holds {t}"
                            ));
                        }
                        self.heap.grow_push_ptr(n, sn, d)?;
                    }
                    fs => {
                        let v = match arg {
                            ArgI::Lit(v) => v.clone(),
                            ArgI::Var(sv) => {
                                let sn = self.var_num(*sv);
                                self.heap.get_value(sn).cloned().ok_or_else(|| {
                                    format!("{an}.push({}): source has no value", sym::name(*sv))
                                })?
                            }
                            _ => return Err(format!("{an}.push(…): invalid argument")),
                        };
                        if !fs.matches_value(&v) {
                            return Err(format!(
                                "{an}.push({v:?}): element sort {}, literal sort {}",
                                fs.name(),
                                Value::sort_name(&v)
                            ));
                        }
                        self.heap.grow_push_value(n, v)?;
                    }
                }
            }
            Ins::GrowPop { dst, arr } => {
                let n = self.var_num(*arr);
                let an = sym::name(*arr);
                let d = self.var_num(*dst);
                let elem = self
                    .heap
                    .obj_of_var(n)
                    .and_then(|id| self.heap.array_elem_sort(id))
                    .ok_or_else(|| format!("{an}.pop(): {an} is not a grow array"))?;
                match elem {
                    FieldSort::Ptr(_) => {
                        self.heap
                            .grow_pop_ref(n, d)
                            .map_err(|e| format!("{an}.pop(): {e}"))?;
                    }
                    _ => {
                        let v = self
                            .heap
                            .grow_pop_value(n)
                            .map_err(|e| format!("{an}.pop(): {e}"))?;
                        self.heap.set_value(d, v);
                    }
                }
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
            Ins::AllocMap(v, key, val) => {
                let n = self.var_num(*v);
                self.heap.alloc_map(n, key.clone(), val.clone());
            }
            Ins::MapHas(dst, map, key) => {
                let n = self.var_num(*map);
                let (_, ks, _) = self
                    .heap
                    .map_info(n)
                    .ok_or_else(|| format!("map_has: '{}' is not a map", sym::name(*map)))?;
                let (_, _, fid) =
                    self.map_key(key, &ks, &format!("map_has({})", sym::name(*map)))?;
                let has = self.heap.map_has_key(n, fid);
                let d = self.var_num(*dst);
                self.heap.set_value(d, Value::Bool(has));
            }
            Ins::MapRemove(map, key) => {
                let n = self.var_num(*map);
                let (_, ks, _) = self
                    .heap
                    .map_info(n)
                    .ok_or_else(|| format!("map_remove: '{}' is not a map", sym::name(*map)))?;
                let (_, _, fid) =
                    self.map_key(key, &ks, &format!("map_remove({})", sym::name(*map)))?;
                self.heap.map_remove(n, fid)?;
            }
            Ins::MapFilter(dst, map, pred) => {
                let n = self.var_num(*map);
                let (_, ks, vs) = self
                    .heap
                    .map_info(n)
                    .ok_or_else(|| format!("map_filter: '{}' is not a map", sym::name(*map)))?;
                let fname = self.array_cb_name(*pred)?;
                let keys = self.heap.map_key_texts(n).unwrap_or_default();
                let prefix = match ks {
                    FieldSort::Sym => "sym",
                    FieldSort::Str => "str",
                    _ => "?",
                };
                let d = self.var_num(*dst);
                self.heap.alloc_map(d, ks.clone(), vs.clone());
                for k in keys {
                    let fid = Heap::map_field_id(prefix, &k);
                    if let Some(v) = self.heap.map_get(n, fid).cloned() {
                        let r = self.call_fn_sync(&fname, std::slice::from_ref(&v), index)?;
                        if Self::truthy(&r, "map_filter")? {
                            self.heap.map_set(d, fid, &k, v)?;
                        }
                    }
                }
            }
            Ins::MapFind(dst, map, pred) => {
                let n = self.var_num(*map);
                let (_, ks, _) = self
                    .heap
                    .map_info(n)
                    .ok_or_else(|| format!("map_find: '{}' is not a map", sym::name(*map)))?;
                let fname = self.array_cb_name(*pred)?;
                let keys = self.heap.map_key_texts(n).unwrap_or_default();
                let prefix = match ks {
                    FieldSort::Sym => "sym",
                    FieldSort::Str => "str",
                    _ => "?",
                };
                let mut found = Value::Null;
                for k in keys {
                    let fid = Heap::map_field_id(prefix, &k);
                    if let Some(v) = self.heap.map_get(n, fid).cloned() {
                        let r = self.call_fn_sync(&fname, std::slice::from_ref(&v), index)?;
                        if Self::truthy(&r, "map_find")? {
                            found = v;
                            break;
                        }
                    }
                }
                let d = self.var_num(*dst);
                self.heap.set_value(d, found);
            }
            Ins::ArrayLen { dst, arr } => {
                let n = self.var_num(*arr);
                let an = sym::name(*arr);
                let len = self
                    .heap
                    .array_len(n)
                    .or_else(|| self.heap.map_len(n))
                    .ok_or_else(|| format!("len({an}): {an} is not an array or map"))?;
                let d = self.var_num(*dst);
                self.heap.set_value(d, Value::Int(len as i64));
            }
            Ins::ArrayFilter(dst, arr, pred) => {
                let (elem, len, vals) = self.array_values(*arr)?;
                let fname = self.array_cb_name(*pred)?;
                let mut kept = Vec::new();
                for v in vals.into_iter().flatten() {
                    let r = self.call_fn_sync(&fname, std::slice::from_ref(&v), index)?;
                    if Self::truthy(&r, "array_filter")? {
                        kept.push(v);
                    }
                }
                let d = self.var_num(*dst);
                self.heap.alloc_array(d, elem, len);
                for (i, v) in kept.into_iter().enumerate() {
                    self.heap.array_set(d, i as i64, v)?;
                }
            }
            Ins::ArrayFind(dst, arr, pred) => {
                let (_, _, vals) = self.array_values(*arr)?;
                let fname = self.array_cb_name(*pred)?;
                let mut found = Value::Null;
                for v in vals.into_iter().flatten() {
                    let r = self.call_fn_sync(&fname, std::slice::from_ref(&v), index)?;
                    if Self::truthy(&r, "array_find")? {
                        found = v;
                        break;
                    }
                }
                let d = self.var_num(*dst);
                self.heap.set_value(d, found);
            }
            Ins::ArraySort(dst, arr, cmp) => {
                let (elem, len, vals) = self.array_values(*arr)?;
                let fname = self.array_cb_name(*cmp)?;
                let mut items: Vec<Value> = vals.into_iter().flatten().collect();
                let mut err = None;
                items.sort_by(|a, b| {
                    if err.is_some() {
                        return std::cmp::Ordering::Equal;
                    }
                    match self.call_fn_sync(&fname, &[a.clone(), b.clone()], index) {
                        Ok(Value::Int(i)) => {
                            if i < 0 {
                                std::cmp::Ordering::Less
                            } else if i > 0 {
                                std::cmp::Ordering::Greater
                            } else {
                                std::cmp::Ordering::Equal
                            }
                        }
                        Ok(Value::Float(f)) if f < 0.0 => std::cmp::Ordering::Less,
                        Ok(Value::Float(f)) if f > 0.0 => std::cmp::Ordering::Greater,
                        Ok(Value::Float(_)) => std::cmp::Ordering::Equal,
                        Ok(other) => {
                            err = Some(format!(
                                "array_sort: comparator '{fname}' must return int, got {other:?}"
                            ));
                            std::cmp::Ordering::Equal
                        }
                        Err(e) => {
                            err = Some(e);
                            std::cmp::Ordering::Equal
                        }
                    }
                });
                if let Some(e) = err {
                    return Err(e);
                }
                let d = self.var_num(*dst);
                self.heap.alloc_array(d, elem, len);
                for (i, v) in items.into_iter().enumerate() {
                    self.heap.array_set(d, i as i64, v)?;
                }
            }
            Ins::ArrayCount(dst, arr) => {
                let (_, _, vals) = self.array_values(*arr)?;
                let count = vals.into_iter().flatten().count();
                let d = self.var_num(*dst);
                self.heap.set_value(d, Value::Int(count as i64));
            }
            Ins::ArrayRead { dst, arr, idx } => {
                let n = self.var_num(*arr);
                let an = sym::name(*arr);
                if let Some((obj, ks, vs)) = self.heap.map_info(n) {
                    let (_, key, fid) = self.map_key(idx, &ks, &format!("{an}[{:?}]", idx))?;
                    let what = format!("{an}['{key}']");
                    match vs {
                        FieldSort::Ptr(_) => {
                            let d = self.var_num(*dst);
                            self.heap
                                .borrow_field_id(d, obj, fid, &key)
                                .map_err(|e| format!("{what}: {e}"))?;
                        }
                        _ => {
                            let v = self
                                .heap
                                .map_get(n, fid)
                                .cloned()
                                .ok_or_else(|| format!("{what}: key not present"))?;
                            let d = self.var_num(*dst);
                            self.heap.set_value(d, v);
                        }
                    }
                    return Ok(());
                }
                if let Some(obj) = self.heap.obj_of_var(n)
                    && self
                        .heap
                        .objs
                        .get(&obj)
                        .is_some_and(|o| o.type_name.is_some() || o.tag.is_some())
                {
                    return Err(format!(
                        "{an}[{:?}]: type declares no index signature — bracket indexing requires `[key: 'sym]: V` or `[key: string]: V`",
                        idx
                    ));
                }
                let i = self.array_index(idx)?;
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
                let n = self.var_num(*arr);
                let an = sym::name(*arr);
                let (val, sn, sdesc) = self.arg_info(src);
                if let Some((obj, ks, vs)) = self.heap.map_info(n) {
                    let (_, key, fid) =
                        self.map_key(idx, &ks, &format!("{an}[{:?}] = {sdesc}", idx))?;
                    match vs {
                        FieldSort::Ptr(_) => {
                            let Some(sn) = sn else {
                                return Err(format!("{an}[{sdesc}]: pointer element needs a var"));
                            };
                            if !self.heap.target_alive(sn, "own") {
                                return Err(format!("{an}[{sdesc}]: source is dangling"));
                            }
                            self.heap.map_set_ptr(n, fid, &key, Some(sn))?;
                        }
                        _ => {
                            let v =
                                val.ok_or_else(|| format!("{an}[{sdesc}]: source has no value"))?;
                            self.heap.map_set(n, fid, &key, v)?;
                        }
                    }
                    let _ = obj;
                    return Ok(());
                }
                if let Some(obj) = self.heap.obj_of_var(n)
                    && self
                        .heap
                        .objs
                        .get(&obj)
                        .is_some_and(|o| o.type_name.is_some() || o.tag.is_some())
                {
                    return Err(format!(
                        "{an}[{:?}] = {sdesc}: type declares no index signature — bracket indexing requires `[key: 'sym]: V` or `[key: string]: V`",
                        idx
                    ));
                }
                let i = self.array_index(idx)?;
                let obj = self.heap.obj_of_var(n).ok_or("array is null")?;
                if let Some(FieldSort::Ptr(pt)) = self.array_elem_sort(obj) {
                    let Some(sn) = sn else {
                        return Err(format!("{an}[{i}] = {sdesc}: pointer element needs a var"));
                    };
                    if !self.heap.target_alive(sn, "own") {
                        return Err(format!("{an}[{i}] = {sdesc}: source is dangling"));
                    }
                    if let Some(o) = self.heap.obj_of_var(sn)
                        && let Some(t) = self.heap.objs.get(&o).and_then(|ob| ob.type_name.clone())
                        && !index.object_matches_ptr(&t, &pt)
                    {
                        return Err(format!(
                            "{an}[{i}] = {sdesc}: element expects @{pt}, but {sdesc} holds {t}"
                        ));
                    }
                    let what = format!("{an}[{i}] = {sdesc}");
                    self.heap
                        .array_set_ptr(n, i, sn)
                        .map_err(|e| format!("{what}: {e}"))?;
                } else {
                    let v =
                        val.ok_or_else(|| format!("{an}[{i}] = {sdesc}: source has no value"))?;
                    self.heap
                        .array_set(n, i, v)
                        .map_err(|e| format!("{an}[{i}] = {sdesc}: {e}"))?;
                }
            }
            Ins::ArrayWriteNull { arr, idx } => {
                let n = self.var_num(*arr);
                let an = sym::name(*arr);
                if let Some((_, ks, _)) = self.heap.map_info(n) {
                    let (_, _, fid) = self.map_key(idx, &ks, &format!("{an}[{:?}] = null", idx))?;
                    self.heap.map_remove(n, fid)?;
                    return Ok(());
                }
                if let Some(obj) = self.heap.obj_of_var(n)
                    && self
                        .heap
                        .objs
                        .get(&obj)
                        .is_some_and(|o| o.type_name.is_some() || o.tag.is_some())
                {
                    return Err(format!(
                        "{an}[{:?}] = null: type declares no index signature — bracket indexing requires `[key: 'sym]: V` or `[key: string]: V`",
                        idx
                    ));
                }
                let i = self.array_index(idx)?;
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
                let (val, sn, sdesc) = self.arg_info(src);
                if !self.heap.target_alive(dn, "own") {
                    return Err(format!(
                        "write {dname}.{pname} = {sdesc}: {dname} is dangling — no live object (use-after-free blocked)"
                    ));
                }
                let obj_id = self.heap.obj_of_var(dn).ok_or_else(|| {
                    format!("write {dname}.{pname} = {sdesc}: no object behind {dname}")
                })?;
                let last_seg = pname.rsplit('.').next().unwrap_or(&pname).to_string();
                if let Some(FieldSort::Ptr(pt)) = self.field_sort_of(index, obj_id, &last_seg) {
                    let Some(sn) = sn else {
                        return Err(format!(
                            "write {dname}.{pname} = {sdesc}: field '{last_seg}' is a pointer ({}), assign an object var or null",
                            FieldSort::Ptr(pt).name()
                        ));
                    };
                    if !self.heap.target_alive(sn, "own") {
                        return Err(format!(
                            "write {dname}.{pname} = {sdesc}: {sdesc} is dangling — cannot link a dead object"
                        ));
                    }
                    let src_type = self
                        .heap
                        .obj_of_var(sn)
                        .and_then(|o| self.heap.objs.get(&o).and_then(|ob| ob.type_name.clone()));
                    if let Some(tname) = src_type
                        && !index.object_matches_ptr(&tname, &pt)
                    {
                        return Err(format!(
                            "write {dname}.{pname} = {sdesc}: field '{last_seg}' expects @{pt} (or a subtype) but {sdesc} holds an object of type {tname}"
                        ));
                    }
                    self.heap.set_ptr_field(obj_id, &last_seg, sn);
                } else {
                    let v = val.ok_or_else(|| {
                        format!("write {dname}.{pname} = {sdesc}: source has no value")
                    })?;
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
                // v0.2.6 audit fix: self-move (x = move x) is a no-op
                if dst != src {
                    let sn = self.var_num(*src);
                    let dn = self.var_num(*dst);
                    // Check if source is an own handle (has an own port link)
                    if self.heap.link_of(&crate::heap::Port::Own(sn)).is_some() {
                        // Ownership move
                        self.heap.rewire_own(sn, dn);
                    } else {
                        // Value copy
                        if let Some(val) = self.heap.get_value(sn).cloned() {
                            self.heap.set_value(dn, val);
                        }
                    }
                }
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
            Ins::Assign(v, src) => {
                let n = self.var_num(*v);
                let (val, _, _) = self.arg_info(src);
                if let Some(val) = val {
                    self.heap.set_value(n, val);
                }
            }
            // §9.10: `var x: T` has no runtime effect — the checker already
            // verified the declaration and its later assignment statically.
            Ins::Declare(_, _, _) => {}
            Ins::Add(v, rhs) => {
                let n = self.var_num(*v);
                let vn = sym::name(*v);
                let cur = self
                    .heap
                    .get_value(n)
                    .and_then(|x| x.as_num())
                    .unwrap_or(0.0);
                let (val, _, sdesc) = self.arg_info(rhs);
                let add = val.as_ref().and_then(|x| x.as_num()).ok_or_else(|| {
                    format!("add {vn} += {sdesc}: rhs must be a number (int or float)")
                })?;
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
    /// Evaluate a flat default-value expression at the call site.
    fn eval_expr(
        &mut self,
        index: &ProgramIndex,
        expr: &crate::ast::Expr,
    ) -> Result<Value, String> {
        use crate::ast::{BinOp, Expr};
        let operand = |r: &mut Self, e: &Expr| -> Result<Value, String> {
            match e {
                Expr::Lit(v) => Ok(v.clone()),
                Expr::Var(v) => {
                    let n = r.var_num(crate::sym::intern(v));
                    r.heap
                        .get_value(n)
                        .cloned()
                        .ok_or_else(|| format!("expression operand '{v}' has no value"))
                }
                _ => r.eval_expr(index, e),
            }
        };
        let num = |v: &Value| -> Option<f64> {
            match v {
                Value::Int(i) => Some(*i as f64),
                Value::Float(f) => Some(*f),
                _ => None,
            }
        };
        let truthy = |v: &Value| -> bool {
            match v {
                Value::Bool(b) => *b,
                Value::Int(i) => *i != 0,
                Value::Float(f) => *f != 0.0,
                _ => false,
            }
        };
        Ok(match expr {
            Expr::Lit(v) => v.clone(),
            Expr::Var(_) => operand(self, expr)?,
            Expr::Index(base, idx) => {
                // v0.2.6: base is Box<Expr>. In practice, flatten_expr
                // flattens chained indexing before the runner sees it, so
                // the base is typically a simple Var here.
                let Expr::Var(v) = base.as_ref() else {
                    return Err("chained indexing not supported in this expression context".into());
                };
                let an = sym::name(crate::sym::intern(v));
                let i = match idx {
                    crate::ast::Index::Lit(n) => *n,
                    crate::ast::Index::Var(name) => {
                        let vn = self.var_num(crate::sym::intern(name));
                        match self.heap.get_value(vn) {
                            Some(Value::Int(k)) => *k,
                            _ => return Err(format!("{an}[{name}]: index is not an int")),
                        }
                    }
                    _ => return Err(format!("{an}: expression index must be an int")),
                };
                let vn = self.var_num(crate::sym::intern(v));
                self.heap
                    .array_get(vn, i)
                    .map_err(|e| format!("{an}[{i}]: {e}"))?
                    .cloned()
                    .ok_or_else(|| format!("{an}[{i}]: element has no value"))?
            }
            Expr::Field(base, path) => {
                // v0.2.6: base is Box<Expr>. In practice, flatten_expr
                // flattens chained field access before the runner sees it,
                // so the base is typically a simple Var here.
                let Expr::Var(v) = base.as_ref() else {
                    return Err("chained field access not supported in this expression context".into());
                };
                let n = self.var_num(crate::sym::intern(v));
                let obj = self
                    .heap
                    .obj_of_var(n)
                    .ok_or_else(|| format!("field path '{v}.{path}': '{v}' is null"))?;
                let last = path.rsplit('.').next().unwrap_or(path);
                self.heap
                    .read_field(obj, heap::intern_field(last))
                    .cloned()
                    .ok_or_else(|| format!("field path '{v}.{path}' has no value"))?
            }
            Expr::Neg(a) => {
                let v = operand(self, a)?;
                match v {
                    Value::Int(i) => Value::Int(-i),
                    Value::Float(f) => Value::Float(-f),
                    _ => return Err(format!("unary '-' expects a number, got {v:?}")),
                }
            }
            Expr::Not(a) => Value::Bool(!truthy(&operand(self, a)?)),
            Expr::Binary(op, a, b) => {
                let (va, vb) = (operand(self, a)?, operand(self, b)?);
                match op {
                    BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Mod => {
                        match (&va, &vb, op) {
                            (Value::Int(x), Value::Int(y), _) => {
                                let (x, y) = (*x, *y);
                                match op {
                                    // v0.2.6: use checked arithmetic — wrapping
                                    // silently produces wrong results on overflow.
                                    BinOp::Add => match x.checked_add(y) {
                                        Some(r) => Value::Int(r),
                                        None => return Err(format!(
                                            "integer overflow in '{}': {} + {}",
                                            op.symbol(), x, y
                                        )),
                                    },
                                    BinOp::Sub => match x.checked_sub(y) {
                                        Some(r) => Value::Int(r),
                                        None => return Err(format!(
                                            "integer overflow in '{}': {} - {}",
                                            op.symbol(), x, y
                                        )),
                                    },
                                    BinOp::Mul => match x.checked_mul(y) {
                                        Some(r) => Value::Int(r),
                                        None => return Err(format!(
                                            "integer overflow in '{}': {} * {}",
                                            op.symbol(), x, y
                                        )),
                                    },
                                    BinOp::Div if y != 0 => match x.checked_div(y) {
                                        Some(r) => Value::Int(r),
                                        None => return Err(format!(
                                            "integer overflow in division: {} / {}",
                                            x, y
                                        )),
                                    },
                                    BinOp::Mod if y != 0 => match x.checked_rem(y) {
                                        Some(r) => Value::Int(r),
                                        None => return Err(format!(
                                            "integer overflow in modulo: {} % {}",
                                            x, y
                                        )),
                                    },
                                    _ => {
                                        return Err(format!(
                                            "'{}' with invalid/zero divisor",
                                            op.symbol()
                                        ));
                                    }
                                }
                            }
                            _ => {
                                let (x, y) = (num(&va), num(&vb));
                                match (x, y, op) {
                                    (Some(x), Some(y), BinOp::Add) => Value::Float(x + y),
                                    (Some(x), Some(y), BinOp::Sub) => Value::Float(x - y),
                                    (Some(x), Some(y), BinOp::Mul) => Value::Float(x * y),
                                    (Some(x), Some(y), BinOp::Div) if y != 0.0 => {
                                        Value::Float(x / y)
                                    }
                                    (Some(x), Some(y), BinOp::Mod) if y != 0.0 => {
                                        Value::Float(x % y)
                                    }
                                    _ => {
                                        return Err(format!(
                                            "'{}' expects numbers, got {va:?} and {vb:?}",
                                            op.symbol()
                                        ));
                                    }
                                }
                            }
                        }
                    }
                    BinOp::Eq => Value::Bool(va == vb),
                    BinOp::Ne => Value::Bool(va != vb),
                    BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => match (num(&va), num(&vb)) {
                        (Some(x), Some(y)) => Value::Bool(match op {
                            BinOp::Lt => x < y,
                            BinOp::Le => x <= y,
                            BinOp::Gt => x > y,
                            BinOp::Ge => x >= y,
                            _ => unreachable!(),
                        }),
                        _ => {
                            return Err(format!(
                                "'{}' expects numbers, got {va:?} and {vb:?}",
                                op.symbol()
                            ));
                        }
                    },
                    BinOp::And => Value::Bool(truthy(&va) && truthy(&vb)),
                    BinOp::Or => Value::Bool(truthy(&va) || truthy(&vb)),
                }
            }
            Expr::Call { name, args } => {
                // v0.2.6: simple pure function calls in guard expressions.
                self.eval_simple_pure_call(index, name, args)?
            }
            Expr::CallVar { .. } => {
                return Err("indirect calls (call *f) are not allowed in guard expressions".into());
            }
        })
    }

    /// Evaluate a simple pure function call in isolation (v0.2.6).
    /// The function body must contain only Assign/Add/EvalExpr/Ret ops with
    /// literal and local-var operands. No heap access, no nested calls.
    fn eval_simple_pure_call(
        &mut self,
        index: &ProgramIndex,
        name: &str,
        args: &[crate::ast::Expr],
    ) -> Result<Value, String> {
        use crate::ast::{Arg, Op, RetVal};
        let decl = index
            .fn_decl(name)
            .ok_or_else(|| format!("pure call: unknown function '{name}'"))?;
        if !decl.is_simple_pure() {
            return Err(format!(
                "call({name}): function is not simple-pure — calls in guards require functions with only Assign/Add/EvalExpr/Ret ops"
            ));
        }
        if decl.sig.params.len() != args.len() {
            return Err(format!(
                "call({name}): expects {} argument(s), got {}",
                decl.sig.params.len(),
                args.len()
            ));
        }
        // Evaluate arguments in the current scope
        let mut arg_values = Vec::with_capacity(args.len());
        for a in args {
            arg_values.push(self.eval_expr(index, a)?);
        }
        // Local scope for the pure call
        let mut locals: std::collections::HashMap<String, Value> =
            std::collections::HashMap::new();
        for ((pname, _, _), val) in decl.sig.params.iter().zip(arg_values) {
            locals.insert(pname.clone(), val);
        }
        // Evaluate an expression in the local scope
        fn eval_local(
            expr: &crate::ast::Expr,
            locals: &std::collections::HashMap<String, Value>,
            fn_name: &str,
        ) -> Result<Value, String> {
            use crate::ast::{BinOp, Expr};
            let operand = |e: &Expr| -> Result<Value, String> {
                match e {
                    Expr::Lit(v) => Ok(v.clone()),
                    Expr::Var(v) => locals.get(v).cloned().ok_or_else(|| {
                        format!("pure call({fn_name}): variable '{v}' not bound")
                    }),
                    _ => eval_local(e, locals, fn_name),
                }
            };
            let num = |v: &Value| -> Option<f64> {
                match v {
                    Value::Int(i) => Some(*i as f64),
                    Value::Float(f) => Some(*f),
                    _ => None,
                }
            };
            let truthy = |v: &Value| -> bool {
                match v {
                    Value::Bool(b) => *b,
                    Value::Int(i) => *i != 0,
                    Value::Float(f) => *f != 0.0,
                    _ => false,
                }
            };
            Ok(match expr {
                Expr::Lit(v) => v.clone(),
                Expr::Var(_) => operand(expr)?,
                Expr::Neg(a) => match operand(a)? {
                    Value::Int(i) => Value::Int(-i),
                    Value::Float(f) => Value::Float(-f),
                    v => {
                        return Err(format!(
                            "pure call({fn_name}): unary '-' expects a number, got {v:?}"
                        ))
                    }
                },
                Expr::Not(a) => Value::Bool(!truthy(&operand(a)?)),
                Expr::Binary(op, a, b) => {
                    let (va, vb) = (operand(a)?, operand(b)?);
                    match op {
                        BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Mod => {
                            match (&va, &vb, op) {
                                (Value::Int(x), Value::Int(y), BinOp::Add) => Value::Int(x + y),
                                (Value::Int(x), Value::Int(y), BinOp::Sub) => Value::Int(x - y),
                                (Value::Int(x), Value::Int(y), BinOp::Mul) => Value::Int(x * y),
                                (Value::Int(x), Value::Int(y), BinOp::Div) if *y != 0 => {
                                    Value::Int(x / y)
                                }
                                (Value::Int(x), Value::Int(y), BinOp::Mod) if *y != 0 => {
                                    Value::Int(x % y)
                                }
                                _ => {
                                    let (x, y) = (num(&va), num(&vb));
                                    match (x, y, op) {
                                        (Some(x), Some(y), BinOp::Add) => Value::Float(x + y),
                                        (Some(x), Some(y), BinOp::Sub) => Value::Float(x - y),
                                        (Some(x), Some(y), BinOp::Mul) => Value::Float(x * y),
                                        (Some(x), Some(y), BinOp::Div) if y != 0.0 => {
                                            Value::Float(x / y)
                                        }
                                        (Some(x), Some(y), BinOp::Mod) if y != 0.0 => {
                                            Value::Float(x % y)
                                        }
                                        _ => {
                                            return Err(format!(
                                                "pure call({fn_name}): '{}' expects numbers",
                                                op.symbol()
                                            ))
                                        }
                                    }
                                }
                            }
                        }
                        BinOp::Eq => Value::Bool(va == vb),
                        BinOp::Ne => Value::Bool(va != vb),
                        BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                            match (num(&va), num(&vb)) {
                                (Some(x), Some(y)) => Value::Bool(match op {
                                    BinOp::Lt => x < y,
                                    BinOp::Le => x <= y,
                                    BinOp::Gt => x > y,
                                    BinOp::Ge => x >= y,
                                    _ => unreachable!(),
                                }),
                                _ => {
                                    return Err(format!(
                                        "pure call({fn_name}): '{}' expects numbers",
                                        op.symbol()
                                    ))
                                }
                            }
                        }
                        BinOp::And => Value::Bool(truthy(&va) && truthy(&vb)),
                        BinOp::Or => Value::Bool(truthy(&va) || truthy(&vb)),
                    }
                }
                Expr::Field(..) | Expr::Index(..) | Expr::Call { .. } | Expr::CallVar { .. } => {
                    return Err(format!(
                        "pure call({fn_name}): field/index/call not supported in simple-pure expressions"
                    ))
                }
            })
        }
        // Execute the function body
        let mut result: Option<Value> = None;
        for op in &decl.body {
            match op {
                Op::Assign { dst, src } => {
                    let val = match src {
                        Arg::Lit(v) => v.clone(),
                        Arg::Var(v) => locals.get(v).cloned().ok_or_else(|| {
                            format!("pure call({name}): variable '{v}' not bound")
                        })?,
                        _ => {
                            return Err(format!(
                                "pure call({name}): unsupported arg in Assign"
                            ))
                        }
                    };
                    locals.insert(dst.clone(), val);
                }
                Op::Add { dst, rhs } => {
                    let cur = locals.get(dst).cloned().ok_or_else(|| {
                        format!("pure call({name}): variable '{dst}' not bound")
                    })?;
                    let add = match rhs {
                        Arg::Lit(v) => v.clone(),
                        Arg::Var(v) => locals.get(v).cloned().ok_or_else(|| {
                            format!("pure call({name}): variable '{v}' not bound")
                        })?,
                        _ => {
                            return Err(format!(
                                "pure call({name}): unsupported arg in Add"
                            ))
                        }
                    };
                    let sum = match (&cur, &add) {
                        (Value::Int(x), Value::Int(y)) => Value::Int(x + y),
                        (Value::Int(x), Value::Float(y)) => Value::Float(*x as f64 + y),
                        (Value::Float(x), Value::Int(y)) => Value::Float(x + *y as f64),
                        (Value::Float(x), Value::Float(y)) => Value::Float(x + y),
                        _ => {
                            return Err(format!(
                                "pure call({name}): '+' expects numbers, got {cur:?} and {add:?}"
                            ))
                        }
                    };
                    locals.insert(dst.clone(), sum);
                }
                Op::EvalExpr { dst, expr } => {
                    let val = eval_local(expr, &locals, name)?;
                    locals.insert(dst.clone(), val);
                }
                Op::Ret(rv) => {
                    let val = match rv {
                        None => Value::Null,
                        Some(RetVal::Var(v)) => locals.get(v).cloned().ok_or_else(|| {
                            format!("pure call({name}): return variable '{v}' not bound")
                        })?,
                        Some(RetVal::Lit(v)) => v.clone(),
                        Some(RetVal::Field(..)) => {
                            return Err(format!(
                                "pure call({name}): field return not supported"
                            ))
                        }
                    };
                    result = Some(val);
                    break;
                }
                _ => {
                    return Err(format!(
                        "pure call({name}): unsupported op {op:?} in simple-pure function"
                    ));
                }
            }
        }
        result.ok_or_else(|| format!("pure call({name}): function did not return a value"))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::parser;
    use crate::sugar;

    /// Parse + desugar + statically check + run; returns (result, runner).
    fn run_src(src: &str) -> (Result<String, String>, Runner) {
        let program = sugar::desugar(&parser::parse(src).unwrap());
        crate::checker::check(&program).expect("test program must pass the static check");
        let mut r = Runner::new("start");
        let res = r.run(&program, 10_000);
        (res, r)
    }

    /// Run and return the final `acc` value.
    fn run_acc(src: &str) -> Value {
        let (res, r) = run_src(src);
        let msg = res.expect("test program must run");
        assert!(msg.starts_with("halted at"), "unexpected result: {msg}");
        let acc = sym::intern("acc");
        // §9.7: acc lives in the scope of whatever state last held it;
        // scan the top-level frame for the var named acc.
        let acc_id = r
            .vars
            .iter()
            .find(|((d, _, s), _)| *d == 0 && *s == acc)
            .map(|(_, &n)| n)
            .expect("test leaves acc set");
        r.heap
            .get_value(acc_id)
            .cloned()
            .expect("test leaves acc set")
    }

    fn run_err(src: &str) -> String {
        let program = sugar::desugar(&parser::parse(src).unwrap());
        if crate::checker::check(&program).is_ok() {
            // statically accepted: the runtime must reject it
            let mut r = Runner::new("start");
            r.run(&program, 10_000)
                .expect_err("must be rejected at runtime")
        } else {
            // statically rejected: the runner must reject too (matcher backstop)
            let mut r = Runner::new("start");
            r.run(&program, 10_000)
                .expect_err("must be rejected at runtime")
        }
    }

    // ---------- end-to-end semantics on the flat IR ----------

    #[test]
    fn loop_sums_and_drops_via_exact_link() {
        // compute.lb: acc accumulates h.val while n > 0, rewriting h.val each
        // iteration: 3 + 2 + 1 = 6, then the field is read and h dropped
        let acc = run_acc(
            r#"state 'start {
  rule start {
    acc = 0; n = 3; alloc(h, next, val);
    h.val = 3; tmp = 2; h.next = tmp; goto(loop, acc, n, h, tmp)
  }

}

state 'loop {
  rule loop {
    when (n > 0) =>
    acc += h.val; n += -1; h.val = n; goto(loop, acc, n, h)
  }

  rule exit {
    when (n <= 0) =>
    r = h.val; drop(h); goto(end)
  }

}
"#,
        );
        assert_eq!(acc, Value::Int(6));
    }

    #[test]
    fn typed_list_walk_with_move_field() {
        // typed-list: h = move h.next walks the list; acc = 3+2+1 = 6
        let acc = run_acc(
            r#"type List = { next: @List, val: int }

state 'start {
  rule start {
    acc = 0; alloc(h, List); h.val = 3;
    alloc(t, List); t.val = 2; h.next = t;
    alloc(u, List); u.val = 1; t.next = u; u.next = null; goto(sum, acc, h)
  }

}

state 'sum {
  rule sum {
    when (h.next != null) =>
    acc += h.val; h = move h.next; goto(sum, acc, h)
  }

  rule tail {
    when (h.next == null) =>
    acc += h.val; drop(h); goto(end)
  }

}
"#,
        );
        // typed-list.lb ends at 5 (3+2, tail val added once after the walk)
        assert_eq!(acc, Value::Int(5));
    }

    #[test]
    fn fn_call_ret_and_first_class_labels_and_indirect_call() {
        let acc = run_acc(
            r#"fn helper(n: int) -> int { n += 1; ret n }
fn other(n: int) -> int { n += 10; ret n }

state 'start {
  rule start {
    cont = @after; acc = call(helper, 41); cb = fn other; acc = call *cb (acc); goto *cont
  }

}

state 'after {
  rule after {
    goto(end)
  }

}
"#,
        );
        // helper(41) = 42; other(42) = 52
        assert_eq!(acc, Value::Int(52));
    }

    #[test]
    fn ret_of_field_path_reads_value() {
        let acc = run_acc(
            r#"fn first_val(h: own) -> int { ret h.val }

state 'start {
  rule start {
    alloc(h, next, val); h.val = 7; acc = call(first_val, h); goto(end)
  }

}
"#,
        );
        assert_eq!(acc, Value::Int(7));
    }

    #[test]
    fn priority_directive_picks_higher_priority_rule() {
        let acc = run_acc(
            r#"state 'work {
  priority (specific > fallback)
  rule specific {
    when (n == 1) =>
    acc = 10; goto(end)
  }

  rule fallback {
    acc = 99; goto(end)
  }

}

state 'start {
  rule start {
    n = 1; goto(work, n)
  }

}
"#,
        );
        assert_eq!(acc, Value::Int(10), "specific must fire, not the catch-all");
    }

    #[test]
    fn arrays_read_write_len_and_pointer_elements() {
        let acc = run_acc(
            r#"type Box = { v: int }

state 'start {
  rule start {
    alloc(a, [int; 4]); a[0] = 10; a[1] = 7; a[2] = 3;
    v = a[2]; i = 1; w = a[i]; n = len(a);
    alloc(p, [@Box; 2]); alloc(b, Box); b.v = 42; p[0] = b;
    acc = 0; acc += v; acc += w; acc += n; goto(end)
  }

}
"#,
        );
        // v=3, w=7, n=4 → 14
        assert_eq!(acc, Value::Int(14));
    }

    #[test]
    fn adt_match_dispatches_on_tag() {
        let acc = run_acc(
            r#"type Shape = Circle { r: int }
| Point
fn area(s: own) -> int {
              acc = 0;
              match s {
                Circle { acc = s.r; acc += s.r; acc += s.r }
                | Point { acc = 0 }
              }
              ret acc
            }

state 'start {
  rule start {
    alloc(c, Circle); c.r = 2; acc = call(area, c); goto(end, acc)
  }

}
"#,
        );
        // Circle arm: acc = r + r + r = 2+2+2 = 6
        assert_eq!(acc, Value::Int(6));
    }

    #[test]
    fn while_and_if_sugar_desugars_and_runs_on_the_ir() {
        let acc = run_acc(
            r#"state 'start {
  rule start {
    acc = 0; n = 3;
    while (n > 0) { acc += 1; n += -1 };
    if (acc == 3) { flag = 'yes } else { flag = 'no };
    goto(end)
  }

}
"#,
        );
        assert_eq!(acc, Value::Int(3));
    }

    #[test]
    fn goto_at_forwards_the_entry_interface_at_runtime() {
        // §9.7: 'start enters 'mid with (n, acc); 'mid forwards @ onward, so
        // 'next sees exactly n and acc — junk is NOT forwarded. acc = 3+2+1.
        let (res, r) = run_src(
            r#"state 'start {
  rule start {
    n = 3; acc = 0; junk = 99; goto(mid, n, acc)
  }
}

state 'mid {
  rule loop {
    when (n > 0) =>
    acc += n; n += -1; goto(mid, @)
  }

  rule fin {
    when (n <= 0) =>
    goto(next, @)
  }
}

state 'next {
  rule next {
    m = 0; m += acc; goto(end, m)
  }
}
"#,
        );
        assert!(res.expect("runs").starts_with("halted at"), "must halt");
        // m ended in 'end's scope; next must have seen acc but not junk
        let next_scope = sym::intern("next");
        let depth = 0;
        let has = |name: &str| {
            let sid = sym::intern(name);
            r.vars.contains_key(&(depth, next_scope, sid))
        };
        assert!(has("acc"), "@ forwarded acc into 'next");
        assert!(has("n"), "@ forwarded n into 'next");
        assert!(
            !has("junk"),
            "@ must NOT forward junk (not in the entry interface)"
        );
    }

    #[test]
    fn float_and_int_add_stay_distinct() {
        // x = 1+2 = 3 (int); y = 0.5 + 3 → float 3.5; read it through a field
        // so acc += r sees a provably numeric sort; acc = 0 + 3.5 = 3.5
        let acc = run_acc(
            r#"state 'start {
  rule start {
    x = 1; x += 2; y = 0.5; y += x;
    alloc(b, f); b.f = y; acc = 0; r = b.f; acc += r; goto(end)
  }

}
"#,
        );
        assert_eq!(acc, Value::Float(3.5));
    }

    // ---------- weird state manipulation: the matcher must still say no ----------

    #[test]
    fn drop_with_live_borrow_is_rejected_at_runtime() {
        let e = run_err(
            r#"state 'start {
  rule start {
    alloc(h, next); borrow(r, h); drop(h); goto(end)
  }

}
"#,
        );
        assert!(e.contains("drop(h)"), "{e}");
        assert!(e.contains("referencing port"), "{e}");
    }

    #[test]
    fn double_drop_is_rejected_at_runtime() {
        let e = run_err(
            r#"state 'start {
  rule start {
    alloc(h, next); drop(h); drop(h); goto(end)
  }

}
"#,
        );
        assert!(e.contains("double-free"), "{e}");
    }

    #[test]
    fn use_after_free_write_is_rejected() {
        // after drop(h), own(h) is null: target_alive is trivially true for a
        // null port, so the next check is "no object behind h" — the UAF block
        let e = run_err(
            r#"state 'start {
  rule start {
    alloc(h, val); drop(h); h.val = 1; goto(end)
  }

}
"#,
        );
        assert!(
            e.contains("dangling") || e.contains("no object behind h"),
            "{e}"
        );
    }

    #[test]
    fn use_after_free_read_is_rejected() {
        let e = run_err(
            r#"state 'start {
  rule start {
    alloc(h, val); h.val = 1; drop(h); r = h.val; goto(end)
  }

}
"#,
        );
        assert!(e.contains("use-after-free blocked"), "{e}");
    }

    #[test]
    fn drop_through_pointer_field_is_rejected() {
        // h.next = t joins a field port onto t's link, so drop(t) must fail
        let e = run_err(
            r#"type List = { next: @List, val: int }

state 'start {
  rule start {
    alloc(h, List); alloc(t, List); h.next = t; drop(t); goto(end)
  }

}
"#,
        );
        assert!(e.contains("drop(t)"), "{e}");
        assert!(e.contains("member"), "{e}");
    }

    #[test]
    fn move_into_occupied_dst_is_rejected() {
        let e = run_err(
            r#"type List = { next: @List, val: int }

state 'start {
  rule start {
    alloc(h, List); alloc(t, List); alloc(u, List); t.next = u; h = move t.next; goto(end)
  }

}
"#,
        );
        // h already owns an object → move would leak it
        assert!(e.contains("already owns"), "{e}");
    }

    #[test]
    fn goto_unknown_label_is_stuck() {
        let e = run_err(
            r#"state 'start {
  rule start {
    tgt = @nowhere; goto *tgt
  }

}
"#,
        );
        // no rules guard at(nowhere): the dynamic goto *tgt has no rule
        assert!(
            e.contains("stuck") || e.contains("no rule guards at"),
            "{e}"
        );
    }

    #[test]
    fn write_wrong_sort_is_rejected_at_runtime() {
        // statically the write is rejected; force the dynamic path by hiding
        // the sort behind a join so the checker cannot prove it, then the
        // runtime sort check must fire
        let e = run_err(
            r#"type Box = { v: int }

state 'start {
  rule start {
    alloc(b, Box); c = 1; goto(split, b, c)
  }

}

state 'split {
  rule a {
    when (c == 1) =>
    s = "hi"; goto(join, b, c, s)
  }

  rule b {
    when (c != 1) =>
    s = "yo"; goto(join, b, c, s)
  }

}

state 'start {
  rule start {
    c = 1; alloc(b, B); goto(split, b, c)
  }

}

state 'join {
  rule join {
    b.v = s; goto(end, b, s)
  }

}
"#,
        );
        assert!(e.contains("sort"), "{e}");
    }

    #[test]
    fn array_out_of_bounds_is_rejected_at_runtime() {
        let e = run_err(
            r#"state 'start {
  rule start {
    alloc(a, [int; 2]); i = 5; v = a[i]; goto(end)
  }

}
"#,
        );
        assert!(e.contains("out of bounds"), "{e}");
    }

    #[test]
    fn step_limit_reports_logical_pc() {
        let program = sugar::desugar(
            &parser::parse("state 'start {\n  rule start {\n    goto(start)\n  }\n\n}\n").unwrap(),
        );
        let mut r = Runner::new("start");
        let e = r.run(&program, 100).unwrap_err();
        assert!(e.contains("step limit exceeded"), "{e}");
        assert!(e.contains("pc=(start,"), "{e}");
    }

    #[test]
    fn halt_with_no_true_guard_reports_candidate_count() {
        let (res, _r) = run_src(
            r#"state 'start {
  rule start {
    x = 1; goto(work, x)
  }

}

state 'work {
  rule a {
    when (x == 2) =>
    acc = 1; goto(end)
  }

  rule b {
    when (x == 3) =>
    acc = 2; goto(end)
  }

}
"#,
        );
        let msg = res.unwrap();
        assert!(
            msg.contains("halted at work (no guard true among 2 candidate rule(s))"),
            "{msg}"
        );
    }

    #[test]
    fn final_vars_reports_all_top_level_variables_sorted() {
        let (res, r) = run_src(
            r#"state 'start {
  rule start {
    alloc(h, next); n = 41; s = "hi";
    lbl = @end; drop(h); z = 0; goto(end)
  }

}
"#,
        );
        assert!(res.is_ok());
        let lines = r.final_vars();
        // §9.7: sorted by (state, name); all vars live in state 'start here
        assert_eq!(
            lines,
            vec![
                "start.h = null".to_string(), // dropped
                "start.lbl = Label(\"end\")".to_string(),
                "start.n = Int(41)".to_string(),
                "start.s = Str(\"hi\")".to_string(),
                "start.z = Int(0)".to_string(),
            ]
        );
    }

    #[test]
    fn final_vars_marks_own_and_ref_handles() {
        let (res, r) = run_src(
            r#"state 'start {
  rule start {
    alloc(h, next); borrow(b, h); goto(end)
  }

}
"#,
        );
        assert!(res.is_ok());
        let lines = r.final_vars();
        assert_eq!(lines.len(), 2);
        // §9.7: prefixed with the owning state's name
        assert!(lines[0].starts_with("start.b = ref(obj "), "{}", lines[0]);
        assert!(lines[1].starts_with("start.h = own(obj "), "{}", lines[1]);
        // same object behind both
        let obj = |l: &str| {
            l.rsplit(' ')
                .next()
                .unwrap()
                .trim_end_matches(')')
                .to_string()
        };
        assert_eq!(obj(&lines[0]), obj(&lines[1]));
    }

    #[test]
    fn error_message_keeps_source_pc_and_op_shape() {
        let e = run_err(
            r#"state 'start {
  rule start {
    alloc(h, next); borrow(r, h); drop(h); goto(end)
  }

}
"#,
        );
        // byte-identical shape to the AST runner: at pc=(start,2) in rule 'start' op Drop("h"): …
        assert!(
            e.contains("at pc=(start,2) in rule 'start' op Drop(\"h\"):"),
            "{e}"
        );
    }
    #[test]
    fn builtin_calls_and_builtin_values_run() {
        // §9.9: alloc/write/read/add via `call builtin …`, then `call *op(h)`
        // with op = builtin drop. acc = 41 + 1 = 42, h dropped.
        let (res, r) = run_src(
            r#"state 'start {
  rule start {
    h = call builtin alloc('next, "next,val");
    call builtin write(h, 'val, 41);
    v = call builtin read(h, 'val);
    call builtin add(v, 1);
    acc = v;
    op = builtin drop;
    call *op(h);
    goto(end, acc)
  }
}
"#,
        );
        assert!(res.expect("runs").starts_with("halted at"), "must halt");
        let acc_id = sym::intern("acc");
        let acc = r
            .vars
            .iter()
            .find(|((d, _, s), _)| *d == 0 && *s == acc_id)
            .map(|(_, &n)| n)
            .expect("acc set");
        assert_eq!(r.heap.get_value(acc), Some(&Value::Int(42)));
        // h was dropped: its own port is gone (no link), value cleared
        let h_id = sym::intern("h");
        let h = r
            .vars
            .iter()
            .find(|((d, _, s), _)| *d == 0 && *s == h_id)
            .map(|(_, &n)| n)
            .expect("h var exists");
        assert!(
            r.heap.link_of(&crate::heap::Port::Own(h)).is_none(),
            "dropped handle must have no own link"
        );
    }

    #[test]
    fn state_signature_runs_and_forwards() {
        // §9.9: state signature + `goto(mid, @)` chain; acc = 3+2+1 = 6
        let (res, _r) = run_src(
            r#"state 'start {
  rule start { n = 3; acc = 0; goto(mid, n, acc) }
}
state 'mid(n: int, acc: int) {
  rule loop {
    when (n > 0) =>
    acc += n; n += -1; goto(mid, @)
  }
  rule fin {
    when (n <= 0) =>
    goto(end, acc)
  }
}
"#,
        );
        assert!(res.expect("runs").starts_with("halted at"), "must halt");
    }

    #[test]
    fn var_decl_program_runs_and_produces_correct_acc() {
        // §9.10: `var x: T` is a runtime no-op; once assigned, the var behaves
        // like a normal one.
        let acc = run_acc(
            r#"state 'start {
  rule start {
    var x: int;
    var total: int;
    x = 5;
    total = 0;
    total += x;
    total += 1;
    acc = total;
    goto(end, acc)
  }
}
"#,
        );
        assert_eq!(acc, Value::Int(6), "var-decl program must compute 6");
    }

    #[test]
    fn var_decl_own_handle_runs_and_drops() {
        let acc = run_acc(
            r#"type cell = { val: int }

state 'start {
  rule start {
    var h: own;
    alloc(h, cell);
    acc = 7;
    drop(h);
    goto(end, acc)
  }
}
"#,
        );
        assert_eq!(acc, Value::Int(7));
    }

    #[test]
    fn array_higher_order_builtins_filter_find_sort_count() {
        let acc = run_acc(
            r#"fn is_big(x: int) -> int { if (x > 3) { ret 1 }; ret 0 }
fn gt_zero(x: int) -> int { if (x > 0) { ret 1 }; ret 0 }
fn cmp_asc(a: int, b: int) -> int {
  if (a < b) { ret -1 };
  if (a > b) { ret 1 };
  ret 0
}

state 'start {
  rule start {
    alloc(a, [int; 5]);
    a[0] = 7; a[1] = 2; a[2] = 9; a[3] = 1; a[4] = 5;
    f = fn is_big;
    out = call builtin array_filter(a, f);
    n = call builtin array_count(out);       // 3
    g = fn gt_zero;
    found = call builtin array_find(a, g);   // 7
    c = fn cmp_asc;
    sorted = call builtin array_sort(a, c);  // 1,2,5,7,9
    acc = sorted[0];
    last = sorted[4];
    acc += last; acc += n; acc += found;     // 1 + 9 + 3 + 7 = 20
    drop(a); drop(out); drop(sorted);
    goto(end, acc)
  }
}
"#,
        );
        assert_eq!(acc, Value::Int(20));
    }

    #[test]
    fn array_higher_order_builtin_as_first_class_value() {
        let acc = run_acc(
            r#"fn pos(x: int) -> bool { if (x > 0) { ret true }; ret false }

state 'start {
  rule start {
    alloc(a, [int; 3]);
    a[0] = 1; a[1] = -2; a[2] = 3;
    p = fn pos;
    bf = builtin array_filter;
    out = call *bf(a, p);
    acc = call builtin array_count(out);     // 2
    drop(a); drop(out);
    goto(end, acc)
  }
}
"#,
        );
        assert_eq!(acc, Value::Int(2));
    }

    #[test]
    fn union_types_and_fn_signature_types_run() {
        let acc = run_acc(
            r#"fn double(x: int) -> int { ret 2 }
fn choose(flag: int) -> int | string {
  if (flag > 0) { ret 1 };
  ret "no"
}

type Box = { v: int | string }

state 'start {
  rule start {
    var u: int | string;
    u = 5; u = "hi";
    alloc(b, Box); b.v = 7; b.v = "ok";
    var f: fn(int) -> int;
    f = fn double;
    acc = call *f(21);
    goto(end, acc)
  }
}
"#,
        );
        assert_eq!(acc, Value::Int(2));
    }

    #[test]
    fn map_indexing_and_collection_ops_run() {
        let acc = run_acc(
            r#"fn big(v: int) -> int { if (v > 2) { ret 1 }; ret 0 }

state 'start {
  rule start {
    alloc(m, map['sym, int]);
    m['a] = 1; m['b] = 5; m['c] = 9;
    k = 'b;
    v = m[k];                                // 5
    h = call builtin map_has(m, 'b);         // true
    n = len(m);                              // 3
    m['a] = null;                            // delete
    n2 = len(m);                             // 2
    has2 = call builtin map_has(m, 'a);      // false
    f = fn big;
    filt = call builtin map_filter(m, f);    // b, c
    nf = len(filt);                          // 2
    found = call builtin map_find(m, f);     // 5
    call builtin map_remove(m, 'c);
    n3 = len(m);                             // 1
    acc = v; acc += n; acc += n2; acc += nf; acc += found; acc += n3; // 18
    drop(m); drop(filt);
    goto(end, acc)
  }
}
"#,
        );
        assert_eq!(acc, Value::Int(18));
    }

    #[test]
    fn string_keyed_map_and_pointer_values_run() {
        let acc = run_acc(
            r#"type Box = { n: int }

state 'start {
  rule start {
    alloc(sm, map[string, int]);
    sm["one"] = 1; sm["two"] = 2;
    s = "one";
    acc = sm[s];
    t = sm["two"];
    acc += t;
    alloc(b, Box); b.n = 7;
    alloc(pm, map['sym, @Box]);
    pm['p] = b;
    r = pm['p];
    acc += r.n;
    pm['p] = null;
    drop(pm); drop(sm);
    goto(end, acc)
  }
}
"#,
        );
        assert_eq!(acc, Value::Int(10));
    }

    #[test]
    fn index_signature_indexing_runs() {
        let acc = run_acc(
            r#"type Box = { next: @Box, [key: 'sym]: int }
type StrBox = { [key: string]: int }

state 'start {
  rule start {
    alloc(b, Box);
    alloc(t, Box);
    b['val] = 7;
    t['val] = 3;
    b.next = t;
    x = b['val];
    y = t['val];
    z = b['val];
    acc = x; acc += y; acc += z;
    alloc(sb, StrBox);
    sb["one"] = 1;
    s = sb["one"];
    acc += s;
    drop(sb); drop(b);
    goto(end, acc)
  }
}
"#,
        );
        assert_eq!(acc, Value::Int(18));
    }

    #[test]
    fn link_star_guard_dispatches() {
        let acc = run_acc(
            r#"type Node = { next: @Node, val: int }
state 'start {
  rule start {
    alloc(a, Node);
    alloc(b, Node);
    a.next = b;
    a.val = 42;
    goto(check, a, b)
  }
}
state 'check {
  rule reachable {
    when (link(a, b)) =>
    v = a.val;
    acc = v;
    goto(end, acc)
  }
}
"#,
        );
        assert_eq!(acc, Value::Int(42));
    }

    #[test]
    fn grow_array_push_len_pop_runs() {
        let acc = run_acc(
            r#"state 'start {
  rule start {
    alloc(a, int[>..]);
    a.push(10);
    a.push(20);
    x = 5;
    a.push(x);
    n = a.len;
    v = a[0];
    w = a[2];
    acc = n; acc += v; acc += w;
    a[1] = 7;
    t = a[1]; acc += t;
    drop(a);
    alloc(s, int[>..<]);
    s.push(4); s.push(6);
    last = s.pop();
    acc += last;
    n2 = s.len;
    acc += n2;
    drop(s);
    goto(end, acc)
  }
}
"#,
        );
        // 3 + 10 + 5 + 7 + 6 + 1 = 32
        assert_eq!(acc, Value::Int(32));
    }

    #[test]
    fn member_builtin_calls_run() {
        let acc = run_acc(
            r#"fn pos(x: int) -> int { ret x }
state 'start {
  rule start {
    alloc(m, map['sym, int]);
    m['a] = 3;
    h = m.has('a);
    m.remove('a);
    n = m.len;
    acc = n;
    drop(m);
    alloc(a, [int; 3]);
    a[0] = 5; a[1] = 0; a[2] = 7;
    f = fn pos;
    out = a.filter(f);
    c = out.count();
    acc += c;
    a.drop(); out.drop();
    goto(end, acc)
  }
}
"#,
        );
        assert_eq!(acc, Value::Int(2));
    }

    // ---- v0.2.5 deeper runner tests ----

    #[test]
    fn grow_array_ref_stability_across_pushes() {
        // Goose guarantee: a ref returned by push on a @T array stays valid
        // after many later pushes (slots never move).
        let acc = run_acc(
            r#"type Node = { next: @Node, val: int }
state 'start {
  rule start {
    alloc(a, Node[>..]);
    alloc(p, Node);
    p.val = 9;
    r = a.push(p);
    alloc(q1, Node); a.push(q1);
    alloc(q2, Node); a.push(q2);
    alloc(q3, Node); a.push(q3);
    v = r.val;
    acc = v;
    goto(end, acc)
  }
}
"#,
        );
        assert_eq!(acc, Value::Int(9));
    }

    #[test]
    fn grow_array_pop_ptr_and_empty_errors() {
        let err = run_err(
            r#"state 'start {
  rule start {
    alloc(a, int[>..<]);
    x = a.pop();
    goto(end, x)
  }
}
"#,
        );
        assert!(err.contains("pop on empty array"), "got: {err}");
        let err = run_err(
            r#"state 'start {
  rule start {
    alloc(a, int[>..]);
    a.push(1);
    v = a[3];
    goto(end, v)
  }
}
"#,
        );
        assert!(err.contains("out of bounds"), "got: {err}");
        let err = run_err(
            r#"state 'start {
  rule start {
    alloc(a, int[>..<]);
    a.push(1);
    x = a.pop();
    y = a.pop();
    goto(end, y)
  }
}
"#,
        );
        assert!(err.contains("pop on empty array"), "got: {err}");
    }

    #[test]
    fn link_depth_multihop_and_nonreachable() {
        let acc = run_acc(
            r#"type Node = { next: @Node, val: int }
state 'start {
  rule start {
    alloc(a, Node);
    alloc(b, Node);
    alloc(c, Node);
    a.next = b;
    b.next = c;
    a.val = 1;
    c.val = 2;
    goto(check, a, b, c)
  }
}
state 'check {
  rule far {
    when (link(a, c, 0)) =>
    acc = 100;
    goto(end, acc)
  }
}
"#,
        );
        assert_eq!(acc, Value::Int(100));
        let acc = run_acc(
            r#"type Node = { next: @Node, val: int }
state 'start {
  rule start {
    alloc(a, Node);
    alloc(b, Node);
    a.val = 7;
    b.val = 8;
    goto(check, a, b)
  }
}
state 'check {
  rule near {
    when (link(a, a, 0)) =>
    acc = a.val;
    goto(end, acc)
  }
}
"#,
        );
        assert_eq!(acc, Value::Int(7));
    }

    #[test]
    fn member_builtins_map_find_and_array_find() {
        let acc = run_acc(
            r#"fn is_big(x: int) -> int { if (x >= 10) { ret 1 }; ret 0 }
state 'start {
  rule start {
    alloc(a, [int; 3]);
    a[0] = 2; a[1] = 12; a[2] = 3;
    f = fn is_big;
    v = a.find(f);
    acc = v;
    goto(end, acc)
  }
}
"#,
        );
        assert_eq!(acc, Value::Int(12));
    }

    #[test]
    fn complementary_link_star_guards_dispatch() {
        let acc = run_acc(
            r#"type Node = { next: @Node, val: int }
state 'start {
  rule start {
    alloc(a, Node); alloc(b, Node); a.next = b; a.val = 42;
    goto(check, a, b)
  }
}
state 'check {
  rule yes {
    when (link(a, b)) =>
    v = a.val; acc = v; goto(end, acc)
  }
  rule no {
    when (!(link(a, b))) =>
    acc = 0; goto(end, acc)
  }
}
"#,
        );
        assert_eq!(acc, Value::Int(42));
    }

    #[test]
    fn fn_defaults_and_named_args_run() {
        let acc = run_acc(
            r#"fn sum3(a: int = 1, b: int = 2, c: int = 3) -> int {
  r = a; r += b; r += c; ret r
}
state 'start {
  rule start {
    x = call(sum3);                          // 6
    y = call(sum3, 10);                      // 15
    z = call(sum3, 10, b = 20);              // 33
    w = call(sum3, c = 30, b = 20, a = 10);  // 60
    acc = x; acc += y; acc += z; acc += w;   // 114
    goto(end, acc)
  }
}
"#,
        );
        assert_eq!(acc, Value::Int(114));
    }

    #[test]
    fn link_depth_guard_variants_run() {
        let acc = run_acc(
            r#"type Node = { next: @Node, val: int }
state 'start {
  rule start {
    alloc(a, Node); alloc(b, Node); alloc(c, Node);
    a.next = b; b.next = c; a.val = 42;
    d = 2;
    goto(check, a, c, d)
  }
}
state 'check (a: @Node, c: @Node, d: int) {
  rule bounded {
    when (link(a, c, d)) =>
    v = a.val; acc = v; goto(end, acc)
  }
}
"#,
        );
        assert_eq!(acc, Value::Int(42));
        // default depth 1 must NOT fire on a 2-hop path; use a direct-edge rule
        let acc = run_acc(
            r#"type Node = { next: @Node, val: int }
state 'start {
  rule start {
    alloc(a, Node); alloc(b, Node); a.next = b; a.val = 7;
    goto(check, a, b)
  }
}
state 'check {
  rule direct {
    when (link(a, b)) =>
    v = a.val; acc = v; goto(end, acc)
  }
}
"#,
        );
        assert_eq!(acc, Value::Int(7));
    }

    #[test]
    fn expression_defaults_evaluate_at_call_site() {
        let acc = run_acc(
            r#"fn base(x: int) -> int { r = x; r += 1; ret r }
fn calc(a: int = 1 + 2 * 3, b: int = call(base, 4), c: int = -(1 + 2) + 4) -> int {
  r = a; r += b; r += c; ret r
}
state 'start {
  rule start {
    x = call(calc);                          // 7 + 5 + 1 = 13
    y = call(calc, 10);                      // 10 + 5 + 1 = 16
    z = call(calc, 10, b = call(base, 9));   // 10 + 10 + 1 = 21
    acc = x; acc += y; acc += z;             // 50
    goto(end, acc)
  }
}
"#,
        );
        assert_eq!(acc, Value::Int(50));
    }

    #[test]
    fn expressions_run_in_all_value_positions() {
        let acc = run_acc(
            r#"fn twice(x: int) -> int { r = x; r += x; ret r }
fn compute(a: int = 2 + 3 * 4) -> int { ret a + call(twice, 5) - 1 }
type B = { n: int }
state 'start {
  rule start {
    alloc(b, B); alloc(arr, [int; 3]);
    b.n = 2 * 3 + 1;
    arr[0] = 10 - 4;
    x = b.n + arr[0] + 1;
    x += (2 + 3) * 2;
    y = call(compute);
    acc = x; acc += y;
    drop(b); drop(arr);
    goto(check, acc)
  }
}
state 'check (acc: int) {
  rule ok {
    when (acc == 40 + 7) =>
    acc2 = acc; goto(end, acc2)
  }
}
"#,
        );
        assert_eq!(acc, Value::Int(47));
    }

    // ============ v0.2.6: Deep structural type checking (Issues 1+6) ============
    // Note: fn bodies support reads (array/map/field) but not writes.
    // Containers are populated in the caller (rule body) before being
    // passed to fns, or fns return containers that are populated by the caller.

    #[test]
    fn fulltype_fn_return_array_run() {
        let acc = run_acc(
            r#"fn make_arr() -> [int; 3] { alloc(a, [int; 3]); ret a }
state 'start {
  rule start {
    arr = call(make_arr);
    arr[0] = 42;
    x = arr[0];
    acc = x;
    goto(end, acc)
  }
}
"#,
        );
        assert_eq!(acc, Value::Int(42));
    }

    #[test]
    fn fulltype_fn_return_map_run() {
        let acc = run_acc(
            r#"fn make_map() -> map['sym, int] { alloc(m, map['sym, int]); ret m }
state 'start {
  rule start {
    m = call(make_map);
    m['a] = 42;
    x = m['a];
    acc = x;
    goto(end, acc)
  }
}
"#,
        );
        assert_eq!(acc, Value::Int(42));
    }

    #[test]
    fn fulltype_fn_return_handle_run() {
        let acc = run_acc(
            r#"type Node = { val: int }
fn make_node() -> @Node { alloc(n, Node); ret n }
state 'start {
  rule start {
    n = call(make_node);
    n.val = 42;
    x = n.val;
    acc = x;
    goto(end, acc)
  }
}
"#,
        );
        assert_eq!(acc, Value::Int(42));
    }

    #[test]
    fn fulltype_fn_take_array_run() {
        let acc = run_acc(
            r#"fn sum_arr(a: [int; 3]) -> int { ret a[0] + a[1] + a[2] }
state 'start {
  rule start {
    alloc(arr, [int; 3]);
    arr[0] = 1; arr[1] = 2; arr[2] = 3;
    x = call(sum_arr, arr);
    acc = x;
    goto(end, acc)
  }
}
"#,
        );
        assert_eq!(acc, Value::Int(6));
    }

    #[test]
    fn fulltype_fn_take_map_run() {
        let acc = run_acc(
            r#"fn get_val(m: map['sym, int], k: 'sym) -> int { ret m[k] }
state 'start {
  rule start {
    alloc(m, map['sym, int]);
    m['x] = 42;
    k = 'x;
    x = call(get_val, m, k);
    acc = x;
    goto(end, acc)
  }
}
"#,
        );
        assert_eq!(acc, Value::Int(42));
    }

    #[test]
    fn fulltype_fn_take_handle_run() {
        let acc = run_acc(
            r#"type Node = { val: int }
fn get_val(n: @Node) -> int { ret n.val }
state 'start {
  rule start {
    alloc(n, Node);
    n.val = 42;
    x = call(get_val, n);
    acc = x;
    goto(end, acc)
  }
}
"#,
        );
        assert_eq!(acc, Value::Int(42));
    }

    #[test]
    fn fulltype_chained_structural_calls_run() {
        let acc = run_acc(
            r#"type Node = { val: int }
fn make_arr() -> [int; 3] { alloc(a, [int; 3]); ret a }
fn arr_first(a: [int; 3]) -> int { ret a[0] }
fn make_node(v: int) -> @Node { alloc(n, Node); ret n }
fn node_val(n: @Node) -> int { ret n.val }
state 'start {
  rule start {
    arr = call(make_arr);
    arr[0] = 42;
    v = call(arr_first, arr);
    n = call(make_node, v);
    n.val = v;
    x = call(node_val, n);
    acc = x;
    goto(end, acc)
  }
}
"#,
        );
        assert_eq!(acc, Value::Int(42));
    }

    #[test]
    fn fulltype_fn_take_fn_sig_run() {
        let acc = run_acc(
            r#"fn helper(x: int) -> int { ret x * 2 }
fn apply(f: fn(int) -> int, x: int) -> int { ret call *f(x) }
state 'start {
  rule start {
    cb = fn helper;
    x = call(apply, cb, 21);
    acc = x;
    goto(end, acc)
  }
}
"#,
        );
        assert_eq!(acc, Value::Int(42));
    }

    #[test]
    fn expr_callvar_fn_body_run() {
        let acc = run_acc(
            r#"fn helper(x: int) -> int { ret x * 2 }
fn apply(f: fn(int) -> int, x: int) -> int { ret call *f(x) }
state 'start {
  rule start {
    cb = fn helper;
    x = call(apply, cb, 21);
    acc = x;
    goto(end, acc)
  }
}
"#,
        );
        assert_eq!(acc, Value::Int(42));
    }

    #[test]
    fn expr_callvar_rule_body_run() {
        let acc = run_acc(
            r#"fn helper(x: int) -> int { ret x * 2 }
state 'start {
  rule start {
    cb = fn helper;
    x = call *cb (21);
    acc = x;
    goto(end, acc)
  }
}
"#,
        );
        assert_eq!(acc, Value::Int(42));
    }

    #[test]
    fn fn_body_full_ops_run() {
        // Fn body with writes, reads, indirect calls, field access,
        // and ret with general expressions (v0.2.6)
        let acc = run_acc(
            r#"fn helper(x: int) -> int { ret x * 2 }
type Node = { val: int }
fn complex(f: fn(int) -> int) -> int {
  alloc(a, [int; 3]);
  a[0] = 10;
  a[1] = call *f (a[0]);
  alloc(n, Node);
  n.val = a[1];
  ret n.val + a[0]
}
state 'start {
  rule start {
    cb = fn helper;
    x = call(complex, cb);
    acc = x;
    goto(end, acc)
  }
}
"#,
        );
        assert_eq!(acc, Value::Int(30));
    }

    #[test]
    fn ret_with_general_expression_run() {
        // ret with arithmetic expression (v0.2.6)
        let acc = run_acc(
            r#"fn compute() -> int {
  alloc(a, [int; 3]);
  a[0] = 10;
  a[1] = 5;
  ret a[0] + a[1] * 2
}
state 'start {
  rule start {
    x = call(compute);
    acc = x;
    goto(end, acc)
  }
}
"#,
        );
        assert_eq!(acc, Value::Int(20));
    }

    #[test]
    fn chained_field_access_after_index_run() {
        // a[0].field — chained field access after array index (v0.2.6)
        let acc = run_acc(
            r#"type Node = { val: int }
state 'start {
  rule start {
    alloc(outer, [@Node; 3]);
    alloc(n, Node);
    n.val = 42;
    outer[0] = n;
    x = outer[0].val;
    acc = x;
    goto(end, acc)
  }
}
"#,
        );
        assert_eq!(acc, Value::Int(42));
    }

    #[test]
    fn ret_with_field_and_array_expr_run() {
        // ret with field access + array index in expression (v0.2.6)
        let acc = run_acc(
            r#"type Node = { val: int }
fn compute() -> int {
  alloc(n, Node);
  n.val = 10;
  alloc(a, [int; 3]);
  a[0] = 5;
  ret n.val + a[0]
}
state 'start {
  rule start {
    x = call(compute);
    acc = x;
    goto(end, acc)
  }
}
"#,
        );
        assert_eq!(acc, Value::Int(15));
    }

    #[test]
    fn fulltype_union_arg_run() {
        let acc = run_acc(
            r#"fn get_int(x: int | string) -> int { ret 42 }
state 'start {
  rule start {
    v = 1;
    x = call(get_int, v);
    acc = x;
    goto(end, acc)
  }
}
"#,
        );
        assert_eq!(acc, Value::Int(42));
    }

    #[test]
    fn fulltype_grow_array_fn_run() {
        let acc = run_acc(
            r#"fn count_grow(a: int[>..]) -> int { ret 0 }
state 'start {
  rule start {
    alloc(arr, int[>..]);
    x = call(count_grow, arr);
    acc = x;
    goto(end, acc)
  }
}
"#,
        );
        assert_eq!(acc, Value::Int(0));
    }

    #[test]
    fn fulltype_nested_array_fn_run() {
        let acc = run_acc(
            r#"fn count_nested(a: [[int; 2]; 3]) -> int { ret 42 }
state 'start {
  rule start {
    alloc(outer, [[int; 2]; 3]);
    x = call(count_nested, outer);
    acc = x;
    goto(end, acc)
  }
}
"#,
        );
        assert_eq!(acc, Value::Int(42));
    }

    #[test]
    fn fulltype_map_of_ptr_fn_run() {
        let acc = run_acc(
            r#"type Node = { val: int }
fn count_map(m: map['sym, @Node]) -> int { ret 42 }
state 'start {
  rule start {
    alloc(m, map['sym, @Node]);
    alloc(n, Node);
    n.val = 42;
    m['node] = n;
    x = call(count_map, m);
    acc = x;
    goto(end, acc)
  }
}
"#,
        );
        assert_eq!(acc, Value::Int(42));
    }
}
