//! Comptime path specialization (v0.2).
//!
//! This pass computes a dispatch plan once, before the program runs:
//!
//! 1. **Literal-fact fixpoint** over the goto CFG (keep-if-equal at joins)
//!    decides which guards can fire at each label.
//! 2. **Z3 dead-branch elimination**: a guard proven unsatisfiable under the
//!    incoming facts is pruned (stronger than literal-only pruning).
//! 3. **Direct dispatch**: when one candidate remains with a statically true
//!    guard, guard evaluation and priority sorting are skipped entirely.
//! 4. **Static indirect control flow**: `goto *x` / `call *x` become direct
//!    `goto` / `call` when `x` holds a compile-time constant label/fn.
//! 5. **Priority-ordered dispatch with CSE**: remaining labels are evaluated
//!    in compile-time priority order (stop at the first true rule) and shared
//!    guard atoms are evaluated only once per step.
//! 6. **Pinned selection**: a rule that cannot write any variable its guard
//!    (or a competing guard) reads keeps its selection for the whole rule body.
//!
//! Safety is never weakened: `drop`/`borrow`/field checks still run in the
//! runtime matcher (§2). Unknown values, joins at ⊤ and indirect flow with no
//! static target all fall back to the ordinary dynamic path.

use crate::ast::*;
use crate::checker::guard_satisfiable;
use crate::opt::ProgramIndex;
use std::collections::{HashMap, HashSet, VecDeque};

/// Variables with a statically known literal value.
#[derive(Debug, Default, Clone, PartialEq)]
pub struct Facts {
    pub lit: HashMap<String, Value>,
}

/// (label, rule, op index) → statically resolved indirect control-flow op.
type IndirectTargets = HashMap<(String, String, usize), Op>;

/// Dispatch decisions computed once from the desugared program.
#[derive(Debug, Default)]
pub struct CompiledPlan {
    /// Labels whose candidate set was pruned by comptime facts.
    live: HashMap<String, Vec<usize>>,
    /// Labels whose dispatch is fully decided: one rule, guard statically true.
    fixed: HashMap<String, usize>,
    /// Priority-sorted candidate indices for labels still decided at runtime.
    dispatch: HashMap<String, Vec<usize>>,
    /// (label, rule name, op index) → statically resolved replacement op.
    indirect: HashMap<(String, String, usize), Op>,
    /// (label, rule name) whose selection can be reused across its ops.
    pinned: HashSet<(String, String)>,
}

impl CompiledPlan {
    /// Analyze `program` and build the dispatch plan.
    pub fn build(program: &Program) -> Self {
        let index = ProgramIndex::new(program);
        let (facts, indirect) = analyze(program);
        let mut live = HashMap::new();
        let mut fixed = HashMap::new();
        let mut dispatch = HashMap::new();
        let mut pinned = HashSet::new();

        for (label, idxs) in candidates_by_label(program) {
            let assumptions: Vec<(String, Value)> = match facts.get(&label) {
                Some(f) => f.lit.iter().map(|(k, v)| (k.clone(), v.clone())).collect(),
                None => Vec::new(),
            };
            let mut possible = Vec::new();
            let mut knowingly_true = Vec::new();
            for i in idxs {
                let r = &program.rules[i];
                let truth = guard_truth(&r.guard, &label, &facts);
                if truth == Some(false) || !guard_satisfiable(&r.guard, &assumptions) {
                    continue; // proven dead at this label — prune
                }
                possible.push(i);
                if truth == Some(true) {
                    knowingly_true.push(i);
                }
            }
            // Defensive: if every guard was proven false, keep the original
            // candidates — never change behaviour on a contradictory analysis.
            if possible.is_empty() {
                continue;
            }
            let mut ordered = possible.clone();
            ordered.sort_by_key(|&i| index.priority_of(&label, &program.rules[i].name));
            dispatch.insert(label.clone(), ordered);

            if let [only] = possible.as_slice()
                && knowingly_true.contains(only)
            {
                fixed.insert(label.clone(), *only);
            }
            for &i in &possible {
                if can_pin(&program.rules[i], &label, program) {
                    pinned.insert((label.clone(), program.rules[i].name.clone()));
                }
            }
            live.insert(label, possible);
        }

        Self {
            live,
            fixed,
            dispatch,
            indirect,
            pinned,
        }
    }

    // --- whole-table accessors (the bytecode runner re-keys these to
    // interned u32 ids once, instead of string-keyed probes per step) ---

    /// Rule index whose dispatch is fully decided at comptime, if any.
    #[cfg(test)]
    pub fn fixed_rule(&self, label: &str) -> Option<usize> {
        self.fixed.get(label).copied()
    }

    /// Pruned candidate indices, if facts were known at this label.
    #[cfg(test)]
    pub fn live_rules(&self, label: &str) -> Option<&[usize]> {
        self.live.get(label).map(Vec::as_slice)
    }

    /// Candidates in firing order (highest priority first, stable source order
    /// for ties) for labels still decided at runtime.
    #[cfg(test)]
    #[allow(dead_code)] // exercised indirectly via the whole-table accessor
    pub fn dispatch_order(&self, label: &str) -> Option<&[usize]> {
        self.dispatch.get(label).map(Vec::as_slice)
    }

    /// Statically resolved replacement for an indirect control-flow op.
    #[cfg(test)]
    pub fn replacement_op(&self, label: &str, rule: &str, opidx: usize) -> Option<&Op> {
        self.indirect
            .get(&(label.to_string(), rule.to_string(), opidx))
    }

    /// Can this rule's selection be reused across its whole effect?
    #[cfg(test)]
    pub fn is_pinned(&self, label: &str, rule: &str) -> bool {
        self.pinned.contains(&(label.to_string(), rule.to_string()))
    }

    /// All fixed dispatches: label -> rule index.
    pub fn fixed_all(&self) -> &HashMap<String, usize> {
        &self.fixed
    }

    /// All pruned candidate lists: label -> rule indices.
    pub fn live_all(&self) -> &HashMap<String, Vec<usize>> {
        &self.live
    }

    /// All firing orders: label -> rule indices in priority order.
    pub fn dispatch_all(&self) -> &HashMap<String, Vec<usize>> {
        &self.dispatch
    }

    /// All pinned selections: (label, rule name).
    pub fn pinned_all(&self) -> &HashSet<(String, String)> {
        &self.pinned
    }

    /// All statically resolved indirect ops: (label, rule, op) -> replacement.
    pub fn repl_all(&self) -> &IndirectTargets {
        &self.indirect
    }
}

/// First `at(label)` in a guard; desugaring always puts it first.
fn guard_label(g: &Guard) -> Option<&str> {
    match g {
        Guard::At(l) => Some(l),
        Guard::And(a, _) => guard_label(a),
        _ => None,
    }
}

fn candidates_by_label(program: &Program) -> HashMap<String, Vec<usize>> {
    let mut out: HashMap<String, Vec<usize>> = HashMap::new();
    for (i, r) in program.rules.iter().enumerate() {
        if let Some(l) = guard_label(&r.guard) {
            out.entry(l.to_string()).or_default().push(i);
        }
    }
    out
}

/// Three-valued static evaluation of a guard at `label` under the facts map.
fn guard_truth(g: &Guard, label: &str, all: &HashMap<String, Facts>) -> Option<bool> {
    guard_truth_in(g, label, all.get(label)?)
}

/// Like `guard_truth`, but with the facts already resolved for the label.
fn guard_truth_in(g: &Guard, label: &str, facts: &Facts) -> Option<bool> {
    match g {
        Guard::At(l) => Some(l == label),
        Guard::And(a, b) => match (
            guard_truth_in(a, label, facts),
            guard_truth_in(b, label, facts),
        ) {
            (Some(false), _) | (_, Some(false)) => Some(false),
            (Some(true), Some(true)) => Some(true),
            _ => None,
        },
        Guard::Not(inner) => guard_truth_in(inner, label, facts).map(|v| !v),
        Guard::Eq(v, val) => facts.lit.get(v).map(|x| x == val),
        Guard::Ne(v, val) => facts.lit.get(v).map(|x| x != val),
        Guard::EqExpr(..) | Guard::NeExpr(..) | Guard::CmpExpr(..) => None,
        Guard::Cmp(v, op, n) => facts.lit.get(v).and_then(|x| {
            let (cur, rhs) = (x.as_num()?, n.as_num()?);
            Some(match op {
                CmpOp::Lt => cur < rhs,
                CmpOp::Le => cur <= rhs,
                CmpOp::Gt => cur > rhs,
                CmpOp::Ge => cur >= rhs,
            })
        }),
        // Var-to-var comparisons depend on two runtime values (and nullness /
        // ADT tags are heap state), so no static truth is available.
        Guard::CmpVar(_, _, _) | Guard::IsNull(_) | Guard::NotNull(_) | Guard::IsCtor(_, _) => None,
        // link(x, y) is heap reachability — no static truth
        Guard::Link(..) => None,
    }
}

/// Variables and dotted field paths read by a guard.
/// Collect variables read by an expression (for guard RHS expressions).
fn expr_reads(e: &crate::ast::Expr, vars: &mut HashSet<String>) {
    use crate::ast::Expr;
    match e {
        Expr::Lit(_) => {}
        Expr::Var(v) => {
            vars.insert(v.clone());
        }
        Expr::Field(base, _) | Expr::Index(base, _) => {
            expr_reads(base, vars);
        }
        Expr::Call { args, .. } | Expr::CallVar { args, .. } => {
            for a in args {
                expr_reads(a, vars);
            }
        }
        Expr::Neg(a) | Expr::Not(a) => expr_reads(a, vars),
        Expr::Binary(_, a, b) => {
            expr_reads(a, vars);
            expr_reads(b, vars);
        }
    }
}

fn guard_reads(g: &Guard, vars: &mut HashSet<String>, fields: &mut HashSet<String>) {
    match g {
        Guard::At(_) => {}
        Guard::And(a, b) => {
            guard_reads(a, vars, fields);
            guard_reads(b, vars, fields);
        }
        Guard::Not(inner) => guard_reads(inner, vars, fields),
        Guard::Eq(v, _) | Guard::Ne(v, _) | Guard::Cmp(v, _, _) | Guard::IsCtor(v, _) => {
            vars.insert(v.clone());
        }
        Guard::EqExpr(v, e) | Guard::NeExpr(v, e) | Guard::CmpExpr(v, _, e) => {
            vars.insert(v.clone());
            // v0.2.6 audit fix: also collect vars read by the RHS expression
            expr_reads(e, vars);
        }
        Guard::Link(x, y, depth) => {
            vars.insert(x.clone());
            vars.insert(y.clone());
            if let Some(crate::ast::LinkDepth::Var(v)) = depth {
                vars.insert(v.clone());
            }
        }
        Guard::CmpVar(v, _, w) => {
            vars.insert(v.clone());
            vars.insert(w.clone());
        }
        Guard::IsNull(p) | Guard::NotNull(p) => {
            vars.insert(p.split('.').next().unwrap_or(p).to_string());
            if p.contains('.') {
                fields.insert(p.clone());
            }
        }
    }
}

/// Variables and dotted field paths written by an effect.
fn effect_writes(effects: &[Op], vars: &mut HashSet<String>, fields: &mut HashSet<String>) {
    for op in effects {
        match op {
            Op::Move(dst, src) => {
                vars.insert(dst.clone());
                vars.insert(src.clone()); // src becomes null
            }
            // v0.2.6 audit fix: complete the write set. All ops that bind
            // a destination var must be listed here.
            Op::Assign { dst: v, .. }
            | Op::Add { dst: v, .. }
            | Op::Read(v, _, _)
            | Op::MoveField(v, _, _)
            | Op::Alloc2(v, _)
            | Op::AllocTyped(v, _)
            | Op::AllocTypedCtor(v, _)
            | Op::Drop(v)
            | Op::Borrow(v, _)
            | Op::Declare(v, _, _)
            | Op::EvalExpr { dst: v, .. }
            | Op::ArrayRead { dst: v, .. }
            | Op::ArrayLen { dst: v, .. }
            | Op::GrowPop { dst: v, .. }
            | Op::ArrayFilter { dst: v, .. }
            | Op::ArrayFind { dst: v, .. }
            | Op::ArraySort { dst: v, .. }
            | Op::ArrayCount { dst: v, .. }
            | Op::AllocMap(v, _, _)
            | Op::MapHas { dst: v, .. }
            | Op::MapFind { dst: v, .. }
            | Op::MapFilter { dst: v, .. } => {
                vars.insert(v.clone());
            }
            Op::Call { dst: Some(v), .. } | Op::CallVar { dst: Some(v), .. } => {
                vars.insert(v.clone());
            }
            Op::GrowPush { dst: Some(v), .. } => {
                vars.insert(v.clone());
            }
            Op::Write {
                obj: dst, path: f, ..
            }
            | Op::WriteNull(dst, f) => {
                vars.insert(dst.clone());
                fields.insert(format!("{}.{}", dst, f.rsplit('.').next().unwrap_or(f)));
            }
            // Array writes modify the array's elements — conservatively
            // mark the array var as written.
            Op::ArrayWrite { arr, .. }
            | Op::ArrayWriteNull { arr, .. } => {
                vars.insert(arr.clone());
            }
            // Recurse into nested blocks
            Op::If { then, els, .. } => {
                effect_writes(then, vars, fields);
                effect_writes(els, vars, fields);
            }
            Op::While { body, .. } => effect_writes(body, vars, fields),
            _ => {}
        }
    }
}

/// A selection can be pinned only when no guard at this label can change while
/// the rule runs: no read variable or field is written by the effect.
fn can_pin(rule: &Rule, label: &str, program: &Program) -> bool {
    let mut reads_v = HashSet::new();
    let mut reads_f = HashSet::new();
    for r in program
        .rules
        .iter()
        .filter(|r| guard_label(&r.guard) == Some(label))
    {
        guard_reads(&r.guard, &mut reads_v, &mut reads_f);
    }
    let mut writes_v = HashSet::new();
    let mut writes_f = HashSet::new();
    effect_writes(&rule.effect, &mut writes_v, &mut writes_f);
    reads_v.is_disjoint(&writes_v) && reads_f.is_disjoint(&writes_f)
}

/// Keep-if-equal join: a variable survives only with the same value on every
/// incoming path (⊤ otherwise). This is what makes pruning sound at merges.
fn join(a: &Facts, b: &Facts) -> Facts {
    let mut lit = HashMap::new();
    for (k, v) in &a.lit {
        if b.lit.get(k) == Some(v) {
            lit.insert(k.clone(), v.clone());
        }
    }
    Facts { lit }
}

#[derive(Default)]
struct Transfer {
    /// Direct `goto` targets for fact propagation.
    targets: Vec<String>,
    /// Per-op resolution: `None` clears a stale resolution on later visits.
    indirect_actions: Vec<(usize, Option<Op>)>,
}

/// Apply a rule's effects to the facts, collecting control-flow information.
fn transfer(program: &Program, effects: &[Op], facts: &mut Facts) -> Transfer {
    let mut out = Transfer::default();
    for (opidx, op) in effects.iter().enumerate() {
        match op {
            Op::Assign { dst, src } => match src {
                Arg::Lit(val) => {
                    facts.lit.insert(dst.clone(), val.clone());
                }
                Arg::Var(src) => {
                    if let Some(v) = facts.lit.remove(src) {
                        facts.lit.insert(dst.clone(), v);
                    } else {
                        facts.lit.remove(dst);
                    }
                }
                _ => {
                    facts.lit.remove(dst);
                }
            },
            Op::Move(dst, src) => {
                facts.lit.remove(src);
                facts.lit.remove(dst);
            }
            Op::Goto(l, args) => {
                out.targets.push(l.clone());
                // §9.7: entering a state clears literal facts except the passed
                // vars — `*` (Arg::All) keeps everything.
                if args
                    .iter()
                    .any(|a| matches!(a, Arg::All | Arg::SameAsEntry))
                {
                    // whole scope / same-as-entry passes: keep all literal facts
                } else {
                    let keep: std::collections::HashSet<&String> = args
                        .iter()
                        .filter_map(|a| match a {
                            Arg::Var(v) => Some(v),
                            Arg::Lit(_)
                            | Arg::Named(..)
                            | Arg::Expr(..)
                            | Arg::All
                            | Arg::SameAsEntry => None,
                        })
                        .collect();
                    facts.lit.retain(|k, _| keep.contains(k));
                }
            }
            Op::GotoVar(x) => {
                if let Some(Value::Label(l)) = facts.lit.get(x) {
                    out.indirect_actions
                        .push((opidx, Some(Op::Goto(l.clone(), vec![]))));
                    out.targets.push(l.clone());
                } else {
                    out.indirect_actions.push((opidx, None));
                }
            }
            Op::CallVar { var, args, dst } => {
                if let Some(Value::Fn(f)) = facts.lit.get(var) {
                    if program.fns.iter().any(|d| &d.name == f) {
                        out.indirect_actions.push((
                            opidx,
                            Some(Op::Call {
                                name: f.clone(),
                                args: args.clone(),
                                dst: dst.clone(),
                            }),
                        ));
                    } else {
                        out.indirect_actions.push((opidx, None));
                    }
                } else {
                    out.indirect_actions.push((opidx, None));
                }
                for a in args {
                    if let Arg::Var(a) = a {
                        facts.lit.remove(a);
                    }
                }
                if let Some(d) = dst {
                    facts.lit.remove(d);
                }
            }
            Op::Call { args, dst, .. } => {
                // Arguments move and the result is unknown at comptime.
                for a in args {
                    if let Arg::Var(a) = a {
                        facts.lit.remove(a);
                    }
                }
                if let Some(d) = dst {
                    facts.lit.remove(d);
                }
            }
            // These make a variable's value unknown. `Add` is deliberately
            // *not* folded: in a loop its value changes indefinitely, which
            // would prevent the fixpoint from converging.
            Op::Add { dst: v, .. }
            | Op::Read(v, _, _)
            | Op::MoveField(v, _, _)
            | Op::Alloc2(v, _)
            | Op::AllocTyped(v, _)
            | Op::AllocTypedCtor(v, _)
            | Op::AllocArray(v, _)
            | Op::AllocGrow(v, _)
            | Op::AllocMap(v, _, _)
            | Op::Drop(v) => {
                facts.lit.remove(v);
            }
            Op::EvalExpr { dst, .. }
            | Op::ArrayLen { dst, .. }
            | Op::ArrayRead { dst, .. }
            | Op::ArrayFilter { dst, .. }
            | Op::ArrayFind { dst, .. }
            | Op::GrowPop { dst, .. }
            | Op::ArraySort { dst, .. }
            | Op::ArrayCount { dst, .. }
            | Op::MapHas { dst, .. }
            | Op::MapFind { dst, .. } => {
                facts.lit.remove(dst);
            }
            Op::GrowPush { dst: Some(d), .. } => {
                facts.lit.remove(d);
            }
            Op::GrowPush { dst: None, .. }
            | Op::ArrayWrite { .. }
            | Op::ArrayWriteNull { .. }
            | Op::MapRemove { .. }
            | Op::MapFilter { .. } => {}
            // indirect control flow / calls without a static target carry no
            // facts; field writes don't change scalar literal facts.
            Op::Ret(_)
            | Op::Borrow(_, _)
            | Op::Write { .. }
            | Op::WriteNull(_, _)
            | Op::Declare(_, _, _)
            | Op::If { .. }
            | Op::While { .. }
            | Op::Match { .. }
            | Op::AddFieldConstOp(..)
            | Op::SetLit(..)
            | Op::CopyVar(..)
            | Op::AddLit(..)
            | Op::AddVarOp(..)
            | Op::WriteVar(..)
            | Op::WriteLitOp(..)
            | Op::WriteNullOp(..)
            | Op::ArrayWriteVar { .. }
            | Op::ArrayWriteLitOp { .. }
            | Op::ArrayWriteNullOp { .. } => {}
        }
    }
    out
}

fn analyze(program: &Program) -> (HashMap<String, Facts>, IndirectTargets) {
    let by_label = candidates_by_label(program);
    // v0.2.2: `rule start` is required (parser-enforced) and lives in
    // `state 'start`; the fallbacks only guard hand-built test programs.
    let entry = program
        .rules
        .iter()
        .find(|r| r.name == "start")
        .map(|r| r.name.clone())
        .or_else(|| program.rules.first().map(|r| r.name.clone()))
        .unwrap_or_else(|| "end".to_string());

    let mut states: HashMap<String, Facts> = HashMap::new();
    states.insert(entry.clone(), Facts::default());
    let mut indirect: IndirectTargets = HashMap::new();
    let mut work = VecDeque::from([entry]);
    let mut iter = 0;
    while let Some(label) = work.pop_front() {
        iter += 1;
        if iter > 10_000 {
            break; // defensive: the lattice is finite, but don't hang on bugs
        }
        let Some(in_facts) = states.get(&label).cloned() else {
            continue;
        };
        for &ri in by_label.get(&label).map(Vec::as_slice).unwrap_or(&[]) {
            let rule = &program.rules[ri];
            let mut out = in_facts.clone();
            let t = transfer(program, &rule.effect, &mut out);
            for (opidx, resolved) in t.indirect_actions {
                let key = (label.clone(), rule.name.clone(), opidx);
                match resolved {
                    Some(op) => {
                        indirect.insert(key, op);
                    }
                    None => {
                        indirect.remove(&key);
                    }
                }
            }
            for target in t.targets {
                let merged = match states.get(&target) {
                    None => out.clone(),
                    Some(old) => join(old, &out),
                };
                if states.get(&target) != Some(&merged) {
                    states.insert(target.clone(), merged);
                    if !work.contains(&target) {
                        work.push_back(target);
                    }
                }
            }
        }
    }
    (states, indirect)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::parser;
    use crate::sugar;

    fn compile(src: &str) -> (Program, CompiledPlan) {
        let program = sugar::desugar(&parser::parse(src).unwrap());
        let plan = CompiledPlan::build(&program);
        (program, plan)
    }

    fn names<'a>(program: &'a Program, idxs: &[usize]) -> Vec<&'a str> {
        idxs.iter()
            .map(|&i| program.rules[i].name.as_str())
            .collect()
    }

    #[test]
    fn folds_literal_guards_into_direct_dispatch() {
        let (program, p) = compile(
            r#"state 'start {
  rule start {
    c = 1; goto(work, c)
  }

}

state 'work {
  rule a {
    when (c == 1) =>
    acc = 10; goto(end)
  }

  rule b {
    when (c != 1) =>
    acc = 99; goto(end)
  }

}
"#,
        );
        let fixed = p.fixed_rule("work").expect("c == 1 is known at work");
        assert_eq!(program.rules[fixed].name, "a");
        assert_eq!(names(&program, p.live_rules("work").unwrap()), vec!["a"]);
    }

    #[test]
    fn does_not_fold_at_a_join_with_conflicting_facts() {
        let (_program, p) = compile(
            r#"state 'start {
  rule start {
    c = 1; sel = 0; goto(split, c, sel)
  }

}

state 'split {
  rule a {
    when (sel == 1) =>
    c = 2; goto(join, c, sel)
  }

  rule b {
    when (sel != 1) =>
    c = 3; goto(join, c, sel)
  }

}

state 'join {
  rule j {
    when (c == 1) =>
    acc = 1; goto(end)
  }

  rule k {
    when (c != 1) =>
    acc = 2; goto(end)
  }

}
"#,
        );
        assert!(p.fixed_rule("join").is_none(), "c is unknown at the join");
    }

    #[test]
    fn resolves_indirect_goto_and_call() {
        let (_program, p) = compile(
            r#"fn helper() -> unit { ret }

state 'start {
  rule start {
    tgt = @after; cb = fn helper; call *cb; goto *tgt
  }

}

state 'after {
  rule after {
    goto(end)
  }

}
"#,
        );
        assert!(matches!(
            p.replacement_op("start", "start", 3),
            Some(Op::Goto(l, args)) if l == "after" && args.is_empty()
        ));
        assert_eq!(
            p.replacement_op("start", "start", 2),
            Some(&Op::Call {
                name: "helper".into(),
                args: vec![],
                dst: None,
            })
        );
    }

    #[test]
    fn pins_only_rules_that_do_not_write_guard_inputs() {
        let (_program, p) = compile(
            r#"state 'start {
  rule start {
    when (flag == 1) =>
    acc = 0; acc += 2; goto(end)
  }

}

state 'other {
  rule other {
    when (c == 1) =>
    c = 2; goto(end)
  }

}
"#,
        );
        assert!(p.is_pinned("start", "start"));
        assert!(!p.is_pinned("other", "other"), "c is written by the rule");
    }

    #[test]
    fn z3_prunes_contradictory_guards() {
        let (_program, p) = compile(
            r#"state 'start {
  rule start {
    goto(work)
  }

}

state 'work {
  rule dead {
    when (x == 1) && (x == 2) =>
    acc = 1; goto(end)
  }

}
"#,
        );
        assert!(p.live_rules("work").is_none(), "x cannot be both 1 and 2");
    }
}
