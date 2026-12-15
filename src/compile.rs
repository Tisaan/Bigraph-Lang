//! Comptime path specialization (v0.2).
//!
//! The checker already computes abstract facts per label. This pass uses a
//! smaller, deliberately simple fact lattice — known literal values of
//! variables — to prune rule dispatch *before* the program runs:
//!
//! - a guard that is statically false at a label is removed from that label's
//!   candidate set;
//! - if exactly one candidate remains and its guard is statically true, the
//!   runner skips guard evaluation and priority sorting entirely for that
//!   label (a compiled direct dispatch);
//! - everything else falls back to the ordinary dynamic matcher.
//!
//! Safety is never weakened: `drop`/`borrow`/field checks still run in the
//! runtime matcher (§2). This pass only removes work that is provably
//! redundant, and its facts are a *conservative* keep-if-equal join — at a
//! merge a variable is only known if every incoming path gives the same value.

use crate::ast::*;
use std::collections::{HashMap, VecDeque};

/// Variables with a statically known literal value.
#[derive(Debug, Default, Clone, PartialEq)]
pub struct Facts {
    pub lit: HashMap<String, Value>,
}

/// Dispatch decisions computed once from the desugared program.
#[derive(Debug, Default)]
pub struct CompiledPlan {
    /// Labels whose candidate set was pruned by comptime facts.
    live: HashMap<String, Vec<usize>>,
    /// Labels whose dispatch is fully decided: one rule, guard statically true.
    fixed: HashMap<String, usize>,
}

impl CompiledPlan {
    /// Analyze `program` and build the dispatch plan.
    pub fn build(program: &Program) -> Self {
        let facts = analyze(program);
        let mut live = HashMap::new();
        let mut fixed = HashMap::new();

        for (label, idxs) in candidates_by_label(program) {
            let mut possible = Vec::new();
            let mut knowingly_true = Vec::new();
            for i in idxs {
                match guard_truth(&program.rules[i].guard, &label, &facts) {
                    Some(false) => {} // statically impossible — prune
                    Some(true) => {
                        possible.push(i);
                        knowingly_true.push(i);
                    }
                    None => possible.push(i),
                }
            }
            // Defensive: if the analysis says every guard is false, keep the
            // original candidates — never change observable behaviour on the
            // basis of a contradictory (possibly imprecise) fact set.
            if possible.is_empty() {
                continue;
            }
            if let [only] = possible.as_slice()
                && knowingly_true.contains(only)
            {
                fixed.insert(label.clone(), *only);
            }
            live.insert(label, possible);
        }

        Self { live, fixed }
    }

    /// Rule index whose dispatch is fully decided at comptime, if any.
    pub fn fixed_rule(&self, label: &str) -> Option<usize> {
        self.fixed.get(label).copied()
    }

    /// Pruned candidate indices, if facts were known at this label.
    pub fn live_rules(&self, label: &str) -> Option<&[usize]> {
        self.live.get(label).map(Vec::as_slice)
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
        Guard::Cmp(v, op, n) => facts.lit.get(v).and_then(|x| {
            let (cur, rhs) = (x.as_num()?, n.as_num()?);
            Some(match op {
                CmpOp::Lt => cur < rhs,
                CmpOp::Le => cur <= rhs,
                CmpOp::Gt => cur > rhs,
                CmpOp::Ge => cur >= rhs,
            })
        }),
        Guard::IsNull(_) | Guard::NotNull(_) => None,
    }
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

/// Apply a rule's effects to the facts, returning its direct `goto` targets.
fn transfer(effects: &[Op], facts: &mut Facts) -> Vec<String> {
    let mut targets = Vec::new();
    for op in effects {
        match op {
            Op::Set(v, val) => {
                facts.lit.insert(v.clone(), val.clone());
            }
            Op::Move(dst, src) => {
                if let Some(v) = facts.lit.remove(src) {
                    facts.lit.insert(dst.clone(), v);
                } else {
                    facts.lit.remove(dst);
                }
            }
            // These make a variable's value unknown. `Add` is deliberately
            // *not* folded: in a loop its value changes indefinitely, which
            // would prevent the fixpoint from converging.
            Op::Add(v, _)
            | Op::AddFieldConst(v, _, _)
            | Op::Read(v, _, _)
            | Op::MoveField(v, _, _)
            | Op::Alloc2(v, _)
            | Op::AllocTyped(v, _)
            | Op::Drop(v) => {
                facts.lit.remove(v);
            }
            Op::Goto(l) => targets.push(l.clone()),
            // indirect control flow / calls: no static target, no facts carried
            Op::GotoVar(_) | Op::CallVar(_) | Op::Call(_) | Op::Ret => {}
            Op::Borrow(_, _)
            | Op::Write(_, _, _)
            | Op::WriteLit(_, _, _)
            | Op::WriteNull(_, _)
            | Op::If { .. }
            | Op::While { .. } => {}
        }
    }
    targets
}

fn analyze(program: &Program) -> HashMap<String, Facts> {
    let by_label = candidates_by_label(program);
    let entry = program
        .rules
        .iter()
        .find(|r| r.name == "start")
        .map(|r| r.name.clone())
        .or_else(|| program.rules.first().map(|r| r.name.clone()))
        .unwrap_or_else(|| "end".to_string());

    let mut states: HashMap<String, Facts> = HashMap::new();
    states.insert(entry.clone(), Facts::default());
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
            let mut out = in_facts.clone();
            for target in transfer(&program.rules[ri].effect, &mut out) {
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
    states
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
            r#"
            rule start { when at(start) => c = 1; goto(work) }
            rule a { when at(work) && c == 1 => acc = 10; goto(end) }
            rule b { when at(work) && c != 1 => acc = 99; goto(end) }
            "#,
        );
        let fixed = p.fixed_rule("work").expect("c == 1 is known at work");
        assert_eq!(program.rules[fixed].name, "a");
        assert_eq!(names(&program, p.live_rules("work").unwrap()), vec!["a"]);
    }

    #[test]
    fn does_not_fold_at_a_join_with_conflicting_facts() {
        let (_program, p) = compile(
            r#"
            rule start { when at(start) => c = 1; goto(split) }
            rule a { when at(split) && sel == 1 => c = 2; goto(join) }
            rule b { when at(split) && sel != 1 => c = 3; goto(join) }
            rule j { when at(join) && c == 1 => acc = 1; goto(end) }
            rule k { when at(join) && c != 1 => acc = 2; goto(end) }
            "#,
        );
        assert!(p.fixed_rule("join").is_none(), "c is unknown at the join");
    }
}
