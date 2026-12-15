//! Surface-sugar desugaring (§9.5): `if`/`else` and `while` compile to
//! guarded rule chains with fresh labels. Checker and runner only ever see
//! plain ops, so semantics is unchanged by construction.

use crate::ast::*;

fn fresh(ctr: &mut u32, prefix: &str) -> String {
    *ctr += 1;
    format!("__{prefix}_{}", *ctr)
}

/// Desugar one rule's op list into plain rules. `entry` is the rule's own
/// label; the first emitted rule uses it (so fn entries and gotos keep working).
pub fn desugar_rule_ops(
    entry: &str,
    ops: &[Op],
    inv: &Option<Vec<InvConstraint>>,
    ctr: &mut u32,
) -> Vec<Rule> {
    desugar_rule_ops_guarded(entry, ops, inv, None, ctr)
}

/// `orig_guard`: the source rule's own guard (used for the entry segment), so a
/// rule like `rule exit { when at(loop) && h.next = null => ... }` keeps its guard.
fn desugar_rule_ops_guarded(
    entry: &str,
    ops: &[Op],
    inv: &Option<Vec<InvConstraint>>,
    orig_guard: Option<Guard>,
    ctr: &mut u32,
) -> Vec<Rule> {
    let mut rules: Vec<Rule> = Vec::new();
    let mut cur_label = entry.to_string();
    let mut cur_guard = orig_guard;
    let mut acc: Vec<Op> = Vec::new();

    fn emit(
        rules: &mut Vec<Rule>,
        label: &str,
        ops: Vec<Op>,
        inv: Option<Vec<InvConstraint>>,
        guard: Option<Guard>,
    ) {
        rules.push(Rule {
            name: label.to_string(),
            inv,
            guard: guard.unwrap_or_else(|| Guard::At(label.to_string())),
            effect: ops,
        });
    }

    fn flush(
        rules: &mut Vec<Rule>,
        label: &str,
        acc: &mut Vec<Op>,
        inv: &Option<Vec<InvConstraint>>,
        guard: &mut Option<Guard>,
        goto: Option<String>,
    ) {
        let mut effect = std::mem::take(acc);
        if let Some(g) = goto {
            effect.push(Op::Goto(g));
        }
        emit(rules, label, effect, inv.clone(), guard.take());
    }

    /// Append a `goto target` to the last rule named `label` (avoids duplicate labels).
    fn append_goto(
        rules: &mut Vec<Rule>,
        label: &str,
        target: String,
        inv: Option<Vec<InvConstraint>>,
    ) {
        if let Some(r) = rules.iter_mut().rev().find(|r| r.name == label) {
            r.effect.push(Op::Goto(target));
            if r.inv.is_none() {
                r.inv = inv;
            }
        } else {
            rules.push(Rule {
                name: label.to_string(),
                inv,
                guard: Guard::At(label.to_string()),
                effect: vec![Op::Goto(target)],
            });
        }
    }

    for op in ops {
        match op {
            Op::If { cond, then, els } => {
                let disp = fresh(ctr, "if");
                let end = fresh(ctr, "ifend");
                let then_lbl = fresh(ctr, "then");
                let else_lbl = fresh(ctr, "else");
                flush(
                    &mut rules,
                    &cur_label,
                    &mut acc,
                    inv,
                    &mut cur_guard,
                    Some(disp.clone()),
                );
                // dispatch: cond → then, else → else. Each dispatch rule gets a
                // distinct rule name but shares the at() label via the guard.
                let disp_t = fresh(ctr, "if_t");
                let disp_e = fresh(ctr, "if_e");
                rules.push(Rule {
                    name: disp_t.clone(),
                    inv: None,
                    guard: Guard::And(Box::new(Guard::At(disp.clone())), cond.clone()),
                    effect: vec![Op::Goto(then_lbl.clone())],
                });
                rules.push(Rule {
                    name: disp_e.clone(),
                    inv: None,
                    guard: Guard::And(
                        Box::new(Guard::At(disp.clone())),
                        Box::new(Guard::Not(cond.clone())),
                    ),
                    effect: vec![Op::Goto(else_lbl.clone())],
                });
                // then branch, ending at `end`
                let then_rules = desugar_rule_ops(&then_lbl, then, &None, ctr);
                let then_last = then_rules.last().unwrap().name.clone();
                rules.extend(then_rules);
                append_goto(&mut rules, &then_last, end.clone(), None);
                // else branch (empty else → straight to end)
                let else_rules = desugar_rule_ops(&else_lbl, els, &None, ctr);
                let else_last = else_rules.last().unwrap().name.clone();
                rules.extend(else_rules);
                append_goto(&mut rules, &else_last, end.clone(), None);
                cur_label = end;
            }
            Op::While {
                cond,
                body,
                inv: winv,
            } => {
                let head = fresh(ctr, "while");
                let end = fresh(ctr, "wend");
                let body_lbl = fresh(ctr, "wbody");
                flush(
                    &mut rules,
                    &cur_label,
                    &mut acc,
                    inv,
                    &mut cur_guard,
                    Some(head.clone()),
                );
                let loop_inv = winv.clone().or_else(|| inv.clone());
                let head_t = fresh(ctr, "while_t");
                let head_e = fresh(ctr, "while_e");
                // cond true → body
                rules.push(Rule {
                    name: head_t.clone(),
                    inv: loop_inv.clone(),
                    guard: Guard::And(Box::new(Guard::At(head.clone())), cond.clone()),
                    effect: vec![Op::Goto(body_lbl.clone())],
                });
                // cond false → exit
                rules.push(Rule {
                    name: head_e.clone(),
                    inv: loop_inv.clone(),
                    guard: Guard::And(
                        Box::new(Guard::At(head.clone())),
                        Box::new(Guard::Not(cond.clone())),
                    ),
                    effect: vec![Op::Goto(end.clone())],
                });
                // body, looping back to head
                let body_rules = desugar_rule_ops(&body_lbl, body, &None, ctr);
                let body_last = body_rules.last().unwrap().name.clone();
                rules.extend(body_rules);
                append_goto(&mut rules, &body_last, head.clone(), loop_inv);
                cur_label = end;
            }
            plain => acc.push(plain.clone()),
        }
    }
    flush(&mut rules, &cur_label, &mut acc, inv, &mut cur_guard, None);
    rules
}

pub fn desugar(program: &Program) -> Program {
    let mut out = Vec::new();
    let mut ctr = 0u32;
    // `alloc(x, Name)` is a typed alloc only if Name is a declared type;
    // otherwise it's an anonymous single-field shape (backward compat).
    let mut prog = program.clone();
    for r in &mut prog.rules {
        for op in &mut r.effect {
            if let Op::AllocTyped(v, t) = op
                && !prog.types.iter().any(|td| &td.name == t)
            {
                *op = Op::Alloc2(v.clone(), vec![t.clone()]);
            }
        }
    }
    let program = &prog;
    let has_start = program.rules.iter().any(|r| r.name == "start");
    let has_end = program
        .rules
        .iter()
        .any(|r| matches!(&r.guard, Guard::At(l) if l == "end"));
    for r in &program.rules {
        out.extend(desugar_rule_ops_guarded(
            &r.name,
            &r.effect,
            &r.inv,
            Some(r.guard.clone()),
            &mut ctr,
        ));
    }
    // Functions compile to unguarded rules at reserved labels. They are not
    // user-visible states and carry no `at()` precondition, so a function can
    // be called from any program state.
    for f in &program.fns {
        out.extend(desugar_rule_ops(
            &crate::ast::fn_label(&f.name),
            &f.body,
            &None,
            &mut ctr,
        ));
    }
    // Sugar: implicit `start` and `end`.
    if !has_start {
        out.push(Rule {
            name: "start".into(),
            inv: None,
            guard: Guard::At("start".into()),
            effect: vec![Op::Goto(
                out.first()
                    .map(|r| r.name.clone())
                    .unwrap_or_else(|| "end".into()),
            )],
        });
    }
    if !has_end {
        out.push(Rule {
            name: "end".into(),
            inv: None,
            guard: Guard::At("end".into()),
            effect: vec![],
        });
    }
    let p = Program {
        rules: out,
        fns: program.fns.clone(),
        types: program.types.clone(),
        priorities: program.priorities.clone(),
    };
    infer_inv(p)
}

/// Infer `inv:` constraints for rules that don't declare them (R4 relaxation).
///
/// For each rule, scan its ops for variable usage:
/// - alloc/drop/move/read/write on x        → x : own
/// - borrow(y, x)                           → y : ref, x : own
/// - set/add on x                           → x : const (or label if value is @..)
/// - grade of an own var: `1` (linear) unless some rule in the program borrows
///   it — then `ω` (shared). Conservative and sound for the checker.
fn infer_inv(mut p: Program) -> Program {
    // global set of borrowed own-vars
    let mut borrowed: std::collections::HashSet<String> = std::collections::HashSet::new();
    for r in &p.rules {
        for op in &r.effect {
            if let Op::Borrow(_, x) = op {
                borrowed.insert(x.clone());
            }
        }
    }
    for r in &mut p.rules {
        if r.inv.is_some() {
            continue; // user annotation wins
        }
        let mut inv: Vec<InvConstraint> = Vec::new();
        let mut seen: std::collections::HashSet<String> = std::collections::HashSet::new();
        let push_kind = |inv: &mut Vec<InvConstraint>,
                         seen: &mut std::collections::HashSet<String>,
                         v: &str,
                         k: VarKind| {
            if seen.insert(v.to_string()) {
                inv.push(InvConstraint::Kind(v.to_string(), k));
            }
        };
        for op in &r.effect {
            match op {
                Op::Alloc2(v, _) | Op::AllocTyped(v, _) | Op::Drop(v) => {
                    push_kind(&mut inv, &mut seen, v, VarKind::Own)
                }
                Op::Move(_, s) => push_kind(&mut inv, &mut seen, s, VarKind::Own),
                Op::Read(_, s, _) | Op::Write(s, _, _) | Op::WriteNull(s, _) => {
                    push_kind(&mut inv, &mut seen, s, VarKind::Own)
                }
                Op::Borrow(y, x) => {
                    push_kind(&mut inv, &mut seen, y, VarKind::Ref);
                    push_kind(&mut inv, &mut seen, x, VarKind::Own);
                }
                Op::Set(v, val) => {
                    let k = match val {
                        Value::Label(_) => VarKind::Label,
                        Value::Fn(_) => VarKind::Fn,
                        _ => VarKind::Const,
                    };
                    push_kind(&mut inv, &mut seen, v, k);
                }
                Op::Add(v, _) | Op::AddFieldConst(v, _, _) => {
                    push_kind(&mut inv, &mut seen, v, VarKind::Const)
                }
                _ => {}
            }
        }
        // grades for own vars: linear unless borrowed somewhere (borrowed vars
        // get no grade constraint here — the borrow rule raises the grade at the
        // borrow site, and drop is rejected there by the grade-1 check).
        let own_vars: Vec<String> = inv
            .iter()
            .filter_map(|c| match c {
                InvConstraint::Kind(v, VarKind::Own) => Some(v.clone()),
                _ => None,
            })
            .collect();
        for v in own_vars {
            if !borrowed.contains(&v) {
                inv.push(InvConstraint::Grade(v, Grade::Linear));
            }
        }
        if !inv.is_empty() {
            r.inv = Some(inv);
        }
    }
    p
}
