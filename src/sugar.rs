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
/// rule like `rule exit { when (h.next == null) => ... }` keeps its guard.
fn desugar_rule_ops_guarded(
    entry: &str,
    ops: &[Op],
    inv: &Option<Vec<InvConstraint>>,
    orig_guard: Option<Guard>,
    ctr: &mut u32,
) -> Vec<Rule> {
    let mut sites: Vec<(String, String)> = Vec::new();
    let rules = desugar_rule_ops_sites(entry, ops, inv, orig_guard, ctr, &mut sites);
    let _ = sites; // match sites are collected by the caller via desugar()
    rules
}

/// Rename sugar-generated labels of a function body so they keep the reserved
/// `__fn_<name>__…` prefix (the checker recognizes `ret` inside a fn by the
/// label prefix). The entry label `__fn_<name>` itself is unchanged.
fn rename_sugar_labels(mut rules: Vec<Rule>, prefix: &str, entry: &str) -> Vec<Rule> {
    let mut map: std::collections::HashMap<String, String> = std::collections::HashMap::new();
    for r in &rules {
        if r.name != entry && r.name.starts_with("__") {
            map.insert(
                r.name.clone(),
                format!("{prefix}{}", r.name.trim_start_matches("__")),
            );
        }
    }
    fn relabel_guard(g: &Guard, map: &std::collections::HashMap<String, String>) -> Guard {
        match g {
            Guard::At(l) => Guard::At(map.get(l).cloned().unwrap_or_else(|| l.clone())),
            Guard::And(a, b) => Guard::And(
                Box::new(relabel_guard(a, map)),
                Box::new(relabel_guard(b, map)),
            ),
            Guard::Not(i) => Guard::Not(Box::new(relabel_guard(i, map))),
            other => other.clone(),
        }
    }
    fn relabel_ops(ops: &mut [Op], map: &std::collections::HashMap<String, String>) {
        for op in ops.iter_mut() {
            match op {
                Op::Goto(l, args) if args.is_empty() => {
                    if let Some(n) = map.get(l) {
                        *l = n.clone();
                    }
                }
                Op::GotoVar(_) | Op::Call { .. } | Op::CallVar { .. } | Op::Ret(_) => {}
                _ => {}
            }
        }
    }
    for r in &mut rules {
        if let Some(n) = map.get(&r.name) {
            r.name = n.clone();
        }
        r.guard = relabel_guard(&r.guard, &map);
        relabel_ops(&mut r.effect, &map);
    }
    rules
}

/// Core desugar that also reports desugared match sites (label, scrutinee).
fn desugar_rule_ops_sites(
    entry: &str,
    ops: &[Op],
    inv: &Option<Vec<InvConstraint>>,
    orig_guard: Option<Guard>,
    ctr: &mut u32,
    sites: &mut Vec<(String, String)>,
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
            effect.push(Op::Goto(g, vec![]));
        }
        // §9.7: the emitted rule is keyed by `label` but its scope owner is
        // the enclosing state — record it so the runner maps the (possibly
        // sugar-generated) label to the right scope.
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
            r.effect.push(Op::Goto(target, vec![]));
            if r.inv.is_none() {
                r.inv = inv;
            }
        } else {
            rules.push(Rule {
                name: label.to_string(),
                inv,
                guard: Guard::At(label.to_string()),
                effect: vec![Op::Goto(target, vec![])],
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
                    effect: vec![Op::Goto(then_lbl.clone(), vec![])],
                });
                rules.push(Rule {
                    name: disp_e.clone(),
                    inv: None,
                    guard: Guard::And(
                        Box::new(Guard::At(disp.clone())),
                        Box::new(Guard::Not(cond.clone())),
                    ),
                    effect: vec![Op::Goto(else_lbl.clone(), vec![])],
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
            Op::Match { scrutinee, arms } => {
                let disp = fresh(ctr, "match");
                let end = fresh(ctr, "matchend");
                flush(
                    &mut rules,
                    &cur_label,
                    &mut acc,
                    inv,
                    &mut cur_guard,
                    Some(disp.clone()),
                );
                sites.push((disp.clone(), scrutinee.clone()));
                // ctors named by non-wildcard arms (for the wildcard's negation)
                let named: Vec<&String> = arms.iter().filter_map(|(c, _)| c.as_ref()).collect();
                for (ctor, body) in arms {
                    let arm_lbl = fresh(ctr, "marm");
                    let g = match ctor {
                        Some(c) => Guard::And(
                            Box::new(Guard::At(disp.clone())),
                            Box::new(Guard::IsCtor(scrutinee.clone(), c.clone())),
                        ),
                        None => {
                            // wildcard: none of the named ctors — kept exclusive
                            // with every ctor arm by the Z3 tag-atom machinery
                            let mut g = Guard::At(disp.clone());
                            for c in &named {
                                g = Guard::And(
                                    Box::new(g),
                                    Box::new(Guard::Not(Box::new(Guard::IsCtor(
                                        scrutinee.clone(),
                                        (*c).clone(),
                                    )))),
                                );
                            }
                            g
                        }
                    };
                    rules.push(Rule {
                        name: fresh(ctr, "marm"),
                        inv: None,
                        guard: g,
                        effect: vec![Op::Goto(arm_lbl.clone(), vec![])],
                    });
                    let arm_rules = desugar_rule_ops(&arm_lbl, body, &None, ctr);
                    let arm_last = arm_rules.last().unwrap().name.clone();
                    rules.extend(arm_rules);
                    append_goto(&mut rules, &arm_last, end.clone(), None);
                }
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
                    effect: vec![Op::Goto(body_lbl.clone(), vec![])],
                });
                // cond false → exit
                rules.push(Rule {
                    name: head_e.clone(),
                    inv: loop_inv.clone(),
                    guard: Guard::And(
                        Box::new(Guard::At(head.clone())),
                        Box::new(Guard::Not(cond.clone())),
                    ),
                    effect: vec![Op::Goto(end.clone(), vec![])],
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
    let mut match_sites: Vec<MatchSite> = Vec::new();
    // §9.7: rule label → owner state for variable scoping. Every emitted rule
    // (including sugar-generated ones) records the state of the source rule
    // it came from, so desugared `__if_*`/`__while_*` labels share the scope
    // of their enclosing user state.
    let mut label_owner: Vec<(String, String)> = Vec::new();
    // §9.7: the set of user state labels (every rule's at() state). A goto
    // target that is itself a state label owns its own scope — it must NOT
    // be recorded as owned by the goto's source state.
    let state_labels: std::collections::HashSet<String> = program
        .rules
        .iter()
        .filter_map(|r| crate::bytecode::guard_at_label(&r.guard).map(|s| s.to_string()))
        .collect();
    // One counter shared by rules and fns so generated labels never collide.
    let mut ctr = 0u32;
    // `alloc(x, Name)` is a typed alloc only if Name is a declared type or an
    // ADT constructor; otherwise it's an anonymous single-field shape
    // (backward compat). Rewrites nested if/while/match bodies too.
    let type_names: std::collections::HashSet<String> =
        program.types.iter().map(|t| t.name.clone()).collect();
    let ctors: std::collections::HashSet<String> = program
        .types
        .iter()
        .filter_map(|t| t.variants.as_ref())
        .flat_map(|vs| vs.iter().map(|(v, _)| v.clone()))
        .collect();
    fn rewrite_allocs(
        ops: &mut [Op],
        type_names: &std::collections::HashSet<String>,
        ctors: &std::collections::HashSet<String>,
    ) {
        for op in ops.iter_mut() {
            match op {
                Op::AllocTyped(v, t) => {
                    if type_names.contains(t) {
                        // product type — unchanged
                    } else if ctors.contains(t) {
                        *op = Op::AllocTypedCtor(v.clone(), t.clone());
                    } else {
                        *op = Op::Alloc2(v.clone(), vec![t.clone()]);
                    }
                }
                Op::If { then, els, .. } => {
                    rewrite_allocs(then, type_names, ctors);
                    rewrite_allocs(els, type_names, ctors);
                }
                Op::While { body, .. } => rewrite_allocs(body, type_names, ctors),
                Op::Match { arms, .. } => {
                    for (_, body) in arms.iter_mut() {
                        rewrite_allocs(body, type_names, ctors);
                    }
                }
                _ => {}
            }
        }
    }
    let mut prog = program.clone();
    for r in &mut prog.rules {
        rewrite_allocs(&mut r.effect, &type_names, &ctors);
    }
    for f in &mut prog.fns {
        rewrite_allocs(&mut f.body, &type_names, &ctors);
    }
    let program = &prog;
    // v0.2.2: `start` is required (enforced by the parser) — no implicit
    // start rule is generated. Only the halt label `end` stays implicit.
    let has_end = program
        .rules
        .iter()
        .any(|r| matches!(&r.guard, Guard::At(l) if l == "end"));
    for r in &program.rules {
        let mut sites = Vec::new();
        // §9.7: this rule's scope owner is its at() state (the state the
        // rule lives in). Sugar-generated labels created while desugaring
        // this rule inherit the same owner, so they share its scope.
        let owner = crate::bytecode::guard_at_label(&r.guard)
            .map(|s| s.to_string())
            .unwrap_or_else(|| r.name.clone());
        let mut rules = desugar_rule_ops_sites(
            &r.name,
            &r.effect,
            &r.inv,
            Some(r.guard.clone()),
            &mut ctr,
            &mut sites,
        );
        for rr in &rules {
            label_owner.push((rr.name.clone(), owner.clone()));
        }
        // §9.7: sugar *dispatch* labels (e.g. `__while_1`, `__match_1`) appear
        // as goto targets but are never emitted as rules — record their owner
        // too, so a goto to them resolves the enclosing state's scope.
        // User state labels are skipped: they own their own scope.
        for rr in &rules {
            for op in &rr.effect {
                if let Op::Goto(l, _) = op
                    && !l.starts_with("__")
                    && !state_labels.contains(l)
                    && !label_owner.iter().any(|(n, _)| n == l)
                {
                    label_owner.push((l.clone(), owner.clone()));
                }
            }
        }
        // Sugar: a rule whose effect does not end in a control-flow op
        // implicitly halts at `end` (`goto(end)`), §2.
        if let Some(last) = rules.last_mut() {
            let ends_in_cf = matches!(
                last.effect.last(),
                Some(Op::Goto(..)) | Some(Op::GotoVar(_)) | Some(Op::Ret(_))
            );
            if !ends_in_cf {
                last.effect.push(Op::Goto("end".into(), vec![]));
            }
        }
        out.extend(rules);
        match_sites.extend(
            sites
                .into_iter()
                .map(|(label, scrutinee)| MatchSite { label, scrutinee }),
        );
    }
    // Functions compile to unguarded rules at reserved labels. They are not
    // user-visible states and carry no `at()` precondition, so a function can
    // be called from any program state. Sugar-generated labels inside a fn
    // body keep a reserved `__fn_<name>...`-style prefix so the checker can
    // still recognize `ret` as belonging to the function.
    for f in &program.fns {
        let mut sites = Vec::new();
        let mut body = f.body.clone();
        // Sugar: a function body without a trailing ret implicitly returns
        // unit (v0.2.2).
        if !matches!(body.last(), Some(Op::Ret(_))) {
            body.push(Op::Ret(None));
        }
        let body_rules = desugar_rule_ops_sites(
            &crate::ast::fn_label(&f.name),
            &body,
            &None,
            None,
            &mut ctr,
            &mut sites,
        );
        // rewrite generated rule names/labels so they stay under the fn's
        // reserved prefix: __fn_name__if_1 etc. The entry keeps __fn_name.
        let fnlbl = crate::ast::fn_label(&f.name);
        let prefix = format!("{fnlbl}__");
        let renamed = rename_sugar_labels(body_rules, &prefix, &fnlbl);
        // §9.7: fn-body labels scope to the reserved fn label (frames isolate
        // fn scopes anyway; the label keeps the runner's key stable).
        for rr in &renamed {
            label_owner.push((rr.name.clone(), fnlbl.clone()));
            for op in &rr.effect {
                if let Op::Goto(l, _) = op
                    && !label_owner.iter().any(|(n, _)| n == l)
                {
                    label_owner.push((l.clone(), fnlbl.clone()));
                }
            }
        }
        // (fn bodies only goto their own `__fn_*` sugar labels or `ret` — no
        // user state labels — so no state_labels filter is needed here.)
        out.extend(renamed);
        match_sites.extend(
            sites
                .into_iter()
                .map(|(label, scrutinee)| MatchSite { label, scrutinee }),
        );
    }
    // Sugar: implicit halt label `end` only (`start` is user-written).
    if !has_end {
        out.push(Rule {
            name: "end".into(),
            inv: None,
            guard: Guard::At("end".into()),
            effect: vec![],
        });
    }
    // The implicit `end` rule has no scope of its own (it halts).
    label_owner.push(("end".to_string(), "end".to_string()));
    let p = Program {
        rules: out,
        fns: program.fns.clone(),
        types: program.types.clone(),
        priorities: program.priorities.clone(),
        matches: match_sites,
        paths: program.paths.clone(),
        path_uses: program.path_uses.clone(),
        label_owner,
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
                Op::Alloc2(v, _)
                | Op::AllocTyped(v, _)
                | Op::AllocTypedCtor(v, _)
                | Op::Drop(v) => push_kind(&mut inv, &mut seen, v, VarKind::Own),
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
                Op::Add(v, _) | Op::AddFieldConst(v, _, _) | Op::AddVar(v, _) => {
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
