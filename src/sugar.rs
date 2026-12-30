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

/// §9.9: lower `call(builtin:name, args)` into the historical dedicated op.
/// The parser emits built-in calls with the name `builtin:<name>`; here they
/// become the same `Op` the old surface syntax produced, so the checker,
/// compile and runner see an unchanged IR. `call *x` with a `builtin` value
/// is left alone — the runner dispatches it through the same ops at runtime.
fn lower_builtin_calls(ops: &mut [Op]) {
    fn lower(ops: &mut [Op]) {
        for op in ops.iter_mut() {
            match op {
                Op::Call { name, args, dst } if name.starts_with("builtin:") => {
                    let bname = &name["builtin:".len()..];
                    let b = crate::builtins::Builtin::lookup(bname)
                        .expect("parser validated the builtin name");
                    let mut args = std::mem::take(args);
                    let dst = dst.take();
                    *op = builtin_call_op(b, &mut args, dst);
                }
                Op::If { then, els, .. } => {
                    lower(then);
                    lower(els);
                }
                Op::While { body, .. } => lower(body),
                Op::Match { arms, .. } => {
                    for (_, body) in arms.iter_mut() {
                        lower(body);
                    }
                }
                _ => {}
            }
        }
    }
    lower(ops);
}

/// Build the historical op for one built-in call. `args` are consumed.
/// §9.9: also used by the runner to execute `call *x` where `x` holds a
/// `Value::Builtin`.
pub fn builtin_call_op(
    b: crate::builtins::Builtin,
    args: &mut Vec<Arg>,
    dst: Option<String>,
) -> Op {
    use crate::builtins::Builtin as B;
    // helper: pop a variable argument
    let var = |args: &mut Vec<Arg>| -> String {
        match args.remove(0) {
            Arg::Var(v) => v,
            other => panic!("builtin call arg must be a variable, got {other:?}"),
        }
    };
    let lit = |args: &mut Vec<Arg>| -> Value {
        match args.remove(0) {
            Arg::Lit(v) => v,
            other => panic!("builtin call arg must be a literal, got {other:?}"),
        }
    };
    // field path argument: a 'sym or "string" literal naming the path
    let path_lit = |args: &mut Vec<Arg>| -> String {
        match lit(args) {
            Value::Sym(p) | Value::Str(p) => p,
            other => panic!("path argument must be a 'sym or \"string\", got {other:?}"),
        }
    };
    // array index argument: an int literal or a variable
    let index_arg = |args: &mut Vec<Arg>| -> crate::ast::Index {
        match args.remove(0) {
            Arg::Lit(Value::Int(i)) => crate::ast::Index::Lit(i),
            Arg::Var(v) => crate::ast::Index::Var(v),
            other => panic!("array index must be an int literal or var, got {other:?}"),
        }
    };
    match b {
        B::Alloc => {
            // §9.9: the destination may be given as the first argument
            // (`call builtin alloc(x, T)`) or bound via `x = call builtin
            // alloc(T)` (dst). Support both: if the first arg is a literal
            // descriptor and dst is Some, dst is the destination.
            let (v, desc) = match args.first() {
                Some(Arg::Var(_)) => (var(args), lit(args)),
                _ => {
                    let d = dst.clone().expect("alloc needs a destination var");
                    (d, lit(args))
                }
            };
            let _ = dst;
            match desc {
                Value::Sym(t) => Op::AllocTyped(v, t),
                Value::Str(s) if s.starts_with('[') => {
                    // array descriptor "[elem; n]" — re-lexed into a FieldSort
                    match parse_array_desc(&s) {
                        Some(sort) => Op::AllocArray(v, sort),
                        None => Op::Alloc2(v, vec![s]),
                    }
                }
                Value::Str(shape) => {
                    // anonymous shape descriptor "f1,f2,…"
                    let fields: Vec<String> =
                        shape.split(',').map(|s| s.trim().to_string()).collect();
                    Op::Alloc2(v, fields)
                }
                other => {
                    panic!("alloc descriptor must be a type sym or shape string, got {other:?}")
                }
            }
        }
        B::Borrow => Op::Borrow(var(args), var(args)),
        B::Read => {
            // read(obj, path) with dst, or read(dst, obj, path)
            let (d, obj, path) = match args.first() {
                Some(Arg::Var(_)) if args.len() == 3 => {
                    let d = var(args);
                    let obj = var(args);
                    let path = path_lit(args);
                    (d, obj, path)
                }
                _ => {
                    let d = dst.clone().expect("read needs a destination var");
                    let obj = var(args);
                    let path = path_lit(args);
                    (d, obj, path)
                }
            };
            let _ = dst;
            Op::Read(d, obj, path)
        }
        B::Write => {
            let obj = var(args);
            let path = path_lit(args);
            match args.remove(0) {
                Arg::Lit(Value::Null) => Op::WriteNull(obj, path),
                src => Op::Write { obj, path, src },
            }
        }
        B::WriteNull => {
            let obj = var(args);
            let path = path_lit(args);
            Op::WriteNull(obj, path)
        }
        B::Move => {
            // move(src) with dst, or move(dst, src). Always produces Op::Move;
            // the checker distinguishes own-handle moves from value copies
            // based on the source variable's kind.
            if args.len() == 1 {
                let d = dst.clone().expect("move needs a destination var");
                let src = var(args);
                Op::Move(d, src)
            } else {
                let d = var(args);
                let src = var(args);
                Op::Move(d, src)
            }
        }
        B::MoveField => {
            let (d, obj, path) = match args.first() {
                Some(Arg::Var(_)) if args.len() == 3 => {
                    let d = var(args);
                    let obj = var(args);
                    let path = path_lit(args);
                    (d, obj, path)
                }
                _ => {
                    let d = dst.clone().expect("move_field needs a destination var");
                    let obj = var(args);
                    let path = path_lit(args);
                    (d, obj, path)
                }
            };
            let _ = dst;
            Op::MoveField(d, obj, path)
        }
        B::Drop => Op::Drop(var(args)),
        B::Len => {
            // len(arr) with dst, or len(dst, arr)
            if args.len() == 1 {
                let d = dst.clone().expect("len needs a destination var");
                let arr = var(args);
                Op::ArrayLen { dst: d, arr }
            } else {
                let d = var(args);
                let arr = var(args);
                Op::ArrayLen { dst: d, arr }
            }
        }
        B::ArrayRead => {
            // array_read(arr, idx) with dst, or array_read(dst, arr, idx)
            let (d, arr, idx) = if args.len() == 2 {
                let d = dst.clone().expect("array_read needs a destination var");
                let arr = var(args);
                let idx = index_arg(args);
                (d, arr, idx)
            } else {
                let d = var(args);
                let arr = var(args);
                let idx = index_arg(args);
                (d, arr, idx)
            };
            let _ = dst;
            Op::ArrayRead { dst: d, arr, idx }
        }
        B::ArrayWrite => {
            let arr = var(args);
            let idx = index_arg(args);
            match args.remove(0) {
                Arg::Lit(Value::Null) => Op::ArrayWriteNull { arr, idx },
                src => Op::ArrayWrite { arr, idx, src },
            }
        }
        B::ArrayCount => {
            // `dst = call builtin array_count(a)` or `call builtin array_count(dst, a)`
            let (d, arr) = if args.len() == 1 {
                let d = dst.clone().expect("array_count needs a destination var");
                let arr = var(args);
                (d, arr)
            } else {
                (var(args), var(args))
            };
            let _ = dst;
            Op::ArrayCount { dst: d, arr }
        }
        B::ArrayFilter | B::ArrayFind | B::ArraySort => {
            // `dst = call builtin name(a, cb)` or `call builtin name(dst, a, cb)`
            let (d, arr, cb) = if args.len() == 2 {
                let d = dst
                    .clone()
                    .expect("higher-order array builtin needs a destination var");
                let arr = var(args);
                let cb = var(args);
                (d, arr, cb)
            } else {
                (var(args), var(args), var(args))
            };
            let _ = dst;
            match b {
                B::ArrayFilter => Op::ArrayFilter {
                    dst: d,
                    arr,
                    pred: cb,
                },
                B::ArrayFind => Op::ArrayFind {
                    dst: d,
                    arr,
                    pred: cb,
                },
                B::ArraySort => Op::ArraySort {
                    dst: d,
                    arr,
                    cmp: cb,
                },
                _ => unreachable!(),
            }
        }
        B::MapHas | B::MapRemove | B::MapFilter | B::MapFind => {
            let map_key = |args: &mut Vec<Arg>| -> crate::ast::Index {
                match args.remove(0) {
                    Arg::Lit(Value::Sym(s)) => crate::ast::Index::Sym(s),
                    Arg::Lit(Value::Str(s)) => crate::ast::Index::Str(s),
                    Arg::Var(v) => crate::ast::Index::Var(v),
                    other => panic!("map key must be a 'sym/string literal or var, got {other:?}"),
                }
            };
            match b {
                B::MapHas => {
                    let (d, map, key) = if args.len() == 2 {
                        let map = var(args);
                        let key = map_key(args);
                        (
                            dst.clone().expect("map_has needs a destination var"),
                            map,
                            key,
                        )
                    } else {
                        (var(args), var(args), map_key(args))
                    };
                    let _ = dst;
                    Op::MapHas { dst: d, map, key }
                }
                B::MapRemove => {
                    if args.len() == 3 {
                        let _ = var(args); // legacy explicit dst slot ignored
                    }
                    let map = var(args);
                    let key = map_key(args);
                    let _ = dst;
                    Op::MapRemove { map, key }
                }
                B::MapFilter | B::MapFind => {
                    let (d, map, pred) = if args.len() == 2 {
                        let map = var(args);
                        let pred = var(args);
                        (
                            dst.clone()
                                .expect("map_filter/find needs a destination var"),
                            map,
                            pred,
                        )
                    } else {
                        (var(args), var(args), var(args))
                    };
                    let _ = dst;
                    if b == B::MapFilter {
                        Op::MapFilter { dst: d, map, pred }
                    } else {
                        Op::MapFind { dst: d, map, pred }
                    }
                }
                _ => unreachable!(),
            }
        }
        B::ArrayPush => {
            // a.push(src) or dst = a.push(src)
            let arr = var(args);
            let arg = match args.remove(0) {
                Arg::Var(v) => Arg::Var(v),
                Arg::Lit(v) => Arg::Lit(v),
                other => panic!("push arg must be a var or literal, got {other:?}"),
            };
            Op::GrowPush {
                arr,
                arg,
                dst: dst.clone(),
            }
        }
        B::ArrayPop => {
            // dst = a.pop(), or pop(dst, a)
            let (d, arr) = if args.len() == 1 {
                (
                    dst.clone()
                        .expect("pop needs a destination var: dst = a.pop()"),
                    var(args),
                )
            } else {
                (var(args), var(args))
            };
            let _ = dst;
            Op::GrowPop { dst: d, arr }
        }
        B::Add => {
            // add(rhs) with dst, or add(dst, rhs)
            let d = if args.len() == 1 {
                dst.clone().expect("add needs a destination var")
            } else {
                var(args)
            };
            let _ = dst;
            let rhs = args.remove(0);
            match &rhs {
                Arg::Lit(_) | Arg::Var(_) => Op::Add { dst: d, rhs },
                other => panic!("add rhs must be a var or literal, got {other:?}"),
            }
        }
    }
}

/// Parse an array descriptor string `[elem; n]` back into a FieldSort.
fn parse_array_desc(s: &str) -> Option<crate::ast::FieldSort> {
    let inner = s.strip_prefix('[')?.strip_suffix(']')?;
    let (elem, n) = inner.split_once(';')?;
    let n: usize = n.trim().parse().ok()?;
    let elem = match elem.trim() {
        "int" => crate::ast::FieldSort::Int,
        "float" => crate::ast::FieldSort::Float,
        "string" | "str" => crate::ast::FieldSort::Str,
        "bool" => crate::ast::FieldSort::Bool,
        "sym" => crate::ast::FieldSort::Sym,
        t if t.starts_with('@') => crate::ast::FieldSort::Ptr(t[1..].to_string()),
        _ => return None,
    };
    Some(crate::ast::FieldSort::Array(Box::new(elem), n))
}

/// Resolve named arguments and default parameter values for calls to declared
/// functions. Rewrites `Op::Call { args }` into fully positional arguments so
/// the checker, bytecode lowerer and runner need no changes.
/// Flatten a nested expression into plain `Arg` (Lit or Var), emitting
/// `Op::EvalExpr` / `Op::Call` / `Op::Read` / `Op::ArrayRead` pre-ops.
/// Shared by the parser (all value positions) and desugaring (defaults and
/// named/expression call arguments).
pub fn flatten_expr<F: FnMut() -> String>(
    expr: crate::ast::Expr,
    pre: &mut Vec<Op>,
    fresh: &mut F,
) -> Arg {
    use crate::ast::Expr;
    match expr {
        Expr::Lit(v) => Arg::Lit(v),
        Expr::Var(v) => Arg::Var(v),
        Expr::Field(base, path) => {
            // v0.2.6: flatten the base first (supports a[0].field where
            // the base is itself an Index expression).
            let base_arg = flatten_expr(*base, pre, fresh);
            let obj = match base_arg {
                Arg::Var(v) => v,
                _ => return Arg::Lit(crate::ast::Value::Null),
            };
            let tmp = fresh();
            pre.push(Op::Read(tmp.clone(), obj, path));
            Arg::Var(tmp)
        }
        Expr::Index(base, idx) => {
            // v0.2.6: flatten the base expression first (supports chained
            // indexing like a[0][0] where the base is itself an Index).
            let base_arg = flatten_expr(*base, pre, fresh);
            let arr = match base_arg {
                Arg::Var(v) => v,
                Arg::Lit(_) => {
                    // Literal base — not supported for indexing
                    return Arg::Lit(crate::ast::Value::Null);
                }
                _ => return Arg::Lit(crate::ast::Value::Null),
            };
            let tmp = fresh();
            pre.push(Op::ArrayRead {
                dst: tmp.clone(),
                arr,
                idx,
            });
            Arg::Var(tmp)
        }
        Expr::Neg(a) => {
            let a = arg_to_expr(&flatten_expr(*a, pre, fresh));
            let tmp = fresh();
            pre.push(Op::EvalExpr {
                dst: tmp.clone(),
                expr: Expr::Neg(Box::new(a)),
            });
            Arg::Var(tmp)
        }
        Expr::Not(a) => {
            let a = arg_to_expr(&flatten_expr(*a, pre, fresh));
            let tmp = fresh();
            pre.push(Op::EvalExpr {
                dst: tmp.clone(),
                expr: Expr::Not(Box::new(a)),
            });
            Arg::Var(tmp)
        }
        Expr::Binary(op, a, b) => {
            let a = arg_to_expr(&flatten_expr(*a, pre, fresh));
            let b = arg_to_expr(&flatten_expr(*b, pre, fresh));
            let tmp = fresh();
            pre.push(Op::EvalExpr {
                dst: tmp.clone(),
                expr: Expr::Binary(op, Box::new(a), Box::new(b)),
            });
            Arg::Var(tmp)
        }
        Expr::Call { name, args } => {
            let flat: Vec<Arg> = args
                .into_iter()
                .map(|a| flatten_expr(a, pre, fresh))
                .collect();
            let tmp = fresh();
            pre.push(Op::Call {
                name,
                args: flat,
                dst: Some(tmp.clone()),
            });
            Arg::Var(tmp)
        }
        Expr::CallVar { var, args } => {
            let flat: Vec<Arg> = args
                .into_iter()
                .map(|a| flatten_expr(a, pre, fresh))
                .collect();
            let tmp = fresh();
            pre.push(Op::CallVar {
                var,
                args: flat,
                dst: Some(tmp.clone()),
            });
            Arg::Var(tmp)
        }
    }
}

fn arg_to_expr(a: &Arg) -> crate::ast::Expr {
    match a {
        Arg::Lit(v) => crate::ast::Expr::Lit(v.clone()),
        Arg::Var(v) => crate::ast::Expr::Var(v.clone()),
        _ => crate::ast::Expr::Lit(crate::ast::Value::Null),
    }
}

fn arg_from_expr(e: crate::ast::Expr) -> Arg {
    match e {
        crate::ast::Expr::Lit(v) => Arg::Lit(v),
        crate::ast::Expr::Var(v) => Arg::Var(v),
        other => Arg::Expr(Box::new(other)),
    }
}

fn resolve_call_args(p: &mut Program) {
    use std::collections::HashMap;
    struct Ctx {
        ctr: u32,
    }
    impl Ctx {
        fn fresh(&mut self) -> String {
            self.ctr += 1;
            format!("__def{}", self.ctr)
        }
    }
    let sigs: HashMap<String, crate::ast::FnSig> = p
        .fns
        .iter()
        .map(|f| (f.name.clone(), f.sig.clone()))
        .collect();
    let mut errors = Vec::new();

    /// Lower a possibly nested default expression into flat `EvalExpr` ops
    /// (each operand is a literal or variable) and return the final flat expr.
    fn lower_expr(expr: crate::ast::Expr, pre: &mut Vec<Op>, ctx: &mut Ctx) -> crate::ast::Expr {
        arg_to_expr(&flatten_expr(expr, pre, &mut || ctx.fresh()))
    }

    fn resolve_args(
        sig: &crate::ast::FnSig,
        args: &[Arg],
        what: &str,
        errors: &mut Vec<String>,
        pre: &mut Vec<Op>,
        ctx: &mut Ctx,
    ) -> Option<Vec<Arg>> {
        let mut positional: Vec<Arg> = Vec::new();
        let mut named: HashMap<String, Arg> = HashMap::new();
        let mut seen_named = false;
        let mut bad = false;
        for a in args {
            match a {
                Arg::Named(n, v) => {
                    seen_named = true;
                    let v = match v.as_ref() {
                        Arg::Expr(e) => lower_expr((**e).clone(), pre, ctx),
                        other => arg_to_expr(other),
                    };
                    if named.insert(n.clone(), arg_from_expr(v)).is_some() {
                        errors.push(format!("{what}: named argument '{n}' given twice"));
                        bad = true;
                    }
                }
                other => {
                    if seen_named {
                        errors.push(format!(
                            "{what}: positional argument cannot follow a named argument"
                        ));
                        bad = true;
                    }
                    let flat = match other {
                        Arg::Expr(e) => lower_expr((**e).clone(), pre, ctx),
                        _ => arg_to_expr(other),
                    };
                    positional.push(arg_from_expr(flat));
                }
            }
        }
        if positional.len() > sig.params.len() {
            errors.push(format!(
                "{what}: expects at most {} argument(s), got {} positional",
                sig.params.len(),
                positional.len()
            ));
            return None;
        }
        let mut out = Vec::with_capacity(sig.params.len());
        for (i, (pname, _, _)) in sig.params.iter().enumerate() {
            if i < positional.len() {
                if named.contains_key(pname) {
                    errors.push(format!(
                        "{what}: parameter '{pname}' given both positionally and by name"
                    ));
                    bad = true;
                }
                out.push(positional[i].clone());
            } else if let Some(v) = named.remove(pname) {
                out.push(v);
            } else if let Some(Some(def)) = sig.defaults.get(i) {
                match def {
                    crate::ast::Expr::Lit(v) => out.push(Arg::Lit(v.clone())),
                    crate::ast::Expr::Var(v) => out.push(Arg::Var(v.clone())),
                    other => {
                        let flat = lower_expr(other.clone(), pre, ctx);
                        match flat {
                            crate::ast::Expr::Lit(v) => out.push(Arg::Lit(v)),
                            crate::ast::Expr::Var(v) => out.push(Arg::Var(v)),
                            e => {
                                let tmp = ctx.fresh();
                                pre.push(Op::EvalExpr {
                                    dst: tmp.clone(),
                                    expr: e,
                                });
                                out.push(Arg::Var(tmp));
                            }
                        }
                    }
                }
            } else {
                errors.push(format!("{what}: missing required parameter '{pname}'"));
                bad = true;
            }
        }
        for extra in named.keys() {
            errors.push(format!("{what}: unknown parameter '{extra}'"));
            bad = true;
        }
        if bad { None } else { Some(out) }
    }

    fn visit_ops(
        ops: &mut Vec<Op>,
        sigs: &HashMap<String, crate::ast::FnSig>,
        errors: &mut Vec<String>,
        ctx: &mut Ctx,
    ) {
        let mut i = 0;
        while i < ops.len() {
            let mut pre = Vec::new();
            match &mut ops[i] {
                Op::Call { name, args, .. } => {
                    let name = name.clone();
                    if let Some(sig) = sigs.get(&name)
                        && let Some(resolved) =
                            resolve_args(sig, args, &format!("call({name})"), errors, &mut pre, ctx)
                    {
                        *args = resolved;
                    }
                }
                Op::CallVar { var, args, .. } => {
                    if args.iter().any(|a| matches!(a, Arg::Named(..))) {
                        errors.push(format!(
                            "call *{var}: named arguments require a statically known function name"
                        ));
                    }
                }
                Op::If { then, els, .. } => {
                    visit_ops(then, sigs, errors, ctx);
                    visit_ops(els, sigs, errors, ctx);
                }
                Op::While { body, .. } => visit_ops(body, sigs, errors, ctx),
                Op::Match { arms, .. } => {
                    for (_, body) in arms.iter_mut() {
                        visit_ops(body, sigs, errors, ctx);
                    }
                }
                _ => {}
            }
            let n = pre.len();
            ops.splice(i..i, pre);
            i += 1 + n;
        }
    }
    let mut ctx = Ctx { ctr: 0 };
    for r in p.rules.iter_mut() {
        visit_ops(&mut r.effect, &sigs, &mut errors, &mut ctx);
    }
    for f in p.fns.iter_mut() {
        visit_ops(&mut f.body, &sigs, &mut errors, &mut ctx);
    }
    p.errors.extend(errors);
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
    // v0.2.6: fold pure function calls in guard expressions at compile time.
    for r in &mut prog.rules {
        r.guard = fold_pure_calls_in_guard(&r.guard, program);
        rewrite_allocs(&mut r.effect, &type_names, &ctors);
        lower_builtin_calls(&mut r.effect);
    }
    for f in &mut prog.fns {
        rewrite_allocs(&mut f.body, &type_names, &ctors);
        lower_builtin_calls(&mut f.body);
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
                    // §9.10: record the owner for EVERY sugar-internal goto
                    // target (labels starting with `__`), not only non-`__`
                    // ones — the checker's scope_owner() falls back to the
                    // label itself when it is missing, which wrongly marks
                    // same-state sugar labels as cross-state gotos.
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
        errors: vec![],
        rules: out,
        fns: program.fns.clone(),
        types: program.types.clone(),
        priorities: program.priorities.clone(),
        matches: match_sites,
        paths: program.paths.clone(),
        path_uses: program.path_uses.clone(),
        label_owner,
        state_sigs: program.state_sigs.clone(),
    };
    let mut p = infer_inv(p);
    resolve_call_args(&mut p);
    p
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
        // v0.2.6: skip fn-body rules (labels starting with __fn_) — they are
        // not loops and should not get inferred invariants.
        if r.name.starts_with("__fn_") {
            continue;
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
                | Op::Drop(v) => {
                    // §9.10: skip vars that are declared with `var v: own` in
                    // this rule — the Declare op introduces them.
                    if !r
                        .effect
                        .iter()
                        .any(|op| matches!(op, Op::Declare(d, _, _) if d == v))
                    {
                        push_kind(&mut inv, &mut seen, v, VarKind::Own)
                    }
                }
                Op::Move(_, s) => {
                    if !r
                        .effect
                        .iter()
                        .any(|op| matches!(op, Op::Declare(d, _, _) if d == s))
                    {
                        push_kind(&mut inv, &mut seen, s, VarKind::Own)
                    }
                }
                Op::Read(_, s, _) | Op::Write { obj: s, .. } | Op::WriteNull(s, _) => {
                    if !r
                        .effect
                        .iter()
                        .any(|op| matches!(op, Op::Declare(d, _, _) if d == s))
                    {
                        push_kind(&mut inv, &mut seen, s, VarKind::Own)
                    }
                }
                Op::Borrow(y, x) => {
                    let declared = |v: &String| {
                        r.effect
                            .iter()
                            .any(|op| matches!(op, Op::Declare(d, _, _) if d == v))
                    };
                    if !declared(y) {
                        push_kind(&mut inv, &mut seen, y, VarKind::Ref);
                    }
                    if !declared(x) {
                        push_kind(&mut inv, &mut seen, x, VarKind::Own);
                    }
                }
                Op::EvalExpr { dst: v, .. } => {
                    push_kind(&mut inv, &mut seen, v, VarKind::Const);
                }
                Op::Assign { dst: v, src } => {
                    // §9.10: a Set on a declared var is its assignment — do
                    // not also record a kind constraint for it in inv:
                    // seed_inv would pre-introduce the var and make the
                    // Declare op look like a re-declaration.
                    let declared = r
                        .effect
                        .iter()
                        .any(|op| matches!(op, Op::Declare(d, _, _) if d == v));
                    if !declared {
                        let k = match src {
                            Arg::Lit(Value::Label(_)) => VarKind::Label,
                            Arg::Lit(Value::Fn(_)) => VarKind::Fn,
                            _ => VarKind::Const,
                        };
                        push_kind(&mut inv, &mut seen, v, k);
                    }
                }
                Op::Add { dst: v, .. } => {
                    // §9.10: skip declared vars (see Op::Set above)
                    if !r
                        .effect
                        .iter()
                        .any(|op| matches!(op, Op::Declare(d, _, _) if d == v))
                    {
                        push_kind(&mut inv, &mut seen, v, VarKind::Const)
                    }
                }
                // §9.10: `var x: T` introduces the var itself in the checker
                // — do NOT add it to inv: (seed_inv would pre-introduce it
                // and the Declare op would then look like a re-declaration).
                Op::Declare(_, _, _) => {}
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
        // v0.2.6: SMT-inferred loop invariants (simplified).
        // For loop rules (self-goto), infer Null/NotNull constraints from
        // guard checks. If the guard tests `x == null`, then at the loop
        // head x must be null (otherwise the guard wouldn't fire).
        // Similarly, `x != null` implies x is not null at the loop head.
        let is_loop = r.effect.iter().any(|op| {
            matches!(op, Op::Goto(l, _) if l == &r.name)
        });
        if is_loop {
            fn collect_guard_constraints(
                g: &Guard,
                nulls: &mut Vec<String>,
                notnulls: &mut Vec<String>,
                num_bounds: &mut Vec<(String, CmpOp, Value)>,
                bool_eqs: &mut Vec<(String, bool)>,
            ) {
                match g {
                    Guard::IsNull(v) => nulls.push(v.clone()),
                    Guard::NotNull(v) => notnulls.push(v.clone()),
                    Guard::Cmp(v, op, val) => {
                        if let Some(n) = val.as_num() {
                            num_bounds.push((v.clone(), *op, val.clone()));
                        }
                    }
                    Guard::Eq(v, Value::Bool(b)) => bool_eqs.push((v.clone(), *b)),
                    Guard::Ne(v, Value::Bool(b)) => bool_eqs.push((v.clone(), !b)),
                    Guard::And(a, b) => {
                        collect_guard_constraints(a, nulls, notnulls, num_bounds, bool_eqs);
                        collect_guard_constraints(b, nulls, notnulls, num_bounds, bool_eqs);
                    }
                    Guard::Not(inner) => {
                        // Negation flips the check
                        match inner.as_ref() {
                            Guard::IsNull(v) => notnulls.push(v.clone()),
                            Guard::NotNull(v) => nulls.push(v.clone()),
                            Guard::Cmp(v, op, val) => {
                                let flipped = match op {
                                    CmpOp::Lt => CmpOp::Ge,
                                    CmpOp::Le => CmpOp::Gt,
                                    CmpOp::Gt => CmpOp::Le,
                                    CmpOp::Ge => CmpOp::Lt,
                                };
                                if let Some(_) = val.as_num() {
                                    num_bounds.push((v.clone(), flipped, val.clone()));
                                }
                            }
                            Guard::Eq(v, Value::Bool(b)) => bool_eqs.push((v.clone(), !b)),
                            Guard::Ne(v, Value::Bool(b)) => bool_eqs.push((v.clone(), *b)),
                            _ => {}
                        }
                    }
                    _ => {}
                }
            }
            let mut nulls = Vec::new();
            let mut notnulls = Vec::new();
            let mut num_bounds = Vec::new();
            let mut bool_eqs = Vec::new();
            collect_guard_constraints(
                &r.guard,
                &mut nulls,
                &mut notnulls,
                &mut num_bounds,
                &mut bool_eqs,
            );
            for v in nulls {
                if !inv.iter().any(|c| matches!(c, InvConstraint::Null(n) if n == &v)) {
                    inv.push(InvConstraint::Null(v));
                }
            }
            for v in notnulls {
                if !inv.iter().any(|c| matches!(c, InvConstraint::NotNull(n) if n == &v)) {
                    inv.push(InvConstraint::NotNull(v));
                }
            }
            for (v, op, val) in num_bounds {
                if !inv.iter().any(|c| matches!(c, InvConstraint::NumBound(n, _, _) if n == &v)) {
                    inv.push(InvConstraint::NumBound(v, op, val));
                }
            }
            for (v, b) in bool_eqs {
                if !inv.iter().any(|c| matches!(c, InvConstraint::BoolEq(n, _) if n == &v)) {
                    inv.push(InvConstraint::BoolEq(v, b));
                }
            }
        }
        if !inv.is_empty() {
            r.inv = Some(inv);
        }
    }
    p
}
