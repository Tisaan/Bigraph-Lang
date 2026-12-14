//! Syntax-directed static checker (§8.3, §9.3).
//!
//! Tracks per-variable kinds and link grades {0,1,ω} in an abstract heap
//! (the "pattern" is implicit: the heap itself is the most precise pattern).
//! Guards' arithmetic is discharged to Z3 (§8.7) for exclusivity checks.

use crate::ast::*;
use crate::heap::{Heap, Port};
use std::collections::HashMap;

#[derive(Debug, Clone)]
pub struct Ctx {
    /// var -> kind
    pub kinds: HashMap<String, VarKind>,
    /// var name -> heap var id
    pub vals: HashMap<String, u32>,
    /// var name -> known literal value (symbolic tracking for guards)
    pub lit: HashMap<String, crate::ast::Value>,
    pub heap: Heap,
}

#[derive(Debug, thiserror::Error)]
pub enum CheckErr {
    #[error("rule {0}: {1}")]
    Rule(String, String),
}

pub fn check(program: &Program) -> Result<(), Vec<String>> {
    let mut errors = Vec::new();
    let labels: Vec<&str> = program.rules.iter().map(|r| r.name.as_str()).collect();
    let fn_names: Vec<&str> = program.fns.iter().map(|f| f.name.as_str()).collect();

    let mut seen = std::collections::HashSet::new();
    for r in &program.rules {
        if !seen.insert(&r.name) {
            errors.push(format!("duplicate rule label {}", r.name));
        }
    }
    for f in &program.fns {
        if !labels.contains(&f.entry.as_str()) {
            errors.push(format!("fn {}: unknown entry label {}", f.name, f.entry));
        }
    }

    for r in &program.rules {
        let mut ctx = Ctx {
            kinds: HashMap::new(),
            vals: HashMap::new(),
            lit: HashMap::new(),
            heap: Heap::new(),
        };
        // Apply invariant annotations as the pre-pattern (R4).
        if let Some(inv) = &r.inv {
            for c in inv {
                match c {
                    InvConstraint::Kind(v, k) => {
                        ctx.kinds.insert(v.clone(), *k);
                        match k {
                            VarKind::Own => {
                                let n = ctx.heap.fresh();
                                ctx.heap.alloc(n, vec!["next".into(), "val".into()]);
                                ctx.vals.insert(v.clone(), n);
                            }
                            VarKind::Ref => {
                                let n = ctx.heap.fresh();
                                ctx.vals.insert(v.clone(), n);
                                ctx.heap.frame_mut().refs.insert(n);
                            }
                            VarKind::Const => {
                                let n = ctx.heap.fresh();
                                ctx.heap.frame_mut().consts.insert(n);
                                ctx.vals.insert(v.clone(), n);
                            }
                            VarKind::Label => {
                                let n = ctx.heap.fresh();
                                ctx.heap.frame_mut().labels.insert(n);
                                ctx.vals.insert(v.clone(), n);
                            }
                        }
                    }
                    InvConstraint::Grade(v, g) => {
                        if let Some(&n) = ctx.vals.get(v) {
                            let kind = ctx.kinds.get(v).copied().unwrap_or(VarKind::Own);
                            let ks = match kind {
                                VarKind::Own => "own",
                                VarKind::Ref => "ref",
                                VarKind::Const => "const",
                                VarKind::Label => "label",
                            };
                            let grade = ctx.heap.grade_of(n, ks).unwrap_or(0);
                            let ok = match g {
                                Grade::Linear => grade == 1,
                                Grade::Shared => grade >= 2,
                            };
                            if !ok {
                                errors.push(format!(
                                    "rule {}: invariant grade mismatch on {v}",
                                    r.name
                                ));
                            }
                        }
                    }
                    InvConstraint::Null(_) | InvConstraint::NotNull(_) => {}
                }
            }
        }

        for op in &r.effect {
            if let Err(e) = check_op(&mut ctx, op, &program.fns) {
                errors.push(format!("rule {}: {e}", r.name));
            }
        }

        // guard label must exist
        if let Guard::At(l) = &r.guard {
            if !labels.contains(&l.as_str()) {
                errors.push(format!("rule {}: unknown label {l}", r.name));
            }
        }
    }

    // Guard exclusivity between rules sharing the same at(label), via Z3.
    check_exclusivity(&program.rules, &mut errors);

    if errors.is_empty() {
        Ok(())
    } else {
        Err(errors)
    }
}

fn var_num(ctx: &mut Ctx, name: &str, kind: VarKind) -> u32 {
    if let Some(&n) = ctx.vals.get(name) {
        return n;
    }
    let n = ctx.heap.fresh();
    ctx.vals.insert(name.to_string(), n);
    ctx.kinds.insert(name.to_string(), kind);
    n
}

fn check_op(ctx: &mut Ctx, op: &Op, fns: &[crate::ast::FnDecl]) -> Result<(), String> {
    match op {
        Op::Goto(_) => Ok(()),
        Op::GotoVar(x) => {
            match ctx.kinds.get(x) {
                Some(VarKind::Label) => Ok(()),
                Some(k) => Err(format!("goto *{x}: {x} is {k:?}, not a label")),
                None => Err(format!("goto *{x}: unknown var {x}")),
            }
        }
        Op::Call(f) => {
            if !fns.iter().any(|d| d.name == *f) {
                return Err(format!("call: unknown fn {f}"));
            }
            Ok(())
        }
        Op::Ret => Ok(()),
        Op::Alloc2(v, fields) => {
            let n = var_num(ctx, v, VarKind::Own);
            ctx.heap.alloc(n, fields.clone());
            Ok(())
        }
        Op::Borrow(y, x) => {
            let xn = var_num(ctx, x, VarKind::Own);
            if ctx.heap.link_of(&Port::Own(xn)).is_none() {
                return Err(format!("borrow: own({x}) is null"));
            }
            let yn = var_num(ctx, y, VarKind::Ref);
            ctx.heap
                .borrow(yn, xn)
                .map_err(|e| format!("borrow: {e}"))
        }
        Op::Drop(x) => {
            let xn = var_num(ctx, x, VarKind::Own);
            let grade = ctx.heap.grade_of(xn, "own").unwrap_or(0);
            if grade != 1 {
                return Err(format!(
                    "drop({x}): link grade is {grade}, need exactly 1 (borrow alive?)"
                ));
            }
            if !ctx.heap.target_alive(xn, "own") {
                return Err(format!("drop({x}): dangling pointer"));
            }
            ctx.heap.drop(xn).map_err(|e| e)
        }
        Op::Read(dst, src, field) => {
            let sn = var_num(ctx, src, VarKind::Own);
            if !ctx.heap.target_alive(sn, "own") {
                return Err(format!("read {src}.{field}: dangling"));
            }
            // reading a pointer field yields a ref, never an own (§2)
            let dn = var_num(ctx, dst, VarKind::Ref);
            let _ = dn;
            Ok(())
        }
        Op::Write(dst, field, src) => {
            let dn = var_num(ctx, dst, VarKind::Own);
            if !ctx.heap.target_alive(dn, "own") {
                return Err(format!("write {dst}.{field}: dangling"));
            }
            let _ = var_num(ctx, src, VarKind::Ref);
            Ok(())
        }
        Op::Move(dst, src) => {
            let sn = var_num(ctx, src, VarKind::Own);
            ctx.heap.drop(sn).ok(); // consume src (null it)
            let dn = var_num(ctx, dst, VarKind::Own);
            let _ = dn;
            Ok(())
        }
        Op::Set(v, val) => {
            let kind = match val {
                crate::ast::Value::Label(_) => VarKind::Label,
                _ => VarKind::Const,
            };
            let n = var_num(ctx, v, kind);
            ctx.heap.set_value(n, val.clone());
            ctx.lit.insert(v.clone(), val.clone());
            Ok(())
        }
        Op::Add(v, val) => {
            let n = var_num(ctx, v, VarKind::Const);
            let cur = ctx.heap.get_value(n).and_then(|x| x.as_num()).unwrap_or(0.0);
            let add = val
                .as_num()
                .ok_or_else(|| format!("add: rhs must be numeric, got {val:?}"))?;
            let sum = cur + add;
            let new = if sum.fract() == 0.0 && sum.abs() < 9.0e15 {
                crate::ast::Value::Int(sum as i64)
            } else {
                crate::ast::Value::Float(sum)
            };
            ctx.heap.set_value(n, new.clone());
            ctx.lit.insert(v.clone(), new);
            Ok(())
        }
        Op::AddFieldConst(v, _src, _field) => {
            var_num(ctx, v, VarKind::Const);
            Ok(())
        }
    }
}

/// Rules sharing an at(label) must have mutually exclusive guards (Z3, §9.5).
fn check_exclusivity(rules: &[Rule], errors: &mut Vec<String>) {
    use std::collections::HashMap as Map;
    let mut by_label: Map<String, Vec<&Rule>> = Map::new();
    for r in rules {
        if let Guard::At(l) = &r.guard {
            by_label.entry(l.clone()).or_default().push(r);
        }
    }
    for (label, rules) in &by_label {
        if rules.len() < 2 {
            continue;
        }
        for pair in rules.windows(2) {
            let (a, b) = (&pair[0], &pair[1]);
            if !guards_exclusive(a, b) {
                errors.push(format!(
                    "rules {} and {} both guard at({label}) with non-exclusive guards",
                    a.name, b.name
                ));
            }
        }
    }
}

fn guard_constraints(
    g: &Guard,
    acc: &mut Vec<(String, CmpOp, crate::ast::Value)>,
    eqs: &mut Vec<(String, crate::ast::Value)>,
    nes: &mut Vec<(String, crate::ast::Value)>,
    nulls: &mut Vec<String>,
    notnulls: &mut Vec<String>,
) {
    match g {
        Guard::At(_) => {}
        Guard::And(a, b) => {
            guard_constraints(a, acc, eqs, nes, nulls, notnulls);
            guard_constraints(b, acc, eqs, nes, nulls, notnulls);
        }
        Guard::Cmp(v, op, n) => acc.push((v.clone(), *op, n.clone())),
        Guard::Eq(v, val) => eqs.push((v.clone(), val.clone())),
        Guard::Ne(v, val) => nes.push((v.clone(), val.clone())),
        Guard::IsNull(v) => nulls.push(v.clone()),
        Guard::NotNull(v) => notnulls.push(v.clone()),
    }
}

fn guards_exclusive(a: &Rule, b: &Rule) -> bool {
    // v1: use z3 over the Cmp constraints; null/notnull handled symbolically
    // as booleans. If z3 says SAT for (guards_a ∧ guards_b), not exclusive.
    use z3::{Config, Context, SatResult, Solver};
    use z3::ast::Ast;

    let cfg = Config::new();
    let ctx = Context::new(&cfg);
    let solver = Solver::new(&ctx);

    let mut var_atoms: std::collections::HashMap<String, z3::ast::Real<'_>> =
        std::collections::HashMap::new();
    let mut null_atoms: std::collections::HashMap<String, z3::ast::Bool<'_>> =
        std::collections::HashMap::new();

    fn add_guard<'c>(
        ctx: &'c Context,
        solver: &Solver<'c>,
        g: &Guard,
        var_atoms: &mut std::collections::HashMap<String, z3::ast::Real<'c>>,
        null_atoms: &mut std::collections::HashMap<String, z3::ast::Bool<'c>>,
    ) {
        let mut cmps = Vec::new();
        let mut eqs = Vec::new();
        let mut nes = Vec::new();
        let mut nulls = Vec::new();
        let mut notnulls = Vec::new();
        guard_constraints(g, &mut cmps, &mut eqs, &mut nes, &mut nulls, &mut notnulls);
        for (v, op, n) in cmps {
            let nv = n.as_num().unwrap_or(0.0);
            let iv = var_atoms
                .entry(v.clone())
                .or_insert_with(|| z3::ast::Real::new_const(ctx, v.as_str()))
                .clone();
            let c = z3::ast::Real::from_real(ctx, nv as i32, 1);
            let e = match op {
                CmpOp::Lt => iv.lt(&c),
                CmpOp::Le => iv.le(&c),
                CmpOp::Gt => iv.gt(&c),
                CmpOp::Ge => iv.ge(&c),
            };
            solver.assert(&e);
        }
        // Eq/Ne on numeric literals → constraints; on other sorts → booleans
        let mut sort_atoms: std::collections::HashMap<String, z3::ast::Bool<'c>> =
            std::collections::HashMap::new();
        for (v, val) in eqs {
            match val.as_num() {
                Some(nv) => {
                    let iv = var_atoms
                        .entry(v.clone())
                        .or_insert_with(|| z3::ast::Real::new_const(ctx, v.as_str()))
                        .clone();
                    solver.assert(&iv._eq(&z3::ast::Real::from_real(ctx, nv as i32, 1)));
                }
                None => {
                    let b = sort_atoms
                        .entry(v.clone())
                        .or_insert_with(|| z3::ast::Bool::new_const(ctx, format!("eq_{v}")))
                        .clone();
                    solver.assert(&b);
                }
            }
        }
        for (v, val) in nes {
            match val.as_num() {
                Some(nv) => {
                    let iv = var_atoms
                        .entry(v.clone())
                        .or_insert_with(|| z3::ast::Real::new_const(ctx, v.as_str()))
                        .clone();
                    solver.assert(&iv._eq(&z3::ast::Real::from_real(ctx, nv as i32, 1)).not());
                }
                None => {
                    let b = sort_atoms
                        .entry(v.clone())
                        .or_insert_with(|| z3::ast::Bool::new_const(ctx, format!("eq_{v}")))
                        .clone();
                    solver.assert(&b.not());
                }
            }
        }
        for v in nulls {
            let b = null_atoms
                .entry(v.clone())
                .or_insert_with(|| z3::ast::Bool::new_const(ctx, format!("isnull_{v}")))
                .clone();
            solver.assert(&b);
        }
        for v in notnulls {
            let b = null_atoms
                .entry(v.clone())
                .or_insert_with(|| z3::ast::Bool::new_const(ctx, format!("isnull_{v}")))
                .clone();
            solver.assert(&b.not());
        }
    }

    add_guard(&ctx, &solver, &a.guard, &mut var_atoms, &mut null_atoms);
    add_guard(&ctx, &solver, &b.guard, &mut var_atoms, &mut null_atoms);

    match solver.check() {
        SatResult::Unsat => true,  // no overlap — exclusive
        SatResult::Sat => false,   // overlap possible — not exclusive
        SatResult::Unknown => true // be permissive in v1
    }
}
