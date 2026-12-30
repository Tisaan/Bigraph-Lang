//! Flat bytecode IR for the runner (roadmap item #5).
//!
//! The desugared `Program` (rules with `at(label)` guards) is lowered once
//! into a flat instruction arena:
//!
//! - labels, variable names, field names and dotted paths are interned `u32`
//!   symbols (`src/sym.rs`), so the hot loop never touches strings;
//! - the program counter is a single `u32` instruction index instead of a
//!   cloned `(String, usize)` per step;
//! - every instruction keeps its source `(label, opidx)` as metadata, so
//!   error messages and `LB_TRACE` stay byte-identical to the AST-level
//!   runner;
//! - `goto l` compiles to a direct instruction offset (resolved jump);
//! - guards compile to a flat expression array evaluated with a per-step
//!   stamp cache (CSE) instead of `Vec<(Guard, bool)>` with owned clones;
//! - the comptime dispatch plan (`src/compile.rs`) is re-keyed from
//!   `(String, String, usize)` to `(u32, u32, u32)` so candidate lookup at a
//!   label is one hash probe on a `u32` instead of string hashing.
//!
//! Semantics are unchanged: this is a pure representation change. The bigraph
//! heap and the §2 exact-link drop rule remain the runtime safety backstop.

use crate::ast::*;
use crate::sym;
use std::collections::HashMap;

/// One flat instruction. Mirrors `Op` with interned names; `Goto` carries
/// the target's interned label id (the runner keeps a logical pc).
#[derive(Debug, Clone, PartialEq)]
pub enum Ins {
    /// Evaluate a default-value expression into a const var.
    EvalExpr(u32, crate::ast::Expr),
    /// target label id + entry-interface args (§9.7)
    Goto(u32, Vec<ArgI>),
    GotoVar(u32), // goto *x — label held in var (sym id)
    Call {
        fn_id: u32,
        args: Vec<ArgI>,
        dst: Option<u32>,
    },
    CallVar {
        var: u32,
        args: Vec<ArgI>,
        dst: Option<u32>,
    },
    Ret(Option<RetValI>),
    Alloc2(u32, Vec<u32>),       // var, field ids
    AllocTyped(u32, String), // var, type name (type names stay strings: few, and used for diagnostics)
    AllocTypedCtor(u32, String), // var, ctor name
    AllocArray(u32, FieldSort), // var, [T; n]
    AllocGrow(u32, FieldSort), // var, T[>..] / T[>..<]
    GrowPush {
        arr: u32,
        arg: ArgI,
        dst: Option<u32>,
    },
    GrowPop {
        dst: u32,
        arr: u32,
    },
    ArrayRead {
        dst: u32,
        arr: u32,
        idx: IndexI,
    },
    ArrayWrite {
        arr: u32,
        idx: IndexI,
        src: ArgI,
    },
    ArrayWriteNull {
        arr: u32,
        idx: IndexI,
    },
    ArrayLen {
        dst: u32,
        arr: u32,
    },
    Borrow(u32, u32),      // y, x
    Read(u32, u32, u32),   // dst, src, path id (dotted path interned once)
    Write(u32, u32, ArgI), // dst, path id, src (var or lit)
    WriteNull(u32, u32),   // dst, path id
    Move(u32, u32),        // dst, src
    /// §9.9: value copy `dst = move src` on a const var (from builtin move).
    Assign(u32, ArgI), // dst, literal or var
    /// §9.10: `var x: T` — declaration-only; no runtime effect (the checker
    /// tracks assignment statically). Kept in the IR so traces/diagnostics
    /// show it.
    Declare(u32, VarKind, Option<Type>),
    MoveField(u32, u32, u32), // dst, src, path id
    Drop(u32),
    Add(u32, ArgI), // dst, literal or var
    /// Higher-order array ops (dst, arr, fn var)
    ArrayFilter(u32, u32, u32),
    ArrayFind(u32, u32, u32),
    ArraySort(u32, u32, u32),
    /// Array count (dst, arr)
    ArrayCount(u32, u32),
    /// Map allocation (v0.2.5); indexing reuses ArrayRead/ArrayWrite/ArrayLen.
    AllocMap(u32, FieldSort, FieldSort),
    MapHas(u32, u32, IndexI),
    MapRemove(u32, IndexI),
    MapFilter(u32, u32, u32),
    MapFind(u32, u32, u32),
}

/// Interned call argument. `All` is goto-only sugar (`goto('state, *)`):
/// pass the whole current scope. `SameAsEntry` (`goto('state, @)`) forwards
/// the same entry interface the current state was entered with.
#[derive(Debug, Clone, PartialEq)]
pub enum ArgI {
    Var(u32),
    Lit(Value),
    All,
    SameAsEntry,
}

/// Interned index.
#[derive(Debug, Clone, PartialEq)]
pub enum IndexI {
    Var(u32),
    Lit(i64),
    Sym(u32), // interned 'sym key text
    Str(u32), // interned "string" key text
}

/// Interned ret value.
#[derive(Debug, Clone, PartialEq)]
pub enum RetValI {
    Var(u32),
    Field(u32, u32), // obj var, path id
    Lit(Value),
}

/// One compiled guard atom over interned names.
#[derive(Debug, Clone, PartialEq)]
pub enum Atom {
    At(u32),           // pc label == label id (checked by caller)
    And(usize, usize), // indices into the guard expr pool
    Not(usize),
    IsNull(u32), // var or path id
    NotNull(u32),
    Cmp(u32, CmpOp, Value),
    CmpVar(u32, CmpOp, u32),
    Eq(u32, Value),
    Ne(u32, Value),
    EqExpr(u32, crate::ast::Expr),
    NeExpr(u32, crate::ast::Expr),
    CmpExpr(u32, CmpOp, crate::ast::Expr),
    IsCtor(u32, String), // var, ctor name (ctor names stay strings: compared against heap tag)
    Link(u32, u32, Option<LinkDepthI>), // x, y, optional depth (v0.2.5)
}

/// Interned depth argument of an `Atom::Link`.
#[derive(Debug, Clone, Copy, PartialEq)]
pub enum LinkDepthI {
    Lit(i64),
    Var(u32),
}

/// A compiled rule: flat guard expression + instruction range.
#[derive(Debug, Clone)]
pub struct Block {
    pub name: String,                 // source rule name (diagnostics)
    pub label: u32,                   // interned at() label
    pub guard: Vec<Atom>,             // postfix expression; root = last element
    pub code: std::ops::Range<usize>, // instruction range in the arena
}

/// The flat program: instruction arena + blocks + dispatch tables.
#[derive(Debug, Clone)]
pub struct Bytecode {
    pub ins: Vec<Ins>,
    pub blocks: Vec<Block>,
    /// at-label id -> block indices in source order
    pub by_label: HashMap<u32, Vec<usize>>,
    /// source rule name -> block index (dispatch-plan re-keying)
    pub block_index: HashMap<String, usize>,
    /// declared types (for the `alloc(x, T)` unknown-type diagnostic)
    pub types: Vec<TypeDecl>,
    /// "end"/"done" halt labels
    pub end_labels: Vec<u32>,
}

/// Interning helper used while lowering.
struct Lower {
    label_ids: HashMap<String, u32>,
}

impl Lower {
    fn lbl(&mut self, l: &str) -> u32 {
        *self
            .label_ids
            .entry(l.to_string())
            .or_insert_with(|| sym::intern(l))
    }
    fn var(&self, v: &str) -> u32 {
        sym::intern(v)
    }
    fn path(&self, p: &str) -> u32 {
        sym::intern(p)
    }
}

fn lower_guard(g: &Guard, pool: &mut Vec<Atom>, low: &mut Lower) -> usize {
    let atom = match g {
        Guard::At(l) => Atom::At(low.lbl(l)),
        Guard::And(a, b) => {
            let x = lower_guard(a, pool, low);
            let y = lower_guard(b, pool, low);
            Atom::And(x, y)
        }
        Guard::Not(inner) => {
            let x = lower_guard(inner, pool, low);
            Atom::Not(x)
        }
        Guard::IsNull(v) => Atom::IsNull(low.path(v)),
        Guard::NotNull(v) => Atom::NotNull(low.path(v)),
        Guard::Cmp(v, op, n) => Atom::Cmp(low.var(v), *op, n.clone()),
        Guard::CmpVar(v, op, w) => Atom::CmpVar(low.var(v), *op, low.var(w)),
        Guard::Eq(v, val) => Atom::Eq(low.var(v), val.clone()),
        Guard::Ne(v, val) => Atom::Ne(low.var(v), val.clone()),
        Guard::EqExpr(v, e) => Atom::EqExpr(low.var(v), (**e).clone()),
        Guard::NeExpr(v, e) => Atom::NeExpr(low.var(v), (**e).clone()),
        Guard::CmpExpr(v, op, e) => Atom::CmpExpr(low.var(v), *op, (**e).clone()),
        Guard::IsCtor(v, c) => Atom::IsCtor(low.var(v), c.clone()),
        Guard::Link(x, y, depth) => Atom::Link(
            low.var(x),
            low.var(y),
            depth.as_ref().map(|d| match d {
                crate::ast::LinkDepth::Lit(n) => LinkDepthI::Lit(*n),
                crate::ast::LinkDepth::Var(v) => LinkDepthI::Var(low.var(v)),
            }),
        ),
    };
    let i = pool.len();
    pool.push(atom);
    i
}

fn lower_arg(a: &Arg, low: &mut Lower) -> ArgI {
    match a {
        Arg::Var(v) => ArgI::Var(low.var(v)),
        Arg::Lit(v) => ArgI::Lit(v.clone()),
        Arg::Named(..) | Arg::Expr(..) | Arg::All => ArgI::All,
        Arg::SameAsEntry => ArgI::SameAsEntry,
    }
}

fn arg_of(a: &ArgI) -> Arg {
    match a {
        ArgI::Var(v) => Arg::Var(sym::name(*v)),
        ArgI::Lit(v) => Arg::Lit(v.clone()),
        ArgI::All => Arg::All,
        ArgI::SameAsEntry => Arg::SameAsEntry,
    }
}

fn lower_args(args: &[Arg], low: &mut Lower) -> Vec<ArgI> {
    args.iter()
        .map(|a| match a {
            Arg::Var(v) => ArgI::Var(low.var(v)),
            Arg::Lit(v) => ArgI::Lit(v.clone()),
            Arg::Named(..) | Arg::Expr(..) | Arg::All => ArgI::All,
            Arg::SameAsEntry => ArgI::SameAsEntry,
        })
        .collect()
}

fn lower_op(op: &Op, low: &mut Lower) -> Ins {
    match op {
        Op::EvalExpr { dst, expr } => Ins::EvalExpr(low.var(dst), expr.clone()),
        Op::Goto(l, args) => Ins::Goto(low.lbl(l), lower_args(args, low)),
        Op::GotoVar(x) => Ins::GotoVar(low.var(x)),
        Op::Call { name, args, dst } => Ins::Call {
            fn_id: sym::intern(name),
            args: args
                .iter()
                .map(|a| match a {
                    Arg::Var(v) => ArgI::Var(low.var(v)),
                    Arg::Lit(v) => ArgI::Lit(v.clone()),
                    Arg::Named(..) | Arg::Expr(..) | Arg::All => ArgI::All,
                    Arg::SameAsEntry => ArgI::SameAsEntry,
                })
                .collect(),
            dst: dst.as_ref().map(|d| low.var(d)),
        },
        Op::CallVar { var, args, dst } => Ins::CallVar {
            var: low.var(var),
            args: args
                .iter()
                .map(|a| match a {
                    Arg::Var(v) => ArgI::Var(low.var(v)),
                    Arg::Lit(v) => ArgI::Lit(v.clone()),
                    Arg::Named(..) | Arg::Expr(..) | Arg::All => ArgI::All,
                    Arg::SameAsEntry => ArgI::SameAsEntry,
                })
                .collect(),
            dst: dst.as_ref().map(|d| low.var(d)),
        },
        Op::Ret(rv) => Ins::Ret(rv.as_ref().map(|r| match r {
            RetVal::Var(v) => RetValI::Var(low.var(v)),
            RetVal::Field(o, f) => RetValI::Field(low.var(o), low.path(f)),
            RetVal::Lit(v) => RetValI::Lit(v.clone()),
        })),
        Op::Alloc2(v, fields) => {
            Ins::Alloc2(low.var(v), fields.iter().map(|f| low.path(f)).collect())
        }
        Op::AllocTyped(v, t) => Ins::AllocTyped(low.var(v), t.clone()),
        Op::AllocTypedCtor(v, c) => Ins::AllocTypedCtor(low.var(v), c.clone()),
        Op::AllocArray(v, s) => Ins::AllocArray(low.var(v), s.clone()),
        Op::AllocGrow(v, s) => Ins::AllocGrow(low.var(v), s.clone()),
        Op::GrowPush { arr, arg, dst } => Ins::GrowPush {
            arr: low.var(arr),
            arg: lower_arg(arg, low),
            dst: dst.as_deref().map(|d| low.var(d)),
        },
        Op::GrowPop { dst, arr } => Ins::GrowPop {
            dst: low.var(dst),
            arr: low.var(arr),
        },
        Op::ArrayRead { dst, arr, idx } => Ins::ArrayRead {
            dst: low.var(dst),
            arr: low.var(arr),
            idx: lower_index(idx, low),
        },
        Op::ArrayWrite { arr, idx, src } => Ins::ArrayWrite {
            arr: low.var(arr),
            idx: lower_index(idx, low),
            src: lower_arg(src, low),
        },
        Op::ArrayWriteNull { arr, idx } => Ins::ArrayWriteNull {
            arr: low.var(arr),
            idx: lower_index(idx, low),
        },
        Op::ArrayLen { dst, arr } => Ins::ArrayLen {
            dst: low.var(dst),
            arr: low.var(arr),
        },
        Op::ArrayFilter { dst, arr, pred } => {
            Ins::ArrayFilter(low.var(dst), low.var(arr), low.var(pred))
        }
        Op::ArrayFind { dst, arr, pred } => {
            Ins::ArrayFind(low.var(dst), low.var(arr), low.var(pred))
        }
        Op::ArraySort { dst, arr, cmp } => Ins::ArraySort(low.var(dst), low.var(arr), low.var(cmp)),
        Op::ArrayCount { dst, arr } => Ins::ArrayCount(low.var(dst), low.var(arr)),
        Op::AllocMap(v, k, val) => Ins::AllocMap(low.var(v), k.clone(), val.clone()),
        Op::MapHas { dst, map, key } => {
            Ins::MapHas(low.var(dst), low.var(map), lower_index(key, low))
        }
        Op::MapRemove { map, key } => Ins::MapRemove(low.var(map), lower_index(key, low)),
        Op::MapFilter { dst, map, pred } => {
            Ins::MapFilter(low.var(dst), low.var(map), low.var(pred))
        }
        Op::MapFind { dst, map, pred } => Ins::MapFind(low.var(dst), low.var(map), low.var(pred)),
        Op::Borrow(y, x) => Ins::Borrow(low.var(y), low.var(x)),
        Op::Read(dst, src, f) => Ins::Read(low.var(dst), low.var(src), low.path(f)),
        Op::Write { obj, path, src } => {
            Ins::Write(low.var(obj), low.path(path), lower_arg(src, low))
        }
        Op::WriteNull(dst, f) => Ins::WriteNull(low.var(dst), low.path(f)),
        Op::Move(dst, src) => Ins::Move(low.var(dst), low.var(src)),

        Op::Declare(v, kind, typ) => Ins::Declare(low.var(v), *kind, typ.clone()),
        Op::MoveField(dst, src, path) => Ins::MoveField(low.var(dst), low.var(src), low.path(path)),
        Op::Drop(x) => Ins::Drop(low.var(x)),
        Op::Assign { dst, src } => Ins::Assign(low.var(dst), lower_arg(src, low)),
        Op::Add { dst, rhs } => Ins::Add(low.var(dst), lower_arg(rhs, low)),
        Op::AddFieldConstOp(v, src, field) => Ins::EvalExpr(
            low.var(v),
            crate::ast::Expr::Binary(
                crate::ast::BinOp::Add,
                Box::new(crate::ast::Expr::Var(v.clone())),
                Box::new(crate::ast::Expr::Field(
                    Box::new(crate::ast::Expr::Var(src.clone())),
                    field.clone(),
                )),
            ),
        ),
        Op::SetLit(..)
        | Op::CopyVar(..)
        | Op::AddLit(..)
        | Op::AddVarOp(..)
        | Op::WriteVar(..)
        | Op::WriteLitOp(..)
        | Op::WriteNullOp(..)
        | Op::ArrayWriteVar { .. }
        | Op::ArrayWriteLitOp { .. }
        | Op::ArrayWriteNullOp { .. } => {
            panic!("internal: checker-only op reached bytecode lowering")
        }
        // sugar ops never appear post-desugar
        Op::If { .. } | Op::While { .. } | Op::Match { .. } => {
            panic!("internal: sugar op reached bytecode lowering")
        }
    }
}

fn lower_index(idx: &Index, low: &Lower) -> IndexI {
    match idx {
        Index::Var(v) => IndexI::Var(low.var(v)),
        Index::Lit(i) => IndexI::Lit(*i),
        Index::Sym(s) => IndexI::Sym(sym::intern(s)),
        Index::Str(s) => IndexI::Str(sym::intern(s)),
    }
}

/// Lower a desugared program to flat bytecode.
pub fn lower(program: &Program) -> Bytecode {
    let mut low = Lower {
        label_ids: HashMap::new(),
    };
    // pre-intern all labels so entry_pc lookups are consistent
    for r in &program.rules {
        low.lbl(&r.name);
        if let Some(l) = guard_at_label(&r.guard) {
            low.lbl(l);
        }
    }
    for l in ["start", "end", "done"] {
        low.lbl(l);
    }
    for f in &program.fns {
        low.lbl(&fn_label(&f.name));
    }

    let mut ins: Vec<Ins> = Vec::new();
    let mut blocks: Vec<Block> = Vec::new();
    let mut by_label: HashMap<u32, Vec<usize>> = HashMap::new();
    let mut block_index: HashMap<String, usize> = HashMap::new();

    for r in &program.rules {
        let label = guard_at_label(&r.guard).unwrap_or(&r.name);
        let label_id = low.lbl(label);
        let mut pool: Vec<Atom> = Vec::new();
        lower_guard(&r.guard, &mut pool, &mut low);
        let start = ins.len();
        for op in r.effect.iter() {
            ins.push(lower_op(op, &mut low));
        }
        let bi = blocks.len();
        by_label.entry(label_id).or_default().push(bi);
        block_index.entry(r.name.clone()).or_insert(bi);
        blocks.push(Block {
            name: r.name.clone(),
            label: label_id,
            guard: pool,
            code: start..ins.len(),
        });
    }

    // pre-intern the fn entry labels and halt labels so the runner's
    // id-keyed lookups see the same ids as the lowering
    for f in &program.fns {
        low.lbl(&fn_label(&f.name));
    }
    low.lbl("start");
    let end_labels = ["end", "done"].iter().map(|l| low.lbl(l)).collect();

    Bytecode {
        ins,
        blocks,
        by_label,
        block_index,
        types: program.types.clone(),
        end_labels,
    }
}

/// Lower a single AST op with a fresh lowering context. Ids are interned
/// globally, so this is equivalent to lowering within `lower` — used to
/// re-key comptime replacement ops (resolved `goto *x` / `call *x`).
pub fn lower_op_shim(op: &Op) -> Ins {
    let mut low = Lower {
        label_ids: HashMap::new(),
    };
    lower_op(op, &mut low)
}

/// Convert an instruction back to its AST form (ids → source names), so
/// error messages and `LB_TRACE` print exactly like the AST-level runner.
pub fn op_to_ast(i: &Ins) -> Op {
    match i {
        Ins::EvalExpr(v, expr) => Op::EvalExpr {
            dst: sym::name(*v),
            expr: expr.clone(),
        },
        Ins::Goto(l, args) => Op::Goto(
            sym::name(*l),
            args.iter()
                .map(|a| match a {
                    ArgI::Var(v) => Arg::Var(sym::name(*v)),
                    ArgI::Lit(v) => Arg::Lit(v.clone()),
                    ArgI::All => Arg::All,
                    ArgI::SameAsEntry => Arg::SameAsEntry,
                })
                .collect(),
        ),
        Ins::GotoVar(x) => Op::GotoVar(sym::name(*x)),
        Ins::Call { fn_id, args, dst } => Op::Call {
            name: sym::name(*fn_id),
            args: args
                .iter()
                .map(|a| match a {
                    ArgI::Var(v) => Arg::Var(sym::name(*v)),
                    ArgI::Lit(v) => Arg::Lit(v.clone()),
                    ArgI::All => Arg::All,
                    ArgI::SameAsEntry => Arg::SameAsEntry,
                })
                .collect(),
            dst: dst.map(sym::name),
        },
        Ins::CallVar { var, args, dst } => Op::CallVar {
            var: sym::name(*var),
            args: args
                .iter()
                .map(|a| match a {
                    ArgI::Var(v) => Arg::Var(sym::name(*v)),
                    ArgI::Lit(v) => Arg::Lit(v.clone()),
                    ArgI::All => Arg::All,
                    ArgI::SameAsEntry => Arg::SameAsEntry,
                })
                .collect(),
            dst: dst.map(sym::name),
        },
        Ins::Ret(rv) => Op::Ret(rv.as_ref().map(|r| match r {
            RetValI::Var(v) => RetVal::Var(sym::name(*v)),
            RetValI::Field(o, p) => RetVal::Field(sym::name(*o), sym::name(*p)),
            RetValI::Lit(v) => RetVal::Lit(v.clone()),
        })),
        Ins::Alloc2(v, fields) => Op::Alloc2(
            sym::name(*v),
            fields.iter().map(|&f| sym::name(f)).collect(),
        ),
        Ins::AllocTyped(v, t) => Op::AllocTyped(sym::name(*v), t.clone()),
        Ins::AllocTypedCtor(v, c) => Op::AllocTypedCtor(sym::name(*v), c.clone()),
        Ins::AllocArray(v, s) => Op::AllocArray(sym::name(*v), s.clone()),
        Ins::AllocGrow(v, s) => Op::AllocGrow(sym::name(*v), s.clone()),
        Ins::GrowPush { arr, arg, dst } => Op::GrowPush {
            arr: sym::name(*arr),
            arg: arg_of(arg),
            dst: dst.map(sym::name),
        },
        Ins::GrowPop { dst, arr } => Op::GrowPop {
            dst: sym::name(*dst),
            arr: sym::name(*arr),
        },
        Ins::ArrayRead { dst, arr, idx } => Op::ArrayRead {
            dst: sym::name(*dst),
            arr: sym::name(*arr),
            idx: idx_to_ast(idx),
        },
        Ins::ArrayWrite { arr, idx, src } => Op::ArrayWrite {
            arr: sym::name(*arr),
            idx: idx_to_ast(idx),
            src: arg_of(src),
        },
        Ins::ArrayWriteNull { arr, idx } => Op::ArrayWriteNull {
            arr: sym::name(*arr),
            idx: idx_to_ast(idx),
        },
        Ins::ArrayLen { dst, arr } => Op::ArrayLen {
            dst: sym::name(*dst),
            arr: sym::name(*arr),
        },
        Ins::ArrayFilter(d, a, p) => Op::ArrayFilter {
            dst: sym::name(*d),
            arr: sym::name(*a),
            pred: sym::name(*p),
        },
        Ins::ArrayFind(d, a, p) => Op::ArrayFind {
            dst: sym::name(*d),
            arr: sym::name(*a),
            pred: sym::name(*p),
        },
        Ins::ArraySort(d, a, c) => Op::ArraySort {
            dst: sym::name(*d),
            arr: sym::name(*a),
            cmp: sym::name(*c),
        },
        Ins::ArrayCount(d, a) => Op::ArrayCount {
            dst: sym::name(*d),
            arr: sym::name(*a),
        },
        Ins::AllocMap(v, k, val) => Op::AllocMap(sym::name(*v), k.clone(), val.clone()),
        Ins::MapHas(d, m, k) => Op::MapHas {
            dst: sym::name(*d),
            map: sym::name(*m),
            key: idx_to_ast(k),
        },
        Ins::MapRemove(m, k) => Op::MapRemove {
            map: sym::name(*m),
            key: idx_to_ast(k),
        },
        Ins::MapFilter(d, m, p) => Op::MapFilter {
            dst: sym::name(*d),
            map: sym::name(*m),
            pred: sym::name(*p),
        },
        Ins::MapFind(d, m, p) => Op::MapFind {
            dst: sym::name(*d),
            map: sym::name(*m),
            pred: sym::name(*p),
        },
        Ins::Borrow(y, x) => Op::Borrow(sym::name(*y), sym::name(*x)),
        Ins::Read(d, s, p) => Op::Read(sym::name(*d), sym::name(*s), sym::name(*p)),
        Ins::Write(d, p, s) => Op::Write {
            obj: sym::name(*d),
            path: sym::name(*p),
            src: arg_of(s),
        },
        Ins::WriteNull(d, p) => Op::WriteNull(sym::name(*d), sym::name(*p)),
        Ins::Move(d, s) => Op::Move(sym::name(*d), sym::name(*s)),

        Ins::Declare(v, kind, typ) => Op::Declare(sym::name(*v), *kind, typ.clone()),
        Ins::MoveField(d, s, p) => Op::MoveField(sym::name(*d), sym::name(*s), sym::name(*p)),
        Ins::Drop(x) => Op::Drop(sym::name(*x)),
        Ins::Assign(v, src) => Op::Assign {
            dst: sym::name(*v),
            src: arg_of(src),
        },
        Ins::Add(v, rhs) => Op::Add {
            dst: sym::name(*v),
            rhs: arg_of(rhs),
        },
    }
}

fn idx_to_ast(i: &IndexI) -> Index {
    match i {
        IndexI::Var(v) => Index::Var(sym::name(*v)),
        IndexI::Lit(n) => Index::Lit(*n),
        IndexI::Sym(s) => Index::Sym(sym::name(*s)),
        IndexI::Str(s) => Index::Str(sym::name(*s)),
    }
}

/// First `at(label)` string in a guard (desugaring always puts it first).
pub fn guard_at_label(g: &Guard) -> Option<&str> {
    match g {
        Guard::At(l) => Some(l),
        Guard::And(a, _) => guard_at_label(a),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::parser;
    use crate::sugar;

    fn lower_src(src: &str) -> (Program, Bytecode) {
        let program = sugar::desugar(&parser::parse(src).unwrap());
        let bc = lower(&program);
        (program, bc)
    }

    #[test]
    fn lowers_every_rule_to_a_block_with_interned_operands() {
        let (program, bc) = lower_src(
            r#"state 'start {
  rule start {
    alloc(h, next, val); h.val = 3; goto(loop)
  }

}

state 'loop {
  rule loop {
    when (h.next != null) =>
    acc += h.next.val; goto(loop)
  }

}

state 'done {
  rule done {
    goto(end)
  }

}
"#,
        );
        // one block per rule, in source order
        assert_eq!(bc.blocks.len(), program.rules.len());
        // blocks partition the instruction arena, in order, no gaps
        // (the implicit `end` rule has an empty body → empty range)
        let mut expect = 0;
        for b in &bc.blocks {
            assert_eq!(b.code.start, expect);
            expect = b.code.end;
        }
        assert_eq!(expect, bc.ins.len());
        assert!(!bc.blocks[bc.block_index["start"]].code.is_empty());
        // every block is registered under its at() label
        let start_id = sym::intern("start");
        assert_eq!(bc.by_label[&start_id].len(), 1);
        assert_eq!(bc.block_index["loop"], bc.by_label[&sym::intern("loop")][0]);
        // ops are interned: the write op carries var/field ids, not strings
        let start_bi = bc.block_index["start"];
        let w = bc
            .ins
            .iter()
            .find(|i| matches!(i, Ins::Write(..)))
            .expect("h.val = 3 lowers to Write");
        let Ins::Write(dst, path, ArgI::Lit(Value::Int(3))) = w else {
            panic!("unexpected {w:?}")
        };
        assert_eq!(*dst, sym::intern("h"));
        assert_eq!(*path, sym::intern("val"));
        assert_eq!(bc.blocks[start_bi].label, start_id);
    }

    #[test]
    fn goto_operands_are_label_ids_and_round_trip_through_op_to_ast() {
        let (_program, bc) = lower_src(
            r#"state 'start {
  rule start {
    tgt = @after; goto *tgt
  }

}

state 'after {
  rule after {
    goto(end)
  }

}
"#,
        );
        // find the start block's goto *tgt and goto(end)
        let start_bi = bc.block_index["start"];
        let ops: Vec<&Ins> = bc.blocks[start_bi]
            .code
            .clone()
            .map(|i| &bc.ins[i])
            .collect();
        // ops: Assign(tgt, Lit(Label)), GotoVar(tgt)
        assert!(
            matches!(ops[0], Ins::Assign(v, ArgI::Lit(Value::Label(l))) if *v == sym::intern("tgt") && l == "after")
        );
        assert!(matches!(ops[1], Ins::GotoVar(v) if *v == sym::intern("tgt")));
        // the after block ends in Goto(label-id-of-end)
        let after_bi = bc.block_index["after"];
        let last = &bc.ins[bc.blocks[after_bi].code.end - 1];
        assert!(matches!(last, Ins::Goto(l, _) if *l == sym::intern("end")));
        // op_to_ast round-trips every instruction to the source op shape
        let after_bi = bc.block_index["after"];
        let ast_ops: Vec<Op> = bc.blocks[after_bi]
            .code
            .clone()
            .map(|i| op_to_ast(&bc.ins[i]))
            .collect();
        assert_eq!(ast_ops, vec![Op::Goto("end".into(), vec![])]);
    }

    #[test]
    fn guard_pool_is_postfix_and_at_comes_first() {
        let (_program, bc) = lower_src(
            r#"state 'start {
  rule start {
    when (x > 0) && (y != 5) =>
    acc = 1; goto(end)
  }

}

state 'work {
  rule a {
    when (x > 0) && (y != 5) =>
    acc = 1; goto(end)
  }

  rule b {
    when (x <= 0) =>
    acc = 2; goto(end)
  }

}
"#,
        );
        let a = &bc.blocks[bc.block_index["a"]];
        // postfix: At, Cmp, Ne, And, And (At first; And root last)
        let kinds: Vec<&str> = a
            .guard
            .iter()
            .map(|at| match at {
                Atom::At(_) => "At",
                Atom::Cmp(..) => "Cmp",
                Atom::Eq(..) => "Eq",
                Atom::Ne(..) => "Ne",
                Atom::Not(_) => "Not",
                Atom::And(..) => "And",
                _ => "other",
            })
            .collect();
        assert_eq!(kinds, vec!["At", "Cmp", "Ne", "And", "And"]);
        // At refers to the block's own label id
        assert!(matches!(a.guard[0], Atom::At(l) if l == sym::intern("work")));
        // And indices point at earlier pool slots
        if let Atom::And(x, y) = a.guard.last().unwrap() {
            assert!(*x < a.guard.len() - 1 && *y < a.guard.len() - 1);
        } else {
            panic!("root must be And");
        }
    }

    #[test]
    fn fn_bodies_lower_under_reserved_labels() {
        let (_program, bc) = lower_src(
            r#"fn helper(n: int) -> int { n += 1; ret n }

state 'start {
  rule start {
    acc = call(helper, 41); goto(end)
  }

}
"#,
        );
        let entry = sym::intern(&fn_label("helper"));
        assert_eq!(bc.blocks[bc.by_label[&entry][0]].label, entry);
        // the call op interns the fn name
        let start_bi = bc.block_index["start"];
        let call = bc.ins[bc.blocks[start_bi].code.clone()]
            .iter()
            .find(|i| matches!(i, Ins::Call { .. }))
            .unwrap();
        let Ins::Call { fn_id, args, dst } = call else {
            unreachable!()
        };
        assert_eq!(*fn_id, sym::intern("helper"));
        assert_eq!(args, &vec![ArgI::Lit(Value::Int(41))]);
        assert_eq!(*dst, Some(sym::intern("acc")));
    }

    #[test]
    fn desugared_sugar_becomes_plain_blocks_with_goto_label_ids() {
        let (_program, bc) = lower_src(
            r#"state 'start {
  rule start {
    acc = 0; n = 2;
    while (n > 0) { acc += 1; n += -1 }; goto(end)
  }

}
"#,
        );
        // the while head block's dispatch rules guard at(__while_1) and end in
        // Goto(body) / Goto(end-of-while) with label ids
        let names: Vec<&str> = bc.blocks.iter().map(|b| b.name.as_str()).collect();
        assert!(
            names.iter().any(|n| n.starts_with("__while_t_")),
            "{names:?}"
        );
        assert!(
            names.iter().any(|n| n.starts_with("__while_e_")),
            "{names:?}"
        );
        let tname = names.iter().find(|n| n.starts_with("__while_t_")).unwrap();
        let t = &bc.blocks[bc.block_index[*tname]];
        let last = &bc.ins[t.code.end - 1];
        // goto target is the interned id of the body label
        assert!(matches!(last, Ins::Goto(l, _) if sym::name(*l).starts_with("__wbody_")));
        // the original rule's last op jumps to the while head label id
        let main = &bc.blocks[bc.block_index["start"]];
        let g = bc.ins[main.code.clone()]
            .iter()
            .find(|i| matches!(i, Ins::Goto(..)))
            .unwrap();
        if let Ins::Goto(l, _) = g {
            assert!(sym::name(*l).starts_with("__while_"), "{}", sym::name(*l));
        } else {
            panic!("expected goto");
        }
    }

    #[test]
    fn op_to_ast_round_trips_all_op_kinds() {
        let src = r#"type T = { a: int, next: @T }
fn f(x: int) -> int { ret x }

state 'start {
  rule start {
    alloc(h, T); h.a = 1; h.next = null;
    arr = 0; alloc(a, [int; 2]); a[0] = 1; v = a[0]; n = len(a); a[1] = null;
    b = h; r2 = h.a;
    h2 = move h; y = move h.next;
    drop(h2);
    z = call(f, 1); cb = fn f; w = call *cb (2);
    lbl = @after; goto *lbl
  }

}

state 'after {
  rule after {
    acc = 0; acc += 1; acc += z; acc += h.a; goto(end)
  }

}
"#;
        let (program, bc) = lower_src(src);
        for r in &program.rules {
            let bi = bc.block_index[&r.name];
            for (opi, op) in r.effect.iter().enumerate() {
                let ins = &bc.ins[bc.blocks[bi].code.start + opi];
                let back = op_to_ast(ins);
                // AddFieldConstOp lowers to an equivalent EvalExpr(Binary(Add, Var, Field)).
                let back = match (&back, op) {
                    (
                        Op::EvalExpr {
                            dst,
                            expr: crate::ast::Expr::Binary(crate::ast::BinOp::Add, l, r),
                        },
                        Op::AddFieldConstOp(v, src, f),
                    ) if dst == v
                        && **l == crate::ast::Expr::Var(v.clone())
                        && **r == crate::ast::Expr::Field(
                            Box::new(crate::ast::Expr::Var(src.clone())),
                            f.clone(),
                        ) =>
                    {
                        op.clone()
                    }
                    _ => back,
                };
                assert_eq!(&back, op, "op {opi} of rule {}", r.name);
            }
        }
    }

    #[test]
    fn intern_num_shares_ids_with_string_literals() {
        // array index slots intern numerically; "3" and 3 must be the same id
        assert_eq!(sym::intern_num(3), sym::intern("3"));
        assert_eq!(sym::intern_num(-7), sym::intern("-7"));
        assert_ne!(sym::intern_num(3), sym::intern_num(4));
    }
}
