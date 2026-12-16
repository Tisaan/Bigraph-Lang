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
    Goto(u32),    // target label id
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
    ArrayRead {
        dst: u32,
        arr: u32,
        idx: IndexI,
    },
    ArrayWrite {
        arr: u32,
        idx: IndexI,
        src: u32,
    },
    ArrayWriteLit {
        arr: u32,
        idx: IndexI,
        val: Value,
    },
    ArrayWriteNull {
        arr: u32,
        idx: IndexI,
    },
    ArrayLen {
        dst: u32,
        arr: u32,
    },
    Borrow(u32, u32),          // y, x
    Read(u32, u32, u32),       // dst, src, path id (dotted path interned once)
    Write(u32, u32, u32),      // dst, path id, src
    WriteLit(u32, u32, Value), // dst, path id, lit
    WriteNull(u32, u32),       // dst, path id
    Move(u32, u32),            // dst, src
    MoveField(u32, u32, u32),  // dst, src, path id
    Drop(u32),
    Set(u32, Value),
    Add(u32, Value),
    AddFieldConst(u32, u32, u32), // v, src, path id
    AddVar(u32, u32),             // v, src
}

/// Interned call argument.
#[derive(Debug, Clone, PartialEq)]
pub enum ArgI {
    Var(u32),
    Lit(Value),
}

/// Interned index.
#[derive(Debug, Clone, PartialEq)]
pub enum IndexI {
    Var(u32),
    Lit(i64),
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
    Eq(u32, Value),
    Ne(u32, Value),
    IsCtor(u32, String), // var, ctor name (ctor names stay strings: compared against heap tag)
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
#[derive(Debug)]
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
        Guard::Eq(v, val) => Atom::Eq(low.var(v), val.clone()),
        Guard::Ne(v, val) => Atom::Ne(low.var(v), val.clone()),
        Guard::IsCtor(v, c) => Atom::IsCtor(low.var(v), c.clone()),
    };
    let i = pool.len();
    pool.push(atom);
    i
}

fn lower_op(op: &Op, low: &mut Lower) -> Ins {
    match op {
        Op::Goto(l) => Ins::Goto(low.lbl(l)),
        Op::GotoVar(x) => Ins::GotoVar(low.var(x)),
        Op::Call { name, args, dst } => Ins::Call {
            fn_id: sym::intern(name),
            args: args
                .iter()
                .map(|a| match a {
                    Arg::Var(v) => ArgI::Var(low.var(v)),
                    Arg::Lit(v) => ArgI::Lit(v.clone()),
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
        Op::ArrayRead { dst, arr, idx } => Ins::ArrayRead {
            dst: low.var(dst),
            arr: low.var(arr),
            idx: lower_index(idx, low),
        },
        Op::ArrayWrite { arr, idx, src } => Ins::ArrayWrite {
            arr: low.var(arr),
            idx: lower_index(idx, low),
            src: low.var(src),
        },
        Op::ArrayWriteLit { arr, idx, val } => Ins::ArrayWriteLit {
            arr: low.var(arr),
            idx: lower_index(idx, low),
            val: val.clone(),
        },
        Op::ArrayWriteNull { arr, idx } => Ins::ArrayWriteNull {
            arr: low.var(arr),
            idx: lower_index(idx, low),
        },
        Op::ArrayLen { dst, arr } => Ins::ArrayLen {
            dst: low.var(dst),
            arr: low.var(arr),
        },
        Op::Borrow(y, x) => Ins::Borrow(low.var(y), low.var(x)),
        Op::Read(dst, src, f) => Ins::Read(low.var(dst), low.var(src), low.path(f)),
        Op::Write(dst, f, src) => Ins::Write(low.var(dst), low.path(f), low.var(src)),
        Op::WriteLit(dst, f, val) => Ins::WriteLit(low.var(dst), low.path(f), val.clone()),
        Op::WriteNull(dst, f) => Ins::WriteNull(low.var(dst), low.path(f)),
        Op::Move(dst, src) => Ins::Move(low.var(dst), low.var(src)),
        Op::MoveField(dst, src, path) => Ins::MoveField(low.var(dst), low.var(src), low.path(path)),
        Op::Drop(x) => Ins::Drop(low.var(x)),
        Op::Set(v, val) => Ins::Set(low.var(v), val.clone()),
        Op::Add(v, val) => Ins::Add(low.var(v), val.clone()),
        Op::AddFieldConst(v, src, f) => Ins::AddFieldConst(low.var(v), low.var(src), low.path(f)),
        Op::AddVar(v, src) => Ins::AddVar(low.var(v), low.var(src)),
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
        Ins::Goto(l) => Op::Goto(sym::name(*l)),
        Ins::GotoVar(x) => Op::GotoVar(sym::name(*x)),
        Ins::Call { fn_id, args, dst } => Op::Call {
            name: sym::name(*fn_id),
            args: args
                .iter()
                .map(|a| match a {
                    ArgI::Var(v) => Arg::Var(sym::name(*v)),
                    ArgI::Lit(v) => Arg::Lit(v.clone()),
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
        Ins::ArrayRead { dst, arr, idx } => Op::ArrayRead {
            dst: sym::name(*dst),
            arr: sym::name(*arr),
            idx: idx_to_ast(idx),
        },
        Ins::ArrayWrite { arr, idx, src } => Op::ArrayWrite {
            arr: sym::name(*arr),
            idx: idx_to_ast(idx),
            src: sym::name(*src),
        },
        Ins::ArrayWriteLit { arr, idx, val } => Op::ArrayWriteLit {
            arr: sym::name(*arr),
            idx: idx_to_ast(idx),
            val: val.clone(),
        },
        Ins::ArrayWriteNull { arr, idx } => Op::ArrayWriteNull {
            arr: sym::name(*arr),
            idx: idx_to_ast(idx),
        },
        Ins::ArrayLen { dst, arr } => Op::ArrayLen {
            dst: sym::name(*dst),
            arr: sym::name(*arr),
        },
        Ins::Borrow(y, x) => Op::Borrow(sym::name(*y), sym::name(*x)),
        Ins::Read(d, s, p) => Op::Read(sym::name(*d), sym::name(*s), sym::name(*p)),
        Ins::Write(d, p, s) => Op::Write(sym::name(*d), sym::name(*p), sym::name(*s)),
        Ins::WriteLit(d, p, v) => Op::WriteLit(sym::name(*d), sym::name(*p), v.clone()),
        Ins::WriteNull(d, p) => Op::WriteNull(sym::name(*d), sym::name(*p)),
        Ins::Move(d, s) => Op::Move(sym::name(*d), sym::name(*s)),
        Ins::MoveField(d, s, p) => Op::MoveField(sym::name(*d), sym::name(*s), sym::name(*p)),
        Ins::Drop(x) => Op::Drop(sym::name(*x)),
        Ins::Set(v, val) => Op::Set(sym::name(*v), val.clone()),
        Ins::Add(v, val) => Op::Add(sym::name(*v), val.clone()),
        Ins::AddFieldConst(v, s, p) => {
            Op::AddFieldConst(sym::name(*v), sym::name(*s), sym::name(*p))
        }
        Ins::AddVar(v, s) => Op::AddVar(sym::name(*v), sym::name(*s)),
    }
}

fn idx_to_ast(i: &IndexI) -> Index {
    match i {
        IndexI::Var(v) => Index::Var(sym::name(*v)),
        IndexI::Lit(n) => Index::Lit(*n),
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
