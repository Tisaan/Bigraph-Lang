//! §9.9 (v0.2.4): the built-in registry — the "function-like special
//! instructions" (`alloc`, `borrow`, `move`, `drop`, `len`, …) exposed as
//! callable built-ins with a static `FnSig`. `call(alloc, T)` is sugar for
//! the historical `alloc(x, T)` instruction; both lower to the same op, so
//! the checker/runner semantics (ownership, exact-link drop rule §2) is
//! unchanged. `builtin name` makes a built-in a first-class value callable
//! with `call *x`.
//!
//! The surface syntax maps to built-ins as follows:
//!
//! | sugar                    | built-in call                          |
//! |--------------------------|----------------------------------------|
//! | `alloc(x, T)`            | `x = call(alloc, T)`                   |
//! | `alloc(x, f1, f2, …)`    | `x = call(alloc, shape(f1, f2, …))`    |
//! | `alloc(x, [T; n])`       | `x = call(alloc, [T; n])`              |
//! | `borrow(y, x)` / `y = &x`| `y = call(borrow, x)`                  |
//! | `y = x.f`                | `y = call(read, x, f)`                  |
//! | `x.f = y` / `= lit`      | `call(write, x, f, …)`                 |
//! | `x.f = null`             | `call(write_null, x, f)`               |
//! | `y = move x`             | `y = call(move, x)`                     |
//! | `y = move x.f.g`          | `y = call(move_field, x, f.g)`          |
//! | `drop(x)`                | `call(drop, x)`                       |
//! | `n = len(a)`              | `n = call(len, a)`                     |
//! | `a[i] = v` / `v = a[i]`  | `call(array_write, …)` / `call(array_read, …)` |
//! | `x += n` / `x += y`       | `x = call(add, x, n)` / `call(add, x, y)` |

use crate::ast::{FnSig, Sort, VarKind};

/// A built-in's static identity. The name is also the surface keyword.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Builtin {
    Alloc,
    Borrow,
    Read,
    Write,
    WriteNull,
    Move,
    MoveField,
    Drop,
    Len,
    ArrayRead,
    ArrayWrite,
    Add,
}

impl Builtin {
    pub fn name(self) -> &'static str {
        match self {
            Builtin::Alloc => "alloc",
            Builtin::Borrow => "borrow",
            Builtin::Read => "read",
            Builtin::Write => "write",
            Builtin::WriteNull => "write_null",
            Builtin::Move => "move",
            Builtin::MoveField => "move_field",
            Builtin::Drop => "drop",
            Builtin::Len => "len",
            Builtin::ArrayRead => "array_read",
            Builtin::ArrayWrite => "array_write",
            Builtin::Add => "add",
        }
    }

    pub fn from_name(name: &str) -> Option<Builtin> {
        Some(match name {
            "alloc" => Builtin::Alloc,
            "borrow" => Builtin::Borrow,
            "read" => Builtin::Read,
            "write" => Builtin::Write,
            "write_null" => Builtin::WriteNull,
            "move" => Builtin::Move,
            "move_field" => Builtin::MoveField,
            "drop" => Builtin::Drop,
            "len" => Builtin::Len,
            "array_read" => Builtin::ArrayRead,
            "array_write" => Builtin::ArrayWrite,
            "add" => Builtin::Add,
            _ => return None,
        })
    }

    /// Static signature. `VarKind::Const` with `Sort::Top` params accept any
    /// value var; handle params are `Own`/`Ref`. Field paths and type/shape
    /// descriptors are passed as const `sym`/`string` args by the parser.
    pub fn sig(self) -> FnSig {
        let p = |name: &str, kind: VarKind, sort: Option<Sort>| (name.to_string(), kind, sort);
        let c = |name: &str| p(name, VarKind::Const, Some(Sort::Top));
        match self {
            // alloc(dst, T|shape|array-desc): result is an own handle.
            Builtin::Alloc => FnSig {
                params: vec![c("dst"), c("desc")],
                ret: Some((VarKind::Own, None)),
            },
            Builtin::Borrow => FnSig {
                params: vec![c("dst"), p("src", VarKind::Own, None)],
                ret: Some((VarKind::Ref, None)),
            },
            // read(dst, obj, field-path)
            Builtin::Read => FnSig {
                params: vec![c("dst"), p("obj", VarKind::Own, None), c("path")],
                ret: Some((VarKind::Const, Some(Sort::Top))),
            },
            // write(obj, field-path, src)
            Builtin::Write => FnSig {
                params: vec![p("obj", VarKind::Own, None), c("path"), c("src")],
                ret: None,
            },
            // write_null(obj, field-path)
            Builtin::WriteNull => FnSig {
                params: vec![p("obj", VarKind::Own, None), c("path")],
                ret: None,
            },
            Builtin::Move => FnSig {
                params: vec![c("dst"), p("src", VarKind::Own, None)],
                ret: Some((VarKind::Own, None)),
            },
            // move_field(dst, obj, path)
            Builtin::MoveField => FnSig {
                params: vec![c("dst"), p("obj", VarKind::Own, None), c("path")],
                ret: Some((VarKind::Own, None)),
            },
            Builtin::Drop => FnSig {
                params: vec![p("x", VarKind::Own, None)],
                ret: None,
            },
            // len(dst, arr) — arr is an own handle to an array object
            Builtin::Len => FnSig {
                params: vec![c("dst"), p("arr", VarKind::Own, None)],
                ret: Some((VarKind::Const, Some(Sort::Int))),
            },
            // array_read(dst, arr, idx)
            Builtin::ArrayRead => FnSig {
                params: vec![c("dst"), p("arr", VarKind::Own, None), c("idx")],
                ret: Some((VarKind::Const, Some(Sort::Top))),
            },
            // array_write(arr, idx, src)
            Builtin::ArrayWrite => FnSig {
                params: vec![p("arr", VarKind::Own, None), c("idx"), c("src")],
                ret: None,
            },
            // add(dst, rhs): dst is a numeric const var, rhs a value or var
            Builtin::Add => FnSig {
                params: vec![p("dst", VarKind::Const, Some(Sort::Num)), c("rhs")],
                ret: Some((VarKind::Const, Some(Sort::Num))),
            },
        }
    }
}

/// All registered built-ins, in declaration order.
pub const ALL: &[Builtin] = &[
    Builtin::Alloc,
    Builtin::Borrow,
    Builtin::Read,
    Builtin::Write,
    Builtin::WriteNull,
    Builtin::Move,
    Builtin::MoveField,
    Builtin::Drop,
    Builtin::Len,
    Builtin::ArrayRead,
    Builtin::ArrayWrite,
    Builtin::Add,
];

/// Look up a built-in by its surface name.
pub fn lookup(name: &str) -> Option<Builtin> {
    Builtin::from_name(name)
}

/// The static signature of a built-in by name (`None` if not a built-in).
pub fn sig_of(name: &str) -> Option<FnSig> {
    lookup(name).map(Builtin::sig)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn every_builtin_has_a_unique_name_and_a_sig() {
        let names: Vec<&str> = ALL.iter().map(|b| b.name()).collect();
        let mut sorted = names.clone();
        sorted.sort_unstable();
        sorted.dedup();
        assert_eq!(names.len(), sorted.len(), "duplicate built-in names");
        for b in ALL {
            assert_eq!(lookup(b.name()), Some(*b));
            let sig = b.sig();
            assert!(!sig.params.is_empty());
        }
        assert!(lookup("goto").is_none(), "goto stays a special instruction");
        assert!(lookup("ret").is_none());
        assert!(lookup("call").is_none());
    }
}
