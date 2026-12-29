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
//! | higher-order array ops    | `call builtin array_filter(a, pred)`, `array_find(a, pred)`, `array_sort(a, cmp)`, `array_count(a)` |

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
    ArrayFilter,
    ArrayFind,
    ArraySort,
    ArrayCount,
    MapHas,
    MapRemove,
    MapFilter,
    MapFind,
    Add,
    ArrayPush,
    ArrayPop,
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
            Builtin::ArrayFilter => "array_filter",
            Builtin::ArrayFind => "array_find",
            Builtin::ArraySort => "array_sort",
            Builtin::ArrayCount => "array_count",
            Builtin::MapHas => "map_has",
            Builtin::MapRemove => "map_remove",
            Builtin::MapFilter => "map_filter",
            Builtin::MapFind => "map_find",
            Builtin::Add => "add",
            Builtin::ArrayPush => "push",
            Builtin::ArrayPop => "pop",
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
            "array_filter" => Builtin::ArrayFilter,
            "array_find" => Builtin::ArrayFind,
            "array_sort" => Builtin::ArraySort,
            "array_count" => Builtin::ArrayCount,
            "map_has" => Builtin::MapHas,
            "map_remove" => Builtin::MapRemove,
            "map_filter" => Builtin::MapFilter,
            "map_find" => Builtin::MapFind,
            "add" => Builtin::Add,
            "push" => Builtin::ArrayPush,
            "pop" => Builtin::ArrayPop,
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
            // Higher-order array operations (v0.2.4): the callback is a
            // declared `fn` value. The array handle is borrowed (not consumed).
            Builtin::ArrayFilter => FnSig {
                params: vec![
                    p("arr", VarKind::Own, None),
                    p("pred", VarKind::Fn, Some(Sort::Fn)),
                ],
                ret: Some((VarKind::Own, None)),
            },
            Builtin::ArrayFind => FnSig {
                params: vec![
                    p("arr", VarKind::Own, None),
                    p("pred", VarKind::Fn, Some(Sort::Fn)),
                ],
                ret: Some((VarKind::Const, Some(Sort::Top))),
            },
            Builtin::ArraySort => FnSig {
                params: vec![
                    p("arr", VarKind::Own, None),
                    p("cmp", VarKind::Fn, Some(Sort::Fn)),
                ],
                ret: Some((VarKind::Own, None)),
            },
            Builtin::ArrayCount => FnSig {
                params: vec![p("arr", VarKind::Own, None)],
                ret: Some((VarKind::Const, Some(Sort::Int))),
            },
            // Map operations (v0.2.5): keys are 'sym or string literals/vars.
            Builtin::MapHas => FnSig {
                params: vec![p("map", VarKind::Own, None), c("key")],
                ret: Some((VarKind::Const, Some(Sort::Bool))),
            },
            Builtin::MapRemove => FnSig {
                params: vec![p("map", VarKind::Own, None), c("key")],
                ret: None,
            },
            Builtin::MapFilter => FnSig {
                params: vec![
                    p("map", VarKind::Own, None),
                    p("pred", VarKind::Fn, Some(Sort::Fn)),
                ],
                ret: Some((VarKind::Own, None)),
            },
            Builtin::MapFind => FnSig {
                params: vec![
                    p("map", VarKind::Own, None),
                    p("pred", VarKind::Fn, Some(Sort::Fn)),
                ],
                ret: Some((VarKind::Const, Some(Sort::Top))),
            },
            // add(dst, rhs): dst is a numeric const var, rhs a value or var
            Builtin::Add => FnSig {
                params: vec![p("dst", VarKind::Const, Some(Sort::Num)), c("rhs")],
                ret: Some((VarKind::Const, Some(Sort::Num))),
            },
            // push(arr, src): append to a grow-only/grow-shrink array
            Builtin::ArrayPush => FnSig {
                params: vec![p("arr", VarKind::Own, None), c("src")],
                ret: Some((VarKind::Ref, None)),
            },
            // pop(dst, arr): remove and return the last element (grow-shrink)
            Builtin::ArrayPop => FnSig {
                params: vec![c("dst"), p("arr", VarKind::Own, None)],
                ret: Some((VarKind::Const, Some(Sort::Top))),
            },
        }
    }
}

/// Dependent signature of a built-in, used by the checker to validate every
/// call site uniformly (method calls, `call builtin …`, `call *op`).
/// `ReceiverKey` / `ReceiverElem` / `ReceiverIndex` are resolved from the
/// container passed as the receiver (argument 0).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ParamType {
    /// Live, unborrowed own handle (grade 1).
    Own,
    /// Ref handle.
    Ref,
    /// Own or ref handle (field read / move through a borrowed handle).
    Handle,
    /// Const value, with an optional sort constraint.
    Const(Option<Sort>),
    /// Declared `fn` value.
    Fn,
    /// Allocation descriptor literal (type sym, shape or container sort).
    AllocDesc,
    /// Field path literal (`'f` or `"f"`).
    FieldPath,
    /// Key of the container at argument 0 (`'sym` or `string`).
    ReceiverKey,
    /// Element/value of the container at argument 0.
    ReceiverElem,
    /// Index of the container at argument 0: `ReceiverKey` for maps and index
    /// signatures, static `int` for fixed/grow arrays.
    ReceiverIndex,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BuiltinSig {
    pub params: Vec<ParamType>,
    /// Type of the `dst` binding, if the built-in produces a value/handle.
    pub ret: Option<ParamType>,
}

impl Builtin {
    /// Dependent signature in canonical lowered argument order: params are
    /// the built-in's arguments (receiver first), `ret` is the optional `dst`.
    pub fn call_sig(self) -> BuiltinSig {
        use ParamType as P;
        let sig = |params: Vec<P>, ret: Option<P>| BuiltinSig { params, ret };
        match self {
            Builtin::Alloc => sig(vec![P::Own, P::AllocDesc], None),
            Builtin::Borrow => sig(vec![P::Own], Some(P::Ref)),
            Builtin::Read => sig(vec![P::Handle, P::FieldPath], Some(P::Const(None))),
            Builtin::Write => sig(vec![P::Own, P::FieldPath, P::Const(None)], None),
            Builtin::WriteNull => sig(vec![P::Own, P::FieldPath], None),
            Builtin::Move => sig(vec![P::Own], Some(P::Own)),
            Builtin::MoveField => sig(vec![P::Handle, P::FieldPath], Some(P::Own)),
            Builtin::Drop => sig(vec![P::Own], None),
            Builtin::Len => sig(vec![P::Own], Some(P::Const(Some(Sort::Int)))),
            Builtin::ArrayRead => sig(vec![P::Own, P::ReceiverIndex], Some(P::ReceiverElem)),
            Builtin::ArrayWrite => sig(vec![P::Own, P::ReceiverIndex, P::ReceiverElem], None),
            Builtin::ArrayFilter | Builtin::ArraySort | Builtin::MapFilter => {
                sig(vec![P::Own, P::Fn], Some(P::Own))
            }
            Builtin::ArrayFind | Builtin::MapFind => {
                sig(vec![P::Own, P::Fn], Some(P::ReceiverElem))
            }
            Builtin::ArrayCount => sig(vec![P::Own], Some(P::Const(Some(Sort::Int)))),
            Builtin::MapHas => sig(
                vec![P::Own, P::ReceiverKey],
                Some(P::Const(Some(Sort::Bool))),
            ),
            Builtin::MapRemove => sig(vec![P::Own, P::ReceiverKey], None),
            Builtin::Add => sig(vec![P::Const(None), P::Const(None)], None), // numeric check in Add transfer
            Builtin::ArrayPush => sig(vec![P::Own, P::ReceiverElem], Some(P::Ref)),
            Builtin::ArrayPop => sig(vec![P::Own], Some(P::ReceiverElem)),
        }
    }
}

/// All registered built-ins, in declaration order.
impl Builtin {
    /// Every registered built-in, in declaration order.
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
        Builtin::ArrayFilter,
        Builtin::ArrayFind,
        Builtin::ArraySort,
        Builtin::ArrayCount,
        Builtin::MapHas,
        Builtin::MapRemove,
        Builtin::MapFilter,
        Builtin::MapFind,
        Builtin::Add,
    ];
}

impl Builtin {
    /// Look up a built-in by its surface name.
    pub fn lookup(name: &str) -> Option<Builtin> {
        Builtin::from_name(name)
    }

    /// The static signature of a built-in by name (`None` if not a built-in).
    pub fn sig_of(name: &str) -> Option<FnSig> {
        Builtin::lookup(name).map(Builtin::sig)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn every_builtin_has_a_unique_name_and_a_sig() {
        let names: Vec<&str> = Builtin::ALL.iter().map(|b| b.name()).collect();
        let mut sorted = names.clone();
        sorted.sort_unstable();
        sorted.dedup();
        assert_eq!(names.len(), sorted.len(), "duplicate built-in names");
        for b in Builtin::ALL {
            assert_eq!(Builtin::lookup(b.name()), Some(*b));
            let sig = b.sig();
            assert!(!sig.params.is_empty());
        }
        assert!(
            Builtin::lookup("goto").is_none(),
            "goto stays a special instruction"
        );
        assert!(Builtin::lookup("ret").is_none());
        assert!(Builtin::lookup("call").is_none());
    }

    #[test]
    fn higher_order_array_builtins_are_registered() {
        for name in ["array_filter", "array_find", "array_sort", "array_count"] {
            let b = Builtin::lookup(name).unwrap_or_else(|| panic!("{name} must be registered"));
            assert_eq!(b.name(), name);
            assert!(Builtin::ALL.contains(&b));
            let sig = b.sig();
            assert_eq!(sig.params[0].0, "arr");
            assert_eq!(sig.params[0].1, VarKind::Own);
        }
        for name in ["map_has", "map_remove", "map_filter", "map_find"] {
            let b = Builtin::lookup(name).unwrap_or_else(|| panic!("{name} must be registered"));
            assert_eq!(b.name(), name);
            assert!(Builtin::ALL.contains(&b));
            assert_eq!(b.sig().params[0].0, "map");
        }
    }

    #[test]
    fn push_and_pop_builtins_have_signatures() {
        assert_eq!(Builtin::lookup("push"), Some(Builtin::ArrayPush));
        assert_eq!(Builtin::lookup("pop"), Some(Builtin::ArrayPop));
        assert_eq!(Builtin::ArrayPush.name(), "push");
        assert_eq!(Builtin::ArrayPop.name(), "pop");
        assert_eq!(Builtin::sig_of("push"), Some(Builtin::ArrayPush.sig()));
        assert_eq!(Builtin::ArrayPop.sig().params.len(), 2);
    }
}
