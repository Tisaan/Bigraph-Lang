//! AST for the §9.1 rule language.

#[derive(Debug, Clone, PartialEq)]
pub struct Program {
    /// Errors collected during desugaring (e.g. named/default argument
    /// resolution); surfaced by checker::check.
    pub errors: Vec<String>,
    pub rules: Vec<Rule>,
    pub fns: Vec<FnDecl>,
    pub types: Vec<TypeDecl>,
    /// Explicit rule priorities per state (§9.5): `priority (r1 > r2 > …)`
    /// declared inside a `state` body. Among rules whose guard is true at
    /// that state, the one earliest in the list fires. Rules not listed go
    /// last (source order). Overlapping guards are only rejected between
    /// rules at the SAME priority level.
    pub priorities: Vec<(String, Vec<String>)>,
    /// `match` sites after desugaring: dispatch label + scrutinee, used by the
    /// checker for static exhaustiveness.
    pub matches: Vec<MatchSite>,
    /// Named path declarations (`path 'p = 'a -> 'b => 'fin`), checked
    /// statically over the goto CFG. Not touched by desugaring.
    pub paths: Vec<PathDecl>,
    /// State attachments (`state 'fin [on 'p, …]`) referencing path names.
    pub path_uses: Vec<PathUse>,
    /// §9.7: rule label → owner state for variable scoping. Filled by
    /// `sugar::desugar`: user rules map to their `at()` state, desugared
    /// sugar labels (`__if_*`, `__while_*`, …) map to the state of the rule
    /// they were generated from, and fn bodies (`__fn_*`) map to their
    /// reserved fn label. Not touched by desugaring of ops.
    pub label_owner: Vec<(String, String)>,
    /// §9.9 (v0.2.4): declared entry-interface signature per state:
    /// `state 'mid(n: int, acc: int) { … }`. A `goto('mid, …)` is checked
    /// against the target state's signature when one is declared.
    pub state_sigs: Vec<(String, FnSig)>,
}

impl Program {
    /// §9.9: the declared signature of a state, if any.
    pub fn state_sig(&self, state: &str) -> Option<&FnSig> {
        self.state_sigs
            .iter()
            .find(|(s, _)| s == state)
            .map(|(_, sig)| sig)
    }
}

impl Program {
    /// §9.7: the scope owner of a rule label. Unknown labels (halt labels
    /// `end`/`done` have no rules, hand-built test programs may lack the
    /// table) fall back to the label itself.
    pub fn scope_owner(&self, label: &str) -> String {
        self.label_owner
            .iter()
            .find(|(l, _)| l == label)
            .map(|(_, o)| o.clone())
            .unwrap_or_else(|| label.to_string())
    }
}

/// A desugared `match x { … }`: the checker verifies that the arms at
/// `label` cover every tag `scrutinee` can have at that point.
#[derive(Debug, Clone, PartialEq)]
pub struct MatchSite {
    pub label: String,
    pub scrutinee: String,
}

/// Kind of one link in a named path (§9.6).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PathLinkKind {
    /// `'a -> 'b` — **dominance**: every path from the entry to `'b` passes
    /// through `'a` (removing `'a` disconnects `'b` from the entry).
    Dominates,
    /// `'a => 'b` — `'a` is a **direct predecessor** of `'b`. When several
    /// paths attached to the same state declare `=>` links, their sources
    /// form the state's allowed-predecessor set (see checker).
    Direct,
}

/// One link in a named path: `'a -> 'b` or `'a => 'b`. An empty `to` means
/// the path is **open**: it ends at whatever state attaches it with `on`.
#[derive(Debug, Clone, PartialEq)]
pub struct PathLink {
    pub from: String,
    pub to: String,
    pub kind: PathLinkKind,
}

/// A named, reusable path pattern (§9.6):
/// `path 'gate = 'start -> 'mid => 'fin` or, extending an earlier path,
/// `path 'clean = use 'gate !'err`. Paths may only reference paths declared
/// **before** them (no cycles, no forward references).
///
/// All links are **static assertions** verified over the goto CFG by the
/// checker. Indirect control flow (`goto *x`) has no static target, so when
/// any rule contains one the path checks are skipped (conservative: never a
/// false rejection).
#[derive(Debug, Clone, PartialEq)]
pub struct PathDecl {
    pub name: String,
    /// `use 'base` — inherit another path's links and exclusions first.
    pub base: Option<String>,
    pub links: Vec<PathLink>,
    /// `!'c` — no path from the entry to the endpoint visits `'c`.
    pub excludes: Vec<String>,
}

/// `state 'fin [on 'clean, …]` — attach named paths to a state. A closed
/// path's endpoint must equal the state; an open path takes the state as
/// its endpoint.
#[derive(Debug, Clone, PartialEq)]
pub struct PathUse {
    pub state: String,
    pub path: String,
}

/// A callable signature (§9.9): shared by user `fn` declarations, built-in
/// functions (`builtins::REGISTRY`) and declared state entry interfaces
/// (`state 'mid(n: int, acc: int)`). Return type is explicit: `None` means
/// unit, otherwise the kind plus the static sort of the returned value (for
/// typed call results and dynamic calls through a callable value).
///
/// v0.2.6: also stores the full parsed `Type` for each parameter and the
/// return type, preserving @T, array/map element types, and function
/// signatures that would otherwise be erased by the (VarKind, Option<Sort>)
/// projection.
#[derive(Debug, Clone, PartialEq)]
pub struct FnSig {
    /// parameter name, kind and (for value parameters) static sort
    pub params: Vec<(String, VarKind, Option<Sort>)>,
    /// v0.2.6: full parsed type for each parameter (parallel to `params`).
    /// Preserves @T, [T; n], map[K, V], fn sig types, etc.
    pub param_types: Vec<Type>,
    /// Optional default expressions, parallel to `params` (v0.2.5).
    /// A parameter with a default is optional at call sites.
    pub defaults: Vec<Option<Expr>>,
    pub ret: Option<(VarKind, Option<Sort>)>,
    /// v0.2.6: full parsed return type. `None` means unit.
    pub ret_type: Option<Type>,
}

/// A function is independent of rules: it has its own typed parameters,
/// optional return and a body, and no `at(label)` precondition.
#[derive(Debug, Clone, PartialEq)]
pub struct FnDecl {
    pub name: String,
    pub sig: FnSig,
    /// The full parsed signature type (`fn name(p: T, …) -> T`), used when
    /// checking nominal/structural function-signature type annotations.
    pub sig_type: FnSigType,
    pub body: Vec<Op>,
}

impl FnDecl {
    /// Build a declaration from a `FnSig` (for tests / hand-built ASTs).
    #[cfg(test)]
    pub fn from_sig(name: String, sig: FnSig, body: Vec<Op>) -> Self {
        let mut sig_type = FnSigType::from(&sig);
        sig_type.name = Some(name.clone());
        FnDecl {
            name,
            sig,
            sig_type,
            body,
        }
    }

    /// Is this function "simple pure" — evaluable in isolation during guard
    /// evaluation (v0.2.6)? A simple pure function body contains only:
    /// `Assign`, `Add`, `EvalExpr` (with literal/var operands), and `Ret`.
    /// No heap access, no nested calls, no control flow.
    pub fn is_simple_pure(&self) -> bool {
        self.body.iter().all(|op| match op {
            Op::Assign { .. } | Op::Add { .. } | Op::Ret(_) => true,
            Op::EvalExpr { expr, .. } => is_simple_pure_expr(expr),
            _ => false,
        })
    }
}

/// Is an expression simple-pure (literals, local vars, arithmetic/logic only)?
fn is_simple_pure_expr(expr: &Expr) -> bool {
    match expr {
        Expr::Lit(_) | Expr::Var(_) => true,
        Expr::Neg(a) | Expr::Not(a) => is_simple_pure_expr(a),
        Expr::Binary(_, a, b) => is_simple_pure_expr(a) && is_simple_pure_expr(b),
        // Field/index access and calls are not supported in simple-pure exprs
        Expr::Field(..) | Expr::Index(..) | Expr::Call { .. } | Expr::CallVar { .. } => false,
    }
}

/// Compile-time constant folding for pure function calls (v0.2.6).
/// If `expr` contains `Expr::Call` to a simple-pure function with all-literal
/// arguments, evaluate it at compile time and replace with a literal.
pub fn fold_pure_calls(expr: &Expr, program: &Program) -> Expr {
    match expr {
        Expr::Lit(_) | Expr::Var(_) => expr.clone(),
        Expr::Field(b, p) => Expr::Field(Box::new(fold_pure_calls(b, program)), p.clone()),
        Expr::Index(b, i) => Expr::Index(Box::new(fold_pure_calls(b, program)), i.clone()),
        Expr::Neg(a) => Expr::Neg(Box::new(fold_pure_calls(a, program))),
        Expr::Not(a) => Expr::Not(Box::new(fold_pure_calls(a, program))),
        Expr::Binary(op, a, b) => Expr::Binary(
            *op,
            Box::new(fold_pure_calls(a, program)),
            Box::new(fold_pure_calls(b, program)),
        ),
        Expr::Call { name, args } => {
            let Some(decl) = program.fns.iter().find(|f| &f.name == name) else {
                return expr.clone();
            };
            if !decl.is_simple_pure() {
                return expr.clone();
            }
            let mut literal_args = Vec::new();
            for a in args {
                match a {
                    Expr::Lit(v) => literal_args.push(v.clone()),
                    _ => return expr.clone(),
                }
            }
            if decl.sig.params.len() != literal_args.len() {
                return expr.clone();
            }
            match eval_simple_pure_const(decl, &literal_args) {
                Some(val) => Expr::Lit(val),
                None => expr.clone(),
            }
        }
        // Indirect calls cannot be constant-folded (target unknown at compile time)
        Expr::CallVar { .. } => expr.clone(),
    }
}

/// Fold pure calls in a guard expression tree.
pub fn fold_pure_calls_in_guard(g: &Guard, program: &Program) -> Guard {
    match g {
        Guard::At(l) => Guard::At(l.clone()),
        Guard::And(a, b) => Guard::And(
            Box::new(fold_pure_calls_in_guard(a, program)),
            Box::new(fold_pure_calls_in_guard(b, program)),
        ),
        Guard::Not(inner) => Guard::Not(Box::new(fold_pure_calls_in_guard(inner, program))),
        Guard::IsNull(v) => Guard::IsNull(v.clone()),
        Guard::NotNull(v) => Guard::NotNull(v.clone()),
        Guard::Cmp(v, op, val) => Guard::Cmp(v.clone(), *op, val.clone()),
        Guard::CmpVar(v, op, w) => Guard::CmpVar(v.clone(), *op, w.clone()),
        Guard::Eq(v, val) => Guard::Eq(v.clone(), val.clone()),
        Guard::Ne(v, val) => Guard::Ne(v.clone(), val.clone()),
        Guard::EqExpr(v, e) => Guard::EqExpr(v.clone(), Box::new(fold_pure_calls(e, program))),
        Guard::NeExpr(v, e) => Guard::NeExpr(v.clone(), Box::new(fold_pure_calls(e, program))),
        Guard::CmpExpr(v, op, e) => {
            Guard::CmpExpr(v.clone(), *op, Box::new(fold_pure_calls(e, program)))
        }
        Guard::IsCtor(v, c) => Guard::IsCtor(v.clone(), c.clone()),
        Guard::Link(x, y, d) => Guard::Link(x.clone(), y.clone(), d.clone()),
    }
}

/// Evaluate a simple-pure function at compile time with literal arguments.
/// Returns Some(value) on success, None if evaluation fails.
fn eval_simple_pure_const(decl: &FnDecl, args: &[Value]) -> Option<Value> {
    let mut locals: std::collections::HashMap<String, Value> =
        std::collections::HashMap::new();
    for ((pname, _, _), val) in decl.sig.params.iter().zip(args.iter().cloned()) {
        locals.insert(pname.clone(), val);
    }
    fn eval_const(expr: &Expr, locals: &std::collections::HashMap<String, Value>) -> Option<Value> {
        match expr {
            Expr::Lit(v) => Some(v.clone()),
            Expr::Var(v) => locals.get(v).cloned(),
            Expr::Neg(a) => match eval_const(a, locals)? {
                Value::Int(i) => Some(Value::Int(-i)),
                Value::Float(f) => Some(Value::Float(-f)),
                _ => None,
            },
            Expr::Not(a) => {
                let v = eval_const(a, locals)?;
                let b = match v {
                    Value::Bool(b) => b,
                    Value::Int(i) => i == 0,
                    Value::Float(f) => f == 0.0,
                    _ => return None,
                };
                Some(Value::Bool(!b))
            }
            Expr::Binary(op, a, b) => {
                let va = eval_const(a, locals)?;
                let vb = eval_const(b, locals)?;
                let num = |v: &Value| -> Option<f64> {
                    match v {
                        Value::Int(i) => Some(*i as f64),
                        Value::Float(f) => Some(*f),
                        _ => None,
                    }
                };
                let truthy = |v: &Value| -> bool {
                    match v {
                        Value::Bool(b) => *b,
                        Value::Int(i) => *i != 0,
                        Value::Float(f) => *f != 0.0,
                        _ => false,
                    }
                };
                Some(match op {
                    BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Mod => {
                        match (&va, &vb, op) {
                            (Value::Int(x), Value::Int(y), BinOp::Add) => Value::Int(x + y),
                            (Value::Int(x), Value::Int(y), BinOp::Sub) => Value::Int(x - y),
                            (Value::Int(x), Value::Int(y), BinOp::Mul) => Value::Int(x * y),
                            (Value::Int(x), Value::Int(y), BinOp::Div) if *y != 0 => {
                                Value::Int(x / y)
                            }
                            (Value::Int(x), Value::Int(y), BinOp::Mod) if *y != 0 => {
                                Value::Int(x % y)
                            }
                            _ => {
                                let (x, y) = (num(&va)?, num(&vb)?);
                                match op {
                                    BinOp::Add => Value::Float(x + y),
                                    BinOp::Sub => Value::Float(x - y),
                                    BinOp::Mul => Value::Float(x * y),
                                    BinOp::Div if y != 0.0 => Value::Float(x / y),
                                    BinOp::Mod if y != 0.0 => Value::Float(x % y),
                                    _ => return None,
                                }
                            }
                        }
                    }
                    BinOp::Eq => Value::Bool(va == vb),
                    BinOp::Ne => Value::Bool(va != vb),
                    BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                        let (x, y) = (num(&va)?, num(&vb)?);
                        Value::Bool(match op {
                            BinOp::Lt => x < y,
                            BinOp::Le => x <= y,
                            BinOp::Gt => x > y,
                            BinOp::Ge => x >= y,
                            _ => unreachable!(),
                        })
                    }
                    BinOp::And => Value::Bool(truthy(&va) && truthy(&vb)),
                    BinOp::Or => Value::Bool(truthy(&va) || truthy(&vb)),
                })
            }
            _ => None,
        }
    }
    for op in &decl.body {
        match op {
            Op::Assign { dst, src } => {
                let val = match src {
                    Arg::Lit(v) => v.clone(),
                    Arg::Var(v) => locals.get(v).cloned()?,
                    _ => return None,
                };
                locals.insert(dst.clone(), val);
            }
            Op::Add { dst, rhs } => {
                let cur = locals.get(dst)?.clone();
                let add = match rhs {
                    Arg::Lit(v) => v.clone(),
                    Arg::Var(v) => locals.get(v).cloned()?,
                    _ => return None,
                };
                let sum = match (&cur, &add) {
                    (Value::Int(x), Value::Int(y)) => Value::Int(x + y),
                    (Value::Int(x), Value::Float(y)) => Value::Float(*x as f64 + y),
                    (Value::Float(x), Value::Int(y)) => Value::Float(x + *y as f64),
                    (Value::Float(x), Value::Float(y)) => Value::Float(x + y),
                    _ => return None,
                };
                locals.insert(dst.clone(), sum);
            }
            Op::EvalExpr { dst, expr } => {
                let val = eval_const(expr, &locals)?;
                locals.insert(dst.clone(), val);
            }
            Op::Ret(rv) => {
                return match rv {
                    None => Some(Value::Null),
                    Some(RetVal::Var(v)) => locals.get(v).cloned(),
                    Some(RetVal::Lit(v)) => Some(v.clone()),
                    Some(RetVal::Field(..)) => None,
                };
            }
            _ => return None,
        }
    }
    None
}

/// A function-signature type: `fn name(p: T, …) -> T` (nominal, `name` set)
/// or `fn(T, …) -> T` (structural, `name` = None). Bare `fn` is no longer a
/// type — callers must state the signature.
#[derive(Debug, Clone, PartialEq)]
pub struct FnSigType {
    pub name: Option<String>,
    /// Parameter types; names are optional in type position.
    pub params: Vec<(Option<String>, Type)>,
    pub ret: Option<Box<Type>>,
}

impl FnSigType {
    /// Structural equality of two signatures (ignores param names and any
    /// nominal fn name unless `require_name` is set).
    pub fn matches(&self, other: &FnSigType, require_name: bool) -> bool {
        if require_name && self.name != other.name {
            return false;
        }
        self.params.len() == other.params.len()
            && self
                .params
                .iter()
                .zip(&other.params)
                .all(|((_, a), (_, b))| a == b)
            && self.ret == other.ret
    }

    pub fn name(&self) -> String {
        let params: Vec<String> = self
            .params
            .iter()
            .map(|(n, t)| match n {
                Some(n) => format!("{n}: {}", t.name()),
                None => t.name(),
            })
            .collect();
        let fname = self.name.as_deref().unwrap_or("");
        let ret = match &self.ret {
            Some(t) => format!(" -> {}", t.name()),
            None => String::new(),
        };
        format!("fn {fname}({}){ret}", params.join(", "))
    }
}

impl FnSig {
    /// Convert a user-defined function signature into the unified call
    /// signature used by `Summary::check_call` for both user functions and
    /// built-ins. Own parameters are consumed (`OwnMove`); others map to
    /// `Kind(kind, sort)`.
    pub fn call_sig(&self) -> crate::builtins::CallSig {
        use crate::builtins::ParamType as P;
        crate::builtins::CallSig {
            params: self
                .params
                .iter()
                .enumerate()
                .map(|(i, (_, k, s))| {
                    // v0.2.6: use FullType when available (preserves @T, [T; n], etc.)
                    if let Some(t) = self.param_types.get(i) {
                        P::FullType(t.clone())
                    } else {
                        match k {
                            VarKind::Own => P::OwnMove,
                            _ => P::Kind(*k, *s),
                        }
                    }
                })
                .collect(),
            ret: self.ret.map(|(k, s)| {
                // v0.2.6: use FullType for return when available
                if let Some(t) = &self.ret_type {
                    P::FullType(t.clone())
                } else {
                    P::Kind(k, s)
                }
            }),
        }
    }
}

impl From<&FnSig> for FnSigType {
    fn from(sig: &FnSig) -> Self {
        FnSigType {
            name: None,
            params: sig
                .params
                .iter()
                .map(|(n, k, s)| (Some(n.clone()), Type::from_kind_sort(*k, *s)))
                .collect(),
            ret: sig.ret.map(|(k, s)| Box::new(Type::from_kind_sort(k, s))),
        }
    }
}

/// A parsed type expression: value sorts, pointers, arrays, union types
/// (`T1 | T2 | …`) and function-signature types (`fn(T) -> T`, `fn name(…) -> T`).
#[derive(Debug, Clone, PartialEq)]
pub enum Type {
    /// Value sort (`int`, `float`, `string`, `bool`, `sym`, `label`) or
    /// unconstrained `const` (`Sort::Top`).
    Prim(Sort),
    /// Owning handle (`own`, `ref`) or pointer to a declared type (`@T`).
    Handle(VarKind, Option<String>),
    Array(Box<Type>, usize),
    Fn(FnSigType),
    /// `map[K, V]` — K is `'sym` or `string`.
    Map(Box<Type>, Box<Type>),
    /// Goose-style grow-only `T[>..]` or grow-shrink `T[>..<]` (v0.2.5).
    /// Growth never moves existing slots, so references into it stay stable.
    Grow(Box<Type>, bool), // bool = shrinkable (`>..<`)
    /// Named custom type used as a type expression (e.g. `Node[>..]`).
    Named(String),
    Union(Vec<Type>),
}

impl Type {
    pub fn from_kind_sort(kind: VarKind, sort: Option<Sort>) -> Self {
        match kind {
            VarKind::Fn => Type::Fn(FnSigType::from(&FnSig {
                params: vec![],
                param_types: vec![],
                defaults: vec![],
                ret: sort.map(|s| (VarKind::Const, Some(s))),
                ret_type: sort.map(|s| Type::Prim(s)),
            })),
            VarKind::Own | VarKind::Ref => Type::Handle(kind, None),
            _ => Type::Prim(sort.unwrap_or(Sort::Top)),
        }
    }

    pub fn name(&self) -> String {
        match self {
            Type::Prim(s) => s.name(),
            Type::Handle(VarKind::Own, Some(t)) => format!("@{t}"),
            Type::Handle(VarKind::Ref, Some(t)) => format!("&@{t}"),
            Type::Handle(k, _) => format!("{k:?}").to_lowercase(),
            Type::Array(elem, n) => format!("[{}, {n}]", elem.name()),
            Type::Fn(sig) => sig.name(),
            Type::Map(k, v) => format!("map[{}, {}]", k.name(), v.name()),
            Type::Grow(e, false) => format!("{}[>..]", e.name()),
            Type::Grow(e, true) => format!("{}[>..<]", e.name()),
            Type::Named(n) => n.clone(),
            Type::Union(ts) => ts.iter().map(|t| t.name()).collect::<Vec<_>>().join(" | "),
        }
    }

    /// Map a parsed type to the checker's `(VarKind, Option<Sort>)` pair.
    /// Unions of value sorts map to `Sort::Union` (a bitmask of value sorts);
    /// unions of handles map to `VarKind::Own` with `Sort::Top`.
    pub fn kind_and_sort(&self) -> Result<(VarKind, Option<Sort>), String> {
        match self {
            Type::Prim(s) => Ok((Sort::kind_of(*s), Some(*s))),
            Type::Handle(k, _) => Ok((*k, None)),
            Type::Array(..) | Type::Grow(_, _) | Type::Named(_) => Ok((VarKind::Own, None)),
            Type::Fn(_) => Ok((VarKind::Fn, Some(Sort::Fn))),
            Type::Map(_, _) => Ok((VarKind::Own, None)),
            Type::Union(ts) => {
                let mapped: Vec<(VarKind, Option<Sort>)> = ts
                    .iter()
                    .map(Type::kind_and_sort)
                    .collect::<Result<_, _>>()?;
                let first = mapped[0].0;
                if mapped.iter().any(|(k, _)| *k != first) {
                    return Err(format!(
                        "union '{}' mixes incompatible kinds ({} and {}) — a union must contain only value sorts or only handle kinds",
                        self.name(),
                        first.name(),
                        mapped.iter().find(|(k, _)| *k != first).unwrap().0.name()
                    ));
                }
                match first {
                    VarKind::Own | VarKind::Ref => Ok((VarKind::Own, None)),
                    VarKind::Fn => {
                        // Fn-signature union: keep the coarse Fn sort; detailed
                        // signature checks are tracked in Summary.declared_types.
                        Ok((VarKind::Fn, Some(Sort::Fn)))
                    }
                    _ => {
                        // Value sorts: union bitmask (Top means unconstrained).
                        let mut bits = 0u16;
                        for (_, s) in &mapped {
                            match s {
                                Some(Sort::Union(b)) => bits |= b,
                                Some(Sort::Top) | None => return Ok((VarKind::Const, None)),
                                Some(s) => bits |= Sort::bit(*s),
                            }
                        }
                        Ok((VarKind::Const, Some(Sort::Union(bits))))
                    }
                }
            }
        }
    }

    /// Convert to a `FieldSort` for typed fields and array elements.
    pub fn to_field_sort(&self) -> Result<FieldSort, String> {
        match self {
            Type::Prim(s) => FieldSort::from_sort(*s).ok_or_else(|| {
                format!("type '{}' is not allowed as a field/element sort", s.name())
            }),
            Type::Handle(_, Some(t)) => Ok(FieldSort::Ptr(t.clone())),
            Type::Handle(_, None) => {
                Err("bare handle kind (own/ref) is not a field sort — use @TypeName".into())
            }
            Type::Array(elem, n) => Ok(FieldSort::Array(Box::new(elem.to_field_sort()?), *n)),
            Type::Grow(e, shrink) => Ok(FieldSort::Grow(
                Box::new(e.to_field_sort()?),
                *shrink,
            )),
            Type::Named(n) => Ok(FieldSort::Ptr(n.clone())),
            Type::Fn(sig) => Ok(FieldSort::Fn(sig.clone())),
            // Maps are owning handles, like `own`/`ref`: declare them in
            // `var`, fn params/returns or state signatures, not as data fields
            // or array elements (which would need link-edge ownership rules).
            Type::Map(_, _) => Err(
                "map[K, V] is an owning handle type — use it in `var`, fn params/returns or state signatures, not as a field/array element sort".into()
            ),
            Type::Union(ts) => Ok(FieldSort::Union(
                ts.iter()
                    .map(Type::to_field_sort)
                    .collect::<Result<_, _>>()?,
            )),
        }
    }

    /// Does a value of type `actual` fit this (possibly union / fn-sig) type?
    /// Structural: arrays compare element types and lengths, maps compare
    /// key/value types, handles with names compare target type names.
    pub fn fits(&self, actual: &Type) -> bool {
        match (self, actual) {
            (Type::Union(ts), _) => ts.iter().any(|t| t.fits(actual)),
            (_, Type::Union(ts)) => ts.iter().all(|t| self.fits(t)),
            (Type::Prim(want), Type::Prim(got)) => {
                want == got
                    || (*want == Sort::Float && matches!(got, Sort::Int | Sort::Num))
                    || matches!(want, Sort::Union(_))
                        && Sort::bit(*got) & Sort::bit(*want) == Sort::bit(*got)
                        && Sort::bit(*got) != 0
            }
            (Type::Fn(w), Type::Fn(g)) => w.matches(g, w.name.is_some()),
            // A var with kind Fn (reconstructed as Prim(Sort::Fn)) fits any
            // Fn signature type — the detailed signature check is done
            // separately via check_fn_value_type when the var is assigned.
            (Type::Fn(_), Type::Prim(Sort::Fn)) => true,
            // Structural: arrays must match element type and length
            (Type::Array(we, wn), Type::Array(ge, gn)) => {
                wn == gn && we.fits(ge)
            }
            // Grow arrays: element type must fit; shrinkability must match
            (Type::Grow(we, ws), Type::Grow(ge, gs)) => {
                ws == gs && we.fits(ge)
            }
            // Maps: key and value types must fit
            (Type::Map(wk, wv), Type::Map(gk, gv)) => {
                wk.fits(gk) && wv.fits(gv)
            }
            // Handles with named targets: target type names must match
            // (or the actual must be a subtype — checked via declared_types)
            (Type::Handle(wk, Some(wn)), Type::Handle(gk, Some(gn))) => {
                wk == gk && wn == gn
            }
            (Type::Handle(wk, Some(wn)), Type::Handle(gk, None)) => {
                // Expected @T, actual is bare own/ref — too vague, reject
                let _ = (wk, gk, wn);
                false
            }
            // Named types: resolve by name equality (subtype resolution
            // requires declared_types context, done at the call site)
            (Type::Named(wn), Type::Named(gn)) => wn == gn,
            (Type::Named(wn), Type::Handle(_, Some(gn))) => wn == gn,
            (Type::Handle(_, Some(wn)), Type::Named(gn)) => wn == gn,
            _ => self == actual,
        }
    }
}

/// Reserved label of the unguarded rule generated for a function body.
pub fn fn_label(name: &str) -> String {
    format!("__fn_{name}")
}

/// Inverse of `fn_label`, used by the checker to find a function's signature
/// while checking its body. Sugar-generated labels inside a fn body keep the
/// `__fn_<name>__…` prefix (see sugar.rs), so this strips at the second `__`.
pub fn fn_name_of_label(label: &str) -> Option<&str> {
    let rest = label.strip_prefix("__fn_")?;
    Some(match rest.split_once("__") {
        Some((name, _)) => name,
        None => rest,
    })
}

/// A custom type: a named object shape with typed fields (§9.1 extension),
/// or an ADT — a sum of constructors (`type Shape = Circle { r: float } | …`).
/// `alloc(x, T)` allocates an object of a product type; `alloc(x, C)` where
/// `C` is a constructor allocates the tagged variant. Field writes/reads are
/// checked against the declared sorts, statically and at runtime.
///
/// Subtyping (2026-12-14): `type D = B { … }` extends base `B` — D inherits
/// B's fields (its own entries override same-named ones) and `D <: B` holds,
/// transitively. A pointer field declared `@B` therefore accepts any object
/// whose type is a subtype of `B`.
///
/// ADTs (2026-12-16): a sum type declares `variants` — one per constructor,
/// each with its own payload fields. `alloc(x, Circle)` tags the new object
/// `Circle`; `@Shape` accepts any object whose ADT is `Shape` (width
/// subtyping). The tag is immutable, so the exact-link `drop` rule is
/// unchanged.
/// ADT constructors of a sum type: variant name -> payload fields.
pub type Variants = Vec<(String, Vec<(String, FieldSort)>)>;

/// Index signature declared in a product type: `[key: 'sym]: V` or
/// `[key: string]: V`. Bracket indexing on a value of this type uses the
/// signature's key/value sorts; types without one cannot be bracket-indexed.
#[derive(Debug, Clone, PartialEq)]
pub struct IndexSig {
    pub key_name: String,
    pub key_sort: FieldSort,
    pub value_sort: FieldSort,
}

#[derive(Debug, Clone, PartialEq)]
pub struct TypeDecl {
    pub name: String,
    /// Base type name, if any (`type D = B { … }`).
    pub extends: Option<String>,
    pub fields: Vec<(String, FieldSort)>,
    /// Optional index signature (product types only).
    pub index_sig: Option<IndexSig>,
    /// ADT constructors: variant name -> payload fields. Empty for product
    /// types. `None`-vs-`Some` distinguishes a sum type from a product.
    pub variants: Option<Variants>,
}

/// Is `name` the constructor of a declared ADT variant (adt, variant)?
fn ctor_lookup<'a>(program: &'a [TypeDecl], name: &str) -> Option<(&'a str, &'a str)> {
    program.iter().find_map(|t| {
        t.variants.as_ref()?.iter().find_map(|(v, _)| {
            if v == name {
                Some((t.name.as_str(), v.as_str()))
            } else {
                None
            }
        })
    })
}

impl Program {
    pub fn type_decl(&self, name: &str) -> Option<&TypeDecl> {
        self.types.iter().find(|t| t.name == name)
    }

    /// If `name` is an ADT constructor, returns (adt name, variant name).
    pub fn ctor_of(&self, name: &str) -> Option<(&str, &str)> {
        ctor_lookup(&self.types, name)
    }

    /// All variant names of ADT `adt` (empty if `adt` is a product type).
    pub fn adt_variants(&self, adt: &str) -> Vec<&str> {
        self.type_decl(adt)
            .and_then(|t| t.variants.as_ref())
            .map(|vs| vs.iter().map(|(v, _)| v.as_str()).collect())
            .unwrap_or_default()
    }

    /// Payload fields of variant `variant` of ADT `adt`.
    pub fn variant_fields(&self, adt: &str, variant: &str) -> Vec<(String, FieldSort)> {
        self.type_decl(adt)
            .and_then(|t| t.variants.as_ref())
            .and_then(|vs| vs.iter().find(|(v, _)| v == variant))
            .map(|(_, fs)| fs.clone())
            .unwrap_or_default()
    }

    /// Does an object whose `Obj.type_name` is `obj_type` (a product type name
    /// or an ADT variant name) satisfy a pointer `@target`? Width subtyping
    /// for ADTs (variant's ADT == target), depth subtyping (`extends`) for
    /// product types.
    pub fn object_matches_ptr(&self, obj_type: &str, target: &str) -> bool {
        if let Some((adt, _)) = self.ctor_of(obj_type) {
            adt == target
        } else {
            self.is_subtype(obj_type, target)
        }
    }

    /// Effective fields of type `name`: the base type's fields (recursively)
    /// overridden/extended by the type's own declarations. Order: base fields
    /// first, then new own fields.
    /// Effective index signature of a product type (inherited from base if
    /// the type doesn't declare its own). The extends chain is bounded:
    /// the checker rejects cycles, this is a defensive guard.
    pub fn index_sig_of(&self, name: &str) -> Option<(FieldSort, FieldSort)> {
        let mut cur = Some(name);
        let mut hops = 0;
        while let Some(n) = cur {
            hops += 1;
            if hops > self.types.len() + 1 {
                return None; // defensive: extends cycles are rejected by the checker
            }
            let td = self.type_decl(n)?;
            if let Some(sig) = &td.index_sig {
                return Some((sig.key_sort.clone(), sig.value_sort.clone()));
            }
            cur = td.extends.as_deref();
        }
        None
    }

    pub fn effective_fields(&self, name: &str) -> Vec<(String, FieldSort)> {
        self.effective_fields_bounded(name, 0)
    }

    fn effective_fields_bounded(&self, name: &str, depth: usize) -> Vec<(String, FieldSort)> {
        if depth > self.types.len() + 1 {
            return Vec::new(); // defensive: extends cycles are rejected by the checker
        }
        let Some(td) = self.type_decl(name) else {
            return Vec::new();
        };
        let mut out: Vec<(String, FieldSort)> = match &td.extends {
            Some(base) => self.effective_fields_bounded(base, depth + 1),
            None => Vec::new(),
        };
        for (f, s) in &td.fields {
            if let Some(e) = out.iter_mut().find(|(n, _)| n == f) {
                e.1 = s.clone();
            } else {
                out.push((f.clone(), s.clone()));
            }
        }
        out
    }

    /// Is `sub` a subtype of `super`? Reflexive; follows the `extends` chain.
    /// (Cycles in `extends` are rejected at declaration-check time, so this
    /// terminates.)
    pub fn is_subtype(&self, sub: &str, sup: &str) -> bool {
        if sub == sup {
            return true;
        }
        let mut cur = sub;
        let mut guard = 0;
        loop {
            guard += 1;
            if guard > self.types.len() + 1 {
                return false; // defensive: extends cycle slipped through
            }
            match self.type_decl(cur).and_then(|t| t.extends.as_deref()) {
                Some(base) => {
                    if base == sup {
                        return true;
                    }
                    cur = base;
                }
                None => return false,
            }
        }
    }
}

/// Declared sort of an object field.
#[derive(Debug, Clone, PartialEq)]
pub enum FieldSort {
    Int,
    Float,
    Str,
    Bool,
    Sym,
    /// Pointer to another custom type (`@T`): the field's link joins the
    /// target object's link, so `h.next = t` makes a real edge and
    /// `h.next = null` / `h.next != null` guards work on it.
    Ptr(String),
    /// Fixed-size array of an element sort (`[int; 4]`, `[@T; 8]`).
    Array(Box<FieldSort>, usize),
    /// Goose-style resizable array element sort (`int[>..]`, `Node[>..<]`).
    Grow(Box<FieldSort>, bool), // bool = shrinkable
    /// Union type (`int | string`, `@A | @B`, …): a value fits when it fits
    /// at least one member.
    Union(Vec<FieldSort>),
    /// Function-signature type (`fn(int) -> int`, `fn helper(int) -> int`).
    Fn(FnSigType),
}

impl FieldSort {
    pub fn from_sort(s: Sort) -> Option<FieldSort> {
        match s {
            Sort::Int => Some(FieldSort::Int),
            Sort::Float => Some(FieldSort::Float),
            Sort::Str => Some(FieldSort::Str),
            Sort::Bool => Some(FieldSort::Bool),
            Sort::Sym => Some(FieldSort::Sym),
            _ => None,
        }
    }

    pub fn name(&self) -> String {
        match self {
            FieldSort::Int => "int".into(),
            FieldSort::Float => "float".into(),
            FieldSort::Str => "string".into(),
            FieldSort::Bool => "bool".into(),
            FieldSort::Sym => "sym".into(),
            FieldSort::Ptr(t) => format!("@{t}"),
            FieldSort::Array(elem, n) => format!("[{}, {n}]", elem.name()),
            FieldSort::Grow(elem, false) => format!("{}[>..]", elem.name()),
            FieldSort::Grow(elem, true) => format!("{}[>..<]", elem.name()),
            FieldSort::Union(ts) => ts.iter().map(|t| t.name()).collect::<Vec<_>>().join(" | "),
            FieldSort::Fn(sig) => sig.name(),
        }
    }

    /// Does a literal value have this sort? (`int` widens into `float`.)
    pub fn matches_value(&self, v: &Value) -> bool {
        self.matches_sort(Sort::of_value(v))
    }

    /// Does a *statically known* sort fit this field? Conservative: `Num`
    /// (result of `+=`, could be int or float) fits `float` but not `int`;
    /// `Top` (unknown) fits nothing — typed fields demand a provable sort.
    /// Unions fit when any member fits.
    pub fn matches_sort(&self, s: Sort) -> bool {
        match self {
            FieldSort::Union(ts) => ts.iter().any(|t| t.matches_sort(s)),
            _ => matches!(
                (self, s),
                (FieldSort::Int, Sort::Int)
                    | (FieldSort::Float, Sort::Int | Sort::Float | Sort::Num)
                    | (FieldSort::Str, Sort::Str)
                    | (FieldSort::Bool, Sort::Bool)
                    | (FieldSort::Sym, Sort::Sym)
                    | (FieldSort::Fn(_), Sort::Fn)
            ),
        }
    }
}

/// Static sort of a value-carrying variable, tracked by the checker so that
/// writes to typed fields are checked **at compile time**. Join of two
/// different sorts is `Top` (unknown) — and `Top` does not match any field
/// sort, so unprovable writes to typed fields are rejected statically.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Sort {
    Int,
    Float,
    Str,
    Bool,
    Sym,
    Label,
    Fn,
    /// numeric result of `+=` — int or float, not further distinguished
    Num,
    /// unknown (join of different sorts, or never assigned a known value)
    Top,
    /// Union of value sorts, encoded as a bitmask (Copy, self-contained).
    Union(u16),
}

impl Sort {
    const BIT_INT: u16 = 1 << 0;
    const BIT_FLOAT: u16 = 1 << 1;
    const BIT_STR: u16 = 1 << 2;
    const BIT_BOOL: u16 = 1 << 3;
    const BIT_SYM: u16 = 1 << 4;
    const BIT_LABEL: u16 = 1 << 5;
    const BIT_FN: u16 = 1 << 6;

    pub fn bit(s: Sort) -> u16 {
        match s {
            Sort::Int | Sort::Num => Self::BIT_INT | Self::BIT_FLOAT,
            Sort::Float => Self::BIT_FLOAT,
            Sort::Str => Self::BIT_STR,
            Sort::Bool => Self::BIT_BOOL,
            Sort::Sym => Self::BIT_SYM,
            Sort::Label => Self::BIT_LABEL,
            Sort::Fn => Self::BIT_FN,
            Sort::Top => 0,
            Sort::Union(b) => b,
        }
    }

    /// Which `VarKind` a value of this sort implies (for `Type::kind_and_sort`).
    pub fn kind_of(s: Sort) -> VarKind {
        match s {
            Sort::Label => VarKind::Label,
            Sort::Fn => VarKind::Fn,
            _ => VarKind::Const,
        }
    }

    pub fn of_value(v: &Value) -> Sort {
        match v {
            Value::Int(_) => Sort::Int,
            Value::Float(_) => Sort::Float,
            Value::Str(_) => Sort::Str,
            Value::Bool(_) => Sort::Bool,
            Value::Sym(_) => Sort::Sym,
            Value::Label(_) => Sort::Label,
            Value::Fn(_) => Sort::Fn,
            Value::Builtin(_) => Sort::Fn, // callable, like a fn value
            Value::Null => Sort::Top,
        }
    }

    pub fn join(a: Sort, b: Sort) -> Sort {
        if a == b {
            return a;
        }
        match (a, b) {
            (Sort::Union(x), Sort::Union(y)) => Sort::Union(x | y),
            (Sort::Union(bits), other) | (other, Sort::Union(bits)) => {
                let ob = Sort::bit(other);
                if ob & bits == ob && ob != 0 {
                    Sort::Union(bits)
                } else {
                    Sort::Top
                }
            }
            _ => Sort::Top,
        }
    }

    /// §9.8 (one variable, one sort): do sorts `a` and `b` conflict? `Top`
    /// (unknown) conflicts with nothing; the numeric family (int/float/num)
    /// is mutually compatible (an `+=` may refine int → float); a union sort
    /// permits its member sorts. Any other pair of different sorts conflicts.
    pub fn conflicts(a: Sort, b: Sort) -> bool {
        if a == Sort::Top || b == Sort::Top || a == b {
            return false;
        }
        let numeric = |s: Sort| matches!(s, Sort::Int | Sort::Float | Sort::Num);
        if numeric(a) && numeric(b) {
            return false;
        }
        match (a, b) {
            (Sort::Union(bits), other) | (other, Sort::Union(bits)) => {
                let ob = Sort::bit(other);
                !(ob != 0 && ob & bits == ob)
            }
            _ => true,
        }
    }

    pub fn name(&self) -> String {
        match self {
            Sort::Int => "int".into(),
            Sort::Float => "float".into(),
            Sort::Str => "string".into(),
            Sort::Bool => "bool".into(),
            Sort::Sym => "sym".into(),
            Sort::Label => "@label".into(),
            Sort::Fn => "fn".into(),
            Sort::Num => "numeric (int|float)".into(),
            Sort::Top => "unknown (⊤)".into(),
            Sort::Union(bits) => {
                let parts: Vec<&str> = [
                    (Self::BIT_INT, "int"),
                    (Self::BIT_FLOAT, "float"),
                    (Self::BIT_STR, "string"),
                    (Self::BIT_BOOL, "bool"),
                    (Self::BIT_SYM, "sym"),
                    (Self::BIT_LABEL, "label"),
                    (Self::BIT_FN, "fn"),
                ]
                .iter()
                .filter(|(b, _)| bits & b != 0)
                .map(|(_, n)| *n)
                .collect();
                format!("({})", parts.join(" | "))
            }
        }
    }
}

#[derive(Debug, Clone, PartialEq)]
pub struct Rule {
    pub name: String,
    /// R4: invariant annotation, present on self-referential (loop) rules.
    pub inv: Option<Vec<InvConstraint>>,
    pub guard: Guard,
    pub effect: Vec<Op>,
}

/// D-sorted data values (§1): cnst ports carry one of these.
#[derive(Debug, Clone, PartialEq)]
pub enum Value {
    Int(i64),
    Float(f64),
    Str(String),
    Bool(bool),
    Sym(String),
    /// §9.9: null literal, usable as a call argument (e.g. `array_write`).
    Null,
    /// First-class label: a jump target as a value (@name).
    Label(String),
    /// First-class function: a fn name as a value (`fn name`), called with `call *x`.
    Fn(String),
    /// §9.9 (v0.2.4): first-class built-in: a built-in name as a value
    /// (`builtin drop`), called with `call *x`. Built-ins carry a static
    /// signature in `builtins::REGISTRY`, so `call *op` is checked even
    /// when the target is chosen at runtime.
    Builtin(String),
}

impl Value {
    pub fn as_num(&self) -> Option<f64> {
        match self {
            Value::Int(i) => Some(*i as f64),
            Value::Float(f) => Some(*f),
            _ => None,
        }
    }

    /// Sort name for diagnostics.
    pub fn sort_name(&self) -> String {
        match self {
            Value::Int(_) => "int".into(),
            Value::Float(_) => "float".into(),
            Value::Str(_) => "string".into(),
            Value::Bool(_) => "bool".into(),
            Value::Sym(_) => "sym".into(),
            Value::Label(_) => "@label".into(),
            Value::Fn(_) => "fn".into(),
            Value::Builtin(_) => "builtin".into(),
            Value::Null => "null".into(),
        }
    }
}

#[derive(Debug, Clone, PartialEq)]
pub enum Guard {
    /// at(label) — program counter is at this label.
    At(String),
    And(Box<Guard>, Box<Guard>),
    Not(Box<Guard>),
    /// structural guards on variables
    IsNull(String),
    NotNull(String),
    /// numeric guard, discharged to SMT (z3) — §8.7
    Cmp(String, CmpOp, Value),
    /// var-to-var numeric guard (`a < b`, `a >= b`), also SMT-discharged
    CmpVar(String, CmpOp, String),
    /// literal equality / inequality (any D sort)
    Eq(String, Value),
    Ne(String, Value),
    /// Equality / inequality / comparison against a general expression,
    /// evaluated structurally during guard evaluation (non-constant RHS).
    EqExpr(String, Box<Expr>),
    NeExpr(String, Box<Expr>),
    CmpExpr(String, CmpOp, Box<Expr>),
    /// ADT constructor test: `x is Circle` / `x is not Circle`
    /// (desugared match arms use this; `Circle` is a declared variant).
    IsCtor(String, String),
    /// Link pattern (§8.1, v0.2.5): `link(x, y, depth)`. Default depth 1
    /// means a direct @T field edge from x's object to y's object; depth > 1
    /// bounds the number of hops; depth <= 0 is unbounded reachability
    /// (≥ 0 hops, the old `link` behaviour).
    Link(String, String, Option<LinkDepth>),
}

/// Optional search depth of a `link(x, y, depth)` guard.
#[derive(Debug, Clone, PartialEq)]
pub enum LinkDepth {
    Lit(i64),
    Var(String),
}

/// An index: array `int` literal/var, or map `'sym` / `"string"` literal/var.
#[derive(Debug, Clone, PartialEq)]
pub enum Index {
    Var(String),
    Lit(i64),
    Sym(String),
    Str(String),
}

/// A call argument: a variable of the caller's frame or a literal value.
/// `All` is goto-only sugar (`goto('state, *)`): pass the whole current scope.
/// `SameAsEntry` is goto-only sugar (`goto('state, @)`): forward the same
/// entry interface the current state was entered with.
#[derive(Debug, Clone, PartialEq)]
pub enum Arg {
    Var(String),
    Lit(Value),
    /// Named argument `name = value` at a call site (resolved by desugaring).
    Named(String, Box<Arg>),
    /// Expression argument (e.g. `call(base, 9)`) lowered by desugaring.
    Expr(Box<Expr>),
    All,
    SameAsEntry,
}

/// Value returned by `ret`: a variable of the current frame, a field path
/// (`ret x.f`), or a literal.
#[derive(Debug, Clone, PartialEq)]
pub enum RetVal {
    Var(String),
    Field(String, String),
    Lit(Value),
}

#[derive(Debug, Clone, Copy, PartialEq)]
pub enum CmpOp {
    Lt,
    Le,
    Gt,
    Ge,
}

/// Invariant constraints (pattern annotations, §8.1 restricted fragment R1–R4).
#[derive(Debug, Clone, PartialEq)]
pub enum InvConstraint {
    /// variable has a kind
    Kind(String, VarKind),
    /// variable is null / not null
    Null(String),
    NotNull(String),
    /// grade of the link target of var: linear (1) or shared (ω)
    Grade(String, Grade),
    /// v0.2.6: numeric bound from guard, e.g. `x < 4`, `x >= 0`.
    /// Z3-verifiable arithmetic constraint.
    NumBound(String, CmpOp, Value),
    /// v0.2.6: boolean equality from guard, e.g. `flag == true`.
    BoolEq(String, bool),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum VarKind {
    Own,
    Ref,
    Const,
    Label,
    Fn, // holds a first-class function (Value::Fn)
    /// §9.9 (v0.2.4): holds a first-class built-in (Value::Builtin).
    Builtin,
}

impl VarKind {
    pub fn name(self) -> &'static str {
        match self {
            VarKind::Own => "own",
            VarKind::Ref => "ref",
            VarKind::Const => "const",
            VarKind::Label => "label",
            VarKind::Fn => "fn",
            VarKind::Builtin => "builtin",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Grade {
    Linear, // : 1
    Shared, // : ω
    /// Numeric grade (v0.2.5, R5): exactly n referencing ports.
    Num(u32),
}

/// Expression used in optional parameter defaults (v0.2.5). Evaluated at
/// each call site when the corresponding argument is omitted.
#[derive(Debug, Clone, PartialEq)]
pub enum Expr {
    Lit(Value),
    Var(String),
    /// Dotted field path `h.next.val` (head var + remaining path).
    /// v0.2.6: takes Box<Expr> to support chained access `a[0].field`.
    Field(Box<Expr>, String),
    /// Indexed read `a[i]` / `m[k]` inside an expression.
    /// v0.2.6: takes Box<Expr> to support chained indexing `a[0][0]`.
    Index(Box<Expr>, Index),
    Call {
        name: String,
        args: Vec<Expr>,
    },
    /// Indirect call through a fn variable: `call *f(args)`.
    CallVar {
        var: String,
        args: Vec<Expr>,
    },
    Neg(Box<Expr>),
    Not(Box<Expr>),
    Binary(BinOp, Box<Expr>, Box<Expr>),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BinOp {
    Add,
    Sub,
    Mul,
    Div,
    Mod,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    And,
    Or,
}

impl BinOp {
    pub fn symbol(self) -> &'static str {
        match self {
            BinOp::Add => "+",
            BinOp::Sub => "-",
            BinOp::Mul => "*",
            BinOp::Div => "/",
            BinOp::Mod => "%",
            BinOp::Eq => "==",
            BinOp::Ne => "!=",
            BinOp::Lt => "<",
            BinOp::Le => "<=",
            BinOp::Gt => ">",
            BinOp::Ge => ">=",
            BinOp::And => "&&",
            BinOp::Or => "||",
        }
    }
}

#[derive(Debug, Clone, PartialEq)]
#[allow(clippy::enum_variant_names)] // internal-only checker-normalisation variants
pub enum Op {
    /// Evaluate an expression into `dst` (used to materialise non-literal
    /// default parameter values at a call site).
    EvalExpr {
        dst: String,
        expr: Expr,
    },
    /// `goto('label)` or `goto('label, x, y, …)` — jump to a state. The
    /// optional argument list is the target's **entry interface**: those
    /// variables are moved/copied into the target state's scope (own handles
    /// move, other values copy). Variables not listed do not exist in the
    /// target state (§9.7 state-scoped variables).
    Goto(String, Vec<Arg>),
    GotoVar(String), // goto *x — jump to label held in var x
    /// `call(f, args)` / `dst = call(f, args)` — arguments/result cross frames.
    Call {
        name: String,
        args: Vec<Arg>,
        dst: Option<String>,
    },
    /// `call *x(args)` / `dst = call *x(args)` — dynamic target, typed signature.
    CallVar {
        var: String,
        args: Vec<Arg>,
        dst: Option<String>,
    },
    /// `ret` / `ret v` — pop frame, optionally binding a result in the caller.
    Ret(Option<RetVal>),
    Alloc2(String, Vec<String>), // alloc(x, f1, f2, …) — anonymous shape
    AllocTyped(String, String),  // alloc(x, T) — object of custom type T
    /// alloc(x, C) where C is an ADT constructor — tagged variant object.
    /// (Produced by desugaring AllocTyped; kept distinct so the runner/checker
    /// can tell constructor allocs from product-type allocs.)
    AllocTypedCtor(String, String),
    AllocArray(String, FieldSort), // alloc(x, [T; n]) — fixed-size array
    /// `alloc(x, T[>..])` / `alloc(x, T[>..<])` — Goose-style grow-only or
    /// grow-shrink array (v0.2.5).
    AllocGrow(String, FieldSort),
    /// `a.push(v)` / `dst = a.push(v)` — append a value or var; on `@T`
    /// elements `dst` binds a stable ref to the new element (Goose §growth).
    GrowPush {
        arr: String,
        arg: Arg,
        dst: Option<String>,
    },
    /// `dst = a.pop()` — pop the last element (grow-shrink arrays only).
    GrowPop {
        dst: String,
        arr: String,
    },
    ArrayRead {
        dst: String,
        arr: String,
        idx: Index,
    }, // v = a[i]
    ArrayWrite {
        arr: String,
        idx: Index,
        src: Arg,
    }, // a[i] = v (var or literal)
    ArrayWriteNull {
        arr: String,
        idx: Index,
    },
    ArrayLen {
        dst: String,
        arr: String,
    }, // n = len(a) / len(m)
    /// `alloc(m, map['sym, int])` — dynamic symbol/string-keyed map.
    /// Indexing (`m[key]`, `len(m)`) reuses ArrayRead/ArrayWrite/ArrayLen.
    AllocMap(String, FieldSort, FieldSort),
    /// `map_has(m, key)` / `map_remove(m, key)` / `map_filter` / `map_find`
    MapHas {
        dst: String,
        map: String,
        key: Index,
    },
    MapRemove {
        map: String,
        key: Index,
    },
    MapFilter {
        dst: String,
        map: String,
        pred: String,
    },
    MapFind {
        dst: String,
        map: String,
        pred: String,
    },
    /// Higher-order fixed-size array operations (v0.2.4): `pred` is a `fn`
    /// value `(T) -> int|bool`, `cmp` is a `fn` value `(T, T) -> int`.
    /// `filter`/`sort` return a NEW `[T; n]` array; `find` returns an element
    /// or `null`; `count` returns the number of non-null slots.
    ArrayFilter {
        dst: String,
        arr: String,
        pred: String,
    },
    ArrayFind {
        dst: String,
        arr: String,
        pred: String,
    },
    ArraySort {
        dst: String,
        arr: String,
        cmp: String,
    },
    ArrayCount {
        dst: String,
        arr: String,
    },
    Borrow(String, String),       // y := &x
    Read(String, String, String), // y := x.field
    Write {
        obj: String,
        path: String,
        src: Arg,
    }, // x.field := y (var or lit)
    WriteNull(String, String),    // x.field := null (pointer field)
    Move(String, String),         // y := move x (own handle)
    /// §9.9: `y = move x` where x is a value (const) var — a copy, not an
    /// ownership move. Produced by `call builtin move` on value vars.
    // Copy(String, String) is internal-only (checker normalisation).
    /// §9.10 (v0.2.5): `var x: T` — declaration-only variable. The var enters
    /// the current scope with a declared kind/sort but **no value**; it must be
    /// assigned by some op before any read (definite-assignment check in the
    /// checker). No runtime effect.
    Declare(String, VarKind, Option<Type>),
    MoveField(String, String, String), // y := move x.f.g — move out of a pointer field path
    Drop(String),
    /// Assign a literal or copy a variable into `dst`.
    Assign {
        dst: String,
        src: Arg,
    },
    /// Add a literal or variable into `dst` (numeric only).
    Add {
        dst: String,
        rhs: Arg,
    },
    // --- internal-only checker-normalisation forms (never emitted by the
    // parser or bytecode lowerer) ---
    SetLit(String, Value),
    CopyVar(String, String),
    AddLit(String, Value),
    AddVarOp(String, String),
    AddFieldConstOp(String, String, String),
    WriteVar(String, String, String),
    WriteLitOp(String, String, Value),
    WriteNullOp(String, String),
    ArrayWriteVar {
        arr: String,
        idx: Index,
        src: String,
    },
    ArrayWriteLitOp {
        arr: String,
        idx: Index,
        val: Value,
    },
    ArrayWriteNullOp {
        arr: String,
        idx: Index,
    },

    /// Sugar: desugars to dispatch rules (see sugar.rs).
    If {
        cond: Box<Guard>,
        then: Vec<Op>,
        els: Vec<Op>,
    },
    /// Sugar: `while [constraints] (cond) { body }` → self-referential rule.
    While {
        cond: Box<Guard>,
        body: Vec<Op>,
        inv: Option<Vec<InvConstraint>>,
    },
    /// Sugar: `match x { C1 { ops } | C2 { ops } | _ { ops } }` — desugars to
    /// guarded dispatch rules testing `x is C` (see sugar.rs). Exhaustiveness
    /// is checked statically by the checker.
    Match {
        scrutinee: String,
        arms: Vec<(Option<String>, Vec<Op>)>, // None = wildcard `_` arm
    },
}

impl Op {
    /// Canonical built-in call form of a lowered op: `(builtin, args, dst)`.
    /// Used by the checker to validate all built-in calls uniformly against
    /// `Builtin::call_sig`. Returns `None` for ops that have no built-in
    /// surface (control flow, declarations, ownership-only moves).
    pub fn builtin_form(&self) -> Option<(crate::builtins::Builtin, Vec<Arg>, Option<String>)> {
        use crate::builtins::Builtin as B;
        let v = |s: &str| Arg::Var(s.to_string());
        let lit = |x: Value| Arg::Lit(x);
        let arg_of = |a: &Arg| -> Arg {
            match a {
                Arg::Var(v) => Arg::Var(v.clone()),
                Arg::Lit(v) => Arg::Lit(v.clone()),
                _ => Arg::Lit(Value::Null),
            }
        };
        let idx = |i: &Index| match i {
            Index::Var(s) => v(s),
            Index::Lit(n) => lit(Value::Int(*n)),
            Index::Sym(s) => lit(Value::Sym(s.clone())),
            Index::Str(s) => lit(Value::Str(s.clone())),
        };
        Some(match self {
            Op::AllocTyped(x, t) => (B::Alloc, vec![v(x), lit(Value::Sym(t.clone()))], None),
            Op::Alloc2(x, fs) => (B::Alloc, vec![v(x), lit(Value::Str(fs.join(",")))], None),
            Op::AllocArray(x, sort) | Op::AllocGrow(x, sort) => {
                (B::Alloc, vec![v(x), lit(Value::Str(sort.name()))], None)
            }
            Op::AllocMap(x, k, val) => (
                B::Alloc,
                vec![
                    v(x),
                    lit(Value::Str(format!("map[{}, {}]", k.name(), val.name()))),
                ],
                None,
            ),
            Op::Borrow(y, x) => (B::Borrow, vec![v(x)], Some(y.clone())),
            Op::Read(d, x, path) => (
                B::Read,
                vec![v(x), lit(Value::Sym(path.clone()))],
                Some(d.clone()),
            ),
            Op::Write { obj, path, src } => (
                B::Write,
                vec![v(obj), lit(Value::Sym(path.clone())), arg_of(src)],
                None,
            ),
            Op::WriteNull(x, path) => (
                B::WriteNull,
                vec![v(x), lit(Value::Sym(path.clone()))],
                None,
            ),
            Op::Drop(x) => (B::Drop, vec![v(x)], None),
            Op::ArrayLen { dst, arr } => (B::Len, vec![v(arr)], Some(dst.clone())),
            Op::ArrayRead { dst, arr, idx: i } => {
                (B::ArrayRead, vec![v(arr), idx(i)], Some(dst.clone()))
            }
            Op::ArrayWrite { arr, idx: i, src } => {
                let a = arg_of(src);
                (B::ArrayWrite, vec![v(arr), idx(i), a], None)
            }
            Op::ArrayWriteNull { arr, idx: i } => {
                (B::ArrayWrite, vec![v(arr), idx(i), lit(Value::Null)], None)
            }
            Op::ArrayFilter { dst, arr, pred } => {
                (B::ArrayFilter, vec![v(arr), v(pred)], Some(dst.clone()))
            }
            Op::ArraySort { dst, arr, cmp } => {
                (B::ArraySort, vec![v(arr), v(cmp)], Some(dst.clone()))
            }
            Op::ArrayFind { dst, arr, pred } => {
                (B::ArrayFind, vec![v(arr), v(pred)], Some(dst.clone()))
            }
            Op::ArrayCount { dst, arr } => (B::ArrayCount, vec![v(arr)], Some(dst.clone())),
            Op::MapHas { dst, map, key } => (B::MapHas, vec![v(map), idx(key)], Some(dst.clone())),
            Op::MapRemove { map, key } => (B::MapRemove, vec![v(map), idx(key)], None),
            Op::MapFilter { dst, map, pred } => {
                (B::MapFilter, vec![v(map), v(pred)], Some(dst.clone()))
            }
            Op::MapFind { dst, map, pred } => {
                (B::MapFind, vec![v(map), v(pred)], Some(dst.clone()))
            }
            Op::Add { dst, rhs } => (B::Add, vec![v(dst), arg_of(rhs)], None),
            Op::GrowPush { arr, arg, dst } => {
                (B::ArrayPush, vec![v(arr), arg.clone()], dst.clone())
            }
            Op::GrowPop { dst, arr } => (B::ArrayPop, vec![v(arr)], Some(dst.clone())),
            _ => return None,
        })
    }
}
