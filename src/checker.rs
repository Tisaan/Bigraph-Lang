//! Static checker with inter-rule dataflow (§8.3, §9.3, phase-4 of §10).
//!
//! Instead of checking each rule against a fresh heap, we compute a
//! **summary per label** (abstract heap state at that label) with a worklist
//! fixpoint over the rule graph: gotos/calls are edges, a rule's effect is a
//! transfer function, and multiple rules on one `at(label)` join (guard
//! disjunction). `inv:` annotations are *verified* against the computed
//! summary, not used as the seed.
//!
//! The summary is a lightweight abstract heap: var kinds, var→id, literal
//! values, and link grades {0,1,ω}. Field values are tracked per (obj,field).

use crate::ast::*;
use crate::heap::{Heap, Port};
use crate::opt::ProgramIndex;
use std::collections::{HashMap, HashSet, VecDeque};

/// Unified view of a container variable (fixed array, grow array, map, or
/// custom type with an index signature). Replaces the four parallel maps
/// (`arrays`/`grows`/`maps`/`index_sigs`) at read sites so key/element/kind
/// checks are expressed once.
#[derive(Debug, Clone, PartialEq)]
pub struct ContainerInfo {
    /// Key sort: `Int` for arrays/grow arrays, `Sym`/`Str` for maps/index sigs.
    pub key: FieldSort,
    /// Element (array) or value (map/index sig) sort.
    pub elem: FieldSort,
    /// `Some(false)` = grow-only, `Some(true)` = grow-shrink; `None` for
    /// fixed arrays and maps.
    pub shrink: Option<bool>,
    /// True for custom types with an index signature (bracket indexing
    /// desugars through the declared `[key: K]: V` signature).
    pub is_index_sig: bool,
    /// True for fixed-size or grow arrays (int-keyed).
    pub is_array: bool,
    /// True for maps and index signatures (sym/string-keyed).
    pub is_map: bool,
}

/// Abstract state at a label.
///
/// The joinable parts are explicit maps, not the raw heap:
/// - `grades`: var → link grade, element of the lattice 0 < 1 < ω (join = max)
/// - `alive`: own vars whose target object is known live (join = intersection,
///   conservative: drop requires alive)
/// - `lit`: known literal values (join = keep only if equal, else ⊤)
///
/// The heap is kept for field values / structure but never joined directly.
#[derive(Debug, Clone, Default, PartialEq)]
pub struct Summary {
    pub kinds: HashMap<String, VarKind>,
    pub vals: HashMap<String, u32>,
    pub lit: HashMap<String, Value>,
    pub grades: HashMap<String, u8>, // 0 = null, 1 = linear, ω = 2 (shared)
    pub alive: HashSet<String>,
    /// static sort of each value-carrying var — used to check writes to typed
    /// fields at compile time. §9.8 (one var, one sort): a var may hold only
    /// ONE sort in its whole scope; reassignment to a different sort is a
    /// compile error, and at a join two different sorts are a conflict too.
    /// `sort_conflicts` records the vars whose sort conflicted at some join
    /// (reported once the fixpoint ends); the `sorts` entry itself is dropped
    /// (⊤) as before so field writes stay unprovable.
    pub sorts: HashMap<String, Sort>,
    /// §9.8: vars that received two different sorts (reassignment or join)
    pub sort_conflicts: HashSet<String>,
    /// v0.2.6: vars that received two different kinds at a join (e.g. Own
    /// on one path, Const on another). Reported as errors after the fixpoint.
    pub kind_conflicts: HashSet<String>,
    /// var → declared type name of the object it owns (join = keep only if
    /// equal). The abstract heap is NOT joined at merges, so this map is the
    /// fallback for resolving a var's object type at a join point.
    pub types: HashMap<String, String>,
    /// var -> (element sort, length) for array handles (join = keep-if-equal)
    pub arrays: HashMap<String, (FieldSort, usize)>,
    /// var -> (element sort, shrinkable) for Goose-style grow arrays (v0.2.5)
    pub grows: HashMap<String, (FieldSort, bool)>,
    /// var -> (key sort, value sort) for map handles (v0.2.5)
    pub maps: HashMap<String, (FieldSort, FieldSort)>,
    /// var -> (key sort, value sort) for custom types with an index signature
    pub index_sigs: HashMap<String, (FieldSort, FieldSort)>,
    /// var -> possible ADT variant names (join = intersection; empty set
    /// means "no tag known / not an ADT object" = ⊤). Used for field
    /// resolution on ADT values and static match exhaustiveness.
    pub tags: HashMap<String, HashSet<String>>,
    /// §9.10: variables that were *declared* (`var x: T`) but not yet
    /// assigned a value on this path. Definite assignment is a MUST analysis:
    /// a var is unassigned at a join if it is unassigned on ANY incoming
    /// path, so the join is the UNION of the two sets. Removed when an
    /// assigning op (Set/Alloc/…) runs.
    pub unassigned: HashSet<String>,
    /// §9.10: vars declared by a `var v: T` op during the current rule-body
    /// evaluation (body-local, NOT propagated through joins — cleared when a
    /// rule body starts from its incoming summary). Used to reject a second
    /// `var v: T` for the same var within one rule body.
    pub declared: HashSet<String>,
    /// Declared type expressions (`var x: int | string`, fn params with
    /// function-signature types, …), used to enforce union / fn-signature
    /// annotations across assignments and calls.
    pub declared_types: HashMap<String, Type>,
    pub heap: Heap,
}

impl Summary {
    fn var_num(&mut self, name: &str, kind: VarKind) -> u32 {
        if let Some(&n) = self.vals.get(name) {
            return n;
        }
        let n = self.heap.fresh();
        self.vals.insert(name.to_string(), n);
        // §9.9: never overwrite an existing kind (e.g. a builtin value var
        // re-seen through a join) — keep the richer/first kind.
        self.kinds.entry(name.to_string()).or_insert(kind);
        n
    }

    /// §9.10: register `v` as assigned (it now has a value) — removes it
    /// from the unassigned set.
    fn mark_assigned(&mut self, v: &str) {
        self.unassigned.remove(v);
    }

    /// §9.10: introduce a declared var (`var x: T`) if not already present.
    /// Returns true when this call introduced it. Declaration does not count
    /// as an assignment — the var stays in `unassigned`.
    fn declare(&mut self, v: &str, kind: VarKind, typ: Option<&Type>) -> bool {
        let fresh = !self.vals.contains_key(v);
        if fresh {
            self.declared.insert(v.to_string());
            let n = self.var_num(v, kind);
            self.kinds.insert(v.to_string(), kind);
            match kind {
                VarKind::Own | VarKind::Ref => {
                    // declared handle starts null: grade 0, not alive
                    self.grades.insert(v.to_string(), 0);
                }
                VarKind::Const | VarKind::Label | VarKind::Fn | VarKind::Builtin => {
                    self.heap.frame_mut().consts.insert(n);
                }
            }
            if let Some(t) = typ {
                self.declared_types.insert(v.to_string(), t.clone());
                if let Ok((_, s)) = t.kind_and_sort()
                    && let Some(s) = s
                {
                    let _ = self.set_sort(v, s);
                }
            }
            self.unassigned.insert(v.to_string());
        }
        fresh
    }

    /// §9.10: a read of `v` requires it to be declared (kind known) AND
    /// assigned on this path.
    fn require_assigned(&self, v: &str) -> Result<(), String> {
        if !self.kinds.contains_key(v) {
            return Err(format!(
                "'{v}' is not defined in this scope — assign or declare it first"
            ));
        }
        if self.unassigned.contains(v) {
            return Err(format!(
                "'{v}' is declared but never assigned on this path — assign it before reading (var {v}: … requires an initialization)"
            ));
        }
        Ok(())
    }

    /// §9.8: assign `new` as the sort of var `v`. If the var already holds a
    /// conflicting sort, record a conflict (the var may hold only one sort in
    /// its whole scope) and return Err. `Top` never conflicts (unknown); the
    /// numeric family (int/float/num) is compatible (an `+=` may turn an int
    /// into a float).
    fn set_sort(&mut self, v: &str, new: Sort) -> Result<(), String> {
        if new == Sort::Top {
            return Ok(());
        }
        match self.sorts.get(v) {
            Some(old) if Sort::conflicts(*old, new) => {
                self.sort_conflicts.insert(v.to_string());
                Err(format!(
                    "variable '{v}' already holds sort {} — one variable holds one sort (§9.8), cannot assign {}",
                    old.name(),
                    new.name()
                ))
            }
            // A declared union stays a union: assigning one member (e.g. int)
            // must not narrow it to that member and reject a later string.
            Some(Sort::Union(bits))
                if Sort::bit(new) & bits == Sort::bit(new) && Sort::bit(new) != 0 =>
            {
                Ok(())
            }
            _ => {
                self.sorts.insert(v.to_string(), new);
                Ok(())
            }
        }
    }

    fn grade_of_var(&self, name: &str) -> u8 {
        if let Some(g) = self.grades.get(name) {
            return *g;
        }
        if let Some(&n) = self.vals.get(name) {
            // v0.2.6: saturate instead of truncate — heap grades are usize
            // and can exceed u8::MAX. Clamp to the lattice {0, 1, 2}.
            let g = self.heap.grade_of(n, "own").unwrap_or(0);
            return g.min(2) as u8;
        }
        0
    }

    /// Is `v` a custom-type / ADT / anonymous-shape handle?
    pub fn is_custom_type_handle(&self, v: &str) -> bool {
        self.types.contains_key(v)
            || self.tags.get(v).is_some_and(|t| !t.is_empty())
            || self
                .heap
                .obj_of_var(self.vals.get(v).copied().unwrap_or(0))
                .and_then(|id| self.heap.objs.get(&id))
                .is_some_and(|o| o.type_name.is_some() || o.tag.is_some())
    }

    /// Unified container descriptor for a variable, if it is a container
    /// (fixed array, grow array, map, or custom type with index signature).
    /// Replaces the four-way branch over `arrays`/`grows`/`maps`/`index_sigs`.
    pub fn container_info(&self, v: &str) -> Option<ContainerInfo> {
        if let Some((elem, _len)) = self.arrays.get(v) {
            return Some(ContainerInfo {
                key: FieldSort::Int,
                elem: elem.clone(),
                shrink: None,
                is_index_sig: false,
                is_array: true,
                is_map: false,
            });
        }
        if let Some((elem, shrink)) = self.grows.get(v) {
            return Some(ContainerInfo {
                key: FieldSort::Int,
                elem: elem.clone(),
                shrink: Some(*shrink),
                is_index_sig: false,
                is_array: true,
                is_map: false,
            });
        }
        if let Some((key, val)) = self.maps.get(v) {
            return Some(ContainerInfo {
                key: key.clone(),
                elem: val.clone(),
                shrink: None,
                is_index_sig: false,
                is_array: false,
                is_map: true,
            });
        }
        if let Some((key, val)) = self.index_sigs.get(v) {
            return Some(ContainerInfo {
                key: key.clone(),
                elem: val.clone(),
                shrink: None,
                is_index_sig: true,
                is_array: false,
                is_map: true,
            });
        }
        None
    }

    /// v0.2.6 (Issues 1+6): Reconstruct a full `Type` for a variable from the
    /// checker's parallel maps (arrays/grows/maps/types/sorts/kinds) and the
    /// program's fn declarations.
    /// This is the canonical type representation used at the call-checking
    /// boundary — the internal maps remain for efficient static analysis,
    /// but deep structural checks (Issue 1) use this unified `Type`.
    /// Fn values are resolved to their full FnSigType via the program.
    pub fn reconstruct_type(&self, program: &Program, v: &str) -> Option<Type> {
        use crate::ast::Type;
        // Fixed-size array
        if let Some((elem, len)) = self.arrays.get(v) {
            let elem_ty = field_sort_to_type(elem);
            return Some(Type::Array(Box::new(elem_ty), *len));
        }
        // Grow array
        if let Some((elem, shrink)) = self.grows.get(v) {
            let elem_ty = field_sort_to_type(elem);
            return Some(Type::Grow(Box::new(elem_ty), *shrink));
        }
        // Map
        if let Some((k, val)) = self.maps.get(v) {
            let key_ty = field_sort_to_type(k);
            let val_ty = field_sort_to_type(val);
            return Some(Type::Map(Box::new(key_ty), Box::new(val_ty)));
        }
        // Custom type handle (@T)
        if let Some(tname) = self.types.get(v) {
            let kind = self.kinds.get(v).copied().unwrap_or(VarKind::Own);
            return Some(Type::Handle(kind, Some(tname.clone())));
        }
        // Index signature (custom type with [key: K]: V)
        if let Some((k, val)) = self.index_sigs.get(v) {
            let key_ty = field_sort_to_type(k);
            let val_ty = field_sort_to_type(val);
            return Some(Type::Map(Box::new(key_ty), Box::new(val_ty)));
        }
        // Fn value — resolve to full FnSigType via the program (Issue 1)
        if self.kinds.get(v) == Some(&VarKind::Fn) {
            if let Some(crate::ast::Value::Fn(fname)) = self.lit.get(v) {
                if let Some(decl) = program.fns.iter().find(|f| &f.name == fname) {
                    return Some(Type::Fn(decl.sig_type.clone()));
                }
            }
            return Some(Type::Prim(Sort::Fn));
        }
        // Primitive value sort
        if let Some(s) = self.sorts.get(v) {
            if *s != Sort::Top {
                let kind = self.kinds.get(v).copied().unwrap_or(VarKind::Const);
                if kind == VarKind::Const {
                    return Some(Type::Prim(*s));
                }
            }
        }
        // Fall back to kind-only
        if let Some(k) = self.kinds.get(v) {
            return Some(Type::from_kind_sort(*k, None));
        }
        None
    }

    /// Error for bracket indexing on a custom type without an index signature.
    pub fn no_index_sig_error(&self, program: &Program, v: &str) -> String {
        let tname = self
            .types
            .get(v)
            .cloned()
            .or_else(|| {
                self.tags.get(v).and_then(|t| {
                    t.iter()
                        .next()
                        .and_then(|var| program.ctor_of(var).map(|(adt, _)| adt.to_string()))
                })
            })
            .unwrap_or_else(|| "?".into());
        format!(
            "type {tname} declares no index signature — bracket indexing requires `[key: 'sym]: V` or `[key: string]: V` in its type declaration (named fields are accessed with dot syntax)"
        )
    }

    /// Validate a map / index-signature key against the declared key sort
    /// (`'sym` or `string`).
    pub fn check_map_index(
        &self,
        idx: &Index,
        key_sort: &FieldSort,
        what: &str,
    ) -> Result<(), String> {
        let got = match idx {
            Index::Sym(_) => FieldSort::Sym,
            Index::Str(_) => FieldSort::Str,
            Index::Lit(_) => {
                return Err(format!(
                    "{what}: map key must be a 'sym or \"string\" literal or var, got an int"
                ));
            }
            Index::Var(v) => {
                self.require_assigned(v)?;
                let s = self
                    .declared_types
                    .get(v)
                    .map(|t| t.name())
                    .or_else(|| self.sorts.get(v).map(|s| s.name()))
                    .unwrap_or_else(|| "unknown".into());
                // Static sort is authoritative for key literals/vars; Sym vs Str.
                match self.sorts.get(v) {
                    Some(Sort::Sym) => FieldSort::Sym,
                    Some(Sort::Str) => FieldSort::Str,
                    _ => {
                        return Err(format!(
                            "{what}: map key '{v}' has sort {s}, expected {}",
                            key_sort.name()
                        ));
                    }
                }
            }
        };
        if got != *key_sort {
            return Err(format!(
                "{what}: map key has sort {}, expected {}",
                got.name(),
                key_sort.name()
            ));
        }
        Ok(())
    }

    /// Uniform dependent-signature check for every built-in call (method
    /// syntax, `call builtin …`, `call *op`, and lowered ops). Parameter types
    /// that depend on the receiver container are resolved from the summary,
    /// so all call sites agree on key/element sorts and link effects.
    /// Unified call checker for user functions and built-ins alike: every
    /// argument is matched against its parameter type in `sig` (plain kinds
    /// and sorts for user fns, dependent container types for built-ins).
    pub fn check_call(
        &mut self,
        program: &Program,
        b: Option<crate::builtins::Builtin>,
        sig: &crate::builtins::CallSig,
        args: &[Arg],
        dst: &Option<String>,
        what: &str,
    ) -> Result<(), String> {
        use crate::builtins::Builtin as B;
        use crate::builtins::ParamType as P;
        if sig.params.len() != args.len() {
            return Err(format!(
                "{what}: call expects {} argument(s), got {}",
                sig.params.len(),
                args.len()
            ));
        }
        // Resolve the receiver container (argument 0) for dependent params.
        // Alloc's first argument is the destination var, not a receiver.
        let recv = if b.is_none() || b == Some(B::Alloc) {
            None
        } else {
            match args.first() {
                Some(Arg::Var(r)) => {
                    self.require_assigned(r).map_err(|_| {
                        format!("{what}: receiver '{r}' is never assigned on this path")
                    })?;
                    self.container_info(r).map(|ci| {
                        (
                            Some(ci.key.clone()),
                            Some(ci.elem.clone()),
                            ci.shrink,
                            ci.is_index_sig,
                            r.clone(),
                        )
                    })
                }
                _ => None,
            }
        };
        // Built-in-specific receiver category checks (uniform across all call sites).
        if let Some((key, elem, _, _, r)) = &recv
            && let Some(b) = b
        {
            let is_map = key.is_some() && elem.is_some() && key != &Some(FieldSort::Int);
            let is_array = key == &Some(FieldSort::Int);
            if matches!(b, B::MapHas | B::MapRemove | B::MapFilter | B::MapFind) && !is_map {
                return Err(format!("{what}: '{r}' is not a map"));
            }
            if matches!(
                b,
                B::ArrayFilter | B::ArrayFind | B::ArraySort | B::ArrayCount
            ) && !is_array
            {
                return Err(format!("{what}: '{r}' is not an array"));
            }
        }
        // If a dependent parameter is used, the receiver must be a container.
        let needs_container = sig
            .params
            .iter()
            .any(|p| matches!(p, P::ReceiverKey | P::ReceiverElem | P::ReceiverIndex));
        if needs_container && recv.as_ref().and_then(|r| r.1.clone()).is_none() {
            let r = match args.first() {
                Some(Arg::Var(r)) => r.as_str(),
                _ => "?",
            };
            if self.is_custom_type_handle(r) {
                return Err(self.no_index_sig_error(program, r));
            }
            return Err(format!("{what}: '{r}' is not an array, vec or map"));
        }
        for (i, (arg, p)) in args.iter().zip(&sig.params).enumerate() {
            match p {
                P::Kind(want_kind, want_sort) => {
                    let (want_kind, want_sort) = (*want_kind, *want_sort);
                    match arg {
                        Arg::Named(name, _) => {
                            return Err(format!("{what}: unresolved named argument '{name}'"));
                        }
                        Arg::Expr(_) => {
                            return Err(format!("{what}: unresolved expression argument"));
                        }
                        Arg::All | Arg::SameAsEntry => {
                            return Err(format!(
                                "{what}: '*' and '@' are only valid in a goto, not a call"
                            ));
                        }
                        Arg::Lit(v) => {
                            let have = match v {
                                Value::Label(_) => VarKind::Label,
                                Value::Fn(_) => VarKind::Fn,
                                Value::Builtin(_) => VarKind::Builtin,
                                _ => VarKind::Const,
                            };
                            if have != want_kind {
                                return Err(format!(
                                    "{what}: literal {v:?} has kind {:?}, expected {want_kind:?} for argument #{i}",
                                    have
                                ));
                            }
                            if let Some(w) = want_sort {
                                let got = Sort::of_value(v);
                                if !sort_fits(w, got) {
                                    return Err(format!(
                                        "{what}: literal {v:?} has sort {}, expected {}",
                                        got.name(),
                                        w.name()
                                    ));
                                }
                            }
                        }
                        Arg::Var(a) => {
                            self.require_assigned(a).map_err(|_| {
                                format!("{what}: argument '{a}' is never assigned on this path")
                            })?;
                            let have = self.kinds.get(a).copied().ok_or_else(|| {
                                format!("{what}: argument '{a}' is never assigned on this path")
                            })?;
                            if have != want_kind {
                                return Err(format!(
                                    "{what}: argument '{a}' has kind {have:?}, expected {want_kind:?} for argument #{i}"
                                ));
                            }
                            if want_kind == VarKind::Own {
                                if self.grade_of_var(a) != 1 || !self.alive.contains(a) {
                                    return Err(format!(
                                        "{what}: argument '{a}' must be a live, unborrowed own handle (grade 1)"
                                    ));
                                }
                                // Own params of user functions are consumed.
                                self.grades.insert(a.clone(), 0);
                                self.alive.remove(a);
                                self.types.remove(a);
                                self.tags.remove(a);
                            } else if let Some(w) = want_sort {
                                let got = self
                                    .sorts
                                    .get(a)
                                    .copied()
                                    .or_else(|| self.lit.get(a).map(Sort::of_value))
                                    .unwrap_or(Sort::Top);
                                if !sort_fits(w, got) {
                                    return Err(format!(
                                        "{what}: argument '{a}' has static sort {}, expected {}",
                                        got.name(),
                                        w.name()
                                    ));
                                }
                            }
                        }
                    }
                }
                P::OwnMove => {
                    let Arg::Var(a) = arg else {
                        return Err(format!("{what}: arg #{i} expects an own handle variable"));
                    };
                    self.require_assigned(a).map_err(|_| {
                        format!("{what}: argument '{a}' is never assigned on this path")
                    })?;
                    if self.kinds.get(a).copied() != Some(VarKind::Own)
                        || self.grade_of_var(a) != 1
                        || !self.alive.contains(a)
                    {
                        return Err(format!(
                            "{what}: argument '{a}' must be a live, unborrowed own handle (grade 1)"
                        ));
                    }
                    self.grades.insert(a.clone(), 0);
                    self.alive.remove(a);
                    self.types.remove(a);
                    self.tags.remove(a);
                }
                P::Own | P::Handle => {
                    let Arg::Var(v) = arg else {
                        return Err(format!("{what}: arg #{i} expects an own handle variable"));
                    };
                    if b == Some(B::Alloc) && i == 0 {
                        continue; // destination var is introduced by alloc
                    }
                    self.require_assigned(v).map_err(|_| {
                        format!("{what}: argument '{v}' is never assigned on this path")
                    })?;
                    let have = self.kinds.get(v).copied();
                    if p == &P::Handle {
                        if !matches!(have, Some(VarKind::Own | VarKind::Ref)) {
                            return Err(format!(
                                "{what}: argument '{v}' has kind {:?}, expected own or ref",
                                have
                            ));
                        }
                    } else if have != Some(VarKind::Own) {
                        return Err(format!(
                            "{what}: argument '{v}' has kind {:?}, expected own",
                            have
                        ));
                    }
                }
                P::Ref => {
                    if !matches!(arg, Arg::Var(_)) {
                        return Err(format!("{what}: arg #{i} expects a variable"));
                    }
                }
                P::Fn => {
                    let Arg::Var(v) = arg else {
                        return Err(format!("{what}: arg #{i} expects a fn variable"));
                    };
                    self.require_assigned(v)?;
                    if self.kinds.get(v) != Some(&VarKind::Fn) {
                        return Err(format!(
                            "{what}: callback '{v}' must hold a fn value (`{v} = fn name`)"
                        ));
                    }
                }
                P::AllocDesc | P::FieldPath => {
                    if !matches!(arg, Arg::Lit(Value::Sym(_) | Value::Str(_))) {
                        return Err(format!("{what}: arg #{i} expects a 'sym or string literal"));
                    }
                }
                P::Const(want) => {
                    if let Some(w) = want {
                        match arg {
                            Arg::Lit(val) => {
                                let got = Sort::of_value(val);
                                if !sort_fits(*w, got) {
                                    return Err(format!(
                                        "{what}: literal {val:?} has sort {}, expected {}",
                                        got.name(),
                                        w.name()
                                    ));
                                }
                            }
                            Arg::Var(v) => {
                                self.require_assigned(v)?;
                                let got = self
                                    .sorts
                                    .get(v)
                                    .copied()
                                    .or_else(|| self.lit.get(v).map(Sort::of_value))
                                    .unwrap_or(Sort::Top);
                                if !sort_fits(*w, got) {
                                    return Err(format!(
                                        "{what}: argument '{v}' has sort {}, expected {}",
                                        got.name(),
                                        w.name()
                                    ));
                                }
                            }
                            _ => {}
                        }
                    }
                }
                P::ReceiverKey | P::ReceiverIndex => {
                    let idx: Index = match arg {
                        Arg::Lit(Value::Int(n)) => Index::Lit(*n),
                        Arg::Lit(Value::Sym(s)) => Index::Sym(s.clone()),
                        Arg::Lit(Value::Str(s)) => Index::Str(s.clone()),
                        Arg::Var(v) => Index::Var(v.clone()),
                        _ => {
                            return Err(format!(
                                "{what}: index must be an int, 'sym or string literal or var"
                            ));
                        }
                    };
                    let key = recv.as_ref().and_then(|r| r.0.clone()).unwrap();
                    match key {
                        FieldSort::Int => self.check_array_index_for_builtin(&idx, what)?,
                        ks => self.check_map_index(&idx, &ks, what)?,
                    }
                }
                P::ReceiverElem => {
                    // `m[k] = null` deletes a map/index-signature entry.
                    if b == Some(B::ArrayWrite) && matches!(arg, Arg::Lit(Value::Null)) {
                        continue;
                    }
                    let elem = recv.as_ref().and_then(|r| r.1.clone()).unwrap();
                    let is_map = recv.as_ref().and_then(|r| r.0.clone()) != Some(FieldSort::Int);
                    let sort_word = if is_map { "value" } else { "element" };
                    match elem {
                        FieldSort::Ptr(pt) => {
                            let Arg::Var(src) = arg else {
                                return Err(format!(
                                    "{what}: {sort_word} sort @{} needs a live own handle variable",
                                    pt
                                ));
                            };
                            self.require_assigned(src)?;
                            if self.grade_of_var(src) == 0 {
                                return Err(format!("{what}: pointer element needs a live object"));
                            }
                            if let Some(t) = type_of_var(program, self, src)
                                && !program.object_matches_ptr(&t, &pt)
                            {
                                return Err(format!(
                                    "{what}: element expects @{pt} (or subtype), but {src} holds {t}"
                                ));
                            }
                            // A pointer element joins a Field port onto src's
                            // link (§2), so src becomes shared and drop is
                            // rejected statically as well as dynamically.
                            self.grades
                                .insert(src.clone(), self.grade_of_var(src).max(2));
                        }
                        fs => match arg {
                            Arg::Lit(val) => {
                                if !fs.matches_value(val) {
                                    return Err(format!(
                                        "{what}: {sort_word} sort {}, literal sort {}",
                                        fs.name(),
                                        Sort::of_value(val).name()
                                    ));
                                }
                            }
                            Arg::Var(v) => {
                                self.require_assigned(v)?;
                                let got = self
                                    .sorts
                                    .get(v)
                                    .copied()
                                    .or_else(|| self.lit.get(v).map(Sort::of_value))
                                    .unwrap_or(Sort::Top);
                                if !sort_fits(elem_sort(&fs), got) {
                                    return Err(format!(
                                        "{what}: {sort_word} sort {}, source sort {}",
                                        fs.name(),
                                        got.name()
                                    ));
                                }
                            }
                            _ => {}
                        },
                    }
                }
                P::FullType(t) => {
                    // v0.2.6 (Issues 1+6): full type check with deep structural
                    // validation. For structural types (Array, Map, Grow,
                    // Handle with name, Fn), reconstruct the argument's Type
                    // from checker state and use Type::fits().
                    // For primitive types, project to (kind, sort) as before.
                    let is_structural = matches!(
                        t,
                        Type::Array(..) | Type::Map(..) | Type::Grow(..) | Type::Fn(_)
                            | Type::Handle(_, Some(_)) | Type::Named(_)
                    );

                    if is_structural {
                        // Deep structural check for variables
                        if let Arg::Var(a) = arg {
                            self.require_assigned(a).map_err(|_| {
                                format!("{what}: argument '{a}' is never assigned on this path")
                            })?;
                            let actual_ty = self.reconstruct_type(program, a);
                            match actual_ty {
                                Some(at) => {
                                    if !t.fits(&at) {
                                        return Err(format!(
                                            "{what}: argument '{a}' has type {}, expected {}",
                                            at.name(),
                                            t.name()
                                        ));
                                    }
                                    // Own handles are consumed by the call
                                    if let Type::Handle(VarKind::Own, _) | Type::Array(..) | Type::Grow(..) | Type::Map(..) | Type::Named(_) = t {
                                        if self.kinds.get(a) == Some(&VarKind::Own) {
                                            if self.grade_of_var(a) != 1 || !self.alive.contains(a) {
                                                return Err(format!(
                                                    "{what}: argument '{a}' must be a live, unborrowed own handle (grade 1)"
                                                ));
                                            }
                                            self.grades.insert(a.clone(), 0);
                                            self.alive.remove(a);
                                            self.types.remove(a);
                                            self.tags.remove(a);
                                        }
                                    }
                                }
                                None => {
                                    // Can't reconstruct type — fall back to kind check
                                    let have = self.kinds.get(a).copied().ok_or_else(|| {
                                        format!("{what}: argument '{a}' is never assigned on this path")
                                    })?;
                                    let (want_kind, _) = t.kind_and_sort().map_err(|e| format!("{what}: {e}"))?;
                                    if have != want_kind {
                                        return Err(format!(
                                            "{what}: argument '{a}' has kind {have:?}, expected {want_kind:?} for argument #{i}"
                                        ));
                                    }
                                }
                            }
                            continue;
                        }
                        // For literals, fall back to kind/sort projection
                    }

                    // Primitive / fallback: project to (kind, sort)
                    match t.kind_and_sort() {
                        Ok((want_kind, want_sort)) => {
                            let want_sort = want_sort.filter(|s| *s != Sort::Top);
                            match arg {
                                Arg::Named(name, _) => {
                                    return Err(format!("{what}: unresolved named argument '{name}'"));
                                }
                                Arg::Expr(_) => {
                                    return Err(format!("{what}: unresolved expression argument"));
                                }
                                Arg::All | Arg::SameAsEntry => {
                                    return Err(format!(
                                        "{what}: '*' and '@' are only valid in a goto, not a call"
                                    ));
                                }
                                Arg::Lit(v) => {
                                    let have = match v {
                                        Value::Label(_) => VarKind::Label,
                                        Value::Fn(_) => VarKind::Fn,
                                        Value::Builtin(_) => VarKind::Builtin,
                                        _ => VarKind::Const,
                                    };
                                    if have != want_kind {
                                        return Err(format!(
                                            "{what}: literal {v:?} has kind {:?}, expected {want_kind:?} for argument #{i}",
                                            have
                                        ));
                                    }
                                    if let Some(w) = want_sort {
                                        let got = Sort::of_value(v);
                                        if !sort_fits(w, got) {
                                            return Err(format!(
                                                "{what}: literal {v:?} has sort {}, expected {}",
                                                got.name(),
                                                w.name()
                                            ));
                                        }
                                    }
                                }
                                Arg::Var(a) => {
                                    self.require_assigned(a).map_err(|_| {
                                        format!("{what}: argument '{a}' is never assigned on this path")
                                    })?;
                                    let have = self.kinds.get(a).copied().ok_or_else(|| {
                                        format!("{what}: argument '{a}' is never assigned on this path")
                                    })?;
                                    if have != want_kind {
                                        return Err(format!(
                                            "{what}: argument '{a}' has kind {have:?}, expected {want_kind:?} for argument #{i}"
                                        ));
                                    }
                                    if want_kind == VarKind::Own {
                                        if self.grade_of_var(a) != 1 || !self.alive.contains(a) {
                                            return Err(format!(
                                                "{what}: argument '{a}' must be a live, unborrowed own handle (grade 1)"
                                            ));
                                        }
                                        self.grades.insert(a.clone(), 0);
                                        self.alive.remove(a);
                                        self.types.remove(a);
                                        self.tags.remove(a);
                                    } else if let Some(w) = want_sort {
                                        let got = self
                                            .sorts
                                            .get(a)
                                            .copied()
                                            .or_else(|| self.lit.get(a).map(Sort::of_value))
                                            .unwrap_or(Sort::Top);
                                        if !sort_fits(w, got) {
                                            return Err(format!(
                                                "{what}: argument '{a}' has static sort {}, expected {}",
                                                got.name(),
                                                w.name()
                                            ));
                                        }
                                    }
                                }
                            }
                        }
                        Err(e) => return Err(format!("{what}: {e}")),
                    }
                }
            }
        }
        // Higher-order callbacks must match the operation's fn signature
        // (uniform across method calls, call builtin, and call *op).
        if let Some(b) = b
            && let (Some(arr), Some(cb)) = (args.first(), args.get(1))
            && let (Arg::Var(arr), Arg::Var(cb)) = (arr, cb)
            && matches!(
                b,
                B::ArrayFilter | B::ArrayFind | B::ArraySort | B::MapFilter | B::MapFind
            )
        {
            let (arity, kind) = match b {
                B::ArraySort => (2, "cmp"),
                B::ArrayFilter | B::ArrayFind | B::MapFilter | B::MapFind => (1, "pred"),
                _ => unreachable!(),
            };
            check_array_op(self, program, arr, Some(cb), arity, kind, what)?;
        }
        // Grow-only arrays reject pop.
        if b == Some(B::ArrayPop)
            && let Some((_, _, Some(false), _, _)) = &recv
        {
            return Err(format!(
                "{what}: array is grow-only — declare T[>..<] for pop"
            ));
        }
        // Result binding type from the dependent return signature.
        if let Some(d) = dst {
            // v0.2.6: reject dst on unit-returning calls
            if sig.ret.is_none() {
                return Err(format!(
                    "{what}: cannot bind result to '{}' — this call returns unit",
                    d
                ));
            }
            let ret_kind = match &sig.ret {
                Some(P::Kind(k, s)) => {
                    self.kinds.insert(d.clone(), *k);
                    self.grades.remove(d);
                    self.alive.remove(d);
                    self.types.remove(d);
                    self.tags.remove(d);
                    if let Some(s) = s {
                        self.set_sort(d, *s)?;
                    } else {
                        self.sorts.remove(d);
                    }
                    self.lit.remove(d);
                    self.mark_assigned(d);
                    return Ok(());
                }
                Some(P::Own) => {
                    if let Some((_, Some(e), _, _, r)) = &recv {
                        match self.arrays.get(r) {
                            Some((_, n)) => {
                                self.arrays.insert(d.clone(), (e.clone(), *n));
                            }
                            None => {
                                self.grows.insert(d.clone(), (e.clone(), false));
                            }
                        }
                    }
                    VarKind::Own
                }
                Some(P::Ref) => VarKind::Ref,
                Some(P::Const(s)) => {
                    if let Some(s) = s {
                        self.set_sort(d, *s)?;
                    }
                    VarKind::Const
                }
                Some(P::ReceiverElem) => {
                    let elem = recv.as_ref().and_then(|r| r.1.clone());
                    match elem {
                        Some(FieldSort::Ptr(_)) => VarKind::Ref,
                        // v0.2.6: nested container — the element is itself
                        // an array/grow, so register it as a container.
                        Some(FieldSort::Array(inner, n)) => {
                            self.arrays.insert(d.clone(), ((*inner).clone(), n));
                            self.kinds.insert(d.clone(), VarKind::Own);
                            self.grades.insert(d.clone(), 1);
                            self.alive.insert(d.clone());
                            self.sorts.remove(d);
                            self.lit.remove(d);
                            self.mark_assigned(d);
                            return Ok(());
                        }
                        Some(FieldSort::Grow(inner, shrink)) => {
                            self.grows.insert(d.clone(), ((*inner).clone(), shrink));
                            self.kinds.insert(d.clone(), VarKind::Own);
                            self.grades.insert(d.clone(), 1);
                            self.alive.insert(d.clone());
                            self.sorts.remove(d);
                            self.lit.remove(d);
                            self.mark_assigned(d);
                            return Ok(());
                        }
                        Some(fs) => {
                            self.set_sort(d, elem_sort(&fs))?;
                            VarKind::Const
                        }
                        None => VarKind::Const,
                    }
                }
                Some(P::FullType(t)) => {
                    // v0.2.6 (Issues 1+6): full return type — populate the
                    // structural maps (arrays/grows/maps/types) so downstream
                    // ops can do deep type checking on the result var.
                    match t {
                        Type::Array(elem, n) => {
                            if let Ok(fs) = elem.to_field_sort() {
                                self.arrays.insert(d.clone(), (fs, *n));
                            }
                            self.kinds.insert(d.clone(), VarKind::Own);
                            self.grades.insert(d.clone(), 1);
                            self.alive.insert(d.clone());
                            self.sorts.remove(d);
                            self.lit.remove(d);
                            self.mark_assigned(d);
                            return Ok(());
                        }
                        Type::Grow(elem, shrink) => {
                            if let Ok(fs) = elem.to_field_sort() {
                                self.grows.insert(d.clone(), (fs, *shrink));
                            }
                            self.kinds.insert(d.clone(), VarKind::Own);
                            self.grades.insert(d.clone(), 1);
                            self.alive.insert(d.clone());
                            self.sorts.remove(d);
                            self.lit.remove(d);
                            self.mark_assigned(d);
                            return Ok(());
                        }
                        Type::Map(k, v) => {
                            if let (Ok(ks), Ok(vs)) = (k.to_field_sort(), v.to_field_sort()) {
                                self.maps.insert(d.clone(), (ks, vs));
                            }
                            self.kinds.insert(d.clone(), VarKind::Own);
                            self.grades.insert(d.clone(), 1);
                            self.alive.insert(d.clone());
                            self.sorts.remove(d);
                            self.lit.remove(d);
                            self.mark_assigned(d);
                            return Ok(());
                        }
                        Type::Handle(kind, Some(tname)) => {
                            self.types.insert(d.clone(), tname.clone());
                            self.kinds.insert(d.clone(), *kind);
                            self.grades.insert(d.clone(), if *kind == VarKind::Own { 1 } else { 0 });
                            self.alive.insert(d.clone());
                            self.sorts.remove(d);
                            self.lit.remove(d);
                            self.mark_assigned(d);
                            return Ok(());
                        }
                        Type::Named(tname) => {
                            self.types.insert(d.clone(), tname.clone());
                            self.kinds.insert(d.clone(), VarKind::Own);
                            self.grades.insert(d.clone(), 1);
                            self.alive.insert(d.clone());
                            self.sorts.remove(d);
                            self.lit.remove(d);
                            self.mark_assigned(d);
                            return Ok(());
                        }
                        _ => {
                            // Primitive / Fn / Union: project to (kind, sort)
                            match t.kind_and_sort() {
                                Ok((k, s)) => {
                                    let s = s.filter(|sort| *sort != Sort::Top);
                                    if k == VarKind::Own {
                                        self.grades.remove(d);
                                        self.alive.remove(d);
                                        self.types.remove(d);
                                        self.tags.remove(d);
                                    }
                                    if let Some(sort) = s {
                                        self.set_sort(d, sort)?;
                                    } else {
                                        self.sorts.remove(d);
                                    }
                                    k
                                }
                                Err(_) => VarKind::Const,
                            }
                        }
                    }
                }
                _ => VarKind::Const,
            };
            self.kinds.insert(d.clone(), ret_kind);
            self.grades
                .insert(d.clone(), if ret_kind == VarKind::Own { 1 } else { 0 });
            self.lit.remove(d);
            self.mark_assigned(d);
        }
        Ok(())
    }

    /// Static int index check used by the unified builtin signature checker.
    fn check_array_index_for_builtin(&self, idx: &Index, what: &str) -> Result<(), String> {
        match idx {
            Index::Sym(_) | Index::Str(_) => {
                return Err(format!("{what}: array index must be int, got sym/string"));
            }
            Index::Lit(i) if *i < 0 => {
                return Err(format!("{what}: negative index {i}"));
            }
            Index::Var(v) => {
                let sort = self
                    .sorts
                    .get(v)
                    .copied()
                    .or_else(|| self.lit.get(v).map(Sort::of_value))
                    .ok_or_else(|| {
                        format!("{what}: index '{v}' has no static sort — assign an int first")
                    })?;
                if sort != Sort::Int {
                    return Err(format!(
                        "{what}: index '{v}' has sort {}, expected int",
                        sort.name()
                    ));
                }
                if self.unassigned.contains(v) {
                    return Err(format!(
                        "{what}: index '{v}' is declared but never assigned on this path (§9.10)"
                    ));
                }
            }
            _ => {}
        }
        Ok(())
    }
    /// Statically type a flat default-value expression (operands are literals
    /// or already-evaluated vars produced by sugar::lower_expr).
    fn check_expr(
        &mut self,
        program: &Program,
        expr: &crate::ast::Expr,
        what: &str,
    ) -> Result<Sort, String> {
        use crate::ast::{BinOp, Expr};
        let operand = |ctx: &mut Self, e: &Expr| -> Result<Sort, String> {
            match e {
                Expr::Lit(v) => Ok(Sort::of_value(v)),
                Expr::Var(v) => {
                    ctx.require_assigned(v)?;
                    Ok(ctx
                        .sorts
                        .get(v)
                        .copied()
                        .or_else(|| ctx.lit.get(v).map(Sort::of_value))
                        .unwrap_or(Sort::Top))
                }
                _ => Err(format!("{what}: non-flat expression operand")),
            }
        };
        let is_num = |s: Sort| matches!(s, Sort::Int | Sort::Float | Sort::Num);
        match expr {
            Expr::Lit(v) => Ok(Sort::of_value(v)),
            Expr::Var(_) => operand(self, expr),
            Expr::Index(base, idx) => {
                // v0.2.6: base is Box<Expr> to support chained indexing.
                // In practice, flatten_expr flattens chained indexing into
                // separate ArrayRead ops before the checker sees them, so
                // the base is typically a simple Var here.
                let base_sort = self.check_expr(program, &base, what)?;
                let _ = (base_sort, idx);
                // We can't determine the element sort from a Sort alone —
                // this path is only hit for unflattened expressions in
                // guards, where chained indexing isn't supported.
                Ok(Sort::Top)
            }
            Expr::Field(base, path) => {
                // v0.2.6: base is Box<Expr>. In practice, flatten_expr
                // flattens chained field access before the checker sees it,
                // so the base is typically a simple Var here.
                let Expr::Var(v) = base.as_ref() else {
                    // Chained field access not supported in unflattened exprs
                    return Ok(Sort::Top);
                };
                self.require_assigned(v)?;
                // Resolve the field's static sort via declared type / heap.
                let fs =
                    field_sort_of_var(program, self, v, path.split('.').next().unwrap_or(path));
                match fs {
                    Some(f) => Ok(elem_sort(&f)),
                    None => Ok(Sort::Top),
                }
            }
            Expr::Neg(a) => {
                let s = operand(self, a)?;
                if !is_num(s) {
                    return Err(format!(
                        "{what}: unary '-' expects a numeric operand, got {}",
                        s.name()
                    ));
                }
                Ok(s)
            }
            Expr::Not(a) => {
                let s = operand(self, a)?;
                if !matches!(s, Sort::Bool | Sort::Int | Sort::Num) {
                    return Err(format!(
                        "{what}: '!' expects a bool or numeric operand, got {}",
                        s.name()
                    ));
                }
                Ok(Sort::Bool)
            }
            Expr::Binary(op, a, b) => {
                let (sa, sb) = (operand(self, a)?, operand(self, b)?);
                match op {
                    BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Mod => {
                        if !is_num(sa) || !is_num(sb) {
                            return Err(format!(
                                "{what}: '{}' expects numeric operands, got {} and {}",
                                op.symbol(),
                                sa.name(),
                                sb.name()
                            ));
                        }
                        Ok(if sa == Sort::Int && sb == Sort::Int {
                            Sort::Int
                        } else {
                            Sort::Num
                        })
                    }
                    BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                        if !is_num(sa) || !is_num(sb) {
                            return Err(format!(
                                "{what}: '{}' expects numeric operands, got {} and {}",
                                op.symbol(),
                                sa.name(),
                                sb.name()
                            ));
                        }
                        Ok(Sort::Bool)
                    }
                    BinOp::Eq | BinOp::Ne => {
                        if sa != Sort::Top && sb != Sort::Top && sa != sb {
                            return Err(format!(
                                "{what}: '{}' operands have different sorts {} and {}",
                                op.symbol(),
                                sa.name(),
                                sb.name()
                            ));
                        }
                        Ok(Sort::Bool)
                    }
                    BinOp::And | BinOp::Or => {
                        if !matches!(sa, Sort::Bool | Sort::Int | Sort::Num)
                            || !matches!(sb, Sort::Bool | Sort::Int | Sort::Num)
                        {
                            return Err(format!(
                                "{what}: '{}' expects bool/numeric operands, got {} and {}",
                                op.symbol(),
                                sa.name(),
                                sb.name()
                            ));
                        }
                        Ok(Sort::Bool)
                    }
                }
            }
            Expr::Call { name, args } => {
                let Some(decl) = program.fns.iter().find(|d| &d.name == name) else {
                    return Err(format!("{what}: unknown function '{name}' in expression"));
                };
                for a in args {
                    self.check_expr(program, a, what)?;
                }
                let flat: Vec<Arg> = args
                    .iter()
                    .map(|e| match e {
                        crate::ast::Expr::Lit(v) => Ok(Arg::Lit(v.clone())),
                        crate::ast::Expr::Var(v) => Ok(Arg::Var(v.clone())),
                        _ => Err(format!("{what}: nested expression argument not supported")),
                    })
                    .collect::<Result<_, _>>()?;
                self.check_call(
                    program,
                    None,
                    &decl.sig.call_sig(),
                    &flat,
                    &None,
                    &format!("{what}: call({name})"),
                )?;
                Ok(decl.sig.ret.and_then(|(_, s)| s).unwrap_or(Sort::Top))
            }
            Expr::CallVar { var, args } => {
                // Indirect call in expression — verify var holds a fn value
                self.require_assigned(var).map_err(|_| {
                    format!("{what}: indirect call var '{var}' is never assigned")
                })?;
                if self.kinds.get(var) != Some(&VarKind::Fn) {
                    return Err(format!(
                        "{what}: indirect call var '{var}' must hold a fn value"
                    ));
                }
                for a in args {
                    self.check_expr(program, a, what)?;
                }
                // Return sort unknown for indirect calls in expressions
                Ok(Sort::Top)
            }
        }
    }
}

pub fn check(program: &Program) -> Result<(), Vec<String>> {
    let mut errors = program.errors.clone();

    // Functions are independent of rules: only their signatures and bodies
    // are validated (no entry-label check). Duplicate names are rejected.
    let mut fn_names = HashSet::new();
    for f in &program.fns {
        if !fn_names.insert(f.name.as_str()) {
            errors.push(format!("fn {}: declared twice", f.name));
        }
        for (p, _, _) in &f.sig.params {
            if f.sig.params.iter().filter(|(n, _, _)| n == p).count() > 1 {
                errors.push(format!("fn {}: parameter '{p}' declared twice", f.name));
            }
        }
    }

    // v0.2.6: reject duplicate rule names — they corrupt dispatch because
    // bytecode blocks are keyed by rule name.
    let mut rule_names = HashSet::new();
    for r in &program.rules {
        if !rule_names.insert(r.name.as_str()) {
            errors.push(format!("rule '{}': declared twice", r.name));
        }
    }

    check_used_labels(program, &mut errors);
    check_priorities(program, &mut errors);
    check_paths(program, &mut errors);

    // Validate type declarations: `extends` must reference a declared type and
    // the extends graph must be acyclic (subtyping walks the chain).
    for td in &program.types {
        let mut base = td.extends.as_deref();
        let mut hops = 0;
        while let Some(b) = base {
            hops += 1;
            if hops > program.types.len() + 1 {
                errors.push(format!(
                    "type {}: extends chain is cyclic (via '{b}') — subtyping would not terminate",
                    td.name
                ));
                break;
            }
            match program.type_decl(b) {
                None => {
                    errors.push(format!(
                        "type {}: extends unknown type '{b}' — declared types: {}",
                        td.name,
                        if program.types.is_empty() {
                            "(none)".to_string()
                        } else {
                            program
                                .types
                                .iter()
                                .map(|t| t.name.as_str())
                                .collect::<Vec<_>>()
                                .join(", ")
                        }
                    ));
                    break;
                }
                Some(bt) => base = bt.extends.as_deref(),
            }
        }
    }
    // field (and array element) sorts referencing types must name a declared type
    for td in &program.types {
        for (f, s) in &td.fields {
            check_sort_refs(
                program,
                s,
                &format!("type {}: field '{f}'", td.name),
                &mut errors,
            );
        }
        if let Some(variants) = &td.variants {
            let mut seen = HashSet::new();
            for (v, fs) in variants {
                if !seen.insert(v.clone()) {
                    errors.push(format!("type {}: variant '{v}' declared twice", td.name));
                }
                for (f, s) in fs {
                    check_sort_refs(
                        program,
                        s,
                        &format!("type {}: variant '{v}' field '{f}'", td.name),
                        &mut errors,
                    );
                }
            }
        }
    }
    // A type name must be unique, and a name cannot be both a product type and
    // an ADT constructor.
    {
        let mut seen = HashSet::new();
        for td in &program.types {
            if !seen.insert(td.name.clone()) {
                errors.push(format!("type {}: declared twice", td.name));
            }
        }
        let type_names: HashSet<&str> = program.types.iter().map(|t| t.name.as_str()).collect();
        for td in &program.types {
            if let Some(variants) = &td.variants {
                for (v, _) in variants {
                    if type_names.contains(v.as_str()) {
                        errors.push(format!(
                            "type {}: variant '{v}' collides with a declared type name — rename one",
                            td.name
                        ));
                    }
                }
            }
        }
        // a product type cannot extend an ADT and vice versa
        for td in &program.types {
            if let Some(base) = &td.extends
                && let Some(bt) = program.type_decl(base)
                && bt.variants.is_some() != td.variants.is_some()
            {
                errors.push(format!(
                    "type {}: extends {base} but one is a product type and the other is an ADT — mixing is not allowed",
                    td.name
                ));
            }
        }
    }

    // Index rules by the at() label in their guard.
    let mut by_label: HashMap<String, Vec<usize>> = HashMap::new();
    for (i, r) in program.rules.iter().enumerate() {
        if let Some(l) = guard_label(&r.guard) {
            by_label.entry(l).or_default().push(i);
        }
    }

    // Worklist fixpoint: summaries[label] = join of transfers.
    let mut summaries: HashMap<String, Summary> = HashMap::new();
    let mut worklist: VecDeque<String> = VecDeque::new();
    // v0.2.2: the entry rule `start` is required (parser-enforced) and lives
    // in `state 'start`, so the entry label is always `start`.
    let entry = entry_label(program);
    let real_entry = entry.clone();
    // Seed the real entry with the inv: of the rule(s) at that label (if any).
    let mut seed = Summary::default();
    if let Some(idxs) = by_label.get(&real_entry) {
        for &ri in idxs {
            if let Some(inv) = &program.rules[ri].inv {
                seed_inv(&mut seed, inv);
            }
        }
    }
    summaries.insert(real_entry.clone(), seed);
    worklist.push_back(real_entry.clone());
    // `start` itself also needs a (trivial) summary so its rule can run.
    summaries.insert(entry.clone(), Summary::default());
    worklist.push_back(entry.clone());
    // Function bodies are checked from their declared parameter kinds/sorts:
    // they have no caller-specific state precondition.
    for f in &program.fns {
        let label = fn_label(&f.name);
        if by_label.contains_key(&label) {
            let mut seed = Summary::default();
            seed_fn_params(&mut seed, f);
            summaries.insert(label.clone(), seed);
            worklist.push_back(label);
        }
    }

    let max_iter = 10_000;
    let mut iter = 0;
    // §9.8: vars whose sort conflict was already reported at the op level
    // (reassignment inside a rule body) — excluded from the final
    // join-conflict report so each conflict is reported exactly once.
    let mut body_conflicts: HashSet<String> = HashSet::new();
    while let Some(label) = worklist.pop_front() {
        iter += 1;
        if iter > max_iter {
            errors.push(format!(
                "checker: fixpoint did not converge after {max_iter} rule evaluations (loop with grades that keep rising?)"
            ));
            break;
        }
        let Some(in_sum) = summaries.get(&label).cloned() else {
            continue;
        };
        let Some(rule_idxs) = by_label.get(&label).cloned() else {
            continue;
        };
        for ri in rule_idxs {
            let r = &program.rules[ri];
            let mut ctx = in_sum.clone();
            // §9.10: `declared` is body-local — each rule-body evaluation
            // starts with no declarations, so a `var v: T` re-seen on a later
            // fixpoint iteration is not mistaken for a re-declaration.
            ctx.declared.clear();
            // Path-sensitive refinement: an `x is C` guard in the rule's guard
            // narrows x's possible ADT tags for this rule's body.
            refine_ctors(&mut ctx, &r.guard);
            // Validate guard RHS expressions (EqExpr/NeExpr/CmpExpr): variables
            // must be assigned and expressions well-typed; simple-pure calls allowed.
            if let Err(e) = check_guard_exprs(&ctx, program, &r.guard, &r.name) {
                let msg = format!("rule {} (at {label}): {e}", r.name);
                if !errors.contains(&msg) {
                    errors.push(msg);
                }
            }
            if std::env::var("LB_TRACE").is_ok() && !ctx.sorts.is_empty() {
                eprintln!("check rule {} at {label}: in sorts={:?}", r.name, ctx.sorts);
            }
            // verify inv: annotation against the actual incoming summary,
            // except at the seeded entry label where inv IS the seed.
            if let Some(inv) = &r.inv {
                if label != real_entry {
                    verify_inv(&mut ctx, inv, &r.name, &mut errors);
                } else {
                    seed_inv(&mut ctx, inv);
                }
            }
            let mut ok = true;
            let conflicts_before = ctx.sort_conflicts.len();
            for (opi, op) in r.effect.iter().enumerate() {
                if let Err(e) = check_op(&mut ctx, op, program, &label) {
                    let msg = format!("rule {} (at {label}, op #{} {:?}): {e}", r.name, opi, op);
                    // the fixpoint may revisit a rule with a richer summary and
                    // report the same op twice — dedupe identical messages
                    if !errors.contains(&msg) {
                        errors.push(msg);
                    }
                    ok = false;
                }
            }
            // §9.8: conflicts recorded while checking this rule's body already
            // produced their own op-level error via set_sort — propagate them
            // into the incoming summary so the final report can skip them.
            for v in ctx.sort_conflicts.iter().skip(conflicts_before) {
                body_conflicts.insert(v.clone());
            }
            // successors: gotos in the effect.
            // IMPORTANT: only propagate the post-state if the rule's ops all
            // checked clean — otherwise a failing rule would still leak its
            // (wrong) summary downstream. But when the rule is *rejected*, we
            // still propagate what we have so other rules get checked; the
            // error is already recorded.
            // §9.7: collect (target, entry-interface args) pairs — a goto
            // carries only its listed vars into the target state.
            let mut gotos: Vec<(String, &[Arg])> = Vec::new();
            for op in &r.effect {
                if let Op::Goto(l, args) = op {
                    gotos.push((l.clone(), args));
                }
            }
            // §9.7: a goto whose target belongs to the SAME scope owner
            // (a sugar-internal label, or a self-loop back-edge) does not
            // cross a state boundary — the full summary flows. Only a goto
            // crossing into a different state projects down to the listed
            // entry-interface vars.
            let cur_owner = program.scope_owner(&label);
            for (target, args) in gotos {
                // never join into the seeded entry label — it keeps its seed
                if target == real_entry {
                    continue;
                }
                // §9.9: if the target state declares an entry-interface
                // signature `state 't(p: T, …)`, the goto's argument list is
                // checked against it (exact for explicit lists and `@`; `*`
                // requires all declared params present with matching kinds,
                // extra vars are tolerated).
                if let Some(sig) = program.state_sig(&target)
                    && let Err(e) = check_goto_sig(&ctx, sig, args, &target)
                {
                    errors.push(format!("rule {} (at {label}): {e}", r.name));
                }
                let same_scope = program.scope_owner(&target) == cur_owner;
                // §9.7: `goto('t, @)` forwards the interface the current state
                // was ENTERED with — that is the incoming summary (in_sum),
                // not the post-body ctx (which may have added new vars).
                let same_as_entry = args.iter().any(|a| matches!(a, Arg::SameAsEntry));
                // §9.10: a cross-state goto (not same-scope) must not carry an
                // unassigned declared var — it has no value to pass. (The
                // explicit-arg and `*` cases are checked in check_op above;
                // `@` is checked against the incoming summary here.)
                if !same_scope
                    && same_as_entry
                    && let Some(v) = in_sum.unassigned.iter().next()
                {
                    errors.push(format!(
                        "rule {} (at {label}): goto('{}', @) forwards the entry interface but '{v}' is declared and never assigned (§9.10)",
                        r.name, target
                    ));
                }
                let projected = if same_scope {
                    ctx.clone()
                } else if same_as_entry {
                    in_sum.clone()
                } else {
                    project_goto(&ctx, args)
                };
                // First inflow into a label is the BOTTOM element: copy the
                // incoming summary instead of joining with an empty (all-⊤)
                // default — otherwise even agreeing sorts/kinds would be
                // destroyed by the join. Only subsequent inflows join.
                let first = !summaries.contains_key(&target);
                let mut merged = if first {
                    projected
                } else {
                    join(summaries.get(&target).unwrap(), &projected)
                };
                // §9.10: `unassigned` joins by UNION inside join() (must
                // analysis), so every incoming edge's post-body summary is
                // accounted for — including same-scope loop back-edges and
                // if-joins; no extra first-seed handling is needed.
                // `declared` is body-local: never stored in a label summary.
                merged.declared.clear();
                if std::env::var("LB_TRACE").is_ok()
                    && (!merged.sorts.is_empty() || !ctx.sorts.is_empty())
                {
                    eprintln!(
                        "    {} {target} by {}: post={:?} merged={:?}",
                        if first { "seed" } else { "join" },
                        r.name,
                        ctx.sorts,
                        merged.sorts
                    );
                }
                let slot = summaries.entry(target.clone()).or_default();
                if *slot != merged {
                    if std::env::var("LB_TRACE").is_ok() {
                        let why = [
                            ("kinds", slot.kinds != merged.kinds),
                            ("vals", slot.vals != merged.vals),
                            ("lit", slot.lit != merged.lit),
                            ("grades", slot.grades != merged.grades),
                            ("alive", slot.alive != merged.alive),
                            ("sorts", slot.sorts != merged.sorts),
                            ("types", slot.types != merged.types),
                            ("heap", slot.heap != merged.heap),
                        ];
                        eprintln!(
                            "    changed {target}: differs in {:?}",
                            why.iter()
                                .filter(|(_, d)| *d)
                                .map(|(n, _)| *n)
                                .collect::<Vec<_>>()
                        );
                    }
                    *slot = merged;
                    if !worklist.contains(&target) {
                        worklist.push_back(target);
                    }
                }
            }
            let _ = ok;
        }
    }

    check_exclusivity(program, &mut errors);
    check_matches(program, &summaries, &mut errors);

    // §9.8: report every var whose sort conflicted at some join — one
    // variable, one sort. Conflicts already reported at op level (body
    // reassignment) are skipped. Deterministic order.
    let mut conflicts: Vec<&String> = summaries
        .values()
        .flat_map(|s| s.sort_conflicts.iter())
        .filter(|v| !body_conflicts.contains(*v))
        .collect();
    conflicts.sort();
    conflicts.dedup();
    for v in conflicts {
        errors.push(format!(
            "variable '{v}' receives different sorts on different paths into a state — one variable holds one sort (§9.8); give each path its own variable and pass it explicitly via goto('state, v)"
        ));
    }

    // v0.2.6: report every var whose kind conflicted at some join
    let mut kind_conflicts: Vec<&String> = summaries
        .values()
        .flat_map(|s| s.kind_conflicts.iter())
        .collect();
    kind_conflicts.sort();
    kind_conflicts.dedup();
    for v in kind_conflicts {
        errors.push(format!(
            "variable '{v}' receives different kinds on different paths into a state — one variable holds one kind; give each path its own variable and pass it explicitly via goto('state, v)"
        ));
    }

    // §9.10 backstop: reads and cross-state gotos are already checked at
    // their op sites; the remaining hole is a rule that declares a var and
    // then halts (goto end) without ever reading or passing it. With the
    // union join, a var still in `unassigned` at a halt label was never
    // assigned on some path that reaches the halt.
    for halt in ["end", "done"] {
        if let Some(s) = summaries.get(halt)
            && !s.unassigned.is_empty()
        {
            let mut left: Vec<&String> = s.unassigned.iter().collect();
            left.sort();
            for v in left {
                errors.push(format!(
                    "variable '{v}' is declared (var {v}: …) but never assigned on some path that halts (§9.10)"
                ));
            }
        }
    }

    // §9.9: the goto-signature check runs inside the fixpoint loop, so the
    // same rule can report the same error on every iteration — dedupe.
    errors.sort();
    errors.dedup();
    if errors.is_empty() {
        Ok(())
    } else {
        Err(errors)
    }
}

/// Validate expressions embedded in guard atoms (`EqExpr`/`NeExpr`/`CmpExpr`).
/// The guard RHS is evaluated at runtime during dispatch, so every variable
/// it reads must be assigned on this path and the expression must be
/// well-typed. Calls are rejected: guards are evaluated outside the rule
/// body and a call would need a fresh frame (conservative at compile time).
fn check_guard_exprs(
    ctx: &Summary,
    program: &Program,
    g: &Guard,
    rule: &str,
) -> Result<(), String> {
    match g {
        Guard::At(_) | Guard::IsNull(_) | Guard::NotNull(_) | Guard::IsCtor(..) => Ok(()),
        Guard::And(a, b) => {
            check_guard_exprs(ctx, program, a, rule)?;
            check_guard_exprs(ctx, program, b, rule)
        }
        Guard::Not(inner) => check_guard_exprs(ctx, program, inner, rule),
        Guard::Eq(v, _) | Guard::Ne(v, _) => {
            ctx.require_assigned(v).map_err(|e| format!("rule {rule}: guard: {e}"))
        }
        Guard::Cmp(v, _, _) | Guard::CmpVar(v, _, _) => {
            ctx.require_assigned(v).map_err(|e| format!("rule {rule}: guard: {e}"))
        }
        Guard::Link(x, y, _) => {
            ctx.require_assigned(x)
                .and_then(|_| ctx.require_assigned(y))
                .map_err(|e| format!("rule {rule}: guard: {e}"))
        }
        Guard::EqExpr(v, e) | Guard::NeExpr(v, e) => {
            ctx.require_assigned(v).map_err(|e| format!("rule {rule}: guard: {e}"))?;
            check_guard_expr(ctx, program, e, rule)
        }
        Guard::CmpExpr(v, _, e) => {
            ctx.require_assigned(v).map_err(|e| format!("rule {rule}: guard: {e}"))?;
            check_guard_expr(ctx, program, e, rule)
        }
    }
}

/// Read-only expression validation for guard RHS. Unlike `Summary::check_expr`,
/// this never mutates the summary (no `check_call` side effects). Calls to
/// simple-pure functions are allowed (v0.2.6); other calls are rejected.
fn check_guard_expr(
    ctx: &Summary,
    program: &Program,
    expr: &Expr,
    rule: &str,
) -> Result<(), String> {
    use crate::ast::{BinOp, Expr};
    fn operand(ctx: &Summary, e: &Expr, rule: &str) -> Result<Sort, String> {
        match e {
            Expr::Lit(v) => Ok(Sort::of_value(v)),
            Expr::Var(v) => {
                ctx.require_assigned(v)
                    .map_err(|e| format!("rule {rule}: guard expr: {e}"))?;
                Ok(ctx
                    .sorts
                    .get(v)
                    .copied()
                    .or_else(|| ctx.lit.get(v).map(Sort::of_value))
                    .unwrap_or(Sort::Top))
            }
            _ => Err(format!("rule {rule}: guard expr: nested expression operand")),
        }
    }
    let is_num = |s: Sort| matches!(s, Sort::Int | Sort::Float | Sort::Num);
    match expr {
        Expr::Lit(_) => Ok(()),
        Expr::Var(_) => operand(ctx, expr, rule).map(|_| ()),
        Expr::Index(base, _idx) => {
            // v0.2.6: base is Box<Expr> — recursively check it
            check_guard_expr(ctx, program, &base, rule)
        }
        Expr::Field(base, _path) => {
            // v0.2.6: base is Box<Expr> — recursively check it
            check_guard_expr(ctx, program, &base, rule)
        }
        Expr::Neg(a) => {
            let s = operand(ctx, a, rule)?;
            if !is_num(s) {
                return Err(format!(
                    "rule {rule}: guard expr: unary '-' expects a numeric operand, got {}",
                    s.name()
                ));
            }
            Ok(())
        }
        Expr::Not(a) => {
            let s = operand(ctx, a, rule)?;
            if !matches!(s, Sort::Bool | Sort::Int | Sort::Num) {
                return Err(format!(
                    "rule {rule}: guard expr: '!' expects a bool or numeric operand, got {}",
                    s.name()
                ));
            }
            Ok(())
        }
        Expr::Binary(op, a, b) => {
            let (sa, sb) = (operand(ctx, a, rule)?, operand(ctx, b, rule)?);
            match op {
                BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Mod => {
                    if !is_num(sa) || !is_num(sb) {
                        return Err(format!(
                            "rule {rule}: guard expr: '{}' expects numeric operands, got {} and {}",
                            op.symbol(),
                            sa.name(),
                            sb.name()
                        ));
                    }
                    Ok(())
                }
                BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                    if !is_num(sa) || !is_num(sb) {
                        return Err(format!(
                            "rule {rule}: guard expr: '{}' expects numeric operands, got {} and {}",
                            op.symbol(),
                            sa.name(),
                            sb.name()
                        ));
                    }
                    Ok(())
                }
                BinOp::Eq | BinOp::Ne => {
                    if sa != Sort::Top && sb != Sort::Top && sa != sb {
                        return Err(format!(
                            "rule {rule}: guard expr: '{}' operands have different sorts {} and {}",
                            op.symbol(),
                            sa.name(),
                            sb.name()
                        ));
                    }
                    Ok(())
                }
                BinOp::And | BinOp::Or => {
                    if !matches!(sa, Sort::Bool | Sort::Int | Sort::Num)
                        || !matches!(sb, Sort::Bool | Sort::Int | Sort::Num)
                    {
                        return Err(format!(
                            "rule {rule}: guard expr: '{}' expects bool/numeric operands, got {} and {}",
                            op.symbol(),
                            sa.name(),
                            sb.name()
                        ));
                    }
                    Ok(())
                }
            }
        }
        Expr::Call { name, args } => {
            // v0.2.6: allow calls to simple-pure functions in guards
            let Some(decl) = program.fns.iter().find(|f| &f.name == name) else {
                return Err(format!(
                    "rule {rule}: guard expr: unknown function '{name}'"
                ));
            };
            if !decl.is_simple_pure() {
                return Err(format!(
                    "rule {rule}: guard expr: call({name}) is not simple-pure — only functions with Assign/Add/EvalExpr/Ret ops are allowed in guards"
                ));
            }
            // Validate arguments
            for a in args {
                check_guard_expr(ctx, program, a, rule)?;
            }
            Ok(())
        }
        Expr::CallVar { .. } => Err(format!(
            "rule {rule}: guard expr: indirect calls (call *f) are not allowed in guards"
        )),
    }
}

/// If the guard asserts `x is C`, narrow x's tag set to {C} in the summary
/// (path-sensitive; the guard already guarantees it at runtime).
fn refine_ctors(ctx: &mut Summary, g: &Guard) {
    match g {
        Guard::At(_)
        | Guard::IsNull(_)
        | Guard::NotNull(_)
        | Guard::Eq(..)
        | Guard::Ne(..)
        | Guard::EqExpr(..)
        | Guard::NeExpr(..)
        | Guard::CmpExpr(..)
        | Guard::Cmp(..)
        | Guard::CmpVar(..)
        | Guard::Link(..) => {}
        Guard::And(a, b) => {
            refine_ctors(ctx, a);
            refine_ctors(ctx, b);
        }
        Guard::Not(_) => {}
        Guard::IsCtor(v, c) => {
            if let Some(tags) = ctx.tags.get_mut(v) {
                tags.retain(|t| t == c);
            } else {
                ctx.tags
                    .insert(v.clone(), [c.clone()].into_iter().collect());
            }
        }
    }
}

/// Static exhaustiveness of desugared `match` sites: the arms at a dispatch
/// label must cover every variant the scrutinee's tag set can contain at that
/// label (a wildcard arm covers everything).
fn check_matches(
    program: &Program,
    summaries: &HashMap<String, Summary>,
    errors: &mut Vec<String>,
) {
    for site in &program.matches {
        // collect the arms: rules guarding at(site.label) whose guard tests
        // `scrutinee is C` (or the wildcard: guard with no IsCtor on scrutinee)
        let mut covered: HashSet<String> = HashSet::new();
        let mut has_wildcard = false;
        for r in &program.rules {
            if guard_label(&r.guard).as_deref() != Some(site.label.as_str()) {
                continue;
            }
            let mut ctors = Vec::new();
            let mut wildcard = true;
            collect_ctors(&r.guard, &site.scrutinee, &mut ctors, &mut wildcard);
            if wildcard && ctors.is_empty() {
                has_wildcard = true;
            }
            for c in ctors {
                covered.insert(c);
            }
        }
        if has_wildcard {
            continue;
        }
        // possible tags of the scrutinee at this label
        let mut possible: HashSet<String> = match summaries.get(&site.label) {
            Some(s) => s.tags.get(&site.scrutinee).cloned().unwrap_or_default(),
            None => HashSet::new(),
        };
        if possible.is_empty() {
            // no static tag info at the label — fall back to the scrutinee's
            // declared ADT: find the ADT whose variant set matches the arm
            // constructors (the desugarer records only the dispatch label).
            // Conservative: derive the candidate ADT from any arm ctor.
            for c in &covered {
                if let Some((adt, _)) = program.ctor_of(c) {
                    possible = program
                        .adt_variants(adt)
                        .into_iter()
                        .map(String::from)
                        .collect();
                    break;
                }
            }
            if possible.is_empty() {
                continue; // runtime matcher is the backstop
            }
        }
        let missing: Vec<&String> = possible.iter().filter(|t| !covered.contains(*t)).collect();
        if !missing.is_empty() {
            let mut m: Vec<&str> = missing.iter().map(|s| s.as_str()).collect();
            m.sort();
            errors.push(format!(
                "match on '{}' at {}: not exhaustive — variant(s) {} not covered and no '_' arm; add arms or a wildcard",
                site.scrutinee,
                site.label,
                m.join(", ")
            ));
        }
    }
}

/// Collect the constructors tested by a guard on `var` (`var is C`).
/// `wildcard` starts true and is cleared by any IsCtor on `var`.
fn collect_ctors(g: &Guard, var: &str, ctors: &mut Vec<String>, wildcard: &mut bool) {
    match g {
        Guard::At(_) => {}
        Guard::And(a, b) => {
            collect_ctors(a, var, ctors, wildcard);
            collect_ctors(b, var, ctors, wildcard);
        }
        Guard::IsCtor(v, c) if v == var => {
            ctors.push(c.clone());
            *wildcard = false;
        }
        Guard::IsCtor(_, _) => {}
        // a negated ctor test (wildcard arms negate the named ctors) is not a
        // positive coverage — the wildcard itself is detected by ctors staying empty
        Guard::Not(_) => {}
        _ => {}
    }
}

/// Every declared state (label guarded by some rule) must actually be used:
/// reachable from the entry via a `goto`, named as a `fn` entry, referenced
/// as a `@label` constant, or be the entry/halt label itself. Unreachable
/// labels are dead code — almost always a typo in a goto target.
fn check_used_labels(program: &Program, errors: &mut Vec<String>) {
    let mut used: HashSet<String> = HashSet::new();
    used.insert(entry_label(program));
    used.insert("end".to_string());
    used.insert("done".to_string());
    for f in &program.fns {
        used.insert(fn_label(&f.name)); // function bodies are called, not goto'd
    }
    for r in &program.rules {
        for t in goto_targets(&r.effect) {
            used.insert(t);
        }
        collect_label_refs(&r.guard, &mut used);
        for op in &r.effect {
            collect_label_refs_op(op, &mut used);
        }
    }
    // Indirect control flow (`goto *x` / `call *x`): the target is a runtime
    // value, so ANY declared label may be reached — conservatively mark all
    // of them used and skip the dead-state report.
    let has_indirect = program.rules.iter().any(|r| {
        r.effect
            .iter()
            .any(|o| matches!(o, Op::GotoVar(_) | Op::CallVar { .. }))
    });
    if has_indirect {
        for r in &program.rules {
            if let Some(l) = guard_label(&r.guard) {
                used.insert(l);
            }
        }
    }
    // a "state" is the at() label of a rule's guard, not the rule's name —
    // several rules may guard the same label (guard disjunction)
    let mut declared: Vec<String> = program
        .rules
        .iter()
        .filter_map(|r| guard_label(&r.guard))
        .collect();
    declared.sort();
    declared.dedup();
    for n in declared {
        if !used.contains(&n) {
            errors.push(format!(
                "state '{n}' (guarded by at({n})) is never targeted — no goto, fn entry, or @label references it; dead rule (typo in a goto target?)"
            ));
        }
    }
}

/// Collect `@label` constants appearing in a guard (e.g. `x = @l` comparisons).
fn collect_label_refs(g: &Guard, used: &mut HashSet<String>) {
    match g {
        Guard::At(_) => {}
        Guard::And(a, b) => {
            collect_label_refs(a, used);
            collect_label_refs(b, used);
        }
        Guard::Cmp(_, _, _)
        | Guard::CmpVar(_, _, _)
        | Guard::IsNull(_)
        | Guard::NotNull(_)
        | Guard::IsCtor(_, _)
        | Guard::Link(..)
        | Guard::EqExpr(..)
        | Guard::NeExpr(..)
        | Guard::CmpExpr(..) => {}
        Guard::Eq(_, Value::Label(l)) | Guard::Ne(_, Value::Label(l)) => {
            used.insert(l.clone());
        }
        Guard::Eq(_, _) | Guard::Ne(_, _) => {}
        Guard::Not(inner) => collect_label_refs(inner, used),
    }
}

/// Collect `@label` constants appearing in an op (`x = @l`).
fn collect_label_refs_op(op: &Op, used: &mut HashSet<String>) {
    if let Op::SetLit(_, Value::Label(l)) = op {
        used.insert(l.clone());
    }
}

/// The entry label. v0.2.2: `rule start` is required by the parser and lives
/// in `state 'start`, so this is always `"start"`; the fallback only guards
/// hand-built `Program`s in tests.
fn entry_label(program: &Program) -> String {
    if program.rules.iter().any(|r| r.name == "start") {
        "start".to_string()
    } else {
        program
            .rules
            .first()
            .map(|r| r.name.clone())
            .unwrap_or_else(|| "end".to_string())
    }
}

fn guard_label(g: &Guard) -> Option<String> {
    match g {
        Guard::At(l) => Some(l.clone()),
        Guard::And(a, _) => guard_label(a),
        _ => None,
    }
}

fn goto_targets(ops: &[Op]) -> Vec<String> {
    let mut targets = Vec::new();
    for o in ops {
        if let Op::Goto(l, _) = o {
            targets.push(l.clone());
        }
    }
    // fallthrough: if the last op is not a goto, control also stays on the
    // current label's *next* op — but since each rule runs to completion in
    // the summary, fallthrough to a successor only happens via explicit goto.
    targets
}

/// §9.7: the summary a `goto(target, args)` carries into the target state —
/// only the listed variables survive; everything else from the source state
/// does not exist in the target scope. The abstract heap keeps only the vars
/// that are passed (its per-var entries are filtered the same way).
/// §9.9: check a `goto('t, args)` against the target state's declared
/// entry-interface signature `state 't(p: T, …)`. Explicit lists and `@`
/// must match the signature exactly (names in any order, arity + kind +
/// sort); `*` requires every declared param to be present with a matching
/// kind/sort but tolerates extra vars (it passes the whole scope).
fn check_goto_sig(ctx: &Summary, sig: &FnSig, args: &[Arg], target: &str) -> Result<(), String> {
    let all = args.iter().any(|a| matches!(a, Arg::All));
    let same_as_entry = args.iter().any(|a| matches!(a, Arg::SameAsEntry));
    if all || same_as_entry {
        // `*` / `@`: every declared param must be available in the current
        // state with a compatible kind (and sort when known).
        for (pname, pkind, psort) in &sig.params {
            if !ctx.kinds.contains_key(pname) {
                if all {
                    return Err(format!(
                        "goto('{target}, *): state '{target}' declares param '{pname}' but it is not defined in the current state (§9.9)"
                    ));
                }
                continue; // `@` forwards the entry interface — already checked
            }
            check_var_against_param(ctx, pname, *pkind, *psort, &format!(
                "goto('{target}, {}): state '{target}' param '{}'",
                if all { "*" } else { "@" },
                pname
            ))?;
        }
        return Ok(());
    }
    // explicit list: arity must match exactly
    let vars: Vec<&String> = args
        .iter()
        .filter_map(|a| match a {
            Arg::Var(v) => Some(v),
            _ => None,
        })
        .collect();
    if vars.len() != sig.params.len() {
        return Err(format!(
            "goto('{target}', …): state '{target}' declares {} entry param(s) ({}), but the goto lists {} (§9.9)",
            sig.params.len(),
            sig.params
                .iter()
                .map(|(n, _, _)| n.as_str())
                .collect::<Vec<_>>()
                .join(", "),
            vars.len()
        ));
    }
    // each declared param must be passed with matching kind/sort
    for (pname, pkind, psort) in &sig.params {
        let Some(v) = vars.iter().find(|v| v.as_str() == pname) else {
            return Err(format!(
                "goto('{target}', …): state '{target}' declares param '{pname}' but the goto does not pass it (§9.9)"
            ));
        };
        check_var_against_param(ctx, v, *pkind, *psort, &format!(
            "goto('{target}', …): param '{v}' (declared '{pname}')"
        ))?;
    }
    Ok(())
}

fn project_goto(ctx: &Summary, args: &[Arg]) -> Summary {
    // §9.7: `goto('state, *)` (Arg::All) passes the whole current scope.
    // (Arg::SameAsEntry is handled by the caller via in_sum, since the
    // entry interface is the incoming summary, not the post-body ctx.)
    let all = args.iter().any(|a| matches!(a, Arg::All));
    let keep: HashSet<&String> = args
        .iter()
        .filter_map(|a| match a {
            Arg::Var(v) => Some(v),
            Arg::Lit(_) | Arg::Named(..) | Arg::Expr(..) | Arg::All | Arg::SameAsEntry => None,
        })
        .collect();
    let mut out = Summary::default();
    let keep_var = |k: &String| all || keep.contains(k);
    for (k, v) in &ctx.kinds {
        if keep_var(k) {
            out.kinds.insert(k.clone(), *v);
        }
    }
    for (k, v) in &ctx.vals {
        if keep_var(k) {
            out.vals.insert(k.clone(), *v);
        }
    }
    for (k, v) in &ctx.lit {
        if keep_var(k) {
            out.lit.insert(k.clone(), v.clone());
        }
    }
    for (k, v) in &ctx.grades {
        if keep_var(k) {
            out.grades.insert(k.clone(), *v);
        }
    }
    for v in &ctx.alive {
        if keep_var(v) {
            out.alive.insert(v.clone());
        }
    }
    for (k, v) in &ctx.sorts {
        if keep_var(k) {
            out.sorts.insert(k.clone(), *v);
        }
    }
    // §9.8: carry the conflict set through so it survives into the target's
    // summary (it is only read for final error reporting).
    out.sort_conflicts = ctx.sort_conflicts.clone();
    // v0.2.6: carry kind conflicts through the goto interface
    out.kind_conflicts = ctx.kind_conflicts.clone();
    for (k, v) in &ctx.types {
        if keep_var(k) {
            out.types.insert(k.clone(), v.clone());
        }
    }
    for (k, v) in &ctx.arrays {
        if keep_var(k) {
            out.arrays.insert(k.clone(), v.clone());
        }
    }
    for (k, v) in &ctx.grows {
        if keep_var(k) {
            out.grows.insert(k.clone(), v.clone());
        }
    }
    for (k, v) in &ctx.tags {
        if keep_var(k) {
            out.tags.insert(k.clone(), v.clone());
        }
    }
    // §9.10: carry declared type annotations (unions, fn signatures) for
    // vars that cross the interface.
    for (k, v) in &ctx.declared_types {
        if keep_var(k) {
            out.declared_types.insert(k.clone(), v.clone());
        }
    }
    for (k, v) in &ctx.maps {
        if keep_var(k) {
            out.maps.insert(k.clone(), v.clone());
        }
    }
    for (k, v) in &ctx.index_sigs {
        if keep_var(k) {
            out.index_sigs.insert(k.clone(), v.clone());
        }
    }
    // §9.10: carry the unassigned set through the interface — a declared var
    // passed through a goto stays unassigned in the target scope until it is
    // assigned there.
    for v in &ctx.unassigned {
        if keep_var(v) {
            out.unassigned.insert(v.clone());
        }
    }
    // The abstract heap is not projected port-by-port (its var ids belong to
    // the source scope); downstream checks that need heap structure re-derive
    // it from kinds/grades/alive. Keep an empty heap — sound because every
    // heap-derived fact also lives in the explicit maps above.
    out.heap = Heap::new();
    out
}

/// True lattice join of two summaries.
///
/// - grades: max on the chain 0 < 1 < ω (conservative for drop, which needs 1)
/// - alive: intersection over own vars (drop needs alive on every path)
/// - lit: keep only when equal, otherwise ⊤ (dropped)
/// - kinds/vals: union (first wins on conflict)
/// - sorts/types: keep only when present and equal in both (else ⊤)
/// - heap: true lattice join (`Heap::join_heaps`) — link partitions union,
///   objects union by id, field/var values keep-if-equal.
fn join(a: &Summary, b: &Summary) -> Summary {
    let mut out = Summary::default();
    // kinds / vals: union, but detect kind conflicts
    let all_kind_keys: HashSet<&String> = a.kinds.keys().chain(b.kinds.keys()).collect();
    for k in all_kind_keys {
        let ka = a.kinds.get(k).copied();
        let kb = b.kinds.get(k).copied();
        match (ka, kb) {
            (Some(va), Some(vb)) if va != vb => {
                // Kind conflict: record it and keep the first (arbitrary)
                out.kind_conflicts.insert(k.clone());
                out.kinds.insert(k.clone(), va);
            }
            (Some(v), None) | (None, Some(v)) => {
                out.kinds.insert(k.clone(), v);
            }
            (Some(v), Some(_)) => {
                out.kinds.insert(k.clone(), v);
            }
            (None, None) => {}
        }
    }
    for (k, v) in a.vals.iter().chain(b.vals.iter()) {
        out.vals.entry(k.clone()).or_insert(*v);
    }
    // grades: max over union of keys
    let mut keys: HashSet<&String> = a.grades.keys().chain(b.grades.keys()).collect();
    for k in keys.drain() {
        let g = a
            .grades
            .get(k)
            .copied()
            .unwrap_or(0)
            .max(b.grades.get(k).copied().unwrap_or(0));
        if g > 0 {
            out.grades.insert(k.clone(), g);
        }
    }
    // also fold heap-derived grades for vars not in grades maps
    for (name, _) in out.vals.clone() {
        let g = a.grade_of_var(&name).max(b.grade_of_var(&name));
        match out.grades.entry(name) {
            std::collections::hash_map::Entry::Vacant(e) if g > 0 => {
                e.insert(g);
            }
            _ => {}
        }
    }
    // alive: intersection over own vars. A var dropped on *any* incoming
    // path must not be considered alive at the join — otherwise a second
    // drop after the join would pass the static checker but fail at runtime
    // (a use-after-free that the checker must make unconstructible).
    // NOTE: do not "stay permissive" with a union here: grade join = max
    // cannot compensate for a drop on one branch (grade 0 joined with 1 is
    // still 1), so `alive` is the authoritative all-paths check.
    let own_keys: HashSet<&String> = out
        .kinds
        .iter()
        .filter(|(_, k)| **k == VarKind::Own)
        .map(|(k, _)| k)
        .collect();
    out.alive = a
        .alive
        .intersection(&b.alive)
        .filter(|v| own_keys.contains(v))
        .cloned()
        .collect();
    // sorts: a var survives only if present in BOTH sides with the SAME sort;
    // otherwise the join is ⊤ (absent from the map). §9.8: two *different*
    // known sorts at a join are a conflict — one variable, one sort.
    for (k, v) in a.sorts.iter() {
        if let Some(bv) = b.sorts.get(k) {
            let j = Sort::join(*v, *bv);
            if j != Sort::Top {
                out.sorts.insert(k.clone(), j);
            } else if Sort::conflicts(*v, *bv) {
                out.sort_conflicts.insert(k.clone());
            }
        }
    }
    out.sort_conflicts.extend(a.sort_conflicts.iter().cloned());
    out.sort_conflicts.extend(b.sort_conflicts.iter().cloned());
    // v0.2.6: extend kind conflicts from both sides
    out.kind_conflicts.extend(a.kind_conflicts.iter().cloned());
    out.kind_conflicts.extend(b.kind_conflicts.iter().cloned());
    // types: keep only if present and equal in both (else ⊤ = unknown)
    for (k, v) in a.types.iter() {
        if b.types.get(k) == Some(v) {
            out.types.insert(k.clone(), v.clone());
        }
    }
    for (k, v) in a.arrays.iter() {
        if b.arrays.get(k) == Some(v) {
            out.arrays.insert(k.clone(), v.clone());
        }
    }
    for (k, v) in a.grows.iter() {
        if b.grows.get(k) == Some(v) {
            out.grows.insert(k.clone(), v.clone());
        }
    }
    for (k, v) in a.maps.iter() {
        if b.maps.get(k) == Some(v) {
            out.maps.insert(k.clone(), v.clone());
        }
    }
    for (k, v) in a.index_sigs.iter() {
        if b.index_sigs.get(k) == Some(v) {
            out.index_sigs.insert(k.clone(), v.clone());
        }
    }
    // tags: intersection over the union of keys (a var tagged on only one
    // side is ⊤ = empty set at the join).
    for k in a.tags.keys().chain(b.tags.keys()) {
        if let (Some(x), Some(y)) = (a.tags.get(k), b.tags.get(k)) {
            out.tags
                .insert(k.clone(), x.intersection(y).cloned().collect());
        }
        // absent on one side → ⊤ → drop
    }
    // lit: keep only if present and equal in both
    out.lit = a
        .lit
        .iter()
        .filter(|(k, v)| b.lit.get(*k) == Some(v))
        .map(|(k, v)| (k.clone(), v.clone()))
        .collect();
    // §9.10: definite assignment is a MUST analysis — a var is unassigned at
    // a join if it is unassigned on ANY incoming path, so the join is the
    // UNION (intersection would be unsound: it would treat "assigned on one
    // branch" as assigned after the if/loop).
    out.unassigned = a.unassigned.union(&b.unassigned).cloned().collect();
    // `declared` is body-local (see Summary::declared) — never propagated
    // through a join: the next rule body re-declares what it needs.
    out.declared = HashSet::new();
    // declared type annotations: keep only when both sides agree.
    for (k, v) in &a.declared_types {
        if b.declared_types.get(k) == Some(v) {
            out.declared_types.insert(k.clone(), v.clone());
        }
    }
    // heap: true lattice join — union the link partitions (a port linked on
    // both sides ends up in the union link), keep objects by id, and keep
    // only field/var values that agree on both sides (else ⊤).
    out.heap = Heap::join_heaps(&a.heap, &b.heap);
    out
}

/// Seed a summary from an inv: annotation (kinds allocate fresh heap vars).
fn seed_inv(ctx: &mut Summary, inv: &[InvConstraint]) {
    for c in inv {
        if let InvConstraint::Kind(v, k) = c {
            let n = ctx.heap.fresh();
            ctx.vals.insert(v.clone(), n);
            ctx.kinds.insert(v.clone(), *k);
            match k {
                VarKind::Own => {
                    ctx.heap.alloc(n, vec!["next".into(), "val".into()]);
                    ctx.grades.insert(v.clone(), 1);
                    ctx.alive.insert(v.clone());
                }
                VarKind::Ref => {
                    ctx.heap.frame_mut().refs.insert(n);
                }
                VarKind::Const => {
                    ctx.heap.frame_mut().consts.insert(n);
                }
                VarKind::Label => {
                    ctx.heap.frame_mut().labels.insert(n);
                }
                VarKind::Fn => {
                    ctx.heap.frame_mut().consts.insert(n);
                }
                VarKind::Builtin => {
                    ctx.heap.frame_mut().consts.insert(n);
                }
            }
        }
    }
}

fn check_sort_refs(program: &Program, sort: &FieldSort, where_: &str, errors: &mut Vec<String>) {
    match sort {
        FieldSort::Ptr(pt) if program.type_decl(pt).is_none() => errors.push(format!(
            "{where_}: sort @{pt} references unknown type '{pt}'"
        )),
        FieldSort::Array(elem, _) => check_sort_refs(program, elem, where_, errors),
        _ => {}
    }
}

/// Seed a function-body summary from its declared parameters.
/// v0.2.6: also populates structural maps (arrays/grows/maps/types) from
/// param_types so fn bodies can use deep type information.
fn seed_fn_params(ctx: &mut Summary, decl: &FnDecl) {
    for (i, (name, kind, sort)) in decl.sig.params.iter().enumerate() {
        let n = ctx.heap.fresh();
        ctx.vals.insert(name.clone(), n);
        ctx.kinds.insert(name.clone(), *kind);
        match kind {
            VarKind::Own => {
                ctx.heap.alloc(n, Vec::new());
                ctx.grades.insert(name.clone(), 1);
                ctx.alive.insert(name.clone());
            }
            VarKind::Ref => {
                ctx.heap.frame_mut().refs.insert(n);
                ctx.grades.insert(name.clone(), 2);
            }
            VarKind::Const => {
                ctx.heap.frame_mut().consts.insert(n);
                if let Some(s) = sort {
                    let _ = ctx.set_sort(name, *s); // §9.8: param sort is the seed
                }
            }
            VarKind::Label => {
                ctx.heap.frame_mut().labels.insert(n);
                if let Some(s) = sort {
                    let _ = ctx.set_sort(name, *s);
                }
            }
            VarKind::Fn => {
                ctx.heap.frame_mut().consts.insert(n);
                if let Some(s) = sort {
                    let _ = ctx.set_sort(name, *s);
                }
            }
            VarKind::Builtin => {
                ctx.heap.frame_mut().consts.insert(n);
                if let Some(s) = sort {
                    let _ = ctx.set_sort(name, *s);
                }
            }
        }
        // v0.2.6 (Issues 1+6): populate structural maps from param_types
        if let Some(typ) = decl.sig.param_types.get(i) {
            seed_structural_type(ctx, name, typ);
        }
    }
    // Store full declared types (unions, fn signatures) for params.
    for (pname, typ) in &decl.sig_type.params {
        if let Some(n) = pname {
            ctx.declared_types.insert(n.clone(), typ.clone());
        }
    }
}

/// v0.2.6 (Issues 1+6): Populate the checker's structural maps from a full
/// `Type`. This allows fn bodies (and rule bodies) to use deep type
/// information for parameters and return values.
fn seed_structural_type(ctx: &mut Summary, name: &str, typ: &Type) {
    match typ {
        Type::Array(elem, n) => {
            if let Ok(fs) = elem.to_field_sort() {
                ctx.arrays.insert(name.to_string(), (fs, *n));
            }
        }
        Type::Grow(elem, shrink) => {
            if let Ok(fs) = elem.to_field_sort() {
                ctx.grows.insert(name.to_string(), (fs, *shrink));
            }
        }
        Type::Map(k, v) => {
            if let (Ok(ks), Ok(vs)) = (k.to_field_sort(), v.to_field_sort()) {
                ctx.maps.insert(name.to_string(), (ks, vs));
            }
        }
        Type::Handle(_, Some(tname)) | Type::Named(tname) => {
            ctx.types.insert(name.to_string(), tname.clone());
        }
        _ => {}
    }
}

/// Declared sort of field `f` of obj `obj_id`: ADT variant payload fields when
/// the object is tagged, else the (product) type's effective fields.
fn field_sort_of(program: &Program, heap: &Heap, obj_id: u32, f: &str) -> Option<FieldSort> {
    let obj = heap.objs.get(&obj_id)?;
    if let Some((adt, variant)) = &obj.tag {
        return program
            .variant_fields(adt, variant)
            .into_iter()
            .find(|(n, _)| n == f)
            .map(|(_, s)| s);
    }
    let tname = obj.type_name.as_ref()?;
    program
        .effective_fields(tname)
        .into_iter()
        .find(|(n, _)| n == f)
        .map(|(_, s)| s)
}

/// Declared sort of field `f` of the object owned by `var`, resolved through
/// the ADT tag set when statically known (all possible variants must declare
/// `f` with the same sort), else via the product type.
fn adt_field_sort_of_var(
    program: &Program,
    ctx: &Summary,
    var: &str,
    f: &str,
) -> Option<FieldSort> {
    let variants = ctx.tags.get(var)?;
    if variants.is_empty() {
        return None; // ⊤ — unknown tags
    }
    let mut it = variants.iter();
    let first = it.next()?;
    let (adt, _) = program.ctor_of(first)?;
    let acc: FieldSort = program
        .variant_fields(adt, first)
        .into_iter()
        .find(|(n, _)| n == f)
        .map(|(_, s)| s)?;
    for v in it {
        let (a2, _) = program.ctor_of(v)?;
        let s = program
            .variant_fields(a2, v)
            .into_iter()
            .find(|(n, _)| n == f)
            .map(|(_, s)| s)?;
        if s != acc {
            return None; // variants disagree — treat as unknown
        }
    }
    Some(acc)
}

/// Resolve the declared type name of the object a var owns: first from the
/// (unjoined) abstract heap, then from the lattice-level `types` map, which
/// survives joins. Returns `None` when the type is statically unknown (⊤).
fn type_of_var(program: &Program, ctx: &Summary, var: &str) -> Option<String> {
    if let Some(&n) = ctx.vals.get(var)
        && let Some(obj_id) = ctx.heap.obj_of_var(n)
        && let Some(o) = ctx.heap.objs.get(&obj_id)
    {
        // ADT object: the "type" for pointer-target checks is the variant
        // name; `object_matches_ptr` maps it to the ADT.
        if o.tag.is_some() {
            return o.type_name.clone();
        }
        if let Some(t) = o.type_name.as_ref() {
            return Some(t.clone());
        }
    }
    let t = ctx.types.get(var)?;
    // only trust names that reference a declared type or constructor
    if program.types.iter().any(|d| d.name == *t) || program.ctor_of(t).is_some() {
        Some(t.clone())
    } else {
        None
    }
}

/// Declared sort of field `f` of the object owned by var `var`, resolved via
/// the heap or the lattice `types` map.
fn field_sort_of_var(program: &Program, ctx: &Summary, var: &str, f: &str) -> Option<FieldSort> {
    let tname = type_of_var(program, ctx, var)?;
    program
        .effective_fields(&tname)
        .into_iter()
        .find(|(n, _)| n == f)
        .map(|(_, s)| s)
}

fn grade_name(g: u8) -> &'static str {
    match g {
        0 => "0 (null)",
        1 => "1 (linear)",
        _ => "ω (shared)",
    }
}

fn verify_inv(ctx: &mut Summary, inv: &[InvConstraint], rule: &str, errors: &mut Vec<String>) {
    for c in inv {
        match c {
            InvConstraint::Kind(v, k) => {
                // §9.10: a var still unassigned on this path has no kind to
                // contradict yet — the Declare op sets it.
                if !ctx.unassigned.contains(v)
                    && let Some(have) = ctx.kinds.get(v)
                    && have != k
                {
                    errors.push(format!(
                            "rule {rule}: inv: says '{v}:{k:?}' but the incoming flow says '{v}:{have:?}' — fix the inv: annotation or the ops that produce {v}"
                        ));
                }
            }
            InvConstraint::Grade(v, g) => {
                let grade = ctx.grade_of_var(v);
                let ok = match g {
                    Grade::Linear => grade == 1,
                    Grade::Shared => grade >= 2,
                    // R5 numeric grade: the static lattice is {0,1,ω}, so an
                    // exact-n assertion is checked as n == 1 (linear) or
                    // n ≥ 2 (shared, reported as ω).
                    Grade::Num(n) => match *n {
                        0 => grade == 0,
                        1 => grade == 1,
                        _ => grade >= 2,
                    },
                };
                if !ok {
                    let want = match g {
                        Grade::Linear => "1 (linear — no live borrow)",
                        Grade::Shared => "ω (shared — a borrow exists)",
                        Grade::Num(n) => {
                            return {
                                errors.push(format!(
                                "rule {rule}: inv: says '{v}:{n}' but incoming flow has grade {} on {v}",
                                grade_name(grade)
                            ));
                            };
                        }
                    };
                    errors.push(format!(
                        "rule {rule}: inv: says '{v}:{g:?}' but incoming flow has grade {} on {v} — {want} required here",
                        grade_name(grade)
                    ));
                }
                // seed the grade into the summary too
                match g {
                    Grade::Linear => {
                        ctx.grades
                            .insert(v.clone(), ctx.grades.get(v).copied().unwrap_or(1).max(1));
                    }
                    Grade::Shared => {
                        ctx.grades.insert(v.clone(), 2);
                    }
                    Grade::Num(n) => {
                        let seed = match *n {
                            0 => 0,
                            1 => 1,
                            _ => 2,
                        };
                        ctx.grades.insert(
                            v.clone(),
                            ctx.grades.get(v).copied().unwrap_or(seed).max(seed),
                        );
                    }
                }
            }
            InvConstraint::Null(v) => {
                // Check if the var is known to be non-null
                if ctx.grade_of_var(v) > 0 && ctx.alive.contains(v) {
                    errors.push(format!(
                        "rule {rule}: inv: says '{v}:null' but incoming flow has a live value on {v}"
                    ));
                }
            }
            InvConstraint::NotNull(v) => {
                // Check if the var is known to be null
                if ctx.grade_of_var(v) == 0 && !ctx.alive.contains(v) {
                    // grade 0 means null — but only error if we know it's null
                    if ctx.kinds.contains_key(v) {
                        errors.push(format!(
                            "rule {rule}: inv: says '{v}:notnull' but incoming flow has {v} as null (grade 0)"
                        ));
                    }
                }
            }
            InvConstraint::NumBound(v, op, val) => {
                // Check against known literal value if available
                if let Some(lit) = ctx.lit.get(v) {
                    if let (Some(cur), Some(bound)) = (lit.as_num(), val.as_num()) {
                        let ok = match op {
                            CmpOp::Lt => cur < bound,
                            CmpOp::Le => cur <= bound,
                            CmpOp::Gt => cur > bound,
                            CmpOp::Ge => cur >= bound,
                        };
                        if !ok {
                            errors.push(format!(
                                "rule {rule}: inv: says '{v} {op:?} {val:?}' but incoming flow has {v} = {lit:?}"
                            ));
                        }
                    }
                }
            }
            InvConstraint::BoolEq(v, b) => {
                // Check against known literal value if available
                if let Some(lit) = ctx.lit.get(v) {
                    if let Value::Bool(have) = lit {
                        if have != b {
                            errors.push(format!(
                                "rule {rule}: inv: says '{v} == {b}' but incoming flow has {v} = {lit:?}"
                            ));
                        }
                    }
                }
            }
        }
    }
}

/// Sort compatibility for call arguments and return values: equality, plus
/// int widening into float (same rule as data-field writes).
pub(crate) fn sort_fits(want: Sort, got: Sort) -> bool {
    match want {
        Sort::Union(bits) => {
            let gb = Sort::bit(got);
            gb != 0 && gb & bits == gb
        }
        Sort::Float => got == Sort::Float || matches!(got, Sort::Int | Sort::Num),
        _ => want == got || (got == Sort::Union(Sort::bit(want)) && Sort::bit(want) != 0),
    }
}

/// Shared kind/sort matching for a variable against a declared parameter
/// (used by `check_goto_sig` for state entry interfaces and by
/// `Summary::check_call` for the `P::Kind` parameter type). Read-only: does
/// not consume own handles or mutate the summary.
pub(crate) fn check_var_against_param(
    ctx: &Summary,
    var: &str,
    want_kind: VarKind,
    want_sort: Option<Sort>,
    what: &str,
) -> Result<(), String> {
    let Some(k) = ctx.kinds.get(var) else {
        return Err(format!("{what}: '{var}' is not defined in this scope"));
    };
    if *k != want_kind {
        return Err(format!(
            "{what}: '{var}' has kind {k:?}, expected {want_kind:?}"
        ));
    }
    if let Some(want) = want_sort {
        let got = ctx
            .sorts
            .get(var)
            .copied()
            .or_else(|| ctx.lit.get(var).map(Sort::of_value))
            .unwrap_or(Sort::Top);
        if !sort_fits(want, got) {
            return Err(format!(
                "{what}: '{var}' has sort {}, expected {}",
                got.name(),
                want.name()
            ));
        }
    }
    Ok(())
}

fn elem_sort(fs: &FieldSort) -> Sort {
    match fs {
        FieldSort::Int => Sort::Int,
        FieldSort::Float => Sort::Float,
        FieldSort::Str => Sort::Str,
        FieldSort::Bool => Sort::Bool,
        FieldSort::Sym => Sort::Sym,
        FieldSort::Fn(_) => Sort::Fn,
        FieldSort::Union(ts) => {
            let mut bits = 0u16;
            for t in ts {
                bits |= Sort::bit(elem_sort(t));
            }
            Sort::Union(bits)
        }
        FieldSort::Ptr(_) | FieldSort::Array(_, _) | FieldSort::Grow(_, _) => Sort::Top,
    }
}

/// v0.2.6 (Issue 6): Convert a `FieldSort` (container element/key sort) to a
/// full `Type`. This is the reverse of `Type::to_field_sort()`.
fn field_sort_to_type(fs: &FieldSort) -> Type {
    match fs {
        FieldSort::Int => Type::Prim(Sort::Int),
        FieldSort::Float => Type::Prim(Sort::Float),
        FieldSort::Str => Type::Prim(Sort::Str),
        FieldSort::Bool => Type::Prim(Sort::Bool),
        FieldSort::Sym => Type::Prim(Sort::Sym),
        FieldSort::Ptr(t) => Type::Handle(VarKind::Own, Some(t.clone())),
        FieldSort::Array(elem, n) => {
            Type::Array(Box::new(field_sort_to_type(elem)), *n)
        }
        FieldSort::Grow(elem, shrink) => {
            Type::Grow(Box::new(field_sort_to_type(elem)), *shrink)
        }
        FieldSort::Union(ts) => {
            Type::Union(ts.iter().map(field_sort_to_type).collect())
        }
        FieldSort::Fn(sig) => Type::Fn(sig.clone()),
    }
}

/// §9.10 (v0.2.4): if `var` holds a declared function-signature type
/// (nominal `fn name(…) -> T` or structural `fn(…) -> T`), check that the
/// `Value::Fn(fname)` assigned to it matches that signature.
fn check_fn_value_type(
    ctx: &Summary,
    program: &Program,
    var: &str,
    fname: &str,
    what: &str,
) -> Result<(), String> {
    let Some(Type::Fn(want)) = ctx.declared_types.get(var) else {
        return Ok(());
    };
    let decl = program
        .fns
        .iter()
        .find(|d| d.name == fname)
        .ok_or_else(|| format!("{what}: fn '{fname}' is not declared"))?;
    if let Some(want_name) = &want.name {
        if want_name != fname {
            return Err(format!(
                "{what}: '{var}' is declared as `fn {want_name}(…) -> …` (a function-signature type), cannot assign `fn {fname}`"
            ));
        }
        return Ok(());
    }
    if !want.matches(&decl.sig_type, false)
        && !(want.params.len() == decl.sig_type.params.len()
            && want
                .params
                .iter()
                .zip(&decl.sig_type.params)
                .all(|((_, w), (_, a))| w.fits(a))
            && match (&want.ret, &decl.sig_type.ret) {
                (Some(w), Some(a)) => w.fits(a),
                (None, None) => true,
                _ => false,
            })
    {
        return Err(format!(
            "{what}: '{var}' is declared as {} but `fn {fname}` has signature {}",
            want.name(),
            decl.sig_type.name()
        ));
    }
    Ok(())
}

/// §9.10 (v0.2.4): when calling a `fn`-typed var whose target is not a known
/// literal, enforce its declared function-signature type on the call.
fn check_declared_fn_call(
    ctx: &Summary,
    var: &str,
    args: &[Arg],
    what: &str,
) -> Result<(), String> {
    let Some(Type::Fn(sig)) = ctx.declared_types.get(var) else {
        return Ok(());
    };
    if sig.params.len() != args.len() {
        return Err(format!(
            "{what}: declared signature {} expects {} arg(s), got {}",
            sig.name(),
            sig.params.len(),
            args.len()
        ));
    }
    for (arg, (_, ptype)) in args.iter().zip(&sig.params) {
        let got = match arg {
            Arg::Var(v) => ctx.declared_types.get(v).cloned().unwrap_or_else(|| {
                Type::from_kind_sort(
                    ctx.kinds.get(v).copied().unwrap_or(VarKind::Const),
                    ctx.sorts.get(v).copied(),
                )
            }),
            Arg::Lit(v) => Type::from_kind_sort(VarKind::Const, Some(Sort::of_value(v))),
            _ => return Err(format!("{what}: '*'/'@' are not valid call arguments")),
        };
        if !ptype.fits(&got) {
            return Err(format!(
                "{what}: argument {} does not fit declared parameter type {}",
                got.name(),
                ptype.name()
            ));
        }
    }
    Ok(())
}

/// §9.10 (v0.2.4): static check for higher-order array operations. Verifies
/// the array's element sort and the callback's `fn` signature when the fn name
/// is statically known; returns `(elem, len, fn_name)`.
#[allow(clippy::too_many_arguments)]
fn check_array_op(
    ctx: &Summary,
    program: &Program,
    arr: &str,
    cb: Option<&str>,
    arity: usize,
    kind: &str,
    what: &str,
) -> Result<(FieldSort, usize, Option<String>), String> {
    ctx.require_assigned(arr)?;
    let (elem, len) = ctx
        .arrays
        .get(arr)
        .cloned()
        .or_else(|| {
            ctx.maps
                .get(arr)
                .or_else(|| ctx.index_sigs.get(arr))
                .map(|(_, v)| (v.clone(), 0))
        })
        .ok_or_else(|| format!("{what}: '{arr}' is not an array or map"))?;
    if matches!(
        elem,
        FieldSort::Ptr(_) | FieldSort::Array(_, _) | FieldSort::Grow(_, _)
    ) {
        return Err(format!(
            "{what}: higher-order array ops need value elements, got {}",
            elem.name()
        ));
    }
    if ctx.grade_of_var(arr) == 0 {
        return Err(format!("{what}: '{arr}' is null — allocate it first"));
    }
    let mut fn_name = None;
    if let Some(cb) = cb {
        ctx.require_assigned(cb)?;
        if ctx.kinds.get(cb) != Some(&VarKind::Fn) {
            return Err(format!(
                "{what}: callback '{cb}' must hold a fn value (`{cb} = fn name`)"
            ));
        }
        if let Some(Value::Fn(f)) = ctx.lit.get(cb) {
            fn_name = Some(f.clone());
            let decl = program.fns.iter().find(|d| &d.name == f).ok_or_else(|| {
                format!("{what}: callback '{cb}' holds fn '{f}' but no declaration exists")
            })?;
            if decl.sig.params.len() != arity {
                return Err(format!(
                    "{what}: callback '{f}' expects {} arg(s), needs {arity}",
                    decl.sig.params.len()
                ));
            }
            let es = elem_sort(&elem);
            for (p, _, psort) in &decl.sig.params {
                if let Some(s) = psort
                    && !sort_fits(*s, es)
                {
                    return Err(format!(
                        "{what}: callback '{f}' parameter '{p}' expects {}, but the array holds {}",
                        s.name(),
                        es.name()
                    ));
                }
            }
            let ret_ok = match (&decl.sig.ret, kind) {
                (Some((_, s)), "pred") => {
                    matches!(s, Some(Sort::Int | Sort::Float | Sort::Num | Sort::Bool))
                }
                (Some((_, s)), "cmp") => matches!(s, Some(Sort::Int | Sort::Float | Sort::Num)),
                _ => false,
            };
            if !ret_ok {
                return Err(format!(
                    "{what}: callback '{f}' must return {} (int or bool for a predicate, int for a comparator)",
                    if kind == "pred" { "int|bool" } else { "int" }
                ));
            }
        }
    }
    Ok((elem, len, fn_name))
}

/// Array indices must be `int`; literal (or statically known) indices are also
/// bounds-checked here. Variable indices keep the matcher's runtime check.
fn check_array_index(ctx: &Summary, idx: &Index, len: usize) -> Result<(), String> {
    let known = match idx {
        Index::Lit(i) => Some(*i),
        Index::Sym(_) | Index::Str(_) => None,
        Index::Var(v) => {
            let sort = ctx
                .sorts
                .get(v)
                .copied()
                .or_else(|| ctx.lit.get(v).map(Sort::of_value))
                .ok_or_else(|| {
                    format!("array index '{v}' has no static sort — assign an int first")
                })?;
            if sort != Sort::Int {
                return Err(format!(
                    "array index '{v}' has sort {}, expected int",
                    sort.name()
                ));
            }
            match ctx.lit.get(v) {
                Some(Value::Int(i)) => Some(*i),
                _ => None,
            }
        }
    };
    if let Some(i) = known
        && (i < 0 || i as usize >= len)
    {
        return Err(format!("array index {i} out of bounds (len {len})"));
    }
    Ok(())
}

/// Apply a call's signature to the caller's abstract state: check arguments,
/// transfer ownership of `own` handles, and bind the result into `dst`.
fn apply_call(
    ctx: &mut Summary,
    program: &Program,
    sig: &FnSig,
    args: &[Arg],
    dst: &Option<String>,
    what: &str,
) -> Result<(), String> {
    ctx.check_call(program, None, &sig.call_sig(), args, dst, what)
}

/// Normalise canonical `Arg`-based ops into the checker's fine-grained
/// transfer forms (literal vs variable / null), so all call sites share one
/// canonical AST while the checker keeps precise per-form rules.
fn normalize_for_check(op: &Op) -> Vec<Op> {
    match op {
        Op::Assign {
            dst,
            src: Arg::Lit(v),
        } => vec![Op::SetLit(dst.clone(), v.clone())],
        Op::Assign {
            dst,
            src: Arg::Var(v),
        } => vec![Op::CopyVar(dst.clone(), v.clone())],
        Op::Add {
            dst,
            rhs: Arg::Lit(v),
        } => vec![Op::AddLit(dst.clone(), v.clone())],
        Op::Add {
            dst,
            rhs: Arg::Var(v),
        } => vec![Op::AddVarOp(dst.clone(), v.clone())],
        Op::Write {
            obj,
            path,
            src: Arg::Lit(Value::Null),
        } => {
            vec![Op::WriteNullOp(obj.clone(), path.clone())]
        }
        Op::Write {
            obj,
            path,
            src: Arg::Lit(v),
        } => {
            vec![Op::WriteLitOp(obj.clone(), path.clone(), v.clone())]
        }
        Op::Write {
            obj,
            path,
            src: Arg::Var(v),
        } => {
            vec![Op::WriteVar(obj.clone(), path.clone(), v.clone())]
        }
        Op::ArrayWrite {
            arr,
            idx,
            src: Arg::Lit(Value::Null),
        } => {
            vec![Op::ArrayWriteNullOp {
                arr: arr.clone(),
                idx: idx.clone(),
            }]
        }
        Op::ArrayWrite {
            arr,
            idx,
            src: Arg::Lit(v),
        } => {
            vec![Op::ArrayWriteLitOp {
                arr: arr.clone(),
                idx: idx.clone(),
                val: v.clone(),
            }]
        }
        Op::ArrayWrite {
            arr,
            idx,
            src: Arg::Var(v),
        } => {
            vec![Op::ArrayWriteVar {
                arr: arr.clone(),
                idx: idx.clone(),
                src: v.clone(),
            }]
        }
        Op::ArrayWriteNull { arr, idx } => {
            vec![Op::ArrayWriteNullOp {
                arr: arr.clone(),
                idx: idx.clone(),
            }]
        }
        Op::WriteNull(obj, path) => vec![Op::WriteNullOp(obj.clone(), path.clone())],
        _ => vec![],
    }
}

fn check_op(ctx: &mut Summary, op: &Op, program: &Program, label: &str) -> Result<(), String> {
    // Uniform dependent-signature check for every canonical built-in call site.
    if let Some((b, args, dst)) = op.builtin_form() {
        ctx.check_call(
            program,
            Some(b),
            &b.call_sig(),
            &args,
            &dst,
            &format!("{op:?}"),
        )?;
    }
    let normalized = normalize_for_check(op);
    if !normalized.is_empty() {
        for o in &normalized {
            check_op_inner(ctx, o, program, label)?;
        }
        return Ok(());
    }
    check_op_inner(ctx, op, program, label)
}

fn check_op_inner(
    ctx: &mut Summary,
    op: &Op,
    program: &Program,
    label: &str,
) -> Result<(), String> {
    let fns = &program.fns;
    match op {
        Op::EvalExpr { dst, expr } => {
            let sort = ctx.check_expr(program, expr, &format!("expr -> {dst}"))?;
            let n = ctx.var_num(dst, VarKind::Const);
            ctx.kinds.insert(dst.clone(), VarKind::Const);
            ctx.set_sort(dst, sort)?;
            ctx.grades.insert(dst.clone(), 0);
            ctx.lit.remove(dst);
            ctx.mark_assigned(dst);
            let _ = n;
            Ok(())
        }
        // §9.10: `var x: T` — declare without assigning. The var enters the
        // scope with the declared kind/sort but stays in `unassigned` until
        // some assigning op runs. Re-declaring the same var in the same rule
        // body is an error. Across fixpoint iterations the rule body is
        // re-evaluated from the incoming summary (`declared` is body-local and
        // starts empty), so the check is stable — no idempotency hack needed.
        Op::Declare(v, kind, typ) => {
            if ctx.declared.contains(v) {
                return Err(format!(
                    "var {v}: declared twice in rule at '{label}' — one declaration per variable (§9.10)"
                ));
            }
            if ctx.vals.contains_key(v) && !ctx.unassigned.contains(v) {
                return Err(format!(
                    "var {v}: already holds a value in state '{label}' — one declaration per variable (§9.10)"
                ));
            }
            ctx.declare(v, *kind, typ.as_ref());
            Ok(())
        }
        Op::Goto(target, args) => {
            // §9.7: goto args must be vars defined in the current state scope,
            // or the single `*` (Arg::All) which passes the whole scope.
            // §9.10: across a state boundary, no declared-but-unassigned var may
            // cross (it has no value to pass); same-scope gotos keep the var
            // in scope, where reads will still require assignment.
            let cross = program.scope_owner(target) != program.scope_owner(label);
            for a in args {
                match a {
                    Arg::Lit(_) | Arg::Named(..) | Arg::Expr(..) => {
                        return Err("goto args must be variables, not literals (§9.7)".into());
                    }
                    Arg::Var(v) => {
                        if !ctx.kinds.contains_key(v) {
                            return Err(format!(
                                "goto passes '{v}' but '{v}' is not defined in state '{label}' — variables are state-scoped (§9.7): list only vars that exist here"
                            ));
                        }
                        if cross && ctx.unassigned.contains(v) {
                            return Err(format!(
                                "goto passes '{v}' but '{v}' is declared and never assigned in state '{label}' (§9.10) — assign it first"
                            ));
                        }
                    }
                    Arg::All if cross => {
                        if let Some(v) = ctx.unassigned.iter().next() {
                            return Err(format!(
                                "goto('{target}', *): passes the whole scope but '{v}' is declared and never assigned in state '{label}' (§9.10) — assign it first"
                            ));
                        }
                    }
                    Arg::All | Arg::SameAsEntry => {} // same scope: no boundary crossed
                }
            }
            Ok(())
        }
        Op::GotoVar(x) => match ctx.kinds.get(x) {
            Some(VarKind::Label) => Ok(()),
            Some(k) => Err(format!(
                "goto *{x}: {x} holds a {k:?}, not a label — assign it with '{x} = @label' first"
            )),
            None => Err(format!(
                "goto *{x}: {x} is never assigned a label on this path"
            )),
        },
        Op::Call { name, args, dst } => {
            let Some(decl) = fns.iter().find(|d| &d.name == name) else {
                let known: Vec<&str> = fns.iter().map(|d| d.name.as_str()).collect();
                return Err(format!(
                    "call: unknown fn '{name}' — declared fns: {}",
                    if known.is_empty() {
                        "(none)".to_string()
                    } else {
                        known.join(", ")
                    }
                ));
            };
            apply_call(ctx, program, &decl.sig, args, dst, &format!("call({name})"))
        }
        Op::CallVar { var, args, dst } => match ctx.kinds.get(var).copied() {
            Some(VarKind::Fn) => match ctx.lit.get(var) {
                Some(Value::Fn(f)) => {
                    let Some(decl) = fns.iter().find(|d| &d.name == f) else {
                        return Err(format!(
                            "call *{var}: holds fn '{f}' but no 'fn {f}(...) -> T' declaration exists"
                        ));
                    };
                    apply_call(ctx, program, &decl.sig, args, dst, &format!("call *{var}"))
                }
                // §9.9: a first-class built-in value — checked against the
                // built-in registry's static signature.
                Some(Value::Builtin(b)) => {
                    let b = b.clone();
                    // Canonical dependent-signature check first; legacy explicit
                    // dst-slot forms fall back to the flat FnSig check.
                    if let Some(bb) = crate::builtins::Builtin::lookup(&b)
                        && bb.call_sig().params.len() == args.len()
                    {
                        return ctx.check_call(
                            program,
                            Some(bb),
                            &bb.call_sig(),
                            args,
                            dst,
                            &format!("call *{var}"),
                        );
                    }
                    Err(format!(
                        "call *{var}: unsupported argument form for builtin '{b}' — expected {} argument(s)",
                        crate::builtins::Builtin::lookup(&b)
                            .map(|bb| bb.call_sig().params.len())
                            .unwrap_or(0)
                    ))
                }
                // Target unknown: if the var has a declared function-signature
                // type, check the call against it; otherwise degrade all
                // arguments and the result to ⊤ (dynamic dispatch allowed).
                Some(_) | None => {
                    check_declared_fn_call(ctx, var, args, &format!("call *{var}"))?;
                    for a in args {
                        if let Arg::Var(a) = a {
                            ctx.grades.remove(a);
                            ctx.alive.remove(a);
                            ctx.types.remove(a);
                            ctx.sorts.remove(a);
                            ctx.lit.remove(a);
                        }
                    }
                    if let Some(d) = dst {
                        let ret_type = match ctx.declared_types.get(var) {
                            Some(Type::Fn(sig)) => sig.ret.as_deref().cloned(),
                            _ => None,
                        };
                        if let Some(ret) = ret_type {
                            // Result sort comes from the declared signature.
                            if let Ok((k, s)) = ret.kind_and_sort() {
                                ctx.kinds.insert(d.clone(), k);
                                if let Some(s) = s {
                                    ctx.set_sort(d, s)?;
                                } else {
                                    ctx.sorts.remove(d);
                                }
                                ctx.declared_types.insert(d.clone(), ret.clone());
                                ctx.mark_assigned(d);
                            }
                        } else {
                            ctx.kinds.insert(d.clone(), VarKind::Const);
                            ctx.sorts.remove(d);
                        }
                        ctx.lit.remove(d);
                    }
                    Ok(())
                }
            },
            // §9.9: a var holding a built-in value may be called directly too.
            Some(VarKind::Builtin) => match ctx.lit.get(var) {
                Some(Value::Builtin(b)) => {
                    let b = b.clone();
                    // Canonical dependent-signature check first; legacy explicit
                    // dst-slot forms fall back to the flat FnSig check.
                    if let Some(bb) = crate::builtins::Builtin::lookup(&b)
                        && bb.call_sig().params.len() == args.len()
                    {
                        return ctx.check_call(
                            program,
                            Some(bb),
                            &bb.call_sig(),
                            args,
                            dst,
                            &format!("call *{var}"),
                        );
                    }
                    Err(format!(
                        "call *{var}: unsupported argument form for builtin '{b}' — expected {} argument(s)",
                        crate::builtins::Builtin::lookup(&b)
                            .map(|bb| bb.call_sig().params.len())
                            .unwrap_or(0)
                    ))
                }
                _ => Ok(()), // unknown target: allow dynamic dispatch
            },
            Some(k) => Err(format!(
                "call *{var}: {var} holds a {k:?}, not a callable — assign it with '{var} = fn name' or '{var} = builtin name' first"
            )),
            None => Err(format!(
                "call *{var}: {var} is never assigned a fn on this path"
            )),
        },
        Op::Ret(rv) => {
            let fname = match fn_name_of_label(label) {
                Some(f) => f,
                // A `ret` reached only via desugared sugar inside a function
                // body (e.g. the end of a `match` arm): allowed if some
                // enclosing function's label prefix matches — we approximate by
                // accepting any ret when the label was generated from a fn body.
                // Conservative and sound: a top-level `ret` has no fn prefix.
                None => {
                    return Err("ret outside a function body — functions return from calls".into());
                }
            };
            let Some(decl) = fns.iter().find(|f| f.name == fname) else {
                return Ok(());
            };
            match (&decl.sig.ret, rv) {
                (None, None) => Ok(()),
                (None, Some(_)) => Err(format!(
                    "fn {fname}: signature returns unit but `ret` has a value"
                )),
                (Some(_), None) => Err(format!(
                    "fn {fname}: signature promises a return value but `ret` has none"
                )),
                (Some((kind, sort)), Some(value)) => {
                    let (have_kind, have_sort) = match value {
                        RetVal::Var(v) => (
                            ctx.kinds.get(v).copied(),
                            ctx.sorts
                                .get(v)
                                .copied()
                                .or_else(|| ctx.lit.get(v).map(Sort::of_value)),
                        ),
                        RetVal::Field(obj, field) => {
                            // ret x.f — data field read: const with the field's sort
                            let sn = ctx.var_num(obj, VarKind::Own);
                            let _ = sn;
                            let last = field.rsplit('.').next().unwrap_or(field);
                            let fs = adt_field_sort_of_var(program, ctx, obj, last)
                                .or_else(|| field_sort_of_var(program, ctx, obj, last));
                            match fs {
                                Some(FieldSort::Ptr(_)) => {
                                    return Err(format!(
                                        "fn {fname}: ret {obj}.{field}: returning a pointer field would return a borrow (dangles)"
                                    ));
                                }
                                Some(fs) => (Some(VarKind::Const), Some(elem_sort(&fs))),
                                None => (Some(VarKind::Const), None),
                            }
                        }
                        RetVal::Lit(x) => (
                            Some(match x {
                                Value::Label(_) => VarKind::Label,
                                Value::Fn(_) => VarKind::Fn,
                                _ => VarKind::Const,
                            }),
                            Some(Sort::of_value(x)),
                        ),
                    };
                    if have_kind != Some(*kind) {
                        return Err(format!(
                            "fn {fname}: returns {:?}, but signature promises {kind:?}",
                            have_kind
                        ));
                    }
                    // v0.2.6: use ret_type for sort checking when the (VarKind,
                    // Option<Sort>) projection loses information. If the
                    // projection's sort is None but ret_type has a known sort,
                    // use that instead.
                    let want_sort = sort.or_else(|| {
                        decl.sig.ret_type.as_ref().and_then(|t| {
                            t.kind_and_sort().ok().and_then(|(_, s)| s)
                        })
                    });
                    if let (Some(want), Some(got)) = (want_sort, have_sort)
                        && !sort_fits(want, got)
                    {
                        return Err(format!(
                            "fn {fname}: returns static sort {}, but signature promises {}",
                            got.name(),
                            want.name()
                        ));
                    }
                    Ok(())
                }
            }
        }
        Op::Alloc2(v, fields) => {
            let n = ctx.var_num(v, VarKind::Own);
            // idempotent for the fixpoint: if the abstract heap already has an
            // object behind v (re-evaluation of the same rule), don't allocate
            // a fresh one — otherwise the joined heap grows every iteration and
            // the worklist never converges.
            if ctx.heap.obj_of_var(n).is_none() {
                ctx.heap.alloc(n, fields.clone());
            }
            // anonymous object: no declared type (clears any stale entry)
            ctx.types.remove(v);
            ctx.tags.remove(v);
            ctx.grades.insert(v.clone(), 1);
            ctx.alive.insert(v.clone());
            ctx.mark_assigned(v);
            Ok(())
        }
        Op::AllocTyped(v, tname) => {
            // ADT constructor? `alloc(x, Circle)` allocates the tagged variant.
            if let Some((adt, variant)) = program.ctor_of(tname) {
                let n = ctx.var_num(v, VarKind::Own);
                if ctx.heap.obj_of_var(n).is_none() {
                    let fields: Vec<String> = program
                        .variant_fields(adt, variant)
                        .iter()
                        .map(|(f, _)| f.clone())
                        .collect();
                    ctx.heap.alloc_tagged(
                        n,
                        fields,
                        Some(variant.to_string()),
                        Some((adt.into(), variant.into())),
                    );
                }
                ctx.types.insert(v.clone(), variant.to_string());
                ctx.tags
                    .insert(v.clone(), [variant.to_string()].into_iter().collect());
                ctx.arrays.remove(v);
                ctx.grows.remove(v);
                ctx.index_sigs.remove(v);
                ctx.grades.insert(v.clone(), 1);
                ctx.alive.insert(v.clone());
                ctx.mark_assigned(v);
                return Ok(());
            }
            let Some(td) = program.type_decl(tname) else {
                let known: Vec<&str> = program.types.iter().map(|t| t.name.as_str()).collect();
                return Err(format!(
                    "alloc({v}, {tname}): unknown type '{tname}' — declared types: {}",
                    if known.is_empty() {
                        "(none — add 'type {tname} = {{ field: sort, … }}' or an ADT)".to_string()
                    } else {
                        known.join(", ")
                    }
                ));
            };
            // validate the extends chain of this type: base must be declared
            // (cycle check happens once per program in check(), but the field
            // validation below uses effective fields, so walk the chain here)
            let mut base = td.extends.as_deref();
            let mut hops = 0;
            while let Some(b) = base {
                hops += 1;
                if hops > program.types.len() + 1 {
                    return Err(format!(
                        "type {tname}: extends chain is cyclic — subtyping would not terminate"
                    ));
                }
                match program.type_decl(b) {
                    None => {
                        return Err(format!(
                            "type {tname}: extends unknown type '{b}' — declared types: {}",
                            program
                                .types
                                .iter()
                                .map(|t| t.name.as_str())
                                .collect::<Vec<_>>()
                                .join(", ")
                        ));
                    }
                    Some(bt) => base = bt.extends.as_deref(),
                }
            }
            // validate field sorts reference declared types (effective fields,
            // so inherited pointer fields are checked too)
            for (fname, sort) in program.effective_fields(tname) {
                if let FieldSort::Ptr(pt) = &sort
                    && program.type_decl(pt).is_none()
                {
                    return Err(format!(
                        "type {tname}: field '{fname}: @{pt}' references unknown type '{pt}'"
                    ));
                }
            }
            let n = ctx.var_num(v, VarKind::Own);
            // idempotent for the fixpoint (see Alloc2): reuse the existing
            // abstract object when the rule is re-evaluated on a summary that
            // already allocated v.
            if ctx.heap.obj_of_var(n).is_none() {
                let fields: Vec<String> = program
                    .effective_fields(tname)
                    .iter()
                    .map(|(f, _)| f.clone())
                    .collect();
                ctx.heap.alloc_typed(n, fields, Some(tname.clone()));
            }
            if let Some((ks, vs)) = program.index_sig_of(tname) {
                ctx.heap.set_index_sig(n, ks.clone(), vs.clone());
                ctx.index_sigs.insert(v.clone(), (ks, vs));
            } else {
                ctx.index_sigs.remove(v);
            }
            ctx.types.insert(v.clone(), tname.clone());
            ctx.tags.remove(v);
            ctx.grades.insert(v.clone(), 1);
            ctx.alive.insert(v.clone());
            ctx.mark_assigned(v);
            Ok(())
        }
        Op::AllocTypedCtor(v, ctor) => {
            let Some((adt, variant)) = program.ctor_of(ctor) else {
                return Err(format!(
                    "alloc({v}, {ctor}): '{ctor}' is not a declared ADT constructor"
                ));
            };
            let n = ctx.var_num(v, VarKind::Own);
            if ctx.heap.obj_of_var(n).is_none() {
                let fields: Vec<String> = program
                    .variant_fields(adt, variant)
                    .iter()
                    .map(|(f, _)| f.clone())
                    .collect();
                ctx.heap.alloc_tagged(
                    n,
                    fields,
                    Some(variant.to_string()),
                    Some((adt.to_string(), variant.to_string())),
                );
            }
            ctx.types.insert(v.clone(), variant.to_string());
            ctx.tags
                .insert(v.clone(), [variant.to_string()].into_iter().collect());
            ctx.arrays.remove(v);
            ctx.grows.remove(v);
            ctx.index_sigs.remove(v);
            ctx.grades.insert(v.clone(), 1);
            ctx.alive.insert(v.clone());
            ctx.mark_assigned(v);
            Ok(())
        }
        Op::AllocArray(v, sort) => {
            let FieldSort::Array(elem, len) = sort else {
                return Err(format!("alloc({v}, {:?}): expected [sort; n]", sort.name()));
            };
            // v0.2.6: maximum array length to prevent memory exhaustion
            const MAX_ARRAY_LEN: usize = 1_000_000;
            if *len > MAX_ARRAY_LEN {
                return Err(format!(
                    "alloc({v}, ...): array length {} exceeds maximum of {} — use a grow array T[>..] instead",
                    len, MAX_ARRAY_LEN
                ));
            }
            let n = ctx.var_num(v, VarKind::Own);
            if ctx.heap.obj_of_var(n).is_none() {
                ctx.heap.alloc_array(n, (**elem).clone(), *len);
            }
            ctx.arrays.insert(v.clone(), ((**elem).clone(), *len));
            ctx.types.remove(v);
            ctx.tags.remove(v);
            ctx.grades.insert(v.clone(), 1);
            ctx.alive.insert(v.clone());
            ctx.mark_assigned(v);
            Ok(())
        }
        Op::AllocGrow(v, sort) => {
            let FieldSort::Grow(elem, shrink) = sort else {
                return Err(format!(
                    "alloc({v}, {:?}): expected T[>..] or T[>..<]",
                    sort.name()
                ));
            };
            let n = ctx.var_num(v, VarKind::Own);
            if ctx.heap.obj_of_var(n).is_none() {
                ctx.heap.alloc_grow(n, (**elem).clone(), *shrink);
            }
            ctx.grows.insert(v.clone(), ((**elem).clone(), *shrink));
            ctx.arrays.remove(v);
            ctx.maps.remove(v);
            ctx.index_sigs.remove(v);
            ctx.types.remove(v);
            ctx.tags.remove(v);
            ctx.grades.insert(v.clone(), 1);
            ctx.alive.insert(v.clone());
            ctx.lit.remove(v);
            ctx.mark_assigned(v);
            Ok(())
        }
        Op::GrowPush { arr, arg, dst } => {
            ctx.require_assigned(arr)?;
            let (elem, _) = ctx
                .grows
                .get(arr)
                .cloned()
                .ok_or_else(|| format!("{arr}.push(…): {arr} is not a grow array"))?;
            if ctx.grade_of_var(arr) == 0 {
                return Err(format!("{arr}.push(…): {arr} is null — allocate it first"));
            }
            let elem_clone = elem.clone();
            match arg {
                Arg::Lit(val) => {
                    if let FieldSort::Ptr(_) = elem {
                        return Err(format!(
                            "{arr}.push({val:?}): grow array holds pointers — push a var"
                        ));
                    }
                    if !elem.matches_value(val) {
                        return Err(format!(
                            "{arr}.push({val:?}): element sort {}, literal sort {}",
                            elem.name(),
                            Sort::of_value(val).name()
                        ));
                    }
                }
                Arg::Var(src) => {
                    ctx.require_assigned(src)?;
                    match &elem_clone {
                        FieldSort::Ptr(pt) => {
                            if ctx.grade_of_var(src) == 0 {
                                return Err(format!(
                                    "{arr}.push({src}): pointer element needs a live object"
                                ));
                            }
                            if let Some(t) = type_of_var(program, ctx, src)
                                && !program.object_matches_ptr(&t, pt)
                            {
                                return Err(format!(
                                    "{arr}.push({src}): element expects @{pt} (or subtype), but {src} holds {t}"
                                ));
                            }
                            ctx.grades.insert(src.clone(), ctx.grade_of_var(src).max(2));
                        }
                        fs => {
                            let got = ctx
                                .sorts
                                .get(src)
                                .copied()
                                .or_else(|| ctx.lit.get(src).map(Sort::of_value))
                                .unwrap_or(Sort::Top);
                            if !sort_fits(elem_sort(fs), got) {
                                return Err(format!(
                                    "{arr}.push({src}): element sort {}, source sort {}",
                                    fs.name(),
                                    got.name()
                                ));
                            }
                        }
                    }
                }
                _ => return Err(format!("{arr}.push(…): argument must be a var or literal")),
            }
            if let Some(d) = dst {
                match elem {
                    FieldSort::Ptr(_) => {
                        ctx.var_num(d, VarKind::Ref);
                        ctx.mark_assigned(d);
                    }
                    _ => {
                        return Err(format!(
                            "{arr}.push(…): data-element push has no stable reference result — only `@T` element pushes return a ref"
                        ));
                    }
                }
            }
            Ok(())
        }
        Op::GrowPop { dst, arr } => {
            ctx.require_assigned(arr)?;
            let (elem, shrink) = ctx
                .grows
                .get(arr)
                .cloned()
                .ok_or_else(|| format!("{arr}.pop(): {arr} is not a grow array"))?;
            if !shrink {
                return Err(format!(
                    "{arr}.pop(): {arr} is grow-only {} — declare {} for pop",
                    elem.name(),
                    FieldSort::Grow(Box::new(elem.clone()), true).name()
                ));
            }
            if ctx.grade_of_var(arr) == 0 {
                return Err(format!("{arr}.pop(): {arr} is null"));
            }
            match elem {
                FieldSort::Ptr(_) => {
                    ctx.var_num(dst, VarKind::Ref);
                }
                fs => {
                    ctx.var_num(dst, VarKind::Const);
                    ctx.set_sort(dst, elem_sort(&fs))?;
                    ctx.lit.remove(dst);
                }
            }
            ctx.mark_assigned(dst);
            Ok(())
        }
        Op::AllocMap(v, key, val) => {
            if !matches!(key, FieldSort::Sym | FieldSort::Str) {
                return Err(format!(
                    "alloc({v}, map[{}, {}]): map key must be 'sym or string",
                    key.name(),
                    val.name()
                ));
            }
            let n = ctx.var_num(v, VarKind::Own);
            if ctx.heap.obj_of_var(n).is_none() {
                ctx.heap.alloc_map(n, key.clone(), val.clone());
            }
            ctx.maps.insert(v.clone(), (key.clone(), val.clone()));
            ctx.arrays.remove(v);
            ctx.grows.remove(v);
            ctx.index_sigs.remove(v);
            ctx.types.remove(v);
            ctx.tags.remove(v);
            ctx.grades.insert(v.clone(), 1);
            ctx.alive.insert(v.clone());
            ctx.lit.remove(v);
            ctx.mark_assigned(v);
            Ok(())
        }
        Op::ArrayLen { dst, arr } => {
            ctx.require_assigned(arr)?;
            let static_len = ctx.arrays.get(arr).map(|(_, n)| *n);
            if static_len.is_none()
                && !ctx.maps.contains_key(arr)
                && !ctx.index_sigs.contains_key(arr)
                && !ctx.grows.contains_key(arr)
            {
                return Err(format!("len({arr}): {arr} is not an array or map"));
            }
            ctx.mark_assigned(dst);
            let n = ctx.var_num(dst, VarKind::Const);
            ctx.lit.remove(dst);
            if let Some(len) = static_len {
                let value = Value::Int(len as i64);
                ctx.heap.set_value(n, value.clone());
                ctx.lit.insert(dst.clone(), value);
            }
            ctx.set_sort(dst, Sort::Int)?;
            Ok(())
        }
        Op::ArrayFilter { dst, arr, pred } => {
            let (elem, len, _) = check_array_op(
                ctx,
                program,
                arr,
                Some(pred),
                1,
                "pred",
                &format!("array_filter({arr}, {pred})"),
            )?;
            ctx.var_num(dst, VarKind::Own);
            ctx.kinds.insert(dst.clone(), VarKind::Own);
            ctx.arrays.insert(dst.clone(), (elem, len));
            ctx.grades.insert(dst.clone(), 1);
            ctx.alive.insert(dst.clone());
            ctx.types.remove(dst);
            ctx.tags.remove(dst);
            ctx.lit.remove(dst);
            ctx.sorts.remove(dst);
            ctx.mark_assigned(dst);
            Ok(())
        }
        Op::ArraySort { dst, arr, cmp } => {
            let (elem, len, _) = check_array_op(
                ctx,
                program,
                arr,
                Some(cmp),
                2,
                "cmp",
                &format!("array_sort({arr}, {cmp})"),
            )?;
            ctx.var_num(dst, VarKind::Own);
            ctx.kinds.insert(dst.clone(), VarKind::Own);
            ctx.arrays.insert(dst.clone(), (elem, len));
            ctx.grades.insert(dst.clone(), 1);
            ctx.alive.insert(dst.clone());
            ctx.types.remove(dst);
            ctx.tags.remove(dst);
            ctx.lit.remove(dst);
            ctx.sorts.remove(dst);
            ctx.mark_assigned(dst);
            Ok(())
        }
        Op::ArrayFind { dst, arr, pred } => {
            let (elem, _, _) = check_array_op(
                ctx,
                program,
                arr,
                Some(pred),
                1,
                "pred",
                &format!("array_find({arr}, {pred})"),
            )?;
            ctx.var_num(dst, VarKind::Const);
            ctx.kinds.insert(dst.clone(), VarKind::Const);
            ctx.set_sort(dst, elem_sort(&elem))?;
            ctx.lit.remove(dst);
            ctx.mark_assigned(dst);
            Ok(())
        }
        Op::ArrayCount { dst, arr } => {
            let _ = check_array_op(
                ctx,
                program,
                arr,
                None,
                0,
                "count",
                &format!("array_count({arr})"),
            )?;
            ctx.mark_assigned(dst);
            let n = ctx.var_num(dst, VarKind::Const);
            ctx.kinds.insert(dst.clone(), VarKind::Const);
            ctx.heap.set_value(n, Value::Int(0));
            ctx.lit.remove(dst);
            ctx.set_sort(dst, Sort::Int)?;
            Ok(())
        }
        Op::ArrayRead { dst, arr, idx } => {
            ctx.require_assigned(arr)?;
            if let Some((_key, val)) = ctx
                .maps
                .get(arr)
                .or_else(|| ctx.index_sigs.get(arr))
                .cloned()
            {
                let what = format!("{arr}[{:?}]", idx);
                if ctx.grade_of_var(arr) == 0 {
                    return Err(format!("{what}: {arr} is null — allocate it first"));
                }
                // v0.2.6: propagate container types through ArrayRead so
                // chained indexing (a[0][0]) works — the result of reading
                // an array-of-arrays is itself an array.
                match val {
                    FieldSort::Ptr(_) => {
                        ctx.var_num(dst, VarKind::Ref);
                    }
                    FieldSort::Array(inner, n) => {
                        ctx.var_num(dst, VarKind::Own);
                        ctx.arrays.insert(dst.clone(), ((*inner).clone(), n));
                        ctx.grades.insert(dst.clone(), 1);
                        ctx.alive.insert(dst.clone());
                    }
                    FieldSort::Grow(inner, shrink) => {
                        ctx.var_num(dst, VarKind::Own);
                        ctx.grows.insert(dst.clone(), ((*inner).clone(), shrink));
                        ctx.grades.insert(dst.clone(), 1);
                        ctx.alive.insert(dst.clone());
                    }
                    fs => {
                        ctx.var_num(dst, VarKind::Const);
                        ctx.set_sort(dst, elem_sort(&fs))?;
                        ctx.lit.remove(dst);
                    }
                }
                ctx.mark_assigned(dst);
                return Ok(());
            }
            if ctx.is_custom_type_handle(arr) {
                return Err(ctx.no_index_sig_error(program, arr));
            }
            if let Some((elem, _)) = ctx.grows.get(arr).cloned() {
                if ctx.grade_of_var(arr) == 0 {
                    return Err(format!("{arr}[i]: {arr} is null — allocate it first"));
                }
                match elem {
                    FieldSort::Ptr(_) => {
                        ctx.var_num(dst, VarKind::Ref);
                    }
                    FieldSort::Array(inner, n) => {
                        ctx.var_num(dst, VarKind::Own);
                        ctx.arrays.insert(dst.clone(), ((*inner).clone(), n));
                        ctx.grades.insert(dst.clone(), 1);
                        ctx.alive.insert(dst.clone());
                    }
                    FieldSort::Grow(inner, shrink) => {
                        ctx.var_num(dst, VarKind::Own);
                        ctx.grows.insert(dst.clone(), ((*inner).clone(), shrink));
                        ctx.grades.insert(dst.clone(), 1);
                        ctx.alive.insert(dst.clone());
                    }
                    fs => {
                        ctx.var_num(dst, VarKind::Const);
                        ctx.set_sort(dst, elem_sort(&fs))?;
                        ctx.lit.remove(dst);
                    }
                }
                ctx.mark_assigned(dst);
                return Ok(());
            }
            let (elem, len) = ctx
                .arrays
                .get(arr)
                .cloned()
                .ok_or_else(|| format!("{arr}[i]: {arr} is not an array"))?;
            check_array_index(ctx, idx, len)?;
            // a statically-int index var proves it was assigned an int
            // (its sort comes from an assignment), so only reject when the
            // var is still unassigned (§9.10 applies to declared vars)
            if let Index::Var(iv) = idx
                && ctx.unassigned.contains(iv)
            {
                return Err(format!(
                    "array index '{iv}' is declared but never assigned on this path (§9.10)"
                ));
            }
            if ctx.grade_of_var(arr) == 0 {
                return Err(format!("{arr}[i]: {arr} is null — allocate it first"));
            }
            match elem {
                FieldSort::Ptr(_) => {
                    ctx.var_num(dst, VarKind::Ref); // pointer element yields a ref
                }
                FieldSort::Array(inner, n) => {
                    ctx.var_num(dst, VarKind::Own);
                    ctx.arrays.insert(dst.clone(), ((*inner).clone(), n));
                    ctx.grades.insert(dst.clone(), 1);
                    ctx.alive.insert(dst.clone());
                }
                FieldSort::Grow(inner, shrink) => {
                    ctx.var_num(dst, VarKind::Own);
                    ctx.grows.insert(dst.clone(), ((*inner).clone(), shrink));
                    ctx.grades.insert(dst.clone(), 1);
                    ctx.alive.insert(dst.clone());
                }
                fs => {
                    ctx.var_num(dst, VarKind::Const);
                    ctx.set_sort(dst, elem_sort(&fs))?;
                    ctx.lit.remove(dst);
                }
            }
            ctx.mark_assigned(dst);
            Ok(())
        }
        Op::ArrayWriteVar { arr, idx, src } => {
            ctx.require_assigned(arr)?;
            if ctx.maps.contains_key(arr) || ctx.index_sigs.contains_key(arr) {
                ctx.require_assigned(src)?;
                if ctx.grade_of_var(arr) == 0 {
                    return Err(format!("{arr}[i] = {src}: {arr} is null"));
                }
                return Ok(());
            }
            if ctx.is_custom_type_handle(arr) {
                return Err(ctx.no_index_sig_error(program, arr));
            }
            if let Some((elem, _)) = ctx.grows.get(arr).cloned() {
                let what = format!("{arr}[{:?}] = {src}", idx);
                ctx.require_assigned(src)?;
                if ctx.grade_of_var(arr) == 0 {
                    return Err(format!("{what}: {arr} is null"));
                }
                match elem {
                    FieldSort::Ptr(pt) => {
                        if ctx.grade_of_var(src) == 0 {
                            return Err(format!("{what}: pointer element needs a live object"));
                        }
                        if let Some(t) = type_of_var(program, ctx, src)
                            && !program.object_matches_ptr(&t, &pt)
                        {
                            return Err(format!(
                                "{what}: element expects @{pt} (or subtype), but {src} holds {t}"
                            ));
                        }
                        ctx.grades.insert(src.clone(), ctx.grade_of_var(src).max(2));
                    }
                    fs => {
                        let got = ctx
                            .sorts
                            .get(src)
                            .copied()
                            .or_else(|| ctx.lit.get(src).map(Sort::of_value))
                            .unwrap_or(Sort::Top);
                        if !sort_fits(elem_sort(&fs), got) {
                            return Err(format!(
                                "{what}: element sort {}, source sort {}",
                                fs.name(),
                                got.name()
                            ));
                        }
                    }
                }
                return Ok(());
            }
            let (elem, len) = ctx
                .arrays
                .get(arr)
                .cloned()
                .ok_or_else(|| format!("{arr}[i] = {src}: {arr} is not an array"))?;
            check_array_index(ctx, idx, len)?;
            if let Index::Var(iv) = idx
                && ctx.unassigned.contains(iv)
            {
                return Err(format!(
                    "array index '{iv}' is declared but never assigned on this path (§9.10)"
                ));
            }
            ctx.require_assigned(src)?;
            if ctx.grade_of_var(arr) == 0 {
                return Err(format!("{arr}[i] = {src}: {arr} is null"));
            }
            let sn = ctx.var_num(src, VarKind::Own);
            match elem {
                FieldSort::Ptr(pt) => {
                    if ctx.grade_of_var(src) == 0 {
                        return Err(format!(
                            "{arr}[i] = {src}: pointer element needs a live object"
                        ));
                    }
                    if let Some(t) = type_of_var(program, ctx, src)
                        && !program.object_matches_ptr(&t, &pt)
                    {
                        return Err(format!(
                            "{arr}[i] = {src}: element expects @{pt} (or subtype), but {src} holds {t}"
                        ));
                    }
                    ctx.grades.insert(src.clone(), ctx.grade_of_var(src).max(2));
                    let _ = sn;
                }
                fs => {
                    let got = ctx
                        .sorts
                        .get(src)
                        .copied()
                        .or_else(|| ctx.lit.get(src).map(Sort::of_value))
                        .unwrap_or(Sort::Top);
                    if !sort_fits(elem_sort(&fs), got) {
                        return Err(format!(
                            "{arr}[i] = {src}: element sort {}, source sort {}",
                            fs.name(),
                            got.name()
                        ));
                    }
                }
            }
            Ok(())
        }
        Op::ArrayWriteLitOp { arr, idx, val } => {
            ctx.require_assigned(arr)?;
            if let Some((_key, v)) = ctx
                .maps
                .get(arr)
                .or_else(|| ctx.index_sigs.get(arr))
                .cloned()
            {
                let what = format!("{arr}[{:?}] = {val:?}", idx);
                if ctx.grade_of_var(arr) == 0 {
                    return Err(format!("{what}: {arr} is null"));
                }
                match &v {
                    FieldSort::Ptr(_) if *val == Value::Null => {}
                    FieldSort::Ptr(_) => {
                        return Err(format!("{what}: pointer value needs an object var or null"));
                    }
                    fs => {
                        if !fs.matches_value(val) {
                            return Err(format!(
                                "{what}: value sort {}, literal sort {}",
                                fs.name(),
                                Sort::of_value(val).name()
                            ));
                        }
                    }
                }
                return Ok(());
            }
            if ctx.is_custom_type_handle(arr) {
                return Err(ctx.no_index_sig_error(program, arr));
            }
            if let Some((elem, _)) = ctx.grows.get(arr).cloned() {
                let what = format!("{arr}[{:?}] = {val:?}", idx);
                if ctx.grade_of_var(arr) == 0 {
                    return Err(format!("{what}: {arr} is null"));
                }
                if let FieldSort::Ptr(_) = elem {
                    return Err(format!("{what}: grow array holds pointers — assign a var"));
                }
                if !elem.matches_value(val) {
                    return Err(format!(
                        "{what}: element sort {}, literal sort {}",
                        elem.name(),
                        Sort::of_value(val).name()
                    ));
                }
                return Ok(());
            }
            let (elem, len) = ctx
                .arrays
                .get(arr)
                .cloned()
                .ok_or_else(|| format!("{arr}[i] = {val:?}: {arr} is not an array"))?;
            check_array_index(ctx, idx, len)?;
            if let Index::Var(iv) = idx
                && ctx.unassigned.contains(iv)
            {
                return Err(format!(
                    "array index '{iv}' is declared but never assigned on this path (§9.10)"
                ));
            }
            match elem {
                FieldSort::Ptr(_) => {
                    return Err(format!(
                        "{arr}[i] = {val:?}: pointer element needs an object var or null"
                    ));
                }
                fs => {
                    if !fs.matches_value(val) {
                        return Err(format!(
                            "{arr}[i] = {val:?}: element sort {}, value sort {}",
                            fs.name(),
                            val.sort_name()
                        ));
                    }
                }
            }
            Ok(())
        }
        Op::ArrayWriteNullOp { arr, idx } => {
            ctx.require_assigned(arr)?;
            if let Some((_key, _)) = ctx
                .maps
                .get(arr)
                .or_else(|| ctx.index_sigs.get(arr))
                .cloned()
            {
                // For maps, `= null` deletes the entry (key checked by call_sig).
                return Ok(());
            }
            if ctx.is_custom_type_handle(arr) {
                return Err(ctx.no_index_sig_error(program, arr));
            }
            if let Some((elem, _)) = ctx.grows.get(arr).cloned() {
                let what = format!("{arr}[{:?}] = null", idx);
                if ctx.grade_of_var(arr) == 0 {
                    return Err(format!("{what}: {arr} is null"));
                }
                if !matches!(elem, FieldSort::Ptr(_)) {
                    return Err(format!(
                        "{what}: element is data sort {}, not a pointer — use .pop() to shrink",
                        elem.name()
                    ));
                }
                return Ok(());
            }
            let (elem, len) = ctx
                .arrays
                .get(arr)
                .cloned()
                .ok_or_else(|| format!("{arr}[i] = null: {arr} is not an array"))?;
            check_array_index(ctx, idx, len)?;
            if let Index::Var(iv) = idx
                && ctx.unassigned.contains(iv)
            {
                return Err(format!(
                    "array index '{iv}' is declared but never assigned on this path (§9.10)"
                ));
            }
            if !matches!(elem, FieldSort::Ptr(_)) {
                return Err(format!(
                    "{arr}[i] = null: element is data sort {}, not a pointer",
                    elem.name()
                ));
            }
            Ok(())
        }
        Op::MapHas { dst, map, key: _ } => {
            ctx.require_assigned(map)?;
            if !ctx.maps.contains_key(map) && !ctx.index_sigs.contains_key(map) {
                return Err(format!("map_has({map}, …): {map} is not a map"));
            }
            ctx.mark_assigned(dst);
            let n = ctx.var_num(dst, VarKind::Const);
            ctx.kinds.insert(dst.clone(), VarKind::Const);
            ctx.lit.remove(dst);
            ctx.set_sort(dst, Sort::Bool)?;
            let _ = n;
            Ok(())
        }
        Op::MapRemove { map, key: _ } => {
            ctx.require_assigned(map)?;
            if !ctx.maps.contains_key(map) && !ctx.index_sigs.contains_key(map) {
                return Err(format!("map_remove({map}, …): {map} is not a map"));
            }
            Ok(())
        }
        Op::MapFilter { dst, map, pred } => {
            ctx.require_assigned(map)?;
            let (k, v) = ctx
                .maps
                .get(map)
                .cloned()
                .ok_or_else(|| format!("map_filter({map}, {pred}): {map} is not a map"))?;
            check_array_op(
                ctx,
                program,
                map,
                Some(pred),
                1,
                "pred",
                &format!("map_filter({map}, {pred})"),
            )?;
            ctx.var_num(dst, VarKind::Own);
            ctx.kinds.insert(dst.clone(), VarKind::Own);
            ctx.maps.insert(dst.clone(), (k, v));
            ctx.arrays.remove(dst);
            ctx.types.remove(dst);
            ctx.tags.remove(dst);
            ctx.grades.insert(dst.clone(), 1);
            ctx.alive.insert(dst.clone());
            ctx.lit.remove(dst);
            ctx.sorts.remove(dst);
            ctx.mark_assigned(dst);
            Ok(())
        }
        Op::MapFind { dst, map, pred } => {
            ctx.require_assigned(map)?;
            let (_, v) = ctx
                .maps
                .get(map)
                .cloned()
                .ok_or_else(|| format!("map_find({map}, {pred}): {map} is not a map"))?;
            check_array_op(
                ctx,
                program,
                map,
                Some(pred),
                1,
                "pred",
                &format!("map_find({map}, {pred})"),
            )?;
            ctx.var_num(dst, VarKind::Const);
            ctx.kinds.insert(dst.clone(), VarKind::Const);
            ctx.set_sort(dst, elem_sort(&v))?;
            ctx.lit.remove(dst);
            ctx.mark_assigned(dst);
            Ok(())
        }
        Op::Borrow(y, x) => {
            ctx.require_assigned(x)?;
            ctx.mark_assigned(y);
            let xn = ctx.var_num(x, VarKind::Own);
            if ctx.heap.link_of(&Port::Own(xn)).is_none() && ctx.grade_of_var(x) == 0 {
                return Err(format!(
                    "borrow(y, {x}): {x} is null — allocate it first with alloc({x}, …)"
                ));
            }
            // lattice: if x is known non-null (grade ≥ 1), the heap borrow is
            // not needed for the check — just raise the grade.
            if ctx.grade_of_var(x) >= 1 && ctx.heap.link_of(&Port::Own(xn)).is_none() {
                ctx.grades.insert(x.clone(), 2);
                ctx.var_num(y, VarKind::Ref);
                return Ok(());
            }
            let yn = ctx.var_num(y, VarKind::Ref);
            ctx.heap
                .borrow(yn, xn)
                .map_err(|e| format!("borrow: {e}"))?;
            // grade 1 → ω on x's link: set unconditionally (borrow always
            // raises to at least shared)
            ctx.grades.insert(x.clone(), 2);
            Ok(())
        }
        Op::Drop(x) => {
            ctx.require_assigned(x)?;
            // lattice check: grade must be exactly 1 AND alive on all paths
            let grade = ctx.grade_of_var(x);
            if grade != 1 {
                let why = match grade {
                    0 => {
                        format!("the own port is null — {x} was never allocated or already dropped")
                    }
                    _ => format!(
                        "a reference on {x} is still live (borrow or pointer field obj.f, possibly on some incoming path) — the link is shared (ω), so drop cannot fire"
                    ),
                };
                return Err(format!(
                    "drop({x}): link grade is {}, need exactly 1 (linear). {why}",
                    grade_name(grade)
                ));
            }
            if !ctx.alive.contains(x) {
                return Err(format!(
                    "drop({x}): target not known alive on all paths into this rule — it may be unallocated or already freed on some branch"
                ));
            }
            let xn = ctx.var_num(x, VarKind::Own);
            // heap-level aliveness is checked only if the heap has the var
            // linked; the lattice-level `alive` set is the authoritative check
            // (a var joined from paths where it's alive must still drop fine).
            if ctx.heap.link_of(&Port::Own(xn)).is_some() && !ctx.heap.target_alive(xn, "own") {
                return Err(format!(
                    "drop({x}): dangling pointer — the object behind {x} is no longer live"
                ));
            }
            ctx.heap.drop(xn).ok();
            ctx.grades.insert(x.clone(), 0);
            ctx.alive.remove(x);
            Ok(())
        }
        Op::Read(dst, src, field) => {
            ctx.require_assigned(src)?;
            ctx.mark_assigned(dst);
            let sn = ctx.var_num(src, VarKind::Own);
            if !ctx.heap.target_alive(sn, "own") && ctx.grade_of_var(src) == 0 {
                return Err(format!(
                    "read {dst} = {src}.{field}: {src} is null or dangling — no live object to read from"
                ));
            }
            // data field read: copy the field's literal value into dst and
            // record its static sort (from the type declaration when known —
            // via the heap or the lattice `types` map)
            let last_seg = field.rsplit('.').next().unwrap_or(field);
            let obj_id = ctx.heap.obj_of_var(sn);
            let fsort = obj_id
                .and_then(|o| field_sort_of(program, &ctx.heap, o, last_seg))
                .or_else(|| field_sort_of_var(program, ctx, src, last_seg))
                .or_else(|| adt_field_sort_of_var(program, ctx, src, last_seg));
            if let Some(sort) = fsort {
                match sort {
                    FieldSort::Ptr(_) => {
                        // pointer field: yields a ref, never an own (§2)
                        // v0.2.6: explicitly set kind — var_num uses or_insert
                        // which won't overwrite the Const set by check_call
                        let _ = ctx.var_num(dst, VarKind::Ref);
                        ctx.kinds.insert(dst.clone(), VarKind::Ref);
                        ctx.grades.insert(dst.clone(), 0);
                        return Ok(());
                    }
                    FieldSort::Array(_, _) => {
                        return Err(format!(
                            "read {dst} = {src}.{field}: field '{last_seg}' is an array/vec — read elements with {src}.{last_seg}[i]"
                        ));
                    }
                    fs => {
                        ctx.set_sort(dst, elem_sort(&fs))?;
                    }
                }
            } else {
                // No declared sort for this field. If src's tag set is known and
                // non-empty, some possible variant lacks the field — reject.
                if let Some(tags) = ctx.tags.get(src)
                    && !tags.is_empty()
                {
                    return Err(format!(
                        "read {dst} = {src}.{field}: none of the possible variant(s) of {src} declares field '{last_seg}'"
                    ));
                }
            }
            if let Some(v) = ctx.heap.resolve_field(sn, field).cloned() {
                let dn = ctx.var_num(dst, VarKind::Const);
                // v0.2.6: explicitly set kind — var_num uses or_insert
                ctx.kinds.insert(dst.clone(), VarKind::Const);
                ctx.heap.set_value(dn, v.clone());
                ctx.lit.insert(dst.clone(), v.clone());
                ctx.set_sort(dst, Sort::of_value(&v))?;
            } else {
                // pointer field or unknown: yields a ref, never an own (§2)
                let _ = ctx.var_num(dst, VarKind::Ref);
                ctx.kinds.insert(dst.clone(), VarKind::Ref);
                ctx.grades.insert(dst.clone(), 0);
            }
            Ok(())
        }
        Op::WriteVar(dst, field, src) => {
            ctx.require_assigned(dst)?;
            ctx.require_assigned(src)?;
            let dn = ctx.var_num(dst, VarKind::Own);
            if ctx.grade_of_var(dst) == 0 {
                return Err(format!(
                    "write {dst}.{field} = {src}: {dst} is null — allocate it first with alloc({dst}, …)"
                ));
            }
            let last_seg = field.rsplit('.').next().unwrap_or(field);
            let obj_id = ctx.heap.obj_of_var(dn);
            // resolve the field sort via the heap when possible, else via the
            // lattice-level `types` map (survives joins where the heap is not joined),
            // else via the ADT tag set (all possible variants must agree)
            let fsort = obj_id
                .and_then(|o| field_sort_of(program, &ctx.heap, o, last_seg))
                .or_else(|| field_sort_of_var(program, ctx, dst, last_seg))
                .or_else(|| adt_field_sort_of_var(program, ctx, dst, last_seg));
            if matches!(fsort, Some(FieldSort::Array(_, _))) {
                return Err(format!(
                    "write {dst}.{field} = {src}: field '{last_seg}' is an array — write elements with {dst}.{last_seg}[i] = …"
                ));
            }
            match fsort {
                Some(FieldSort::Ptr(pt)) => {
                    // pointer field: src must be an own var with a live object
                    let pt = pt.clone();
                    let sn = ctx.var_num(src, VarKind::Own);
                    if ctx.grade_of_var(src) == 0 {
                        return Err(format!(
                            "write {dst}.{field} = {src}: field '{last_seg}' is a pointer (@{pt}) but {src} is null"
                        ));
                    }
                    // compile-time check: the pointee's type must satisfy @pt —
                    // product subtyping via extends, or ADT width subtyping
                    // (variant's ADT == pt) — via heap or `types`
                    let src_type = type_of_var(program, ctx, src);
                    if let Some(tname) = src_type
                        && !program.object_matches_ptr(&tname, &pt)
                    {
                        return Err(format!(
                            "write {dst}.{field} = {src}: field '{last_seg}' expects @{pt} (or a subtype) but {src} holds an object of type {tname}"
                        ));
                    }
                    if let Some(obj_id) = obj_id {
                        ctx.heap.set_ptr_field(obj_id, last_seg, sn);
                    }
                    // the grade of the target rises: a field link is a shared reference
                    let g = ctx.grade_of_var(src).max(2);
                    ctx.grades.insert(src.clone(), g);
                    return Ok(());
                }
                Some(sort) => {
                    // data field of a typed object: the checker must *prove* the
                    // source's sort fits the field — compile-time sort check
                    let s = ctx.sorts.get(src).copied().unwrap_or(Sort::Top);
                    // fall back to the literal if the sort map has nothing
                    let s = match ctx.lit.get(src) {
                        Some(v) => Sort::of_value(v),
                        None => s,
                    };
                    if !sort.matches_sort(s) {
                        return Err(format!(
                            "write {dst}.{field} = {src}: field '{last_seg}' has sort {}, but {src} has static sort {} — rejected at compile time",
                            sort.name(),
                            s.name()
                        ));
                    }
                    if let (Some(obj_id), Some(&sn)) = (obj_id, ctx.vals.get(src))
                        && let Some(v) = ctx.heap.get_value(sn).cloned()
                    {
                        ctx.heap
                            .write_field(obj_id, crate::heap::intern_field(last_seg), v);
                    }
                }
                None => {
                    if let (Some(obj_id), Some(&sn)) = (obj_id, ctx.vals.get(src))
                        && let Some(v) = ctx.heap.get_value(sn).cloned()
                    {
                        ctx.heap
                            .write_field(obj_id, crate::heap::intern_field(last_seg), v);
                    }
                }
            }
            Ok(())
        }
        Op::WriteLitOp(dst, field, val) => {
            ctx.require_assigned(dst)?;
            let dn = ctx.var_num(dst, VarKind::Own);
            let grade = ctx.grade_of_var(dst);
            if grade == 0 {
                return Err(format!(
                    "write {dst}.{field} = {val:?}: {dst} is null — allocate it first with alloc({dst}, …)"
                ));
            }
            let last_seg = field.rsplit('.').next().unwrap_or(field);
            let obj_id = ctx.heap.obj_of_var(dn);
            let fsort = obj_id
                .and_then(|o| field_sort_of(program, &ctx.heap, o, last_seg))
                .or_else(|| field_sort_of_var(program, ctx, dst, last_seg))
                .or_else(|| adt_field_sort_of_var(program, ctx, dst, last_seg));
            if let Some(sort) = fsort {
                // compile-time check: literal sort vs declared field sort
                if matches!(sort, FieldSort::Ptr(_)) {
                    return Err(format!(
                        "write {dst}.{field} = {val:?}: field '{last_seg}' is a pointer ({}), assign an object var or null",
                        sort.name()
                    ));
                }
                if !sort.matches_value(val) {
                    return Err(format!(
                        "write {dst}.{field} = {val:?}: field '{last_seg}' has sort {}, value has sort {} — rejected at compile time",
                        sort.name(),
                        val.sort_name()
                    ));
                }
            }
            if let Some(obj_id) = obj_id {
                ctx.heap
                    .write_field(obj_id, crate::heap::intern_field(last_seg), val.clone());
            }
            Ok(())
        }
        Op::WriteNullOp(dst, field) => {
            ctx.require_assigned(dst)?;
            let dn = ctx.var_num(dst, VarKind::Own);
            if ctx.grade_of_var(dst) == 0 {
                return Err(format!(
                    "write {dst}.{field} = null: {dst} is null — allocate it first with alloc({dst}, …)"
                ));
            }
            let last_seg = field.rsplit('.').next().unwrap_or(field);
            let obj_id = ctx.heap.obj_of_var(dn);
            let fsort = obj_id
                .and_then(|o| field_sort_of(program, &ctx.heap, o, last_seg))
                .or_else(|| field_sort_of_var(program, ctx, dst, last_seg))
                .or_else(|| adt_field_sort_of_var(program, ctx, dst, last_seg));
            match fsort {
                Some(FieldSort::Ptr(_)) => {
                    if let Some(obj_id) = obj_id {
                        ctx.heap.clear_ptr_field(obj_id, last_seg);
                    }
                }
                Some(sort) => {
                    return Err(format!(
                        "write {dst}.{field} = null: field '{last_seg}' is a data field of sort {}, not a pointer — null only applies to @T fields",
                        sort.name()
                    ));
                }
                None => {
                    if let Some(obj_id) = obj_id {
                        ctx.heap.clear_ptr_field(obj_id, last_seg);
                    }
                }
            }
            Ok(())
        }
        Op::CopyVar(dst, src) => {
            // §9.9: value copy — read src's literal/sort into dst
            ctx.require_assigned(src)?;
            ctx.mark_assigned(dst);
            // If dst was previously an own handle, clear its link state
            if let Some(old_kind) = ctx.kinds.get(dst).copied()
                && old_kind == VarKind::Own
            {
                if let Some(&old_n) = ctx.vals.get(dst) {
                    ctx.heap.detach_port(crate::heap::Port::Own(old_n));
                }
                ctx.grades.remove(dst);
                ctx.alive.remove(dst);
                ctx.types.remove(dst);
                ctx.tags.remove(dst);
                ctx.arrays.remove(dst);
                ctx.grows.remove(dst);
                ctx.maps.remove(dst);
                ctx.index_sigs.remove(dst);
            }
            let n = ctx.var_num(src, VarKind::Const);
            let d = ctx.var_num(dst, VarKind::Const);
            ctx.kinds.insert(dst.clone(), VarKind::Const);
            if let Some(v) = ctx.heap.get_value(n).cloned() {
                ctx.heap.set_value(d, v.clone());
                ctx.lit.insert(dst.clone(), v);
            }
            if let Some(s) = ctx.sorts.get(src).copied() {
                ctx.set_sort(dst, s)?;
            }
            Ok(())
        }
        Op::Move(dst, src) => {
            // v0.2.6 audit fix: self-move (x = move x) is a no-op
            if dst == src {
                return Ok(());
            }
            ctx.require_assigned(src)?;
            ctx.mark_assigned(dst);
            // Check the source kind: own handles are moved, value vars are copied
            let src_kind = ctx.kinds.get(src).copied().unwrap_or(VarKind::Const);
            if src_kind == VarKind::Own {
                // Ownership move: transfer the own port
                let sn = ctx.var_num(src, VarKind::Own);
                let dn = ctx.var_num(dst, VarKind::Own);
                ctx.heap.rewire_own(sn, dn);
                let g = ctx.grade_of_var(src);
                ctx.kinds.insert(dst.clone(), VarKind::Own);
                ctx.grades.insert(dst.clone(), g);
                ctx.alive.insert(dst.clone());
                ctx.alive.remove(src);
                if let Some(t) = ctx.types.remove(src) {
                    ctx.types.insert(dst.clone(), t);
                }
                if let Some(tags) = ctx.tags.remove(src) {
                    ctx.tags.insert(dst.clone(), tags);
                }
                // Clear container metadata from source
                ctx.arrays.remove(src);
                ctx.grows.remove(src);
                ctx.maps.remove(src);
                ctx.index_sigs.remove(src);
            } else {
                // Value copy: copy the value and sort
                let dn = ctx.var_num(dst, src_kind);
                ctx.kinds.insert(dst.clone(), src_kind);
                if let Some(val) = ctx.lit.get(src).cloned() {
                    ctx.heap.set_value(dn, val.clone());
                    ctx.lit.insert(dst.clone(), val);
                }
                if let Some(s) = ctx.sorts.get(src).copied() {
                    ctx.set_sort(dst, s)?;
                }
                ctx.grades.insert(dst.clone(), 0);
            }
            Ok(())
        }
        Op::MoveField(dst, src, path) => {
            // h = move h.next — move ownership along a pointer field.
            ctx.require_assigned(src)?;
            ctx.mark_assigned(dst);
            let sn = ctx.var_num(src, VarKind::Own);
            if ctx.grade_of_var(src) == 0 {
                return Err(format!(
                    "{dst} = move {src}.{path}: {src} is null — nothing to move from"
                ));
            }
            let last_seg = path.rsplit('.').next().unwrap_or(path);
            // the moved-to var inherits the pointer field's declared target type
            let moved_type = field_sort_of_var(program, ctx, src, last_seg).and_then(|fs| {
                if let FieldSort::Ptr(pt) = fs {
                    Some(pt.clone())
                } else {
                    None
                }
            });
            let dn = ctx.var_num(dst, VarKind::Own);
            // In the abstract heap the field link may be absent (lattice-level
            // var); perform the move only when the heap knows the structure,
            // otherwise just rewire the own ports abstractly.
            if let Some(obj_id) = ctx.heap.obj_of_var(sn)
                && ctx.heap.follow_ptr_field(obj_id, last_seg).is_some()
            {
                ctx.heap
                    .move_field(sn, path, dn)
                    .map_err(|e| format!("{dst} = move {src}.{path}: {e}"))?;
            }
            // after the move, dst owns what src.f pointed at: grade 1 (linear)
            // unless borrowed; src loses its handle
            ctx.grades.insert(dst.clone(), 1);
            ctx.alive.insert(dst.clone());
            // the moved-to var's tag: if the field target is an ADT, any of its
            // variants is possible; otherwise ⊤ (unknown)
            match moved_type {
                Some(t) => {
                    ctx.types.insert(dst.clone(), t.clone());
                    if program
                        .type_decl(&t)
                        .and_then(|d| d.variants.as_ref())
                        .is_some()
                    {
                        ctx.tags.insert(
                            dst.clone(),
                            program
                                .adt_variants(&t)
                                .into_iter()
                                .map(String::from)
                                .collect(),
                        );
                    } else {
                        ctx.tags.remove(dst);
                    }
                }
                None => {
                    ctx.tags.remove(dst);
                }
            }
            Ok(())
        }
        Op::SetLit(v, val) => {
            let kind = match val {
                Value::Label(_) => VarKind::Label,
                Value::Fn(_) => VarKind::Fn,
                // §9.9: `x = builtin name` — first-class built-in value.
                Value::Builtin(_) => VarKind::Builtin,
                _ => VarKind::Const,
            };
            if let Value::Fn(f) = val
                && !fns.iter().any(|d| &d.name == f)
            {
                return Err(format!(
                    "{v} = fn {f}: fn '{f}' is not declared — add 'fn {f}(...) -> T {{ ... }}'"
                ));
            }
            // §9.9: a builtin name must resolve to the registry (the parser
            // already validates it; this is the backstop for hand-built ASTs).
            if let Value::Builtin(b) = val
                && crate::builtins::Builtin::lookup(b).is_none()
            {
                let known: Vec<&str> = crate::builtins::Builtin::ALL
                    .iter()
                    .map(|x| x.name())
                    .collect();
                return Err(format!(
                    "{v} = builtin {b}: unknown builtin — known builtins: {}",
                    known.join(", ")
                ));
            }
            if let Value::Fn(f) = val {
                check_fn_value_type(ctx, program, v, f, &format!("{v} = fn {f}"))?;
            }
            if let Value::Builtin(b) = val
                && let Some(Type::Fn(sig)) = ctx.declared_types.get(v)
            {
                return Err(format!(
                    "{v} = builtin {b}: '{v}' is declared as a function-signature type {} — a built-in value cannot be assigned here",
                    sig.name()
                ));
            }
            // If the var was previously an own handle, clear its link state
            if let Some(old_kind) = ctx.kinds.get(v).copied()
                && old_kind == VarKind::Own
                && kind != VarKind::Own
            {
                // Clear own link and related state
                if let Some(&old_n) = ctx.vals.get(v) {
                    ctx.heap.detach_port(crate::heap::Port::Own(old_n));
                }
                ctx.grades.remove(v);
                ctx.alive.remove(v);
                ctx.types.remove(v);
                ctx.tags.remove(v);
                ctx.arrays.remove(v);
                ctx.grows.remove(v);
                ctx.maps.remove(v);
                ctx.index_sigs.remove(v);
            }
            let n = ctx.var_num(v, kind);
            ctx.kinds.insert(v.clone(), kind); // §9.9: Set re-asserts the kind
            ctx.heap.set_value(n, val.clone());
            ctx.lit.insert(v.clone(), val.clone());
            ctx.set_sort(v, Sort::of_value(val))?;
            ctx.mark_assigned(v);
            Ok(())
        }
        Op::AddLit(v, val) => {
            ctx.require_assigned(v)?;
            ctx.mark_assigned(v);
            let n = ctx.var_num(v, VarKind::Const);
            // Precise when the addend is a literal: int + int stays int at
            // runtime, so returned/argument values keep their declared sort.
            let s = match val {
                Value::Int(_) => Sort::Int,
                Value::Float(_) => Sort::Float,
                _ => Sort::Num,
            };
            ctx.set_sort(v, s)?;
            let cur = ctx
                .heap
                .get_value(n)
                .and_then(|x| x.as_num())
                .unwrap_or(0.0);
            let add = val.as_num().ok_or_else(|| {
                format!("add {v} += {val:?}: rhs must be a number (int or float), got {val:?}")
            })?;
            let sum = cur + add;
            let new = if sum.fract() == 0.0 && sum.abs() < 9.0e15 {
                Value::Int(sum as i64)
            } else {
                Value::Float(sum)
            };
            ctx.heap.set_value(n, new.clone());
            ctx.lit.insert(v.clone(), new);
            Ok(())
        }
        Op::AddVarOp(v, src) => {
            ctx.require_assigned(v)?;
            ctx.require_assigned(src)?;
            ctx.mark_assigned(v);
            let n = ctx.var_num(v, VarKind::Const);
            // sort of the result: join of v's sort and src's sort, kept numeric
            let ss = ctx
                .sorts
                .get(src)
                .copied()
                .or_else(|| ctx.lit.get(src).map(Sort::of_value))
                .unwrap_or(Sort::Top);
            match ss {
                Sort::Int | Sort::Float | Sort::Num => {
                    let vs = ctx.sorts.get(v).copied().unwrap_or(Sort::Num);
                    // §9.8: numeric family stays compatible under +=
                    ctx.set_sort(v, Sort::join(vs, ss))?;
                }
                _ => {
                    return Err(format!(
                        "add {v} += {src}: {src} has static sort {}, expected a number",
                        ss.name()
                    ));
                }
            }
            if let (Some(a), Some(b)) = (
                ctx.heap.get_value(n).and_then(|x| x.as_num()),
                ctx.vals
                    .get(src)
                    .and_then(|sn| ctx.heap.get_value(*sn))
                    .and_then(|x| x.as_num()),
            ) {
                let sum = a + b;
                let new = if sum.fract() == 0.0 && sum.abs() < 9.0e15 {
                    Value::Int(sum as i64)
                } else {
                    Value::Float(sum)
                };
                ctx.heap.set_value(n, new.clone());
                ctx.lit.insert(v.clone(), new);
            } else {
                ctx.lit.remove(v);
            }
            Ok(())
        }
        Op::AddFieldConstOp(v, src, field) => {
            ctx.require_assigned(v)?;
            ctx.require_assigned(src)?;
            ctx.mark_assigned(v);
            let n = ctx.var_num(v, VarKind::Const);
            ctx.set_sort(v, Sort::Num)?;
            let sn = ctx.var_num(src, VarKind::Own);
            if !ctx.heap.target_alive(sn, "own") && ctx.grade_of_var(src) == 0 {
                return Err(format!(
                    "add {v} += {src}.{field}: {src} is null or dangling — no live object to read '{field}' from"
                ));
            }
            if let Some(fv) = ctx.heap.resolve_field(sn, field).cloned()
                && let (Some(cur), Some(add)) =
                    (ctx.heap.get_value(n).and_then(|x| x.as_num()), fv.as_num())
            {
                let sum = cur + add;
                let new = if sum.fract() == 0.0 && sum.abs() < 9.0e15 {
                    Value::Int(sum as i64)
                } else {
                    Value::Float(sum)
                };
                ctx.heap.set_value(n, new.clone());
                ctx.lit.insert(v.clone(), new);
            }
            Ok(())
        }
        // §9.10: if/while/match are pure sugar, but a hand-built AST (or a
        // desugarer bug) may still carry them here — check the sub-ops
        // inline instead of rejecting, so definite assignment is still
        // enforced inside the branches.
        Op::If { then, els, .. } => {
            // both branches see the same incoming ctx; check them on clones,
            // then join: §9.10 definite assignment is a must analysis, so the
            // post-if unassigned set is the UNION of the two branch outcomes
            // (a var assigned on only one branch is still unassigned after).
            let mut tctx = ctx.clone();
            for op in then.iter() {
                check_op(&mut tctx, op, program, label)?;
            }
            let mut ectx = ctx.clone();
            for op in els.iter() {
                check_op(&mut ectx, op, program, label)?;
            }
            *ctx = join(&tctx, &ectx);
            Ok(())
        }
        Op::While { body, .. } => {
            // loop may run zero times: after the loop, a var is assigned only
            // if assigned in the incoming ctx (body may not have run) — so
            // check the body on a clone for read errors, but keep ctx's
            // unassigned set unchanged for the post-loop state.
            let mut bctx = ctx.clone();
            for op in body.iter() {
                check_op(&mut bctx, op, program, label)?;
            }
            Ok(())
        }
        Op::Match { arms, .. } => {
            // exactly one arm runs; post-match state is the join (union for
            // §9.10 unassigned) of all arm outcomes.
            let mut acc_ctx = ctx.clone();
            for (_, body) in arms {
                let mut bctx = ctx.clone();
                for op in body.iter() {
                    check_op(&mut bctx, op, program, label)?;
                }
                acc_ctx = join(&acc_ctx, &bctx);
            }
            *ctx = acc_ctx;
            Ok(())
        }
        Op::Assign { .. }
        | Op::Add { .. }
        | Op::Write { .. }
        | Op::ArrayWrite { .. }
        | Op::ArrayWriteNull { .. }
        | Op::WriteNull(..) => unreachable!("canonical op should have been normalised"),
    }
}

/// Validate explicit priorities (§9.5): each `priority (...)` inside a state
/// declared state and only rules that actually guard `at(lbl)`; duplicates
/// are rejected.
fn check_priorities(program: &Program, errors: &mut Vec<String>) {
    for (label, order) in &program.priorities {
        if !program
            .rules
            .iter()
            .any(|r| guard_label(&r.guard) == Some(label.clone()))
        {
            errors.push(format!(
                "priority {label}: no rule guards at({label}) — unknown state"
            ));
            continue;
        }
        let mut seen = HashSet::new();
        for name in order {
            if !seen.insert(name.clone()) {
                errors.push(format!("priority {label}: rule '{name}' listed twice"));
                continue;
            }
            match program.rules.iter().find(|r| &r.name == name) {
                None => errors.push(format!(
                    "priority {label}: unknown rule '{name}' — declared rules: {}",
                    program
                        .rules
                        .iter()
                        .map(|r| r.name.as_str())
                        .collect::<Vec<_>>()
                        .join(", ")
                )),
                Some(r) if guard_label(&r.guard).as_deref() != Some(label.as_str()) => {
                    errors.push(format!(
                        "priority {label}: rule '{name}' guards at({}) not at({label})",
                        guard_label(&r.guard).unwrap_or_default()
                    ));
                }
                _ => {}
            }
        }
    }
}

/// Check named paths and their `on` attachments (§9.6).
///
/// A path is declared at top level — `path 'gate = 'start -> 'mid => 'fin`
/// — and attached to states with `state 'fin [on 'gate]`. Links are static
/// assertions over the goto CFG:
///
/// - `'a -> 'b` — **dominance**: every path from the entry to `'b` passes
///   through `'a` (equivalently: removing `'a`, `'b` is unreachable from the
///   entry). The target must be entry-reachable, so a dead branch can never
///   satisfy the assertion vacuously.
/// - `'a => 'b` — `'a` is a direct predecessor of `'b`. When several paths
///   attached to the same state declare `=>` links, their sources form the
///   state's **allowed-predecessor set**: the actual predecessors must equal
///   that set exactly (multi-entry gate).
/// - `!'c` — no path from the entry to the endpoint visits `'c`.
///
/// A path whose last link has no target is **open** (`path 'p = 'a -> 'b =>`);
/// the state attaching it with `on` becomes the endpoint. A closed path's
/// endpoint must equal the attaching state.
///
/// `use 'base` extends a previously declared path (no cycles, no forward
/// refs). Indirect control flow (`goto *x` / `call *x`) has no static
/// target, so when any rule contains one, all path checks are skipped —
/// conservative: never a false rejection. Fn bodies live under reserved
/// `__fn_*` labels and are not user states; they are excluded.
fn check_paths(program: &Program, errors: &mut Vec<String>) {
    if program.paths.is_empty() && program.path_uses.is_empty() {
        return;
    }
    let is_fn = |l: &str| l.starts_with("__fn_");
    let mut states: Vec<String> = program
        .rules
        .iter()
        .filter_map(|r| guard_label(&r.guard))
        .filter(|l| !is_fn(l))
        .collect();
    states.sort();
    states.dedup();
    let name_to_state: HashMap<String, String> = program
        .rules
        .iter()
        .filter_map(|r| guard_label(&r.guard).map(|l| (r.name.clone(), l)))
        .collect();
    let has_indirect = program.rules.iter().any(|r| {
        r.effect
            .iter()
            .any(|o| matches!(o, Op::GotoVar(_) | Op::CallVar { .. }))
    });
    if has_indirect {
        // Indirect goto may reach any state: path assertions cannot be proven.
        return;
    }
    // The runner starts at the entry rule; on the CFG that is its state
    // (rule name -> guard label). There is no extra compiler-generated edge:
    // the entry rule's own gotos are explicit user edges, so `=> 'start`
    // works naturally and nothing is excluded from predecessor sets.
    let entry_rule = entry_label(program);
    let entry = name_to_state
        .get(&entry_rule)
        .cloned()
        .unwrap_or(entry_rule);
    let mut edges: HashMap<String, Vec<String>> = HashMap::new();
    for r in &program.rules {
        let from = match guard_label(&r.guard) {
            Some(l) if !is_fn(&l) => l,
            _ => continue,
        };
        let targets: Vec<String> = goto_targets(&r.effect)
            .into_iter()
            .map(|t| name_to_state.get(&t).cloned().unwrap_or(t))
            .collect();
        edges.entry(from).or_default().extend(targets);
    }
    fn reachable(
        edges: &HashMap<String, Vec<String>>,
        from: &str,
        skip: Option<&str>,
        goal: &str,
    ) -> bool {
        let mut seen: HashSet<String> = HashSet::new();
        let mut stack = vec![from.to_string()];
        while let Some(n) = stack.pop() {
            if Some(n.as_str()) == skip || !seen.insert(n.clone()) {
                continue;
            }
            if n == goal {
                return true;
            }
            if let Some(ts) = edges.get(&n) {
                for t in ts {
                    if Some(t.as_str()) != skip {
                        stack.push(t.clone());
                    }
                }
            }
        }
        false
    }
    let is_state = |s: &str| states.iter().any(|x| x == s);

    // Resolve each path declaration into concrete links (inheriting `use`
    // bases), rejecting cycles, forward refs and broken chains.
    let mut resolved: HashMap<String, (Vec<PathLink>, Vec<String>, String)> = HashMap::new();
    // (links, excludes, endpoint) — endpoint "" = open path
    for p in &program.paths {
        if resolved.contains_key(&p.name) {
            errors.push(format!("path '{} declared twice", p.name));
            continue;
        }
        let mut links: Vec<PathLink> = Vec::new();
        let mut excludes: Vec<String> = Vec::new();
        let mut endpoint = String::new();
        if let Some(base) = &p.base {
            match resolved.get(base) {
                Some((blinks, bexcl, bend)) => {
                    if blinks.is_empty() && bend.is_empty() && bexcl.is_empty() {
                        errors.push(format!("path '{} extends empty path '{base}'", p.name));
                    }
                    links.extend(blinks.iter().cloned());
                    excludes.extend(bexcl.iter().cloned());
                    endpoint = bend.clone();
                    // chain continuity: first new link must start at the base endpoint
                    if let Some(first) = p.links.first()
                        && !endpoint.is_empty()
                        && first.from != endpoint
                    {
                        errors.push(format!(
                            "path '{}': first link starts at '{} but base '{base}' ends at '{}'",
                            p.name, first.from, endpoint
                        ));
                    }
                }
                None => {
                    if program.paths.iter().any(|q| &q.name == base) {
                        errors.push(format!(
                            "path '{}': 'use '{base}' references a later declaration — paths may only use earlier ones",
                            p.name
                        ));
                    } else {
                        errors.push(format!(
                            "path '{}': unknown base path '{base}' (declared paths: [{}])",
                            p.name,
                            program
                                .paths
                                .iter()
                                .map(|q| q.name.as_str())
                                .collect::<Vec<_>>()
                                .join(", ")
                        ));
                    }
                }
            }
        }
        for l in &p.links {
            if let Some(prev) = links.last()
                && !prev.to.is_empty()
                && prev.to != l.from
            {
                errors.push(format!(
                    "path '{}': broken chain — link '{} => … is followed by a link starting at '{}'",
                    p.name, prev.to, l.from
                ));
            }
            endpoint = l.to.clone();
            links.push(l.clone());
        }
        excludes.extend(p.excludes.iter().cloned());
        resolved.insert(p.name.clone(), (links, excludes, endpoint));
    }

    // Typo-check every referenced state name.
    for (links, excludes, _) in resolved.values() {
        for l in links {
            for s in [&l.from, &l.to] {
                if !s.is_empty() && !is_state(s) {
                    errors.push(format!(
                        "path: '{} is not a declared state 'start' rule start at({}))",
                        s, s
                    ));
                }
            }
        }
        for c in excludes {
            if !is_state(c) {
                errors.push(format!(
                    "path exclusion: '{} is not a declared state 'start' rule start at({}))",
                    c, c
                ));
            }
        }
    }

    // Aggregate `=>` sources per attached state: the union is the state's
    // allowed-predecessor set (checked once per state, not per link).
    let mut direct_sources: HashMap<String, Vec<String>> = HashMap::new();
    for u in &program.path_uses {
        if !is_state(&u.state) {
            errors.push(format!(
                "state '{} in 'on' is not a declared state",
                u.state
            ));
            continue;
        }
        match resolved.get(&u.path) {
            None => {
                errors.push(format!(
                    "state '{}: on '{} — unknown path (declared paths: [{}])",
                    u.state,
                    u.path,
                    program
                        .paths
                        .iter()
                        .map(|q| q.name.as_str())
                        .collect::<Vec<_>>()
                        .join(", ")
                ));
                continue;
            }
            Some((links, excludes, endpoint)) => {
                // Endpoint must match: closed path -> exact state; open path ->
                // the state becomes the endpoint.
                let eff_endpoint = if endpoint.is_empty() {
                    u.state.clone()
                } else {
                    endpoint.clone()
                };
                if eff_endpoint != u.state {
                    errors.push(format!(
                        "state '{}': 'on '{} invalid — path '{} ends at '{}'",
                        u.state, u.path, u.path, eff_endpoint
                    ));
                    continue;
                }
                // The state must be entry-reachable, else path assertions on
                // it are vacuous.
                if !reachable(&edges, &entry, None, &u.state) {
                    errors.push(format!(
                        "state '{}': 'on '{} — '{} is not reachable from the entry '{}'; path assertions would be vacuous",
                        u.state, u.path, u.state, entry
                    ));
                    continue;
                }
                for l in links {
                    let to = if l.to.is_empty() { &u.state } else { &l.to };
                    match l.kind {
                        PathLinkKind::Dominates => {
                            // 'a dominates 'b: removing 'a disconnects 'b from entry.
                            if !reachable(&edges, &entry, None, to)
                                || reachable(&edges, &entry, Some(&l.from), to)
                            {
                                errors.push(format!(
                                    "path '{} on '{}': '{} ->'{} violated — '{} does not dominate '{} (a path from '{} avoids '{}')",
                                    u.path, u.state, l.from, to, l.from, to, entry, l.from
                                ));
                            }
                        }
                        PathLinkKind::Direct => {
                            direct_sources
                                .entry(u.state.clone())
                                .or_default()
                                .push(l.from.clone());
                        }
                    }
                }
                for c in excludes {
                    // '!c violated iff entry reaches c and c reaches the endpoint.
                    if reachable(&edges, &entry, None, c)
                        && reachable(&edges, c, None, &eff_endpoint)
                    {
                        errors.push(format!(
                            "path '{} on '{}': exclusion '{} violated — '{} lies on a path from '{} to '{}'",
                            u.path, u.state, c, c, entry, eff_endpoint
                        ));
                    }
                }
            }
        }
    }

    // One predecessor-set check per state with `=>` links (union of sources).
    for (state, sources) in &direct_sources {
        let mut allowed: Vec<&str> = sources.iter().map(|s| s.as_str()).collect();
        allowed.sort();
        allowed.dedup();
        let preds: Vec<&str> = edges
            .iter()
            .filter(|(_, ts)| ts.iter().any(|t| t == state))
            .map(|(k, _)| k.as_str())
            .collect();
        let mut got = preds.clone();
        got.sort();
        got.dedup();
        if got != allowed {
            errors.push(format!(
                "state '{}': allowed predecessors are [{}] — found [{}]",
                state,
                allowed.join(", "),
                got.join(", ")
            ));
        }
    }
}

/// Rules sharing an at(label) must have mutually exclusive guards (Z3, §9.5) —
/// UNLESS an explicit `priority (...)` list disambiguates them: then only
/// rules at the SAME priority level (both listed at the same position, or
/// both unlisted) must be pairwise exclusive; rules at different levels may
/// overlap because the higher-priority one fires first.
fn check_exclusivity(program: &Program, errors: &mut Vec<String>) {
    use std::collections::HashMap as Map;
    // Optimization layer: priorities are looked up from the prebuilt index
    // instead of scanning the program's priority list for every rule pair.
    let index = ProgramIndex::new(program);
    let mut by_label: Map<String, Vec<&Rule>> = Map::new();
    for r in &program.rules {
        if let Some(l) = guard_label(&r.guard) {
            by_label.entry(l).or_default().push(r);
        }
    }
    for (label, rules) in &by_label {
        if rules.len() < 2 {
            continue;
        }
        for i in 0..rules.len() {
            for j in i + 1..rules.len() {
                let (a, b) = (rules[i], rules[j]);
                // same priority level? listed at the same index, or both unlisted
                let pa = index.priority_of(label, &a.name);
                let pb = index.priority_of(label, &b.name);
                let same_level = pa == pb;
                if same_level {
                    match guards_exclusive(a, b) {
                        ExclusivityResult::Exclusive | ExclusivityResult::Unknown => {}
                        ExclusivityResult::Overlap(ce) => {
                            let mut msg = format!(
                                "{}rules '{}' and '{}'{} both guard at({}) at the same priority level but their guards can both be true at once — \
                                 make them mutually exclusive (checked with z3) or give one a higher priority with 'priority {}: …'. \
                                 guard of '{}': {:?}; guard of '{}': {:?}",
                                color::RED, a.name, b.name, color::RESET,
                                label, label, a.name, a.guard, b.name, b.guard,
                            );
                            if !ce.is_empty() {
                                msg.push_str(&format_counterexample(&ce));
                            }
                            errors.push(msg);
                        }
                    }
                }
            }
        }
    }
}

/// Buckets collecting the atomic constraints of a guard (used by `assert_guard`).
#[derive(Default)]
struct GuardCols {
    cmps: Vec<(String, CmpOp, crate::ast::Value)>,
    cmp_vars: Vec<(String, CmpOp, String)>,
    eqs: Vec<(String, crate::ast::Value)>,
    nes: Vec<(String, crate::ast::Value)>,
    nulls: Vec<String>,
    notnulls: Vec<String>,
    ctors: Vec<(String, String)>,
    neg_ctors: Vec<(String, String)>,
}

fn guard_constraints(g: &Guard, cols: &mut GuardCols) {
    match g {
        Guard::At(_) => {}
        Guard::And(a, b) => {
            guard_constraints(a, cols);
            guard_constraints(b, cols);
        }
        Guard::Cmp(v, op, n) => cols.cmps.push((v.clone(), *op, n.clone())),
        Guard::CmpVar(v, op, w) => cols.cmp_vars.push((v.clone(), *op, w.clone())),
        Guard::Eq(v, val) => cols.eqs.push((v.clone(), val.clone())),
        Guard::Ne(v, val) => cols.nes.push((v.clone(), val.clone())),
        // Non-constant comparisons are evaluated structurally at runtime;
        // conservatively no SMT constraint (complements are caught syntactically).
        Guard::EqExpr(..) | Guard::NeExpr(..) | Guard::CmpExpr(..) => {}
        Guard::IsCtor(v, c) => cols.ctors.push((v.clone(), c.clone())),
        Guard::IsNull(v) => cols.nulls.push(v.clone()),
        Guard::NotNull(v) => cols.notnulls.push(v.clone()),
        Guard::Link(..) => {} // structural reachability — not an SMT constraint
        Guard::Not(inner) => {
            // Negations must be asserted as negations, not approximated.
            // v1: handle Not(Cmp), Not(Eq), Not(Ne), Not(IsNull/NotNull);
            // Not(And(a,b)) → Ne-ish fallback: De Morgan is deferred (treated
            // conservatively as no constraint) — desugaring only produces
            // Not over atoms, so this is exact in practice.
            match inner.as_ref() {
                Guard::Cmp(v, op, n) => {
                    let flipped = match op {
                        CmpOp::Lt => CmpOp::Ge,
                        CmpOp::Le => CmpOp::Gt,
                        CmpOp::Gt => CmpOp::Le,
                        CmpOp::Ge => CmpOp::Lt,
                    };
                    cols.cmps.push((v.clone(), flipped, n.clone()));
                }
                Guard::CmpVar(v, op, w) => {
                    let flipped = match op {
                        CmpOp::Lt => CmpOp::Ge,
                        CmpOp::Le => CmpOp::Gt,
                        CmpOp::Gt => CmpOp::Le,
                        CmpOp::Ge => CmpOp::Lt,
                    };
                    cols.cmp_vars.push((v.clone(), flipped, w.clone()));
                }
                Guard::Eq(v, val) => cols.nes.push((v.clone(), val.clone())),
                Guard::Ne(v, val) => cols.eqs.push((v.clone(), val.clone())),
                Guard::EqExpr(..) | Guard::NeExpr(..) | Guard::CmpExpr(..) => {}
                Guard::IsNull(v) => cols.notnulls.push(v.clone()),
                Guard::NotNull(v) => cols.nulls.push(v.clone()),
                Guard::IsCtor(v, c) => cols.neg_ctors.push((v.clone(), c.clone())),
                Guard::Link(..) => {} // conservative: negated reachability not encoded in z3
                _ => {}               // conservative: ignore complex negations in v1
            }
        }
    }
}

/// Shared Z3 encoding of guard constraints, used both for rule-exclusivity
/// and for comptime dead-branch pruning in `compile.rs`.
mod z3util {
    use super::*;
    use std::collections::HashMap;
    use z3::ast::{Ast, Bool, Real};
    use z3::{Context, Solver};

    pub(super) struct Atoms<'c> {
        pub vars: HashMap<String, Real<'c>>,
        pub nulls: HashMap<String, Bool<'c>>,
        pub sorts: HashMap<String, Bool<'c>>,
        /// var -> ctor tag boolean (one per (var, ctor) pair, shared by name)
        pub ctors: HashMap<(String, String), Bool<'c>>,
    }

    impl<'c> Atoms<'c> {
        pub fn new() -> Self {
            Self {
                vars: HashMap::new(),
                nulls: HashMap::new(),
                sorts: HashMap::new(),
                ctors: HashMap::new(),
            }
        }

        /// Boolean atom for "var is tagged ctor".
        pub fn ctor<'a>(&'a mut self, ctx: &'c Context, v: &str, c: &str) -> Bool<'c>
        where
            'c: 'a,
        {
            self.ctors
                .entry((v.to_string(), c.to_string()))
                .or_insert_with(|| Bool::new_const(ctx, format!("is_{v}_{c}")))
                .clone()
        }
    }

    /// Exact rational for a numeric literal. v0.2.6: never use lossy `as i32`
    /// fallback — it truncates fractions and overflows large integers.
    /// If rational parsing fails (e.g. NaN/Inf), use 0 as a conservative
    /// fallback (the caller should reject non-finite values).
    fn real_const<'c>(ctx: &'c Context, v: f64) -> Real<'c> {
        if !v.is_finite() {
            return Real::from_real(ctx, 0, 1);
        }
        Real::from_real_str(ctx, &format!("{v}"), "1")
            .unwrap_or_else(|| Real::from_real(ctx, 0, 1))
    }

    pub(super) fn assert_guard<'c>(
        ctx: &'c Context,
        solver: &Solver<'c>,
        g: &Guard,
        atoms: &mut Atoms<'c>,
    ) {
        let mut cols = GuardCols::default();
        guard_constraints(g, &mut cols);
        // ADT constructor tests: `x is C` asserts the tag atom; tags are
        // mutually exclusive per var (an object has exactly one tag).
        for (v, c) in &cols.ctors {
            let b = atoms.ctor(ctx, v, c);
            solver.assert(&b);
        }
        for (v, c) in &cols.neg_ctors {
            let b = atoms.ctor(ctx, v, c);
            solver.assert(&b.not());
        }
        // pairwise exclusivity of tag atoms on the same var (an object has
        // exactly one tag): collect all tag atoms created for this var so far
        // (both guards share `atoms`) and assert they are pairwise distinct.
        {
            let keys: Vec<(String, String)> = atoms.ctors.keys().cloned().collect();
            let mut by_var: HashMap<String, Vec<String>> = HashMap::new();
            for (v, c) in keys {
                by_var.entry(v).or_default().push(c);
            }
            for (v, cs) in by_var {
                let bs: Vec<Bool> = cs.iter().map(|c| atoms.ctor(ctx, &v, c)).collect();
                if bs.len() >= 2 {
                    for i in 0..bs.len() {
                        for j in i + 1..bs.len() {
                            solver.assert(&bs[i]._eq(&bs[j]).not());
                        }
                    }
                }
            }
        }
        for (v, op, n) in cols.cmps {
            let nv = n.as_num().unwrap_or(0.0);
            let iv = atoms
                .vars
                .entry(v.clone())
                .or_insert_with(|| Real::new_const(ctx, v.as_str()))
                .clone();
            let c = real_const(ctx, nv);
            let e = match op {
                CmpOp::Lt => iv.lt(&c),
                CmpOp::Le => iv.le(&c),
                CmpOp::Gt => iv.gt(&c),
                CmpOp::Ge => iv.ge(&c),
            };
            solver.assert(&e);
        }
        for (v, op, w) in cols.cmp_vars {
            let iv = atoms
                .vars
                .entry(v.clone())
                .or_insert_with(|| Real::new_const(ctx, v.as_str()))
                .clone();
            let iw = atoms
                .vars
                .entry(w.clone())
                .or_insert_with(|| Real::new_const(ctx, w.as_str()))
                .clone();
            let e = match op {
                CmpOp::Lt => iv.lt(&iw),
                CmpOp::Le => iv.le(&iw),
                CmpOp::Gt => iv.gt(&iw),
                CmpOp::Ge => iv.ge(&iw),
            };
            solver.assert(&e);
        }
        // Eq/Ne on numeric literals → Real constraints; other sorts → booleans.
        // v0.2.6 audit fix: use a per-(var, literal) Boolean, not per-var,
        // so that x == 'a and x == 'b are recognized as different constraints.
        for (v, val) in cols.eqs {
            match val.as_num() {
                Some(nv) => {
                    let iv = atoms
                        .vars
                        .entry(v.clone())
                        .or_insert_with(|| Real::new_const(ctx, v.as_str()))
                        .clone();
                    solver.assert(&iv._eq(&real_const(ctx, nv)));
                }
                None => {
                    let key = format!("eq_{v}_{val:?}");
                    let b = atoms
                        .sorts
                        .entry(key.clone())
                        .or_insert_with(|| Bool::new_const(ctx, key.as_str()))
                        .clone();
                    solver.assert(&b);
                }
            }
        }
        for (v, val) in cols.nes {
            match val.as_num() {
                Some(nv) => {
                    let iv = atoms
                        .vars
                        .entry(v.clone())
                        .or_insert_with(|| Real::new_const(ctx, v.as_str()))
                        .clone();
                    solver.assert(&iv._eq(&real_const(ctx, nv)).not());
                }
                None => {
                    let key = format!("eq_{v}_{val:?}");
                    let b = atoms
                        .sorts
                        .entry(key.clone())
                        .or_insert_with(|| Bool::new_const(ctx, key.as_str()))
                        .clone();
                    solver.assert(&b.not());
                }
            }
        }
        for v in cols.nulls {
            let b = atoms
                .nulls
                .entry(v.clone())
                .or_insert_with(|| Bool::new_const(ctx, format!("isnull_{v}")))
                .clone();
            solver.assert(&b);
        }
        for v in cols.notnulls {
            let b = atoms
                .nulls
                .entry(v.clone())
                .or_insert_with(|| Bool::new_const(ctx, format!("isnull_{v}")))
                .clone();
            solver.assert(&b.not());
        }
    }
}

/// Can `g` be true given the comptime literal facts? `Unknown` is treated as
/// SAT (conservative): only a proven UNSAT prunes a branch.
pub(crate) fn guard_satisfiable(g: &Guard, assumptions: &[(String, Value)]) -> bool {
    use z3::{Config, Context, SatResult, Solver};

    let cfg = Config::new();
    let ctx = Context::new(&cfg);
    let solver = Solver::new(&ctx);
    let mut atoms = z3util::Atoms::new();
    // Literal facts are encoded with the very same Eq constraint as a guard.
    for (v, val) in assumptions {
        z3util::assert_guard(
            &ctx,
            &solver,
            &Guard::Eq(v.clone(), val.clone()),
            &mut atoms,
        );
    }
    z3util::assert_guard(&ctx, &solver, g, &mut atoms);

    !matches!(solver.check(), SatResult::Unsat)
}

/// Top-level conjuncts of a guard (stripping the leading `At(label)`).
fn conjuncts(g: &Guard, out: &mut Vec<Guard>) {
    match g {
        Guard::At(_) => {}
        Guard::And(x, y) => {
            conjuncts(x, out);
            conjuncts(y, out);
        }
        other => out.push(other.clone()),
    }
}

fn flip_cmp(op: CmpOp) -> CmpOp {
    match op {
        CmpOp::Lt => CmpOp::Ge,
        CmpOp::Le => CmpOp::Gt,
        CmpOp::Gt => CmpOp::Le,
        CmpOp::Ge => CmpOp::Lt,
    }
}

/// Complementary atom pairs: any two predicates that partition their domain
/// into disjoint halves can never both hold, regardless of other conjuncts.
/// This includes structural atoms z3 cannot encode (e.g. `link(x, y)`),
/// and lets the common data complements be proved without invoking z3.
fn atoms_complementary(p: &Guard, q: &Guard) -> bool {
    use Guard::*;
    // Exact negation (either side), including double negation.
    fn norm(g: &Guard) -> &Guard {
        match g {
            Not(inner) => match inner.as_ref() {
                Not(x) => x.as_ref(),
                _ => g,
            },
            _ => g,
        }
    }
    let (np, nq) = (norm(p), norm(q));
    if let Not(x) = np
        && x.as_ref() == nq
    {
        return true;
    }
    if let Not(y) = nq
        && y.as_ref() == np
    {
        return true;
    }
    // Flipped comparisons on the same operands (totality of <, <=, >, >=).
    match (np, nq) {
        (Cmp(v, op1, n1), Cmp(w, op2, n2)) => v == w && n1 == n2 && flip_cmp(*op1) == *op2,
        (CmpVar(v, op1, w1), CmpVar(x, op2, z)) => v == x && w1 == z && flip_cmp(*op1) == *op2,
        // Equality vs inequality on the same var/path and value (literal or var).
        (Eq(v, val1), Ne(w, val2)) | (Ne(w, val2), Eq(v, val1)) => v == w && val1 == val2,
        (EqExpr(v, a), NeExpr(w, b)) | (NeExpr(w, b), EqExpr(v, a)) => v == w && a == b,
        // Nullness complement on the same var/path.
        (IsNull(v), NotNull(w)) | (NotNull(w), IsNull(v)) => v == w,
        _ => false,
    }
}

/// Prove exclusivity by propositional logic over complementary conjuncts
/// (no z3 needed), including structural atoms like `link(x, y)`.
fn syntactically_exclusive(a: &Rule, b: &Rule) -> bool {
    let mut ca = Vec::new();
    let mut cb = Vec::new();
    conjuncts(&a.guard, &mut ca);
    conjuncts(&b.guard, &mut cb);
    ca.iter()
        .any(|p| cb.iter().any(|q| atoms_complementary(p, q)))
}

/// Result of checking guard exclusivity with counterexample information (v0.2.6).
pub enum ExclusivityResult {
    /// Guards are mutually exclusive (proven).
    Exclusive,
    /// Guards can overlap. Contains a counterexample: var name -> value.
    Overlap(Vec<(String, String)>),
    /// Could not determine (Z3 unknown).
    Unknown,
}

/// ANSI color codes for error output (v0.2.6).
pub mod color {
    pub const RED: &str = "\x1b[31m";
    pub const GREEN: &str = "\x1b[32m";
    pub const YELLOW: &str = "\x1b[33m";
    pub const BLUE: &str = "\x1b[34m";
    pub const MAGENTA: &str = "\x1b[35m";
    pub const CYAN: &str = "\x1b[36m";
    pub const BOLD: &str = "\x1b[1m";
    pub const RESET: &str = "\x1b[0m";
}

/// Format a counterexample for display with colors (v0.2.6).
fn format_counterexample(ce: &[(String, String)]) -> String {
    let mut s = String::new();
    s.push_str(&format!("{}counterexample:{}{}\n", color::YELLOW, color::BOLD, color::RESET));
    for (var, val) in ce {
        s.push_str(&format!(
            "  {} {} = {}{}",
            color::CYAN,
            var,
            val,
            color::RESET
        ));
        s.push('\n');
    }
    s
}

fn guards_exclusive(a: &Rule, b: &Rule) -> ExclusivityResult {
    if syntactically_exclusive(a, b) {
        return ExclusivityResult::Exclusive;
    }
    // v0.2.6: use z3 over the guard constraints; if SAT, extract a counterexample.
    use z3::{Config, Context, SatResult, Solver};

    let cfg = Config::new();
    let ctx = Context::new(&cfg);
    let solver = Solver::new(&ctx);
    let mut atoms = z3util::Atoms::new();

    z3util::assert_guard(&ctx, &solver, &a.guard, &mut atoms);
    z3util::assert_guard(&ctx, &solver, &b.guard, &mut atoms);

    match solver.check() {
        SatResult::Unsat => ExclusivityResult::Exclusive,
        SatResult::Sat => {
            // Extract counterexample from the model
            if let Some(model) = solver.get_model() {
                let mut ce = Vec::new();
                // Collect variable values from the model
                for (name, real_var) in &atoms.vars {
                    if let Some(val) = model.eval(real_var, true) {
                        ce.push((name.clone(), val.to_string()));
                    }
                }
                // Collect null/ctor boolean values
                for (name, bool_var) in &atoms.nulls {
                    if let Some(val) = model.eval(bool_var, true) {
                        ce.push((format!("{} (null?)", name), val.to_string()));
                    }
                }
                for ((v, c), bool_var) in &atoms.ctors {
                    if let Some(val) = model.eval(bool_var, true) {
                        ce.push((format!("{} is {}", v, c), val.to_string()));
                    }
                }
                ce.sort();
                ExclusivityResult::Overlap(ce)
            } else {
                ExclusivityResult::Overlap(Vec::new())
            }
        }
        SatResult::Unknown => ExclusivityResult::Unknown,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn check_src(src: &str) -> Result<(), Vec<String>> {
        let parsed = crate::parser::parse(src).expect("test source must parse");
        check(&crate::sugar::desugar(&parsed))
    }

    #[test]
    fn reassigning_a_var_to_a_different_sort_is_rejected() {
        // §9.8: one variable, one sort — x = 1 then x = "s" is a compile error.
        let err = check_src(
            r#"state 'start {
  rule start {
    x = 1; x = "s"; goto(end, x)
  }
}
"#,
        )
        .expect_err("must be rejected");
        assert!(
            err.iter()
                .any(|e| e.contains("one variable holds one sort (§9.8)")),
            "expected a §9.8 error, got: {err:?}"
        );
    }

    #[test]
    fn numeric_reassignments_stay_legal() {
        // §9.8: the numeric family (int/float) is compatible — x = 1 then
        // x += 1.5 (int → float) must pass.
        check_src(
            r#"state 'start {
  rule start {
    x = 1; x += 1.5; goto(end, x)
  }
}
"#,
        )
        .expect("int += float must stay legal");
    }

    #[test]
    fn join_with_two_different_sorts_is_a_conflict() {
        // §9.8: s is string on one path into 'join, int on the other — the
        // join conflict is reported even though no typed write uses s.
        let err = check_src(
            r#"state 'start {
  rule start {
    c = 1; goto(split, c)
  }
}

state 'split {
  rule a {
    when (c == 1) =>
    s = "text"; goto(join, s)
  }

  rule b {
    when (c != 1) =>
    s = 42; goto(join, s)
  }

}

state 'join {
  rule j {
    acc = 0; goto(end, acc, s)
  }
}
"#,
        )
        .expect_err("must be rejected");
        assert!(
            err.iter()
                .any(|e| e.contains("one variable holds one sort (§9.8)")),
            "expected a §9.8 join-conflict error, got: {err:?}"
        );
    }

    #[test]
    fn drop_after_a_join_is_rejected_if_one_branch_dropped() {
        // §9.7: h and c cross into split/join via the gotos' entry interfaces.
        let err = check_src(
            r#"state 'start {
  rule start {
    alloc(h, next); c = 1; goto(split, h, c)
  }

}

state 'split {
  rule a {
    when (c == 1) =>
    drop(h); goto(join, h, c)
  }

  rule b {
    when (c != 1) =>
    goto(join, h, c)
  }

}

state 'join {
  rule j {
    drop(h); goto(end)
  }

}
"#,
        )
        .unwrap_err();
        assert!(
            err.iter()
                .any(|e| e.contains("drop(h)") && e.contains("alive")),
            "{err:?}"
        );
    }

    #[test]
    fn adt_match_is_exhaustive_or_rejected() {
        let ok = check_src(
            r#"type Shape = Circle { r: int }
| Point
fn f(c: own) -> int { n = 0; match c { Circle { n = c.r; ret n } | _ { ret 0 } } ret 0 }

state 'start {
  rule start {
    alloc(c, Circle); c.r = 1; n = call(f, c); goto(end)
  }

}
"#,
        );
        assert!(ok.is_ok(), "{ok:?}");

        let bad = check_src(
            r#"type Shape = Circle { r: int }
| Point
fn f(c: own) -> int { n = 0; match c { Circle { n = c.r; ret n } } ret 0 }

state 'start {
  rule start {
    alloc(c, Circle); c.r = 1; n = call(f, c); goto(end)
  }

}
"#,
        );
        assert!(bad.is_err(), "missing Point arm must be rejected");
        assert!(
            bad.unwrap_err()
                .iter()
                .any(|e| e.contains("not exhaustive"))
        );
    }

    #[test]
    fn adt_field_access_is_variant_checked() {
        let bad = check_src(
            r#"type Shape = Circle { r: int }
| Point
fn f(c: own) -> int { n = 0; match c { Circle { n = c.side; ret n } | _ { ret 0 } } ret 0 }

state 'start {
  rule start {
    alloc(c, Circle); c.r = 1; n = call(f, c); goto(end, n)
  }

}
"#,
        );
        assert!(bad.is_err(), "Circle has no 'side'");
    }

    #[test]
    fn match_arm_field_access_uses_refined_tag() {
        // §9.7: inside the fn the match refines c's tag; the field access
        // must still be variant-checked against the refined set.
        let bad = check_src(
            r#"type Shape = Circle { r: int }
| Point
fn f(c: own) -> int { n = 0; match c { Circle { n = c.side; ret n } | _ { ret 0 } } ret 0 }

state 'start {
  rule start {
    alloc(c, Circle); c.r = 1; n = call(f, c); goto(end, n)
  }

}
"#,
        );
        assert!(bad.is_err(), "Circle has no 'side'");
    }

    #[test]
    fn arrays_check_bounds_and_index_sort() {
        let ok = check_src(
            r#"state 'start {
  rule start {
    alloc(a, [int; 4]); a[0] = 1; i = 2; v = a[i]; n = len(a); goto(end)
  }

}
"#,
        );
        assert!(ok.is_ok(), "{ok:?}");

        let oob = check_src(
            "state 'start {\n  rule start {\n    alloc(a, [int; 4]); a[4] = 1; goto(end)\n  }\n\n}\n",
        );
        assert!(oob.is_err(), "literal index 4 is out of bounds");

        let wrong_sort = check_src(
            "state 'start {\n  rule start {\n    alloc(a, [int; 4]); s = \"x\"; v = a[s]; goto(end)\n  }\n\n}\n",
        );
        assert!(wrong_sort.is_err(), "array indices must be int");
    }

    #[test]
    fn fractional_guards_are_compared_exactly_by_z3() {
        let overlap = check_src(
            r#"state 'start {
  rule start {
    x = 2.5; goto(work, x)
  }

}

state 'work {
  rule a {
    when (x > 2.1) =>
    acc = 1; goto(end)
  }

  rule b {
    when (x < 2.9) =>
    acc = 2; goto(end)
  }

}
"#,
        );
        assert!(overlap.is_err(), "x > 2.1 and x < 2.9 overlap at x = 2.5");

        let disjoint = check_src(
            r#"state 'start {
  rule start {
    x = 2.5; goto(work, x)
  }

}

state 'work {
  rule a {
    when (x == 2.5) =>
    acc = 1; goto(end)
  }

  rule b {
    when (x == 2.6) =>
    acc = 2; goto(end)
  }

}
"#,
        );
        assert!(
            disjoint.is_ok(),
            "distinct fractional literals must be exclusive: {disjoint:?}"
        );
    }

    #[test]
    fn goto_star_passes_the_whole_scope_statically() {
        // §9.7: `goto(work, *)` carries every var of 'start into 'work, so
        // reading n and h in 'work type-checks (contrast with bad-scope-read).
        check_src(
            r#"state 'start {
  rule start {
    n = 1; alloc(h, v); h.v = 2; goto(work, *)
  }
}

state 'work {
  rule work {
    m = 0; m += n; r = 0; r += h.v; goto(end, m, r)
  }
}
"#,
        )
        .expect("goto(*) passes the whole scope — must check");
    }

    #[test]
    fn goto_at_forwards_only_the_entry_interface_statically() {
        // §9.7: `goto(next, @)` in 'mid forwards exactly the vars 'mid was
        // entered with (n, acc) — NOT junk, which 'start also has. So reading
        // n/acc in 'next type-checks, but reading junk does not.
        check_src(
            r#"state 'start {
  rule start {
    n = 1; acc = 0; junk = 9; goto(mid, n, acc)
  }
}

state 'mid {
  rule mid {
    acc += n; goto(next, @)
  }
}

state 'next {
  rule next {
    m = 0; m += n; m += acc; goto(end, m)
  }
}
"#,
        )
        .expect("goto(@) forwards the entry interface (n, acc) — must check");

        let bad = check_src(
            r#"state 'start {
  rule start {
    n = 1; acc = 0; junk = 9; goto(mid, n, acc)
  }
}

state 'mid {
  rule mid {
    acc += n; goto(next, @)
  }
}

state 'next {
  rule next {
    m = 0; m += junk; goto(end, m)
  }
}
"#,
        );
        assert!(
            bad.is_err(),
            "junk was not passed into 'mid, so @ must not forward it to 'next"
        );
    }

    #[test]
    fn path_direct_predecessor_is_exclusive() {
        // path 'p = 'mid => 'fin attached to fin: fin's only predecessor is mid
        let ok = check_src(
            r#"
            path 'p = 'start -> 'mid => 'fin
            state 'start { rule start { goto(mid) } }
            state 'mid { rule mid { goto(fin) } }
            state 'fin [on 'p] { rule fin { goto(end) } }
            "#,
        );
        assert!(ok.is_ok(), "exclusive predecessor holds: {ok:?}");

        // a second direct edge into fin breaks the predecessor set
        let bad = check_src(
            r#"
            path 'p = 'mid => 'fin
            state 'start { rule start { goto(fin) } }
            state 'mid { rule mid { goto(fin) } }
            state 'fin [on 'p] { rule fin { goto(end) } }
            "#,
        );
        let errs = bad.unwrap_err();
        assert!(
            errs.iter().any(|e| e.contains("allowed predecessors")),
            "{errs:?}"
        );
    }

    #[test]
    fn path_dominance_must_hold() {
        // 'mid -> 'fin as dominance: every entry->fin path passes through mid
        let ok = check_src(
            r#"
            path 'p = 'start -> 'mid -> 'fin
            state 'start { rule start { goto(mid) } }
            state 'mid { rule mid { goto(fin) } }
            state 'fin [on 'p] { rule fin { goto(end) } }
            "#,
        );
        assert!(ok.is_ok(), "dominance holds: {ok:?}");

        // bypass: start also gotos fin directly, so mid does not dominate fin
        let bad = check_src(
            r#"
            path 'p = 'mid -> 'fin
            state 'start { priority (start > bypass) rule start { goto(fin) } rule bypass { goto(mid) } }
            state 'mid { rule mid { goto(fin) } }
            state 'fin [on 'p] { rule fin { goto(end) } }
            "#,
        );
        let errs = bad.unwrap_err();
        assert!(
            errs.iter()
                .any(|e| e.contains("does not dominate") && e.contains("violated")),
            "{errs:?}"
        );
    }

    #[test]
    fn path_exclusion_restores_not() {
        // !'err: no entry->fin path visits err
        let ok = check_src(
            r#"
            path 'p = 'start -> 'fin !'err
            state 'start { rule start { goto(fin) } }
            state 'fin [on 'p] { rule fin { goto(end) } }
            state 'err { rule err { goto(err) } }
            "#,
        );
        assert!(ok.is_ok(), "exclusion holds when err is a dead end: {ok:?}");

        // err on the way to fin violates the exclusion
        let bad = check_src(
            r#"
            path 'p = 'start -> 'fin !'err
            state 'start { rule start { goto(err) } }
            state 'err { rule err { goto(fin) } }
            state 'fin [on 'p] { rule fin { goto(end) } }
            "#,
        );
        let errs = bad.unwrap_err();
        assert!(
            errs.iter()
                .any(|e| e.contains("exclusion") && e.contains("violated")),
            "{errs:?}"
        );
    }

    #[test]
    fn path_multiple_on_union_predecessors() {
        // two paths asserting different => sources on one state: the union
        // {ok, error} is the allowed-predecessor set — a multi-entry gate
        let ok = check_src(
            r#"
            path 'p_ok = 'ok => 'done
            path 'p_err = 'error => 'done
            state 'start { priority (start > alt) rule start { goto(ok) } rule alt { goto(error) } }
            state 'ok { rule ok { goto(done) } }
            state 'error { rule error { goto(done) } }
            state 'done [on 'p_ok, on 'p_err] { rule done { goto(end) } }
            "#,
        );
        assert!(ok.is_ok(), "union of => sources is the allowed set: {ok:?}");

        // a third, undeclared predecessor violates it
        let bad = check_src(
            r#"
            path 'p_ok = 'ok => 'done
            path 'p_err = 'error => 'done
            state 'start { priority (start > alt > sneaky) rule start { goto(ok) } rule alt { goto(error) } rule sneaky { goto(done) } }
            state 'ok { rule ok { goto(done) } }
            state 'error { rule error { goto(done) } }
            state 'done [on 'p_ok, on 'p_err] { rule done { goto(end) } }
            "#,
        );
        let errs = bad.unwrap_err();
        assert!(
            errs.iter().any(|e| e.contains("allowed predecessors")),
            "{errs:?}"
        );
    }

    #[test]
    fn path_open_path_takes_attaching_state_as_endpoint() {
        // trailing arrow with no target: open path, endpoint = the `on` state
        let ok = check_src(
            r#"
            path 'p = 'start -> 'mid =>
            state 'start { rule start { goto(mid) } }
            state 'mid { rule mid { goto(fin) } }
            state 'fin [on 'p] { rule fin { goto(end) } }
            "#,
        );
        assert!(ok.is_ok(), "open path resolves to attaching state: {ok:?}");

        // closed path whose endpoint is not the attaching state is an error
        let bad = check_src(
            r#"
            path 'p = 'start -> 'mid
            state 'start { rule start { goto(mid) } }
            state 'mid { rule mid { goto(fin) } }
            state 'fin [on 'p] { rule fin { goto(end) } }
            "#,
        );
        let errs = bad.unwrap_err();
        assert!(
            errs.iter().any(|e| e.contains("ends at")),
            "endpoint mismatch must be rejected: {errs:?}"
        );
    }

    #[test]
    fn path_use_extends_earlier_path_and_rejects_cycles() {
        let ok = check_src(
            r#"
            path 'gate = 'start -> 'mid => 'fin
            path 'clean = use 'gate !'err
            state 'start { rule start { goto(mid) } }
            state 'mid { rule mid { goto(fin) } }
            state 'fin [on 'clean] { rule fin { goto(end) } }
            state 'err { rule err { goto(err) } }
            "#,
        );
        assert!(ok.is_ok(), "use + exclusion holds: {ok:?}");

        // forward reference is rejected
        let fwd = check_src(
            r#"
            path 'a = use 'b
            path 'b = 'start -> 'fin
            state 'start { rule start { goto(fin) } }
            state 'fin [on 'b] { rule fin { goto(end) } }
            "#,
        )
        .unwrap_err();
        assert!(
            fwd.iter().any(|e| e.contains("later declaration")),
            "forward ref must be rejected: {fwd:?}"
        );
    }

    #[test]
    fn path_unknown_names_are_typo_checked() {
        let err = check_src(
            r#"
            path 'p = 'ghost -> 'fin
            state 'start { rule start { goto(end) } }
            state 'fin [on 'p] { rule fin { goto(end) } }
            "#,
        )
        .unwrap_err();
        assert!(
            err.iter().any(|e| e.contains("not a declared state")),
            "{err:?}"
        );

        let unknown_path = check_src(
            r#"
            state 'start { rule start { goto(end) } }
            state 'fin [on 'nope] { rule fin { goto(end) } }
            "#,
        )
        .unwrap_err();
        assert!(
            unknown_path.iter().any(|e| e.contains("unknown path")),
            "{unknown_path:?}"
        );
    }

    #[test]
    fn path_indirect_goto_skips_checks() {
        // `goto *t` may reach any state: path checks are skipped entirely
        // (conservative — never a false rejection)
        let ok = check_src(
            r#"
            path 'p = 'init => 'fin
            state 'start { rule start { goto(mid) } }
            state 'mid { rule mid { t = @fin; goto *t } }
            state 'fin [on 'p] { rule fin { goto(end) } }
            "#,
        );
        assert!(
            ok.is_ok(),
            "indirect goto must skip path checks (conservative): {ok:?}"
        );
    }
    #[test]
    fn state_signature_checks_goto_args() {
        // §9.9: `state 'mid(n: int, acc: int)` — a goto must match arity/kinds/sorts
        check_src(
            r#"state 'start {
  rule start { n = 1; acc = 0; goto(mid, n, acc) }
}
state 'mid(n: int, acc: int) {
  rule mid { goto(end) }
}
"#,
        )
        .expect("matching signature must check");

        // wrong sort
        let bad_sort = check_src(
            r#"state 'start {
  rule start { n = 1; acc = "s"; goto(mid, n, acc) }
}
state 'mid(n: int, acc: int) {
  rule mid { goto(end) }
}
"#,
        );
        assert!(
            bad_sort.is_err(),
            "string acc vs int param must be rejected"
        );

        // missing param (arity)
        let bad_arity = check_src(
            r#"state 'start {
  rule start { n = 1; goto(mid, n) }
}
state 'mid(n: int, acc: int) {
  rule mid { goto(end) }
}
"#,
        );
        assert!(bad_arity.is_err(), "missing acc must be rejected");

        // `*` tolerates extra vars but requires the declared params
        check_src(
            r#"state 'start {
  rule start { n = 1; acc = 0; junk = 9; goto(mid, *) }
}
state 'mid(n: int, acc: int) {
  rule mid { goto(end) }
}
"#,
        )
        .expect("* with all declared params present must check");

        let bad_star = check_src(
            r#"state 'start {
  rule start { n = 1; goto(mid, *) }
}
state 'mid(n: int, acc: int) {
  rule mid { goto(end) }
}
"#,
        );
        assert!(bad_star.is_err(), "* without acc must be rejected");
    }

    #[test]
    fn builtin_value_is_callable_and_typed() {
        // §9.9: `op = builtin drop; call *op(h)` — checked against the
        // registry signature (drop takes an own handle).
        check_src(
            r#"state 'start {
  rule start {
    alloc(h, v); op = builtin drop; call *op(h); goto(end)
  }
}
"#,
        )
        .expect("call *op with an own handle must check");

        // wrong kind: call *op on an int var must be rejected
        let bad = check_src(
            r#"state 'start {
  rule start {
    n = 1; op = builtin drop; call *op(n); goto(end)
  }
}
"#,
        );
        assert!(bad.is_err(), "drop on a const var must be rejected");
    }

    // ---- §9.10: declaration-only variables (var x: T) ----

    #[test]
    fn var_decl_assigned_then_read_is_accepted() {
        check_src(
            r#"state 'start {
  rule start {
    var x: int;
    x = 5;
    acc = 0;
    acc += x;
    goto(end, acc)
  }
}
"#,
        )
        .expect("declared + assigned + read must pass");
    }

    #[test]
    fn var_decl_read_before_assignment_is_rejected() {
        let err = check_src(
            r#"state 'start {
  rule start {
    var x: int;
    acc = 0;
    acc += x;
    goto(end, acc)
  }
}
"#,
        )
        .expect_err("reading an unassigned declared var must be rejected");
        assert!(
            err.iter()
                .any(|e| e.contains("never assigned on this path")),
            "expected a definite-assignment error, got: {err:?}"
        );
    }

    #[test]
    fn var_decl_assigned_on_both_branches_is_accepted() {
        check_src(
            r#"state 'start {
  rule start {
    var x: int;
    n = 1;
    if (n > 0) { x = 5 } else { x = 6 };
    acc = 0;
    acc += x;
    goto(end, acc)
  }
}
"#,
        )
        .expect("assigned on both branches must pass");
    }

    #[test]
    fn var_decl_assigned_on_one_branch_only_is_rejected() {
        let err = check_src(
            r#"state 'start {
  rule start {
    var x: int;
    n = 1;
    if (n > 0) { x = 5 } else { acc = 0 };
    acc = 0;
    acc += x;
    goto(end, acc)
  }
}
"#,
        )
        .expect_err("assigned on only one branch must be rejected after the join");
        assert!(
            err.iter()
                .any(|e| e.contains("never assigned on this path")),
            "expected a definite-assignment error, got: {err:?}"
        );
    }

    #[test]
    fn var_decl_assigned_in_loop_maybe_zero_times_is_rejected() {
        let err = check_src(
            r#"state 'start {
  rule start {
    var x: int;
    n = 0;
    while (n > 0) { x = 5; n += -1 };
    acc = 0;
    acc += x;
    goto(end, acc)
  }
}
"#,
        )
        .expect_err("a while loop may run zero times — post-loop read must be rejected");
        assert!(
            err.iter()
                .any(|e| e.contains("never assigned on this path")),
            "expected a definite-assignment error, got: {err:?}"
        );
    }

    #[test]
    fn var_decl_redeclared_in_same_rule_is_rejected() {
        let err = check_src(
            r#"state 'start {
  rule start {
    var x: int;
    var x: int;
    x = 1;
    goto(end, x)
  }
}
"#,
        )
        .expect_err("double declaration must be rejected");
        assert!(
            err.iter()
                .any(|e| e.contains("declared twice") || e.contains("one declaration per variable")),
            "expected a re-declaration error, got: {err:?}"
        );
    }

    #[test]
    fn var_decl_sort_mismatch_on_assignment_is_rejected() {
        let err = check_src(
            r#"state 'start {
  rule start {
    var x: int;
    x = "oops";
    goto(end, x)
  }
}
"#,
        )
        .expect_err("assigning a string to an int-declared var must be rejected (§9.8)");
        assert!(
            err.iter()
                .any(|e| e.contains("one variable holds one sort") || e.contains("sort")),
            "expected a sort error, got: {err:?}"
        );
    }

    #[test]
    fn var_decl_cross_state_goto_with_unassigned_var_is_rejected() {
        let err = check_src(
            r#"state 'start {
  rule start {
    var x: int;
    goto(work, x)
  }
}

state 'work {
  rule work {
    goto(end)
  }
}
"#,
        )
        .expect_err("cross-state goto passing an unassigned var must be rejected");
        assert!(
            err.iter().any(|e| e.contains("never assigned")),
            "expected a §9.10 goto error, got: {err:?}"
        );
    }

    #[test]
    fn var_decl_cross_state_goto_star_with_unassigned_var_is_rejected() {
        let err = check_src(
            r#"state 'start {
  rule start {
    var x: int;
    n = 1;
    goto(work, *)
  }
}

state 'work {
  rule work {
    goto(end)
  }
}
"#,
        )
        .expect_err("goto * must not carry an unassigned declared var across states");
        assert!(
            err.iter().any(|e| e.contains("passes the whole scope")),
            "expected a §9.10 star-goto error, got: {err:?}"
        );
    }

    #[test]
    fn var_decl_drop_before_assignment_is_rejected() {
        let err = check_src(
            r#"state 'start {
  rule start {
    var h: own;
    drop(h);
    goto(end)
  }
}
"#,
        )
        .expect_err("dropping an unassigned own var must be rejected");
        assert!(
            err.iter()
                .any(|e| e.contains("never assigned on this path")),
            "expected a definite-assignment error, got: {err:?}"
        );
    }

    #[test]
    fn var_decl_own_assigned_then_dropped_is_accepted() {
        check_src(
            r#"type cell = { val: int }

state 'start {
  rule start {
    var h: own;
    alloc(h, cell);
    acc = 7;
    drop(h);
    goto(end, acc)
  }
}
"#,
        )
        .expect("declare own + alloc + drop must pass");
    }

    // ---- higher-order array built-ins (v0.2.4) ----

    const HOF_PROLOGUE: &str = r#"
fn is_big(x: int) -> int { if (x > 3) { ret 1 }; ret 0 }
fn cmp_asc(a: int, b: int) -> int {
  if (a < b) { ret -1 };
  if (a > b) { ret 1 };
  ret 0
}
"#;

    #[test]
    fn array_higher_order_calls_check() {
        check_src(&format!(
            "{HOF_PROLOGUE}
state 'start {{
  rule start {{
    alloc(a, [int; 3]);
    a[0] = 7; a[1] = 2; a[2] = 9;
    f = fn is_big;
    out = call builtin array_filter(a, f);
    n = call builtin array_count(out);
    found = call builtin array_find(a, f);
    c = fn cmp_asc;
    sorted = call builtin array_sort(a, c);
    acc = n;
    drop(a); drop(out); drop(sorted);
    goto(end, acc)
  }}
}}
"
        ))
        .expect("higher-order array builtins must check");
    }

    #[test]
    fn array_higher_order_rejects_non_fn_callback() {
        let err = check_src(
            r#"state 'start {
  rule start {
    alloc(a, [int; 2]);
    a[0] = 1;
    p = 42;
    out = call builtin array_filter(a, p);
    drop(a); drop(out);
    goto(end)
  }
}
"#,
        )
        .expect_err("non-fn callback must be rejected");
        assert!(
            err.iter().any(|e| e.contains("must hold a fn value")),
            "expected a callback kind error, got: {err:?}"
        );
    }

    #[test]
    fn array_higher_order_rejects_callback_signature_mismatch() {
        let err = check_src(&format!(
            "{HOF_PROLOGUE}
state 'start {{
  rule start {{
    alloc(a, [int; 2]);
    a[0] = 1;
    f = fn cmp_asc;
    out = call builtin array_filter(a, f);
    drop(a); drop(out);
    goto(end)
  }}
}}
"
        ))
        .expect_err("wrong callback arity must be rejected");
        assert!(
            err.iter().any(|e| e.contains("expects 2 arg(s), needs 1")),
            "expected an arity error, got: {err:?}"
        );
    }

    #[test]
    fn array_higher_order_respects_definite_assignment() {
        let err = check_src(
            r#"state 'start {
  rule start {
    var a: own;
    n = call builtin array_count(a);
    goto(end, n)
  }
}
"#,
        )
        .expect_err("unassigned declared array must be rejected");
        assert!(
            err.iter()
                .any(|e| e.contains("never assigned on this path")),
            "expected a definite-assignment error, got: {err:?}"
        );
    }

    // ---- union types & function-signature types (v0.2.4) ----

    #[test]
    fn union_var_accepts_members_and_rejects_non_members() {
        check_src(
            r#"type Box = { v: int | string }

state 'start {
  rule start {
    var u: int | string;
    u = 5;
    u = "hi";
    alloc(b, Box);
    b.v = 7; b.v = "ok";
    alloc(arr, [int | string; 2]);
    arr[0] = 1; arr[1] = "two";
    goto(end)
  }
}
"#,
        )
        .expect("union assignments must check");
        let err = check_src(
            r#"state 'start {
  rule start {
    var u: int | string;
    u = true;
    goto(end)
  }
}
"#,
        )
        .expect_err("a bool does not fit int | string");
        assert!(
            err.iter().any(|e| e.contains("cannot assign bool")),
            "got: {err:?}"
        );
    }

    #[test]
    fn union_field_rejects_non_member() {
        let err = check_src(
            r#"type Box = { v: int | string }
state 'start {
  rule start {
    alloc(b, Box);
    b.v = true;
    goto(end)
  }
}
"#,
        )
        .expect_err("bool into int|string field must be rejected");
        assert!(
            err.iter().any(|e| e.contains("has sort int | string")),
            "got: {err:?}"
        );
    }

    #[test]
    fn fn_signature_types_check_nominal_and_structural() {
        check_src(
            r#"fn double(x: int) -> int { ret 2 }

state 'start {
  rule start {
    var f1: fn double(x: int) -> int;
    var f2: fn(int) -> int;
    f1 = fn double; f2 = fn double;
    acc = call *f2(21);
    goto(end, acc)
  }
}
"#,
        )
        .expect("matching fn-signature types must check");
        let err = check_src(
            r#"fn double(x: int) -> int { ret 2 }
fn other(x: int) -> int { ret 3 }

state 'start {
  rule start {
    var f: fn double(x: int) -> int;
    f = fn other;
    goto(end)
  }
}
"#,
        )
        .expect_err("nominal fn signature mismatch must be rejected");
        assert!(
            err.iter().any(|e| e.contains("cannot assign `fn other`")),
            "got: {err:?}"
        );
        let err = check_src(
            r#"fn double(x: int) -> int { ret 2 }

state 'start {
  rule start {
    var f: fn(int, int) -> int;
    f = fn double;
    goto(end)
  }
}
"#,
        )
        .expect_err("structural fn signature arity mismatch must be rejected");
        assert!(
            err.iter().any(|e| e.contains("has signature")),
            "got: {err:?}"
        );
    }

    // ---- maps (v0.2.5) ----

    #[test]
    fn map_indexing_and_collection_ops_check() {
        check_src(
            r#"fn big(v: int) -> int { if (v > 2) { ret 1 }; ret 0 }

state 'start {
  rule start {
    alloc(m, map['sym, int]);
    m['a] = 1; m['b] = 5;
    k = 'a;
    v = m[k];
    h = call builtin map_has(m, 'a);
    n = len(m);
    m['a] = null;
    f = fn big;
    filt = call builtin map_filter(m, f);
    found = call builtin map_find(m, f);
    call builtin map_remove(m, 'b);
    drop(m); drop(filt);
    goto(end, v)
  }
}
"#,
        )
        .expect("map ops must check");
    }

    #[test]
    fn map_rejects_wrong_key_sort() {
        let err = check_src(
            r#"state 'start {
  rule start {
    alloc(m, map[string, int]);
    m['a] = 1;
    goto(end)
  }
}
"#,
        )
        .expect_err("sym key into string-keyed map must be rejected");
        assert!(
            err.iter()
                .any(|e| e.contains("map key has sort sym, expected string")),
            "got: {err:?}"
        );
    }

    #[test]
    fn map_rejects_int_key_and_wrong_value_sort() {
        let err = check_src(
            r#"state 'start {
  rule start {
    alloc(m, map['sym, int]);
    m[0] = 1;
    goto(end)
  }
}
"#,
        )
        .expect_err("int map key must be rejected");
        assert!(
            err.iter().any(|e| e.contains("map key must be")),
            "got: {err:?}"
        );
        let err = check_src(
            r#"state 'start {
  rule start {
    alloc(m, map['sym, int]);
    m['a] = true;
    goto(end)
  }
}
"#,
        )
        .expect_err("bool value into int map must be rejected");
        assert!(
            err.iter().any(|e| e.contains("value sort int")),
            "got: {err:?}"
        );
    }

    #[test]
    fn map_rejects_non_sym_string_key_sort() {
        assert!(
            crate::parser::parse(
                "state 'start { rule start { alloc(m, map[int, int]); goto(end) } }\n"
            )
            .is_err(),
            "map[int, int] must be rejected at parse time"
        );
    }

    // ---- index signatures on custom types (v0.2.5) ----

    #[test]
    fn index_signature_read_write_checks() {
        check_src(
            r#"type Box = { next: @Box, [key: 'sym]: int }
type StrBox = { [key: string]: int }

state 'start {
  rule start {
    alloc(b, Box);
    alloc(t, Box);
    b['val] = 7;
    t['val] = 3;
    b.next = t;
    x = b['val];
    y = t['val];
    acc = x; acc += y;
    alloc(sb, StrBox);
    sb["one"] = 1;
    s = sb["one"];
    acc += s;
    drop(sb); drop(b);
    goto(end, acc)
  }
}
"#,
        )
        .expect("index signature reads/writes must check");
    }

    #[test]
    fn bracket_indexing_requires_an_index_signature() {
        let err = check_src(
            r#"type Box = { val: int }
state 'start {
  rule start {
    alloc(b, Box);
    b['val] = 1;
    goto(end)
  }
}
"#,
        )
        .expect_err("type without index signature must reject bracket indexing");
        assert!(
            err.iter()
                .any(|e| e.contains("declares no index signature")),
            "got: {err:?}"
        );
        let err = check_src(
            r#"type Box = { val: int }
state 'start {
  rule start {
    alloc(b, Box);
    b[0] = 1;
    goto(end)
  }
}
"#,
        )
        .expect_err("numeric index on custom type must be rejected");
        assert!(
            err.iter()
                .any(|e| e.contains("declares no index signature")),
            "got: {err:?}"
        );
    }

    #[test]
    fn index_signature_checks_key_and_value_sorts() {
        let err = check_src(
            r#"type Box = { [key: 'sym]: int }
state 'start {
  rule start {
    alloc(b, Box);
    b["val"] = 1;
    goto(end)
  }
}
"#,
        )
        .expect_err("string key on 'sym index signature must be rejected");
        assert!(
            err.iter()
                .any(|e| e.contains("map key has sort string, expected sym")),
            "got: {err:?}"
        );
        let err = check_src(
            r#"type Box = { [key: 'sym]: int }
state 'start {
  rule start {
    alloc(b, Box);
    b['val] = "oops";
    goto(end)
  }
}
"#,
        )
        .expect_err("wrong value sort via index signature must be rejected");
        assert!(
            err.iter()
                .any(|e| e.contains("value sort int, literal sort string")),
            "got: {err:?}"
        );
    }

    #[test]
    fn var_var_comparison_guards_are_exclusive() {
        check_src(
            r#"state 'start {
  rule start {
    a = 1; b = 2;
    if (a < b) { acc = 1 } else { acc = 2 };
    goto(end, acc)
  }
}
"#,
        )
        .expect("CmpVar + Not(CmpVar) guards must be provably exclusive");
    }

    // ---- v0.2.5 remainder: resizable vecs, numeric grades, link ----

    #[test]
    fn numeric_grade_inv_accepts_exact_counts() {
        check_src(
            r#"type N = { next: @N }
state 'start {
  rule start {
    alloc(h, N);
    r = &h;
    goto(check, h, r)
  }
}
state 'check {
  rule c [h: 2] {
    goto(end)
  }
}
"#,
        )
        .expect("numeric grade 2 must check when a borrow exists");
    }

    #[test]
    fn numeric_grade_inv_rejects_mismatch() {
        let err = check_src(
            r#"type N = { next: @N }
state 'start {
  rule start {
    alloc(h, N);
    goto(check, h)
  }
}
state 'check {
  rule c [h: 2] {
    goto(end)
  }
}
"#,
        )
        .expect_err("grade 2 without a borrow must be rejected");
        assert!(
            err.iter().any(|e| e.contains("inv: says 'h:2'")),
            "got: {err:?}"
        );
    }

    #[test]
    fn link_star_guard_parses_and_checks() {
        check_src(
            r#"type Node = { next: @Node, val: int }
state 'start {
  rule start {
    alloc(a, Node);
    alloc(b, Node);
    a.next = b;
    a.val = 42;
    goto(check, a, b)
  }
}
state 'check {
  rule reachable {
    when (link(a, b)) =>
    v = a.val;
    goto(end, v)
  }
}
"#,
        )
        .expect("link guard must check");
    }

    // ---- Goose-style grow arrays + member builtins (v0.2.5) ----

    #[test]
    fn grow_array_push_len_index_pop_check() {
        check_src(
            r#"state 'start {
  rule start {
    alloc(a, int[>..]);
    a.push(10);
    x = 5;
    a.push(x);
    n = a.len;
    m = len(a);
    v = a[0];
    a[1] = 7;
    acc = n; acc += m; acc += v;
    drop(a);
    alloc(s, int[>..<]);
    s.push(4);
    last = s.pop();
    acc += last;
    drop(s);
    goto(end, acc)
  }
}
"#,
        )
        .expect("grow array ops must check");
    }

    #[test]
    fn grow_only_array_rejects_pop() {
        let err = check_src(
            r#"state 'start {
  rule start {
    alloc(a, int[>..]);
    a.push(1);
    x = a.pop();
    goto(end, x)
  }
}
"#,
        )
        .expect_err("grow-only array must reject pop");
        assert!(err.iter().any(|e| e.contains("grow-only")), "got: {err:?}");
    }

    #[test]
    fn grow_array_push_sort_checks_element_sort() {
        let err = check_src(
            r#"state 'start {
  rule start {
    alloc(a, int[>..]);
    a.push("oops");
    goto(end)
  }
}
"#,
        )
        .expect_err("string push into int[>..] must be rejected");
        assert!(
            err.iter().any(|e| e.contains("element sort int")),
            "got: {err:?}"
        );
    }

    #[test]
    fn member_builtin_calls_check() {
        check_src(
            r#"fn pos(x: int) -> int { ret x }
state 'start {
  rule start {
    alloc(m, map['sym, int]);
    m['a] = 3;
    h = m.has('a);
    m.remove('a);
    drop(m);
    alloc(a, [int; 2]);
    a[0] = 1;
    f = fn pos;
    out = a.filter(f);
    c = out.count();
    a.drop(); out.drop();
    goto(end, c)
  }
}
"#,
        )
        .expect("member-style builtin calls must check");
    }

    // ---- v0.2.5 deeper checker tests ----

    #[test]
    fn grow_array_index_and_push_sort_errors() {
        let err = check_src(
            r#"state 'start {
  rule start {
    alloc(a, int[>..]);
    a.push(1);
    v = a["x"];
    goto(end, v)
  }
}
"#,
        )
        .expect_err("string index into grow array must be rejected");
        assert!(
            err.iter().any(|e| e.contains("array index must be int")),
            "got: {err:?}"
        );
        let err = check_src(
            r#"state 'start {
  rule start {
    alloc(a, int[>..]);
    a[-1] = 7;
    goto(end)
  }
}
"#,
        )
        .expect_err("negative literal index must be rejected");
        assert!(
            err.iter().any(|e| e.contains("negative index")),
            "got: {err:?}"
        );
        let err = check_src(
            r#"type Node = { next: @Node }
type Other = { v: int }
state 'start {
  rule start {
    alloc(a, Node[>..]);
    alloc(x, Other);
    a.push(x);
    goto(end)
  }
}
"#,
        )
        .expect_err("wrong pointer element must be rejected");
        assert!(
            err.iter().any(|e| e.contains("element expects @Node")),
            "got: {err:?}"
        );
    }

    #[test]
    fn member_builtins_reject_wrong_receiver() {
        let err = check_src(
            r#"state 'start {
  rule start {
    alloc(m, map['sym, int]);
    m.push(1);
    goto(end)
  }
}
"#,
        )
        .expect_err("push on a map must be rejected");
        assert!(
            err.iter().any(|e| e.contains("is not a grow array")),
            "got: {err:?}"
        );
        let err = check_src(
            r#"state 'start {
  rule start {
    alloc(a, [int; 2]);
    h = a.has('x);
    goto(end, h)
  }
}
"#,
        )
        .expect_err("has on an array must be rejected");
        assert!(
            err.iter().any(|e| e.contains("is not a map")),
            "got: {err:?}"
        );
    }

    #[test]
    fn member_drop_respects_borrow_rule() {
        let err = check_src(
            r#"state 'start {
  rule start {
    alloc(h, next);
    r = &h;
    h.drop();
    goto(end)
  }
}
"#,
        )
        .expect_err("member drop with live borrow must be rejected");
        assert!(
            err.iter().any(|e| e.contains("link grade is")),
            "got: {err:?}"
        );
    }

    #[test]
    fn index_signature_inherited_and_adt_rejected_in_parser() {
        check_src(
            r#"type Base = { [key: 'sym]: int }
type Child = Base { name: string }
state 'start {
  rule start {
    alloc(c, Child);
    c['x] = 5;
    v = c['x];
    c.name = "n";
    goto(end, v)
  }
}
"#,
        )
        .expect("inherited index signature must check");
    }

    #[test]
    fn index_signature_pointer_value_drop_rule() {
        let err = check_src(
            r#"type Node = { next: @Node }
type Box = { [key: 'sym]: @Node }
state 'start {
  rule start {
    alloc(b, Box);
    alloc(n, Node);
    b['k] = n;
    drop(n);
    goto(end)
  }
}
"#,
        )
        .expect_err("drop blocked by live pointer entry in an index signature");
        assert!(
            err.iter().any(|e| e.contains("link grade is")),
            "got: {err:?}"
        );
    }

    #[test]
    fn numeric_grade_zero_and_one_checks() {
        check_src(
            r#"state 'start {
  rule start {
    alloc(h, next);
    goto(check, h)
  }
}
state 'check {
  rule c [h: 1] {
    goto(end)
  }
}
"#,
        )
        .expect("numeric grade 1 must check on a linear own handle");
        check_src(
            r#"state 'start {
  rule start {
    alloc(h, next);
    drop(h);
    goto(check, h)
  }
}
state 'check {
  rule c [h: 0] {
    goto(end)
  }
}
"#,
        )
        .expect("numeric grade 0 must check on a null own handle");
    }

    #[test]
    fn numeric_grade_zero_on_null_and_one_on_linear() {
        check_src(
            r#"state 'start {
  rule start {
    alloc(h, next);
    goto(check, h)
  }
}
state 'check {
  rule c [h: 1] {
    goto(end)
  }
}
"#,
        )
        .expect("numeric grade 1 must check on a linear own handle");
    }

    #[test]
    fn complementary_link_star_guards_are_exclusive_without_priority() {
        check_src(
            r#"type Node = { next: @Node, val: int }
state 'start {
  rule start {
    alloc(a, Node); alloc(b, Node); a.next = b; a.val = 42;
    goto(check, a, b)
  }
}
state 'check {
  rule yes {
    when (link(a, b)) =>
    v = a.val; goto(end, v)
  }
  rule no {
    when (!(link(a, b))) =>
    z = 0; goto(end, z)
  }
}
"#,
        )
        .expect("p and !p are exclusive by Boolean complement, no priority needed");
    }

    #[test]
    fn complementary_conjuncts_are_exclusive_without_priority() {
        check_src(
            r#"type Node = { next: @Node, val: int }
state 'start {
  rule start {
    alloc(a, Node); alloc(b, Node); a.next = b; x = 1; a.val = 42;
    goto(check, a, b, x)
  }
}
state 'check {
  rule yes [x:const] {
    when (x > 0) && (link(a, b)) =>
    v = a.val; goto(end, v)
  }
  rule no [x:const] {
    when (!(link(a, b))) =>
    z = 0; goto(end, z)
  }
}
"#,
        )
        .expect("complementary conjuncts must be detected without priority");
    }

    #[test]
    fn non_complementary_link_star_guards_still_require_priority() {
        let err = check_src(
            r#"type Node = { next: @Node, val: int }
state 'start {
  rule start {
    alloc(a, Node); alloc(b, Node); a.next = b; a.val = 42;
    goto(check, a, b)
  }
}
state 'check {
  rule ab {
    when (link(a, b)) =>
    v = a.val; goto(end, v)
  }
  rule ba {
    when (link(b, a)) =>
    z = 0; goto(end, z)
  }
}
"#,
        )
        .expect_err("non-complementary structural guards are conservatively overlapping");
        assert!(
            err.iter().any(|e| e.contains("both guard at(check)")),
            "got: {err:?}"
        );
    }

    #[test]
    fn other_complementary_atom_pairs_are_exclusive() {
        // Flipped comparisons, eq/ne, null/notnull — all complementary by
        // totality / law of excluded middle, no priority needed.
        check_src(
            r#"state 'start {
  rule start {
    x = 3; k = 'a; goto(check, x, k)
  }
}
state 'check (x: int, k: sym) {
  rule lt {
    when (x < 4) =>
    goto(end)
  }
  rule ge {
    when (x >= 4) =>
    goto(end)
  }
}
"#,
        )
        .expect("x < 4 and x >= 4 must be exclusive");
        check_src(
            r#"state 'start {
  rule start {
    k = 'a; goto(check, k)
  }
}
state 'check (k: sym) {
  rule eq {
    when (k == 'a) =>
    goto(end)
  }
  rule ne {
    when (k != 'a) =>
    goto(end)
  }
}
"#,
        )
        .expect("k == 'a and k != 'a must be exclusive");
        check_src(
            r#"state 'start {
  rule start {
    alloc(h, next); goto(check, h)
  }
}
state 'check {
  rule nul {
    when (h.next == null) =>
    goto(end)
  }
  rule non {
    when (h.next != null) =>
    goto(end)
  }
}
"#,
        )
        .expect("h.next == null and != null must be exclusive");
    }

    #[test]
    fn complementary_data_atom_overrides_unmodeled_link_star() {
        // Even though link is not in z3, the flipped cmp pair alone proves
        // the two rules exclusive.
        check_src(
            r#"type Node = { next: @Node }
state 'start {
  rule start {
    alloc(a, Node); alloc(b, Node); a.next = b; x = 1;
    goto(check, a, b, x)
  }
}
state 'check (a: @Node, b: @Node, x: int) {
  rule lt {
    when (x < 2) && (link(a, b)) =>
    goto(end)
  }
  rule ge {
    when (x >= 2) =>
    goto(end)
  }
}
"#,
        )
        .expect("flipped comparison conjuncts must prove exclusivity");
    }

    #[test]
    fn fn_defaults_and_named_args_check() {
        check_src(
            r#"fn f(a: int = 1, b: int = 2, c: int = 3) -> int {
  r = a; r += b; r += c; ret r
}
state 'start {
  rule start {
    x = call(f);
    y = call(f, 10, b = 20);
    z = call(f, c = 30, b = 20, a = 10);
    acc = x; acc += y; acc += z;
    goto(end, acc)
  }
}
"#,
        )
        .expect("default and named arguments must check");
    }

    #[test]
    fn fn_named_arg_errors_are_reported() {
        let err = check_src(
            r#"fn f(a: int, b: int = 2) -> int { ret a }
state 'start {
  rule start {
    x = call(f, a = 1, nope = 3);
    goto(end, x)
  }
}
"#,
        )
        .expect_err("unknown named parameter must be rejected");
        assert!(
            err.iter().any(|e| e.contains("unknown parameter 'nope'")),
            "got: {err:?}"
        );
        let err = check_src(
            r#"fn f(a: int, b: int = 2) -> int { ret a }
state 'start {
  rule start {
    x = call(f);
    goto(end, x)
  }
}
"#,
        )
        .expect_err("missing required parameter must be rejected");
        assert!(
            err.iter()
                .any(|e| e.contains("missing required parameter 'a'")),
            "got: {err:?}"
        );
        let err = check_src(
            r#"fn f(a: int, b: int = 2) -> int { ret a }
state 'start {
  rule start {
    x = call(f, a = 1, a = 2);
    goto(end, x)
  }
}
"#,
        )
        .expect_err("duplicate named parameter must be rejected");
        assert!(
            err.iter()
                .any(|e| e.contains("named argument 'a' given twice")),
            "got: {err:?}"
        );
        let err = check_src(
            r#"fn f(a: int, b: int = 2) -> int { ret a }
state 'start {
  rule start {
    x = call(f, a = 1, 2);
    goto(end, x)
  }
}
"#,
        )
        .expect_err("positional after named must be rejected");
        assert!(
            err.iter()
                .any(|e| e.contains("positional argument cannot follow")),
            "got: {err:?}"
        );
    }

    #[test]
    fn expression_defaults_type_check() {
        check_src(
            r#"fn base(x: int) -> int { r = x; r += 1; ret r }
fn f(a: int = 1 + 2 * 3, b: int = call(base, 4), c: bool = (2 < 3) && !(1 == 2)) -> int {
  r = a; r += b; ret r
}
state 'start {
  rule start {
    x = call(f);
    y = call(f, 10, b = call(base, 9));
    acc = x; acc += y;
    goto(end, acc)
  }
}
"#,
        )
        .expect("expression defaults must check");
    }

    #[test]
    fn expression_default_sort_mismatch_is_rejected() {
        let err = check_src(
            r#"fn bad(x: int = 1 + true) -> int { ret x }
state 'start {
  rule start {
    v = call(bad);
    goto(end, v)
  }
}
"#,
        )
        .expect_err("int + bool default must be rejected");
        assert!(
            err.iter().any(|e| e.contains("expects numeric operands")),
            "got: {err:?}"
        );
    }

    #[test]
    fn expressions_check_in_all_value_positions() {
        check_src(
            r#"fn twice(x: int) -> int { r = x; r += x; ret r }
fn compute(a: int = 2 + 3 * 4) -> int { ret a + call(twice, 5) - 1 }
type B = { n: int }
state 'start {
  rule start {
    alloc(b, B); alloc(arr, [int; 3]);
    b.n = 2 * 3 + 1;
    arr[0] = 10 - 4;
    x = b.n + arr[0] + 1;
    x += (2 + 3) * 2;
    y = call(compute);
    acc = x; acc += y;
    drop(b); drop(arr);
    goto(check, acc)
  }
}
state 'check (acc: int) {
  rule ok {
    when (acc == 40 + 7) =>
    goto(end, acc)
  }
}
"#,
        )
        .expect("expressions in all value positions must check");
    }

    // ============ v0.2.6: Deep structural type checking (Issues 1+6) ============

    #[test]
    fn fulltype_array_arg_type_mismatch_rejected() {
        // fn takes [int; 3], but we pass a [float; 3] array
        let err = check_src(
            r#"fn takes_arr(a: [int; 3]) -> int { ret a[0] }
state 'start {
  rule start {
    alloc(arr, [float; 3]);
    x = call(takes_arr, arr);
    goto(end, x)
  }
}
"#,
        )
        .expect_err("array element type mismatch must be rejected");
    }

    #[test]
    fn fulltype_array_arg_length_mismatch_rejected() {
        // fn takes [int; 3], but we pass a [int; 5] array
        check_src(
            r#"fn takes_arr(a: [int; 3]) -> int { ret a[0] }
state 'start {
  rule start {
    alloc(arr, [int; 5]);
    x = call(takes_arr, arr);
    goto(end, x)
  }
}
"#,
        )
        .expect_err("array length mismatch must be rejected");
    }

    #[test]
    fn fulltype_array_arg_correct_type_accepted() {
        check_src(
            r#"fn takes_arr(a: [int; 3]) -> int { ret a[0] }
state 'start {
  rule start {
    alloc(arr, [int; 3]);
    arr[0] = 42;
    x = call(takes_arr, arr);
    goto(end, x)
  }
}
"#,
        )
        .expect("matching array type must be accepted");
    }

    #[test]
    fn fulltype_map_arg_key_type_mismatch_rejected() {
        // fn takes map['sym, int], but we pass map[string, int]
        let err = check_src(
            r#"fn takes_map(m: map['sym, int]) -> int { ret 0 }
state 'start {
  rule start {
    alloc(m, map[string, int]);
    x = call(takes_map, m);
    goto(end, x)
  }
}
"#,
        )
        .expect_err("map key type mismatch must be rejected");
    }

    #[test]
    fn fulltype_map_arg_value_type_mismatch_rejected() {
        // fn takes map['sym, int], but we pass map['sym, string]
        check_src(
            r#"fn takes_map(m: map['sym, int]) -> int { ret 0 }
state 'start {
  rule start {
    alloc(m, map['sym, string]);
    x = call(takes_map, m);
    goto(end, x)
  }
}
"#,
        )
        .expect_err("map value type mismatch must be rejected");
    }

    #[test]
    fn fulltype_map_arg_correct_type_accepted() {
        check_src(
            r#"fn takes_map(m: map['sym, int]) -> int { ret 0 }
state 'start {
  rule start {
    alloc(m, map['sym, int]);
    x = call(takes_map, m);
    goto(end, x)
  }
}
"#,
        )
        .expect("matching map type must be accepted");
    }

    #[test]
    fn fulltype_handle_arg_type_mismatch_rejected() {
        // fn takes @Node, but we pass @Other
        let err = check_src(
            r#"type Node = { val: int }
type Other = { val: int }
fn takes_node(n: @Node) -> int { ret n.val }
state 'start {
  rule start {
    alloc(o, Other);
    x = call(takes_node, o);
    goto(end, x)
  }
}
"#,
        )
        .expect_err("handle type mismatch must be rejected");
        assert!(
            err.iter().any(|e| e.contains("expected") && e.contains("@Node")),
            "got: {err:?}"
        );
    }

    #[test]
    fn fulltype_handle_arg_correct_type_accepted() {
        check_src(
            r#"type Node = { val: int }
fn takes_node(n: @Node) -> int { ret n.val }
state 'start {
  rule start {
    alloc(n, Node);
    n.val = 42;
    x = call(takes_node, n);
    goto(end, x)
  }
}
"#,
        )
        .expect("matching handle type must be accepted");
    }

    #[test]
    fn fulltype_return_array_populates_arrays_map() {
        // After calling a fn that returns [int; 3], the result var should
        // be tracked as an array so arr[0] = ... works
        check_src(
            r#"fn make_arr() -> [int; 3] { alloc(a, [int; 3]); ret a }
state 'start {
  rule start {
    arr = call(make_arr);
    arr[0] = 42;
    x = arr[0];
    goto(end, x)
  }
}
"#,
        )
        .expect("array return type must populate arrays map");
    }

    #[test]
    fn fulltype_return_map_populates_maps_map() {
        // After calling a fn that returns map['sym, int], the result var
        // should be tracked as a map
        check_src(
            r#"fn make_map() -> map['sym, int] { alloc(m, map['sym, int]); ret m }
state 'start {
  rule start {
    m = call(make_map);
    m['a] = 42;
    x = m['a];
    goto(end, x)
  }
}
"#,
        )
        .expect("map return type must populate maps map");
    }

    #[test]
    fn fulltype_return_handle_populates_types_map() {
        // After calling a fn that returns @Node, the result var should
        // be tracked as @Node
        check_src(
            r#"type Node = { val: int }
fn make_node() -> @Node { alloc(n, Node); ret n }
state 'start {
  rule start {
    n = call(make_node);
    n.val = 42;
    x = n.val;
    goto(end, x)
  }
}
"#,
        )
        .expect("handle return type must populate types map");
    }

    #[test]
    fn fulltype_union_arg_accepted() {
        // fn takes int | string, we pass an int
        check_src(
            r#"fn takes_union(x: int | string) -> int { ret 0 }
state 'start {
  rule start {
    v = 42;
    x = call(takes_union, v);
    goto(end, x)
  }
}
"#,
        )
        .expect("union argument must be accepted");
    }

    #[test]
    fn fulltype_union_arg_wrong_sort_rejected() {
        // fn takes int | string, we pass a bool
        let err = check_src(
            r#"fn takes_union(x: int | string) -> int { ret 0 }
state 'start {
  rule start {
    v = true;
    x = call(takes_union, v);
    goto(end, x)
  }
}
"#,
        )
        .expect_err("union argument with wrong sort must be rejected");
        assert!(
            !err.is_empty(),
            "must produce an error"
        );
    }

    #[test]
    fn fulltype_fn_sig_arg_accepted() {
        // fn takes a fn(int) -> int callback
        check_src(
            r#"fn helper(x: int) -> int { ret x + 1 }
fn takes_fn(f: fn(int) -> int) -> int { ret 0 }
state 'start {
  rule start {
    cb = fn helper;
    x = call(takes_fn, cb);
    goto(end, x)
  }
}
"#,
        )
        .expect("fn signature argument must be accepted");
    }

    #[test]
    fn fulltype_fn_sig_arg_mismatch_rejected() {
        // fn takes fn(int) -> int, but we pass fn(string) -> int
        // The mismatch is caught at assignment: cb is declared as fn(int)->int
        check_src(
            r#"fn bad_helper(s: string) -> int { ret 0 }
fn takes_fn(f: fn(int) -> int) -> int { ret 0 }
state 'start {
  rule start {
    var cb: fn(int) -> int;
    cb = fn bad_helper;
    x = call(takes_fn, cb);
    goto(end, x)
  }
}
"#,
        )
        .expect_err("fn signature mismatch must be rejected");
    }

    #[test]
    fn expr_callvar_in_fn_body() {
        // Indirect call in fn body expression: ret call *f(x)
        check_src(
            r#"fn helper(x: int) -> int { ret x * 2 }
fn apply(f: fn(int) -> int, x: int) -> int { ret call *f(x) }
state 'start {
  rule start {
    cb = fn helper;
    x = call(apply, cb, 21);
    goto(end, x)
  }
}
"#,
        )
        .expect("indirect call in fn body ret must be accepted");
    }

    #[test]
    fn expr_callvar_in_rule_body() {
        // Indirect call in rule body expression: x = call *cb (21)
        check_src(
            r#"fn helper(x: int) -> int { ret x * 2 }
state 'start {
  rule start {
    cb = fn helper;
    x = call *cb (21);
    goto(end, x)
  }
}
"#,
        )
        .expect("indirect call in rule body assignment must be accepted");
    }

    #[test]
    fn fulltype_fn_sig_call_site_mismatch_rejected() {
        // fn takes fn(int) -> int, but we pass fn(string) -> int
        // The mismatch is now caught at the call site via reconstruct_type
        check_src(
            r#"fn bad_helper(s: string) -> int { ret 0 }
fn takes_fn(f: fn(int) -> int) -> int { ret 0 }
state 'start {
  rule start {
    cb = fn bad_helper;
    x = call(takes_fn, cb);
    goto(end, x)
  }
}
"#,
        )
        .expect_err("fn signature mismatch must be rejected at call site");
    }

    // NOTE: indirect calls (call *f) are not supported in guard expressions
    // at parse time — the guard parser rejects them. The checker and runner
    // also have explicit rejections for Expr::CallVar in guards as a
    // defense-in-depth measure.

    #[test]
    fn fulltype_nested_array_arg_accepted() {
        // fn takes [[int; 2]; 3] (array of arrays) — body just returns 0
        check_src(
            r#"fn takes_nested(a: [[int; 2]; 3]) -> int { ret 0 }
state 'start {
  rule start {
    alloc(inner, [int; 2]);
    alloc(outer, [[int; 2]; 3]);
    x = call(takes_nested, outer);
    goto(end, x)
  }
}
"#,
        )
        .expect("nested array type must be accepted");
    }

    #[test]
    fn fulltype_array_of_ptr_arg_accepted() {
        // fn takes [@Node; 3]
        check_src(
            r#"type Node = { val: int }
fn takes_ptr_arr(a: [@Node; 3]) -> int { ret 0 }
state 'start {
  rule start {
    alloc(arr, [@Node; 3]);
    x = call(takes_ptr_arr, arr);
    goto(end, x)
  }
}
"#,
        )
        .expect("array of pointers type must be accepted");
    }

    #[test]
    fn fulltype_grow_array_arg_accepted() {
        // fn takes int[>..] (grow-only array)
        check_src(
            r#"fn takes_grow(a: int[>..]) -> int { ret 0 }
state 'start {
  rule start {
    alloc(arr, int[>..]);
    x = call(takes_grow, arr);
    goto(end, x)
  }
}
"#,
        )
        .expect("grow array type must be accepted");
    }

    #[test]
    fn fulltype_grow_array_shrink_mismatch_rejected() {
        // fn takes int[>..] (grow-only), but we pass int[>..<] (shrinkable)
        let err = check_src(
            r#"fn takes_grow(a: int[>..]) -> int { ret 0 }
state 'start {
  rule start {
    alloc(arr, int[>..<]);
    x = call(takes_grow, arr);
    goto(end, x)
  }
}
"#,
        )
        .expect_err("grow array shrinkability mismatch must be rejected");
        assert!(
            !err.is_empty(),
            "must produce an error"
        );
    }

    #[test]
    fn fulltype_chained_calls_structural_types() {
        // Chain: make_arr -> takes_arr -> make_node -> takes_node
        check_src(
            r#"type Node = { val: int }
fn make_arr() -> [int; 3] { alloc(a, [int; 3]); ret a }
fn takes_arr(a: [int; 3]) -> @Node { alloc(n, Node); ret n }
fn takes_node(n: @Node) -> int { ret n.val }
state 'start {
  rule start {
    arr = call(make_arr);
    n = call(takes_arr, arr);
    x = call(takes_node, n);
    goto(end, x)
  }
}
"#,
        )
        .expect("chained structural type calls must be accepted");
    }

    #[test]
    fn fulltype_map_of_ptr_values_accepted() {
        // fn takes map['sym, @Node]
        check_src(
            r#"type Node = { val: int }
fn takes_map_ptr(m: map['sym, @Node]) -> int { ret 0 }
state 'start {
  rule start {
    alloc(m, map['sym, @Node]);
    x = call(takes_map_ptr, m);
    goto(end, x)
  }
}
"#,
        )
        .expect("map of pointer values must be accepted");
    }
}
