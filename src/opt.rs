//! Optimization layer: precomputed indexes over a desugared `Program`.
//!
//! The runner used to (a) scan every rule on every step to find those guarding
//! the current label, (b) scan the priority list for every candidate, and
//! (c) rebuild each type's effective field list / walk its `extends` chain on
//! every field access. All three are pure functions of the (immutable) program,
//! so they are computed once here and reused. Semantics are unchanged: the
//! indexes only answer the same questions the linear scans answered, in O(1)
//! (O(log n) for lookups) instead of O(#rules + #types) per step.

#[cfg(test)]
use crate::ast::Guard;
use crate::ast::{FieldSort, FnDecl, Program};
use std::collections::{HashMap, HashSet};

#[derive(Debug)]
pub struct ProgramIndex {
    /// `at(label)` -> rule indices, in source order (guard disjunction).
    /// Only used by tests; the runner dispatches through the bytecode's
    /// id-keyed tables instead.
    #[cfg(test)]
    by_label: HashMap<String, Vec<usize>>,
    /// `(label, rule)` -> explicit priority rank (0 = highest).
    priority: HashMap<String, HashMap<String, usize>>,
    /// `fn name` -> declaration (signature plus body).
    fn_decls: HashMap<String, FnDecl>,
    /// Type name -> effective fields (inherited first, own overrides).
    fields: HashMap<String, Vec<(String, FieldSort)>>,
    /// Type name -> effective index signature (key sort, value sort).
    index_sigs: HashMap<String, (FieldSort, FieldSort)>,
    /// Nominal subtyping, fully materialized for declared types.
    subtypes: HashMap<String, HashMap<String, bool>>,
    type_names: HashSet<String>,
    /// ADT constructor name -> (adt, variant).
    ctors: HashMap<String, (String, String)>,
    /// (adt, variant) -> payload fields.
    variant_fields: HashMap<(String, String), Vec<(String, FieldSort)>>,
}

impl ProgramIndex {
    pub fn new(program: &Program) -> Self {
        // --- rule dispatch index (test-only; the runner uses the bytecode's
        // id-keyed `by_label`) ---
        #[cfg(test)]
        let mut by_label: HashMap<String, Vec<usize>> = HashMap::new();
        #[cfg(test)]
        for (i, r) in program.rules.iter().enumerate() {
            if let Some(l) = guard_label(&r.guard) {
                by_label.entry(l.to_string()).or_default().push(i);
            }
        }

        // --- priority index ---
        let mut priority: HashMap<String, HashMap<String, usize>> = HashMap::new();
        for (label, order) in &program.priorities {
            let ranks = priority.entry(label.clone()).or_default();
            for (rank, name) in order.iter().enumerate() {
                ranks.insert(name.clone(), rank);
            }
        }

        // --- functions ---
        let fn_decls: HashMap<String, FnDecl> = program
            .fns
            .iter()
            .map(|f| (f.name.clone(), f.clone()))
            .collect();

        // --- types: effective fields, subtyping ---
        let type_names: HashSet<String> = program.types.iter().map(|t| t.name.clone()).collect();
        let bases: HashMap<String, Option<String>> = program
            .types
            .iter()
            .map(|t| (t.name.clone(), t.extends.clone()))
            .collect();
        let mut fields: HashMap<String, Vec<(String, FieldSort)>> = HashMap::new();
        for t in &program.types {
            collect_fields(&t.name, program, &mut fields, &mut HashSet::new());
        }
        let mut subtypes: HashMap<String, HashMap<String, bool>> = HashMap::new();
        for sub in &type_names {
            let row = subtypes.entry(sub.clone()).or_default();
            for sup in &type_names {
                let mut cur = Some(sub.as_str());
                let mut hops = 0;
                let mut yes = false;
                while let Some(c) = cur {
                    if c == sup {
                        yes = true;
                        break;
                    }
                    hops += 1;
                    if hops > type_names.len() + 1 {
                        break; // defensive: the checker rejects extends cycles
                    }
                    cur = bases.get(c).and_then(|b| b.as_deref());
                }
                row.insert(sup.clone(), yes);
            }
        }

        // --- ADTs: constructors and variant payloads ---
        let mut ctors: HashMap<String, (String, String)> = HashMap::new();
        let mut variant_fields: HashMap<(String, String), Vec<(String, FieldSort)>> =
            HashMap::new();
        for t in &program.types {
            if let Some(variants) = &t.variants {
                for (v, fs) in variants {
                    ctors.insert(v.clone(), (t.name.clone(), v.clone()));
                    variant_fields.insert((t.name.clone(), v.clone()), fs.clone());
                }
            }
        }

        let index_sigs: HashMap<String, (FieldSort, FieldSort)> = program
            .types
            .iter()
            .filter_map(|t| program.index_sig_of(&t.name).map(|s| (t.name.clone(), s)))
            .collect();

        Self {
            #[cfg(test)]
            by_label,
            priority,
            fn_decls,
            fields,
            index_sigs,
            subtypes,
            type_names,
            ctors,
            variant_fields,
        }
    }

    /// Rules whose guard contains `at(label)`, in source order.
    #[cfg(test)]
    pub fn candidates(&self, label: &str) -> &[usize] {
        self.by_label.get(label).map(Vec::as_slice).unwrap_or(&[])
    }

    /// Effective index signature of type `name`, if declared.
    pub fn index_sig_of(&self, name: &str) -> Option<(FieldSort, FieldSort)> {
        self.index_sigs.get(name).cloned()
    }

    /// Explicit priority of `name` at `label`; unlisted rules sort last.
    pub fn priority_of(&self, label: &str, name: &str) -> usize {
        self.priority
            .get(label)
            .and_then(|m| m.get(name))
            .copied()
            .unwrap_or(usize::MAX)
    }

    pub fn fn_decl(&self, name: &str) -> Option<&FnDecl> {
        self.fn_decls.get(name)
    }

    pub fn fn_names(&self) -> impl Iterator<Item = &str> {
        self.fn_decls.keys().map(String::as_str)
    }

    pub fn has_type(&self, name: &str) -> bool {
        self.type_names.contains(name)
    }

    /// Effective fields of a type (base fields first, own overrides), cached.
    pub fn effective_fields(&self, name: &str) -> &[(String, FieldSort)] {
        self.fields.get(name).map(Vec::as_slice).unwrap_or(&[])
    }

    /// Subtype relation for declared types; reflexive, transitive via extends.
    pub fn is_subtype(&self, sub: &str, sup: &str) -> bool {
        self.subtypes
            .get(sub)
            .and_then(|m| m.get(sup))
            .copied()
            .unwrap_or(sub == sup)
    }

    /// If `name` is an ADT constructor, returns (adt, variant).
    pub fn ctor_of(&self, name: &str) -> Option<(&str, &str)> {
        self.ctors.get(name).map(|(a, v)| (a.as_str(), v.as_str()))
    }

    /// Payload fields of ADT variant (`adt`, `variant`).
    pub fn variant_fields(&self, adt: &str, variant: &str) -> &[(String, FieldSort)] {
        self.variant_fields
            .get(&(adt.to_string(), variant.to_string()))
            .map(Vec::as_slice)
            .unwrap_or(&[])
    }

    /// Does an object of type `obj_type` (product type or variant name) satisfy
    /// pointer `@target`? Width subtyping for ADTs, depth (`extends`) for
    /// product types.
    pub fn object_matches_ptr(&self, obj_type: &str, target: &str) -> bool {
        if let Some((adt, _)) = self.ctor_of(obj_type) {
            adt == target
        } else {
            self.is_subtype(obj_type, target)
        }
    }
}

/// Recursive, memoized field collection (identical to `Program::effective_fields`).
fn collect_fields(
    name: &str,
    program: &Program,
    out: &mut HashMap<String, Vec<(String, FieldSort)>>,
    visiting: &mut HashSet<String>,
) {
    if out.contains_key(name) || !visiting.insert(name.to_string()) {
        return; // cycle: rejected by the checker; treat as no inherited fields
    }
    let td = program.types.iter().find(|t| t.name == name);
    let mut fields: Vec<(String, FieldSort)> = match td.and_then(|t| t.extends.as_deref()) {
        Some(base) => {
            collect_fields(base, program, out, visiting);
            out.get(base).cloned().unwrap_or_default()
        }
        None => Vec::new(),
    };
    if let Some(td) = td {
        for (f, s) in &td.fields {
            if let Some(e) = fields.iter_mut().find(|(n, _)| n == f) {
                e.1 = s.clone();
            } else {
                fields.push((f.clone(), s.clone()));
            }
        }
    }
    visiting.remove(name);
    out.insert(name.to_string(), fields);
}

/// First `at(label)` in a (possibly nested) guard — same convention as the
/// checker/runner: desugaring always puts the `at()` atom first.
#[cfg(test)]
fn guard_label(g: &Guard) -> Option<&str> {
    match g {
        Guard::At(l) => Some(l),
        Guard::And(a, _) => guard_label(a),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ast::{Op, Value};

    fn sample_program() -> Program {
        Program {
            errors: vec![],
            rules: vec![
                crate::ast::Rule {
                    name: "specific".into(),
                    inv: None,
                    guard: Guard::And(
                        Box::new(Guard::At("work".into())),
                        Box::new(Guard::Eq("n".into(), Value::Int(1))),
                    ),
                    effect: vec![Op::Goto("end".into(), vec![])],
                },
                crate::ast::Rule {
                    name: "fallback".into(),
                    inv: None,
                    guard: Guard::At("work".into()),
                    effect: vec![Op::Ret(None)],
                },
            ],
            fns: vec![crate::ast::FnDecl::from_sig(
                "helper".into(),
                crate::ast::FnSig {
                    params: vec![],
                    param_types: vec![],
                    defaults: vec![],
                    ret: None,
                    ret_type: None,
                },
                vec![Op::Ret(None)],
            )],
            types: vec![
                crate::ast::TypeDecl {
                    name: "B".into(),
                    extends: None,
                    fields: vec![("v".into(), FieldSort::Int)],
                    index_sig: None,
                    variants: None,
                },
                crate::ast::TypeDecl {
                    name: "D".into(),
                    extends: Some("B".into()),
                    fields: vec![("extra".into(), FieldSort::Str)],
                    index_sig: None,
                    variants: None,
                },
            ],
            priorities: vec![("work".into(), vec!["specific".into(), "fallback".into()])],
            matches: vec![],
            paths: vec![],
            path_uses: vec![],
            label_owner: vec![],
            state_sigs: vec![],
        }
    }

    #[test]
    fn indexes_rules_and_priorities() {
        let p = sample_program();
        let idx = ProgramIndex::new(&p);
        assert_eq!(idx.candidates("work"), &[0, 1]);
        assert!(idx.candidates("nowhere").is_empty());
        assert_eq!(idx.priority_of("work", "specific"), 0);
        assert_eq!(idx.priority_of("work", "fallback"), 1);
        assert_eq!(idx.priority_of("work", "unlisted"), usize::MAX);
        assert!(idx.fn_decl("helper").is_some());
    }

    #[test]
    fn caches_effective_fields_and_subtypes() {
        let p = sample_program();
        let idx = ProgramIndex::new(&p);
        let d = idx.effective_fields("D");
        assert_eq!(d.len(), 2);
        assert_eq!(d[0].0, "v");
        assert_eq!(d[1].0, "extra");
        assert!(idx.is_subtype("D", "B"));
        assert!(!idx.is_subtype("B", "D"));
        assert!(idx.is_subtype("B", "B"));
        assert!(idx.has_type("D"));
        assert!(!idx.has_type("Missing"));
    }
}
