//! Abstract bigraph heap: place graph (root/frame/obj tree) + link graph
//! (partition of ports into links). Mirrors §1 of the idea doc.
//!
//! Convention: a port with no entry in `port_link` is null (singleton {p}).
//!
//! Dense representation (v0.2.1 optimization pass):
//! - field names are interned to `u32` ids through one *process-global*
//!   interner, so `Port`s from different `Heap` values compare equal iff
//!   structurally equal (the checker's `join_heaps`/fixpoint rely on
//!   `PartialEq`). This removes the per-op `String` allocation that used to
//!   happen on every field-port construction.
//! - each link keeps member *counters* by port kind plus the (at most one)
//!   own/self port, so the §2 exact-link drop check is O(1) instead of cloning
//!   the whole member set.
//! - return addresses are `(label_id, opidx)` pairs of `u32` instead of
//!   `"label#opidx"` strings that were re-split on every `ret`.
//!
//! The link partition itself is unchanged: it is still the semantic link
//! graph, and `drop` still fires only when the link is exactly
//! `{own(x), selfOf(s)}` — the safety backstop is untouched.

use crate::sym;
use std::collections::{BTreeMap, HashMap, HashSet};

pub type Name = u32;

/// D-sorted data value stored on cnst ports (§1, extended 2026-12-11).
pub use crate::ast::{FieldSort, Value};

/// Field names share the process-global symbol interner (`src/sym.rs`) so
/// `Port`s from different `Heap` values compare equal iff structurally equal.
pub use crate::sym::intern as intern_field;

/// Intern a whole list of field names, returning their ids in order.
pub fn intern_fields(fields: &[String]) -> Vec<u32> {
    sym::intern_all(fields.iter().map(String::as_str))
}

/// Intern a dotted path segment by segment (`h.next.val` → 3 ids).
pub fn intern_path(path: &str) -> Vec<u32> {
    sym::intern_all(path.split('.'))
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Port {
    Own(Name),        // own(x) port of local var x
    Ref(Name),        // ref(x) port
    SelfOf(Name),     // obj's self port, keyed by obj id
    Field(Name, u32), // obj id, interned field id
}

#[derive(Debug, Clone, PartialEq)]
pub enum ArrayKind {
    Fixed(FieldSort, usize),
    Grow {
        elem: FieldSort,
        slots: Vec<u32>,
        shrink: bool, // true for T[>..<], false for grow-only T[>..]
    },
}

#[derive(Debug, Clone, PartialEq)]
pub struct Obj {
    pub id: Name,
    /// Interned field ids (index = field slot).
    pub fields: Vec<u32>,
    /// Custom type name, if allocated via `alloc(x, T)`.
    /// For an ADT constructor `alloc(x, Circle)` this holds the VARIANT name
    /// (`Circle`); the ADT name is recoverable from the program.
    pub type_name: Option<String>,
    /// ADT constructor tag, if allocated via `alloc(x, C)` where `C` is a
    /// variant of a sum type. Immutable after allocation.
    pub tag: Option<(String, String)>, // (adt, variant)
    /// Array payload: fixed `[T; n]` or Goose-style grow-only/grow-shrink
    /// `T[>..]` / `T[>..<]` (slots are never moved, so refs stay stable).
    pub array: Option<ArrayKind>,
    /// Map key sort, value sort, and live keys → interned field ids.
    pub map: Option<(FieldSort, FieldSort, BTreeMap<String, u32>)>,
}

impl Obj {
    /// Interned id of field `f`, if the object declares it.
    #[cfg(test)]
    #[allow(dead_code)]
    pub fn field_id(&self, f: &str) -> Option<u32> {
        let fi = intern_field(f);
        self.fields.iter().copied().find(|&x| x == fi)
    }
}

/// Dense link: member counters by kind + the singled-out own/self ports.
/// The semantic content is exactly the old `HashSet<Port>`; the counters
/// exist only to make the §2 exact-link check O(1).
#[derive(Debug, Clone, Default, PartialEq)]
pub struct Link {
    pub n_own: u32,
    pub n_ref: u32,
    pub n_self: u32,
    pub n_field: u32,
    /// The (at most one) own port on this link, if any — needed by
    /// `move_field` (rewire own(t) → own(dst)) and by drop diagnostics.
    pub own: Option<Name>,
    /// The (at most one) selfOf port, if any.
    pub self_of: Option<Name>,
}

impl Link {
    pub fn len(&self) -> u32 {
        self.n_own + self.n_ref + self.n_self + self.n_field
    }
    /// §2 exact-link test: exactly {own, selfOf} and nothing else.
    pub fn is_exact_own_self(&self) -> bool {
        self.n_own == 1 && self.n_ref == 0 && self.n_self == 1 && self.n_field == 0
    }
    pub fn n_refs(&self) -> u32 {
        self.n_own + self.n_ref
    }
}

#[derive(Debug, Clone, Default, PartialEq)]
pub struct Frame {
    /// Return address as (interned label id, op index) — None = top-level.
    pub ret: Option<(u32, usize)>,
    /// Interned label id of the return target is stored in `ret`; the caller
    /// var name that receives the result stays a string (frame-local).
    pub ret_dst: Option<String>,
    /// Function whose body this frame runs (`None` for the top-level frame).
    pub fn_name: Option<String>,
    pub owns: HashSet<Name>,
    pub refs: HashSet<Name>,
    pub consts: HashSet<Name>,
    pub labels: HashSet<Name>, // vars holding first-class labels
}

/// The heap: one root, a stack of frames, heap objects; links = partition.
#[derive(Debug, Clone, PartialEq)]
pub struct Heap {
    // Default = empty heap (used as fixpoint seed)
    pub frames: Vec<Frame>, // stack; frames[0] is top-level (ret = None)
    pub objs: HashMap<Name, Obj>,
    /// link id -> dense link. Dead links (len 0) are ignored.
    pub links: Vec<Link>,
    /// port -> link id. Absent means null.
    pub port_link: HashMap<Port, usize>,
    /// D-sorted values held by cnst vars (var name -> value)
    pub values: HashMap<Name, Value>,
    /// D-sorted values held in object fields ((obj id, interned field id) -> value)
    pub field_values: HashMap<(Name, u32), Value>,
    pub next_name: Name,
}

impl Default for Heap {
    fn default() -> Self {
        Self::new()
    }
}

impl Heap {
    pub fn new() -> Self {
        Heap {
            frames: vec![Frame::default()],
            objs: HashMap::new(),
            links: Vec::new(),
            port_link: HashMap::new(),
            values: HashMap::new(),
            field_values: HashMap::new(),
            next_name: 1,
        }
    }

    pub fn write_field(&mut self, obj: Name, field: u32, v: Value) {
        self.field_values.insert((obj, field), v);
    }

    pub fn read_field(&self, obj: Name, field: u32) -> Option<&Value> {
        self.field_values.get(&(obj, field))
    }

    /// Resolve a dotted path (h.next.val) to a field value: start at the
    /// object behind var's own port, then for each field that is a pointer
    /// field, follow the field link to the next object (SelfOf on the same
    /// link); the last segment is read as a data field.
    pub fn resolve_field(&self, var: Name, path: &str) -> Option<&Value> {
        self.resolve_field_ids(var, &intern_path(path))
    }

    /// `resolve_field` over pre-interned path segments (no re-splitting).
    pub fn resolve_field_ids(&self, var: Name, path_ids: &[u32]) -> Option<&Value> {
        if path_ids.is_empty() {
            return None;
        }
        let mut obj_id = self.obj_of_var(var)?;
        for seg in &path_ids[..path_ids.len() - 1] {
            let li = self.link_of(&Port::Field(obj_id, *seg))?;
            obj_id = self.links[li].self_of?;
        }
        self.read_field(obj_id, path_ids[path_ids.len() - 1])
    }

    /// Object id behind var's own OR ref port (a borrow reads through ref).
    pub fn obj_of_var(&self, var: Name) -> Option<Name> {
        for p in [Port::Own(var), Port::Ref(var)] {
            if let Some(li) = self.link_of(&p)
                && let Some(id) = self.links[li].self_of
            {
                return Some(id);
            }
        }
        None
    }

    /// ADT tag (adt, variant) of the object behind var, if any.
    pub fn tag_of_var(&self, var: Name) -> Option<(String, String)> {
        self.obj_of_var(var)
            .and_then(|id| self.objs.get(&id))
            .and_then(|o| o.tag.clone())
    }

    /// If field `f` of obj `obj_id` is a pointer field joined to a live
    /// object, return that object's id; else None (field is null).
    pub fn follow_ptr_field(&self, obj_id: Name, f: &str) -> Option<Name> {
        let li = self.link_of(&Port::Field(obj_id, intern_field(f)))?;
        self.links[li].self_of
    }

    /// `follow_ptr_field` over a pre-interned field id.
    pub fn follow_ptr_field_id(&self, obj_id: Name, fi: u32) -> Option<Name> {
        let li = self.link_of(&Port::Field(obj_id, fi))?;
        self.links[li].self_of
    }

    /// Is field `f` of obj `obj_id` a live pointer (non-null)?
    pub fn field_ptr_nonnull(&self, obj_id: Name, f: &str) -> bool {
        self.follow_ptr_field(obj_id, f).is_some()
    }

    /// Join field `f` of obj `obj_id` into var's link (pointer assignment
    /// `obj.f = var`): the field port and own(var) share a link, and if the
    /// link carries a SelfOf, the field now points at that object.
    pub fn set_ptr_field(&mut self, obj_id: Name, f: &str, var: Name) {
        let fi = intern_field(f);
        if let Some(li) = self.link_of(&Port::Own(var)) {
            self.join(Port::Field(obj_id, fi), li);
        } else {
            // var is null — clear the field
            self.remove_from_link(&Port::Field(obj_id, fi));
        }
    }

    /// Set field `f` of obj `obj_id` to null (remove it from any link).
    pub fn clear_ptr_field(&mut self, obj_id: Name, f: &str) {
        let fi = intern_field(f);
        self.remove_from_link(&Port::Field(obj_id, fi));
    }

    pub fn frame_mut(&mut self) -> &mut Frame {
        self.frames.last_mut().expect("frame stack non-empty")
    }

    /// call: push a new frame with return address and result destination.
    /// `ret_label` is the interned id of the return label.
    pub fn call(
        &mut self,
        ret_label: u32,
        ret_op: usize,
        ret_dst: Option<String>,
        fn_name: String,
    ) {
        self.frames.push(Frame {
            ret: Some((ret_label, ret_op)),
            ret_dst,
            fn_name: Some(fn_name),
            ..Frame::default()
        });
    }

    /// ret: pop the frame; returns the return address of the popped frame.
    pub fn ret(&mut self) -> Option<(u32, usize)> {
        if self.frames.len() <= 1 {
            return None; // top-level ret = halt
        }
        self.frames.pop()?.ret
    }

    pub fn set_value(&mut self, var: Name, v: Value) {
        self.values.insert(var, v);
        self.frame_mut().consts.insert(var);
    }

    pub fn get_value(&self, var: Name) -> Option<&Value> {
        self.values.get(&var)
    }

    pub fn fresh(&mut self) -> Name {
        let n = self.next_name;
        self.next_name += 1;
        n
    }

    pub fn link_of(&self, p: &Port) -> Option<usize> {
        self.port_link.get(p).copied()
    }

    fn new_link_with(&mut self, ports: impl IntoIterator<Item = Port>) -> usize {
        let li = self.links.len();
        let mut link = Link::default();
        for p in ports {
            Self::add_member(&mut link, &p);
            self.port_link.insert(p, li);
        }
        self.links.push(link);
        li
    }

    fn add_member(link: &mut Link, p: &Port) {
        match p {
            Port::Own(n) => {
                link.n_own += 1;
                link.own = Some(*n);
            }
            Port::Ref(_) => link.n_ref += 1,
            Port::SelfOf(n) => {
                link.n_self += 1;
                link.self_of = Some(*n);
            }
            Port::Field(..) => link.n_field += 1,
        }
    }

    fn del_member(link: &mut Link, p: &Port) {
        match p {
            Port::Own(n) => {
                link.n_own = link.n_own.saturating_sub(1);
                if link.own == Some(*n) {
                    link.own = None;
                }
            }
            Port::Ref(_) => link.n_ref = link.n_ref.saturating_sub(1),
            Port::SelfOf(n) => {
                link.n_self = link.n_self.saturating_sub(1);
                if link.self_of == Some(*n) {
                    link.self_of = None;
                }
            }
            Port::Field(..) => link.n_field = link.n_field.saturating_sub(1),
        }
    }

    /// Put port p onto existing link li (joining links).
    pub fn join(&mut self, p: Port, li: usize) {
        self.remove_from_link(&p);
        Self::add_member(&mut self.links[li], &p);
        self.port_link.insert(p, li);
    }

    pub fn remove_from_link(&mut self, p: &Port) {
        if let Some(li) = self.port_link.remove(p) {
            Self::del_member(&mut self.links[li], p);
        }
    }

    /// §9.7: detach port `p` from its link (used when a ref handle moves to
    /// another state scope). Public wrapper for the runner's scope transfer.
    pub fn detach_port(&mut self, p: Port) {
        self.remove_from_link(&p);
    }

    /// Number of referencing (own/ref) ports on the link of var's port.
    pub fn grade_of(&self, var: Name, kind: &str) -> Option<usize> {
        let p = match kind {
            "own" => Port::Own(var),
            "ref" => Port::Ref(var),
            _ => return None,
        };
        self.link_of(&p).map(|li| self.links[li].n_refs() as usize)
    }

    /// Inv helper: if var's port is linked, a live obj must be on the same link.
    pub fn target_alive(&self, var: Name, kind: &str) -> bool {
        let p = match kind {
            "own" => Port::Own(var),
            "ref" => Port::Ref(var),
            _ => return false,
        };
        match self.link_of(&p) {
            None => true, // null port — trivially safe
            Some(li) => self.links[li].n_self > 0,
        }
    }

    pub fn alloc(&mut self, var: Name, fields: Vec<String>) -> Name {
        self.alloc_typed(var, fields, None)
    }

    /// Allocate an object, optionally of a named custom type. For an ADT
    /// constructor, `type_name` is the variant name and `tag` = (adt, variant).
    pub fn alloc_typed(
        &mut self,
        var: Name,
        fields: Vec<String>,
        type_name: Option<String>,
    ) -> Name {
        self.alloc_tagged(var, fields, type_name, None)
    }

    /// Allocate an object with an optional ADT tag (immutable constructor).
    pub fn alloc_tagged(
        &mut self,
        var: Name,
        fields: Vec<String>,
        type_name: Option<String>,
        tag: Option<(String, String)>,
    ) -> Name {
        let id = self.fresh();
        let field_ids = intern_fields(&fields);
        self.objs.insert(
            id,
            Obj {
                id,
                fields: field_ids.clone(),
                type_name,
                tag,
                array: None,
                map: None,
            },
        );
        self.new_link_with([Port::Own(var), Port::SelfOf(id)]);
        for f in &field_ids {
            self.new_link_with([Port::Field(id, *f)]);
        }
        self.frame_mut().owns.insert(var);
        id
    }

    /// Allocate a fixed-size array. Element places are `Field(id, i)` ports
    /// (one link each), so pointer arrays reuse the ordinary link graph.
    pub fn alloc_array(&mut self, var: Name, elem: FieldSort, len: usize) -> Name {
        let id = self.fresh();
        // index i is interned numerically (no per-access string formatting)
        let field_ids: Vec<u32> = (0..len).map(|i| sym::intern_num(i as i64)).collect();
        self.objs.insert(
            id,
            Obj {
                id,
                fields: field_ids.clone(),
                type_name: None,
                tag: None,
                array: Some(ArrayKind::Fixed(elem, len)),
                map: None,
            },
        );
        self.new_link_with([Port::Own(var), Port::SelfOf(id)]);
        for f in &field_ids {
            self.new_link_with([Port::Field(id, *f)]);
        }
        self.frame_mut().owns.insert(var);
        id
    }

    /// Length of an array/grow object (None for ordinary objects).
    pub fn array_len(&self, var: Name) -> Option<usize> {
        self.obj_of_var(var)
            .and_then(|id| self.objs.get(&id))
            .and_then(|o| {
                o.array.as_ref().map(|a| match a {
                    ArrayKind::Fixed(_, n) => *n,
                    ArrayKind::Grow { slots, .. } => slots.len(),
                })
            })
    }

    /// Element sort of an array/grow object.
    pub fn array_elem_sort(&self, obj: Name) -> Option<FieldSort> {
        self.objs.get(&obj)?.array.as_ref().map(|a| match a {
            ArrayKind::Fixed(e, _) | ArrayKind::Grow { elem: e, .. } => e.clone(),
        })
    }

    /// Allocate a Goose-style grow-only `T[>..]` or grow-shrink `T[>..<]`.
    pub fn alloc_grow(&mut self, var: Name, elem: FieldSort, shrink: bool) -> Name {
        let id = self.fresh();
        self.objs.insert(
            id,
            Obj {
                id,
                fields: Vec::new(),
                type_name: None,
                tag: None,
                array: Some(ArrayKind::Grow {
                    elem,
                    slots: Vec::new(),
                    shrink,
                }),
                map: None,
            },
        );
        self.new_link_with([Port::Own(var), Port::SelfOf(id)]);
        self.frame_mut().owns.insert(var);
        id
    }

    /// Grow array: append a slot. Returns the new slot field id and whether
    /// the element sort is a pointer (`@T`). If `dst` is given and the element
    /// is a pointer, binds ref(dst) onto the target's link (a stable ref that
    /// survives later pushes because slots never move).
    pub fn grow_push_ptr(
        &mut self,
        var: Name,
        target: Name,
        dst: Option<Name>,
    ) -> Result<(), String> {
        let id = self.obj_of_var(var).ok_or("array is null")?;
        let fi = {
            let obj = self.objs.get_mut(&id).ok_or("array object gone")?;
            match &mut obj.array {
                Some(ArrayKind::Grow { slots, .. }) => {
                    let fi = sym::intern_num(slots.len() as i64);
                    slots.push(fi);
                    fi
                }
                _ => return Err("variable is not a grow array".into()),
            }
        };
        if let Some(li) = self.link_of(&Port::Own(target)) {
            self.join(Port::Field(id, fi), li);
            if let Some(d) = dst {
                self.join(Port::Ref(d), li);
                self.frame_mut().refs.insert(d);
            }
        } else {
            self.remove_from_link(&Port::Field(id, fi));
            if dst.is_some() {
                return Err("push: source is null — cannot return a ref".into());
            }
        }
        Ok(())
    }

    /// Grow array: append a data value slot. Returns the new slot id.
    pub fn grow_push_value(&mut self, var: Name, v: Value) -> Result<(), String> {
        let id = self.obj_of_var(var).ok_or("array is null")?;
        let fi = {
            let obj = self.objs.get_mut(&id).ok_or("array object gone")?;
            match &mut obj.array {
                Some(ArrayKind::Grow { slots, .. }) => {
                    let fi = sym::intern_num(slots.len() as i64);
                    slots.push(fi);
                    fi
                }
                _ => return Err("variable is not a grow array".into()),
            }
        };
        self.write_field(id, fi, v);
        Ok(())
    }

    /// Is this array grow-shrink (`T[>..<]`)?
    pub fn array_shrinkable(&self, var: Name) -> bool {
        self.obj_of_var(var)
            .and_then(|id| self.objs.get(&id))
            .is_some_and(|o| matches!(o.array, Some(ArrayKind::Grow { shrink: true, .. })))
    }

    /// Pop the last slot of a grow-shrink array (returns obj id + slot id).
    fn grow_pop_slot(&mut self, var: Name) -> Result<(Name, u32), String> {
        if !self.array_shrinkable(var) {
            return Err("pop requires a grow-shrink array T[>..<] (T[>..] is grow-only)".into());
        }
        let id = self.obj_of_var(var).ok_or("array is null")?;
        let obj = self.objs.get_mut(&id).ok_or("array object gone")?;
        match &mut obj.array {
            Some(ArrayKind::Grow { slots, .. }) => {
                let fi = slots.pop().ok_or("pop on empty array")?;
                Ok((id, fi))
            }
            _ => Err("variable is not a grow array".into()),
        }
    }

    fn grow_push_slot_back(&mut self, id: Name, fi: u32) {
        if let Some(obj) = self.objs.get_mut(&id)
            && let Some(ArrayKind::Grow { slots, .. }) = &mut obj.array
        {
            slots.push(fi);
        }
    }

    /// Pop the last data value of a grow-shrink array.
    pub fn grow_pop_value(&mut self, var: Name) -> Result<Value, String> {
        let (id, fi) = self.grow_pop_slot(var)?;
        let is_ptr = self
            .link_of(&Port::Field(id, fi))
            .is_some_and(|li| self.links[li].self_of.is_some());
        if is_ptr {
            self.grow_push_slot_back(id, fi);
            return Err("pop: top element is a pointer — bind a ref variable".into());
        }
        let val = self.read_field(id, fi).cloned();
        self.field_values.remove(&(id, fi));
        self.remove_from_link(&Port::Field(id, fi));
        val.ok_or_else(|| "pop: top element has no value".to_string())
    }

    /// Pop the last pointer element of a grow-shrink array as a ref.
    pub fn grow_pop_ref(&mut self, var: Name, dst: Name) -> Result<(), String> {
        let (id, fi) = self.grow_pop_slot(var)?;
        let li = self.link_of(&Port::Field(id, fi));
        let is_ptr = li.is_some_and(|li| self.links[li].self_of.is_some());
        if !is_ptr {
            self.grow_push_slot_back(id, fi);
            return Err("pop: top element is a data slot, not a pointer".into());
        }
        let li = li.unwrap();
        self.remove_from_link(&Port::Field(id, fi));
        self.join(Port::Ref(dst), li);
        self.frame_mut().refs.insert(dst);
        Ok(())
    }

    fn array_obj_and_index(&self, var: Name, i: i64) -> Result<(Name, u32), String> {
        let id = self.obj_of_var(var).ok_or("array is null or dangling")?;
        let len = self
            .objs
            .get(&id)
            .and_then(|o| o.array.as_ref())
            .map(|a| match a {
                ArrayKind::Fixed(_, n) => *n,
                ArrayKind::Grow { slots, .. } => slots.len(),
            })
            .ok_or("variable is not an array")?;
        if i < 0 || i as usize >= len {
            return Err(format!("array index {i} out of bounds (len {len})"));
        }
        Ok((id, sym::intern_num(i)))
    }

    /// Read a data-array element. `None` means unwritten.
    pub fn array_get(&self, var: Name, i: i64) -> Result<Option<&Value>, String> {
        let (id, key) = self.array_obj_and_index(var, i)?;
        Ok(self.read_field(id, key))
    }

    pub fn array_set(&mut self, var: Name, i: i64, v: Value) -> Result<(), String> {
        let (id, key) = self.array_obj_and_index(var, i)?;
        self.write_field(id, key, v);
        Ok(())
    }

    pub fn array_set_ptr(&mut self, var: Name, i: i64, target: Name) -> Result<(), String> {
        let (id, key) = self.array_obj_and_index(var, i)?;
        let fi = key;
        if let Some(li) = self.link_of(&Port::Own(target)) {
            self.join(Port::Field(id, fi), li);
        } else {
            self.remove_from_link(&Port::Field(id, fi));
        }
        Ok(())
    }

    pub fn array_clear_ptr(&mut self, var: Name, i: i64) -> Result<(), String> {
        let (id, key) = self.array_obj_and_index(var, i)?;
        self.remove_from_link(&Port::Field(id, key));
        Ok(())
    }

    /// Attach an index signature to an allocated custom-type object. Entries
    /// are stored like map entries (key-sort-prefixed field ids), so §2
    /// exact-link `drop` safety extends to index-signature entries.
    pub fn set_index_sig(&mut self, var: Name, key: FieldSort, val: FieldSort) {
        if let Some(id) = self.obj_of_var(var)
            && let Some(o) = self.objs.get_mut(&id)
        {
            o.map = Some((key, val, BTreeMap::new()));
        }
    }

    /// Bounded / unbounded link reachability (§8.1 `link(x, y, depth)`):
    /// - `depth == 1` (default): a direct @T field edge from x's object to
    ///   y's object (one hop).
    /// - `depth > 1`: a path of 1..=depth field hops.
    /// - `depth <= 0`: unbounded reachability over ≥ 0 hops (`link`), where
    ///   x == y (same live object) counts as reachable.
    pub fn link_depth(&self, x: Name, y: Name, depth: i64) -> bool {
        if depth <= 0 {
            return self.link_star(x, y);
        }
        let Some(cur) = self.obj_of_var(x) else {
            return false;
        };
        let Some(goal) = self.obj_of_var(y) else {
            return false;
        };
        let mut frontier = vec![(cur, 0usize)];
        let mut seen = std::collections::HashSet::new();
        seen.insert(cur);
        while let Some((id, hops)) = frontier.pop() {
            if hops as i64 >= depth {
                continue;
            }
            let Some(obj) = self.objs.get(&id) else {
                continue;
            };
            for f in &obj.fields {
                if let Some(li) = self.link_of(&Port::Field(id, *f))
                    && let Some(next) = self.links[li].self_of
                    && seen.insert(next)
                {
                    if next == goal {
                        return true;
                    }
                    frontier.push((next, hops + 1));
                }
            }
        }
        false
    }

    /// Unbounded reachability in the link graph (§8.1, `depth <= 0`):
    /// is y's object reachable from x's object through ≥ 0 pointer-field
    /// hops? x == y (same object) counts as reachable.
    pub fn link_star(&self, x: Name, y: Name) -> bool {
        let Some(cur) = self.obj_of_var(x) else {
            return false;
        };
        let Some(goal) = self.obj_of_var(y) else {
            return false;
        };
        if cur == goal {
            return true;
        }
        let mut seen = std::collections::HashSet::new();
        seen.insert(cur);
        let mut stack = vec![cur];
        while let Some(id) = stack.pop() {
            let Some(obj) = self.objs.get(&id) else {
                continue;
            };
            for f in &obj.fields {
                if let Some(li) = self.link_of(&Port::Field(id, *f))
                    && let Some(next) = self.links[li].self_of
                    && seen.insert(next)
                {
                    if next == goal {
                        return true;
                    }
                    stack.push(next);
                }
            }
        }
        false
    }

    /// Interned field id for a map key (key-sort prefixed so `'a` and `"a"`
    /// never collide, and so map keys never collide with array indices).
    pub fn map_field_id(key_prefix: &str, key: &str) -> u32 {
        sym::intern(&format!("map:{key_prefix}:{key}"))
    }

    /// Allocate a map. Entries are created lazily on first write; pointer
    /// values use `Port::Field(obj, field_id)` links, so §2 drop/exact-link
    /// safety extends to maps.
    pub fn alloc_map(&mut self, var: Name, key: FieldSort, val: FieldSort) -> Name {
        let id = self.fresh();
        self.objs.insert(
            id,
            Obj {
                id,
                fields: Vec::new(),
                type_name: None,
                tag: None,
                array: None,
                map: Some((key, val, BTreeMap::new())),
            },
        );
        self.new_link_with([Port::Own(var), Port::SelfOf(id)]);
        self.frame_mut().owns.insert(var);
        id
    }

    /// `(obj_id, key_sort, value_sort)` for a map var.
    pub fn map_info(&self, var: Name) -> Option<(Name, FieldSort, FieldSort)> {
        let id = self.obj_of_var(var)?;
        let (k, v, _) = self.objs.get(&id)?.map.as_ref()?;
        Some((id, k.clone(), v.clone()))
    }

    pub fn map_len(&self, var: Name) -> Option<usize> {
        let id = self.obj_of_var(var)?;
        self.objs.get(&id)?.map.as_ref().map(|(_, _, m)| m.len())
    }

    pub fn map_has_key(&self, var: Name, field: u32) -> bool {
        let Some(id) = self.obj_of_var(var) else {
            return false;
        };
        let Some(o) = self.objs.get(&id) else {
            return false;
        };
        o.map
            .as_ref()
            .is_some_and(|(_, _, m)| m.values().any(|&f| f == field))
    }

    pub fn map_key_texts(&self, var: Name) -> Option<Vec<String>> {
        let id = self.obj_of_var(var)?;
        self.objs
            .get(&id)?
            .map
            .as_ref()
            .map(|(_, _, m)| m.keys().cloned().collect())
    }

    pub fn map_get(&self, var: Name, field: u32) -> Option<&Value> {
        let id = self.obj_of_var(var)?;
        self.read_field(id, field)
    }

    pub fn map_set(&mut self, var: Name, field: u32, key: &str, v: Value) -> Result<(), String> {
        let id = self.map_info(var).ok_or("variable is not a map")?.0;
        if let Some(o) = self.objs.get_mut(&id)
            && let Some((_, _, m)) = o.map.as_mut()
        {
            m.insert(key.to_string(), field);
        }
        self.write_field(id, field, v);
        Ok(())
    }

    pub fn map_set_ptr(
        &mut self,
        var: Name,
        field: u32,
        key: &str,
        target: Option<Name>,
    ) -> Result<(), String> {
        let id = self.map_info(var).ok_or("variable is not a map")?.0;
        if let Some(o) = self.objs.get_mut(&id)
            && let Some((_, _, m)) = o.map.as_mut()
        {
            m.insert(key.to_string(), field);
        }
        match target.and_then(|t| self.link_of(&Port::Own(t))) {
            Some(li) => self.join(Port::Field(id, field), li),
            None => self.remove_from_link(&Port::Field(id, field)),
        }
        Ok(())
    }

    pub fn map_remove(&mut self, var: Name, field: u32) -> Result<(), String> {
        let id = self.map_info(var).ok_or("variable is not a map")?.0;
        self.field_values.remove(&(id, field));
        self.remove_from_link(&Port::Field(id, field));
        if let Some(o) = self.objs.get_mut(&id)
            && let Some((_, _, m)) = o.map.as_mut()
        {
            m.retain(|_, &mut f| f != field);
        }
        Ok(())
    }

    /// The §2 drop rule: the link must be EXACTLY {own(x), selfOf(s)} —
    /// enforced by matching, which is what makes UAF/double-free unconstructible.
    pub fn drop(&mut self, var: Name) -> Result<(), String> {
        let p = Port::Own(var);
        let li = self
            .link_of(&p)
            .ok_or_else(|| format!("drop(own port {var}): the own port is null — already dropped or never allocated (double-free / use-after-free blocked by the exact-link match, §2)"))?;
        // §2 exact-link rule: the link must be EXACTLY {own(var), selfOf(obj)}.
        // Any extra port — a ref (borrow), another own, or a field port (the
        // object is pointed to by some obj.f) — blocks the drop.
        let (n_refs, n_members, exact, self_of) = {
            let l = &self.links[li];
            (l.n_refs(), l.len(), l.is_exact_own_self(), l.self_of)
        };
        if !exact || self_of.is_none() {
            return Err(format!(
                "drop(own port {var}): link has {n_refs} referencing port(s) and {n_members} member(s), the drop rule needs exactly {{own, selfOf}} — a borrow or a pointer field (obj.f) is still joined to this link, so freeing would leave a dangling reference (blocked by the exact-link match, §2)",
            ));
        }
        let obj_id = self_of.unwrap();
        if let Some(obj) = self.objs.remove(&obj_id) {
            for f in &obj.fields {
                self.remove_from_link(&Port::Field(obj_id, *f));
            }
        }
        // v0.2.6 audit fix: clean up stale value entries for the dropped object
        self.field_values.retain(|(obj, _), _| *obj != obj_id);
        self.remove_from_link(&Port::SelfOf(obj_id));
        self.remove_from_link(&p); // own(x) becomes null
        self.values.remove(&var);
        self.frame_mut().owns.remove(&var);
        Ok(())
    }

    /// Move an own handle across a frame boundary (call argument or return
    /// value). The top frame is the destination; the one below is the source.
    pub fn transfer_own(&mut self, from: Name, to: Name) -> Result<(), String> {
        let li = self.port_link.remove(&Port::Own(from)).ok_or_else(|| {
            format!("cannot pass own port {from}: it is null (already moved or dropped)")
        })?;
        self.remove_from_link(&Port::Own(to));
        {
            let link = &mut self.links[li];
            Self::del_member(link, &Port::Own(from));
            Self::add_member(link, &Port::Own(to));
        }
        self.port_link.insert(Port::Own(to), li);
        if self.frames.len() >= 2 {
            let callee = self.frames.len() - 1;
            self.frames[callee - 1].owns.remove(&from);
            self.frames[callee].owns.insert(to);
        }
        Ok(())
    }

    /// Rewire the own port of `from` onto the link as own(to) (move semantics).
    pub fn rewire_own(&mut self, from: Name, to: Name) {
        // clear any stale own(to) port first (move consumes the dst handle)
        self.remove_from_link(&Port::Own(to));
        if let Some(li) = self.port_link.remove(&Port::Own(from)) {
            let link = &mut self.links[li];
            Self::del_member(link, &Port::Own(from));
            Self::add_member(link, &Port::Own(to));
            self.port_link.insert(Port::Own(to), li);
            self.frame_mut().owns.remove(&from);
            self.frame_mut().owns.insert(to);
        }
    }

    /// Move out of a pointer field: `dst = move src.path` — the field port is
    /// removed from the target link and own(dst) takes the place of the
    /// target's own port. Errors if the field is null or if dst already
    /// owns a live object (that would leak — drop(dst) first).
    pub fn move_field(&mut self, src_var: Name, path: &str, dst_var: Name) -> Result<(), String> {
        self.move_field_ids(src_var, &intern_path(path), dst_var, path)
    }

    /// `move_field` over pre-interned path segments (`path` is kept only for
    /// error messages).
    pub fn move_field_ids(
        &mut self,
        src_var: Name,
        path_ids: &[u32],
        dst_var: Name,
        path: &str,
    ) -> Result<(), String> {
        if path_ids.is_empty() {
            return Err("move: empty path".into());
        }
        let mut obj = self
            .obj_of_var(src_var)
            .ok_or_else(|| format!("move {src_var}.{path}: {src_var} is null"))?;
        for seg in &path_ids[..path_ids.len() - 1] {
            let seg_name = sym::name(*seg);
            obj = self.follow_ptr_field_id(obj, *seg).ok_or_else(|| {
                format!("move {src_var}.{path}: intermediate field '{seg_name}' is null")
            })?;
        }
        let f = path.rsplit('.').next().unwrap_or(path);
        let fi = path_ids[path_ids.len() - 1];
        // If dst == src (h = move h.next), the old handle is consumed by the
        // move itself — that's the idiomatic list walk. Otherwise dst must be
        // free, or it would leak its object.
        if dst_var != src_var && self.obj_of_var(dst_var).is_some() {
            return Err(format!(
                "move {src_var}.{path}: var {dst_var} already owns an object — drop({dst_var}) first (move consumes the old handle)"
            ));
        }
        let fli = self.link_of(&Port::Field(obj, fi)).ok_or_else(|| {
            format!("move {src_var}.{path}: field '{f}' is null — nothing to move")
        })?;
        let target_own = self.links[fli].own;
        // remove the field port from the target link
        self.remove_from_link(&Port::Field(obj, fi));
        match target_own {
            Some(t) => {
                // rewire own(t) → own(dst). When dst == src (h = move h.next)
                // own(src) sits on the *source* link; drop it from there so
                // the move is a clean transfer of ownership.
                if t != dst_var {
                    self.port_link.remove(&Port::Own(t));
                    let link = &mut self.links[fli];
                    Self::del_member(link, &Port::Own(t));
                }
                if dst_var != src_var {
                    self.remove_from_link(&Port::Own(dst_var));
                }
                self.remove_from_link(&Port::Own(src_var));
                {
                    let link = &mut self.links[fli];
                    Self::add_member(link, &Port::Own(dst_var));
                }
                self.port_link.insert(Port::Own(dst_var), fli);
                self.frame_mut().owns.remove(&src_var);
                self.frame_mut().owns.remove(&t);
                self.frame_mut().owns.insert(dst_var);
            }
            None => {
                self.remove_from_link(&Port::Own(src_var));
                self.join(Port::Own(dst_var), fli);
                self.frame_mut().owns.remove(&src_var);
                self.frame_mut().owns.insert(dst_var);
            }
        }
        Ok(())
    }

    pub fn borrow(&mut self, y: Name, x: Name) -> Result<(), String> {
        let px = Port::Own(x);
        let li = self.link_of(&px).ok_or_else(|| {
            format!(
                "borrow(ref port {y}, own port {x}): own({x}) is null — cannot borrow a null handle"
            )
        })?;
        self.join(Port::Ref(y), li); // ref(y) joins x's link — grade goes 1 → ω
        self.frame_mut().refs.insert(y);
        Ok(())
    }

    /// Bind ref var `y` to the object reached through the pointer field
    /// `f` of obj `obj_id` (read of a pointer field: `y = x.f` where f: @T).
    pub fn borrow_field(&mut self, y: Name, obj_id: Name, f: &str) -> Result<(), String> {
        let fi = intern_field(f);
        self.borrow_field_id(y, obj_id, fi, f)
    }

    pub fn borrow_field_id(
        &mut self,
        y: Name,
        obj_id: Name,
        fi: u32,
        label: &str,
    ) -> Result<(), String> {
        let li = self
            .link_of(&Port::Field(obj_id, fi))
            .ok_or_else(|| format!("read ref: field '{label}' is null — nothing to bind"))?;
        self.join(Port::Ref(y), li);
        self.frame_mut().refs.insert(y);
        Ok(())
    }

    /// Lattice join of two heaps (used by the checker at merge points).
    ///
    /// - objs: union by id; when both sides have the object, keep the
    ///   type_name if either side has one, and union the field lists.
    /// - links: the union of the two partitions — links sharing a port are
    ///   merged (union-find over ports). Ports linked on only one side keep
    ///   their (single-sided) link; ports linked on neither side stay null.
    /// - values / field_values: keep only entries present and equal on both
    ///   sides (⊤ otherwise) — same discipline as the summary's `lit`.
    /// - frames: keep `a`'s (the checker works on a single abstract frame).
    pub fn join_heaps(a: &Heap, b: &Heap) -> Heap {
        // --- objects ---
        let mut objs: HashMap<Name, Obj> = HashMap::new();
        for src in [&a.objs, &b.objs] {
            for (id, o) in src {
                let e = objs.entry(*id).or_insert_with(|| o.clone());
                if e.type_name.is_none() {
                    e.type_name = o.type_name.clone();
                }
                if e.tag.is_none() {
                    e.tag = o.tag.clone();
                }
                if e.array.is_none() {
                    e.array = o.array.clone();
                }
                for f in &o.fields {
                    if !e.fields.contains(f) {
                        e.fields.push(*f);
                    }
                }
            }
        }
        // --- links: union-find over ports ---
        fn find(p: &Port, parent: &mut HashMap<Port, Port>) -> Port {
            // find root without holding a borrow across the loop
            let mut root = p.clone();
            loop {
                match parent.get(&root) {
                    Some(q) if *q != root => root = q.clone(),
                    _ => break,
                }
            }
            // path compression
            let mut cur = p.clone();
            loop {
                let next = match parent.get(&cur) {
                    Some(q) if *q != cur => q.clone(),
                    _ => break,
                };
                parent.insert(cur, root.clone());
                cur = next;
            }
            root
        }
        fn union(x: &Port, y: &Port, parent: &mut HashMap<Port, Port>) {
            let rx = find(x, parent);
            let ry = find(y, parent);
            if rx != ry {
                parent.insert(rx, ry);
            }
        }
        let mut parent: HashMap<Port, Port> = HashMap::new();
        // rebuild: for each link in either heap, union all its members
        for src_ports in [&a.port_link, &b.port_link] {
            // group ports by link
            let mut by_link: HashMap<usize, Vec<Port>> = HashMap::new();
            for (p, &li) in src_ports {
                by_link.entry(li).or_default().push(p.clone());
            }
            for (_, ports) in by_link {
                let mut it = ports.iter();
                if let Some(first) = it.next() {
                    for p in it {
                        union(first, p, &mut parent);
                    }
                }
            }
        }
        let mut roots: HashMap<Port, Vec<Port>> = HashMap::new();
        // v0.2.6 audit fix: deduplicate ports — a port may appear in both
        // heaps, and we must not add it twice to the same link.
        let mut all_ports: Vec<Port> = a
            .port_link
            .keys()
            .chain(b.port_link.keys())
            .cloned()
            .collect();
        all_ports.sort();
        all_ports.dedup();
        for p in &all_ports {
            let r = find(p, &mut parent);
            roots.entry(r).or_default().push(p.clone());
        }
        // canonical order: sort links by their sorted port keys so that two
        // structurally equal heaps compare equal (the checker's fixpoint
        // relies on PartialEq to detect convergence).
        let mut sorted_roots: Vec<Vec<Port>> = roots.into_values().collect();
        sorted_roots.sort();
        let mut links: Vec<Link> = Vec::new();
        let mut port_link: HashMap<Port, usize> = HashMap::new();
        for members in sorted_roots {
            let li = links.len();
            let mut link = Link::default();
            for p in &members {
                // recompute counters from the members themselves
                Heap::add_member(&mut link, p);
                port_link.insert(p.clone(), li);
            }
            links.push(link);
        }
        // --- values: keep-if-equal ---
        let values = a
            .values
            .iter()
            .filter(|(k, v)| b.values.get(*k) == Some(v))
            .map(|(k, v)| (*k, v.clone()))
            .collect();
        let field_values = a
            .field_values
            .iter()
            .filter(|(k, v)| b.field_values.get(*k) == Some(v))
            .map(|(k, v)| (*k, v.clone()))
            .collect();
        Heap {
            frames: a.frames.clone(),
            objs,
            links,
            port_link,
            values,
            field_values,
            next_name: a.next_name.max(b.next_name),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn heap_with_obj(var: Name, fields: &[&str]) -> (Heap, Name) {
        let mut h = Heap::new();
        let fs: Vec<String> = fields.iter().map(|s| s.to_string()).collect();
        let obj = h.alloc(var, fs);
        (h, obj)
    }

    #[test]
    fn alloc_creates_exact_own_self_link_per_field() {
        let (h, obj) = heap_with_obj(1, &["next", "val"]);
        let li = h.link_of(&Port::Own(1)).unwrap();
        assert!(h.links[li].is_exact_own_self());
        assert_eq!(h.links[li].self_of, Some(obj));
        // each field port sits on its own singleton link
        for f in ["next", "val"] {
            let fli = h.link_of(&Port::Field(obj, intern_field(f))).unwrap();
            assert_eq!(h.links[fli].len(), 1);
            assert!(h.links[fli].n_field == 1);
        }
    }

    #[test]
    fn drop_succeeds_only_on_exact_link() {
        let (mut h, _obj) = heap_with_obj(1, &["next"]);
        assert!(h.drop(1).is_ok());
        // after drop the own port is null
        assert!(h.link_of(&Port::Own(1)).is_none());
        // double drop fails with the §2 message
        let e = h.drop(1).unwrap_err();
        assert!(e.contains("double-free"), "{e}");
    }

    #[test]
    fn borrow_blocks_drop_via_counter() {
        let (mut h, _obj) = heap_with_obj(1, &["next"]);
        h.borrow(2, 1).unwrap();
        let li = h.link_of(&Port::Own(1)).unwrap();
        assert_eq!(h.links[li].n_ref, 1);
        assert!(!h.links[li].is_exact_own_self());
        let e = h.drop(1).unwrap_err();
        assert!(e.contains("2 referencing port(s)"), "{e}"); // own + ref
        assert!(e.contains("3 member(s)"), "{e}"); // own + ref + selfOf
    }

    #[test]
    fn pointer_field_joins_and_blocks_drop() {
        let (mut h, h_obj) = heap_with_obj(1, &["next"]);
        let _t = h.alloc(2, vec!["val".into()]);
        h.set_ptr_field(h_obj, "next", 2);
        // t's link now has a field port from h.next
        let tli = h.link_of(&Port::Own(2)).unwrap();
        assert_eq!(h.links[tli].n_field, 1);
        let e = h.drop(2).unwrap_err();
        assert!(e.contains("member(s)"), "{e}");
        // clearing the field frees the link again
        h.clear_ptr_field(h_obj, "next");
        assert!(h.drop(2).is_ok());
    }

    #[test]
    fn move_field_transfers_ownership_along_the_edge() {
        let (mut h, h_obj) = heap_with_obj(1, &["next"]);
        let t = h.alloc(2, vec!["val".into()]);
        h.set_ptr_field(h_obj, "next", 2);
        h.write_field(t, intern_field("val"), Value::Int(9));
        // h = move h.next  (dst == src is the idiomatic list walk)
        h.move_field(1, "next", 1).unwrap();
        // now own(1) sits on t's old link; h resolves to t
        assert_eq!(h.obj_of_var(1), Some(t));
        assert_eq!(h.resolve_field(1, "val"), Some(&Value::Int(9)));
        // the old object is gone from h's perspective: field port detached
        assert!(
            h.link_of(&Port::Field(h_obj, intern_field("next")))
                .is_none()
        );
    }

    #[test]
    fn transfer_own_across_frames_moves_the_port() {
        let (mut h, _obj) = heap_with_obj(1, &["next"]);
        h.call(sym::intern("start"), 1, None, "f".into());
        assert_eq!(h.frames.len(), 2);
        h.transfer_own(1, 3).unwrap();
        assert!(h.link_of(&Port::Own(1)).is_none());
        assert!(h.link_of(&Port::Own(3)).is_some());
        // ret pops and returns the (label_id, opidx) pair
        let ret = h.ret();
        assert_eq!(ret, Some((sym::intern("start"), 1)));
        assert_eq!(h.frames.len(), 1);
    }

    #[test]
    fn array_slots_intern_numerically_and_share_links() {
        let mut h = Heap::new();
        let arr = h.alloc_array(1, FieldSort::Int, 3);
        h.array_set(1, 0, Value::Int(42)).unwrap();
        assert_eq!(h.array_get(1, 0).unwrap(), Some(&Value::Int(42)));
        // index slot id is the numeric intern, not a fresh string id
        let key = sym::intern_num(0);
        assert!(h.link_of(&Port::Field(arr, key)).is_some());
        // out of bounds
        assert!(h.array_get(1, 3).unwrap_err().contains("out of bounds"));
        assert!(
            h.array_set(1, -1, Value::Int(0))
                .unwrap_err()
                .contains("out of bounds")
        );
        assert_eq!(h.array_len(1), Some(3));
    }

    #[test]
    fn join_heaps_merges_links_and_keeps_agreeing_values_only() {
        let (mut a, a_obj) = heap_with_obj(1, &["next", "val"]);
        a.write_field(a_obj, intern_field("val"), Value::Int(1));
        a.set_value(5, Value::Int(10));
        let (mut b, b_obj) = heap_with_obj(1, &["next", "val"]);
        b.write_field(b_obj, intern_field("val"), Value::Int(2)); // disagrees
        b.set_value(5, Value::Int(10)); // agrees
        b.set_value(6, Value::Int(99)); // only in b
        let j = Heap::join_heaps(&a, &b);
        // val disagrees → ⊤ (absent); acc agrees → kept; only-in-b → absent
        let j_obj = if a_obj == b_obj { a_obj } else { b_obj };
        assert!(j.read_field(j_obj, intern_field("val")).is_none());
        assert_eq!(j.get_value(5), Some(&Value::Int(10)));
        assert_eq!(j.get_value(6), None);
        // links: both heaps linked own(1) with their own selfOf — the union
        // merges them into one link. v0.2.6 audit fix: ports are deduplicated,
        // so counters reflect distinct ports (1 own, 1 selfOf, not 2 each).
        let li = j.link_of(&Port::Own(1)).unwrap();
        assert_eq!(j.links[li].n_own, 1);
        assert_eq!(j.links[li].n_self, 1);
        assert_eq!(j.links[li].n_ref, 0);
        assert_eq!(j.links[li].n_field, 0);
    }

    #[test]
    fn interned_field_ids_make_ports_structural_across_heaps() {
        // the whole point of the global interner: Port::Field built in two
        // different Heap values must be equal
        let (a, a_obj) = heap_with_obj(1, &["val"]);
        let (b, b_obj) = heap_with_obj(1, &["val"]);
        let pa = Port::Field(a_obj, intern_field("val"));
        let pb = Port::Field(b_obj, intern_field("val"));
        assert_eq!(pa, pb, "same field id from different heaps");
        assert_eq!(
            a.port_link.get(&pa),
            b.port_link.get(&pb).map(|_| a.port_link[&pa]).as_ref()
        );
    }

    // ---- v0.2.5 grow-array / link heap tests ----

    #[test]
    fn grow_array_push_len_pop_and_shrink_flag() {
        let mut h = Heap::default();
        let a = h.fresh();
        h.alloc_grow(a, FieldSort::Int, false);
        assert_eq!(h.array_len(a), Some(0));
        assert!(!h.array_shrinkable(a));
        h.grow_push_value(a, Value::Int(3)).unwrap();
        h.grow_push_value(a, Value::Int(4)).unwrap();
        assert_eq!(h.array_len(a), Some(2));
        assert!(h.grow_pop_value(a).is_err()); // grow-only: rejects pop
        let s = h.fresh();
        h.alloc_grow(s, FieldSort::Int, true);
        h.grow_push_value(s, Value::Int(9)).unwrap();
        assert!(h.array_shrinkable(s));
        assert_eq!(h.grow_pop_value(s).unwrap(), Value::Int(9));
        assert_eq!(h.array_len(s), Some(0));
    }

    #[test]
    fn grow_array_ptr_ref_stability() {
        let mut h = Heap::default();
        let arr = h.fresh();
        h.alloc_grow(arr, FieldSort::Ptr("N".into()), false);
        let p = h.fresh();
        h.alloc(p, vec!["v".into()]);
        let r = h.fresh();
        h.grow_push_ptr(arr, p, Some(r)).unwrap();
        // push more elements — the earlier ref stays on p's link
        let p2 = h.fresh();
        h.alloc(p2, vec!["v".into()]);
        h.grow_push_ptr(arr, p2, None).unwrap();
        assert_eq!(h.array_len(arr), Some(2));
        assert_eq!(h.link_of(&Port::Ref(r)), h.link_of(&Port::Own(p)));
        assert!(h.drop(p).is_err()); // exact-link rule blocks drop
    }

    #[test]
    fn link_star_walks_multihop_and_cycles() {
        let mut h = Heap::default();
        let a = h.fresh();
        let b = h.fresh();
        let c = h.fresh();
        let oa = h.alloc(a, vec!["next".into()]);
        let ob = h.alloc(b, vec!["next".into()]);
        let oc = h.alloc(c, vec!["next".into()]);
        h.set_ptr_field(oa, "next", b);
        h.set_ptr_field(ob, "next", c);
        assert!(h.link_star(a, c));
        assert!(h.link_star(a, a));
        assert!(!h.link_star(c, a));
        // cycle: c.next = a — terminates
        h.set_ptr_field(oc, "next", a);
        assert!(h.link_star(c, b));
    }

    #[test]
    fn link_depth_default_bounded_and_unbounded() {
        let mut h = Heap::default();
        let a = h.fresh();
        let b = h.fresh();
        let c = h.fresh();
        let oa = h.alloc(a, vec!["next".into()]);
        let ob = h.alloc(b, vec!["next".into()]);
        let _oc = h.alloc(c, vec!["next".into()]);
        h.set_ptr_field(oa, "next", b);
        h.set_ptr_field(ob, "next", c);
        // depth 1 (default): direct field edge only
        assert!(h.link_depth(a, b, 1));
        assert!(!h.link_depth(a, c, 1));
        assert!(!h.link_depth(a, a, 1));
        // depth 2: up to two hops
        assert!(h.link_depth(a, c, 2));
        assert!(!h.link_depth(c, a, 2));
        // depth <= 0: unbounded, >= 0 hops
        assert!(h.link_depth(a, c, 0));
        assert!(h.link_depth(a, a, -1));
        assert!(!h.link_depth(c, a, 0));
    }
}
