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
use std::collections::{HashMap, HashSet};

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
    /// Array element sort and length, if this is `[T; n]`.
    pub array: Option<(FieldSort, usize)>,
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
    next_name: Name,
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

    fn remove_from_link(&mut self, p: &Port) {
        if let Some(li) = self.port_link.remove(p) {
            Self::del_member(&mut self.links[li], p);
        }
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
                array: Some((elem, len)),
            },
        );
        self.new_link_with([Port::Own(var), Port::SelfOf(id)]);
        for f in &field_ids {
            self.new_link_with([Port::Field(id, *f)]);
        }
        self.frame_mut().owns.insert(var);
        id
    }

    /// Length of an array object (None for ordinary objects).
    pub fn array_len(&self, var: Name) -> Option<usize> {
        self.obj_of_var(var)
            .and_then(|id| self.objs.get(&id))
            .and_then(|o| o.array.as_ref().map(|(_, n)| *n))
    }

    fn array_obj_and_index(&self, var: Name, i: i64) -> Result<(Name, u32), String> {
        let id = self.obj_of_var(var).ok_or("array is null or dangling")?;
        let len = self
            .objs
            .get(&id)
            .and_then(|o| o.array.as_ref().map(|(_, n)| *n))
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
        self.remove_from_link(&Port::SelfOf(obj_id));
        self.remove_from_link(&p); // own(x) becomes null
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
        let li = self
            .link_of(&Port::Field(obj_id, fi))
            .ok_or_else(|| format!("read ref: field '{f}' is null — nothing to bind"))?;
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
        let all_ports: Vec<Port> = a
            .port_link
            .keys()
            .chain(b.port_link.keys())
            .cloned()
            .collect();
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
