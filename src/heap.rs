//! Abstract bigraph heap: place graph (root/frame/obj tree) + link graph
//! (partition of ports into links). Mirrors §1 of the idea doc.
//!
//! Convention: a port with no entry in `port_link` is null (singleton {p}).

use std::collections::{HashMap, HashSet};

pub type Name = u32;

/// D-sorted data value stored on cnst ports (§1, extended 2026-12-11).
pub use crate::ast::{FieldSort, Value};

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Port {
    Own(Name),           // own(x) port of local var x
    Ref(Name),           // ref(x) port
    SelfOf(Name),        // obj's self port, keyed by obj id
    Field(Name, String), // obj id, field name
}

#[derive(Debug, Clone, PartialEq)]
pub struct Obj {
    pub id: Name,
    pub fields: Vec<String>,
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

#[derive(Debug, Clone, Default, PartialEq)]
pub struct Frame {
    pub ret: Option<String>, // return address label (None = top-level)
    /// Caller variable that receives this call's result (`dst = call(...)`).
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
    /// link id -> set of ports. Empty sets are dead and ignored.
    pub links: Vec<HashSet<Port>>,
    /// port -> link id. Absent means null.
    pub port_link: HashMap<Port, usize>,
    /// D-sorted values held by cnst vars (var name -> value)
    pub values: HashMap<Name, Value>,
    /// D-sorted values held in object fields ((obj id, field) -> value)
    pub field_values: HashMap<(Name, String), Value>,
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

    pub fn write_field(&mut self, obj: Name, field: &str, v: Value) {
        self.field_values.insert((obj, field.to_string()), v);
    }

    pub fn read_field(&self, obj: Name, field: &str) -> Option<&Value> {
        self.field_values.get(&(obj, field.to_string()))
    }

    /// Resolve a dotted path (h.next.val) to a field value: start at the
    /// object behind var's own port, then for each field that is a pointer
    /// field, follow the field link to the next object (SelfOf on the same
    /// link); the last segment is read as a data field.
    pub fn resolve_field(&self, var: Name, path: &str) -> Option<&Value> {
        let parts: Vec<&str> = path.split('.').collect();
        if parts.is_empty() {
            return None;
        }
        let mut obj_id = self.obj_of_var(var)?;
        for seg in &parts[..parts.len() - 1] {
            obj_id = self.follow_ptr_field(obj_id, seg)?;
        }
        self.read_field(obj_id, parts[parts.len() - 1])
    }

    /// Object id behind var's own OR ref port (a borrow reads through ref).
    pub fn obj_of_var(&self, var: Name) -> Option<Name> {
        for p in [Port::Own(var), Port::Ref(var)] {
            if let Some(li) = self.link_of(&p)
                && let Some(id) = self.links[li].iter().find_map(|q| match q {
                    Port::SelfOf(id) => Some(*id),
                    _ => None,
                })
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
        let li = self.link_of(&Port::Field(obj_id, f.to_string()))?;
        self.links[li].iter().find_map(|p| match p {
            Port::SelfOf(id) => Some(*id),
            _ => None,
        })
    }

    /// Is field `f` of obj `obj_id` a live pointer (non-null)?
    pub fn field_ptr_nonnull(&self, obj_id: Name, f: &str) -> bool {
        self.follow_ptr_field(obj_id, f).is_some()
    }

    /// Join field `f` of obj `obj_id` into var's link (pointer assignment
    /// `obj.f = var`): the field port and own(var) share a link, and if the
    /// link carries a SelfOf, the field now points at that object.
    pub fn set_ptr_field(&mut self, obj_id: Name, f: &str, var: Name) {
        if let Some(li) = self.link_of(&Port::Own(var)) {
            self.join(Port::Field(obj_id, f.to_string()), li);
        } else {
            // var is null — clear the field
            self.remove_from_link(&Port::Field(obj_id, f.to_string()));
        }
    }

    /// Set field `f` of obj `obj_id` to null (remove it from any link).
    pub fn clear_ptr_field(&mut self, obj_id: Name, f: &str) {
        self.remove_from_link(&Port::Field(obj_id, f.to_string()));
    }

    pub fn frame_mut(&mut self) -> &mut Frame {
        self.frames.last_mut().expect("frame stack non-empty")
    }

    /// call: push a new frame with return address and result destination.
    pub fn call(&mut self, ret: String, ret_dst: Option<String>, fn_name: String) {
        self.frames.push(Frame {
            ret: Some(ret),
            ret_dst,
            fn_name: Some(fn_name),
            ..Frame::default()
        });
    }

    /// ret: pop the frame; returns the return address of the popped frame.
    pub fn ret(&mut self) -> Option<String> {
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
        let s: HashSet<Port> = ports.into_iter().collect();
        for p in &s {
            self.port_link.insert(p.clone(), li);
        }
        self.links.push(s);
        li
    }

    /// Put port p onto existing link li (joining links).
    pub fn join(&mut self, p: Port, li: usize) {
        self.remove_from_link(&p);
        self.links[li].insert(p.clone());
        self.port_link.insert(p, li);
    }

    fn remove_from_link(&mut self, p: &Port) {
        if let Some(li) = self.port_link.remove(p) {
            self.links[li].remove(p);
        }
    }

    /// Number of referencing (own/ref) ports on the link of var's port.
    pub fn grade_of(&self, var: Name, kind: &str) -> Option<usize> {
        let p = match kind {
            "own" => Port::Own(var),
            "ref" => Port::Ref(var),
            _ => return None,
        };
        self.link_of(&p).map(|li| {
            self.links[li]
                .iter()
                .filter(|q| matches!(q, Port::Own(_) | Port::Ref(_)))
                .count()
        })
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
            Some(li) => self.links[li].iter().any(|q| matches!(q, Port::SelfOf(_))),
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
        self.objs.insert(
            id,
            Obj {
                id,
                fields: fields.clone(),
                type_name,
                tag,
                array: None,
            },
        );
        self.new_link_with([Port::Own(var), Port::SelfOf(id)]);
        for f in &fields {
            self.new_link_with([Port::Field(id, f.clone())]);
        }
        self.frame_mut().owns.insert(var);
        id
    }

    /// Allocate a fixed-size array. Element places are `Field(id, "i")` ports
    /// (one link each), so pointer arrays reuse the ordinary link graph.
    pub fn alloc_array(&mut self, var: Name, elem: FieldSort, len: usize) -> Name {
        let id = self.fresh();
        let fields: Vec<String> = (0..len).map(|i| i.to_string()).collect();
        self.objs.insert(
            id,
            Obj {
                id,
                fields: fields.clone(),
                type_name: None,
                tag: None,
                array: Some((elem, len)),
            },
        );
        self.new_link_with([Port::Own(var), Port::SelfOf(id)]);
        for f in &fields {
            self.new_link_with([Port::Field(id, f.clone())]);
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

    fn array_obj_and_index(&self, var: Name, i: i64) -> Result<(Name, String), String> {
        let id = self.obj_of_var(var).ok_or("array is null or dangling")?;
        let len = self
            .objs
            .get(&id)
            .and_then(|o| o.array.as_ref().map(|(_, n)| *n))
            .ok_or("variable is not an array")?;
        if i < 0 || i as usize >= len {
            return Err(format!("array index {i} out of bounds (len {len})"));
        }
        Ok((id, i.to_string()))
    }

    /// Read a data-array element. `None` means unwritten.
    pub fn array_get(&self, var: Name, i: i64) -> Result<Option<&Value>, String> {
        let (id, key) = self.array_obj_and_index(var, i)?;
        Ok(self.read_field(id, &key))
    }

    pub fn array_set(&mut self, var: Name, i: i64, v: Value) -> Result<(), String> {
        let (id, key) = self.array_obj_and_index(var, i)?;
        self.write_field(id, &key, v);
        Ok(())
    }

    pub fn array_set_ptr(&mut self, var: Name, i: i64, target: Name) -> Result<(), String> {
        let (id, key) = self.array_obj_and_index(var, i)?;
        self.set_ptr_field(id, &key, target);
        Ok(())
    }

    pub fn array_clear_ptr(&mut self, var: Name, i: i64) -> Result<(), String> {
        let (id, key) = self.array_obj_and_index(var, i)?;
        self.clear_ptr_field(id, &key);
        Ok(())
    }

    /// The §2 drop rule: the link must be EXACTLY {own(x), selfOf(s)} —
    /// enforced by matching, which is what makes UAF/double-free unconstructible.
    pub fn drop(&mut self, var: Name) -> Result<(), String> {
        let p = Port::Own(var);
        let li = self
            .link_of(&p)
            .ok_or_else(|| format!("drop(own port {var}): the own port is null — already dropped or never allocated (double-free / use-after-free blocked by the exact-link match, §2)"))?;
        let members = self.links[li].clone();
        let n_refs = members
            .iter()
            .filter(|q| matches!(q, Port::Own(_) | Port::Ref(_)))
            .count();
        // §2 exact-link rule: the link must be EXACTLY {own(var), selfOf(obj)}.
        // Any extra port — a ref (borrow), another own, or a field port (the
        // object is pointed to by some obj.f) — blocks the drop.
        if n_refs != 1 || members.len() != 2 {
            return Err(format!(
                "drop(own port {var}): link has {n_refs} referencing port(s) and {} member(s), the drop rule needs exactly {{own, selfOf}} — a borrow or a pointer field (obj.f) is still joined to this link, so freeing would leave a dangling reference (blocked by the exact-link match, §2)",
                members.len()
            ));
        }
        let obj_id = match members.iter().find(|q| matches!(q, Port::SelfOf(_))) {
            Some(Port::SelfOf(id)) => *id,
            _ => {
                return Err(format!(
                    "drop(own port {var}): dangling — no live selfOf object on the link (use-after-free blocked, §2)"
                ));
            }
        };
        if let Some(obj) = self.objs.remove(&obj_id) {
            for f in &obj.fields {
                self.remove_from_link(&Port::Field(obj_id, f.clone()));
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
        self.links[li].remove(&Port::Own(from));
        self.links[li].insert(Port::Own(to));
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
            self.links[li].remove(&Port::Own(from));
            self.links[li].insert(Port::Own(to));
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
        let parts: Vec<&str> = path.split('.').collect();
        if parts.is_empty() {
            return Err("move: empty path".into());
        }
        let mut obj = self
            .obj_of_var(src_var)
            .ok_or_else(|| format!("move {src_var}.{path}: {src_var} is null"))?;
        for seg in &parts[..parts.len() - 1] {
            obj = self.follow_ptr_field(obj, seg).ok_or_else(|| {
                format!("move {src_var}.{path}: intermediate field '{seg}' is null")
            })?;
        }
        let f = parts[parts.len() - 1];
        // If dst == src (h = move h.next), the old handle is consumed by the
        // move itself — that's the idiomatic list walk. Otherwise dst must be
        // free, or it would leak its object.
        if dst_var != src_var && self.obj_of_var(dst_var).is_some() {
            return Err(format!(
                "move {src_var}.{path}: var {dst_var} already owns an object — drop({dst_var}) first (move consumes the old handle)"
            ));
        }
        let fli = self
            .link_of(&Port::Field(obj, f.to_string()))
            .ok_or_else(|| {
                format!("move {src_var}.{path}: field '{f}' is null — nothing to move")
            })?;
        let members = self.links[fli].clone();
        let target_own = members.iter().find_map(|p| match p {
            Port::Own(t) => Some(*t),
            _ => None,
        });
        // remove the field port from the target link
        self.remove_from_link(&Port::Field(obj, f.to_string()));
        match target_own {
            Some(t) => {
                // rewire own(t) → own(dst). When dst == src (h = move h.next)
                // own(src) sits on the *source* link; drop it from there so
                // the move is a clean transfer of ownership.
                if t != dst_var {
                    self.links[fli].remove(&Port::Own(t));
                    self.port_link.remove(&Port::Own(t));
                }
                if dst_var != src_var {
                    self.remove_from_link(&Port::Own(dst_var));
                }
                self.remove_from_link(&Port::Own(src_var));
                self.links[fli].insert(Port::Own(dst_var));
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
        let li = self
            .link_of(&Port::Field(obj_id, f.to_string()))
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
                        e.fields.push(f.clone());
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
        for src_heap in [&a.links, &b.links] {
            for link in src_heap {
                let mut it = link.iter();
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
        fn port_key(p: &Port) -> String {
            match p {
                Port::Own(n) => format!("o{n}"),
                Port::Ref(n) => format!("r{n}"),
                Port::SelfOf(n) => format!("s{n}"),
                Port::Field(n, f) => format!("f{n}.{f}"),
            }
        }
        let mut sorted_roots: Vec<Vec<Port>> = roots.into_values().collect();
        sorted_roots.sort_by(|a, b| {
            let mut ka: Vec<String> = a.iter().map(port_key).collect();
            let mut kb: Vec<String> = b.iter().map(port_key).collect();
            ka.sort();
            kb.sort();
            ka.cmp(&kb)
        });
        let mut links: Vec<HashSet<Port>> = Vec::new();
        let mut port_link: HashMap<Port, usize> = HashMap::new();
        for members in sorted_roots {
            let li = links.len();
            let s: HashSet<Port> = members.iter().cloned().collect();
            for p in &s {
                port_link.insert(p.clone(), li);
            }
            links.push(s);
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
            .map(|(k, v)| (k.clone(), v.clone()))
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
