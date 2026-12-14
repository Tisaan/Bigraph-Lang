//! Abstract bigraph heap: place graph (root/frame/obj tree) + link graph
//! (partition of ports into links). Mirrors §1 of the idea doc.
//!
//! Convention: a port with no entry in `port_link` is null (singleton {p}).

use std::collections::{HashMap, HashSet};

pub type Name = u32;

/// D-sorted data value stored on cnst ports (§1, extended 2026-12-11).
pub use crate::ast::Value;

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Port {
    Own(Name),          // own(x) port of local var x
    Ref(Name),          // ref(x) port
    Cnst(Name),         // cnst(x) port (data)
    SelfOf(Name),       // obj's self port, keyed by obj id
    Field(Name, String) // obj id, field name
}

#[derive(Debug, Clone, PartialEq)]
pub struct Obj {
    pub id: Name,
    pub fields: Vec<String>,
    /// Custom type name, if allocated via `alloc(x, T)`.
    pub type_name: Option<String>,
}

#[derive(Debug, Clone, Default, PartialEq)]
pub struct Frame {
    pub ret: Option<String>, // return address label (None = top-level)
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
            if let Some(li) = self.link_of(&p) {
                if let Some(id) = self.links[li]
                    .iter()
                    .find_map(|q| match q {
                        Port::SelfOf(id) => Some(*id),
                        _ => None,
                    })
                {
                    return Some(id);
                }
            }
        }
        None
    }

    /// If field `f` of obj `obj_id` is a pointer field joined to a live
    /// object, return that object's id; else None (field is null).
    pub fn follow_ptr_field(&self, obj_id: Name, f: &str) -> Option<Name> {
        let li = self.link_of(&Port::Field(obj_id, f.to_string()))?;
        self.links[li]
            .iter()
            .find_map(|p| match p {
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

    pub fn frame(&self) -> &Frame {
        self.frames.last().expect("frame stack non-empty")
    }

    pub fn frame_mut(&mut self) -> &mut Frame {
        self.frames.last_mut().expect("frame stack non-empty")
    }

    /// call: push a new frame with return address `ret`.
    pub fn call(&mut self, ret: String) {
        let mut f = Frame::default();
        f.ret = Some(ret);
        self.frames.push(f);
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

    pub fn link_members(&self, li: usize) -> &HashSet<Port> {
        &self.links[li]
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

    /// Allocate an object, optionally of a named custom type.
    pub fn alloc_typed(&mut self, var: Name, fields: Vec<String>, type_name: Option<String>) -> Name {
        let id = self.fresh();
        self.objs.insert(id, Obj { id, fields: fields.clone(), type_name });
        self.new_link_with([Port::Own(var), Port::SelfOf(id)]);
        for f in &fields {
            self.new_link_with([Port::Field(id, f.clone())]);
        }
        self.frame_mut().owns.insert(var);
        id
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
            _ => return Err(format!("drop(own port {var}): dangling — no live selfOf object on the link (use-after-free blocked, §2)")),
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
            obj = self
                .follow_ptr_field(obj, seg)
                .ok_or_else(|| format!("move {src_var}.{path}: intermediate field '{seg}' is null"))?;
        }
        let f = parts[parts.len() - 1];
        // If dst == src (h = move h.next), the old handle is consumed by the
        // move itself — that's the idiomatic list walk. Otherwise dst must be
        // free, or it would leak its object.
        if dst_var != src_var {
            if let Some(obj_id) = self.obj_of_var(dst_var) {
                let _ = obj_id;
                return Err(format!(
                    "move {src_var}.{path}: var {dst_var} already owns an object — drop({dst_var}) first (move consumes the old handle)"
                ));
            }
        }
        let fli = self
            .link_of(&Port::Field(obj, f.to_string()))
            .ok_or_else(|| format!("move {src_var}.{path}: field '{f}' is null — nothing to move"))?;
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
        let li = self.link_of(&px).ok_or_else(|| format!("borrow(ref port {y}, own port {x}): own({x}) is null — cannot borrow a null handle"))?;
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
}
