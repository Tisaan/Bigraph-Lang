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
#[derive(Debug, Clone)]
pub struct Heap {
    pub frames: Vec<Frame>, // stack; frames[0] is top-level (ret = None)
    pub objs: HashMap<Name, Obj>,
    /// link id -> set of ports. Empty sets are dead and ignored.
    pub links: Vec<HashSet<Port>>,
    /// port -> link id. Absent means null.
    pub port_link: HashMap<Port, usize>,
    /// D-sorted values held by cnst vars (var name -> value)
    pub values: HashMap<Name, Value>,
    next_name: Name,
}

impl Heap {
    pub fn new() -> Self {
        Heap {
            frames: vec![Frame::default()],
            objs: HashMap::new(),
            links: Vec::new(),
            port_link: HashMap::new(),
            values: HashMap::new(),
            next_name: 1,
        }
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
    fn join(&mut self, p: Port, li: usize) {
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
        let id = self.fresh();
        self.objs.insert(id, Obj { id, fields: fields.clone() });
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
        let li = self.link_of(&p).ok_or_else(|| format!("drop({var}): own port is null"))?;
        let members = self.links[li].clone();
        let n_refs = members
            .iter()
            .filter(|q| matches!(q, Port::Own(_) | Port::Ref(_)))
            .count();
        if n_refs != 1 {
            return Err(format!(
                "drop({var}): link has {n_refs} referencing ports, need exactly 1 (grade 1)"
            ));
        }
        let obj_id = match members.iter().find(|q| matches!(q, Port::SelfOf(_))) {
            Some(Port::SelfOf(id)) => *id,
            _ => return Err(format!("drop({var}): dangling — no live object on link")),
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
        if let Some(li) = self.port_link.remove(&Port::Own(from)) {
            self.links[li].remove(&Port::Own(from));
            self.links[li].insert(Port::Own(to));
            self.port_link.insert(Port::Own(to), li);
            self.frame_mut().owns.remove(&from);
            self.frame_mut().owns.insert(to);
        }
    }

    pub fn borrow(&mut self, y: Name, x: Name) -> Result<(), String> {
        let px = Port::Own(x);
        let li = self.link_of(&px).ok_or_else(|| format!("borrow: own({x}) is null"))?;
        self.join(Port::Ref(y), li); // ref(y) joins x's link — grade goes 1 → ω
        self.frame_mut().refs.insert(y);
        Ok(())
    }
}
