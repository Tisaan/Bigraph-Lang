//! Process-global symbol interner: maps every source-level name (labels,
//! variables, field names, dotted paths) to a dense `u32` id. Ids are stable
//! for the process lifetime, so values from different `Heap`s (the checker's
//! abstract heaps) compare equal iff structurally equal — the fixpoint's
//! `PartialEq` convergence check relies on that.
//!
//! One shared id space for labels/vars/fields/paths is fine: ids are only
//! ever compared within the same syntactic category.

use std::collections::HashMap;
use std::sync::{Mutex, OnceLock};

struct Table {
    map: HashMap<String, u32>,
    names: Vec<String>,
    nums: HashMap<i64, u32>,
}

fn table() -> &'static Mutex<Table> {
    static T: OnceLock<Mutex<Table>> = OnceLock::new();
    T.get_or_init(|| {
        Mutex::new(Table {
            map: HashMap::new(),
            names: Vec::new(),
            nums: HashMap::new(),
        })
    })
}

/// Intern a symbol, returning its stable id.
pub fn intern(s: &str) -> u32 {
    let mut t = table().lock().unwrap();
    if let Some(&i) = t.map.get(s) {
        return i;
    }
    let i = t.names.len() as u32;
    t.names.push(s.to_string());
    t.map.insert(s.to_string(), i);
    i
}

/// Intern a list of symbols.
pub fn intern_all<'a>(ss: impl IntoIterator<Item = &'a str>) -> Vec<u32> {
    let mut t = table().lock().unwrap();
    ss.into_iter()
        .map(|s| {
            if let Some(&i) = t.map.get(s) {
                return i;
            }
            let i = t.names.len() as u32;
            t.names.push(s.to_string());
            t.map.insert(s.to_string(), i);
            i
        })
        .collect()
}

/// Intern a numeric literal (used for array element slots) without
/// re-formatting the number on every access.
pub fn intern_num(i: i64) -> u32 {
    let mut t = table().lock().unwrap();
    if let Some(&x) = t.nums.get(&i) {
        return x;
    }
    let s = i.to_string();
    if let Some(&x) = t.map.get(&s) {
        t.nums.insert(i, x);
        return x;
    }
    let x = t.names.len() as u32;
    t.names.push(s.clone());
    t.map.insert(s, x);
    t.nums.insert(i, x);
    x
}

/// The source string of an interned id (diagnostics only).
pub fn name(i: u32) -> String {
    table()
        .lock()
        .unwrap()
        .names
        .get(i as usize)
        .cloned()
        .unwrap_or_else(|| format!("?{i}"))
}
