//! Dynamic runner: executes rules against the bigraph heap.
//! Safety here is enforced by the matcher itself (§4): drop only fires
//! when the link is exactly {own(x), selfOf(s)}.
//!
//! Functions: `call fn` pushes a frame with a return address; `ret` pops.
//! Vars are frame-scoped (name interned per frame depth).
//! Labels are first-class values: `x = @foo; goto *x`.

use crate::ast::*;
use crate::heap::{Heap, Port};
use std::collections::HashMap;

pub struct Runner {
    pub heap: Heap,
    /// Program counter: (rule label, op index within the rule's effect).
    pub pc: (String, usize),
    /// (frame_depth, name) -> heap var id
    pub vars: HashMap<(usize, String), u32>,
    pub steps: usize,
}

impl Runner {
    pub fn new(entry: &str) -> Self {
        Runner {
            heap: Heap::new(),
            pc: (entry.to_string(), 0),
            vars: HashMap::new(),
            steps: 0,
        }
    }

    fn var_num(&mut self, name: &str) -> u32 {
        let depth = self.heap.frames.len() - 1;
        if let Some(&n) = self.vars.get(&(depth, name.to_string())) {
            return n;
        }
        let n = self.heap.fresh();
        self.vars.insert((depth, name.to_string()), n);
        n
    }

    pub fn run(&mut self, program: &Program, max_steps: usize) -> Result<String, String> {
        loop {
            if self.steps >= max_steps {
                return Err("step limit exceeded (possible non-termination)".into());
            }
            self.steps += 1;
            let (label, opidx) = self.pc.clone();
            if label == "end" || label == "done" {
                return Ok(format!("halted at {label}"));
            }
            let candidates: Vec<&Rule> = program
                .rules
                .iter()
                .filter(|r| guard_at(&r.guard, &label))
                .collect();
            if candidates.is_empty() {
                return Err(format!("no rule for label {label}"));
            }
            let rule = match candidates.iter().find(|r| self.eval_guard(&r.guard)) {
                Some(r) => *r,
                None => return Ok(format!("halted at {label} (no guard true)")),
            };
            if opidx >= rule.effect.len() {
                // rule exhausted: stay on label with opidx 0 (re-select next step)
                self.pc = (label, 0);
                continue;
            }
            let op = rule.effect[opidx].clone();
            // execute one op; ops that change control set pc themselves
            let mut next_pc = (label.clone(), opidx + 1);
            self.exec_op(&op, program, rule, &mut next_pc)?;
            self.pc = next_pc;
        }
    }

    fn eval_guard(&mut self, g: &Guard) -> bool {
        match g {
            Guard::At(l) => self.pc.0 == *l,
            Guard::And(a, b) => self.eval_guard(a) && self.eval_guard(b),
            Guard::IsNull(v) => {
                let n = self.var_num(v);
                self.heap.link_of(&Port::Ref(n)).is_none()
                    && self.heap.link_of(&Port::Own(n)).is_none()
            }
            Guard::NotNull(v) => !self.eval_guard(&Guard::IsNull(v.clone())),
            Guard::Cmp(v, op, n) => {
                let vn = self.var_num(v);
                let cur = self.heap.get_value(vn).and_then(|x| x.as_num()).unwrap_or(0.0);
                let n = n.as_num().unwrap_or(0.0);
                match op {
                    CmpOp::Lt => cur < n,
                    CmpOp::Le => cur <= n,
                    CmpOp::Gt => cur > n,
                    CmpOp::Ge => cur >= n,
                }
            }
            Guard::Eq(v, val) => {
                let n = self.var_num(v);
                self.heap.get_value(n) == Some(val)
            }
            Guard::Ne(v, val) => !self.eval_guard(&Guard::Eq(v.clone(), val.clone())),
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn exec_op(
        &mut self,
        op: &Op,
        program: &Program,
        rule: &Rule,
        next_pc: &mut (String, usize),
    ) -> Result<(), String> {
        match op {
            Op::Goto(l) => *next_pc = (l.clone(), 0),
            Op::GotoVar(x) => {
                let n = self.var_num(x);
                match self.heap.get_value(n) {
                    Some(Value::Label(l)) => *next_pc = (l.clone(), 0),
                    Some(other) => {
                        return Err(format!("goto *{x}: holds {other:?}, not a label"))
                    }
                    None => return Err(format!("goto *{x}: {x} has no value")),
                }
            }
            Op::Call(f) => {
                let entry = program
                    .fns
                    .iter()
                    .find(|d| d.name == *f)
                    .ok_or_else(|| format!("call: unknown fn {f}"))?
                    .entry
                    .clone();
                // return address = same rule, next op
                self.heap.call(format!("{}#{}", rule.name, next_pc.1));
                *next_pc = (entry, 0);
            }
            Op::Ret => {
                match self.heap.ret() {
                    Some(ret) => {
                        // ret label is "rule#opidx"
                        let (l, i) = ret
                            .split_once('#')
                            .ok_or_else(|| format!("bad ret address {ret}"))?;
                        let i: usize = i.parse().map_err(|_| format!("bad ret idx {ret}"))?;
                        *next_pc = (l.to_string(), i);
                    }
                    None => *next_pc = ("end".to_string(), 0),
                }
            }
            Op::Alloc2(v, fields) => {
                let n = self.var_num(v);
                self.heap.alloc(n, fields.clone());
            }
            Op::Borrow(y, x) => {
                let xn = self.var_num(x);
                let yn = self.var_num(y);
                self.heap.borrow(yn, xn)?;
            }
            Op::Drop(x) => {
                let n = self.var_num(x);
                self.heap.drop(n)?; // matcher-enforced: fails if refs exist
            }
            Op::Read(_dst, src, _f) => {
                let sn = self.var_num(src);
                if !self.heap.target_alive(sn, "own") {
                    return Err(format!("read: dangling {src}"));
                }
            }
            Op::Write(dst, _f, _src) => {
                let dn = self.var_num(dst);
                if !self.heap.target_alive(dn, "own") {
                    return Err(format!("write: dangling {dst}"));
                }
            }
            Op::Move(dst, src) => {
                let sn = self.var_num(src);
                let dn = self.var_num(dst);
                self.heap.rewire_own(sn, dn);
            }
            Op::Set(v, val) => {
                let n = self.var_num(v);
                self.heap.set_value(n, val.clone());
            }
            Op::Add(v, val) => {
                let n = self.var_num(v);
                let cur = self.heap.get_value(n).and_then(|x| x.as_num()).unwrap_or(0.0);
                let add = val.as_num().ok_or("add: rhs not numeric")?;
                let sum = cur + add;
                let new = if sum.fract() == 0.0 && sum.abs() < 9.0e15 {
                    Value::Int(sum as i64)
                } else {
                    Value::Float(sum)
                };
                self.heap.set_value(n, new);
            }
            Op::AddFieldConst(v, _src, _f) => {
                self.var_num(v);
            }
        }
        Ok(())
    }
}

/// Extract the at(label) out of a (possibly nested And) guard.
fn guard_at(g: &Guard, label: &str) -> bool {
    match g {
        Guard::At(l) => l == label,
        Guard::And(a, b) => guard_at(a, label) || guard_at(b, label),
        _ => false, 		
    }
}
