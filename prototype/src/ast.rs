//! AST for the §9.1 rule language.

#[derive(Debug, Clone, PartialEq)]
pub struct Program {
    pub rules: Vec<Rule>,
    pub fns: Vec<FnDecl>,
}

#[derive(Debug, Clone, PartialEq)]
pub struct FnDecl {
    pub name: String,
    pub entry: String, // entry label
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
    /// First-class label: a jump target as a value (@name).
    Label(String),
}

impl Value {
    pub fn as_num(&self) -> Option<f64> {
        match self {
            Value::Int(i) => Some(*i as f64),
            Value::Float(f) => Some(*f),
            _ => None,
        }
    }
}

#[derive(Debug, Clone, PartialEq)]
pub enum Guard {
    /// at(label) — program counter is at this label.
    At(String),
    And(Box<Guard>, Box<Guard>),
    /// structural guards on variables
    IsNull(String),
    NotNull(String),
    /// numeric guard, discharged to SMT (z3) — §8.7
    Cmp(String, CmpOp, Value),
    /// literal equality / inequality (any D sort)
    Eq(String, Value),
    Ne(String, Value),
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
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum VarKind {
    Own,
    Ref,
    Const,
    Label,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Grade {
    Linear, // : 1
    Shared, // : ω
}

#[derive(Debug, Clone, PartialEq)]
pub enum Op {
    Goto(String),       // goto label (literal)
    GotoVar(String),    // goto *x — jump to label held in var x
    Call(String),       // call fn — push frame + return address, jump to entry
    Ret,                // ret — pop frame, resume at return address
    Alloc2(String, Vec<String>),   // alloc(x, f1, f2, …)
    Borrow(String, String),        // y := &x
    Read(String, String, String),  // y := x.field
    Write(String, String, String),// x.field := y
    Move(String, String),          // y := move x
    Drop(String),
    Set(String, Value),
    Add(String, Value), // numeric only, checked
    AddFieldConst(String, String, String), // acc += h.next.val (v1 sugar)
}
