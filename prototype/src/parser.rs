//! Hand-rolled parser for the §9.1 surface rule language (v1 fragment).

use crate::ast::*;

#[derive(Debug, Clone, PartialEq)]
enum Tok {
    Ident(String),
    Int(i64),
    Float(f64),
    Str(String),
    Bool(bool),
    Sym(String),
    Label(String),
    Kw(&'static str),
    Punct(char),
    Eof,
}

fn lex(src: &str) -> Vec<Tok> {
    let mut toks = Vec::new();
    let mut chars = src.chars().peekable();
    while let Some(&c) = chars.peek() {
        match c {
            c if c.is_whitespace() => {
                chars.next();
            }
            '/' if chars.clone().nth(1) == Some('/') => {
                while let Some(&c) = chars.peek() {
                    if c == '\n' {
                        break;
                    }
                    chars.next();
                }
            }
            c if c.is_alphabetic() || c == '_' => {
                let mut s = String::new();
                while let Some(&c) = chars.peek() {
                    if c.is_alphanumeric() || c == '_' {
                        s.push(c);
                        chars.next();
                    } else {
                        break;
                    }
                }
                let kw = match s.as_str() {
                    "rule" => Some("rule"),
                    "when" => Some("when"),
                    "inv" => Some("inv"),
                    "at" => Some("at"),
                    "own" => Some("own"),
                    "ref" => Some("ref"),
                    "const" => Some("const"),
                    "null" => Some("null"),
                    "notnull" => Some("notnull"),
                    "alloc" => Some("alloc"),
                    "borrow" => Some("borrow"),
                    "drop" => Some("drop"),
                    "move" => Some("move"),
                    "goto" => Some("goto"),
                    "fn" => Some("fn"),
                    "call" => Some("call"),
                    "ret" => Some("ret"),
                    _ => None,
                };
                match s.as_str() {
                    "true" => toks.push(Tok::Bool(true)),
                    "false" => toks.push(Tok::Bool(false)),
                    _ => toks.push(match kw {
                        Some(k) => Tok::Kw(k),
                        None => Tok::Ident(s),
                    }),
                }
            }
            '"' => {
                chars.next();
                let mut s = String::new();
                while let Some(&c) = chars.peek() {
                    if c == '"' {
                        chars.next();
                        break;
                    }
                    if c == '\\' {
                        chars.next();
                        match chars.next() {
                            Some('n') => s.push('\n'),
                            Some('t') => s.push('\t'),
                            Some(other) => s.push(other),
                            None => break,
                        }
                    } else {
                        s.push(c);
                        chars.next();
                    }
                }
                toks.push(Tok::Str(s));
            }
            '\'' => {
                chars.next();
                let mut s = String::new();
                while let Some(&c) = chars.peek() {
                    if c.is_alphanumeric() || c == '_' || c == '-' {
                        s.push(c);
                        chars.next();
                    } else {
                        break;
                    }
                }
                toks.push(Tok::Sym(s));
            }
            c if c.is_ascii_digit() || (c == '-' && chars.clone().nth(1).map(|c| c.is_ascii_digit()).unwrap_or(false)) => {
                let mut s = String::new();
                if c == '-' {
                    s.push('-');
                    chars.next();
                }
                while let Some(&c) = chars.peek() {
                    if c.is_ascii_digit() {
                        s.push(c);
                        chars.next();
                    } else {
                        break;
                    }
                }
                if matches!(chars.peek(), Some('.')) && chars.clone().nth(1).map(|c| c.is_ascii_digit()).unwrap_or(false) {
                    s.push('.');
                    chars.next();
                    while let Some(&c) = chars.peek() {
                        if c.is_ascii_digit() {
                            s.push(c);
                            chars.next();
                        } else {
                            break;
                        }
                    }
                    toks.push(Tok::Float(s.parse().unwrap()));
                } else {
                    toks.push(Tok::Int(s.parse().unwrap()));
                }
            }
            '=' if chars.clone().nth(1) == Some('>') => {
                chars.next();
                chars.next();
                toks.push(Tok::Punct('>')); // => rendered as '>'
            }
            '!' if chars.clone().nth(1) == Some('=') => {
                chars.next();
                chars.next();
                toks.push(Tok::Punct('N')); // != rendered as 'N'
            }
            '<' if chars.clone().nth(1) == Some('=') => {
                chars.next();
                chars.next();
                toks.push(Tok::Punct('L')); // <=
            }
            '>' if chars.clone().nth(1) == Some('=') => {
                chars.next();
                chars.next();
                toks.push(Tok::Punct('G')); // >=
            }
            '&' if chars.clone().nth(1) == Some('&') => {
                chars.next();
                chars.next();
                toks.push(Tok::Punct('&'));
            }
            '@' => {
                chars.next();
                let mut s = String::new();
                while let Some(&c) = chars.peek() {
                    if c.is_alphanumeric() || c == '_' {
                        s.push(c);
                        chars.next();
                    } else {
                        break;
                    }
                }
                toks.push(Tok::Label(s));
            }
            c if "(){}[]:;.,=<>!+*-".contains(c) => {
                chars.next();
                if c == '+' && chars.peek() == Some(&'=') {
                    chars.next();
                    toks.push(Tok::Punct('A')); // +=
                } else {
                    toks.push(Tok::Punct(c));
                }
            }
            c => panic!("unexpected char {c:?}"),
        }
    }
    toks.push(Tok::Eof);
    toks
}

pub struct Parser {
    toks: Vec<Tok>,
    pos: usize,
}

type PResult<T> = Result<T, String>;

impl Parser {
    pub fn new(src: &str) -> Self {
        Parser { toks: lex(src), pos: 0 }
    }

    fn peek(&self) -> &Tok {
        &self.toks[self.pos]
    }
    fn next(&mut self) -> Tok {
        let t = self.toks[self.pos].clone();
        if self.pos < self.toks.len() - 1 {
            self.pos += 1;
        }
        t
    }
    fn eat_punct(&mut self, c: char) -> PResult<()> {
        match self.next() {
            Tok::Punct(p) if p == c => Ok(()),
            t => Err(format!("expected '{c}', got {t:?}")),
        }
    }
    fn eat_kw(&mut self, k: &'static str) -> PResult<()> {
        match self.next() {
            Tok::Kw(p) if p == k => Ok(()),
            t => Err(format!("expected {k}, got {t:?}")),
        }
    }
    fn ident(&mut self) -> PResult<String> {
        match self.next() {
            Tok::Ident(s) => Ok(s),
            t => Err(format!("expected ident, got {t:?}")),
        }
    }
    fn int(&mut self) -> PResult<i64> {
        match self.next() {
            Tok::Int(i) => Ok(i),
            t => Err(format!("expected int, got {t:?}")),
        }
    }

    pub fn parse_program(&mut self) -> PResult<Program> {
        let mut rules = Vec::new();
        let mut fns = Vec::new();
        while !matches!(self.peek(), Tok::Eof) {
            if matches!(self.peek(), Tok::Kw("fn")) {
                self.next();
                let name = self.ident()?;
                self.eat_punct('=')?;
                let entry = self.ident()?;
                fns.push(crate::ast::FnDecl { name, entry });
            } else {
                rules.push(self.parse_rule()?);
            }
        }
        Ok(Program { rules, fns })
    }

    fn parse_rule(&mut self) -> PResult<Rule> {
        self.eat_kw("rule")?;
        let name = self.ident()?;
        let inv = if matches!(self.peek(), Tok::Punct('[')) {
            self.next();
            self.eat_kw("inv")?;
            self.eat_punct(':')?;
            let c = self.parse_inv_list()?;
            self.eat_punct(']')?;
            Some(c)
        } else {
            None
        };
        self.eat_punct('{')?;
        self.eat_kw("when")?;
        let guard = self.parse_guard()?;
        self.eat_punct('>')?; // =>
        let effect = self.parse_ops()?;
        self.eat_punct('}')?;
        Ok(Rule { name, inv, guard, effect })
    }

    fn parse_inv_list(&mut self) -> PResult<Vec<InvConstraint>> {
        let mut out = Vec::new();
        loop {
            let v = self.ident()?;
            self.eat_punct(':')?;
            match self.next() {
                Tok::Kw("own") => out.push(InvConstraint::Kind(v, VarKind::Own)),
                Tok::Kw("ref") => out.push(InvConstraint::Kind(v, VarKind::Ref)),
                Tok::Kw("const") => out.push(InvConstraint::Kind(v, VarKind::Const)),
                Tok::Ident(s) if s == "label" => out.push(InvConstraint::Kind(v, VarKind::Label)),
                Tok::Kw("null") => out.push(InvConstraint::Null(v)),
                Tok::Kw("notnull") => out.push(InvConstraint::NotNull(v)),
                Tok::Int(1) => out.push(InvConstraint::Grade(v, Grade::Linear)),
                Tok::Ident(s) if s == "w" || s == "omega" => {
                    out.push(InvConstraint::Grade(v, Grade::Shared))
                }
                t => return Err(format!("bad inv constraint near {t:?}")),
            }
            if matches!(self.peek(), Tok::Punct(',')) {
                self.next();
            } else {
                break;
            }
        }
        Ok(out)
    }

    /// '.' ident ('.' ident)*  — joined with '.'
    fn parse_path_tail(&mut self) -> PResult<String> {
        self.eat_punct('.')?;
        let mut f = self.ident()?;
        while matches!(self.peek(), Tok::Punct('.')) {
            self.next();
            f.push('.');
            f.push_str(&self.ident()?);
        }
        Ok(f)
    }

    /// path := ident ('.' ident)*
    fn parse_path(&mut self) -> PResult<Vec<String>> {
        let mut p = vec![self.ident()?];
        while matches!(self.peek(), Tok::Punct('.')) {
            self.next();
            p.push(self.ident()?);
        }
        Ok(p)
    }

    fn parse_guard(&mut self) -> PResult<Guard> {
        self.eat_kw("at")?;
        self.eat_punct('(')?;
        let l = self.ident()?;
        self.eat_punct(')')?;
        let mut g = Guard::At(l);
        while matches!(self.peek(), Tok::Punct('&')) {
            self.next();
            let path = self.parse_path()?;
            let head = path[0].clone();
            if path.len() == 1 {
                match self.next() {
                    Tok::Kw("null") => g = Guard::And(Box::new(g), Box::new(Guard::IsNull(head))),
                    Tok::Kw("notnull") => {
                        g = Guard::And(Box::new(g), Box::new(Guard::NotNull(head)))
                    }
                    Tok::Punct('=') => {
                        match self.peek().clone() {
                            Tok::Kw("null") => {
                                self.next();
                                g = Guard::And(Box::new(g), Box::new(Guard::IsNull(head)));
                            }
                            t => {
                                let v = self.parse_value()?;
                                g = Guard::And(Box::new(g), Box::new(Guard::Eq(head, v)));
                                let _ = t;
                            }
                        }
                    }
                    Tok::Punct('N') => match self.peek().clone() {
                        Tok::Kw("null") => {
                            self.next();
                            g = Guard::And(Box::new(g), Box::new(Guard::NotNull(head)));
                        }
                        _ => {
                            let v = self.parse_value()?;
                            g = Guard::And(Box::new(g), Box::new(Guard::Ne(head, v)));
                        }
                    },
                    Tok::Punct(op @ ('<' | '>' | 'L' | 'G')) => {
                        let rhs = self.parse_value()?;
                        if rhs.as_num().is_none() {
                            return Err("comparison rhs must be numeric".into());
                        }
                        let cmp = match op {
                            '<' => CmpOp::Lt,
                            'L' => CmpOp::Le,
                            '>' => CmpOp::Gt,
                            'G' => CmpOp::Ge,
                            _ => unreachable!(),
                        };
                        g = Guard::And(Box::new(g), Box::new(Guard::Cmp(head, cmp, rhs)));
                    }
                    t => return Err(format!("bad guard atom {t:?}")),
                }
            } else {
                // path like h.next — null check on the last field
                let last = path.last().unwrap().clone();
                match self.next() {
                    Tok::Punct('N') => {
                        self.eat_kw("null")?;
                        g = Guard::And(Box::new(g), Box::new(Guard::NotNull(last)));
                    }
                    Tok::Punct('=') => {
                        self.eat_kw("null")?;
                        g = Guard::And(Box::new(g), Box::new(Guard::IsNull(last)));
                    }
                    t => return Err(format!("bad path guard {t:?}")),
                }
            }
        }
        Ok(g)
    }

    fn parse_value(&mut self) -> PResult<Value> {
        match self.next() {
            Tok::Int(i) => Ok(Value::Int(i)),
            Tok::Float(f) => Ok(Value::Float(f)),
            Tok::Str(s) => Ok(Value::Str(s)),
            Tok::Bool(b) => Ok(Value::Bool(b)),
            Tok::Sym(s) => Ok(Value::Sym(s)),
            Tok::Label(l) => Ok(Value::Label(l)),
            t => Err(format!("expected value literal, got {t:?}")),
        }
    }

    fn parse_ops(&mut self) -> PResult<Vec<Op>> {
        let mut ops = Vec::new();
        loop {
            ops.push(self.parse_op()?);
            if matches!(self.peek(), Tok::Punct(';')) {
                self.next();
            } else {
                break;
            }
        }
        Ok(ops)
    }

    fn parse_op(&mut self) -> PResult<Op> {
        match self.peek().clone() {
            Tok::Kw("goto") => {
                self.next();
                if matches!(self.peek(), Tok::Punct('*')) {
                    self.next();
                    return Ok(Op::GotoVar(self.ident()?));
                }
                let l = if matches!(self.peek(), Tok::Punct('(')) {
                    self.next();
                    let l = self.ident()?;
                    self.eat_punct(')')?;
                    l
                } else {
                    self.ident()?
                };
                Ok(Op::Goto(l))
            }
            Tok::Kw("call") => {
                self.next();
                let f = if matches!(self.peek(), Tok::Punct('(')) {
                    self.next();
                    let f = self.ident()?;
                    self.eat_punct(')')?;
                    f
                } else {
                    self.ident()?
                };
                Ok(Op::Call(f))
            }
            Tok::Kw("ret") => {
                self.next();
                Ok(Op::Ret)
            }
            Tok::Kw("alloc") => {
                self.next();
                self.eat_punct('(')?;
                let v = self.ident()?;
                let mut fields = Vec::new();
                while matches!(self.peek(), Tok::Punct(',')) {
                    self.next();
                    fields.push(self.ident()?);
                }
                self.eat_punct(')')?;
                Ok(Op::Alloc2(v, fields))
            }
            Tok::Kw("borrow") => {
                self.next();
                // both: borrow(y, x) and y = &x
                if matches!(self.peek(), Tok::Punct('(')) {
                    self.next();
                    let y = self.ident()?;
                    self.eat_punct(',')?;
                    let x = self.ident()?;
                    self.eat_punct(')')?;
                    Ok(Op::Borrow(y, x))
                } else {
                    let y = self.ident()?;
                    self.eat_punct('=')?;
                    self.eat_punct('&')?;
                    let x = self.ident()?;
                    Ok(Op::Borrow(y, x))
                }
            }
            Tok::Kw("drop") => {
                self.next();
                self.eat_punct('(')?;
                let x = self.ident()?;
                self.eat_punct(')')?;
                Ok(Op::Drop(x))
            }
            Tok::Punct('*') => {
                // goto *x handled only in goto; here: error
                self.next();
                Err("unexpected *".into())
            }
            Tok::Ident(dst) => {
                self.next();
                match self.next() {
                    Tok::Punct('=') => {
                        // dst = src.field  |  dst = move src  |  dst = int
                        match self.peek().clone() {
                            Tok::Kw("move") => {
                                self.next();
                                Ok(Op::Move(dst, self.ident()?))
                            }
                            Tok::Int(_) | Tok::Float(_) | Tok::Str(_) | Tok::Bool(_) | Tok::Sym(_) | Tok::Label(_) => {
                                Ok(Op::Set(dst, self.parse_value()?))
                            }
                            Tok::Ident(src) => {
                                self.next();
                                let f = self.parse_path_tail()?;
                                Ok(Op::Read(dst, src, f))
                            }
                            t => Err(format!("bad rhs {t:?}")),
                        }
                    }
                    Tok::Punct('A') => {
                        // dst += src.field  |  dst += int
                        match self.peek().clone() {
                            Tok::Int(_) | Tok::Float(_) => {
                                let v = self.parse_value()?;
                                Ok(Op::Add(dst, v))
                            }
                            Tok::Ident(src) => {
                                self.next();
                                let f = self.parse_path_tail()?;
                                Ok(Op::AddFieldConst(dst, src, f))
                            }
                            t => Err(format!("bad += rhs {t:?}")),
                        }
                    }
                    t => Err(format!("bad op after ident {t:?}")),
                }
            }
            t => Err(format!("bad op {t:?}")),
        }
    }
}

pub fn parse(src: &str) -> PResult<Program> {
    Parser::new(src).parse_program()
}
