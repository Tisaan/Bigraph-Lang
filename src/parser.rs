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

/// Human-readable token description for error messages.
fn tok_desc(t: &Tok) -> String {
    match t {
        Tok::Ident(s) => format!("identifier '{s}'"),
        Tok::Int(i) => format!("integer {i}"),
        Tok::Float(f) => format!("float {f}"),
        Tok::Str(s) => format!("string \"{s}\""),
        Tok::Bool(b) => format!("{b}"),
        Tok::Sym(s) => format!("symbol '{s}'"),
        Tok::Label(l) => format!("label @{l}"),
        Tok::Kw(k) => format!("keyword '{k}'"),
        Tok::Punct('>') => "'=>'".to_string(),
        Tok::Punct('Q') => "'=='".to_string(),
        Tok::Punct('N') => "'!='".to_string(),
        Tok::Punct('L') => "'<='".to_string(),
        Tok::Punct('G') => "'>='".to_string(),
        Tok::Punct('A') => "'+='".to_string(),
        Tok::Punct(c) => format!("'{c}'"),
        Tok::Eof => "end of input".to_string(),
    }
}

/// Byte offsets of the first character of every line (including offset 0).
/// Computed once per source so that error locations are O(log lines) instead
/// of re-scanning the whole prefix for every token.
fn line_starts(src: &str) -> Vec<usize> {
    let mut starts = vec![0];
    for (i, c) in src.char_indices() {
        if c == '\n' {
            starts.push(i + 1);
        }
    }
    starts
}

/// 1-based (line, col) of byte offset `off`, using precomputed line starts.
fn line_col(src: &str, starts: &[usize], off: usize) -> (usize, usize) {
    let line = starts.partition_point(|&s| s <= off);
    let start = starts[line - 1];
    let col = src[start..off].chars().count() + 1;
    (line, col)
}

/// Format a located error message.
fn at(src: &str, starts: &[usize], off: usize) -> String {
    let (l, c) = line_col(src, starts, off);
    format!("line {l}, col {c}")
}

/// Lex into tokens + byte offsets. Errors carry `line L, col C:` already.
fn lex(src: &str) -> Result<(Vec<Tok>, Vec<usize>), String> {
    let starts = line_starts(src);
    // Lazy: only compute a location on the error paths, never per token.
    let loc = |off: usize| at(src, &starts, off);
    let mut toks = Vec::new();
    let mut offs = Vec::new();
    let mut chars = src.char_indices().peekable();
    while let Some(&(off, c)) = chars.peek() {
        match c {
            c if c.is_whitespace() => {
                chars.next();
            }
            '/' if chars.clone().nth(1).map(|(_, c2)| c2) == Some('/') => {
                while let Some(&(_, c)) = chars.peek() {
                    if c == '\n' {
                        break;
                    }
                    chars.next();
                }
            }
            c if c.is_alphabetic() || c == '_' => {
                let mut s = String::new();
                while let Some(&(_, c)) = chars.peek() {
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
                    "if" => Some("if"),
                    "else" => Some("else"),
                    "while" => Some("while"),
                    "type" => Some("type"),
                    "priority" => Some("priority"),
                    "len" => Some("len"),
                    "is" => Some("is"),
                    "match" => Some("match"),
                    _ => None,
                };
                match s.as_str() {
                    "true" => {
                        toks.push(Tok::Bool(true));
                        offs.push(off);
                    }
                    "false" => {
                        toks.push(Tok::Bool(false));
                        offs.push(off);
                    }
                    _ => {
                        toks.push(match kw {
                            Some(k) => Tok::Kw(k),
                            None => Tok::Ident(s),
                        });
                        offs.push(off);
                    }
                }
            }
            '"' => {
                chars.next();
                let mut s = String::new();
                loop {
                    match chars.next() {
                        Some((_, '"')) => break,
                        Some((_, '\\')) => match chars.next() {
                            Some((_, 'n')) => s.push('\n'),
                            Some((_, 't')) => s.push('\t'),
                            Some((_, other)) => s.push(other),
                            None => {
                                return Err(format!(
                                    "{}: unterminated string literal (escape at end of input)",
                                    loc(off)
                                ));
                            }
                        },
                        Some((_, c)) => s.push(c),
                        None => {
                            return Err(format!("{}: unterminated string literal", loc(off)));
                        }
                    }
                }
                toks.push(Tok::Str(s));
                offs.push(off);
            }
            '\'' => {
                chars.next();
                let mut s = String::new();
                while let Some(&(_, c)) = chars.peek() {
                    if c.is_alphanumeric() || c == '_' || c == '-' {
                        s.push(c);
                        chars.next();
                    } else {
                        break;
                    }
                }
                if s.is_empty() {
                    return Err(format!(
                        "{}: empty symbol literal (expected 'name)",
                        loc(off)
                    ));
                }
                toks.push(Tok::Sym(s));
                offs.push(off);
            }
            c if c.is_ascii_digit()
                || (c == '-'
                    && chars
                        .clone()
                        .nth(1)
                        .map(|(_, c2)| c2.is_ascii_digit())
                        .unwrap_or(false)) =>
            {
                let mut s = String::new();
                if c == '-' {
                    s.push('-');
                    chars.next();
                }
                while let Some(&(_, c)) = chars.peek() {
                    if c.is_ascii_digit() {
                        s.push(c);
                        chars.next();
                    } else {
                        break;
                    }
                }
                let is_float = matches!(chars.peek(), Some(&(_, '.')))
                    && chars
                        .clone()
                        .nth(1)
                        .map(|(_, c2)| c2.is_ascii_digit())
                        .unwrap_or(false);
                if is_float {
                    s.push('.');
                    chars.next();
                    while let Some(&(_, c)) = chars.peek() {
                        if c.is_ascii_digit() {
                            s.push(c);
                            chars.next();
                        } else {
                            break;
                        }
                    }
                }
                match s.parse::<i64>() {
                    Ok(i) if !is_float => {
                        toks.push(Tok::Int(i));
                        offs.push(off);
                    }
                    _ => match s.parse::<f64>() {
                        Ok(f) => {
                            toks.push(Tok::Float(f));
                            offs.push(off);
                        }
                        Err(_) => {
                            return Err(format!("{}: bad number literal '{s}'", loc(off)));
                        }
                    },
                }
            }
            '=' if chars.clone().nth(1).map(|(_, c2)| c2) == Some('>') => {
                chars.next();
                chars.next();
                toks.push(Tok::Punct('>')); // => rendered as '>'
                offs.push(off);
            }
            '=' if chars.clone().nth(1).map(|(_, c2)| c2) == Some('=') => {
                chars.next();
                chars.next();
                toks.push(Tok::Punct('Q')); // == rendered as 'Q'
                offs.push(off);
            }
            '!' if chars.clone().nth(1).map(|(_, c2)| c2) == Some('=') => {
                chars.next();
                chars.next();
                toks.push(Tok::Punct('N')); // != rendered as 'N'
                offs.push(off);
            }
            '<' if chars.clone().nth(1).map(|(_, c2)| c2) == Some('=') => {
                chars.next();
                chars.next();
                toks.push(Tok::Punct('L')); // <=
                offs.push(off);
            }
            '>' if chars.clone().nth(1).map(|(_, c2)| c2) == Some('=') => {
                chars.next();
                chars.next();
                toks.push(Tok::Punct('G')); // >=
                offs.push(off);
            }
            '&' if chars.clone().nth(1).map(|(_, c2)| c2) == Some('&') => {
                chars.next();
                chars.next();
                toks.push(Tok::Punct('&'));
                offs.push(off);
            }
            '@' => {
                chars.next();
                let mut s = String::new();
                while let Some(&(_, c)) = chars.peek() {
                    if c.is_alphanumeric() || c == '_' {
                        s.push(c);
                        chars.next();
                    } else {
                        break;
                    }
                }
                if s.is_empty() {
                    return Err(format!(
                        "{}: '@' must be followed by a label name",
                        loc(off)
                    ));
                }
                toks.push(Tok::Label(s));
                offs.push(off);
            }
            // A bare '&' is the borrow sugar (`y = &x`); '&&' is handled above.
            c if "(){}[]:;.,=<>!+*-&|".contains(c) => {
                chars.next();
                if c == '+' && chars.peek().map(|(_, c2)| *c2) == Some('=') {
                    chars.next();
                    toks.push(Tok::Punct('A')); // +=
                } else {
                    toks.push(Tok::Punct(c));
                }
                offs.push(off);
            }
            c => {
                return Err(format!("{}: unexpected character {c:?}", loc(off)));
            }
        }
    }
    toks.push(Tok::Eof);
    offs.push(src.len());
    Ok((toks, offs))
}

pub struct Parser {
    src: String,
    /// Precomputed line starts for O(log lines) error locations.
    starts: Vec<usize>,
    toks: Vec<Tok>,
    offs: Vec<usize>,
    pos: usize,
}

type PResult<T> = Result<T, String>;

impl Parser {
    pub fn new(src: &str) -> PResult<Self> {
        let (toks, offs) = lex(src)?;
        Ok(Parser {
            src: src.to_string(),
            starts: line_starts(src),
            toks,
            offs,
            pos: 0,
        })
    }

    /// `line L, col C` of the token at `pos`.
    fn loc(&self) -> String {
        let off = self.offs.get(self.pos).copied().unwrap_or(self.src.len());
        at(&self.src, &self.starts, off)
    }

    /// Build an error at the current token position: `line L, col C: msg`.
    fn err(&self, msg: impl Into<String>) -> String {
        format!("{}: {}", self.loc(), msg.into())
    }

    /// Build an error at an already-captured location (use before consuming
    /// the offending token, since `next()` advances `pos`).
    fn err_at(&self, loc: &str, msg: impl Into<String>) -> String {
        format!("{loc}: {}", msg.into())
    }

    fn peek(&self) -> &Tok {
        &self.toks[self.pos]
    }
    /// Token at `pos + k` (Eof past the end).
    fn peek_at(&self, k: usize) -> &Tok {
        self.toks.get(self.pos + k).unwrap_or(&Tok::Eof)
    }
    fn next(&mut self) -> Tok {
        let t = self.toks[self.pos].clone();
        if self.pos < self.toks.len() - 1 {
            self.pos += 1;
        }
        t
    }
    fn eat_punct(&mut self, c: char) -> PResult<()> {
        let loc = self.loc();
        let want: String = match c {
            '>' => "'=>'".to_string(),
            'N' => "'!='".to_string(),
            'L' => "'<='".to_string(),
            'G' => "'>='".to_string(),
            'A' => "'+='".to_string(),
            other => format!("'{other}'"),
        };
        match self.next() {
            Tok::Punct(p) if p == c => Ok(()),
            t => Err(self.err_at(&loc, format!("expected {want}, got {}", tok_desc(&t)))),
        }
    }
    fn eat_kw(&mut self, k: &'static str) -> PResult<()> {
        let loc = self.loc();
        match self.next() {
            Tok::Kw(p) if p == k => Ok(()),
            t => Err(self.err_at(
                &loc,
                format!("expected keyword '{k}', got {}", tok_desc(&t)),
            )),
        }
    }
    fn ident(&mut self) -> PResult<String> {
        let loc = self.loc();
        match self.next() {
            Tok::Ident(s) => Ok(s),
            t => Err(self.err_at(&loc, format!("expected identifier, got {}", tok_desc(&t)))),
        }
    }
    #[allow(dead_code)]
    fn int(&mut self) -> PResult<i64> {
        let loc = self.loc();
        match self.next() {
            Tok::Int(i) => Ok(i),
            t => Err(self.err_at(&loc, format!("expected integer, got {}", tok_desc(&t)))),
        }
    }

    pub fn parse_program(&mut self) -> PResult<Program> {
        let mut rules = Vec::new();
        let mut fns = Vec::new();
        let mut types = Vec::new();
        let mut priorities = Vec::new();
        let mut state_rels = Vec::new();
        while !matches!(self.peek(), Tok::Eof) {
            if matches!(self.peek(), Tok::Kw("fn")) {
                fns.push(self.parse_fn_decl()?);
            } else if matches!(self.peek(), Tok::Kw("type")) {
                types.push(self.parse_type_decl()?);
            } else if matches!(self.peek(), Tok::Kw("priority")) {
                priorities.push(self.parse_priority()?);
            } else if matches!(self.peek(), Tok::Ident(s) if s == "state") {
                // `state a { after: b; not: c }` — parsed contextually (not a
                // keyword) so `after`/`not`/`state` stay usable as rule
                // names, labels and variables everywhere else.
                state_rels.push(self.parse_state_rel()?);
            } else {
                rules.push(self.parse_rule()?);
            }
        }
        Ok(Program {
            rules,
            fns,
            types,
            priorities,
            matches: Vec::new(), // filled in by desugar()
            state_rels,
        })
    }

    /// `state a { after: b, c; not: d }` — declared relationships between
    /// states (§9.6), checked statically over the goto CFG. `state`/`after`/
    /// `not` are plain identifiers here, not keywords.
    fn parse_state_rel(&mut self) -> PResult<StateRel> {
        self.next(); // Ident("state")
        let label = self.ident()?;
        self.eat_punct('{')?;
        let mut after = Vec::new();
        let mut not = Vec::new();
        loop {
            match self.peek().clone() {
                Tok::Ident(s) if s == "after" && matches!(self.peek_at(1), Tok::Punct(':')) => {
                    self.next();
                    self.next(); // ':'
                    self.parse_label_list(&mut after)?;
                }
                Tok::Ident(s) if s == "not" && matches!(self.peek_at(1), Tok::Punct(':')) => {
                    self.next();
                    self.next(); // ':'
                    self.parse_label_list(&mut not)?;
                }
                Tok::Punct('}') => {
                    self.next();
                    break;
                }
                t => {
                    return Err(self.err_at(
                        &self.loc(),
                        format!(
                            "expected 'after:', 'not:' or '}}' in state block, got {}",
                            tok_desc(&t)
                        ),
                    ));
                }
            }
            // optional separator between clauses
            if matches!(self.peek(), Tok::Punct(';')) {
                self.next();
            }
        }
        Ok(StateRel { label, after, not })
    }

    /// Comma-separated identifier list (`b, c, d`) into `out`.
    fn parse_label_list(&mut self, out: &mut Vec<String>) -> PResult<()> {
        loop {
            out.push(self.ident()?);
            if matches!(self.peek(), Tok::Punct(',')) {
                self.next();
            } else {
                break;
            }
        }
        Ok(())
    }

    /// `match x { Circle { … } | Point { … } | _ { … } }` — arms separated by
    /// `|`, each arm is `Ctor { ops }` or `_ { ops }` (wildcard, at most one).
    fn parse_match(&mut self) -> PResult<Op> {
        self.eat_kw("match")?;
        let scrutinee = self.ident()?;
        self.eat_punct('{')?;
        let mut arms: Vec<(Option<String>, Vec<Op>)> = Vec::new();
        loop {
            if matches!(self.peek(), Tok::Punct('}')) {
                break;
            }
            let ctor = if matches!(self.peek(), Tok::Ident(s) if s == "_") {
                self.next();
                None
            } else {
                Some(self.ident()?)
            };
            self.eat_punct('{')?;
            let mut body = Vec::new();
            while !matches!(self.peek(), Tok::Punct('}')) {
                body.push(self.parse_op()?);
                if matches!(self.peek(), Tok::Punct(';')) {
                    self.next();
                }
            }
            self.eat_punct('}')?;
            arms.push((ctor, body));
            if matches!(self.peek(), Tok::Punct('|')) {
                self.next();
            } else {
                break;
            }
        }
        self.eat_punct('}')?;
        Ok(Op::Match { scrutinee, arms })
    }

    /// `fn name(p1: T, …) -> R { ops }` — a function with its own typed body,
    /// independent of rule labels.
    fn parse_fn_decl(&mut self) -> PResult<FnDecl> {
        self.eat_kw("fn")?;
        let name = self.ident()?;
        if matches!(self.peek(), Tok::Punct('=')) {
            let loc = self.loc();
            return Err(self.err_at(
                &loc,
                "`fn name = label` is no longer supported — functions are independent of rule labels; write `fn name(params) -> Ret { ... }`",
            ));
        }
        self.eat_punct('(')?;
        let mut params = Vec::new();
        if !matches!(self.peek(), Tok::Punct(')')) {
            loop {
                let pname = self.ident()?;
                self.eat_punct(':')?;
                let (kind, sort) = self.parse_fn_type()?;
                params.push((pname, kind, sort));
                if matches!(self.peek(), Tok::Punct(',')) {
                    self.next();
                } else {
                    break;
                }
            }
        }
        self.eat_punct(')')?;
        let ret = if matches!(self.peek(), Tok::Punct('-')) {
            self.next(); // '-'
            self.eat_punct('>')?; // '->'
            if matches!(self.peek(), Tok::Ident(s) if s == "unit") {
                self.next();
                None
            } else {
                Some(self.parse_fn_type()?)
            }
        } else {
            None
        };
        let body = self.parse_block_ops()?;
        Ok(FnDecl {
            name,
            sig: FnSig { params, ret },
            body,
        })
    }

    /// Parse a type in a function signature: data sorts, `own`/`ref`/`const`
    /// handles, `label`, `fn`, or `unit` (only as a return type).
    fn parse_fn_type(&mut self) -> PResult<(VarKind, Option<Sort>)> {
        let loc = self.loc();
        match self.next() {
            Tok::Ident(s) => match s.as_str() {
                "int" => Ok((VarKind::Const, Some(Sort::Int))),
                "float" => Ok((VarKind::Const, Some(Sort::Float))),
                "string" | "str" => Ok((VarKind::Const, Some(Sort::Str))),
                "bool" => Ok((VarKind::Const, Some(Sort::Bool))),
                "sym" => Ok((VarKind::Const, Some(Sort::Sym))),
                "label" => Ok((VarKind::Label, Some(Sort::Label))),
                _ => Err(self.err_at(
                    &loc,
                    format!("unknown function type '{s}' — expected int, float, string, bool, sym, label, fn, own, ref, const or unit"),
                )),
            },
            Tok::Kw("own") => Ok((VarKind::Own, None)),
            Tok::Kw("ref") => Ok((VarKind::Ref, None)),
            Tok::Kw("const") => Ok((VarKind::Const, None)),
            Tok::Kw("fn") => Ok((VarKind::Fn, Some(Sort::Fn))),
            t => Err(self.err_at(
                &loc,
                format!("expected a function type, got {}", tok_desc(&t)),
            )),
        }
    }

    fn parse_index(&mut self) -> PResult<Index> {
        self.eat_punct('[')?;
        let idx = match self.peek().clone() {
            Tok::Int(i) => {
                self.next();
                Index::Lit(i)
            }
            _ => Index::Var(self.ident()?),
        };
        self.eat_punct(']')?;
        Ok(idx)
    }

    fn parse_arg(&mut self) -> PResult<Arg> {
        Ok(match self.peek().clone() {
            Tok::Int(_)
            | Tok::Float(_)
            | Tok::Str(_)
            | Tok::Bool(_)
            | Tok::Sym(_)
            | Tok::Label(_)
            | Tok::Kw("fn") => Arg::Lit(self.parse_value()?),
            _ => Arg::Var(self.ident()?),
        })
    }

    /// Shared `call` parser: `call(f, args)`, `call f(args)`, `call *x(args)`.
    fn parse_call_tail(&mut self) -> PResult<(bool, String, Vec<Arg>)> {
        let indirect = if matches!(self.peek(), Tok::Punct('*')) {
            self.next();
            true
        } else {
            false
        };
        // Old-style `call(f, args)` keeps the name inside the parentheses.
        let in_parens = matches!(self.peek(), Tok::Punct('('));
        if in_parens {
            self.next();
        }
        let name = self.ident()?;
        let mut args = Vec::new();
        if in_parens || matches!(self.peek(), Tok::Punct('(')) {
            if in_parens {
                if matches!(self.peek(), Tok::Punct(',')) {
                    self.next();
                    loop {
                        args.push(self.parse_arg()?);
                        if matches!(self.peek(), Tok::Punct(',')) {
                            self.next();
                        } else {
                            break;
                        }
                    }
                }
            } else {
                self.next(); // '(' after a bare function name
                if !matches!(self.peek(), Tok::Punct(')')) {
                    loop {
                        args.push(self.parse_arg()?);
                        if matches!(self.peek(), Tok::Punct(',')) {
                            self.next();
                        } else {
                            break;
                        }
                    }
                }
            }
            self.eat_punct(')')?;
        }
        Ok((indirect, name, args))
    }

    /// `priority lbl : r1 > r2 > …` — explicit rule priority for one state
    /// (§9.5). Rules earlier in the list fire first when several guards are
    /// true at `lbl`; unlisted rules sort last in source order.
    fn parse_priority(&mut self) -> PResult<(String, Vec<String>)> {
        self.eat_kw("priority")?;
        let label = self.ident()?;
        self.eat_punct(':')?;
        let mut order = Vec::new();
        loop {
            order.push(self.ident()?);
            if matches!(self.peek(), Tok::Punct('>')) {
                self.next();
            } else {
                break;
            }
        }
        Ok((label, order))
    }

    /// Field/element sort: `int | float | string | bool | sym | @T | [T; n]`.
    fn parse_field_sort(&mut self) -> PResult<FieldSort> {
        let loc = self.loc();
        match self.next() {
            Tok::Label(t) => Ok(FieldSort::Ptr(t)),
            Tok::Punct('[') => {
                let elem = self.parse_field_sort()?;
                self.eat_punct(';')?;
                let n = self.int()?;
                if n < 0 {
                    return Err(self.err_at(&loc, "array length must be non-negative"));
                }
                self.eat_punct(']')?;
                Ok(FieldSort::Array(Box::new(elem), n as usize))
            }
            Tok::Ident(s) => match s.as_str() {
                "int" => Ok(FieldSort::Int),
                "float" => Ok(FieldSort::Float),
                "string" | "str" => Ok(FieldSort::Str),
                "bool" => Ok(FieldSort::Bool),
                "sym" => Ok(FieldSort::Sym),
                other => Err(self.err(format!(
                    "unknown sort '{other}' — expected int, float, string, bool, sym, @TypeName or [sort; n]"
                ))),
            },
            t => Err(self.err_at(
                &loc,
                format!("expected a sort, got {}", tok_desc(&t)),
            )),
        }
    }

    /// `type Name = { field: sort, … }`, `type Name = Base { … }` (subtype),
    /// or an ADT: `type Name = Variant { … } | Variant2 | …` — sort is
    /// int|float|string|bool|sym|@Type|[sort; n]
    fn parse_type_decl(&mut self) -> PResult<TypeDecl> {
        self.eat_kw("type")?;
        let name = self.ident()?;
        self.eat_punct('=')?;
        // After `type Name =` we have one of:
        //   { field: sort, … }                     — anonymous-shape product
        //   Base { … }                             — product extending Base
        //   Variant { … } | Variant2 | …           — ADT (sum of constructors)
        // The Base-vs-Variant ambiguity (`Ident { … }`) resolves after the
        // first block: a following '|' means the ident was the first variant.
        if matches!(self.peek(), Tok::Ident(_)) {
            let first = self.ident()?;
            let block = self.parse_field_block()?;
            if matches!(self.peek(), Tok::Punct('|')) {
                // ADT: `first` was the first constructor
                let mut variants = vec![(first, block)];
                while matches!(self.peek(), Tok::Punct('|')) {
                    self.next();
                    let vname = self.ident()?;
                    let fields = if matches!(self.peek(), Tok::Punct('{')) {
                        self.parse_field_block()?
                    } else {
                        Vec::new()
                    };
                    variants.push((vname, fields));
                }
                return Ok(TypeDecl {
                    name,
                    extends: None,
                    fields: Vec::new(),
                    variants: Some(variants),
                });
            }
            // product extending `first`
            return Ok(TypeDecl {
                name,
                extends: Some(first),
                fields: block,
                variants: None,
            });
        }
        let fields = self.parse_field_block()?;
        Ok(TypeDecl {
            name,
            extends: None,
            fields,
            variants: None,
        })
    }

    /// `{ field: sort, … }` — a field block (product type or ADT variant payload)
    fn parse_field_block(&mut self) -> PResult<Vec<(String, FieldSort)>> {
        self.eat_punct('{')?;
        let mut fields = Vec::new();
        loop {
            if matches!(self.peek(), Tok::Punct('}')) {
                break;
            }
            let fname = self.ident()?;
            self.eat_punct(':')?;
            let sort = self.parse_field_sort()?;
            fields.push((fname, sort));
            if matches!(self.peek(), Tok::Punct(',')) {
                self.next();
            } else {
                break;
            }
        }
        self.eat_punct('}')?;
        Ok(fields)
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
        // `at(name)` may be omitted when it equals the rule name (§2 sugar):
        // `rule work { when n == 1 => … }` ≡ `when at(work) && n == 1`.
        let guard = if matches!(self.peek(), Tok::Kw("at")) {
            self.parse_guard()?
        } else {
            let extra = self.parse_cond()?;
            match extra {
                // bare `when =>`: just at(name)
                Guard::At(s) if s.is_empty() => Guard::At(name.clone()),
                other => Guard::And(Box::new(Guard::At(name.clone())), Box::new(other)),
            }
        };
        self.eat_punct('>')?; // =>
        let effect = self.parse_ops()?;
        self.eat_punct('}')?;
        Ok(Rule {
            name,
            inv,
            guard,
            effect,
        })
    }

    fn parse_inv_list(&mut self) -> PResult<Vec<InvConstraint>> {
        let mut out = Vec::new();
        loop {
            let v = self.ident()?;
            self.eat_punct(':')?;
            let loc = self.loc();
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
                t => {
                    return Err(self.err_at(
                        &loc,
                        format!(
                            "bad inv constraint for '{v}': expected own | ref | const | label | null | notnull | 1 | w, got {}",
                            tok_desc(&t)
                        ),
                    ))
                }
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
                let loc = self.loc();
                match self.next() {
                    Tok::Kw("null") => g = Guard::And(Box::new(g), Box::new(Guard::IsNull(head))),
                    Tok::Kw("notnull") => {
                        g = Guard::And(Box::new(g), Box::new(Guard::NotNull(head)))
                    }
                    Tok::Kw("is") => {
                        let ctor = self.ident()?;
                        g = Guard::And(
                            Box::new(g),
                            Box::new(Guard::IsCtor(head, ctor)),
                        );
                    }
                    Tok::Punct('Q') => {
                        match self.peek().clone() {
                            Tok::Kw("null") => {
                                self.next();
                                g = Guard::And(Box::new(g), Box::new(Guard::IsNull(head)));
                            }
                            _ => {
                                let v = self.parse_value()?;
                                g = Guard::And(Box::new(g), Box::new(Guard::Eq(head, v)));
                            }
                        }
                    }
                    Tok::Punct('=') => {
                        return Err(self.err_at(
                            &loc,
                            "equality in a guard is '==', not '=' ('=' is assignment in effects). \
                             e.g. `when at(l) && x == 1`"
                                .to_string(),
                        ));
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
                            return Err(self.err_at(
                                &loc,
                                format!(
                                    "comparison rhs must be a number, got {rhs:?} in guard on '{head}'"
                                ),
                            ));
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
                    t => {
                        return Err(self.err_at(
                            &loc,
                            format!(
                                "bad guard on '{head}': expected ==, !=, <, <=, >, >=, null, notnull or 'is Ctor', got {}",
                                tok_desc(&t)
                            ),
                        ))
                    }
                }
            } else {
                // path like h.next — null check on the full dotted path
                let path_str = path.join(".");
                let loc = self.loc();
                match self.next() {
                    Tok::Punct('N') => {
                        self.eat_kw("null")?;
                        g = Guard::And(Box::new(g), Box::new(Guard::NotNull(path_str.clone())));
                    }
                    Tok::Punct('Q') => {
                        self.eat_kw("null")?;
                        g = Guard::And(Box::new(g), Box::new(Guard::IsNull(path_str.clone())));
                    }
                    Tok::Punct('=') => {
                        return Err(self.err_at(
                            &loc,
                            format!("equality in a guard is '==', not '=' — write '{path_str} == null'"),
                        ));
                    }
                    t => {
                        return Err(self.err_at(
                            &loc,
                            format!(
                                "bad guard on field path '{path_str}': expected '== null' or '!= null', got {}",
                                tok_desc(&t)
                            ),
                        ))
                    }
                }
            }
        }
        Ok(g)
    }

    fn parse_value(&mut self) -> PResult<Value> {
        let loc = self.loc();
        match self.next() {
            Tok::Int(i) => Ok(Value::Int(i)),
            Tok::Float(f) => Ok(Value::Float(f)),
            Tok::Str(s) => Ok(Value::Str(s)),
            Tok::Bool(b) => Ok(Value::Bool(b)),
            Tok::Sym(s) => Ok(Value::Sym(s)),
            Tok::Label(l) => Ok(Value::Label(l)),
            // `fn name` as a value literal → first-class function
            Tok::Kw("fn") => {
                let n = self.ident()?;
                Ok(Value::Fn(n))
            }
            t => Err(self.err_at(
                &loc,
                format!(
                    "expected a value literal (int, float, string, bool, 'sym, @label or fn name), got {}",
                    tok_desc(&t)
                ),
            )),
        }
    }

    fn parse_ops(&mut self) -> PResult<Vec<Op>> {
        let mut ops = Vec::new();
        loop {
            // allow whitespace/newline-separated ops without ';'
            match self.peek() {
                Tok::Punct('}') | Tok::Eof => break,
                Tok::Punct(';') => {
                    self.next();
                    continue;
                }
                _ => {}
            }
            ops.push(self.parse_op()?);
            if matches!(self.peek(), Tok::Punct(';')) {
                self.next();
            }
        }
        Ok(ops)
    }

    /// A guard condition without the leading at(...): atoms joined by &&.
    /// Used by `if`/`while` conditions. A bare condition (next token is `=>`)
    /// is signaled with `Guard::At("")` — only meaningful for the rule
    /// sugar, which replaces it with the rule name.
    fn parse_cond(&mut self) -> PResult<Guard> {
        if matches!(self.peek(), Tok::Punct('>')) {
            return Ok(Guard::At(String::new()));
        }
        let mut g = self.parse_cond_atom()?;
        while matches!(self.peek(), Tok::Punct('&')) {
            self.next();
            let a = self.parse_cond_atom()?;
            g = Guard::And(Box::new(g), Box::new(a));
        }
        Ok(g)
    }

    fn parse_cond_atom(&mut self) -> PResult<Guard> {
        // optional '!' negation
        if matches!(self.peek(), Tok::Punct('!')) {
            self.next();
            return Ok(Guard::Not(Box::new(self.parse_cond_atom()?)));
        }
        // parens are optional in bare rule conditions (`when n == 1 =>`);
        // required in if/while. Track whether we consumed one so we know
        // whether to require the closing ')'.
        let had_paren = matches!(self.peek(), Tok::Punct('('));
        if had_paren {
            self.next();
        }
        let path = self.parse_path()?;
        let head = path[0].clone();
        let loc = self.loc();
        let atom = if path.len() == 1 {
            match self.next() {
                Tok::Kw("null") => Guard::IsNull(head),
                Tok::Kw("notnull") => Guard::NotNull(head),
                Tok::Kw("is") => {
                    let ctor = self.ident()?;
                    Guard::IsCtor(head, ctor)
                }
                Tok::Punct('Q') => match self.peek().clone() {
                    Tok::Kw("null") => {
                        self.next();
                        Guard::IsNull(head)
                    }
                    _ => Guard::Eq(head, self.parse_value()?),
                },
                Tok::Punct('=') => {
                    return Err(self.err_at(
                        &loc,
                        "equality in a condition is '==', not '=' — e.g. `if (x == 1) { … }`".to_string(),
                    ));
                }
                Tok::Punct('N') => match self.peek().clone() {
                    Tok::Kw("null") => {
                        self.next();
                        Guard::NotNull(head)
                    }
                    _ => Guard::Ne(head, self.parse_value()?),
                },
                Tok::Punct(op @ ('<' | '>' | 'L' | 'G')) => {
                    let v = self.parse_value()?;
                    if v.as_num().is_none() {
                        return Err(self.err_at(
                            &loc,
                            format!(
                                "comparison rhs must be a number, got {v:?} in condition on '{head}'"
                            ),
                        ));
                    }
                    let cmp = match op {
                        '<' => CmpOp::Lt,
                        'L' => CmpOp::Le,
                        '>' => CmpOp::Gt,
                        'G' => CmpOp::Ge,
                        _ => unreachable!(),
                    };
                    Guard::Cmp(head, cmp, v)
                }
                t => {
                    return Err(self.err_at(
                        &loc,
                        format!(
                            "bad condition atom on '{head}': expected ==, !=, <, <=, >, >=, null, notnull or 'is Ctor', got {}",
                            tok_desc(&t)
                        ),
                    ))
                }
            }
        } else {
            let path_str = path.join(".");
            match self.next() {
                Tok::Punct('N') => {
                    self.eat_kw("null")?;
                    Guard::NotNull(path_str)
                }
                Tok::Punct('Q') => {
                    self.eat_kw("null")?;
                    Guard::IsNull(path_str)
                }
                Tok::Punct('=') => {
                    return Err(self.err_at(
                        &loc,
                        format!("equality in a condition is '==', not '=' — write '{path_str} == null'"),
                    ));
                }
                t => {
                    return Err(self.err_at(
                        &loc,
                        format!(
                            "bad condition on field path '{path_str}': expected '== null' or '!= null', got {}",
                            tok_desc(&t)
                        ),
                    ))
                }
            }
        };
        if had_paren {
            self.eat_punct(')')?;
        }
        Ok(atom)
    }

    fn parse_block_ops(&mut self) -> PResult<Vec<Op>> {
        self.eat_punct('{')?;
        let mut ops = Vec::new();
        while !matches!(self.peek(), Tok::Punct('}')) {
            ops.push(self.parse_op()?);
            if matches!(self.peek(), Tok::Punct(';')) {
                self.next();
            }
        }
        self.eat_punct('}')?;
        Ok(ops)
    }

    fn parse_op(&mut self) -> PResult<Op> {
        match self.peek().clone() {
            Tok::Kw("if") => {
                self.next();
                let cond = self.parse_cond()?;
                let then = self.parse_block_ops()?;
                let els = if matches!(self.peek(), Tok::Kw("else")) {
                    self.next();
                    self.parse_block_ops()?
                } else {
                    Vec::new()
                };
                return Ok(Op::If {
                    cond: Box::new(cond),
                    then,
                    els,
                });
            }
            Tok::Kw("match") => {
                return self.parse_match();
            }
            Tok::Kw("while") => {
                self.next();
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
                let cond = self.parse_cond()?;
                let body = self.parse_block_ops()?;
                return Ok(Op::While {
                    cond: Box::new(cond),
                    body,
                    inv,
                });
            }
            _ => {}
        }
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
                let (indirect, name, args) = self.parse_call_tail()?;
                if indirect {
                    Ok(Op::CallVar {
                        var: name,
                        args,
                        dst: None,
                    })
                } else {
                    Ok(Op::Call {
                        name,
                        args,
                        dst: None,
                    })
                }
            }
            Tok::Kw("ret") => {
                self.next();
                let rv = match self.peek().clone() {
                    Tok::Punct('}') | Tok::Punct(';') | Tok::Eof => None,
                    Tok::Ident(s) => {
                        self.next();
                        if matches!(self.peek(), Tok::Punct('.')) {
                            let f = self.parse_path_tail()?;
                            Some(RetVal::Field(s, f))
                        } else {
                            Some(RetVal::Var(s))
                        }
                    }
                    Tok::Int(_)
                    | Tok::Float(_)
                    | Tok::Str(_)
                    | Tok::Bool(_)
                    | Tok::Sym(_)
                    | Tok::Label(_)
                    | Tok::Kw("fn") => Some(RetVal::Lit(self.parse_value()?)),
                    t => {
                        let loc = self.loc();
                        return Err(self.err_at(
                            &loc,
                            format!(
                                "bad return value: expected a variable or literal, got {}",
                                tok_desc(&t)
                            ),
                        ));
                    }
                };
                Ok(Op::Ret(rv))
            }
            Tok::Kw("alloc") => {
                self.next();
                self.eat_punct('(')?;
                let v = self.ident()?;
                self.eat_punct(',')?;
                if matches!(self.peek(), Tok::Punct('[')) {
                    let sort = self.parse_field_sort()?;
                    self.eat_punct(')')?;
                    return Ok(Op::AllocArray(v, sort));
                }
                let loc = self.loc();
                match self.next() {
                    // alloc(x, TypeName) — custom type: single ident followed by ')'
                    Tok::Ident(t) if matches!(self.peek(), Tok::Punct(')')) => {
                        self.eat_punct(')')?;
                        Ok(Op::AllocTyped(v, t))
                    }
                    // alloc(x, f1, f2, …) — anonymous shape
                    Tok::Ident(f0) => {
                        let mut fields = vec![f0];
                        while matches!(self.peek(), Tok::Punct(',')) {
                            self.next();
                            fields.push(self.ident()?);
                        }
                        self.eat_punct(')')?;
                        Ok(Op::Alloc2(v, fields))
                    }
                    t => Err(self.err_at(
                        &loc,
                        format!(
                            "bad alloc: expected a type name (alloc({v}, Type)) or field list (alloc({v}, f1, f2)), got {}",
                            tok_desc(&t)
                        ),
                    )),
                }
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
                let loc = self.loc();
                self.next();
                Err(self.err_at(
                    &loc,
                    "unexpected '*': indirect goto must be written 'goto *x'".to_string(),
                ))
            }
            Tok::Ident(dst) => {
                self.next();
                // array write: dst[i] = value | srcvar | null
                if matches!(self.peek(), Tok::Punct('[')) {
                    let idx = self.parse_index()?;
                    self.eat_punct('=')?;
                    return match self.peek().clone() {
                        Tok::Ident(src) => {
                            self.next();
                            Ok(Op::ArrayWrite { arr: dst, idx, src })
                        }
                        Tok::Kw("null") => {
                            self.next();
                            Ok(Op::ArrayWriteNull { arr: dst, idx })
                        }
                        _ => Ok(Op::ArrayWriteLit {
                            arr: dst,
                            idx,
                            val: self.parse_value()?,
                        }),
                    };
                }
                // field write: dst.field = value | dst.field = srcvar | dst.field = null
                if matches!(self.peek(), Tok::Punct('.')) {
                    let f = self.parse_path_tail()?;
                    self.eat_punct('=')?;
                    return match self.peek().clone() {
                        Tok::Ident(src) => {
                            self.next();
                            Ok(Op::Write(dst, f, src))
                        }
                        Tok::Kw("null") => {
                            self.next();
                            Ok(Op::WriteNull(dst, f))
                        }
                        _ => {
                            let v = self.parse_value()?;
                            Ok(Op::WriteLit(dst, f, v))
                        }
                    };
                }
                match self.next() {
                    Tok::Punct('=') => {
                        // dst = src.field  |  dst = move src[|.path]  |  dst = literal
                        let loc = self.loc();
                        match self.peek().clone() {
                            Tok::Kw("call") => {
                                self.next();
                                let (indirect, name, args) = self.parse_call_tail()?;
                                if indirect {
                                    Ok(Op::CallVar {
                                        var: name,
                                        args,
                                        dst: Some(dst),
                                    })
                                } else {
                                    Ok(Op::Call {
                                        name,
                                        args,
                                        dst: Some(dst),
                                    })
                                }
                            }
                            Tok::Kw("move") => {
                                self.next();
                                let src = self.ident()?;
                                // dst = move src  |  dst = move src.field.path
                                if matches!(self.peek(), Tok::Punct('.')) {
                                    let f = self.parse_path_tail()?;
                                    Ok(Op::MoveField(dst, src, f))
                                } else {
                                    Ok(Op::Move(dst, src))
                                }
                            }
                            Tok::Int(_) | Tok::Float(_) | Tok::Str(_) | Tok::Bool(_) | Tok::Sym(_) | Tok::Label(_) | Tok::Kw("fn") => {
                                Ok(Op::Set(dst, self.parse_value()?))
                            }
                            Tok::Kw("len") => {
                                self.next();
                                self.eat_punct('(')?;
                                let arr = self.ident()?;
                                self.eat_punct(')')?;
                                Ok(Op::ArrayLen { dst, arr })
                            }
                            Tok::Ident(src) => {
                                self.next();
                                // dst = src | dst = src.field.path | dst = src[i]
                                if matches!(self.peek(), Tok::Punct('[')) {
                                    let idx = self.parse_index()?;
                                    Ok(Op::ArrayRead { dst, arr: src, idx })
                                } else if matches!(self.peek(), Tok::Punct('.')) {
                                    let f = self.parse_path_tail()?;
                                    Ok(Op::Read(dst, src, f))
                                } else {
                                    Ok(Op::Move(dst, src))
                                }
                            }
                            Tok::Punct('&') => {
                                // dst = &src — sugar for borrow(dst, src)
                                self.next(); // consume '&'
                                let src = self.ident()?;
                                Ok(Op::Borrow(dst, src))
                            }
                            t => Err(self.err_at(
                                &loc,
                                format!(
                                    "bad right-hand side for '{dst} =': expected a literal, 'move x', 'x.field', '&x', or 'call f(...)', got {}",
                                    tok_desc(&t)
                                ),
                            )),
                        }
                    }
                    Tok::Punct('A') => {
                        // dst += src.field  |  dst += number
                        let loc = self.loc();
                        match self.peek().clone() {
                            Tok::Int(_) | Tok::Float(_) => {
                                let v = self.parse_value()?;
                                Ok(Op::Add(dst, v))
                            }
                            Tok::Ident(src) => {
                                self.next();
                                if matches!(self.peek(), Tok::Punct('.')) {
                                    let f = self.parse_path_tail()?;
                                    Ok(Op::AddFieldConst(dst, src, f))
                                } else {
                                    // plain var: dst += src — desugared as a
                                    // read of a const var into a temp + Add
                                    Ok(Op::AddVar(dst, src))
                                }
                            }
                            t => Err(self.err_at(
                                &loc,
                                format!(
                                    "bad right-hand side for '{dst} +=': expected a number or 'x.field', got {}",
                                    tok_desc(&t)
                                ),
                            )),
                        }
                    }
                    t => Err(self.err_at(
                        &self.loc(),
                        format!(
                            "bad op after '{dst}': expected '=', '+=', or '.field =', got {}",
                            tok_desc(&t)
                        ),
                    )),
                }
            }
            t => {
                let loc = self.loc();
                Err(self.err_at(
                    &loc,
                    format!(
                        "expected an op (goto/call/ret/alloc/borrow/drop/move/if/while or assignment), got {}",
                        tok_desc(&t)
                    ),
                ))
            }
        }
    }
}

pub fn parse(src: &str) -> PResult<Program> {
    Parser::new(src)?.parse_program()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ast::{Guard, Op, Value};

    #[test]
    fn equality_requires_double_equals() {
        let p = parse(r#"rule start { when at(start) && x == 1 && s == "hi" => goto(end) }"#)
            .expect("== guards must parse");
        fn eq_atoms<'a>(g: &'a Guard, out: &mut Vec<(&'a str, &'a Value)>) {
            match g {
                Guard::And(a, b) => {
                    eq_atoms(a, out);
                    eq_atoms(b, out);
                }
                Guard::Eq(v, val) => out.push((v, val)),
                _ => {}
            }
        }
        let mut eqs = Vec::new();
        eq_atoms(&p.rules[0].guard, &mut eqs);
        assert!(
            eqs.iter()
                .any(|(v, val)| *v == "x" && **val == Value::Int(1))
        );
        assert!(
            eqs.iter()
                .any(|(v, val)| *v == "s" && **val == Value::Str("hi".into()))
        );

        let err = parse("rule start { when at(start) && x = 1 => goto(end) }").unwrap_err();
        assert!(err.contains("equality in a guard is '=='"), "{err}");
    }

    #[test]
    fn field_paths_and_conditions_require_double_equals() {
        let p = parse(
            "rule start { when at(start) && h.next == null => r = &h; if (r != null) { goto(end) } }",
        )
        .expect("== null and borrow sugar must parse");
        assert!(format!("{:?}", p.rules[0].guard).contains("IsNull(\"h.next\")"));
        assert!(
            p.rules[0]
                .effect
                .iter()
                .any(|op| matches!(op, Op::Borrow(r, h) if r == "r" && h == "h"))
        );

        for src in [
            "rule start { when at(start) && h.next = null => goto(end) }",
            "rule start { when at(start) => if (x = 1) { goto(end) } }",
        ] {
            let err = parse(src).unwrap_err();
            assert!(
                err.contains("equality in a") && err.contains("'=='"),
                "{err}"
            );
        }
    }

    #[test]
    fn adt_decls_and_match_parse() {
        let p = parse(
            "type Shape = Circle { r: int } | Point\nrule start { when at(start) => alloc(c, Circle); match c { Circle { c.r = 1 } | Point { } } goto(end) }",
        )
        .unwrap();
        let td = &p.types[0];
        assert_eq!(td.name, "Shape");
        let variants = td.variants.as_ref().unwrap();
        assert_eq!(variants.len(), 2);
        assert_eq!(variants[0].0, "Circle");
        assert!(
            p.rules[0]
                .effect
                .iter()
                .any(|op| matches!(op, Op::Match { .. }))
        );
        assert!(p.ctor_of("Circle").is_some());
    }

    #[test]
    fn product_type_with_extends_still_parses() {
        let p = parse(
            "type B = { v: int }\ntype D = B { extra: string }\nrule s { when at(s) => goto(end) }",
        )
        .unwrap();
        assert!(p.types[1].extends.as_deref() == Some("B"));
        assert!(p.types[1].variants.is_none());
    }

    #[test]
    fn arrays_parse_with_int_indices() {
        let p = parse(
            "rule start { when at(start) => alloc(a, [int; 4]); a[0] = 1; i = 2; v = a[i]; n = len(a); goto(end) }",
        )
        .unwrap();
        assert!(matches!(
            &p.rules[0].effect[0],
            Op::AllocArray(_, FieldSort::Array(_, 4))
        ));
        assert!(
            p.rules[0]
                .effect
                .iter()
                .any(|op| matches!(op, Op::ArrayRead { .. }))
        );
        assert!(
            p.rules[0]
                .effect
                .iter()
                .any(|op| matches!(op, Op::ArrayLen { .. }))
        );
    }

    #[test]
    fn old_fn_form_is_a_breaking_error() {
        let err = parse("fn helper = hstart").unwrap_err();
        assert!(err.contains("no longer supported"), "{err}");
        assert!(err.contains("fn name(params) -> Ret"), "{err}");
    }

    #[test]
    fn functions_parse_signature_arguments_and_returns() {
        let p = parse(
            "fn add(n: int) -> int { n += 1; ret n }\nrule start { when at(start) => acc = call(add, 41); cb = fn add; r = call *cb (acc); goto(end) }",
        )
        .unwrap();
        assert_eq!(p.fns[0].sig.params.len(), 1);
        assert_eq!(p.fns[0].sig.ret, Some((VarKind::Const, Some(Sort::Int))));
        assert!(
            p.rules[0]
                .effect
                .iter()
                .any(|op| matches!(op, Op::Call { dst: Some(d), .. } if d == "acc"))
        );
        assert!(
            p.rules[0]
                .effect
                .iter()
                .any(|op| matches!(op, Op::CallVar { dst: Some(d), .. } if d == "r"))
        );
        assert!(
            p.fns[0]
                .body
                .iter()
                .any(|op| matches!(op, Op::Ret(Some(RetVal::Var(v))) if v == "n"))
        );
    }

    #[test]
    fn error_locations_are_line_and_column_accurate() {
        let err = parse("rule start {\n  when at(start) && x = 1 => goto(end)\n}").unwrap_err();
        assert!(err.starts_with("line 2, col 23:"), "{err}");
    }

    #[test]
    fn rule_sugar_omits_at_when_it_matches_the_rule_name() {
        // bare `when =>` = at(name)
        let p = parse("rule start { when => acc = 1 }").unwrap();
        assert_eq!(p.rules[0].guard, Guard::At("start".into()));
        // `when n == 1 =>` = at(name) && n == 1 (parens optional)
        let p = parse("rule work { when n == 1 => acc = 2 }").unwrap();
        assert_eq!(
            p.rules[0].guard,
            Guard::And(
                Box::new(Guard::At("work".into())),
                Box::new(Guard::Eq("n".into(), Value::Int(1)))
            )
        );
        // explicit at() still works and wins when different
        let p = parse("rule a { when at(b) => goto(end) }").unwrap();
        assert_eq!(p.rules[0].guard, Guard::At("b".into()));
        // field-path atom without parens
        let p = parse("rule w { when h.next == null => acc = 1 }").unwrap();
        assert_eq!(
            p.rules[0].guard,
            Guard::And(
                Box::new(Guard::At("w".into())),
                Box::new(Guard::IsNull("h.next".into()))
            )
        );
    }

    #[test]
    fn implicit_trailing_goto_end_is_added_by_desugar() {
        let p = crate::sugar::desugar(&parse("rule start { when at(start) => acc = 1 }").unwrap());
        assert!(matches!(p.rules[0].effect.last(), Some(Op::Goto(l)) if l == "end"));
        // explicit goto is not doubled
        let p = crate::sugar::desugar(
            &parse("rule start { when at(start) => acc = 1; goto(done) }").unwrap(),
        );
        assert_eq!(p.rules[0].effect.len(), 2);
        assert!(matches!(p.rules[0].effect.last(), Some(Op::Goto(l)) if l == "done"));
    }
}
