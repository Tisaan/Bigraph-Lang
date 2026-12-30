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
    /// §9.7: bare `@` (goto('state, @)) — forward the same entry interface
    /// this state was entered with.
    AtCtx,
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
        Tok::AtCtx => "'@'".to_string(),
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
                    "path" => Some("path"),
                    "on" => Some("on"),
                    "use" => Some("use"),
                    "builtin" => Some("builtin"),
                    // §9.10: `var x: T` — declaration-only variable (no value yet).
                    "var" => Some("var"),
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
                    // §9.7: bare '@' in a goto arg means "the same interface
                    // this state was entered with" (Tok::AtCtx); elsewhere it
                    // is still an error.
                    toks.push(Tok::AtCtx);
                    offs.push(off);
                    continue;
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
    /// Pre-ops (EvalExpr / Op::Call) emitted while lowering expressions.
    pending: Vec<Op>,
    /// v0.2.6 audit fix: recursion depth limit for nested expressions
    depth: usize,
}

type PResult<T> = Result<T, String>;

/// Result of parsing one `state` declaration.
struct StateDecl {
    /// State label (without the leading `'`).
    name: String,
    rules: Vec<Rule>,
    priority: Option<(String, Vec<String>)>,
    uses: Vec<PathUse>,
    /// §9.9: entry-interface signature from `state 'name(p: T, …) { … }`.
    sig: Option<crate::ast::FnSig>,
}

impl Parser {
    pub fn new(src: &str) -> PResult<Self> {
        let (toks, offs) = lex(src)?;
        Ok(Parser {
            src: src.to_string(),
            starts: line_starts(src),
            toks,
            offs,
            pos: 0,
            pending: Vec::new(),
            depth: 0,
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
            // §9.9: `builtin` is a keyword, but as a call target name
            // (`call(builtin alloc, …)`) it must be accepted where an
            // identifier is expected right after `builtin`.
            Tok::Kw("builtin") => Ok("builtin".to_string()),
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

    /// New syntax (v0.2.2): a program is a list of `fn`, `type`, `path` and
    /// `state` declarations. Rules and priorities live inside state bodies;
    /// named paths are attached to states with `[on 'p, …]`.
    pub fn parse_program(&mut self) -> PResult<Program> {
        let mut rules = Vec::new();
        let mut fns = Vec::new();
        let mut types = Vec::new();
        let mut priorities = Vec::new();
        let mut paths = Vec::new();
        let mut path_uses = Vec::new();
        // §9.9: `state 'name(params) { … }` entry-interface signatures.
        let mut state_sigs = Vec::new();
        while !matches!(self.peek(), Tok::Eof) {
            if matches!(self.peek(), Tok::Kw("fn")) {
                fns.push(self.parse_fn_decl()?);
            } else if matches!(self.peek(), Tok::Kw("type")) {
                types.push(self.parse_type_decl()?);
            } else if matches!(self.peek(), Tok::Kw("path")) {
                paths.push(self.parse_path_decl()?);
            } else if matches!(self.peek(), Tok::Ident(s) if s == "state") {
                let state = self.parse_state_decl()?;
                rules.extend(state.rules);
                if let Some(prio) = state.priority {
                    priorities.push(prio);
                }
                path_uses.extend(state.uses);
                if let Some(sig) = state.sig {
                    state_sigs.push((state.name, sig));
                }
            } else {
                return Err(self.err(format!(
                    "expected 'fn', 'type', 'path' or 'state' declaration, got {}",
                    tok_desc(self.peek())
                )));
            }
        }
        // v0.2.2: the entry rule `start` is **required** — no implicit start
        // is generated anymore. It may live in any state, but exactly the
        // rule named `start` is where the runner begins.
        if !rules.iter().any(|r| r.name == "start") {
            return Err(self.err(
                "no rule named 'start' — the entry rule is required: \
                 add `rule start { … }` inside a state (e.g. `state 'start { rule start { … } }`)",
            ));
        }
        Ok(Program {
            errors: vec![],
            rules,
            fns,
            types,
            priorities,
            matches: Vec::new(),
            paths,
            path_uses,
            // filled by sugar::desugar (§9.7 scope owners)
            label_owner: Vec::new(),
            // §9.9: collected from `state 'name(params) { … }` headers
            state_sigs,
        })
    }

    fn parse_state_decl(&mut self) -> PResult<StateDecl> {
        self.next(); // Ident("state")
        let label = self.state_name()?;
        // §9.9: optional entry-interface signature `state 'name(p: T, …)`.
        let sig = if matches!(self.peek(), Tok::Punct('(')) {
            self.next();
            let mut params = Vec::new();
            let mut param_types = Vec::new();
            if !matches!(self.peek(), Tok::Punct(')')) {
                loop {
                    let pname = self.ident()?;
                    self.eat_punct(':')?;
                    let (typ, kind, sort) = self.parse_type_as_kind_sort()?;
                    params.push((pname, kind, sort));
                    param_types.push(typ);
                    if matches!(self.peek(), Tok::Punct(',')) {
                        self.next();
                    } else {
                        break;
                    }
                }
            }
            self.eat_punct(')')?;
            Some(crate::ast::FnSig {
                params,
                param_types,
                defaults: vec![],
                ret: None,
                ret_type: None,
            })
        } else {
            None
        };
        let mut uses = Vec::new();
        if matches!(self.peek(), Tok::Punct('[')) {
            self.next();
            loop {
                self.eat_kw("on")?;
                let path = self.state_name()?;
                uses.push(PathUse {
                    state: label.clone(),
                    path,
                });
                if matches!(self.peek(), Tok::Punct(',')) {
                    self.next();
                } else {
                    break;
                }
            }
            self.eat_punct(']')?;
        }
        self.eat_punct('{')?;
        let mut rules = Vec::new();
        let mut priority = None;
        loop {
            match self.peek().clone() {
                Tok::Punct('}') => {
                    self.next();
                    break;
                }
                Tok::Kw("priority") => {
                    let order = self.parse_priority_in_state()?;
                    if priority.replace((label.clone(), order)).is_some() {
                        return Err(self.err(format!("duplicate priority in state '{label}'")));
                    }
                }
                Tok::Kw("rule") => rules.push(self.parse_rule(&label)?),
                t => {
                    return Err(self.err(format!(
                        "expected 'rule', 'priority' or '}}' in state '{label}', got {}",
                        tok_desc(&t)
                    )));
                }
            }
        }
        Ok(StateDecl {
            name: label,
            rules,
            priority,
            uses,
            sig,
        })
    }

    /// `path 'name = [use 'base] link… [!'excl…]` — a named path pattern
    /// (§9.6). A link is `'a -> 'b` (dominance) or `'a => 'b` (direct
    /// predecessor); a trailing arrow with no target (`'a ->`) leaves the
    /// path open, ending at the state that attaches it with `on`.
    /// The declaration ends naturally at the next top-level keyword.
    fn parse_path_decl(&mut self) -> PResult<PathDecl> {
        self.eat_kw("path")?;
        let name = self.state_name()?;
        self.eat_punct('=')?;
        let mut base = None;
        let mut links = Vec::new();
        let mut excludes = Vec::new();
        if matches!(self.peek(), Tok::Kw("use")) {
            self.next();
            base = Some(self.state_name()?);
        }
        // Chain of links: `'a -> 'b => 'c` — consecutive arrows share the
        // intermediate node, so only the first link reads a source name.
        // Separators between links (commas, `;` or new keywords) end the
        // chain; an arrow followed by anything but a name is an open end.
        let mut from = match self.peek().clone() {
            Tok::Sym(_) => self.state_name()?,
            _ => String::new(),
        };
        while !from.is_empty() {
            let kind = if matches!(self.peek(), Tok::Punct('>')) {
                self.next();
                PathLinkKind::Direct // => lexed as one '>'
            } else if matches!(self.peek(), Tok::Punct('-')) {
                self.next();
                if matches!(self.peek(), Tok::Punct('>')) {
                    self.next();
                    PathLinkKind::Dominates // ->
                } else {
                    return Err(self.err(format!(
                        "expected '>' after '-' in path '{name}' (write '->', not a lone '-')"
                    )));
                }
            } else {
                break;
            };
            // A trailing arrow with no target leaves the path open.
            let to = if matches!(self.peek(), Tok::Sym(_)) {
                self.state_name()?
            } else {
                String::new()
            };
            let open = to.is_empty();
            links.push(PathLink {
                from: from.clone(),
                to: to.clone(),
                kind,
            });
            if open {
                break; // an open endpoint ends the chain
            }
            from = to; // next arrow chains from this link's target
        }
        while matches!(self.peek(), Tok::Punct('!')) {
            self.next();
            excludes.push(self.state_name()?);
        }
        if base.is_none() && links.is_empty() && excludes.is_empty() {
            return Err(self.err(format!(
                "path '{name}' is empty — expected 'use 'base', links like 'a -> 'b => or exclusions like !'c"
            )));
        }
        Ok(PathDecl {
            name,
            base,
            links,
            excludes,
        })
    }

    fn state_name(&mut self) -> PResult<String> {
        let loc = self.loc();
        match self.next() {
            Tok::Sym(s) => Ok(s),
            Tok::Ident(s) => Err(self.err_at(
                &loc,
                format!("state names start with \"'\": write '{s}', not '{s}' alone"),
            )),
            t => Err(self.err_at(
                &loc,
                format!("expected state name like 'name, got {}", tok_desc(&t)),
            )),
        }
    }

    fn label_name(&mut self) -> PResult<String> {
        match self.next() {
            Tok::Sym(s) | Tok::Ident(s) => Ok(s),
            t => Err(self.err(format!("expected label name, got {}", tok_desc(&t)))),
        }
    }

    fn parse_priority_in_state(&mut self) -> PResult<Vec<String>> {
        self.eat_kw("priority")?;
        self.eat_punct('(')?;
        let mut order = Vec::new();
        loop {
            order.push(self.ident()?);
            if matches!(self.peek(), Tok::Punct('>')) {
                self.next();
            } else {
                break;
            }
        }
        self.eat_punct(')')?;
        Ok(order)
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
                let op = self.parse_op()?;
                body.append(&mut self.pending);
                body.push(op);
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

    // ---- expression grammar for default parameter values (v0.2.5) ----
    // Precedence (low to high): ||, &&, == != < <= > >=, + -, * / %, unary - !,
    // primary (literals, vars, call(f, …), parenthesized expressions).

    fn parse_expr(&mut self) -> PResult<crate::ast::Expr> {
        // v0.2.6 audit fix: recursion depth limit for nested expressions
        const MAX_PARSE_DEPTH: usize = 500;
        if self.depth >= MAX_PARSE_DEPTH {
            return Err(self.err("expression nesting too deep — possible parser recursion issue"));
        }
        self.depth += 1;
        let result = self.parse_expr_inner();
        self.depth -= 1;
        result
    }

    fn parse_expr_inner(&mut self) -> PResult<crate::ast::Expr> {
        use crate::ast::{BinOp, Expr};
        let mut lhs = self.parse_expr_and()?;
        while matches!(self.peek(), Tok::Punct('|'))
            && matches!(self.toks.get(self.pos + 1), Some(Tok::Punct('|')))
        {
            self.next();
            self.next();
            let rhs = self.parse_expr_and()?;
            lhs = Expr::Binary(BinOp::Or, Box::new(lhs), Box::new(rhs));
        }
        Ok(lhs)
    }

    fn parse_expr_and(&mut self) -> PResult<crate::ast::Expr> {
        use crate::ast::{BinOp, Expr};
        let mut lhs = self.parse_expr_cmp()?;
        while matches!(self.peek(), Tok::Punct('&')) {
            self.next();
            let rhs = self.parse_expr_cmp()?;
            lhs = Expr::Binary(BinOp::And, Box::new(lhs), Box::new(rhs));
        }
        Ok(lhs)
    }

    fn parse_expr_cmp(&mut self) -> PResult<crate::ast::Expr> {
        use crate::ast::{BinOp, Expr};
        let mut lhs = self.parse_expr_add()?;
        loop {
            let op = match self.peek() {
                Tok::Punct('Q') => BinOp::Eq,
                Tok::Punct('N') => BinOp::Ne,
                Tok::Punct('<') => BinOp::Lt,
                Tok::Punct('L') => BinOp::Le,
                Tok::Punct('>') => BinOp::Gt,
                Tok::Punct('G') => BinOp::Ge,
                _ => break,
            };
            self.next();
            let rhs = self.parse_expr_add()?;
            lhs = Expr::Binary(op, Box::new(lhs), Box::new(rhs));
        }
        Ok(lhs)
    }

    fn parse_expr_add(&mut self) -> PResult<crate::ast::Expr> {
        use crate::ast::{BinOp, Expr};
        let mut lhs = self.parse_expr_mul()?;
        loop {
            let op = match self.peek() {
                Tok::Punct('+') => BinOp::Add,
                Tok::Punct('-') => BinOp::Sub,
                _ => break,
            };
            self.next();
            let rhs = self.parse_expr_mul()?;
            lhs = Expr::Binary(op, Box::new(lhs), Box::new(rhs));
        }
        Ok(lhs)
    }

    fn parse_expr_mul(&mut self) -> PResult<crate::ast::Expr> {
        use crate::ast::{BinOp, Expr};
        let mut lhs = self.parse_expr_unary()?;
        loop {
            let op = match self.peek() {
                Tok::Punct('*') => BinOp::Mul,
                Tok::Punct('/') => BinOp::Div,
                Tok::Punct('%') => BinOp::Mod,
                _ => break,
            };
            self.next();
            let rhs = self.parse_expr_unary()?;
            lhs = Expr::Binary(op, Box::new(lhs), Box::new(rhs));
        }
        Ok(lhs)
    }

    fn parse_expr_unary(&mut self) -> PResult<crate::ast::Expr> {
        use crate::ast::Expr;
        match self.peek() {
            Tok::Punct('-') => {
                self.next();
                Ok(Expr::Neg(Box::new(self.parse_expr_unary()?)))
            }
            Tok::Punct('!') => {
                self.next();
                Ok(Expr::Not(Box::new(self.parse_expr_unary()?)))
            }
            _ => self.parse_expr_atom(),
        }
    }

    fn parse_expr_atom(&mut self) -> PResult<crate::ast::Expr> {
        use crate::ast::Expr;
        let loc = self.loc();
        match self.peek().clone() {
            Tok::Punct('(') => {
                self.next();
                let e = self.parse_expr()?;
                self.eat_punct(')')?;
                Ok(e)
            }
            Tok::Kw("call") => {
                self.next();
                // Indirect call: call *f(args)
                let indirect = matches!(self.peek(), Tok::Punct('*'));
                if indirect {
                    self.next(); // '*'
                }
                let parenthesised = matches!(self.peek(), Tok::Punct('('));
                if parenthesised {
                    self.next();
                }
                let name = self.ident()?;
                if !indirect && name == "builtin" {
                    return Err(self.err_at(
                        &loc,
                        "builtin calls are not allowed inside default expressions".to_string(),
                    ));
                }
                let mut args = Vec::new();
                if matches!(self.peek(), Tok::Punct(',')) {
                    self.next();
                }
                if !matches!(self.peek(), Tok::Punct(')')) {
                    loop {
                        args.push(self.parse_expr()?);
                        if matches!(self.peek(), Tok::Punct(',')) {
                            self.next();
                        } else {
                            break;
                        }
                    }
                }
                if parenthesised {
                    self.eat_punct(')')?;
                }
                if indirect {
                    Ok(Expr::CallVar { var: name, args })
                } else {
                    Ok(Expr::Call { name, args })
                }
            }
            Tok::Int(_)
            | Tok::Float(_)
            | Tok::Str(_)
            | Tok::Bool(_)
            | Tok::Sym(_)
            | Tok::Label(_)
            | Tok::Kw("null")
            | Tok::Kw("fn")
            | Tok::Kw("builtin") => Ok(Expr::Lit(self.parse_value()?)),
            Tok::Ident(v) => {
                self.next();
                let mut base = Expr::Var(v);
                // Support chained access: a[0][1], a[0].field, a[0][0].field, etc.
                loop {
                    if matches!(self.peek(), Tok::Punct('[')) {
                        let idx = self.parse_index()?;
                        base = Expr::Index(Box::new(base), idx);
                    } else if matches!(self.peek(), Tok::Punct('.')) && !self.is_method_call() {
                        let path = self.parse_path_tail()?;
                        base = Expr::Field(Box::new(base), path);
                    } else {
                        break;
                    }
                }
                Ok(base)
            }
            t => Err(self.err_at(
                &loc,
                format!(
                    "expected an expression in default value, got {}",
                    tok_desc(&t)
                ),
            )),
        }
    }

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
        let mut defaults: Vec<Option<crate::ast::Expr>> = Vec::new();
        let mut param_types = Vec::new();
        let mut sig_param_types = Vec::new();
        if !matches!(self.peek(), Tok::Punct(')')) {
            loop {
                let pname = self.ident()?;
                self.eat_punct(':')?;
                let (typ, kind, sort) = self.parse_type_as_kind_sort()?;
                let default = if matches!(self.peek(), Tok::Punct('=')) {
                    self.next();
                    Some(self.parse_expr()?)
                } else {
                    None
                };
                if default.is_none() && defaults.iter().any(|d| d.is_some()) {
                    return Err(self.err(format!(
                        "fn {name}: required parameter '{pname}' cannot follow a parameter with a default value"
                    )));
                }
                params.push((pname.clone(), kind, sort));
                defaults.push(default);
                param_types.push((Some(pname.clone()), typ.clone()));
                sig_param_types.push(typ);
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
                Some(self.parse_type_as_kind_sort()?)
            }
        } else {
            None
        };
        let ret_type = ret.as_ref().map(|(t, _, _)| t.clone());
        let body = self.parse_block_ops()?;
        let sig = FnSig {
            params,
            param_types: sig_param_types,
            defaults,
            ret: ret.as_ref().map(|(_, k, s)| (*k, *s)),
            ret_type,
        };
        Ok(FnDecl {
            name: name.clone(),
            sig_type: FnSigType {
                name: Some(name),
                params: param_types,
                ret: ret.map(|(t, _, _)| Box::new(t)),
            },
            sig,
            body,
        })
    }

    /// Parse a type expression: `arm ('|' arm)*` (union types).
    fn parse_type(&mut self) -> PResult<Type> {
        let mut arms = vec![self.parse_type_arm()?];
        while matches!(self.peek(), Tok::Punct('|')) {
            self.next();
            arms.push(self.parse_type_arm()?);
        }
        let t = if arms.len() == 1 {
            arms.pop().unwrap()
        } else {
            Type::Union(arms)
        };
        // Goose-style postfix: T[>..] (grow-only) / T[>..<] (grow-shrink)
        if matches!(self.peek(), Tok::Punct('['))
            && matches!(self.toks.get(self.pos + 1), Some(Tok::Punct('>')))
        {
            self.next(); // '['
            self.next(); // '>'
            self.eat_punct('.')?;
            self.eat_punct('.')?;
            let shrink = if matches!(self.peek(), Tok::Punct('<')) {
                self.next();
                true
            } else {
                false
            };
            self.eat_punct(']')?;
            Ok(Type::Grow(Box::new(t), shrink))
        } else {
            Ok(t)
        }
    }

    fn parse_type_arm(&mut self) -> PResult<Type> {
        let loc = self.loc();
        match self.next() {
            Tok::Label(t) => Ok(Type::Handle(VarKind::Own, Some(t))),
            Tok::Sym(_) => Ok(Type::Prim(Sort::Sym)), // 'sym in map['sym, V]
            Tok::Punct('[') => {
                let elem = self.parse_type()?;
                self.eat_punct(';')?;
                let n = self.int()?;
                if n < 0 {
                    return Err(self.err_at(&loc, "array length must be non-negative"));
                }
                // v0.2.6: maximum array length to prevent memory exhaustion
                const MAX_ARRAY_LEN: i64 = 1_000_000;
                if n > MAX_ARRAY_LEN {
                    return Err(self.err_at(
                        &loc,
                        format!(
                            "array length {} exceeds maximum of {} — use a grow array T[>..] instead",
                            n, MAX_ARRAY_LEN
                        ),
                    ));
                }
                self.eat_punct(']')?;
                Ok(Type::Array(Box::new(elem), n as usize))
            }
            Tok::Kw("own") => Ok(Type::Handle(VarKind::Own, None)),
            Tok::Kw("ref") => Ok(Type::Handle(VarKind::Ref, None)),
            Tok::Kw("const") => Ok(Type::Prim(Sort::Top)),
            Tok::Kw("fn") => self.parse_fn_sig_type(loc),
            Tok::Ident(s) if s == "map" && matches!(self.peek(), Tok::Punct('[')) => {
                self.next(); // '['
                let key = self.parse_type()?;
                if !matches!(key, Type::Prim(Sort::Sym | Sort::Str)) {
                    return Err(self.err(
                        "map key must be 'sym or string — e.g. map['sym, int] or map[string, int]",
                    ));
                }
                self.eat_punct(',')?;
                let val = self.parse_type()?;
                self.eat_punct(']')?;
                Ok(Type::Map(Box::new(key), Box::new(val)))
            }
            Tok::Ident(s) => match s.as_str() {
                "int" => Ok(Type::Prim(Sort::Int)),
                "float" => Ok(Type::Prim(Sort::Float)),
                "string" | "str" => Ok(Type::Prim(Sort::Str)),
                "bool" => Ok(Type::Prim(Sort::Bool)),
                "sym" => Ok(Type::Prim(Sort::Sym)),
                "label" => Ok(Type::Prim(Sort::Label)),
                "unit" => Err(self.err_at(
                    &loc,
                    "unit is only allowed as a function return type (`-> unit`)",
                )),
                other => Ok(Type::Named(other.to_string())),
            },
            t => Err(self.err_at(&loc, format!("expected a type, got {}", tok_desc(&t)))),
        }
    }

    /// Parse `fn(T, …) -> T` (structural) or `fn name(p: T, …) -> T` (nominal).
    /// Bare `fn` in type position is a hard error.
    fn parse_fn_sig_type(&mut self, loc: String) -> PResult<Type> {
        let name = if matches!(self.peek(), Tok::Ident(_)) {
            Some(self.ident()?)
        } else {
            None
        };
        if !matches!(self.peek(), Tok::Punct('(')) {
            return Err(self.err_at(
                &loc,
                "bare `fn` is no longer a type — write `fn name(p: T, …) -> T` (named signature) or `fn(T, …) -> T` (structural)",
            ));
        }
        self.next(); // '('
        let mut params = Vec::new();
        if !matches!(self.peek(), Tok::Punct(')')) {
            loop {
                let pname = if matches!(self.peek(), Tok::Ident(_))
                    && matches!(self.toks.get(self.pos + 1), Some(Tok::Punct(':')))
                {
                    let n = self.ident()?;
                    self.next(); // ':'
                    Some(n)
                } else {
                    None
                };
                let t = self.parse_type()?;
                params.push((pname, t));
                if matches!(self.peek(), Tok::Punct(',')) {
                    self.next();
                } else {
                    break;
                }
            }
        }
        self.eat_punct(')')?;
        let ret = if matches!(self.peek(), Tok::Punct('-')) {
            self.next();
            self.eat_punct('>')?;
            if matches!(self.peek(), Tok::Ident(s) if s == "unit") {
                self.next();
                None
            } else {
                Some(Box::new(self.parse_type()?))
            }
        } else {
            None
        };
        Ok(Type::Fn(FnSigType { name, params, ret }))
    }

    fn parse_type_as_kind_sort(&mut self) -> PResult<(Type, VarKind, Option<Sort>)> {
        let t = self.parse_type()?;
        let (kind, sort) = t.kind_and_sort().map_err(|e| self.err(e))?;
        Ok((t, kind, sort))
    }

    fn parse_index(&mut self) -> PResult<Index> {
        self.eat_punct('[')?;
        let idx = match self.peek().clone() {
            Tok::Int(i) => {
                self.next();
                Index::Lit(i)
            }
            Tok::Sym(s) => {
                self.next();
                Index::Sym(s)
            }
            Tok::Str(s) => {
                self.next();
                Index::Str(s)
            }
            _ => Index::Var(self.ident()?),
        };
        self.eat_punct(']')?;
        Ok(idx)
    }

    fn parse_arg(&mut self) -> PResult<Arg> {
        if matches!(self.peek(), Tok::Kw("call")) {
            return Ok(Arg::Expr(Box::new(self.parse_expr()?)));
        }
        if matches!(self.peek(), Tok::Ident(_))
            && matches!(self.toks.get(self.pos + 1), Some(Tok::Punct('=')))
        {
            let name = self.ident()?;
            self.next(); // '='
            let value = self.parse_arg()?;
            return Ok(Arg::Named(name, Box::new(value)));
        }
        Ok(match self.peek().clone() {
            Tok::Int(_)
            | Tok::Float(_)
            | Tok::Str(_)
            | Tok::Bool(_)
            | Tok::Sym(_)
            | Tok::Label(_)
            | Tok::Kw("fn")
            | Tok::Kw("builtin")
            | Tok::Kw("null") => Arg::Lit(self.parse_value()?),
            _ => Arg::Var(self.ident()?),
        })
    }

    /// Shared `call` parser: `call(f, args)`, `call f(args)`, `call *x(args)`.
    /// §9.9: the direct target may also be a built-in name
    /// (`call(alloc, T)` / `call drop(x)`), parsed via `builtin`.
    fn parse_call_tail(&mut self) -> PResult<(bool, String, Vec<Arg>)> {
        let indirect = if matches!(self.peek(), Tok::Punct('*')) {
            self.next();
            true
        } else {
            false
        };
        // §9.9: `call builtin name(args)` / `call(builtin name, args)` —
        // the built-in as a direct target. The name after `builtin` may be
        // any identifier (validated against the registry below).
        if !indirect && matches!(self.peek(), Tok::Kw("builtin")) {
            self.next();
            let name = match self.next() {
                Tok::Ident(s) => s,
                Tok::Kw(k) => k.to_string(), // built-in names that are keywords
                t => {
                    let loc = self.loc();
                    return Err(self.err_at(
                        &loc,
                        format!(
                            "expected a builtin name after 'builtin', got {}",
                            tok_desc(&t)
                        ),
                    ));
                }
            };
            if crate::builtins::Builtin::lookup(&name).is_none() {
                let known: Vec<&str> = crate::builtins::Builtin::ALL
                    .iter()
                    .map(|b| b.name())
                    .collect();
                return Err(self.err(format!(
                    "unknown builtin '{name}' — known builtins: {}",
                    known.join(", ")
                )));
            }
            let mut args = Vec::new();
            // `call builtin name(args)` or `call(builtin name, args)`
            if matches!(self.peek(), Tok::Punct('(')) {
                self.next();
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
                self.eat_punct(')')?;
            } else if matches!(self.peek(), Tok::Punct(',')) {
                // name was inside the call parens: `call(builtin name, args…)`
                self.next();
                loop {
                    args.push(self.parse_arg()?);
                    if matches!(self.peek(), Tok::Punct(',')) {
                        self.next();
                    } else {
                        break;
                    }
                }
                self.eat_punct(')')?;
            }
            return Ok((false, format!("builtin:{name}"), args));
        }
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

    /// Field/element sort: any `Type` convertible to a `FieldSort`
    /// (including unions, fn-signature types, nested arrays).
    fn parse_field_sort(&mut self) -> PResult<FieldSort> {
        let t = self.parse_type()?;
        t.to_field_sort().map_err(|e| self.err(e))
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
            let (block, index_sig) = self.parse_field_block()?;
            if matches!(self.peek(), Tok::Punct('|')) {
                if index_sig.is_some() {
                    return Err(self.err(
                        "index signature is only allowed on product types, not ADT variants",
                    ));
                }
                // ADT: `first` was the first constructor
                let mut variants = vec![(first, block)];
                while matches!(self.peek(), Tok::Punct('|')) {
                    self.next();
                    let vname = self.ident()?;
                    let (fields, idx) = if matches!(self.peek(), Tok::Punct('{')) {
                        self.parse_field_block()?
                    } else {
                        (Vec::new(), None)
                    };
                    if idx.is_some() {
                        return Err(self.err(
                            "index signature is only allowed on product types, not ADT variants",
                        ));
                    }
                    variants.push((vname, fields));
                }
                return Ok(TypeDecl {
                    name,
                    extends: None,
                    fields: Vec::new(),
                    index_sig: None,
                    variants: Some(variants),
                });
            }
            // product extending `first`
            return Ok(TypeDecl {
                name,
                extends: Some(first),
                fields: block,
                index_sig,
                variants: None,
            });
        }
        let (fields, index_sig) = self.parse_field_block()?;
        Ok(TypeDecl {
            name,
            extends: None,
            fields,
            index_sig,
            variants: None,
        })
    }

    /// `{ field: sort, …, [key: 'sym]: V }` — a field block (product type or
    /// ADT variant payload), optionally with an index signature.
    #[allow(clippy::type_complexity)]
    fn parse_field_block(&mut self) -> PResult<(Vec<(String, FieldSort)>, Option<IndexSig>)> {
        self.eat_punct('{')?;
        let mut fields = Vec::new();
        let mut index_sig = None;
        loop {
            if matches!(self.peek(), Tok::Punct('}')) {
                break;
            }
            // `[key: 'sym]: V` or `[key: string]: V`
            if matches!(self.peek(), Tok::Punct('[')) && index_sig.is_none() {
                self.next(); // '['
                let key_name = self.ident()?;
                self.eat_punct(':')?;
                let key_loc = self.loc();
                let key_sort = match self.next() {
                    Tok::Sym(s) if s == "sym" => FieldSort::Sym,
                    Tok::Ident(s) if s == "string" || s == "str" => FieldSort::Str,
                    t => {
                        return Err(self.err_at(
                            &key_loc,
                            format!(
                                "index signature key must be 'sym or string, got {}",
                                tok_desc(&t)
                            ),
                        ));
                    }
                };
                self.eat_punct(']')?;
                self.eat_punct(':')?;
                let value_sort = self.parse_field_sort()?;
                index_sig = Some(IndexSig {
                    key_name,
                    key_sort,
                    value_sort,
                });
            } else if matches!(self.peek(), Tok::Punct('[')) {
                return Err(self.err("a type declares at most one index signature"));
            } else {
                let fname = self.ident()?;
                self.eat_punct(':')?;
                let sort = self.parse_field_sort()?;
                fields.push((fname, sort));
            }
            if matches!(self.peek(), Tok::Punct(',')) {
                self.next();
            } else {
                break;
            }
        }
        self.eat_punct('}')?;
        Ok((fields, index_sig))
    }

    /// `[constraints]` or legacy `[inv: constraints]` — at this position the
    /// bracket can only be an invariant declaration, so `inv:` is redundant.
    fn parse_inv_bracket(&mut self) -> PResult<Vec<InvConstraint>> {
        self.eat_punct('[')?;
        // Backward compat: accept the old `inv:` prefix when followed by a
        // constraint list `v:kind, …` (and not by a constraint on a var whose
        // name happens to be `inv`, e.g. `[inv:const]`).
        let has_prefix = matches!(self.peek(), Tok::Kw("inv"))
            && matches!(self.toks.get(self.pos + 1), Some(Tok::Punct(':')))
            && matches!(self.toks.get(self.pos + 2), Some(Tok::Ident(_)))
            && matches!(self.toks.get(self.pos + 3), Some(Tok::Punct(':')));
        if has_prefix {
            self.next(); // inv
            self.next(); // :
        }
        let c = self.parse_inv_list()?;
        self.eat_punct(']')?;
        Ok(c)
    }

    /// A rule inside a state body: `rule name [constraints] { [when (cond) =>] ops }`.
    /// Its state label is the enclosing state; there is no `at()` in the guard.
    fn parse_rule(&mut self, state: &str) -> PResult<Rule> {
        self.eat_kw("rule")?;
        let name_loc = self.loc();
        let name = self.ident()?;
        // v0.2.2: `start` is a *rule* name living in the state of the same
        // name — `state 'start { rule start { … } }` — so the entry point is
        // unambiguous (the runner begins at label 'start).
        if name == "start" && state != "start" {
            return Err(self.err_at(
                &name_loc,
                format!(
                    "rule 'start' must live in state 'start, not '{state}' — \
                     write `state 'start {{ rule start {{ … }} }}`"
                ),
            ));
        }
        let inv = if matches!(self.peek(), Tok::Punct('[')) {
            Some(self.parse_inv_bracket()?)
        } else {
            None
        };
        self.eat_punct('{')?;
        let guard = if matches!(self.peek(), Tok::Kw("when")) {
            self.next();
            let cond = self.parse_cond()?;
            self.eat_punct('>')?; // => is lexed as one Punct('>')
            Guard::And(Box::new(Guard::At(state.to_string())), Box::new(cond))
        } else {
            Guard::At(state.to_string())
        };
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
                Tok::Int(n) => out.push(InvConstraint::Grade(v, Grade::Num(n as u32))),
                Tok::Ident(s) if s == "w" || s == "omega" => {
                    out.push(InvConstraint::Grade(v, Grade::Shared))
                }
                t => {
                    return Err(self.err_at(
                        &loc,
                        format!(
                            "bad inv constraint for '{v}': expected own | ref | const | label | null | notnull | <n> (numeric grade) | 1 | w, got {}",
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

    fn parse_value(&mut self) -> PResult<Value> {
        let loc = self.loc();
        match self.next() {
            Tok::Int(i) => Ok(Value::Int(i)),
            Tok::Float(f) => Ok(Value::Float(f)),
            Tok::Str(s) => Ok(Value::Str(s)),
            Tok::Bool(b) => Ok(Value::Bool(b)),
            Tok::Sym(s) => Ok(Value::Sym(s)),
            Tok::Label(l) => Ok(Value::Label(l)),
            // §9.9: `null` as a call argument (e.g. array_write(…, null))
            Tok::Kw("null") => Ok(Value::Null),
            // `fn name` as a value literal → first-class function
            Tok::Kw("fn") => {
                let n = self.ident()?;
                Ok(Value::Fn(n))
            }
            // §9.9: `builtin name` as a value literal → first-class built-in
            Tok::Kw("builtin") => {
                // the built-in name may itself be a keyword (alloc, drop, …)
                let n = match self.next() {
                    Tok::Ident(s) => s,
                    Tok::Kw(k) => k.to_string(),
                    t => {
                        return Err(self.err_at(
                            &loc,
                            format!("expected a builtin name after 'builtin', got {}", tok_desc(&t)),
                        ));
                    }
                };
                if crate::builtins::Builtin::lookup(&n).is_none() {
                    let known: Vec<&str> = crate::builtins::Builtin::ALL.iter().map(|b| b.name()).collect();
                    return Err(self.err_at(
                        &loc,
                        format!(
                            "unknown builtin '{n}' — known builtins: {}",
                            known.join(", ")
                        ),
                    ));
                }
                Ok(Value::Builtin(n))
            }
            t => Err(self.err_at(
                &loc,
                format!(
                    "expected a value literal (int, float, string, bool, 'sym, @label, fn name or builtin name), got {}",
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
            let op = self.parse_op()?;
            ops.append(&mut self.pending);
            ops.push(op);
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
        loop {
            if matches!(self.peek(), Tok::Punct('&')) {
                self.next();
                let a = self.parse_cond_atom()?;
                g = Guard::And(Box::new(g), Box::new(a));
            } else {
                break;
            }
        }
        Ok(g)
    }

    /// Parse `link(x, y)` or `link(x, y, depth)` where depth is an int
    /// literal or int var. Default depth is 1 (direct @T field edge);
    /// depth <= 0 means unbounded reachability.
    fn parse_link_guard(&mut self) -> PResult<Guard> {
        self.next(); // 'link'
        self.eat_punct('(')?;
        let x = self.ident()?;
        self.eat_punct(',')?;
        let y = self.ident()?;
        let depth = if matches!(self.peek(), Tok::Punct(',')) {
            self.next();
            let loc = self.loc();
            let d = match self.next() {
                Tok::Int(n) => crate::ast::LinkDepth::Lit(n),
                Tok::Ident(v) => crate::ast::LinkDepth::Var(v),
                t => {
                    return Err(self.err_at(
                        &loc,
                        format!(
                            "link depth must be an int literal or int var, got {}",
                            tok_desc(&t)
                        ),
                    ));
                }
            };
            Some(d)
        } else {
            None
        };
        self.eat_punct(')')?;
        Ok(Guard::Link(x, y, depth))
    }

    fn parse_cond_atom(&mut self) -> PResult<Guard> {
        // `link(x, y[, depth])` — checked before '!' so `!link(x, y)` negates it.
        if matches!(self.peek(), Tok::Ident(s) if s == "link")
            && matches!(self.toks.get(self.pos + 1), Some(Tok::Punct('(')))
        {
            return self.parse_link_guard();
        }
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
        // `!(cond)` — negation after an opening paren (e.g. `when (!(link(a, b)))`).
        if matches!(self.peek(), Tok::Punct('!')) {
            self.next();
            let inner = self.parse_cond_atom()?;
            if had_paren {
                self.eat_punct(')')?;
            }
            return Ok(Guard::Not(Box::new(inner)));
        }
        if matches!(self.peek(), Tok::Ident(s) if s == "link")
            && matches!(self.toks.get(self.pos + 1), Some(Tok::Punct('(')))
        {
            let g = self.parse_link_guard()?;
            if had_paren {
                self.eat_punct(')')?;
            }
            return Ok(g);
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
                    _ => {
                        let e = self.parse_expr()?;
                        match e {
                            crate::ast::Expr::Lit(val) => Guard::Eq(head, val),
                            other => Guard::EqExpr(head, Box::new(other)),
                        }
                    },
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
                    _ => {
                        let e = self.parse_expr()?;
                        match e {
                            crate::ast::Expr::Lit(val) => Guard::Ne(head, val),
                            other => Guard::NeExpr(head, Box::new(other)),
                        }
                    },
                },
                Tok::Punct(op @ ('<' | '>' | 'L' | 'G')) => {
                    let cmp = match op {
                        '<' => CmpOp::Lt,
                        'L' => CmpOp::Le,
                        '>' => CmpOp::Gt,
                        'G' => CmpOp::Ge,
                        _ => unreachable!(),
                    };
                    {
                        let e = self.parse_expr()?;
                        match e {
                            crate::ast::Expr::Lit(val) if val.as_num().is_some() => {
                                Guard::Cmp(head, cmp, val)
                            }
                            crate::ast::Expr::Var(rhs) => Guard::CmpVar(head, cmp, rhs),
                            other => Guard::CmpExpr(head, cmp, Box::new(other)),
                        }
                    }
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
            let op = self.parse_op()?;
            ops.append(&mut self.pending);
            ops.push(op);
            if matches!(self.peek(), Tok::Punct(';')) {
                self.next();
            }
        }
        self.eat_punct('}')?;
        Ok(ops)
    }

    /// Is the upcoming token sequence `.method(` (a member-style builtin call)?
    fn is_method_call(&self) -> bool {
        matches!(self.peek(), Tok::Punct('.'))
            && matches!(
                self.toks.get(self.pos + 1),
                Some(Tok::Ident(_) | Tok::Kw("drop") | Tok::Kw("len"))
            )
            && matches!(self.toks.get(self.pos + 2), Some(Tok::Punct('(')))
    }

    /// Lower `recv.method(args)` (with optional `dst =`) into the corresponding
    /// historical op via the builtin registry. Every builtin is callable as a
    /// member on its main argument, e.g. `a.push(v)`, `a.pop()`, `m.has(k)`,
    /// `a.filter(f)`, `h.drop()`, `n = a.len()`.
    fn parse_method_call(&mut self, recv: String, dst: Option<String>) -> PResult<Op> {
        self.eat_punct('.')?;
        let loc = self.loc();
        let method = match self.next() {
            Tok::Ident(m) => m,
            Tok::Kw("drop") => "drop".to_string(),
            Tok::Kw("len") => "len".to_string(),
            t => {
                return Err(self.err_at(
                    &loc,
                    format!("expected a method name after '.', got {}", tok_desc(&t)),
                ));
            }
        };
        self.eat_punct('(')?;
        let mut args = Vec::new();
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
        self.eat_punct(')')?;
        let mut all = vec![Arg::Var(recv.clone())];
        all.extend(args);
        // `x.add(n)` / `x.add(y)` — add to a numeric var directly
        if method == "add" && dst.is_none() && all.len() == 2 {
            let rest = all.remove(1);
            return Ok(match rest {
                Arg::Lit(v) => Op::Add {
                    dst: recv,
                    rhs: Arg::Lit(v),
                },
                Arg::Var(src) => Op::Add {
                    dst: recv,
                    rhs: Arg::Var(src),
                },
                _ => {
                    return Err(
                        self.err_at(&loc, "add argument must be a number or var".to_string())
                    );
                }
            });
        }
        // Short member-style aliases for map operations: `m.has(k)` etc.
        let b = match method.as_str() {
            "has" => Some(crate::builtins::Builtin::MapHas),
            "remove" => Some(crate::builtins::Builtin::MapRemove),
            "filter" => Some(crate::builtins::Builtin::ArrayFilter),
            "find" => Some(crate::builtins::Builtin::ArrayFind),
            "sort" => Some(crate::builtins::Builtin::ArraySort),
            "count" => Some(crate::builtins::Builtin::ArrayCount),
            "len" => Some(crate::builtins::Builtin::Len),
            _ => crate::builtins::Builtin::lookup(&method),
        };
        let Some(b) = b else {
            return Err(self.err_at(
                &loc,
                format!(
                    "unknown builtin method '{method}' — known methods: {}",
                    crate::builtins::Builtin::ALL
                        .iter()
                        .map(|b| b.name())
                        .collect::<Vec<_>>()
                        .join(", ")
                ),
            ));
        };
        if matches!(b, crate::builtins::Builtin::Alloc) {
            return Err(self.err_at(
                &loc,
                "alloc is not a method — write `alloc(x, T)`".to_string(),
            ));
        }
        Ok(crate::sugar::builtin_call_op(b, &mut all, dst))
    }

    /// Parse an expression and lower it into a literal or variable argument.
    fn parse_value_expr(&mut self) -> PResult<Arg> {
        let e = self.parse_expr()?;
        self.emit_expr(e)
    }

    /// Lower an expression into a literal or variable argument using the
    /// shared `sugar::flatten_expr` pass (pre-ops go into `self.pending`).
    fn emit_expr(&mut self, e: crate::ast::Expr) -> PResult<Arg> {
        let mut ctr = self.pending.len() as u32;
        Ok(crate::sugar::flatten_expr(
            e,
            &mut self.pending,
            &mut || {
                ctr += 1;
                format!("__expr{}", ctr)
            },
        ))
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
                    Some(self.parse_inv_bracket()?)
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
                if matches!(self.peek(), Tok::Punct('(')) {
                    self.next();
                    let l = self.label_name()?;
                    // `goto('state, x, y)` — entry interface of the target state.
                    // Args must be plain variables (literals rejected), or the
                    // single `*` meaning "pass the whole current scope" (§9.7).
                    let mut args = Vec::new();
                    if matches!(self.peek(), Tok::Punct(',')) {
                        self.next();
                        loop {
                            let loc = self.loc();
                            match self.next() {
                                Tok::Ident(s) => args.push(Arg::Var(s)),
                                Tok::Punct('*') => {
                                    if !args.is_empty() || matches!(self.peek(), Tok::Punct(',')) {
                                        return Err(self.err_at(
                                            &loc,
                                            "goto('state, *) must stand alone — * already passes the whole scope, cannot mix with named vars",
                                        ));
                                    }
                                    args.push(Arg::All);
                                }
                                Tok::AtCtx => {
                                    if !args.is_empty() || matches!(self.peek(), Tok::Punct(',')) {
                                        return Err(self.err_at(
                                            &loc,
                                            "goto('state, @) must stand alone — @ already forwards the same entry interface, cannot mix with named vars",
                                        ));
                                    }
                                    args.push(Arg::SameAsEntry);
                                }
                                t => {
                                    return Err(self.err_at(
                                        &loc,
                                        format!(
                                            "goto arguments must be variables (or * for the whole scope), got {} — write goto('state, x, y) or goto('state, *)",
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
                    }
                    self.eat_punct(')')?;
                    Ok(Op::Goto(l, args))
                } else {
                    let l = self.label_name()?;
                    Ok(Op::Goto(l, Vec::new()))
                }
            }
            Tok::Kw("var") => {
                // §9.10: `var x: T` — declaration-only variable. `T` is a full
                // type expression (union types, fn-signature types, etc.).
                self.next();
                let v = self.ident()?;
                self.eat_punct(':')?;
                let (typ, kind, _) = self.parse_type_as_kind_sort()?;
                Ok(Op::Declare(v, kind, Some(typ)))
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
                } else if let Some(bname) = name.strip_prefix("builtin:") {
                    // §9.9: direct built-in call — lower immediately to the
                    // historical op (the desugarer would do the same).
                    let b = crate::builtins::Builtin::lookup(bname)
                        .expect("parser validated the builtin name");
                    let mut args = args;
                    Ok(crate::sugar::builtin_call_op(b, &mut args, None))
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
                    Tok::Ident(s)
                        if matches!(self.toks.get(self.pos + 1), Some(Tok::Punct('.')))
                            && !matches!(self.toks.get(self.pos + 2), Some(Tok::Punct('('))) =>
                    {
                        // Potential field access — parse the path, then check
                        // if it's the complete expression or part of a larger one.
                        let start = self.pos;
                        self.next(); // consume ident
                        let f = self.parse_path_tail()?;
                        if matches!(self.peek(), Tok::Punct(';') | Tok::Punct('}') | Tok::Eof) {
                            Some(RetVal::Field(s, f))
                        } else {
                            // More expression follows — rewind and parse generally
                            self.pos = start;
                            match self.parse_value_expr()? {
                                Arg::Lit(val) => Some(RetVal::Lit(val)),
                                Arg::Var(tmp) => Some(RetVal::Var(tmp)),
                                _ => unreachable!(),
                            }
                        }
                    }
                    _ => match self.parse_value_expr()? {
                        Arg::Lit(val) => Some(RetVal::Lit(val)),
                        Arg::Var(tmp) => Some(RetVal::Var(tmp)),
                        _ => unreachable!(),
                    },
                };
                Ok(Op::Ret(rv))
            }
            Tok::Kw("alloc") => {
                self.next();
                self.eat_punct('(')?;
                let v = self.ident()?;
                self.eat_punct(',')?;
                if matches!(self.peek(), Tok::Punct('['))
                    || (matches!(self.peek(), Tok::Ident(s) if s == "map")
                        && matches!(self.toks.get(self.pos + 1), Some(Tok::Punct('['))))
                    || (matches!(self.peek(), Tok::Ident(_))
                        && matches!(self.toks.get(self.pos + 1), Some(Tok::Punct('[')))
                        && matches!(self.toks.get(self.pos + 2), Some(Tok::Punct('>'))))
                {
                    let typ = self.parse_type()?;
                    self.eat_punct(')')?;
                    return Ok(match typ {
                        Type::Map(k, val) => Op::AllocMap(
                            v,
                            k.to_field_sort().map_err(|e| self.err(e))?,
                            val.to_field_sort().map_err(|e| self.err(e))?,
                        ),
                        Type::Grow(..) => {
                            Op::AllocGrow(v, typ.to_field_sort().map_err(|e| self.err(e))?)
                        }
                        other => Op::AllocArray(v, other.to_field_sort().map_err(|e| self.err(e))?),
                    });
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
                // member-style builtin call: a.push(v), h.drop(), ...
                if self.is_method_call() {
                    return self.parse_method_call(dst, None);
                }
                // Goose-style length property: `n = a.len` handled in the '=' arm;
                // here a bare `a.len` is not a statement.
                // array write: dst[i] = value | srcvar | null
                if matches!(self.peek(), Tok::Punct('[')) {
                    let idx = self.parse_index()?;
                    self.eat_punct('=')?;
                    return match self.parse_value_expr()? {
                        Arg::Lit(Value::Null) => Ok(Op::ArrayWriteNull { arr: dst, idx }),
                        src => Ok(Op::ArrayWrite { arr: dst, idx, src }),
                    };
                }
                // field write: dst.field = value | dst.field = srcvar | dst.field = null
                if matches!(self.peek(), Tok::Punct('.')) {
                    let f = self.parse_path_tail()?;
                    self.eat_punct('=')?;
                    return match self.parse_value_expr()? {
                        Arg::Lit(Value::Null) => Ok(Op::WriteNull(dst, f)),
                        src => Ok(Op::Write {
                            obj: dst,
                            path: f,
                            src,
                        }),
                    };
                }
                match self.next() {
                    Tok::Punct('=') => {
                        // dst = src.field  |  dst = move src[|.path]  |  dst = literal
                        let loc = self.loc();
                        match self.peek().clone() {
                            Tok::Ident(recv) => {
                                let start = self.pos;
                                self.next();
                                if self.is_method_call() {
                                    return self.parse_method_call(recv, Some(dst));
                                }
                                if matches!(self.peek(), Tok::Punct('.'))
                                    && matches!(self.toks.get(self.pos + 1), Some(Tok::Kw("len")))
                                    && !matches!(self.toks.get(self.pos + 2), Some(Tok::Punct('(')))
                                {
                                    self.next(); // '.'
                                    self.next(); // 'len'
                                    return Ok(Op::ArrayLen { dst, arr: recv });
                                }
                                if matches!(self.peek(), Tok::Punct('[')) {
                                    let idx = self.parse_index()?;
                                    // v0.2.6: if a '.' follows the index
                                    // (e.g. a[0].field), rewind and parse
                                    // the full expression instead.
                                    if matches!(self.peek(), Tok::Punct('.')) {
                                        self.pos = start;
                                        let arg = self.parse_value_expr()?;
                                        return Ok(Op::Assign { dst, src: arg });
                                    }
                                    return Ok(Op::ArrayRead { dst, arr: recv, idx });
                                }
                                // If the identifier is part of a larger expression
                                // (e.g. `x = h.val + 1`), rewind and parse it as one.
                                if !matches!(
                                    self.peek(),
                                    Tok::Punct(';') | Tok::Punct('}') | Tok::Eof | Tok::Punct(',')
                                ) {
                                    self.pos = start;
                                    let arg = self.parse_value_expr()?;
                                    return Ok(Op::Assign { dst, src: arg });
                                }
                                if matches!(self.peek(), Tok::Punct('.')) {
                                    let f = self.parse_path_tail()?;
                                    return Ok(Op::Read(dst, recv, f));
                                }
                                // plain `dst = src` is a VALUE copy, not an
                                // ownership move — `move` is only for own handles.
                                Ok(Op::Assign { dst, src: Arg::Var(recv) })
                            }
                            Tok::Kw("call") => {
                                self.next();
                                let (indirect, name, args) = self.parse_call_tail()?;
                                if indirect {
                                    Ok(Op::CallVar {
                                        var: name,
                                        args,
                                        dst: Some(dst),
                                    })
                                } else if let Some(bname) = name.strip_prefix("builtin:") {
                                    // §9.9: `dst = call(builtin name, …)` —
                                    // lower to the historical op with dst.
                                    let b = crate::builtins::Builtin::lookup(bname)
                                        .expect("parser validated the builtin name");
                                    let mut args = args;
                                    let op = crate::sugar::builtin_call_op(
                                        b,
                                        &mut args,
                                        Some(dst.clone()),
                                    );
                                    // builtins that don't produce a value keep
                                    // dst unused; emulate `dst = unit` by
                                    // ignoring (the checker rejects dst on
                                    // unit-returning builtins).
                                    Ok(op)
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
                            Tok::Int(_)
                            | Tok::Float(_)
                            | Tok::Str(_)
                            | Tok::Bool(_)
                            | Tok::Sym(_)
                            | Tok::Label(_)
                            | Tok::Kw("fn")
                            | Tok::Kw("builtin")
                            | Tok::Punct('(')
                            | Tok::Punct('-')
                            | Tok::Punct('!') => {
                                let src = self.parse_value_expr()?;
                                Ok(Op::Assign { dst, src })
                            }
                            Tok::Kw("len") => {
                                self.next();
                                self.eat_punct('(')?;
                                let arr = self.ident()?;
                                self.eat_punct(')')?;
                                Ok(Op::ArrayLen { dst, arr })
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
                            Tok::Ident(src)
                                if matches!(self.toks.get(self.pos + 1), Some(Tok::Punct('.')))
                                    && !self.is_method_call() =>
                            {
                                self.next();
                                let f = self.parse_path_tail()?;
                                Ok(Op::AddFieldConstOp(dst, src, f))
                            }
                            Tok::Int(_)
                            | Tok::Float(_)
                            | Tok::Ident(_)
                            | Tok::Kw("call")
                            | Tok::Punct('(')
                            | Tok::Punct('-')
                            | Tok::Punct('!') => {
                                let rhs = self.parse_value_expr()?;
                                Ok(Op::Add { dst, rhs })
                            }
                            t => Err(self.err_at(
                                &loc,
                                format!(
                                    "bad right-hand side for '{dst} +=': expected an expression, got {}",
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
        let p = parse(
            r#"state 'start {
  rule start {
    when (x == 1) && (s == "hi") =>
    goto(end)
  }

}
"#,
        )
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

        let err =
            parse("state 'start {\n  rule start {\n    when (x = 1) =>\n    goto(end)\n  }\n\n}\n")
                .unwrap_err();
        assert!(err.contains("equality in a condition is '=='"), "{err}");
    }

    #[test]
    fn field_paths_and_conditions_require_double_equals() {
        let p = parse(
            "state 'start {\n  rule start {\n    when (h.next == null) =>\n    r = &h; if (r != null) { goto(end) }\n  }\n\n}\n",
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
            "state 'start {\n  rule start {\n    when (h.next = null) =>\n    goto(end)\n  }\n\n}\n",
            "state 'start {\n  rule start {\n    if (x = 1) { goto(end) }\n  }\n\n}\n",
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
            "type Shape = Circle { r: int }\n| Point\n\nstate 'start {\n  rule start {\n    alloc(c, Circle); match c { Circle { c.r = 1 } | Point { } } goto(end)\n  }\n\n}\n",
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
            "type B = { v: int }\ntype D = B { extra: string }\n\nstate 'start {\n  rule start {\n    goto(end)\n  }\n\n}\n",
        )
        .unwrap();
        assert!(p.types[1].extends.as_deref() == Some("B"));
        assert!(p.types[1].variants.is_none());
    }

    #[test]
    fn arrays_parse_with_int_indices() {
        let p = parse(
            "state 'start {\n  rule start {\n    alloc(a, [int; 4]); a[0] = 1; i = 2; v = a[i]; n = len(a); goto(end)\n  }\n\n}\n",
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
            "fn add(n: int) -> int { n += 1; ret n }\n\nstate 'start {\n  rule start {\n    acc = call(add, 41); cb = fn add; r = call *cb (acc); goto(end)\n  }\n\n}\n",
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
        let err =
            parse("state 'start {\n  rule start {\n    when (x = 1) =>\n    goto(end)\n  }\n\n}\n")
                .unwrap_err();
        assert!(err.starts_with("line 3, col 13:"), "{err}");
    }

    #[test]
    fn rule_sugar_omits_at_when_it_matches_the_rule_name() {
        // bare `when =>` = at(name)
        let p = parse("state 'start {\n  rule start {\n    acc = 1\n  }\n\n}\n").unwrap();
        assert_eq!(p.rules[0].guard, Guard::At("start".into()));
        // `when n == 1 =>` = at(name) && n == 1 (parens optional)
        let p =
            parse("state 'start {\n  rule start {\n    when (n == 1) =>\n    acc = 2\n  }\n\n}\n")
                .unwrap();
        assert_eq!(
            p.rules[0].guard,
            Guard::And(
                Box::new(Guard::At("start".into())),
                Box::new(Guard::Eq("n".into(), Value::Int(1)))
            )
        );
        // field-path atom without parens
        let p = parse(
            "state 'start {\n  rule start {\n    when (h.next == null) =>\n    acc = 1\n  }\n\n}\n",
        )
        .unwrap();
        assert_eq!(
            p.rules[0].guard,
            Guard::And(
                Box::new(Guard::At("start".into())),
                Box::new(Guard::IsNull("h.next".into()))
            )
        );
    }

    #[test]
    fn goto_star_parses_as_all_and_must_stand_alone() {
        // §9.7: `goto('work, *)` → Arg::All
        let p =
            parse("state 'start {\n  rule start {\n    n = 1; goto(work, *)\n  }\n\n}\n").unwrap();
        assert!(matches!(
            p.rules[0].effect.last(),
            Some(Op::Goto(l, args)) if l == "work" && args == &vec![Arg::All]
        ));
        // `*` mixed with a named var is a parse error (either position)
        assert!(
            parse("state 'start {\n  rule start {\n    n = 1; goto(work, *, n)\n  }\n\n}\n")
                .is_err()
        );
        assert!(
            parse("state 'start {\n  rule start {\n    n = 1; goto(work, n, *)\n  }\n\n}\n")
                .is_err()
        );
        // literals are still rejected
        assert!(
            parse("state 'start {\n  rule start {\n    n = 1; goto(work, 1)\n  }\n\n}\n").is_err()
        );
    }

    #[test]
    fn goto_at_parses_as_same_as_entry_and_must_stand_alone() {
        // §9.7: `goto('work, @)` → Arg::SameAsEntry
        let p =
            parse("state 'start {\n  rule start {\n    n = 1; goto(work, @)\n  }\n\n}\n").unwrap();
        assert!(matches!(
            p.rules[0].effect.last(),
            Some(Op::Goto(l, args)) if l == "work" && args == &vec![Arg::SameAsEntry]
        ));
        // `@` mixed with a named var is a parse error (either position)
        assert!(
            parse("state 'start {\n  rule start {\n    n = 1; goto(work, @, n)\n  }\n\n}\n")
                .is_err()
        );
        assert!(
            parse("state 'start {\n  rule start {\n    n = 1; goto(work, n, @)\n  }\n\n}\n")
                .is_err()
        );
        // `@label` values still parse as labels (not SameAsEntry)
        let p = parse("state 'start {\n  rule start {\n    cont = @after; goto *cont\n  }\n\n}\n")
            .unwrap();
        assert!(
            p.rules[0]
                .effect
                .iter()
                .any(|op| matches!(op, Op::Assign { dst, src: Arg::Lit(Value::Label(l)) } if dst == "cont" && l == "after"))
        );
    }

    #[test]
    fn implicit_trailing_goto_end_is_added_by_desugar() {
        let p = crate::sugar::desugar(
            &parse("state 'start {\n  rule start {\n    acc = 1\n  }\n\n}\n").unwrap(),
        );
        assert!(matches!(p.rules[0].effect.last(), Some(Op::Goto(l, _)) if l == "end"));
        // explicit goto is not doubled
        let p = crate::sugar::desugar(
            &parse("state 'start {\n  rule start {\n    acc = 1; goto(done)\n  }\n\n}\n").unwrap(),
        );
        assert_eq!(p.rules[0].effect.len(), 2);
        assert!(matches!(p.rules[0].effect.last(), Some(Op::Goto(l, _)) if l == "done"));
    }

    #[test]
    fn path_decl_parses_chain_use_and_exclusions() {
        let p = parse(
            "path 'gate = 'start -> 'mid => 'fin\n\
             path 'clean = use 'gate !'err\n\
             state 'start { rule start { goto(fin) } }\n\
             state 'mid { rule mid { goto(fin) } }\n\
             state 'fin [on 'clean, on 'gate] { rule fin { goto(end) } }\n",
        )
        .unwrap();
        assert_eq!(p.paths.len(), 2);
        assert_eq!(p.paths[0].name, "gate");
        assert_eq!(p.paths[0].links.len(), 2);
        assert_eq!(p.paths[0].links[0].kind, PathLinkKind::Dominates);
        assert_eq!(p.paths[0].links[1].kind, PathLinkKind::Direct);
        assert_eq!(p.paths[0].links[1].to, "fin");
        assert_eq!(p.paths[1].base.as_deref(), Some("gate"));
        assert_eq!(p.paths[1].excludes, vec!["err".to_string()]);
        assert_eq!(p.path_uses.len(), 2);
        assert_eq!(p.path_uses[0].state, "fin");
        assert_eq!(p.path_uses[0].path, "clean");
    }

    #[test]
    fn path_open_endpoint_parses_empty_target() {
        let p = parse(
            "path 'p = 'start -> 'b =>\n\
             state 'start { rule start { goto(b) } }\n\
             state 'b { rule b { goto(fin) } }\n\
             state 'fin [on 'p] { rule fin { goto(end) } }\n",
        )
        .unwrap();
        let last = p.paths[0].links.last().unwrap();
        assert_eq!(last.kind, PathLinkKind::Direct);
        assert_eq!(last.to, "");
    }

    #[test]
    fn path_rejects_garbage() {
        // no links, no use, no exclusions
        assert!(parse("path 'p =\nstate 'start { rule start { goto(end) } }\n").is_err());
        // link without arrow
        assert!(parse("path 'p = 'a 'b\nstate 'start { rule start { goto(end) } }\n").is_err());
        // unquoted names are rejected
        assert!(parse("path p = 'a -> 'b\nstate 'start { rule start { goto(end) } }\n").is_err());
    }

    #[test]
    fn start_rule_is_required_and_must_live_in_state_start() {
        // no rule named start -> parse error
        let err = parse("state 'work { rule a { goto(end) } }\n").unwrap_err();
        assert!(err.contains("no rule named 'start'"), "{err}");
        // rule start inside another state is rejected
        let err = parse("state 'work { rule start { goto(end) } }\n").unwrap_err();
        assert!(err.contains("must live in state"), "{err}");
        // the canonical form parses
        assert!(parse("state 'start { rule start { goto(end) } }\n").is_ok());
    }

    #[test]
    fn state_header_parses_entry_signature() {
        // §9.9: `state 'mid(n: int, acc: int) { … }` records a FnSig
        let p = parse(
            "state 'start { rule start { n = 1; acc = 0; goto(mid, n, acc) } }\n\nstate 'mid(n: int, acc: own) { rule mid { goto(end) } }\n",
        )
        .unwrap();
        let sig = p.state_sig("mid").expect("state 'mid has a signature");
        assert_eq!(sig.params.len(), 2);
        assert_eq!(sig.params[0].0, "n");
        assert_eq!(sig.params[0].1, VarKind::Const);
        assert_eq!(sig.params[0].2, Some(Sort::Int));
        assert_eq!(sig.params[1].0, "acc");
        assert_eq!(sig.params[1].1, VarKind::Own);
        assert!(p.state_sig("start").is_none());
    }

    #[test]
    fn builtin_value_and_builtin_call_parse() {
        // §9.9: `op = builtin drop` → Set("op", Builtin("drop"))
        let p = parse("state 'start { rule start { op = builtin drop; goto(end) } }\n").unwrap();
        assert!(
            p.rules[0]
                .effect
                .iter()
                .any(|op| matches!(op, Op::Assign { dst, src: Arg::Lit(Value::Builtin(b)) } if dst == "op" && b == "drop"))
        );
        // unknown builtin name is a parse error
        assert!(parse("state 'start { rule start { op = builtin nope; goto(end) } }\n").is_err());
        // §9.9: `call builtin name(args)` lowers to the historical op —
        // note: `parse` returns the RAW program; lowering happens in
        // sugar::desugar, so run it through desugar here.
        let p = crate::sugar::desugar(
            &parse("state 'start { rule start { h = call builtin alloc('v, \"v\"); call builtin drop(h); goto(end) } }\n")
                .unwrap(),
        );
        assert!(
            p.rules[0]
                .effect
                .iter()
                .any(|op| matches!(op, Op::Drop(x) if x == "h"))
        );
        assert!(
            p.rules[0].effect.iter().any(
                |op| matches!(op, Op::Alloc2(v, fs) if v == "h" && fs == &vec!["v".to_string()])
            )
        );
    }

    #[test]
    fn var_declaration_parses_to_declare_op() {
        // §9.10: `var x: int` parses to Op::Declare with kind const + sort int.
        let p = parse(
            r#"state 'start {
  rule start {
    var x: int;
    x = 1;
    goto(end, x)
  }

}
"#,
        )
        .expect("var decl must parse");
        let ops = &p.rules[0].effect;
        assert!(
            ops.iter().any(|op| matches!(
                op,
                Op::Declare(v, VarKind::Const, Some(Type::Prim(Sort::Int))) if v == "x"
            )),
            "expected Op::Declare(\"x\", Const, Some(int)), got: {ops:?}"
        );
    }

    #[test]
    fn var_declaration_accepts_all_fn_param_kinds() {
        // §9.10: the type position accepts the same set as fn params
        // (bare `fn` is now an error — see fn_signature_types_parse).
        for (src_sort, kind, typ) in [
            ("int", VarKind::Const, Type::Prim(Sort::Int)),
            ("float", VarKind::Const, Type::Prim(Sort::Float)),
            ("string", VarKind::Const, Type::Prim(Sort::Str)),
            ("bool", VarKind::Const, Type::Prim(Sort::Bool)),
            ("sym", VarKind::Const, Type::Prim(Sort::Sym)),
            ("label", VarKind::Label, Type::Prim(Sort::Label)),
            ("own", VarKind::Own, Type::Handle(VarKind::Own, None)),
            ("ref", VarKind::Ref, Type::Handle(VarKind::Ref, None)),
            ("const", VarKind::Const, Type::Prim(Sort::Top)),
        ] {
            let p = parse(&format!(
                "state 'start {{ rule start {{ var x: {src_sort}; goto(end) }} }}\n"
            ))
            .unwrap_or_else(|e| panic!("var x: {src_sort} must parse: {e}"));
            assert!(
                p.rules[0].effect.iter().any(
                    |op| matches!(op, Op::Declare(v, k, s) if v == "x" && *k == kind && s.as_ref() == Some(&typ))
                ),
                "var x: {src_sort} → wrong Declare, got: {:?}",
                p.rules[0].effect
            );
        }
    }

    #[test]
    fn invariant_bracket_omits_inv_prefix() {
        // The `inv:` prefix is redundant inside `[...]` — both rule and while
        // accept `[h:own, h:1, acc:const]` directly, while the legacy `[inv: …]`
        // form still parses for backward compatibility.
        let new = parse(
            r#"state 'start {
  rule start [h:own, h:1, acc:const] {
    while [h:own, h:1, acc:const] (h != null) { acc += 1 }
  }
}
"#,
        )
        .expect("bracket without inv: must parse");
        let old = parse(
            r#"state 'start {
  rule start [inv: h:own, h:1, acc:const] {
    while [inv: h:own, h:1, acc:const] (h != null) { acc += 1 }
  }
}
"#,
        )
        .expect("legacy [inv: …] must still parse");
        assert_eq!(new.rules[0].inv, old.rules[0].inv);
        assert!(
            new.rules[0]
                .effect
                .iter()
                .any(|op| matches!(op, Op::While { inv: Some(_), .. })),
            "while bracket must parse into Op::While.inv"
        );
    }

    #[test]
    fn var_var_numeric_comparison_parses() {
        // Comparator callbacks need `a < b` conditions.
        let p = parse(
            r#"fn cmp(a: int, b: int) -> int {
  if (a < b) { ret -1 };
  if (a >= b) { ret 1 };
  ret 0
}

state 'start {
  rule start {
    a = 1; b = 2; if (a < b) { acc = 1 } else { acc = 2 }; goto(end, acc)
  }

}
"#,
        )
        .expect("var-to-var comparisons must parse");
        assert!(
            format!("{:?}", p.rules).contains("CmpVar"),
            "expected Guard::CmpVar in parsed guards, got: {:?}",
            p.rules
        );
    }

    #[test]
    fn union_types_parse_in_all_positions() {
        let p = parse(
            r#"type Box = { v: int | string }

fn choose(x: int | string) -> int | bool {
  ret 1
}

state 'start {
  rule start {
    var u: int | string;
    alloc(b, Box);
    alloc(arr, [int | string; 2]);
    goto(mid, u)
  }
}

state 'mid(u: int | string) {
  rule done { goto(end) }
}
"#,
        )
        .expect("union types must parse in all type positions");
        assert_eq!(
            p.types[0].fields[0].1,
            FieldSort::Union(vec![FieldSort::Int, FieldSort::Str])
        );
        assert_eq!(
            p.fns[0].sig.params[0].2,
            Some(Sort::Union(Sort::bit(Sort::Int) | Sort::bit(Sort::Str)))
        );
        assert!(
            format!("{:?}", p.rules[0].effect).contains("Union"),
            "expected Type::Union in var declaration"
        );
    }

    #[test]
    fn fn_signature_types_parse_both_forms() {
        let p = parse(
            r#"fn double(x: int) -> int { ret 2 }

state 'start {
  rule start {
    var f1: fn double(x: int) -> int;
    var f2: fn(int) -> int;
    var f3: fn(int | string) -> int | bool;
    f1 = fn double; f2 = fn double;
    goto(end)
  }
}
"#,
        )
        .expect("nominal and structural fn-signature types must parse");
        let ops = &p.rules[0].effect;
        assert!(
            ops.iter().any(|op| matches!(
                op,
                Op::Declare(v, VarKind::Fn, Some(Type::Fn(FnSigType { name: Some(n), .. }))) if v == "f1" && n == "double"
            )),
            "expected nominal fn signature type, got: {ops:?}"
        );
        assert!(
            ops.iter().any(|op| matches!(
                op,
                Op::Declare(v, VarKind::Fn, Some(Type::Fn(FnSigType { name: None, .. }))) if v == "f2"
            )),
            "expected structural fn signature type, got: {ops:?}"
        );
    }

    #[test]
    fn map_type_and_symbol_string_indices_parse() {
        let p = parse(
            r#"type Box = { n: int }

fn get(m: map['sym, int], k: 'sym) -> int {
  v = m[k]; ret v
}

state 'start {
  rule start {
    var u: map[string, @Box];
    alloc(m, map['sym, int]);
    m['a] = 1;
    alloc(s, map[string, int]);
    s["x"] = 2;
    k = 'a;
    v = m[k];
    goto(mid, m)
  }
}

state 'mid(m: map['sym, int]) {
  rule done { goto(end) }
}
"#,
        )
        .expect("map types and sym/string indices must parse");
        assert_eq!(p.fns[0].sig.params[0].1, VarKind::Own);
        assert_eq!(p.fns[0].sig.params[0].2, None); // own handle
        assert!(
            format!("{:?}", p.rules[0].effect).contains("AllocMap"),
            "expected AllocMap in effect"
        );
        assert!(
            format!("{:?}", p.rules[0].effect).contains("Sym(\"a\")"),
            "expected Index::Sym in effect"
        );
    }

    #[test]
    fn index_signature_parses() {
        let p = parse(
            r#"type SymBox = { next: @SymBox, [key: 'sym]: int }
type StrBox = { [k: string]: int | bool }

state 'start {
  rule start {
    alloc(b, SymBox);
    b['val] = 7;
    v = b['val];
    goto(end, v)
  }
}
"#,
        )
        .expect("index signatures must parse");
        let sig = p.types[0]
            .index_sig
            .as_ref()
            .expect("SymBox index signature");
        assert_eq!(sig.key_name, "key");
        assert_eq!(sig.key_sort, FieldSort::Sym);
        assert_eq!(sig.value_sort, FieldSort::Int);
        assert_eq!(
            p.types[1].index_sig.as_ref().unwrap().key_sort,
            FieldSort::Str
        );
        assert_eq!(
            p.types[1].index_sig.as_ref().unwrap().value_sort,
            FieldSort::Union(vec![FieldSort::Int, FieldSort::Bool])
        );
        assert!(
            p.rules[0].effect.iter().any(|op| matches!(
                op,
                Op::ArrayWrite { arr, idx: Index::Sym(s), src: Arg::Lit(Value::Int(7)) } if arr == "b" && s == "val"
            )),
            "expected Index::Sym field write, got: {:?}",
            p.rules[0].effect
        );
    }

    #[test]
    fn bare_fn_type_is_a_parse_error() {
        for src in [
            "state 'start { rule start { var f: fn; goto(end) } }\n",
            "fn apply(f: fn, x: int) -> int { ret x }\nstate 'start { rule start { goto(end) } }\n",
            "state 'start(p: fn) { rule start { goto(end) } }\n",
            "type Box = { cb: fn }\nstate 'start { rule start { goto(end) } }\n",
        ] {
            let err = parse(src).expect_err("bare `fn` in type position must be rejected");
            assert!(
                err.contains("bare `fn` is no longer a type"),
                "expected bare-fn error, got: {err}"
            );
        }
    }

    // ---- v0.2.5 deeper parser tests ----

    #[test]
    fn grow_array_types_and_alloc_parse() {
        let p = parse(
            r#"type Node = { next: @Node, val: int }
state 'start {
  rule start {
    alloc(a, int[>..]);
    alloc(s, Node[>..<]);
    a.push(1);
    x = a.len;
    y = s.pop();
    goto(end, x)
  }
}
"#,
        )
        .expect("grow array types and methods must parse");
        let ops = &p.rules[0].effect;
        assert!(
            matches!(ops[0], Op::AllocGrow(_, FieldSort::Grow(_, false))),
            "expected grow-only AllocGrow, got: {:?}",
            ops[0]
        );
        assert!(
            matches!(ops[1], Op::AllocGrow(_, FieldSort::Grow(_, true))),
            "expected grow-shrink AllocGrow, got: {:?}",
            ops[1]
        );
        assert!(matches!(ops[2], Op::GrowPush { .. }), "got: {:?}", ops[2]);
        assert!(matches!(ops[3], Op::ArrayLen { .. }), "got: {:?}", ops[3]);
        assert!(matches!(ops[4], Op::GrowPop { .. }), "got: {:?}", ops[4]);
    }

    #[test]
    fn member_builtin_calls_parse_all_forms() {
        let p = parse(
            r#"fn id(x: int) -> int { ret x }
state 'start {
  rule start {
    alloc(m, map['sym, int]);
    m['a] = 1;
    h = m.has('a);
    m.remove('a);
    n = m.len;
    f = fn id;
    out = call builtin array_filter(a, f);
    c = a.count();
    h.drop();
    x.add(2);
    goto(end, n)
  }
}
"#,
        )
        .expect("member-style builtin calls must parse");
        let ops = &p.rules[0].effect;
        assert!(ops.iter().any(|o| matches!(o, Op::MapHas { .. })));
        assert!(ops.iter().any(|o| matches!(o, Op::MapRemove { .. })));
        assert!(ops.iter().any(|o| matches!(o, Op::ArrayCount { .. })));
        assert!(ops.iter().any(|o| matches!(o, Op::Drop(..))));
        assert!(ops.iter().any(|o| matches!(o, Op::Add { .. })));
    }

    #[test]
    fn link_depth_and_numeric_grade_parse() {
        let p = parse(
            r#"type N = { next: @N }
state 'start {
  rule start {
    goto(check, x, y)
  }
}
state 'check {
  rule c [h: 3] {
    when (link(x, y, 2)) =>
    goto(end)
  }
}
"#,
        )
        .expect("link depth and numeric grade must parse");
        let c = p.rules.iter().find(|r| r.name == "c").unwrap();
        assert!(format!("{:?}", c.guard).contains("Link(\"x\", \"y\", Some(Lit(2)))"));
        assert!(format!("{:?}", c.inv).contains("Num(3)"));
    }

    #[test]
    fn unknown_method_and_bad_grow_syntax_are_parse_errors() {
        assert!(
            parse(
                "state 'start { rule start { a.frobnicate(1); goto(end) } }
"
            )
            .is_err()
        );
        assert!(
            parse(
                "state 'start { rule start { alloc(a, int[>..x]); goto(end) } }
"
            )
            .is_err()
        );
    }

    #[test]
    fn negated_link_parses() {
        let p = parse(
            r#"state 'start {
  rule start {
    when (!(link(a, b))) =>
    goto(end)
  }
}
"#,
        )
        .expect("negated link guard must parse");
        assert!(format!("{:?}", p.rules[0].guard).contains("Not(Link"));
    }

    #[test]
    fn fn_default_params_and_named_args_parse() {
        let p = parse(
            r#"fn f(a: int, b: int = 2, c: int = 3) -> int { ret a }
state 'start {
  rule start {
    x = call(f, 1, c = 9);
    goto(end, x)
  }
}
"#,
        )
        .expect("default params and named args must parse");
        assert_eq!(
            p.fns[0].sig.defaults,
            vec![
                None,
                Some(crate::ast::Expr::Lit(Value::Int(2))),
                Some(crate::ast::Expr::Lit(Value::Int(3)))
            ]
        );
        assert!(matches!(
            p.rules[0].effect[0],
            Op::Call { ref args, .. }
                if matches!(args.as_slice(), [Arg::Lit(Value::Int(1)), Arg::Named(..)])
        ));
        assert!(
            parse(
                "fn bad(a: int = 1, b: int) -> int { ret b }
state 'start { rule start { goto(end) } }
"
            )
            .is_err()
        );
    }

    #[test]
    fn expression_defaults_parse_with_precedence() {
        let p = parse(
            r#"fn base(x: int) -> int { ret x }
fn f(a: int = 1 + 2 * 3, b: bool = !(2 < 3) || (1 == 1 && 2 != 3), c: int = call(base, 4)) -> int { ret a }
state 'start {
  rule start {
    x = call(f, c = call(base, 9));
    goto(end, x)
  }
}
"#,
        )
        .expect("expression defaults must parse");
        assert_eq!(p.fns[1].sig.defaults.len(), 3);
        assert!(format!("{:?}", p.fns[1].sig.defaults[0]).contains("Binary(Add"));
    }

    #[test]
    fn expressions_parse_in_all_value_positions() {
        let p = parse(
            r#"fn f(x: int) -> int { ret x * 2 + 1 }
type B = { n: int }
state 'start {
  rule start {
    alloc(b, B);
    alloc(a, [int; 2]);
    b.n = 2 * 3 + 1;
    a[0] = 10 - 4;
    x = b.n + a[0] + 1;
    x += (2 + 3) * 2;
    y = call(f, 3);
    goto(check, x, y)
  }
}
state 'check (x: int, y: int) {
  rule ok {
    when (x == 20 + 7) =>
    goto(end, y)
  }
}
"#,
        )
        .expect("expressions must parse in all value positions");
        let ops = &p.rules[0].effect;
        assert!(ops.iter().any(|o| matches!(o, Op::Write { .. })));
        assert!(ops.iter().any(|o| matches!(o, Op::EvalExpr { .. })));
    }

    // ============ v0.2.6: Structural type parsing (Issues 1+6) ============

    #[test]
    fn parse_fn_sig_with_array_param() {
        let p = parse(
            r#"fn takes_arr(a: [int; 3]) -> int { ret a[0] }
state 'start {
  rule start {
    x = 1;
    goto(end, x)
  }
}
"#,
        )
        .expect("fn with array param must parse");
        assert_eq!(p.fns.len(), 1);
        let sig = &p.fns[0].sig;
        assert_eq!(sig.params.len(), 1);
        assert!(sig.param_types.len() == 1);
        assert!(matches!(sig.param_types[0], crate::ast::Type::Array(..)));
    }

    #[test]
    fn parse_fn_sig_with_map_param() {
        let p = parse(
            r#"fn takes_map(m: map['sym, int]) -> int { ret 0 }
state 'start {
  rule start {
    x = 1;
    goto(end, x)
  }
}
"#,
        )
        .expect("fn with map param must parse");
        let sig = &p.fns[0].sig;
        assert!(matches!(sig.param_types[0], crate::ast::Type::Map(..)));
    }

    #[test]
    fn parse_fn_sig_with_handle_param() {
        let p = parse(
            r#"type Node = { val: int }
fn takes_node(n: @Node) -> int { ret n.val }
state 'start {
  rule start {
    x = 1;
    goto(end, x)
  }
}
"#,
        )
        .expect("fn with @Node param must parse");
        let sig = &p.fns[0].sig;
        assert!(matches!(
            sig.param_types[0],
            crate::ast::Type::Handle(_, Some(_))
        ));
    }

    #[test]
    fn parse_fn_sig_with_array_return() {
        let p = parse(
            r#"fn make_arr() -> [int; 3] { alloc(a, [int; 3]); ret a }
state 'start {
  rule start {
    x = 1;
    goto(end, x)
  }
}
"#,
        )
        .expect("fn with array return must parse");
        let sig = &p.fns[0].sig;
        assert!(sig.ret_type.is_some());
        assert!(matches!(sig.ret_type.as_ref().unwrap(), crate::ast::Type::Array(..)));
    }

    #[test]
    fn parse_fn_sig_with_map_return() {
        let p = parse(
            r#"fn make_map() -> map['sym, int] { alloc(m, map['sym, int]); ret m }
state 'start {
  rule start {
    x = 1;
    goto(end, x)
  }
}
"#,
        )
        .expect("fn with map return must parse");
        let sig = &p.fns[0].sig;
        assert!(matches!(sig.ret_type.as_ref().unwrap(), crate::ast::Type::Map(..)));
    }

    #[test]
    fn parse_fn_sig_with_handle_return() {
        let p = parse(
            r#"type Node = { val: int }
fn make_node() -> @Node { alloc(n, Node); ret n }
state 'start {
  rule start {
    x = 1;
    goto(end, x)
  }
}
"#,
        )
        .expect("fn with @Node return must parse");
        let sig = &p.fns[0].sig;
        assert!(matches!(
            sig.ret_type.as_ref().unwrap(),
            crate::ast::Type::Handle(_, Some(_))
        ));
    }

    #[test]
    fn parse_fn_sig_with_union_param() {
        let p = parse(
            r#"fn takes_union(x: int | string) -> int { ret 0 }
state 'start {
  rule start {
    x = 1;
    goto(end, x)
  }
}
"#,
        )
        .expect("fn with union param must parse");
        let sig = &p.fns[0].sig;
        assert!(matches!(sig.param_types[0], crate::ast::Type::Union(..)));
    }

    #[test]
    fn parse_fn_sig_with_fn_sig_param() {
        let p = parse(
            r#"fn takes_fn(f: fn(int) -> int) -> int { ret call(f, 5) }
state 'start {
  rule start {
    x = 1;
    goto(end, x)
  }
}
"#,
        )
        .expect("fn with fn-sig param must parse");
        let sig = &p.fns[0].sig;
        assert!(matches!(sig.param_types[0], crate::ast::Type::Fn(..)));
    }

    #[test]
    fn parse_fn_sig_with_grow_array_param() {
        let p = parse(
            r#"fn takes_grow(a: int[>..]) -> int { ret 0 }
state 'start {
  rule start {
    x = 1;
    goto(end, x)
  }
}
"#,
        )
        .expect("fn with grow array param must parse");
        let sig = &p.fns[0].sig;
        assert!(matches!(sig.param_types[0], crate::ast::Type::Grow(..)));
    }

    #[test]
    fn parse_fn_sig_with_nested_array() {
        let p = parse(
            r#"fn takes_nested(a: [[int; 2]; 3]) -> int { ret 0 }
state 'start {
  rule start {
    x = 1;
    goto(end, x)
  }
}
"#,
        )
        .expect("fn with nested array param must parse");
        let sig = &p.fns[0].sig;
        if let crate::ast::Type::Array(outer, 3) = &sig.param_types[0] {
            assert!(matches!(outer.as_ref(), crate::ast::Type::Array(.., 2)));
        } else {
            panic!("expected nested array type");
        }
    }

    #[test]
    fn parse_fn_sig_with_map_of_ptr() {
        let p = parse(
            r#"type Node = { val: int }
fn takes_map_ptr(m: map['sym, @Node]) -> int { ret 0 }
state 'start {
  rule start {
    x = 1;
    goto(end, x)
  }
}
"#,
        )
        .expect("fn with map of ptr param must parse");
        let sig = &p.fns[0].sig;
        if let crate::ast::Type::Map(k, v) = &sig.param_types[0] {
            assert!(matches!(v.as_ref(), crate::ast::Type::Handle(_, Some(_))));
        } else {
            panic!("expected map type");
        }
    }
}
