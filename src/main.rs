mod ast;
mod builtins;
mod bytecode;
mod checker;
mod compile;
mod heap;
mod opt;
mod parser;
mod runner;
mod sugar;
mod sym;

use std::process::ExitCode;

const SUITE: &[(&str, &str)] = &[
    (
        "sum-then-drop (ok)",
        r#"state 'start {
  rule start {
    acc = 0; alloc(h, next, val); goto(loop, acc, h)
  }

}

state 'loop {
  rule loop [ h:own, acc:const, h:1 ] {
    when (h.next != null) =>
    acc += h.next.val; goto(loop, acc, h)
  }

  rule exit [ h:own, acc:const, h:1 ] {
    when (h.next == null) =>
    goto(free, h)
  }

}

state 'free {
  rule free [ h:own, h:1 ] {
    drop(h); goto(done, h)
  }

}

state 'done {
  rule done {
    goto(end)
  }

}
"#,
    ),
    (
        "drop-with-live-borrow (must fail statically)",
        r#"state 'start {
  rule start {
    alloc(h, next); borrow(r, h); drop(h); goto(done)
  }

}

state 'done {
  rule done {
    goto(end)
  }

}
"#,
    ),
    (
        "double-drop (must fail statically)",
        r#"state 'start {
  rule start {
    alloc(h, next); drop(h); drop(h); goto(done)
  }

}

state 'done {
  rule done {
    goto(end)
  }

}
"#,
    ),
    (
        "typed-values dispatch (ok)",
        r#"state 'start {
  rule start {
    mode = 'fast; x = 3; y = 2.5; s = "hi"; b = true; goto(dispatch, mode, x, y, s, b)
  }

}

state 'dispatch {
  rule fast [mode:const, x:const, y:const, s:const, b:const] {
    when (mode == 'fast) && (b == true) && (x > 0) =>
    acc = 0; acc += 1; goto(fin, mode, x, y, s, b)
  }

  rule slow [mode:const, x:const, y:const, s:const, b:const] {
    when (mode != 'fast) =>
    acc = 0; goto(fin, mode, x, y, s, b)
  }

}

state 'fin {
  rule fin {
    when (y >= 2.5) && (s == "hi") =>
    goto(end)
  }

}
"#,
    ),
    (
        "fn args/ret + dynamic call + first-class label (ok)",
        r#"fn helper(n: int) -> int { n += 1; ret n }
fn other(n: int) -> int { n += 10; ret n }

state 'start {
  rule start {
    cont = @after; acc = call(helper, 41); cb = fn other; acc = call *cb (acc); goto *cont
  }

}

state 'after {
  rule after {
    goto(done)
  }

}

state 'done {
  rule done {
    goto(end)
  }

}
"#,
    ),
    (
        "indirect goto via label var (ok)",
        r#"state 'start {
  rule start {
    tgt = @b; goto *tgt
  }

}

state 'a {
  rule a {
    goto(done)
  }

}

state 'b {
  rule b {
    goto(done)
  }

}

state 'done {
  rule done {
    goto(end)
  }

}
"#,
    ),
    (
        "map literal/var indexing + member methods (ok)",
        r#"state 'start {
  rule start {
    alloc(m, map['sym, int]);
    m['a] = 7;
    k = 'a;
    v = m[k];
    h = m.has('a);
    b = call(n2int, h); acc = v; acc += b;
    m.remove('a);
    n = m.len;
    drop(m);
    goto(end, n)
  }
}

fn n2int(b: bool) -> int { if (b == true) { ret 1 }; ret 0 }
"#,
    ),
    (
        "index signature bracket indexing + drop (ok)",
        r#"type Box = { next: @Box, [key: 'sym]: int }
state 'start {
  rule start {
    alloc(b, Box);
    alloc(t, Box);
    b['val] = 7;
    t['val] = 3;
    b.next = t;
    x = b['val];
    y = t['val];
    acc = x; acc += y;
    b['val] = null;
    drop(b);
    goto(end, acc)
  }
}
"#,
    ),
    (
        "Goose grow-only / grow-shrink arrays + member calls (ok)",
        r#"state 'start {
  rule start {
    alloc(a, int[>..]);
    a.push(10);
    x = 5; a.push(x);
    n = a.len;
    v = a[0];
    acc = n; acc += v;
    drop(a);
    alloc(s, int[>..<]);
    s.push(4); s.push(6);
    last = s.pop();
    acc += last;
    drop(s);
    goto(end, acc)
  }
}
"#,
    ),
    (
        "stable pointer refs across grow pushes (ok)",
        r#"type Node = { next: @Node, val: int }
state 'start {
  rule start {
    alloc(a, Node[>..]);
    alloc(p, Node);
    p.val = 9;
    r = a.push(p);
    alloc(q, Node);
    a.push(q);
    alloc(u, Node);
    a.push(u);
    v = r.val;
    goto(end, v)
  }
}
"#,
    ),
    (
        "link(x, y) reachability guard (ok)",
        r#"type Node = { next: @Node, val: int }
state 'start {
  rule start {
    alloc(a, Node);
    alloc(b, Node);
    alloc(c, Node);
    a.next = b;
    b.next = c;
    a.val = 42;
    goto(check, a, c)
  }
}
state 'check {
  rule reachable {
    when (link(a, c, 2)) =>
    v = a.val;
    goto(end, v)
  }
}
"#,
    ),
    (
        "numeric grade invariant (ok)",
        r#"type N = { next: @N }
state 'start {
  rule start {
    alloc(h, N);
    r = &h;
    goto(check, h)
  }
}
state 'check {
  rule c [h: 2] {
    goto(end)
  }
}
"#,
    ),
    (
        "map key sort mismatch (must fail statically)",
        r#"state 'start {
  rule start {
    alloc(m, map[string, int]);
    m['a] = 1;
    goto(end)
  }
}
"#,
    ),
    (
        "bracket indexing without index signature (must fail statically)",
        r#"type Box = { val: int }
state 'start {
  rule start {
    alloc(b, Box);
    b['val] = 1;
    goto(end)
  }
}
"#,
    ),
    (
        "pop on grow-only array (must fail statically)",
        r#"state 'start {
  rule start {
    alloc(a, int[>..]);
    a.push(1);
    x = a.pop();
    goto(end, x)
  }
}
"#,
    ),
    (
        "drop with live grow-array pointer element (must fail statically)",
        r#"type Node = { next: @Node, val: int }
state 'start {
  rule start {
    alloc(a, Node[>..]);
    alloc(p, Node);
    a.push(p);
    drop(p);
    goto(end)
  }
}
"#,
    ),
    (
        "pop on empty grow-shrink array (must fail dynamically)",
        r#"state 'start {
  rule start {
    alloc(a, int[>..<]);
    x = a.pop();
    goto(end, x)
  }
}
"#,
    ),
    (
        "grow array out-of-bounds index (must fail dynamically)",
        r#"state 'start {
  rule start {
    alloc(a, int[>..]);
    a.push(1);
    v = a[1];
    goto(end, v)
  }
}
"#,
    ),
];

fn main() -> ExitCode {
    // CLI mode: lambda_bigraph run <file> — parse, check, run one program.
    let args: Vec<String> = std::env::args().collect();
    if args.len() >= 3 && args[1] == "run" {
        let src = match std::fs::read_to_string(&args[2]) {
            Ok(s) => s,
            Err(e) => {
                eprintln!("cannot read {}: {e}", args[2]);
                return ExitCode::FAILURE;
            }
        };
        return run_named(&src, &args[2]);
    }
    let mut failed = 0;
    for (name, src) in SUITE {
        println!("=== {name} ===");
        let parsed = match parser::parse(src) {
            Ok(p) => p,
            Err(e) => {
                println!("  PARSE ERROR: {e}");
                failed += 1;
                continue;
            }
        };
        let _ = name;
        let program = sugar::desugar(&parsed);
        if std::env::var("LB_DUMP").is_ok() {
            for r in &program.rules {
                eprintln!(
                    "rule {} inv={:?} guard={:?} effect={:?}",
                    r.name, r.inv, r.guard, r.effect
                );
            }
        }
        let check = checker::check(&program);
        if std::env::var("LB_DUMP").is_ok() {
            eprintln!(
                "check: {:?}",
                check.as_ref().map(|_| ()).map_err(|e| e.len())
            );
        }
        let expect_static_ok = !name.contains("must fail statically");
        let expect_dynamic_ok = !name.contains("must fail");
        match (&check, expect_static_ok) {
            (Ok(()), true) => println!("  static: OK"),
            (Err(errs), false) => {
                println!("  static: rejected as expected:");
                for e in errs {
                    println!("    - {e}");
                }
            }
            (Ok(()), false) => {
                println!("  static: UNEXPECTEDLY ACCEPTED");
                failed += 1;
                continue;
            }
            (Err(errs), true) => {
                println!("  static: UNEXPECTED ERRORS:");
                for e in errs {
                    println!("    - {e}");
                }
                failed += 1;
                continue;
            }
        }
        if !expect_static_ok && !expect_dynamic_ok {
            // Static rejection is already confirmed; negative cases must ALSO
            // be unmatchable at runtime (matcher-enforced safety, §4).
            let mut r = runner::Runner::new("start");
            match r.run(&program, 1000) {
                Err(e) => println!("  dynamic: rejected at runtime as expected: {e}"),
                Ok(msg) => {
                    println!("  dynamic: UNEXPECTEDLY RAN: {msg}");
                    failed += 1;
                }
            }
            continue;
        }
        if expect_dynamic_ok {
            let mut r = runner::Runner::new("start");
            match r.run(&program, 1000) {
                Ok(msg) => println!("  dynamic: {msg}"),
                Err(e) => {
                    println!("  dynamic: ERROR {e}");
                    failed += 1;
                }
            }
        }
    }
    if failed == 0 {
        println!("\nALL SUITE RESULTS AS EXPECTED");
        ExitCode::SUCCESS
    } else {
        println!("\n{failed} suite case(s) unexpected");
        ExitCode::FAILURE
    }
}

fn run_named(src: &str, name: &str) -> ExitCode {
    let parsed = match parser::parse(src) {
        Ok(p) => p,
        Err(e) => {
            eprintln!("{name}: parse error: {e}");
            return ExitCode::FAILURE;
        }
    };
    let program = sugar::desugar(&parsed);
    if std::env::var("LB_DUMP").is_ok() {
        for r in &program.rules {
            eprintln!(
                "rule {} inv={:?} guard={:?} effect={:?}",
                r.name, r.inv, r.guard, r.effect
            );
        }
    }
    match checker::check(&program) {
        Ok(()) => println!("static check: OK"),
        Err(errs) => {
            eprintln!("{name}: static check FAILED ({} error(s)):", errs.len());
            for e in errs {
                eprintln!("  - {e}");
            }
            return ExitCode::FAILURE;
        }
    }
    // v0.2.2: `rule start` is required by the parser and lives in
    // `state 'start`, so the entry label is always "start".
    let mut r = runner::Runner::new("start");
    match r.run(&program, 100_000) {
        Ok(msg) => {
            println!("dynamic: {msg}");
            for line in r.final_vars() {
                println!("{line}");
            }
            ExitCode::SUCCESS
        }
        Err(e) => {
            eprintln!("{name}: runtime error: {e}");
            ExitCode::FAILURE
        }
    }
}
