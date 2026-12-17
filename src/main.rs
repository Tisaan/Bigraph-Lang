mod ast;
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
    acc = 0; alloc(h, next, val); goto(loop)
  }

}

state 'loop {
  rule loop [ inv: h:own, acc:const, h:1 ] {
    when (h.next != null) =>
    acc += h.next.val; goto(loop)
  }

  rule exit [ inv: h:own, acc:const, h:1 ] {
    when (h.next == null) =>
    goto(free)
  }

}

state 'free {
  rule free [ inv: h:own, h:1 ] {
    drop(h); goto(done)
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
        "double-drop (must fail)",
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
    mode = 'fast; x = 3; y = 2.5; s = "hi"; b = true; goto(work)
  }

}

state 'work {
  rule work [ inv: mode:const, x:const, y:const, s:const, b:const ] {
    when (mode == 'fast) && (b == true) && (x > 0) =>
    acc = 0; acc += 1; goto(fin)
  }

  rule slow {
    when (mode != 'fast) =>
    acc = 0; goto(fin)
  }

}

state 'fin {
  rule fin {
    when (y >= 2.5) && (s == "hi") =>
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
        let should_pass = !name.contains("must fail");
        match (&check, should_pass) {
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
        if should_pass {
            let mut r = runner::Runner::new("start");
            match r.run(&program, 1000) {
                Ok(msg) => println!("  dynamic: {msg}"),
                Err(e) => {
                    println!("  dynamic: ERROR {e}");
                    failed += 1;
                }
            }
        } else {
            // negative cases must ALSO be unmatchable at runtime (matcher-enforced safety, §4)
            let mut r = runner::Runner::new("start");
            match r.run(&program, 1000) {
                Err(e) => println!("  dynamic: rejected at runtime as expected: {e}"),
                Ok(msg) => {
                    println!("  dynamic: UNEXPECTEDLY RAN: {msg}");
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
    let entry = if program.rules.iter().any(|r| r.name == "start") {
        "start"
    } else {
        &program
            .rules
            .first()
            .map(|r| r.name.clone())
            .unwrap_or_else(|| "end".into())
    };
    let mut r = runner::Runner::new(entry);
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
