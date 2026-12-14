# Lang — λ-bigraph

An experimental systems language where **program state is a bigraph** and
**memory safety is enforced by pattern matching**, not by a borrow checker.

The core idea: the *place graph* is the memory layout (stack frames, heap objects),
the *link graph* is the pointer structure (an address is a name; a link groups every
port referencing the same object). Execution is bigraphical reaction — each language
operation is a rule `L ⇒ R` — and the one rule that could break safety, `drop`, has
its precondition *built into pattern matching*: it only fires when the target link is
exactly `{own(x), selfOf(s)}`. Use-after-free and double-free are therefore
**unconstructible**, statically (a graded type system over links) and dynamically
(the matcher itself).

## Layout

| path | what |
|---|---|
| [`ideas/bigraph-memory-safety.md`](ideas/bigraph-memory-safety.md) | the full design doc: core calculus, safety theorems, pattern types, restriction set, SMT division of labor, rule-based control flow, build plan |
| [`prototype/`](prototype/) | working Rust prototype: parser, static checker (z3), bigraph heap, dynamic runner |
| `prototype/examples/*.lb` | five runnable programs, incl. two negative tests |

## Quick start

```sh
cd prototype
pip install z3-solver        # provides libz3 + headers
./build.sh                   # builds and runs the 6-case built-in suite
./target/debug/lambda_bigraph run examples/list-sum.lb
```

## Language in 30 seconds

A program is a set of **rules**; a special `at(label)` acts as the program counter:

```
rule loop [ inv: h:own, acc:const, h:1 ] {     // inv = loop invariant (a pattern)
  when at(loop) && h.next != null
  => acc += h.next.val; goto(loop)
}
rule free [ inv: h:own, h:1 ] {
  when at(free) => drop(h); goto(done)          // legal: invariant says grade 1
}
```

Values: `int · float · string · bool · symbol ('name) · @label` (first-class labels,
`goto *x`). Functions: `fn f = entry_label` + `call(f)` / `ret`. Full reference in
[`prototype/README.md`](prototype/README.md).

## Status

Prototype v1: static + dynamic checking agree on the test suite (safe programs run;
drop-with-borrow and double-drop are rejected on both layers). Not yet done:
machine-checked (Rocq) proof of the core calculus, inter-rule static flow, I/O,
concurrency. See §10 of the idea doc for the plan and known limitations.
