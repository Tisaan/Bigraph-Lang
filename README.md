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
| [`docs/`](docs/) | **start here**: [tutorial](docs/tutorial.md) (9 steps), [guides](docs/guides.md) (task recipes), [safety model](docs/safety-model.md) |
| [`ideas/bigraph-memory-safety.md`](ideas/bigraph-memory-safety.md) | the full design doc: core calculus, safety theorems, pattern types, restriction set, SMT division of labor, rule-based control flow, build plan |
| [`src/`](src/) | working Rust prototype: parser, static checker (z3), bigraph heap, dynamic runner; [language reference](docs/language-reference.md) |
| `examples/*.lb` | 32 runnable programs, incl. 20 negative tests (exit 1) |

## Quick start

```sh
pip install z3-solver        # provides libz3 + headers
./build.sh                   # builds and runs the 6-case built-in suite
./target/debug/lambda_bigraph run examples/list-sum.lb
```

## Language in 30 seconds

A program is a set of **rules**; a special `at(label)` acts as the program counter:

```
rule loop [ inv: h:own, acc:const, h:1 ] {     // inv = loop invariant (a pattern)
  when h.next != null                           // at(loop) omitted: rule name = label
  => acc += h.next.val; goto(loop)
}
rule free [ inv: h:own, h:1 ] {
  when => drop(h)                               // legal: grade 1; implicit goto(end)
}
```

Values: `int · float · string · bool · symbol ('name) · @label` (first-class labels,
`goto *x`) · `fn name` (first-class functions). Functions are independent of rules:
`fn f(p: int) -> int { …; ret v }` with `dst = call(f, args)` or `dst = call *cb (args)`.
Rules may also declare **state relationships** — `state fin { after: mid; not: err }`
— checked statically over the goto CFG (§9.6). A successful run prints every
top-level variable (`name = value`; handles as `own(obj N)` / `ref(obj N)` / `null`).
Full reference in
[language reference](docs/language-reference.md).

## Status

Prototype v1: static + dynamic checking agree on the test suite (safe programs run;
drop-with-borrow and double-drop are rejected on both layers). Custom types with
nominal subtyping (`type D = B { … }`), first-class functions/labels, explicit
rule priorities (`priority lbl: a > b`), compile-time sort checks at joins, a
dead-state check, state relationships (`state a { after: b; not: c }`), rule
sugar (optional `at(name)`, implicit `goto(end)`), and comptime dispatch
specialization are implemented — see the
AS-BUILT log in the idea doc and `src/compile.rs`. The runner executes a flat
bytecode IR over an interned (`u32`-id) dense heap (`src/bytecode.rs`,
`src/sym.rs`): no per-step string/clone allocation, O(1) exact-link `drop`
check, semantics and error output unchanged. 65 unit tests + 6-case suite +
32 examples.
Not yet done: machine-checked (Rocq) proof of the core calculus, SMT-inferred loop
invariants, I/O, concurrency, resizable arrays (fixed-size `[T; n]` with `int`
indices and matcher-enforced bounds exist), cycle GC. See §10 of the idea doc and
`docs/language-reference.md` → Known v1 limitations.

## Releases

- **v0.2.1** (2026-12-16) — **breaking**: `fn f = label` is an error; functions
  are independent declarations with typed parameters, returns and `dst = call(...)`
  / `call *cb(...)`. Also adds fixed-size `int`-indexed arrays `[T; n]` with
  matcher-enforced bounds, and ADTs (sum types): `type Shape = Circle { r: int } | Point`,
  `alloc(x, Circle)`, `x is Circle` guards, statically-exhaustive `match x { … }`,
  and `@Shape` width subtyping (any variant of the ADT). Representation pass:
  flat bytecode IR over a dense interned heap (`src/bytecode.rs`, `src/sym.rs`)
  — no per-step string/clone allocation, O(1) exact-link `drop`, semantics and
  diagnostics unchanged. Plus: state relationships (`state a { after: b; not: c }`,
  §9.6, static CFG check), `run` prints all top-level variables (not just `acc`),
  and rule sugar (`at(name)` optional when it equals the rule name, implicit
  trailing `goto(end)`). 65 unit tests, 32 examples.
- **v0.2.0** (2026-12-15) — comptime path specialization: literal-fact dispatch
  pruning, direct dispatch, static indirect control flow, pinned selection,
  priority-ordered/CSE guard evaluation and Z3 dead-branch pruning. See
  [`docs/optimization-roadmap.md`](docs/optimization-roadmap.md) for the bigger
  items left for later.
- **v0.1.0** (2026-12-15) — first tagged prototype release. See
  [`CHANGELOG.md`](CHANGELOG.md) for the contents and fixes.
