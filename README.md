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
| [`ideas/0.2.2-new-syntax.md`](ideas/0.2.2-new-syntax.md) | the v0.2.2 breaking syntax proposal |
| [`src/`](src/) | working Rust prototype: parser, static checker (z3), bigraph heap, dynamic runner; [language reference](docs/language-reference.md) |
| `examples/*.lb` | 32 runnable programs, incl. 20 negative tests (exit 1) |

## Quick start

```sh
pip install z3-solver        # provides libz3 + headers
./build.sh                   # builds and runs the 6-case built-in suite
./target/debug/lambda_bigraph run examples/list-sum.lb
```

## Language in 30 seconds

A program is a set of **states** (`state 'name { … }`); each state owns the rules that fire when the program counter is at that label:

```
state 'start {
  rule start {
    acc = 0; alloc(h, next, val); goto(loop, acc, h)
  }
}

state 'loop {
  rule loop [inv: h:own, acc:const, h:1] {
    when (h.next != null) =>
    acc += h.next.val; goto(loop, acc, h)
  }
}

state 'free {
  rule free [inv: h:own, h:1] { drop(h) }    // legal: grade 1; implicit goto(end)
}
```

**Variables are state-scoped (§9.7)**: `goto(loop)` carries nothing into
`'loop`; `goto(loop, acc, h)` lists the variables that cross — the target
state's *entry interface*. Everything else from the source state does not
exist there.

Values: `int · float · string · bool · symbol ('name) · @label` (first-class labels,
`goto *x`) · `fn name` (first-class functions). Functions are independent of rules:
`fn f(p: int) -> int { …; ret v }` with `dst = call(f, args)` or `dst = call *cb (args)`.
States may also be gated by **named paths** — `path 'gate = 'start -> 'mid => 'fin !'err`
then `state 'fin [on 'gate]` (mid dominates fin and is its only direct
predecessor; no path to fin visits err), checked statically over the goto CFG
(§9.6). **Variables are state-scoped (§9.7)**: `goto('work, n, h)` carries only
`n` and `h` into `'work` — `goto('work)` alone passes nothing, and
`goto('work, *)` is sugar for passing the whole current scope. A successful
run prints every variable grouped by state (`state.name = value`; handles as
`own(obj N)` / `ref(obj N)` / `null`).
Full reference in
[language reference](docs/language-reference.md).

## Status

Prototype v1: static + dynamic checking agree on the test suite (safe programs run;
drop-with-borrow and double-drop are rejected on both layers). Custom types with
nominal subtyping (`type D = B { … }`), first-class functions/labels, explicit
state priorities (`priority (a > b)` in a state), compile-time sort checks at joins, a
dead-state check, named paths (`path 'gate = 'start -> 'mid => 'fin !'err` + `on 'gate`, §9.6), and comptime dispatch
specialization are implemented — see the
AS-BUILT log in the idea doc and `src/compile.rs`. **State-scoped variables
(§9.7)**: `goto('state, x, y)` carries only the listed vars into the target
state (own handles move, values copy); `goto('state)` passes nothing; literal
goto args are parse errors. The runner executes a flat
bytecode IR over an interned (`u32`-id) dense heap (`src/bytecode.rs`,
`src/sym.rs`): no per-step string/clone allocation, O(1) exact-link `drop`
check, semantics and error output unchanged. **One variable, one sort (§9.8)**:
reassigning a var to a different sort, or joining two paths that give the same
var different sorts, is a compile error (the numeric family int/float is
exempt). `goto('state, *)` sugar passes the whole current scope;
`goto('state, @)` sugar forwards the same entry interface the current state
was entered with. §9.9 (v0.2.4): built-ins are callable via
`call builtin name(…)` and first-class (`builtin drop`), and states may declare
an entry-interface signature (`state 'mid(n: int, acc: int)`) checked at every
goto. 89 unit tests + 6-case suite + 45 examples.
Not yet done: machine-checked (Rocq) proof of the core calculus, SMT-inferred loop
invariants, I/O, concurrency, resizable arrays (fixed-size `[T; n]` with `int`
indices and matcher-enforced bounds exist), cycle GC. See §10 of the idea doc and
`docs/language-reference.md` → Known v1 limitations.

## Releases

- **v0.2.2** (2026-12-18) — **breaking syntax change**: states own their rules and priorities (`state 'name { rule … }`); top-level `rule`/`priority` and `at()` in guards are gone; state relations become **named paths** (`path 'p = 'a -> 'b => 'fin !'err`, attached with `state 'fin [on 'p]`): `->` is dominance, `=>` an allowed-predecessor set (union across paths), `!` an exclusion; the entry rule `state 'start { rule start { … } }` is required (no more implicit start); fn bodies may omit `ret`. **State-scoped variables (§9.7)**: `goto('state, x, y)` carries only the listed vars into the target state's entry interface — `goto('state)` passes nothing; own handles move (link rewire), values copy; literal goto args are parse errors; passing an undefined var or reading a var not carried is an error. Final vars print as `state.name = value`. 74 tests, 35 examples.
- **v0.2.3** (2026-12-21) — on top of v0.2.2: **state-scoped variables (§9.7)** —
  `goto('state, x, y)` carries only the listed vars into the target state
  (own handles move, values copy; `goto('state)` passes nothing; literal goto
  args are parse errors; `goto('state, *)` passes the whole scope) — and
  **one variable, one sort (§9.8)** — reassigning a
  var to a different sort, or a join where the same var arrives with two
  different sorts, is a compile error (int/float compatible). New negative
  examples: `bad-scope-var.lb`, `bad-scope-goto-arg.lb`, `bad-scope-read.lb`,
  `bad-sort-reassign.lb`, `bad-sort-join.lb`; `goto('state, *)` sugar passes
  the whole scope (`goto-star.lb`, `bad-goto-star-mix.lb`). 79 tests, 39 examples.
- **v0.2.4** (2026-12-21) — **§9.9 uniform callable surface**: the function-like
  instructions (`alloc`, `borrow`, `move`, `drop`, `len`, …) are also built-in
  functions callable via `call builtin name(args)` / `dst = call builtin name(args)`,
  and first-class values (`op = builtin drop; call *op(h)`), statically checked
  against the built-in registry signature. States may declare an entry-interface
  signature (`state 'mid(n: int, acc: int) { … }`) that every `goto('mid, …)` is
  checked against (exact for explicit lists and `@`; `*` requires the declared
  params, extras tolerated). `goto`/`ret`/`call` stay special instructions.
  New examples: `call-builtin.lb`, `state-signature.lb`, `bad-state-signature.lb`,
  `bad-builtin-kind.lb`. 89 tests, 45 examples.
- **v0.2.1** (2026-12-16) — **breaking**: `fn f = label` is an error; functions
  are independent declarations with typed parameters, returns and `dst = call(...)`
  / `call *cb(...)`. Also adds fixed-size `int`-indexed arrays `[T; n]` with
  matcher-enforced bounds, and ADTs (sum types): `type Shape = Circle { r: int } | Point`,
  `alloc(x, Circle)`, `x is Circle` guards, statically-exhaustive `match x { … }`,
  and `@Shape` width subtyping (any variant of the ADT). Representation pass:
  flat bytecode IR over a dense interned heap (`src/bytecode.rs`, `src/sym.rs`)
  — no per-step string/clone allocation, O(1) exact-link `drop`, semantics and
  diagnostics unchanged. Plus: `run` prints all top-level variables (not just `acc`),
  and rule sugar (`at(name)` optional when it equals the rule name, implicit
  trailing `goto(end)`). 65 unit tests, 32 examples.
- **v0.2.0** (2026-12-15) — comptime path specialization: literal-fact dispatch
  pruning, direct dispatch, static indirect control flow, pinned selection,
  priority-ordered/CSE guard evaluation and Z3 dead-branch pruning. See
  [`docs/optimization-roadmap.md`](docs/optimization-roadmap.md) for the bigger
  items left for later.
- **v0.1.0** (2026-12-15) — first tagged prototype release. See
  [`CHANGELOG.md`](CHANGELOG.md) for the contents and fixes.
