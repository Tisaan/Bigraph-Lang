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
| [`docs/`](docs/) | **start here**: [tutorial](docs/tutorial.md) (10 steps), [guides](docs/guides.md) (task recipes), [safety model](docs/safety-model.md), [language reference](docs/language-reference.md) |
| [`ideas/bigraph-memory-safety.md`](ideas/bigraph-memory-safety.md) | the full design doc: core calculus, safety theorems, pattern types, restriction set, SMT division of labor, rule-based control flow, build plan |
| [`ideas/0.2.2-new-syntax.md`](ideas/0.2.2-new-syntax.md) | the v0.2.2 breaking syntax proposal |
| [`src/`](src/) | working Rust prototype: parser, static checker (z3), bigraph heap, dynamic runner, built-in registry (`builtins.rs`); [language reference](docs/language-reference.md) |
| `examples/*.lb` | 45 runnable programs, incl. 29 negative tests (`bad-*`, exit 1) |

## Quick start

```sh
pip install z3-solver        # provides libz3 + headers
./build.sh                   # builds and runs the 18-case built-in suite
./target/debug/lambda_bigraph run examples/list-sum.lb
```

## Language in 30 seconds

A program is a set of **states** (`state 'name { … }`); each state owns the rules
that fire when the program counter is at that state's label:

```
state 'start {
  rule start {
    acc = 0; alloc(h, List); h.val = 42; goto(sum, acc, h)
  }
}

state 'sum {
  rule sum {
    when (h.next != null) =>
    acc += h.next.val; h = move h.next; goto(sum, acc, h)
  }
  rule last {
    when (h.next == null) =>
    acc += h.val; drop(h)            // legal: link is exactly {own(h), selfOf}
  }
}
```

- **Variables are state-scoped (§9.7)**: `goto(sum, acc, h)` lists the variables
  that cross into `'sum` — its *entry interface*. `goto(sum)` passes nothing;
  `goto(sum, *)` passes the whole current scope; `goto(sum, @)` forwards the same
  entry interface this state was entered with.
- **One variable, one sort (§9.8)**: reassigning a var to a different sort, or a
  join where it arrives with two sorts, is a compile error (int/float compatible).
- A state may declare its **entry-interface signature** (§9.9):
  `state 'sum(n: int, acc: int) { … }` — every `goto('sum, …)` is checked against
  it (exact for explicit lists and `@`; `*` must cover the declared params).
- **Built-ins are callables (§9.9)**: the function-like instructions are also
  built-in functions — `h = call builtin alloc('v, "v")`,
  `call builtin write(h, 'v, 42)`, `v = call builtin read(h, 'v)`,
  `call builtin drop(h)` — and first-class values: `op = builtin drop; call *op(h)`.
  The old dedicated syntax (`alloc(h, v)`, `drop(h)`, …) remains as sugar.
  Higher-order array built-ins take declared `fn` values:
  `out = call builtin array_filter(a, pred)`,
  `v = call builtin array_find(a, pred)`, `out = call builtin array_sort(a, cmp)`,
  `n = call builtin array_count(a)`; guards support var-to-var numeric
  comparisons (`a < b`) for comparator callbacks.
- **Maps (v0.2.5)**: `alloc(m, map['sym, int])` / `map[string, @Node]` with
  `'sym` or `string` literal/var indexing (`m[k]`, `m[k] = v`, `m[k] = null`),
  `len(m)`, `map_has`, `map_remove`, `map_filter`, `map_find`; maps are `own`
  handles obeying the exact-link `drop` rule. Custom types that declare an
  **index signature** (`type Box = { next: @Box, [key: 'sym]: int }`) can be
  bracket-indexed (`b['val]`, `b[k] = v`, `b['val] = null`) with the
  signature's key/value sorts; types without one reject bracket indexing.
- **Goose-style resizable arrays, `link` guards, numeric grades (v0.2.5)**:
  `T[>..]` / `T[>..<]` with `a.push(v)` / `a.pop()` / `a.len` (growth never
  moves slots, so refs stay stable), `link(x, y, depth)` guards (§8.1: default
  depth 1 is a direct `@T` edge, `depth > 1` bounds hops, `depth <= 0` is
  unbounded reachability),
  and exact-count invariant grades `[h: 2]` (R5). Builtins are callable as
  member methods on their main argument (`a.push(v)`, `a.filter(f)`,
  `m.has(k)`, `h.drop()`). Functions support optional parameters with literal
  defaults with full expressions (`fn f(a: int = 1 + 2 * 3, b: int = call(base, 4))`)
  and named arguments (`call(f, 1, b = call(base, 5))`).
  All user `fn` and built-in calls share one
  dependent-signature checker (`CallSig` / `ParamType`) in the compiler.
- **Declaration-only variables (§9.10)**: `var x: T` declares `x` with a type
  but no value; it must be assigned on every path before any read or
  cross-state `goto` (definite-assignment check, compile-time).
- **Union types and function-signature types**: `int | string` in every type
  position (vars, fn params/returns, state sigs, fields, array elements), and
  `fn name(p: T, …) -> T` (nominal) / `fn(T, …) -> T` (structural) in type
  position. Bare `fn` as a type is a parse error.
- **Functions** are independent of rules: `fn f(p: int) -> int { …; ret v }` with
  `dst = call(f, args)` or `dst = call *cb (args)` where `cb = fn f`. Labels are
  first-class too: `cont = @after; goto *cont`.
- States may be gated by **named paths** (§9.6) — `path 'gate = 'start -> 'mid => 'fin !'err`,
  attached with `state 'fin [on 'gate]` — checked statically over the goto CFG.

Values: `int · float · string · bool · symbol ('name) · @label · fn name · builtin name`.
A successful run prints every variable grouped by state (`state.name = value`;
handles as `own(obj N)` / `ref(obj N)` / `null`).

Full reference in the [language reference](docs/language-reference.md).

## Status

Prototype at **v0.2.5**: static + dynamic checking agree on the test suite (safe
programs run; drop-with-borrow and double-drop are rejected on both layers).
Custom types with nominal subtyping (`type D = B { … }`), ADTs/sum types
(`type Shape = Circle { r: int } | Point`), fixed-size `int`-indexed arrays
`[T; n]`, first-class functions/labels, explicit state priorities, named paths
(§9.6), state-scoped variables (§9.7), one-variable-one-sort (§9.8), the
§9.9 uniform callable surface (built-ins via `call builtin name(…)`, first-class
`builtin name` values, state entry signatures), higher-order array built-ins
(`array_filter` / `array_find` / `array_sort` / `array_count` with `fn` callbacks),
union and function-signature types, §9.10 declaration-only variables (`var x: T`
with definite-assignment checking), and v0.2.5 maps (`map['sym, V]` /
`map[string, V]`) and custom-type index signatures (`[key: 'sym]: V` in the type
declaration enables `b['val]` / `b[k] = v` / `b['val] = null`) are implemented. The
runner executes a flat bytecode IR over an interned (`u32`-id) dense heap
(`src/bytecode.rs`, `src/sym.rs`): no per-step string/clone allocation, O(1)
exact-link `drop` check, semantics and error output unchanged. Comptime dispatch
specialization (`src/compile.rs`) prunes statically false guards and dispatches
directly when one candidate remains. **182 unit tests + 18-case suite + 74 examples**
(27 positive exit 0, 41 `bad-*` exit 1).

Not yet done: machine-checked (Rocq) proof of the core calculus, SMT-inferred loop
invariants, I/O, concurrency, resizable arrays, cycle GC. See §10 of the idea doc
and `docs/language-reference.md` → Known v1 limitations.

## Releases

- **v0.2.5** (2026-12-24) — **maps and symbol/string indexing**: `map['sym, V]`
  and `map[string, V]` with separate key sorts, allocated via
  `alloc(m, map[K, V])`, indexed by `'sym`/`"string"` literals or matching-sort
  vars (`m[k]`, `m[k] = v`, `m[k] = null` deletes), `len(m)`, and built-ins
  `map_has`, `map_remove`, `map_filter`, `map_find` (higher-order over values).
  Maps are `own` handles usable in `var`, fn params/returns and state
  signatures; pointer-valued maps obey the §2 exact-link `drop` rule. Custom
  types can declare an index signature (`[key: 'sym]: V` / `[key: string]: V`)
  that enables bracket indexing (`b['val]`, `b[k] = v`, `b['val] = null`)
  governed by the signature's sorts; named fields stay dot-only and types
  without a signature reject bracket indexing. New examples:
  `map-basics.lb`, `bad-map-key.lb`, `bad-map-value.lb`, `custom-index.lb`,
  `bad-custom-index-field.lb`, plus `grow-array.lb`, `grow-array-ptr.lb`,
  `method-calls.lb`, `link-depth.lb`, `bad-grow-only-pop.lb`,
  `bad-grow-ptr-drop.lb`, `fn-defaults.lb`, `bad-fn-default-order.lb`,
  `bad-fn-named-arg.lb`, `fn-expr-defaults.lb`, `bad-fn-expr-default.lb`, `expr-everywhere.lb`.
  182 tests, 74 examples.
- **v0.2.4** (2026-12-23, retagged) — the v0.2.4 tag now points here (supersedes
  the earlier v0.2.4 commit; includes v0.2.5's §9.10 work):
  - **Higher-order array built-ins**: `array_filter(a, pred)` /
    `array_find(a, pred)` / `array_sort(a, cmp)` / `array_count(a)` take declared
    `fn` values (or first-class `builtin` values via `call *op`); `filter` and
    `sort` return a new fixed-size `[T; n]` array, `count` pairs with `filter`.
    Callbacks are statically kind/arity/sort-checked; numeric guards now accept
    var-to-var comparisons (`a < b`) so comparators can compare two arguments.
  - **Invariant syntax**: the `inv:` prefix inside `[…]` is dropped (canonical
    `rule r [h:own, h:1]` / `while [h:own, h:1] (cond) {…}`; legacy `[inv: …]`
    still accepted). Loop invariant declarations remain optional — inferred from
    the incoming flow.
  - **§9.10 declaration-only variables** (from v0.2.5): `var x: T` with
    definite-assignment checking (must-analysis, union at joins).
  - **Union types and function-signature types**: `T1 | T2 | …` in all type
    positions, plus nominal `fn name(…) -> T` and structural `fn(…) -> T` type
    annotations; bare `fn` in type position is now a parse error.
  - New examples: `array-hof.lb`, `bad-array-hof-callback.lb`,
    `bad-array-hof-signature.lb`, `union-sig.lb`, `bad-union-assign.lb`,
    `bad-bare-fn-type.lb`, `bad-fn-signature.lb`, `var-decl.lb`,
    `bad-var-unassigned.lb`, `bad-var-branch.lb`, `bad-var-goto.lb`,
    `bad-var-redeclare.lb`. 121 tests, 57 examples.
- **v0.2.5** (2026-12-21) — **§9.10 declaration-only variables**: `var x: T`
  declares a variable with a kind/sort but no value (T = the fn-param type set:
  `int|float|string|bool|sym|label|fn|own|ref|const`); one declaration per
  variable. Definite-assignment check (must-analysis, union at joins): a
  declared var must be assigned on every path before any read, before a
  cross-state `goto` (`x`, `*` or `@`), and before the program halts.
  `Declare` is a runtime no-op — the checker is authoritative. New examples:
  `var-decl.lb`, `bad-var-unassigned.lb`, `bad-var-branch.lb`, `bad-var-goto.lb`,
  `bad-var-redeclare.lb`. 104 tests, 50 examples.
- **v0.2.4** (2026-12-21) — **§9.9 uniform callable surface**: the function-like
  instructions (`alloc`, `borrow`, `move`, `drop`, `len`, …) are also built-in
  functions callable via `call builtin name(args)` / `dst = call builtin name(args)`,
  and first-class values (`op = builtin drop; call *op(h)`), statically checked
  against the built-in registry signature (`src/builtins.rs`). States may declare an
  entry-interface signature (`state 'mid(n: int, acc: int) { … }`) that every
  `goto('mid, …)` is checked against (exact for explicit lists and `@`; `*`
  requires the declared params, extras tolerated). `goto`/`ret`/`call` stay special
  instructions; the old dedicated syntax remains as sugar lowering to the same ops.
  New examples: `call-builtin.lb`, `state-signature.lb`, `bad-state-signature.lb`,
  `bad-builtin-kind.lb`. 89 tests, 45 examples.
- **v0.2.3** (2026-12-21) — on top of v0.2.2: `goto('state, *)` sugar passes the
  whole current scope; `goto('state, @)` sugar forwards the same entry interface
  the current state was entered with (both must stand alone). **One variable, one
  sort (§9.8)**: reassigning a var to a different sort, or a join where the same
  var arrives with two different sorts, is a compile error (int/float compatible).
  New examples: `goto-star.lb`, `goto-at.lb`, `bad-goto-star-mix.lb`,
  `bad-goto-at-mix.lb`, `bad-sort-reassign.lb`, `bad-sort-join.lb`. 82 tests,
  41 examples.
- **v0.2.2** (2026-12-18) — **breaking syntax change**: states own their rules and
  priorities (`state 'name { rule … }`); top-level `rule`/`priority` and `at()` in
  guards are gone; state relations become **named paths** (`path 'p = 'a -> 'b => 'fin !'err`,
  attached with `state 'fin [on 'p]`): `->` is dominance, `=>` an allowed-predecessor
  set (union across paths), `!` an exclusion; the entry rule
  `state 'start { rule start { … } }` is required (no more implicit start);
  fn bodies may omit `ret`. **State-scoped variables (§9.7)**:
  `goto('state, x, y)` carries only the listed vars into the target state's entry
  interface — `goto('state)` passes nothing; own handles move (link rewire), values
  copy; literal goto args are parse errors; passing an undefined var or reading a
  var not carried is an error. Final vars print as `state.name = value`.
  74 tests, 35 examples.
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
