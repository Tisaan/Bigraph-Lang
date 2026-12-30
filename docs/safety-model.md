# The safety model — why `drop` cannot go wrong

This explains the mechanism behind the guarantees, in the terms of the design
doc ([`../ideas/bigraph-memory-safety.md`](../ideas/bigraph-memory-safety.md))
but aimed at users of the prototype. Two layers enforce the same property:

> **No dangling references.** Every link that carries an address name also
> carries the `self` port of exactly one live object with that name, and at
> most one `own` port.

## 1. State = bigraph

A program state is a bigraph:

- **Place graph = memory layout**: one `root`, a stack of `frame`s (locals),
  heap `obj`s. A local is `own(x)` (owning handle), `ref(x)` (borrow), or
  `cnst(x)` (data value).
- **Link graph = pointers**: an address is a *name*; a link groups every port
  that references the same target. `links: {x, s, y}` means `own(x)` and
  `ref(y)` both point at the object whose `self` port is `s`.

In the prototype (`src/heap.rs`) this is literally
`Heap { objs, links: Vec<HashSet<Port>>, port_link, … }` with
`Port::{Own, Ref, SelfOf, Field}`.

## 2. The exact-link rule (the core device)

`drop(x)` is the only operation that destroys an object. Its precondition is
**built into pattern matching**: it fires only when the target link is
*exactly* `{own(x), selfOf(s)}`:

```
root( F[own(x)], obj(self: s, …), C )   links: {x, s}      // x is an INNER name:
⇒  root( F[own(x)], C )                 links: {x} {s} removed   // context cannot extend it
```

Because `x` is inner in the redex, the match fails if the link has *any*
extra port. Concretely, all of these block the drop:

| situation | why the link isn't exactly `{own, selfOf}` | example |
|---|---|---|
| live borrow `borrow(y, x)` | `ref(y)` joins the link | `bad-drop-borrow.lb` |
| double drop | after the first drop the link is gone / `own(x)` is null | `bad-double-drop.lb` |
| pointer field `a.next = x` | the `Field(a, next)` port joins the link | `bad-ptr-drop.lb` |
| borrow on *some* incoming path | statically: joined grade = ω | `bad-join-grade.lb` |

Use-after-free and double-free are therefore **unconstructible states**, not
runtime errors that happen to be caught: no reaction rule can produce them.

ADT tags live outside this device: an object's variant tag (`alloc(x, Circle)`)
is immutable heap metadata, not a link port, so it never joins a link and the
exact-link rule above is unchanged by sum types. `x is C` tests the tag at
match time; `match x { … }` is dispatch sugar whose arms are guarded by those
tag tests (z3 proves them pairwise exclusive, and the wildcard arm negates the
named constructors). Exhaustiveness is a static check, not a runtime one: a
match that cannot cover some possible variant is rejected before running.

## 3. The static approximation: link grades

Pattern matching is dynamic; the checker needs the same property *before*
running. It approximates "the link is exactly `{own(x), selfOf}`" with a
**grade** per link, on the chain `0 < 1 < ω`:

- `0` — null (no link),
- `1` — linear: exactly one referencing port (safe to drop),
- `ω` — shared: a borrow or a pointer field is on the link (not safe).

`drop(x)` type-checks only if `grade(x) = 1` **and** `x` is known alive on
*all* incoming paths. The checker computes per-state summaries with a worklist
fixpoint and joins them on a true lattice (grades join = max, alive = keep only
if alive on both, etc.). So a borrow on a single branch raises the joined
grade to ω and a later `drop` is rejected **at compile time**
(`bad-join-grade.lb`), even though at runtime only one path would have taken
the borrow.

## 4. Typed fields: the sort lattice

Custom types (`type T = { f: sort, … }`) add a second static layer: each var
carries a static `Sort`, joined keep-if-equal (mismatch → ⊤). Since `⊤` matches
no field sort, a write like `p.x = s` where `s` is a string on one path and an
int on the other is rejected at compile time (`bad-type-join.lb`) — the checker
must *prove* the sort, it never assumes it. Runtime checks remain as a
backstop when the static sort is ⊤.

## 5. Named paths (§9.6)

On top of per-state guards, states may declare **how they relate to other
states on the goto CFG** through named, reusable **paths** — checked
statically, like the dead-state check:

```
path 'gate  = 'start -> 'mid => 'fin
path 'clean = use 'gate !'err

state 'fin [on 'clean] { ... }
```

- `'a -> 'b` — **dominance**: every path from the entry to `'b` passes through
  `'a` (the target must be entry-reachable, so dead branches can't satisfy it
  vacuously).
- `'a => 'b` — `'a` is a direct predecessor of `'b`. Several paths attached to
  one state union their `=>` sources into that state's allowed-predecessor
  set, which the actual predecessors must equal exactly.
- `!'c` — no entry→endpoint path visits `'c` (the avoidance "not").
- A trailing arrow with no target opens the path (`'a -> 'b =>`); the state
  attaching it with `on` becomes the endpoint.

Violations are compile errors. Indirect jumps (`goto *x`) have no static
target, so when one exists all path checks are skipped — sound (never a false
rejection). Fn bodies live under reserved `__fn_*` labels and are not user
states.

## 6. State-scoped variables (§9.7)

Variables belong to a **state scope**, not to the program. A `goto` into
another state carries only the variables it lists — its entry interface:

```
goto(work)          // nothing crosses; 'work starts with an empty scope
goto(work, n, h)    // n and h cross into 'work
goto(work, *)       // sugar: the whole current scope crosses
goto(work, @)       // sugar: the same entry interface this state was entered with crosses onward
```

- Goto arguments must be **variables** (literals are a parse error) and must
  be **defined in the source state** (otherwise a compile error).
- **Own handles move**: the link is rewired into the target scope and the
  source state loses the binding (no aliasing — the exact-link `drop` rule of
  §2 is preserved across the boundary). **Value variables copy** (plain
  `dst = src` is a copy, `Op::Copy`; ownership moves use `move`).
- Reading a variable that was not carried into the state is an error (static
  or runtime): it does not exist there.
- A `goto` within the **same** state (loop back-edge, or the sugar labels
  `if`/`while`/`match` desugar to) crosses no boundary — the full scope is
  shared. Function bodies have their own scope; `call`/`ret` move values
  across the frame boundary the same way.
- The checker propagates only the listed vars through a cross-state goto
  (the abstract summary is projected onto the interface), so the static
  analysis matches the runtime scoping exactly.

## 7. One variable, one sort (§9.8)

The sort lattice (§4) used to *degrade* silently: a var that was string on one
path and int on another simply became ⊤ at the join, and only the later typed
write was rejected. §9.8 makes the conflict itself a **compile error**:

- reassignment `x = 1; x = "s"` is rejected at the op (`variable 'x' already
  holds sort int — one variable holds one sort (§9.8)`);
- a join where the same var arrives with two different sorts is rejected
  (`variable 's' receives different sorts on different paths …`), even if
  nothing downstream reads it as a typed value.

The numeric family (int / float / the `+=` result `num`) is exempt — an `int`
var may become `float` via `x += 1.5`. ⊤ never conflicts. Handles (own/ref)
are not value sorts and stay governed by the grade/exact-link rules (§2, §3).

## 8. Built-ins as callables and state signatures (§9.9)

The function-like instructions (`alloc`, `borrow`, `move`, `drop`, `len`, …)
are also **built-in functions** with a static signature in the registry
(`src/builtins.rs`): `call builtin drop(h)`, `h = call builtin alloc('v, "v")`.
They lower to the *same* internal ops as the dedicated syntax, so the §2
exact-link drop rule and ownership transfer are unchanged — calling
`builtin drop` on a borrowed handle is refused exactly like `drop(x)`.
A built-in is also a first-class value (`op = builtin drop; call *op(h)`),
checked against the registry signature; `goto`/`ret`/`call` stay special
control-flow instructions.

Higher-order array built-ins (`array_filter`, `array_find`, `array_sort`,
`array_count`) borrow the source array and take a declared `fn` callback; the
checker verifies the callback's kind, arity, parameter sorts and return sort
before the runner ever invokes it in a nested frame, and `filter`/`sort`
allocate a new fixed-size array rather than mutating the source.

A state may declare its entry interface (`state 'mid(n: int, acc: int)`);
every `goto('mid, …)` is then checked against it (exact for explicit lists
and `@`; `*` requires the declared params, extras tolerated), so a mismatched
interface is a compile error rather than a scope violation discovered later.

Union types (`T1 | T2 | …`) are kind-coherent (value sorts or handles) and
narrow the set of values a var, field or array element may hold; operations
requiring a single concrete sort are refused on a union. Nominal
(`fn name(…) -> T`) and structural (`fn(…) -> T`) function-signature types are
checked on assignment and at `call *f(…)`; bare `fn` is no longer a type.

Custom-type bracket indexing (`b['val]`, `b["val"]`) is allowed only on types
that declare an index signature (`[key: 'sym]: V` / `[key: string]: V`); it is
validated against the signature's key and value sorts and reuses the map
entry rules — pointer values join real link edges, so a live entry blocks
`drop(b)` until removed (`b[k] = null`), exactly like maps.

Goose-style grow arrays (`T[>..]` / `T[>..<]`) reuse the same link-edge
discipline: a pointer element is a `Field` port on the target's link, so a
live element blocks `drop` (§2). Growth never moves slots, so refs returned by
`a.push(node)` stay valid across pushes. The link guard `link(x, y, depth)` is pure
reachability over those edges — structural, never SMT. Guard exclusivity
therefore treats non-complementary `link` pairs conservatively (requiring
`priority`), while exact Boolean complements `p` / `!p` are proved exclusive
by propositional logic alone. Recall the §8.1
distinction: **`link(x, y)`** (default depth 1) is the direct one-edge relation
(`x`'s object points at `y`'s object via a single `@T` field; the related
exact-link condition `{own, selfOf}` licenses `drop`), while
**`link(x, y, d)`** with `d > 1` bounds the hop count and `d <= 0` gives its
reflexive-transitive closure (0 or more `@T` field hops). Numeric
grades (`[h: 2]`) are exact-count assertions checked against the {0,1,ω}
lattice. The unified call checker (`Summary::check_call`) applies the link
effect of pointer-valued container writes uniformly across method calls,
`call builtin`, and `call *op` by raising the source handle's grade to ω.

Maps (`map['sym, V]`, `map[string, V]`) are `own` handles with kind-coherent
keys checked statically and at runtime; pointer-valued entries join real
`Field` ports into the map's link, so a live pointer entry blocks `drop(m)`
until removed (`m[k] = null` / `map_remove`). Higher-order map callbacks are
checked like array callbacks.

## 9. Declaration-only variables and definite assignment (§9.10)

`var x: T` declares `x` with a kind/sort but **no value**. The static checker
runs a **definite-assignment must-analysis** over the label fixpoint: a
declared var must be assigned on *every* path before it is read, before it
crosses a state boundary (`goto('s, x)` / `*` / `@`), and before the program
halts with it unassigned. At joins the unassigned set unions — a var assigned
on only one `if` branch, or only inside a `while` body that may run zero
times, is still unassigned afterwards. This closes the "read of a null /
uninitialized handle" hole at compile time: the runtime never sees an
unassigned declared var (the `Declare` instruction itself is a no-op).

## 10. Priorities and exclusivity (§9.5)

Several rules may guard the same state. To keep execution
deterministic, guards on one state must be **mutually exclusive** — proven by
z3 (`guard_i ∧ guard_j` unsat) — **or** disambiguated by an explicit
`priority (a > b > …)` directive inside the state, in which case the earliest true
guard fires and exclusivity is only required within the same priority level
(that's how catch-all rules coexist with specific handlers).

## 11. What is *not* guaranteed (v1 limits)

- No I/O, no concurrency, no resizable arrays (fixed `[T; n]` with `int`
  indices and matcher-enforced bounds is supported), no cycle GC
  (cycles of pointer fields leak — every edge is a link port, so the exact-link
  rule refuses to free them; that's deliberate: freeing would create dangling
  `Field` ports).
- The Rocq machine-checked proof of the core calculus (design doc §10, phase 1)
  is not done yet — the prototype is the executable counterpart, not the proof.

## Further reading

- Design doc with the full calculus and safety theorems:
  [`../ideas/bigraph-memory-safety.md`](../ideas/bigraph-memory-safety.md)
- Prototype reference (ops, guards, errors, checker internals):
  [`language-reference.md`](language-reference.md)
- Hands-on walkthrough: [`tutorial.md`](tutorial.md) · task recipes:
  [`guides.md`](guides.md)
