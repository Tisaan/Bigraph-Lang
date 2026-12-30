# Guides — task-oriented recipes for λ-bigraph

Each recipe is a self-contained pattern. All snippets are validated against
the prototype (source in `src/`); the referenced `examples/*.lb` files run as-is.
Run any of them with `./target/debug/lambda_bigraph run <file>`.

---

## 1. Dispatch tables (enum-like behavior)

Use a symbol variable + equality guards; the checker proves the guards
exclusive with z3:

```text

state 'start {
  rule start {
    mode = 'fast; goto(work, mode)
  }

}

state 'work {
  rule fast_path {
    when (mode == 'fast) =>
    acc = 1
  }

  rule slow_path {
    when (mode != 'fast) =>
    acc = 2
  }

}
```

See `examples/dispatch.lb` (all value sorts in guards).

## 2. Catch-all / default handler (priorities)

When a fallback overlaps the specific cases and z3 can't prove disjointness,
use a `priority` directive (§9.5):

```text

state 'start {
  rule start {
    n = 1; goto(work, n)
  }

}

state 'work {
  priority (specific > fallback)
  rule specific {
    when (n == 1) =>
    acc = 10
  }

  rule fallback {
    acc = 99
  }

}
```

`specific` fires when its guard holds; otherwise `fallback`. See
`examples/priority-catchall.lb` (acc = 10, not 99). Same-level overlaps are
still rejected: `examples/bad-priority-overlap.lb`.

## 3. State machines

States = labels; transitions = rules with guards on state variables:

```text

state 'start {
  rule start {
    state = 'idle;  goto(loop, state)
  }

}

state 'loop {
  rule run {
    when (state == 'idle) =>
    state = 'busy;  goto(loop, state)
  }

  rule stop {
    when (state == 'busy) =>
    state = 'done;  goto(end)
  }

  rule idle {
    when (state == 'done) =>
    acc = 0
  }

}
```

Rules sharing one state must have exclusive guards (or priorities) — here
the `state == …` equalities are provably disjoint by z3. Remember §9.7:
`goto(loop, state)` carries `state` into `'loop`; `goto(loop, *)` would pass
the whole scope; `goto(loop, @)` forwards the entry interface onward.

### 3b. Declaring named paths (§9.6)

If a state must only be reachable through another — or never via some
error state — declare a **named path** at top level and attach it with
`on` in the state header. The checker verifies every link over the goto
CFG and rejects violations:

```
path 'gate  = 'start -> 'mid => 'fin   // mid dominates fin; mid is fin's only predecessor
path 'clean = use 'gate !'err          // ...and no path to fin visits 'err

state 'fin [on 'clean] { ... }
```

- `'a -> 'b` dominance, `'a => 'b` direct predecessor, `!'c` exclusion.
- Several `on` paths on one state union their `=>` sources into an
  allowed-predecessor set (multi-entry gate).
- A trailing `=>` with no target is an open path; the attaching state
  is its endpoint.

See `examples/state-relations.lb` (accepted) and `examples/bad-state-after.lb` /
`bad-state-not.lb` (rejected). If any rule uses `goto *x`, path checks are
skipped (conservative — never a false rejection).

### 3c. Entry-interface signatures (§9.9)

Declare the params a state expects in its header —
`state 'mid(n: int, acc: int) { … }` — and every `goto('mid, …)` is checked
against it: explicit lists and `@` match exactly (arity, kinds, sorts);
`*` must cover all declared params (extras tolerated). A mismatch is a
compile error at the goto:

```
state 'mid(n: int, acc: int) {
  rule loop {
    when (n > 0) =>
    acc += n; n += -1; goto(mid, @)     // @ forwards the entry interface — matches the sig
  }
  rule fin {
    when (n <= 0) =>
    goto(end, acc)
  }
}
```

See `examples/state-signature.lb` (accepted, acc = 6) and
`examples/bad-state-signature.lb` (string passed where `int` is declared).

### 3d. Declaration-only variables (§9.10)

`var x: T` declares a variable with a kind/sort but no value
(`T` = fn-param types: `int|float|string|bool|sym|label|fn|own|ref|const`).
One declaration per variable. The checker enforces **definite assignment**:
assign the var on *every* path before reading it, before passing it across a
state boundary (`goto('s, x)` / `*` / `@`), and before halting. At joins the
unassigned set unions — one `if` branch assigning is not enough, and a
`while` may run zero times. `var` is a runtime no-op; the checker is
authoritative.

```
var x: int;
x = 5;        // required before any read of x
acc = 0; acc += x;
```

See `examples/var-decl.lb` (accepted) and `examples/bad-var-unassigned.lb`,
`bad-var-branch.lb`, `bad-var-goto.lb`, `bad-var-redeclare.lb` (rejected).

## 4. Error handling without exceptions

Model errors as a value + a guarded handler (with priority if needed):

```text

state 'handle {
  priority (on_error > ok)
  rule ok {
    when (err == 0) =>
    acc = 42
  }

  rule on_error {
    acc = -1
  }

}
```

## 5. Linked list / tree traversal (ownership walk)

Pointer fields are real link edges; move along them and drop the tail:

```text

type List = { next: @List, val: int }

state 'start {
  rule start {
    acc = 0; alloc(h, List); goto(sum, acc, h)
  }

}

state 'sum {
  rule sum {
    when (h.next != null) =>
    acc += h.val; h = move h.next; goto(sum, acc, h)
  }

  rule tail {
    when (h.next == null) =>
    acc += h.val; drop(h); goto(end, acc)
  }

}
```

Full program: `examples/typed-list.lb`. Rules: read pointer fields with
`y = x.f` (yields a `ref`), write with `x.f = y`, clear with `x.f = null`,
multi-hop with `h.next.val`.

## 6. Borrows and why drop needs grade 1

`borrow(y, x)` (or `y = &x`) shares x's link → grade ω. While any borrow (or
any `obj.f` pointer field) is on the link, `drop(x)` is refused — statically
and at runtime:

```text

state 'bad {
  rule bad {
    alloc(h, v); borrow(r, h); drop(h)   // rejected
  }

}
```

See `examples/bad-drop-borrow.lb`, `bad-double-drop.lb`,
`bad-ptr-drop.lb`, `bad-join-grade.lb` (a borrow on *one* incoming path
poisons the join → drop after the join is rejected statically).

## 7. Custom types, subtyping, typed fields

```text
type B = { v: int }
type D = B { extra: string }        // D <: B (transitive)
type Holder = { next: @B }
```

- `alloc(x, T)` allocates a `T`; fields of `D` include inherited `v` plus `extra`.
- `h.next = d` with `d : D` is accepted because `D <: B` (`examples/subtype.lb`);
  an unrelated type is rejected statically (`bad-subtype.lb`).
- Data-field writes are sort-checked **at compile time**: `p.x = "nope"` into
  an `int` field is rejected before running (`bad-type-write.lb`); a var whose
  sort is ⊤ at a join is also rejected (`bad-type-join.lb`).
- Cyclic `extends` is rejected (`bad-subtype-cycle.lb`).
- ADTs: `type Shape = Circle { r: int } | Point`, `alloc(x, Circle)`,
  `x is Circle` guards, statically-exhaustive `match`, `@Shape` width
  subtyping (`examples/adt-shapes.lb` and the `bad-adt-*.lb` negatives).
- Arrays: `alloc(a, [int; 4])`, `v = a[i]`, `a[i] = v`, `a[i] = null`
  (pointer arrays), `n = len(a)` — int indices only, matcher-enforced bounds
  (`examples/array-basics.lb`).

## 8. Functions, labels, and built-ins as callables

```text

fn helper(n: int) -> int { n += 1; ret n }

state 'init {
  rule init {
    cb = fn helper; cont = @after;
    acc = call(helper, 41); acc = call *cb (acc); goto *cont
  }

}

// note: `goto *cont` is indirect — it carries no variables (§9.7), so 'after
// starts with an empty scope.

state 'after {
  rule after {
    goto(end)
  }

}
```

Functions are independent of rules (no precondition on the pc). Calls pass
arguments and bind results (`dst = call(...)`); `ret v` returns to the caller.
`call *x` dispatches through a typed callable value. See
`examples/call-and-labels.lb`, `examples/fn-value.lb`.

**§9.9 — built-ins are callables too.** The function-like instructions are
registered built-ins (`src/builtins.rs`) callable through the uniform call
syntax, and holdable as first-class values:

```text

h = call builtin alloc('next, "next,val");   // = alloc(h, next, val)
call builtin write(h, 'val, 41);             // = h.val = 41
v = call builtin read(h, 'val);              // = v = h.val
v = call builtin add(v, 1);                  // = v += 1
n = call builtin len(a);                     // = n = len(a)
call builtin drop(h);                        // = drop(h) — same exact-link rule
op = builtin drop; call *op(h);              // first-class built-in value
```

Both spellings lower to the same internal op, so ownership and the §2
drop rule are unchanged. `goto`/`ret`/`call` stay special instructions.

**Higher-order array built-ins.** `array_filter(a, pred)`, `array_find(a, pred)`,
`array_sort(a, cmp)` and `array_count(a)` take declared `fn` values over
fixed-size arrays `[T; n]` (data elements):

```text
fn is_big(x: int) -> int { if (x > 3) { ret 1 }; ret 0 }
fn cmp_asc(a: int, b: int) -> int {
  if (a < b) { ret -1 };
  if (a > b) { ret 1 };
  ret 0
}
f = fn is_big; out = call builtin array_filter(a, f);   // new [T; n] array
n = call builtin array_count(out);                       // kept count
c = fn cmp_asc; sorted = call builtin array_sort(a, c); // new sorted [T; n]
```

`filter`/`sort` allocate a **new** array of the same shape and borrow `a`
(they never consume it); `filter` packs kept elements from index 0 and leaves
trailing slots empty (`null`). Guards accept var-to-var numeric comparisons
(`a < b`) so comparator fns can compare two arguments. Callback kind, arity,
parameter sorts and return sort are statically checked (also when called via
`bf = builtin array_filter; call *bf(a, f)`). See `examples/array-hof.lb`,
`examples/bad-array-hof-callback.lb`, `examples/bad-array-hof-signature.lb`.
`call *x` on a non-callable is rejected statically
(`examples/bad-builtin-kind.lb`). Full example: `examples/call-builtin.lb`
(acc = 42).

**§9.10 — declaration-only variables.** `var x: T` declares `x` with a
kind/sort but no value (one declaration per var; T = fn-param types). The
checker enforces definite assignment on every path: assign before any read,
before a cross-state `goto` (`x`, `*`, `@`), and before halting. At joins the
unassigned set unions, so one `if` branch is not enough and a `while` may run
zero times. `var` is a runtime no-op — the static checker is authoritative.
See `examples/var-decl.lb`, `examples/bad-var-unassigned.lb`,
`examples/bad-var-branch.lb`, `examples/bad-var-goto.lb`,
`examples/bad-var-redeclare.lb`.

### 8b. Union types and function-signature types

Every type position accepts unions `T1 | T2 | …` (value sorts only, or handle
kinds only) and function-signature types:

```
var u: int | string;                  // u = 5; u = "hi"; u = true → error
var f: fn double(x: int) -> int;      // nominal: exact declared fn
var g: fn(int) -> int;                // structural: any matching fn signature
g = fn double; r = call *g(21);
```

Bare `fn` is no longer a type — write `fn name(…) -> T` or `fn(…) -> T`.
Union-typed vars/fields/arrays reject values outside the union statically and
at runtime. See `examples/union-sig.lb`, `examples/bad-union-assign.lb`,
`examples/bad-bare-fn-type.lb`, `examples/bad-fn-signature.lb`.

### 8c. Maps (v0.2.5)

`map[K, V]` with `K` = `'sym` or `string` (separate key sorts):

```
alloc(m, map['sym, int]);
m['a] = 1; m['b] = 5;
k = 'a; v = m[k];                          // index by literal or matching-sort var
m['a] = null;                              // delete
n = len(m);
has = call builtin map_has(m, 'b);
call builtin map_remove(m, 'b);
f = fn big;
out = call builtin map_filter(m, f);       // new map of same key/value sorts
found = call builtin map_find(m, f);       // first matching value or null
drop(m); drop(out);
```

Values can be data sorts, unions or `@T` pointers; maps are `own` handles
obeying the exact-link drop rule. See `examples/map-basics.lb`,
`examples/bad-map-key.lb`, `examples/bad-map-value.lb`.

Custom types can also declare an **index signature** — `[key: 'sym]: V` or
`[key: string]: V` — which enables bracket indexing: for
`type Box = { next: @Box, [key: 'sym]: int }`, `b['val] = 7`, `x = b["val"]` and
`b['val] = null` read/write/delete index-signature entries governed by the
signature's sorts (named fields like `next` still use dot syntax). A type
without an index signature rejects bracket indexing entirely. See
`examples/custom-index.lb`, `examples/bad-custom-index-field.lb`.

Goose-style grow-only / grow-shrink arrays `T[>..]` / `T[>..<]` with member
methods (`a.push(v)`, `a.pop()`, `a.len`), member-style builtins on all values
(`m.has(k)`, `a.filter(f)`, `h.drop()`), the `link(x, y, depth)` guard,
and numeric invariant grades `[h: 2]` are also in v0.2.5 — see
`examples/grow-array.lb`, `examples/method-calls.lb`, `examples/link-depth.lb`.

Functions may declare literal defaults on trailing parameters
(`fn f(a: int, b: int = 2)`) and be called with named arguments
(`call(f, 1, b = 5)`), mixing positional and named forms — see
`examples/fn-defaults.lb`, `examples/fn-expr-defaults.lb` (full expression
defaults), `examples/bad-fn-default-order.lb`,
`examples/bad-fn-named-arg.lb`.

Recall §8.1: `link(x, y)` is the underlying one-hop edge (`x` points directly
at `y`'s object, the exact-link condition checked by `drop`), while
`depth <= 0` is its reflexive-transitive closure over `@T` fields (and
`depth > 1` bounds the hop count). All `fn`
and built-in calls are checked against dependent parameter types (`CallSig`),
so argument sorts and §2 link effects are validated uniformly.

## 9. Control flow with `if` / `while` sugar

```text
while (n > 0) { acc += 1; n += -1 };
if (acc == 3) { flag = 'yes } else { flag = 'no };
```

Pure syntax: `sugar.rs` expands to guarded rules before checking. The `[…]`
invariant on a `while` (`while [h:own, h:1] (cond) {…}`) is optional — omit it
and the kinds/grades are inferred from the incoming flow (legacy `[inv: …]`
still accepted). See `examples/sugar-if-while.lb`.

## 10. Debugging and diagnostics

| what | how |
|---|---|
| see each executed op | `LB_TRACE=1 ./target/debug/lambda_bigraph run f.lb` |
| see the desugared rules (after `if`/`while` expansion) | `LB_DUMP=1 …` |
| static error format | `rule <name> (at <label>, op #<i> <Op>): <reason>` — e.g. `drop(h): link grade is ω (shared), need exactly 1` |
| runtime error format | `at pc=(<label>,<opidx>) in rule '<name>' op <Op>: <reason>` |
| parse error format | `line L, col C: <what was expected>, got <token>` |
| dead states | any state never targeted by goto/fn/`@label` is a compile error (`examples/bad-dead-state.lb`) |
| final state of the program | after `dynamic: halted at …`, every variable is printed grouped by state (`state.name = value`, bare `name = value` at `end`/`done`; handles as `own(obj N)` / `ref(obj N)` / `null`) (§9.7) |

## 11. Checklist before a program passes the checker

1. Every state label is targeted somewhere (dead-state check).
2. Rules on one state: guards pairwise exclusive (z3) **or** separated by
   `priority`.
3. Every `drop(x)` (or `call builtin drop(x)`): `x` allocated, grade exactly
   1, alive on all paths, and no live borrow / pointer field on its link.
4. Every typed-field write has a provable sort (not ⊤) and a matching pointee
   type for `@T` fields.
5. `call`/`goto *x`/`call *x` targets exist and hold the right kind (fn /
   label / builtin — `x = fn f` or `x = builtin drop` first).
6. Every `var x: T` is assigned on every path before it is read, passed
   across a state boundary, or left unassigned at halt (§9.10) — one `if`
   branch or a maybe-zero-trip `while` body does not count.
6. Every `path`/`on` assertion holds over the goto CFG (§9.6).
7. Every cross-state `goto('s, …)` lists only variables defined in the source
   state, and the target state only reads variables it received (§9.7) — or
   use `goto('s, *)` to pass the whole current scope, or `goto('s, @)` to
   forward the same entry interface (both must stand alone).
8. Every variable holds one sort in its whole scope: no reassignment to a
   different sort, and no join where the same var arrives with two different
   sorts (§9.8). The numeric family (int/float) is exempt.
9. If the target state declares an entry signature
   (`state 's(n: int, acc: int)`), the goto matches it exactly (lists/`@`)
   or covers it (`*`) (§9.9).
