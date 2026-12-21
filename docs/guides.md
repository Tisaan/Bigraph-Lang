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

// implicit goto(end)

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

Rules sharing `at(loop)` must have exclusive guards (or priorities) — here
the `state == …` equalities are provably disjoint by z3.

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

## 8. Functions and first-class labels/fns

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

Functions are independent of rules (no `at()` precondition). Calls pass
arguments and bind results (`dst = call(...)`); `ret v` returns to the caller.
`call *x` dispatches through a typed callable value. See
`examples/call-and-labels.lb`, `examples/fn-value.lb`.

§9.9 (v0.2.4): the function-like instructions are also **built-ins** callable
the same way — `h = call builtin alloc('next, "next,val")`,
`call builtin write(h, 'val, 41)`, `v = call builtin read(h, 'val)`,
`call builtin drop(h)` — and a built-in can be held as a first-class value:
`op = builtin drop; call *op(h)`. A state may declare its entry-interface
signature, `state 'mid(n: int, acc: int) { … }`, which every `goto('mid, …)`
is checked against (see `examples/call-builtin.lb`, `examples/state-signature.lb`).

## 9. Control flow with `if` / `while` sugar

```text
while (n > 0) { acc += 1; n += -1 };
if (acc == 3) { flag = 'yes } else { flag = 'no };
```

Pure syntax: `sugar.rs` expands to guarded rules before checking. `inv:` on
a `while` is optional (inferred). See `examples/sugar-if-while.lb`.

## 10. Debugging and diagnostics

| what | how |
|---|---|
| see each executed op | `LB_TRACE=1 ./target/debug/lambda_bigraph run f.lb` |
| see the desugared rules (after `if`/`while` expansion) | `LB_DUMP=1 …` |
| static error format | `rule <name> (at <label>, op #<i> <Op>): <reason>` — e.g. `drop(h): link grade is ω (shared), need exactly 1` |
| runtime error format | `at pc=(<label>,<opidx>) in rule '<name>' op <Op>: <reason>` |
| parse error format | `line L, col C: <what was expected>, got <token>` |
| dead states | any `at(l)` never targeted by goto/fn/`@label` is a compile error (`examples/bad-dead-state.lb`) |
| final state of the program | after `dynamic: halted at …`, every variable is printed grouped by state (`state.name = value`, bare `name = value` at `end`/`done`; handles as `own(obj N)` / `ref(obj N)` / `null`) (§9.7) |

## 11. Checklist before a program passes the checker

1. Every `at(l)` label is targeted somewhere (dead-state check).
2. Rules on one label: guards pairwise exclusive (z3) **or** separated by
   `priority`.
3. Every `drop(x)`: `x` allocated, grade exactly 1, alive on all paths, and no
   live borrow / pointer field on its link.
4. Every typed-field write has a provable sort (not ⊤) and a matching pointee
   type for `@T` fields.
5. `call`/`goto *x` targets exist and hold the right kind (fn / label).
6. Every `path`/`on` assertion holds over the goto CFG (§9.6).
7. Every cross-state `goto('s, …)` lists only variables defined in the source
   state, and the target state only reads variables it received (§9.7) — or
   use `goto('s, *)` to pass the whole current scope, or `goto('s, @)` to
   forward the same entry interface (both must stand alone).
8. Every variable holds one sort in its whole scope: no reassignment to a
   different sort, and no join where the same var arrives with two different
   sorts (§9.8). The numeric family (int/float) is exempt.
