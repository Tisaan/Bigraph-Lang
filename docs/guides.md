# Guides — task-oriented recipes for λ-bigraph

Each recipe is a self-contained pattern. All snippets are validated against
the prototype (source in `src/`); the referenced `examples/*.lb` files run as-is.
Run any of them with `./target/debug/lambda_bigraph run <file>`.

---

## 1. Dispatch tables (enum-like behavior)

Use a symbol variable + equality guards; the checker proves the guards
exclusive with z3:

```text
rule start {
  when => mode = 'fast; goto(work)
}
rule fast_path { when at(work) && mode == 'fast => acc = 1 }
rule slow_path { when at(work) && mode != 'fast => acc = 2 }
```

See `examples/dispatch.lb` (all value sorts in guards).

## 2. Catch-all / default handler (priorities)

When a fallback overlaps the specific cases and z3 can't prove disjointness,
use a `priority` directive (§9.5):

```text
priority work: specific > fallback

rule specific { when at(work) && n == 1 => acc = 10 }
rule fallback { when at(work)            => acc = 99 }   // implicit goto(end)
```

`specific` fires when its guard holds; otherwise `fallback`. See
`examples/priority-catchall.lb` (acc = 10, not 99). Same-level overlaps are
still rejected: `examples/bad-priority-overlap.lb`.

## 3. State machines

States = labels; transitions = rules with guards on state variables:

```text
rule start  { when => state = 'idle;  goto(loop) }
rule run    { when at(loop) && state == 'idle  => state = 'busy;  goto(loop) }
rule stop   { when at(loop) && state == 'busy  => state = 'done;  goto(end) }
rule idle   { when at(loop) && state == 'done  => acc = 0 }
```

Rules sharing `at(loop)` must have exclusive guards (or priorities) — here
the `state == …` equalities are provably disjoint by z3.

### 3b. Declaring state relationships (§9.6)

If a state must only be reachable *through* another, declare it — the checker
verifies it over the goto CFG and rejects violations at compile time:

```text
state fin { after: mid; not: err }   // every path to fin passes mid; none visits err
```

See `examples/state-relations.lb` (accepted) and `examples/bad-state-after.lb` /
`bad-state-not.lb` (rejected). Indirect jumps (`goto *x`) make the check
conservative: they count as edges to every declared state.

## 4. Error handling without exceptions

Model errors as a value + a guarded handler (with priority if needed):

```text
priority handle: on_error > ok

rule ok       { when at(handle) && err == 0    => acc = 42 }
rule on_error { when at(handle)               => acc = -1 }
```

## 5. Linked list / tree traversal (ownership walk)

Pointer fields are real link edges; move along them and drop the tail:

```text
type List = { next: @List, val: int }

rule sum {
  when at(sum) && h.next != null
  => acc += h.val; h = move h.next; goto(sum)
}
rule tail {
  when at(sum) && h.next == null
  => acc += h.val; drop(h); goto(end)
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
rule bad {
  when => alloc(h, v); borrow(r, h); drop(h)   // rejected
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
rule init {
  when
  => cb = fn helper; cont = @after;
     acc = call(helper, 41); acc = call *cb (acc); goto *cont
}
rule after { when => goto(end) }
```

Functions are independent of rules (no `at()` precondition). Calls pass
arguments and bind results (`dst = call(...)`); `ret v` returns to the caller.
`call *x` dispatches through a typed function value. See
`examples/call-and-labels.lb`, `examples/fn-value.lb`.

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
| final state of the program | after `dynamic: halted at …`, every top-level variable is printed (`name = value`; handles as `own(obj N)` / `ref(obj N)` / `null`) |

## 11. Checklist before a program passes the checker

1. Every `at(l)` label is targeted somewhere (dead-state check).
2. Rules on one label: guards pairwise exclusive (z3) **or** separated by
   `priority`.
3. Every `drop(x)`: `x` allocated, grade exactly 1, alive on all paths, and no
   live borrow / pointer field on its link.
4. Every typed-field write has a provable sort (not ⊤) and a matching pointee
   type for `@T` fields.
5. `call`/`goto *x` targets exist and hold the right kind (fn / label).
6. `state a { after: b; not: c }` relations hold over the goto CFG (§9.6).
