# Tutorial — your first λ-bigraph program

This tutorial builds a small program step by step. Each step is a complete,
runnable `.lb` file; run it with:

```sh
./build.sh                                      # build once
./target/debug/lambda_bigraph run <file>.lb     # from the repo root
```

Positive programs print `static check: OK`, then `dynamic: halted at …`,
then one `name = value` line per top-level variable still in scope (value vars
print their value; handle vars print `own(obj N)` / `ref(obj N)` / `null`).
Negative programs exit 1 with the static error on stderr.

## Step 1 — the smallest program

```text

state 'init {
  rule init {
    acc = 40; acc += 2; goto(end)
  }

}
```

A program is a list of **rules**. `at(label)` in a guard is the program
counter: the rule fires when the pc is at that label. `goto(end)` moves the
pc; `end` is the implicit halt label.

- `acc = 40` assigns a literal to a variable.
- `acc += 2` adds a number.
- Output: `acc = Int(42)` (the final value of every top-level variable is
  printed).

There is no `main`: the program must contain a rule named `start` (inside
`state 'start`) — the runner begins there. It is a parse error if it is
missing.

## Step 2 — guards and branches

Rules sharing one `at(label)` are selected by their guards. Guards must be
**mutually exclusive** (the checker proves it with z3) **or** separated by a
`priority` directive (see step 6):

```text

state 'init {
  rule init {
    n = 7; goto(work, n)
  }

}

state 'work {
  rule big {
    when (n > 10) =>
    acc = 1; goto(end)
  }

  rule small {
    when (n <= 10) =>
    acc = 2; goto(end)
  }

}
```

§9.7: `goto(work, n)` carries `n` into `'work` — `goto(work)` alone would pass
nothing and `n` would not exist in `'work` (a compile error if a rule reads
it). `goto(work, *)` is sugar for passing the whole current scope at once,
and `goto(work, @)` forwards the same entry interface the current state was
entered with (see `examples/goto-star.lb`, `examples/goto-at.lb`).

(Here the rules are named `big`/`small`, so they keep `at(work)`. When the rule
name *is* the label, `at(...)` can be dropped — and a trailing `goto(end)`
is implicit — so a one-state program is just `rule work { when n > 10 => acc = 1 }`.)

`n = 7`, so `small` fires: `acc = Int(2)`.

§9.8: a variable holds **one sort** in its whole scope — `n = 7; n = "x"` is a
compile error (`bad-sort-reassign.lb`), and so is a join where `n` arrives as
int on one path and string on the other (`bad-sort-join.lb`). int/float are
compatible (`n += 1.5` is fine).

Sugar: when the `at(...)` label equals the rule name it can be omitted, and a
trailing `goto(end)` can be dropped (a rule without one halts at `end`
implicitly). So a single-rule program shrinks to:

```text

state 'init {
  rule init {
    n = 7
  }

}
```

Guard forms: `x == null` / `x != null`, numeric comparisons
(`x < n`, `x <= n`, `x > n`, `x >= n`), and equality with any literal
(`x == 42`, `s == "hi"`, `b == true`, `mode == 'fast`). A bare `=` is
assignment (in effects), never equality.

## Step 3 — `if` / `while` sugar

`if` and `while` desugar to guarded rules (they are pure syntax — see
`sugar.rs`), so you can write them directly inside an effect:

```text

state 'init {
  rule init {
    n = 3;
    acc = 0;
    while (n > 0) {
    acc += 1;
    n += -1;          // no '-=' op: add a negative number
    };
    if (acc == 3) { flag = 'yes } else { flag = 'no };
    goto(end)
  }

}
```

Output: `acc = Int(3)`. This is `examples/sugar-if-while.lb` — `if`/`while`
desugar to plain guarded rules before checking, so their semantics is exactly
the rule semantics of step 2.

## Step 4 — objects, fields, and the bigraph heap

`alloc(x, f1, f2, …)` allocates an object with fields and makes `x` the owning
handle. Fields hold real values:

```text

state 'init {
  rule init {
    alloc(p, x, y);
    p.x = 3;
    p.y = 4;
    acc = 0;
    acc += p.x;      // field read in an expression: acc = 3
    acc += p.y;      // acc = 7
    drop(p);
    goto(end)
  }

}
```

Output: `acc = Int(7)`. To read a field into a variable: `r = p.x`.

`drop(p)` frees the object — and it is **only legal when nothing else
references it** (see step 7). Here nothing does, so it succeeds.

## Step 5 — linked lists with pointer fields

With a **custom type**, a field declared `@T` is a *pointer*: a real edge in
the link graph.

```text

type List = { next: @List, val: int }

state 'init {
  rule init {
    alloc(h, List); h.val = 3;
    alloc(t, List); t.val = 2; h.next = t;
    alloc(u, List); u.val = 1; t.next = u; u.next = null;
    acc = 0;
    goto(sum, acc, h)
  }

}

state 'sum {
  rule sum {
    when (h.next != null) =>
    acc += h.val; h = move h.next; goto(sum, acc, h)   // walk the list
  }

  rule tail {
    when (h.next == null) =>
    acc += h.val; drop(h)                      // last node: free it; implicit goto(end)
  }

}
```

This is `examples/typed-list.lb`, which prints `acc = Int(5)`. The loop
`sum` fires while `h.next != null`, doing `acc += h.val; h = move h.next`
each time, so it adds 3 then 2 (and moves past both); when `h` is the last
node, `h.next == null` and the `tail` rule fires, adding the final node's
value and dropping it. (Trace with `LB_TRACE=1` to watch the
`AddFieldConst`/`MoveField`/`Goto` steps — that trace *is* the semantics.)
Key mechanics:

- `h.next = t` joins the field port into `t`'s link — `h.next != null` guards
  work because the edge is real.
- `h = move h.next` moves ownership along the edge (the classic list walk).
- `drop(h)` on the last node is legal because its link is exactly
  `{own(h), selfOf}`.
- Data-field writes are **sort-checked at compile time**: `h.val = "oops"`
  is rejected statically (try `examples/bad-type-write.lb`).

## Step 6 — priorities: catch-all rules

When two guards overlap and z3 cannot prove them disjoint, declare a
priority instead:

```text

state 'work {
  priority (specific > fallback)
  rule specific {
    when (n == 1) =>
    acc = 10; goto(end)
  }

  rule fallback {
    acc = 99
  }

}

state 'init {
  rule init {
    n = 1; goto(work, n)
  }

}
```

`specific` fires first, so `acc = Int(10)`. Without the `priority` line the
checker rejects the overlap (`examples/bad-priority-overlap.lb`). Exclusivity
is only required between rules at the *same* priority level.

## Step 7 — why `drop` is safe (the core idea)

`drop(x)` only fires when the target link is **exactly** `{own(x), selfOf(s)}`
— enforced by pattern matching at runtime, and approximated statically by a
link grade (1 = linear, ω = shared):

- `borrow(y, x)` puts a second port on x's link → grade becomes ω →
  `drop(x)` is rejected, statically *and* at runtime
  (`examples/bad-drop-borrow.lb`).
- Dropping twice → the link no longer exists → rejected
  (`examples/bad-double-drop.lb`).
- If another object's field points at `x` (`a.next = x`), that `Field` port
  is on the link → `drop(x)` is refused (`examples/bad-ptr-drop.lb`).
- Even across a join: if *any* incoming path borrowed `h`, the joined grade
  is ω and a later `drop(h)` is rejected statically
  (`examples/bad-join-grade.lb`).

Use-after-free and double-free are therefore **unconstructible**, not merely
detected.

## Step 8 — functions and first-class values

```text

fn helper(n: int) -> int {
  n += 1;
  ret n                    // result goes to the caller's destination
}

state 'init {
  rule init {
    cb = fn helper;          // first-class function value
    acc = call(helper, 41);  // direct call with an argument
    acc = call *cb (acc);    // call through the variable
    goto(end)
  }

}
```

Labels are first-class too: `cont = @after; …; goto *cont`
(see `examples/call-and-labels.lb`).

§9.9 (v0.2.4): built-ins are callables too — `op = builtin drop; call *op(h)`
works like `cb = fn helper; call *cb (x)`, and `h = call builtin alloc(...)`,
`call builtin drop(h)` spell the usual instructions as calls. A state can declare
its entry signature (`state 'mid(n: int, acc: int) { … }`), checked at every
goto into it (see `examples/call-builtin.lb`, `examples/state-signature.lb`).

## Step 9 — subtyping

```text

// D extends B: D <: B

type B = { v: int }
type D = B { extra: string }
type Holder = { next: @B }

state 'init {
  rule init {
    alloc(h, Holder);
    alloc(d, D);
    h.next = d;               // OK: D <: B
    d.v = 7;                  // inherited field
    goto(end)
  }

}
```

See `examples/subtype.lb`; `examples/bad-subtype.lb` shows the rejected
case (assigning an unrelated type to a `@B` field).

## Where to go next

- **Language reference** — `language-reference.md` (full op/guard table, error
  formats, checker notes).
- **Task recipes** — `guides.md` (dispatch tables, state machines, error
  handling, list/tree patterns).
- **Why it works** — `safety-model.md` (the bigraph model of memory, link
  grades, the exact-link drop rule) and the full design doc
  `../ideas/bigraph-memory-safety.md`.
- **All runnable programs** — `../examples/*.lb` (32 files:
  positive + negative).
