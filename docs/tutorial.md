# Tutorial — your first λ-bigraph program

This tutorial builds a small program step by step. Each step is a complete,
runnable `.lb` file; run it with:

```sh
./build.sh                                      # build once
./target/debug/lambda_bigraph run <file>.lb     # from the repo root
```

Positive programs print `static check: OK`, then `dynamic: halted at …`,
then one `state.name = value` line per variable still in scope (value vars
print their value; handle vars print `own(obj N)` / `ref(obj N)` / `null`;
bare `name = value` at the halt states `end`/`done`). Negative programs exit
1 with the static error on stderr.

## Step 1 — the smallest program

```text

state 'init {
  rule init {
    acc = 40; acc += 2; goto(end)
  }

}
```

A program is a list of **states**; each state owns the **rules** that fire when
the program counter is at that state's label. `goto(end)` moves the pc to the
halt label `end`.

- `acc = 40` assigns a literal to a variable.
- `acc += 2` adds a number.
- Output: `acc = Int(42)` (the final value of every variable is printed).

There is no `main`: the program must contain a rule named `start` (inside
`state 'start`) — the runner begins there. It is a parse error if it is
missing.

## Step 2 — guards and branches

Rules sharing one state are selected by their guards. Guards must be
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

(Here the rules are named `big`/`small`, so they keep their own labels. When the rule
name *is* the state's label, a trailing `goto(end)` is implicit — so a one-state
program is just `state 'init { rule init { n = 7 } }`.)

`n = 7`, so `small` fires: `acc = Int(2)`.

§9.8: a variable holds **one sort** in its whole scope — `n = 7; n = "x"` is a
compile error (`bad-sort-reassign.lb`), and so is a join where `n` arrives as
int on one path and string on the other (`bad-sort-join.lb`). int/float are
compatible (`n += 1.5` is fine).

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
(see `examples/call-and-labels.lb`). `call *x` dispatches through a typed
callable value — checked statically against its signature.

## Step 9 — built-ins as callables, and state signatures (§9.9)

The function-like instructions (`alloc`, `write`, `read`, `drop`, …) are also
**built-in functions** you can call through the uniform call syntax, and hold
as first-class values:

```text

state 'start {
  rule start {
    h = call builtin alloc('next, "next,val");   // = alloc(h, next, val)
    call builtin write(h, 'val, 41);             // = h.val = 41
    v = call builtin read(h, 'val);              // = v = h.val
    v = call builtin add(v, 1);                  // = v += 1
    op = builtin drop;                           // first-class built-in value
    call *op(h);                                 // = drop(h) — same safety rules
    goto(end, v)
  }

}
```

Output: `v = Int(42)`. This is `examples/call-builtin.lb`. Both spellings
lower to the *same* internal op, so the exact-link `drop` rule of step 7 is
unchanged. `goto`/`ret`/`call` themselves stay special instructions.

A state can also declare its **entry-interface signature** in its header, and
every `goto` into it is checked against it:

```text

state 'start {
  rule start {
    n = 3; acc = 0;
    goto(mid, n, acc)
  }

}

state 'mid(n: int, acc: int) {
  rule loop {
    when (n > 0) =>
    acc += n; n += -1; goto(mid, @)    // @ forwards the entry interface — matches the sig
  }

  rule fin {
    when (n <= 0) =>
    goto(end, acc)
  }

}
```

Output: `acc = Int(6)` (`examples/state-signature.lb`). Explicit goto lists
and `@` must match the signature exactly (arity, kinds, sorts); `*` must cover
all declared params (extras tolerated). Passing a string where `int` is
declared is a compile error at the `goto` (`examples/bad-state-signature.lb`).

## Step 9b — declaration-only variables (§9.10)

A plain assignment introduces *and* values a variable in one step. `var x: T`
splits the two — it declares `x` with a kind/sort but **no value yet**:

```text

state 'start {
  rule start {
    var x: int;        // declare only — x has sort int but no value
    x = 5;             // now x is assigned
    acc = 0; acc += x; // legal: assigned on this path
    goto(end, acc)
  }

}
```

`T` accepts the same types as fn parameters (`int|float|string|bool|sym|label|
fn|own|ref|const`); one declaration per variable. The checker enforces
**definite assignment** on every path: reading an unassigned declared var,
passing one across a state boundary (`goto(work, x)`, `*`, `@`), or letting
the program halt with one unassigned, is a compile error. A var assigned on
only one `if` branch is still unassigned after the join; a `while` loop may
run zero times. See `examples/var-decl.lb` (accepted, acc = 6) and
`bad-var-unassigned.lb` / `bad-var-branch.lb` / `bad-var-goto.lb` /
`bad-var-redeclare.lb` (rejected). `var` is a runtime no-op — the static
checker is authoritative.

## Step 9c — higher-order array operations

Four built-ins take declared `fn` values as callbacks over fixed-size arrays
`[T; n]` of value elements:

```text

fn is_big(x: int) -> int { if (x > 3) { ret 1 }; ret 0 }
fn cmp_asc(a: int, b: int) -> int {
  if (a < b) { ret -1 };
  if (a > b) { ret 1 };
  ret 0
}

state 'start {
  rule start {
    alloc(a, [int; 5]); a[0] = 7; a[1] = 2; a[2] = 9; a[3] = 1; a[4] = 5;
    f = fn is_big; c = fn cmp_asc;
    out = call builtin array_filter(a, f);  // new array: 7, 9, 5, null, null
    n = call builtin array_count(out);      // 3
    sorted = call builtin array_sort(a, c); // new array: 1, 2, 5, 7, 9
    drop(a); drop(out); drop(sorted);
    goto(end, n)
  }

}
```

`array_find(a, f)` returns the first truthy element (or `null`). Guards now
support var-to-var numeric comparisons (`a < b`), which is what lets `cmp_asc`
compare its two arguments. See `examples/array-hof.lb` (acc = 20).

## Step 9d — union types and function-signature types

Type positions accept unions `T1 | T2 | …` and function-signature types:

```text

fn double(x: int) -> int { ret 2 }

state 'start {
  rule start {
    var u: int | string;               // u = 5 or u = "hi"; u = true is an error
    var f: fn double(x: int) -> int;   // nominal signature
    var g: fn(int) -> int;             // structural signature
    f = fn double; g = fn double;
    acc = call *g(21);
    goto(end, acc)
  }

}
```

Bare `fn` as a type is now an error — use `fn name(…) -> T` or `fn(…) -> T`.
See `examples/union-sig.lb` (acc = 2).

## Step 9e — maps and symbol/string indexing

`map['sym, V]` and `map[string, V]` are dynamically-sized maps with separate
symbol and string key sorts:

```text

state 'start {
  rule start {
    alloc(m, map['sym, int]);
    m['a] = 1; m['b] = 5;
    k = 'b; acc = m[k];                    // 5
    m['a] = null;                          // delete
    n = len(m);                            // 2
    has = call builtin map_has(m, 'b);     // true
    drop(m);
    goto(end, acc)
  }

}
```

Also `map_remove(m, k)`, `map_filter(m, pred)` and `map_find(m, pred)` take
`fn` callbacks like the array operations. See `examples/map-basics.lb`.

Custom types can declare an index signature to enable bracket indexing: with
`type Box = { next: @Box, [key: 'sym]: int }`, `b['val] = 7` and `x = b["val"]`
read/write index-signature entries (named fields like `next` use dot syntax).
See `examples/custom-index.lb`. Goose-style arrays `int[>..]` / `int[>..<]` with `a.push(v)` / `a.pop()` /
`a.len`, member-style builtins (`m.has(k)`, `a.filter(f)`, `h.drop()`),
`link(x, y, depth)` guards and numeric grades `[h: 2]` are covered by
`examples/grow-array.lb`, `examples/method-calls.lb` and
`examples/link-depth.lb`. Default `link(x, y)` is the one-hop `@T` edge from
`x`'s object to `y`'s; `link(x, y, 2)` bounds the path to 2 hops, and
`link(x, y, 0)` asks whether such edges form a path of ≥ 0 hops. Functions can give parameters defaults
(`fn f(a: int, b: int = 2)`) and be called with named arguments
(`call(f, 1, b = 5)`); defaults can be full expressions
(`fn f(a: int = 1 + 2 * 3, b: int = call(base, 4))`) — see
`examples/fn-defaults.lb` and `examples/fn-expr-defaults.lb`.

## Step 10 — subtyping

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

- **Language reference** — `language-reference.md` (full op/guard table incl.
  `call builtin …`, error formats, checker notes, index of all 45 examples).
- **Task recipes** — `guides.md` (dispatch tables, state machines, error
  handling, list/tree patterns, built-in calls).
- **Why it works** — `safety-model.md` (the bigraph model of memory, link
  grades, the exact-link drop rule) and the full design doc
  `../ideas/bigraph-memory-safety.md`.
- **All runnable programs** — `../examples/*.lb` (45 files: 16 positive,
  29 negative).
