# λ-bigraph prototype

A working prototype of the ideas in [`../ideas/bigraph-memory-safety.md`](../ideas/bigraph-memory-safety.md):
a rule-based language where **program state is a bigraph** (place graph = memory layout,
link graph = pointers) and **memory safety is enforced by pattern matching** —
a `drop` only fires when the target link is *exactly* `{own(x), selfOf(s)}`, so
use-after-free and double-free are unconstructible, statically *and* dynamically.

Current version: **v0.2.4** (see [`../CHANGELOG.md`](../CHANGELOG.md)).

## Build & run

```sh
./build.sh                 # builds and runs the built-in test suite (18 cases)

# run a single example file (after build):
./target/debug/lambda_bigraph run examples/list-sum.lb        # ok
./target/debug/lambda_bigraph run examples/bad-drop-borrow.lb  # rejected, exit 1
```

Positive examples exit 0 and then print one `state.name = value` line per variable
still in scope (sorted by name; handle vars show `own(obj N)` / `ref(obj N)` /
`null`). The `bad-*.lb` files (29 of them) are negative tests and exit 1 with the
static error on stderr. New here? See the [tutorial](tutorial.md), [guides](guides.md),
and the [safety model](safety-model.md) in this directory.

Z3 is taken from the Python `z3-solver` wheel (`pip install z3-solver`); `build.sh` wires
headers + dylib automatically. Rust via `rustup`.

## The language (v1 surface syntax, v0.2.5 — maps)

A program is a list of **type declarations**, **fn declarations**, **named paths**, and **states**:

```
type List = { next: @List, val: int }   // custom type: fields with sorts; @T = pointer field

fn helper(n: int) -> int {              // independent of states; ret optional at end
  n += 1; ret n
}

path 'gate = 'start -> 'mid => 'fin !'err   // named path: dominance, direct pred, exclusion (§9.6)

state 'name [on 'gate] {                // attach named paths in the header
  rule r1 [x:own, h:1, ...] {           // invariant optional (inferred if omitted)
    when (x > 0) && (h != null) =>      // conditions: parenthesized atoms, && joined
    op; op
  }
  rule r2 { op; op }                    // unconditional: no `when` needed
  priority (r1 > r2)                    // optional priority for this state
}
```

**State names start with `'`**; `goto('name)` and `goto(name)` both work.
A rule's label is its enclosing state — there is no `at(...)` in its guard.
If a rule's effects don't end in `goto`/`ret`, `goto(end)` is implicit; a fn
body without `ret` gets an implicit unit `ret`. `end`/`done` are halt labels.
**Variables are state-scoped (§9.7)**: `goto('work)` carries nothing into
`'work`; `goto('work, n, h)` carries `n` and `h` — see §9.7 below.

**Required `start`, implicit `end`:** every program must contain `rule start`
inside `state 'start` (a parse error otherwise) — the runner begins there. If
no rule guards `end`, an empty halt rule is added.

### State headers: paths and entry-interface signatures

A state header is `state 'name [on 'p1, 'p2] [(param: sort, …)] { … }`:

- `[on 'p, …]` attaches **named paths** (§9.6, below).
- `(n: int, acc: int)` is the state's **entry-interface signature** (§9.9):
  every `goto('name, …)` is checked against it — explicit lists and `@` must
  match exactly (arity, kinds, sorts); `*` requires all declared params to be
  present (extra variables are tolerated):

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

A mismatch is a compile error at the `goto` (see `examples/bad-state-signature.lb`).

### Functions

**Functions** are independent of rules — they have no `at()` precondition and
can be called from any state:

```

fn add(n: int) -> int { n += 1; ret n }

state 'start {
  rule start {
    acc = call(add, 41); cb = fn add; r = call *cb (acc)
  }

}
```

Parameter and return types are `int | float | string | bool | sym | label | fn |
own | ref`, with `-> unit` for no return. Calls pass values by copy, `own`
handles by move and `ref` handles by borrowing; the checker verifies arity,
kinds and sorts, and `ret v` is checked against the declared return type. A
function value (`fn add`) carries that signature, so `call *cb` is statically
checked even when the target is chosen at runtime. The old `fn f = label` form
is a **breaking error**.

### §9.9 — built-ins as callables

The function-like instructions (`alloc`, `borrow`, `move`, `drop`, `len`, …) are
also **built-in functions** registered in `src/builtins.rs` with a static
signature each. They are callable through the uniform call syntax —

- `call builtin name(args)` — when the built-in returns nothing, e.g.
  `call builtin write(h, 'val, 41)`, `call builtin drop(h)`,
  `call builtin write_null(h, 'next)`, `call builtin array_write(a, i, v)`;
- `dst = call builtin name(args)` — when it returns a value, e.g.
  `h = call builtin alloc('next, "next,val")`, `v = call builtin read(h, 'val)`,
  `r = call builtin borrow(h)`, `n = call builtin len(a)`, `v = call builtin array_read(a, i)`,
  `y = call builtin move(x)`, `y = call builtin move_field(h, 'next)`, `acc = call builtin add(acc, 1)`.

The mapping from the dedicated syntax to the built-in call form:

| dedicated syntax (still valid — sugar) | built-in call |
|---|---|
| `alloc(x, T)` / `alloc(x, f1, f2, …)` / `alloc(x, [T; n])` | `x = call builtin alloc('T)` / `… alloc("f1,f2")` / `… alloc("[T; n]")` |
| `borrow(y, x)` / `y = &x` | `y = call builtin borrow(x)` |
| `y = x.f` (or multi-hop `y = x.f.g`) | `y = call builtin read(x, 'f)` / `… read(x, "f.g")` |
| `x.f = y` / `x.f = <lit>` | `call builtin write(x, 'f, y)` |
| `x.f = null` | `call builtin write_null(x, 'f)` |
| `y = move x` | `y = call builtin move(x)` |
| `y = move x.f.g` | `y = call builtin move_field(x, "f.g")` |
| `drop(x)` | `call builtin drop(x)` |
| `n = len(a)` | `n = call builtin len(a)` |
| `v = a[i]` / `a[i] = v` | `v = call builtin array_read(a, i)` / `call builtin array_write(a, i, v)` |
| `x += n` / `x += y` | `x = call builtin add(x, n)` |

Both forms lower to the **same internal op**, so ownership and the §2 exact-link
`drop` rule are unchanged — `call builtin drop(h)` on a borrowed handle is
refused exactly like `drop(h)`. `null` is accepted as a call argument (e.g.
`call builtin array_write(a, i, null)` for pointer arrays).

A built-in is also a **first-class value**: `op = builtin drop; call *op(h)` —
the value carries the built-in's registry signature, so `call *op` is statically
checked like `call *cb` for a fn value (see `examples/bad-builtin-kind.lb` for a
non-callable `call *x`).

**`goto`, `ret` and `call` stay special control-flow instructions** — they are
not built-ins.

#### Higher-order array built-ins

Four built-ins take **declared `fn` values** as callbacks over fixed-size
arrays `[T; n]` (data elements only):

| call | callback | result |
|---|---|---|
| `out = call builtin array_filter(a, pred)` | `fn(T) -> int\|bool` (truthy = keep) | a **new** `[T; n]` array with kept elements packed from index 0; trailing slots left empty (`null`); the source `a` is borrowed, not consumed |
| `v = call builtin array_find(a, pred)` | `fn(T) -> int\|bool` | the first truthy element, or `null` |
| `out = call builtin array_sort(a, cmp)` | `fn(T, T) -> int` (negative: first before second) | a **new** `[T; n]` array sorted ascending; empty slots last |
| `n = call builtin array_count(a)` | — | number of non-empty slots in `a` (pairs with `array_filter`) |

Callback kinds, arity, parameter sorts and return sort are checked statically
when the fn name is known; the runner invokes the callback in its own frame
for each element/comparison. `call *bf(a, pred)` with `bf = builtin array_filter`
works identically. Numeric guards accept var-to-var comparisons (`a < b`,
`a >= b`) so comparator fns can compare their two arguments — see
`examples/array-hof.lb`.

### §9.10 — declaration-only variables (`var x: T`)

A plain assignment (`x = 1`, `alloc(h, T)`, …) both *introduces* and *values*
a variable in one step. `var x: T` separates the two: it **declares** `x` with
a kind/sort but **no value yet**.

```lb
state 'start {
  rule start {
    var x: int;        // declare: x exists, kind const, sort int — but no value
    var h: own;        // declare an owning handle (starts null)
    x = 5;             // NOW x is assigned
    acc = 0; acc += x; // reading x is legal — it was assigned on this path
    alloc(h, cell);    // NOW h is assigned
    drop(h);
    goto(end, acc)
  }
}
```

`T` is the same type set as fn parameters: `int | float | string | bool | sym
| label | fn | own | ref | const`. **One declaration per variable** — a second
`var x: …` in the same rule is a compile error. The declared sort is enforced
by §9.8 as usual: `var x: int; x = "oops"` is rejected (one variable, one
sort).

**Definite assignment (must-analysis).** A declared var must be assigned on
*every* path before it is used:

- **Read** (`acc += x`, `x.f = …`, `drop(x)`, `call f(x)`, …): compile error
  if `x` is still unassigned on the current path —
  `'x' is declared but never assigned on this path — assign it before reading`.
- **Join** (`if`/`while`/`match` exit): a var assigned on only one branch is
  still unassigned after the join; a `while` loop may run zero times, so a
  var assigned only inside the body is unassigned after it.
- **Cross-state boundary**: `goto('s, x)`, `goto('s, *)` and `goto('s, @)`
  reject any declared-but-unassigned var in the interface — it has no value
  to pass. Same-scope (sugar-internal) gotos keep the var in scope, where
  reads still require assignment.
- **Halt**: a var still unassigned on a path that reaches `end`/`done` is
  reported as a backstop.

`var x: T` is a **runtime no-op** — the static checker is authoritative; the
bytecode keeps a `Declare` instruction only for round-tripping, and the runner
ignores it.

### Union types and function-signature types

A type expression can be a **union** `T1 | T2 | …` and/or a **function-signature
type** in *every* type position (`var x: T`, fn params/returns, state entry
signatures, typed fields, array elements, nested arrays/unions):

```lb
type Box = { v: int | string }            // typed field with a union sort

fn double(x: int) -> int { ret 2 }

state 'start {
  rule start {
    var u: int | string;                  // holds an int OR a string
    u = 5; u = "hello";                   // both fit; `u = true` is a compile error
    var f1: fn double(x: int) -> int;     // nominal signature (exact declared fn)
    var f2: fn(int) -> int;               // structural signature
    f1 = fn double; f2 = fn double;
    acc = call *f2(21);
    goto(end, acc)
  }
}
```

- **Unions** must mix only value sorts (`int | string | bool | …`) or only
  handle kinds (`@A | @B`); mixing value sorts and handles (`int | @Box`) is a
  compile error. A union-typed var keeps its declared union as its static sort,
  so assigning one member does not narrow it and reject another member later.
  §9.8's one-variable-one-sort rule still applies — values outside the union
  are rejected statically (and field/array writes are also checked at runtime).
  Operations requiring a concrete sort (e.g. `x += 1` on `int | string`) are
  refused because the sort is not provably numeric.
- **Function-signature types** come in two forms:
  - `fn name(p: T, …) -> T` — **nominal**: the var holds exactly `fn name`,
    whose declaration's signature must match.
  - `fn(T, …) -> T` — **structural**: any declared `fn` with matching arity,
    parameter sorts and return sort (parameter names optional); `-> unit` for
    no return.
  Assigning a non-matching `fn` or a built-in value is a compile error, and
  `call *f(args)` against a signature-typed var checks arguments against the
  declared parameter types and propagates the declared return sort.
- **Bare `fn` is no longer a type** — `var f: fn`, `f: fn` params/fields trigger
  a parse error directing you to `fn name(…) -> T` or `fn(…) -> T`. First-class
  `fn` values (`f = fn helper`, `call *f`) remain unchanged.

### Arrays

`alloc(a, [int; 4])` allocates a fixed-size array. Indices must be
`int` (literals or variables); literal indices are bounds-checked statically and
all indices are checked by the runtime matcher, so out-of-bounds access cannot
match. `v = a[i]`, `a[i] = v`, `a[i] = null` (pointer arrays) and `n = len(a)`
are the operations. An array is an ordinary `own` handle; `[@T; n]` elements are
real link edges, accept subtypes of `T` and block `drop` of a pointed-to object
just like `@T` fields. Element sorts can also appear in custom types
(`type Row = { cells: [int; 8] }`).

Arrays stay `int`-indexed; symbol/string keys are provided by the `map` type
below.

### Maps (v0.2.5)

`alloc(m, map['sym, int])` or `alloc(m, map[string, @Node])` allocates a
dynamically-sized **map** with `'sym` or `string` keys and any data or `@Type`
value sort (including union types). Symbol and string keys are **separate
sorts** — `'a` cannot index a `map[string, V]` and `"a"` cannot index a
`map['sym, V]`. Keys can be literals (`m['a]`, `m["a"]`) or variables of the
matching sort (`m[k]`).

```lb
state 'start {
  rule start {
    alloc(m, map['sym, int]);
    m['a] = 1; m['b] = 5;
    k = 'b; v = m[k];          // 5
    m['a] = null;              // delete entry
    h = call builtin map_has(m, 'b);
    f = fn big;
    out = call builtin map_filter(m, f);  // new map with kept entries
    found = call builtin map_find(m, f);  // first matching value or null
    call builtin map_remove(m, 'b);
    n = len(m);
    drop(m); drop(out);
    goto(end, found)
  }
}
```

- **Indexing**: `m[key] = val`, `m[key] = src`, `v = m[key]` (missing key is a
  runtime error), `m[key] = null` / `call builtin map_remove(m, key)` delete an
  entry, `n = len(m)` returns the live entry count.
- **Higher-order built-ins**: `out = call builtin map_filter(m, pred)` returns a
  **new** map of the same key/value sorts keeping entries whose `fn(V) -> int|bool`
  predicate is truthy; `v = call builtin map_find(m, pred)` returns the first
  truthy value or `null`.
- **Ownership**: a map is an `own` handle usable in `var m: map[K, V]`, fn
  params/returns, and state entry signatures. Pointer-valued maps (`@T`) use
  real link edges, so a live entry blocks `drop(m)` until removed (§2 exact-link
  rule). `map[K, V]` is not allowed as a custom-type field or array element sort
  (those require link-edge ownership rules of their own).

### Goose-style resizable arrays — `T[>..]` / `T[>..<]` (v0.2.5)

Following [Goose](https://github.com/aardappel/goose), a grow-only array is
`int[>..]` / `Node[>..]` and a grow-shrink array is `int[>..<]`. Growth is
**append-only and never moves existing slots**, so references into the array
stay valid across later pushes. Indexing `v[i]` / `v[i] = x` has a dynamic
bound (out-of-range is a runtime error); `n = len(v)` or `n = v.len` is the
live length.

```lb
alloc(a, int[>..]);
a.push(10);          // literal
x = 5; a.push(x);    // var
n = a.len;           // 2
alloc(s, int[>..<]);
s.push(4); s.push(6);
last = s.pop();      // 6 — pop is only allowed on grow-shrink arrays
```

- `a.push(v)` appends (value sorts copy; `@T` elements join real link edges,
  so a live pointer element blocks `drop` on the source — §2 exact-link rule).
  `dst = a.push(node)` on a `@T` array returns a **stable ref** to the new
  element (Goose's growth-preserves-references guarantee).
- `a.pop()` returns the last element — a **ref** for `@T` elements, a value
  otherwise; `T[>..]` is grow-only and rejects `.pop()` statically.
- `T[>..]` / `T[>..<]` are `own` handles usable in `var`, fn params/returns
  and state signatures.

### Optional parameters, defaults and named arguments (v0.2.5)

A `fn` parameter may carry a literal default value: `fn f(a: int, b: int = 2, c: int = 3) -> int { … }`.
Parameters with defaults are **optional** at call sites; required parameters
must precede defaulted ones (a parse error otherwise). Call sites can pass
positional arguments, **named arguments** `name = value`, or omit arguments to
use their defaults:

```lb
x = call(f, 1);                          // b = 2, c = 3
y = call(f, 1, c = 9);                   // b = 2, c = 9
z = call(f, c = 30, b = 20, a = 10);     // all named, any order
```

Named arguments must come after positional ones; passing a parameter twice
(positionally and by name, or twice by name), an unknown parameter name, or
omitting a required parameter is a compile error.

### Expressions wherever a value is expected (v0.2.5)

The expression grammar (literals, vars, `x.field`, `a[i]`, `call(f, …)`,
arithmetic `+ - * / %`, unary `- !`, comparisons, logical `&& || !`,
parentheses) is accepted **wherever a value was previously accepted**:
assignments (`x = a + b`), field writes (`b.n = 2 * 3`), array writes
(`a[0] = 10 - 4`), `+=` (`x += (2 + 3) * 2`), `ret <expr>`, default parameter
values and call arguments. Non-literal expressions are lowered by the parser
into `Op::EvalExpr` / `Op::Call` / `Op::Read` / `Op::ArrayRead` pre-ops, so
checker, bytecode and runner see plain values and variables. Guard RHS
expressions are constant-folded (they must be static for z3 encoding).

Default values are **general expressions** evaluated at the call site only
when the argument is omitted: literals, variables from the caller's scope,
arithmetic (`+ - * / %`, unary `-`), comparisons (`== != < <= > >=`), logical
ops (`&& || !`), parentheses, and calls to declared functions (`call(f, …)`).
Standard precedence applies (`||` < `&&` < comparisons < `+ -` < `* / %` <
unary). Expression arguments (`b = call(base, 9)`) are also allowed at call
sites. Default expressions are type-checked against their parameter's sort by
`Summary::check_expr`; `sugar::resolve_call_args` lowers them into `EvalExpr`
and `Op::Call` instructions inserted immediately before the call, so all later
stages see plain positional arguments.

### Builtins as member methods (v0.2.5)

Every builtin is callable as a **member on its main argument**: `a.push(v)`, `a.pop()`, `a.filter(f)`,
`a.find(f)`, `a.sort(c)`, `a.count()`, `a.len()` / `a.len`, `m.has(k)`,
`m.remove(k)`, `m.map_filter(f)`, `m.map_find(f)`, `h.drop()`, `x.add(n)`.
The `call builtin name(…)` and first-class `builtin name` surfaces remain
unchanged — both lower to the same operations. All built-in call sites are
checked uniformly against dependent signatures (`Builtin::call_sig`):
parameter types such as `ReceiverKey` and `ReceiverElem` are resolved from
the receiver container, so method calls, `call builtin …` and `call *op`
agree on key/element sorts and §2 link effects. User-defined `fn` calls use
the same checker via `FnSig::call_sig` (`Kind` / `OwnMove` parameter types),
and the old coarse flat `Builtin::sig()` has been removed.

### Link patterns — `link(x, y, depth)` (§8.1, v0.2.5)

In the bigraph model (`ideas/bigraph-memory-safety.md` §8.1), a **link** is a
named edge joining every port that references the same heap object: the
object's `self` port plus its `own`/`ref` handles and any `@T` field ports
pointing to it. Link patterns refine how ports are connected:

| Pattern (§8.1 notation) | Meaning in this implementation |
| --- | --- |
| `?x ⊥` | `x` is null (`when (x == null)` / `[x: 0]`). |
| `?x ~ ?y` | `x` and `y` share a link — e.g. `borrow(y, x)` or `b.f = x` joins them. |
| `link(?x, ?s)` | **Direct link**: the handle `x` references the object at address `s` — the one-hop edge created by `alloc(x, T)`, `borrow(y, x)`, or `p.f = x`. Its exact-link condition `{own(x), selfOf(s)}` is what licenses `drop(x)` (§2): any extra `ref` or field port on the same link blocks the drop. |
| `link*(?x, ?s)` | **Unbounded reachability**: a path of ≥ 0 direct links from `x`'s object to `s`'s object through pointer fields. In the surface language this is `link(x, y, 0)` (or any depth ≤ 0), where ≥ 0 hops includes the empty path, so `link(a, a, 0)` holds when `a` is live. |
| `?x : 1 / ω / 0` | Grade refinement: linear / shared / null (`[h: 1]`, `[h: w]`, `[h: 0]`, or numeric `[h: 2]`). |

The **surface guard** unifies both relations into one form with an optional
search depth:

```
when (link(x, y))         // depth = 1: direct @T field edge from x's object to y's
when (link(x, y, 2))      // path of 1..=2 @T field hops
when (link(x, y, 0))      // depth <= 0: unbounded reachability (>= 0 hops, old link*)
when (link(x, y, d))      // depth may also be an int var
```

So `link(x, y)` is the *local* one-hop relation, and `depth <= 0` is its
**reflexive-transitive closure**. With `a.next = b; b.next = c`:
`link(a, b)` and `link(a, c, 2)` hold, `link(a, c)` (depth 1) does not, and
`link(a, c, 0)` / `link(a, a, 0)` do. Direct `link(x, y)` also underpins the
exact-link condition checked automatically by `drop`.

`link` is evaluated by a BFS over the heap's link partition at runtime
(`Heap::link_depth`) and is **not** encoded in z3 exclusivity checks — like
nullness and ADT tags, it is a structural heap fact, not an arithmetic one.
Complementary conjuncts are proved exclusive by propositional logic without
priority: `p` / `!p` (including `link(a, b)` / `!(link(a, b))`), flipped
comparisons (`x < n` / `x >= n`, `x <= n` / `x > n`, also var-to-var),
`x == v` / `x != v`, and `x == null` / `x != null` — on any operand pair,
even alongside unmodeled structural atoms. Non-complementary structural pairs
(e.g. `link(a, b)` / `link(b, a)`) are conservatively treated as overlapping
and need `priority`.

### Numeric grades (v0.2.5, R5)

Invariant constraints accept an exact reference count: `[h: 2]` means
"exactly 2 referencing ports on h's link". The static lattice stays
{0, 1, ω}, so `n` is checked as `0 → null`, `1 → linear`, `n ≥ 2 → shared (ω)`
— exact counts beyond the lattice are accepted as assertions and verified
against the counted grade, per R5.

### Index signatures on custom types (v0.2.5)

Bracket indexing on a custom type is allowed **only when the type declares an
index signature** in its declaration: `[key: 'sym]: V` or `[key: string]: V`
(at most one per type, product types only — not on ADT variants). For
`type Box = { next: @Box, [key: 'sym]: int }`, `b['val]` / `b["val"]` read and
write *index-signature entries*, governed by the signature's key and value
sorts — they are **not** the named field `val` (named fields always use dot
syntax: `b.next`). Writes work the same as maps: `b['val] = 7`, `b[k] = src`,
and `b['val] = null` deletes the entry. Key/value sort mismatches are compile
errors (`'sym` keys accept `'sym` literals/vars, `string` keys accept `"str"`),
and pointer values (`@T`) use real link edges, so a live entry blocks
`drop(b)` until removed (§2 exact-link rule). A type without an index
signature rejects all bracket indexing at compile time — including indices
that happen to match a field name.

### ADTs (sum types)

`type Shape = Circle { r: int } | Square { side: int } | Point`
declares a sum type whose constructors each carry their own payload fields (a
variant with no fields is just a name). `alloc(x, Circle)` allocates an object
tagged with the `Circle` variant. The tag is **immutable heap metadata**: it is
fixed at `alloc` and never changes, so the §2 exact-link `drop` rule is unchanged.
`x is Circle` is a guard usable in rule guards and `if`/`while` conditions, and
`match x { Circle { … } | Square { … } | _ { … } }` dispatches on the tag —
`match` is pure sugar that desugars to guarded dispatch rules (`IsCtor` guards;
the `_` arm negates the named constructors, so z3 still proves the arms
mutually exclusive). Exhaustiveness is **checked statically**: the match must
cover every variant the scrutinee can hold at that point (or have a `_` arm),
otherwise the program is rejected before running. Field access is
variant-checked: `c.r` only type-checks on paths where every possible variant
of `c` declares `r` with a compatible sort. **Width subtyping**: a pointer field
`@Shape` accepts an object of *any* variant of `Shape` (`examples/bad-adt-ptr.lb`
shows an unrelated type being rejected); product `extends` depth subtyping is
unchanged.

### Inferred invariants

If a rule omits its `[…]` invariant, the desugarer infers it from op usage —
`alloc`/`drop`/`move`/`read`/`write` on `x` → `x:own`; `borrow(y,x)` → `y:ref, x:own`;
`x = lit` → `x:const` (or `x:label` for `@lit`); and every own var is `1` (linear) unless
some rule in the program borrows it. An explicit `[…]` still wins when present.

### Guards

| syntax | meaning |
|---|---|
| `x == null` / `x != null` | `x` is null / not null (also `x.field`) |
| `x < n`, `x <= n`, `x > n`, `x >= n` | numeric comparison against a literal (z3-checked) |
| `a < b`, `a <= b`, `a > b`, `a >= b` | var-to-var numeric comparison (z3-checked; e.g. sort comparators) |
| `x == lit` / `x != lit` | equality with a literal of any sort (`=` alone is assignment in effects) |
| `x is Ctor` | ADT variant test (`alloc(x, Ctor)` tagged `x`; z3 tag atoms are pairwise exclusive) |

Guards on the same state must be mutually exclusive (checked with z3) —
**or** disambiguated by an explicit priority directive (§9.5):

```

state 'work {
  priority (specific > fallback > catchall)
}
```

Among rules whose guard is true at `work`, the one earliest in the list fires
(unlisted rules sort last, in source order). Exclusivity (z3) is then only
required between rules at the *same* priority level — so a catch-all
(`when (n == 1)` and unconditional rules) can coexist with specific handlers via priority.

### Named paths (§9.6)

States relate to each other through **named paths** — reusable patterns
declared at top level and attached to states with `[on 'p]` in the header. All links
are checked **statically** over the goto CFG (a violation is a compile error,
like the dead-state check):

```
path 'gate  = 'start -> 'mid => 'fin      // chain: dominance then direct predecessor
path 'clean = use 'gate !'err             // extend an earlier path, exclude 'err

state 'fin [on 'clean] { … }              // attach (comma-separated for several)
```

- `'a -> 'b` — **dominance**: every path from the entry to `'b` passes through
  `'a` (removing `'a` disconnects `'b` from the entry). `'b` must be
  entry-reachable, so a dead branch can never satisfy it vacuously.
- `'a => 'b` — `'a` is a **direct predecessor** of `'b`. When several paths
  attached to the same state declare `=>` links, their sources form the
  state's *allowed-predecessor set*: the actual predecessors must equal that
  set exactly (a multi-entry gate, e.g. `done` reachable only from `ok` and
  `error`).
- `!'c` — **exclusion**: no path from the entry to the endpoint visits `'c`.
- A trailing arrow with no target leaves the path **open**
  (`path 'p = 'a -> 'b =>`); the state attaching it with `on` becomes the
  endpoint. A closed path's endpoint must equal the attaching state.
- `use 'base` extends a path declared **earlier** (no cycles, no forward refs).

Indirect control flow (`goto *x` / `call *x`) has no static target, so when
any rule contains one, all path checks are **skipped** — conservative: never
a false rejection. Function bodies (live under reserved `__fn_*` labels) are
not user states and are excluded.

### State-scoped variables (§9.7)

**Variables are scoped per state.** A `goto` into another state carries only
the variables it lists — its *entry interface*:

```
goto(work)            // empty interface: no variables cross into 'work
goto(work, n, h)      // 'n and 'h cross; everything else from the source state does not exist in 'work
goto(work, *)         // sugar: pass the WHOLE current scope (cannot be mixed with named vars)
goto(work, @)         // sugar: pass the SAME entry interface this state was entered with (cannot be mixed with named vars)
```

- `goto('label)` alone passes **nothing** — the target state starts with an
  empty scope. `goto('label, x, y)` passes exactly `x` and `y`.
- Arguments must be **variables**, not literals — `goto(work, 1)` is a parse
  error (`goto arguments must be variables (or * for the whole scope), got …`).
- `goto('state, *)` is sugar for "pass everything": it must stand alone —
  `goto(work, *, n)` is a parse error (`goto('state, *) must stand alone`).
- `goto('state, @)` is sugar for "forward the same entry interface onward":
  it expands at run time to exactly the variables the *current* state was
  entered with. It must stand alone — `goto(work, @, n)` is a parse error
  (`goto('state, @) must stand alone`). Use it to chain states without
  re-listing the interface each hop (`goto(next, @)`). Note `@name` is still
  a label value; only a bare `@` is the sugar.
- A passed variable must be **defined in the source state** — passing an
  undefined var is a compile error (`goto passes 'ghost' but 'ghost' is not
  defined in state 'start …`).
- Reading a variable that was not passed is an error (static or runtime):
  it simply does not exist in the target state.
- **Own handles move** (the link is rewired into the target scope; the source
  state loses the binding), **value variables copy**.
- A `goto` to a label in the **same** state (a loop back-edge, or the
  sugar-internal `__if_*`/`__while_*`/`__match_*` labels that `if`/`while`/
  `match` desugar to) crosses no boundary: the full scope is shared, so
  `if`/`while` bodies and loops keep seeing all the state's variables.
- Function bodies (`__fn_*`) have their own scope; `call`/`ret` move arguments
  and return values across the frame boundary the same way.

Final variable values are printed grouped by state: `state.var = value`
(bare `var = value` for the halt states `end`/`done`).

### One variable, one sort (§9.8)

A variable may hold **only one sort** in its whole scope:

- Reassigning a var to a *different* sort is a compile error:
  `x = 1; x = "s"` → `variable 'x' already holds sort int — one variable holds
  one sort (§9.8), cannot assign string`. Use two variables.
- At a **join** (a state entered from several paths), if the same variable
  arrives with two different sorts, that is a compile error too — even when no
  typed write uses it: `variable 's' receives different sorts on different
  paths into a state — one variable holds one sort (§9.8)`. Give each path its
  own variable and pass both through the goto interface.
- The **numeric family is compatible**: `int`, `float` and the `+=` result
  `num` never conflict with each other (`x = 1; x += 1.5` is fine — the var
  becomes float). `Top` (unknown) conflicts with nothing.
- Owns/refs are handles, not value sorts, and are governed by §9.7/§2, not by
  this rule.

### Effects (ops)

| op | meaning |
|---|---|
| `goto lbl` / `goto(lbl)` / `goto *x` | jump (direct, or indirect through a label var); `goto(lbl, x, y)` lists the vars that cross into the target state, `goto(lbl, *)` passes the whole scope, `goto(lbl, @)` forwards the same entry interface (§9.7); the target's entry signature, if declared, is checked (§9.9) |
| `call(f, args)` / `dst = call(f, args)` | call a declared fn with arguments; the result binds to `dst` |
| `call *x(args)` / `dst = call *x(args)` | call a **first-class callable** held in var `x` — a fn value (`cb = fn helper`) or a built-in value (`op = builtin drop`); checked against the value's signature (§9.9) |
| `call builtin name(args)` / `dst = call builtin name(args)` | call a **built-in function** (`alloc`, `borrow`, `read`, `write`, `write_null`, `move`, `move_field`, `drop`, `len`, `array_read`, `array_write`, `array_filter`, `array_find`, `array_sort`, `array_count`, `add`) (§9.9); lowers to the same op as the dedicated syntax |
| `ret` / `ret v` | return from the function, optionally binding `v` in the caller's `dst` |
| `alloc(x, f1, f2, …)` | allocate an anonymous-shape object, `x` becomes the owning handle — sugar for `x = call builtin alloc("f1,f2, …")` |
| `alloc(x, T)` | allocate an object of **custom type `T`** (declared with `type T = { f: sort, … }`) |
| `alloc(x, Circle)` | allocate an object of **ADT variant `Circle`** (declared in `type Shape = Circle { … } | …`) |
| `alloc(x, [T; n])` | allocate a fixed-size array |
| `alloc(m, map[K, V])` | allocate a map (`K` = `'sym` or `string`, `V` = data/`@T`/union sort) |
| `borrow(y, x)` or `y = &x` | shared borrow: joins `y`'s link with `x`'s (grade 1 → ω) |
| `read(y, x, f)` — `y = x.f` | read a field; multi-hop paths (`h.next.val`) walk pointer links. Data fields copy the value; **pointer fields (`@T`) yield a `ref`** bound to the target's link |
| `write(x, f, y)` / `x.f = y` / `x.f = <lit>` / `x.f = null` | write a field; on a pointer field, `x.f = y` joins the field port into `y`'s link (a real edge); `= null` clears it. Data fields are **sort-checked** against the type declaration (statically and at runtime) |
| `move(y, x)` — `y = move x` | move the owning handle |
| `y = move x.f.g` | move ownership out of a pointer-field path (list walk: `h = move h.next`) |
| `drop(x)` | free — **only legal when the link is exactly `{own(x), selfOf}`** |
| `var x: T` | **declare** a variable with a type expression `T` (sorts, unions, `@Type`, handle kinds, `[T; n]`, `fn name(…) -> T`, `fn(…) -> T`) but no value (§9.10); must be assigned on every path before any read or cross-state goto — a runtime no-op, the checker is authoritative |
| `x = lit` | assign a value: `42`, `2.5`, `"str"`, `true`, `'sym`, `@label`, `fn name`, `builtin name`, `null` |
| `x = src` | **copy** a value var (`Op::Copy`) — not an ownership move; moves use `move` |
| `x += n` | numeric add |
| `x += y` | add another variable |
| `x += h.next.val` | sugar: add a (data) field |
| `n = len(a)` | array length |
| `v = a[i]` / `a[i] = v` / `a[i] = null` | array read/write (int indices, matcher-enforced bounds) |
| `v = m[k]` / `m[k] = v` / `m[k] = null` | map read/write/delete (`'sym` or `string` key, literal or var); `len(m)` gives the live entry count |
| `alloc(v, T[>..])` / `alloc(v, T[>..<])` | Goose-style grow-only / grow-shrink array (v0.2.5): `v.push(x)`, `v.pop()`, `v.len`, dynamic-bounds `v[i]` |
| `x.method(args)` | member-style builtin call (v0.2.5): `a.push(v)`, `a.filter(f)`, `m.has(k)`, `h.drop()`, … |
| `when (link(x, y[, depth])) =>` | link pattern (v0.2.5): default depth 1 = direct `@T` edge, `depth > 1` = bounded hops, `depth <= 0` = unbounded reachability |
| `v = b['f]` / `b["f"] = v` / `b['f] = null` | index-signature indexing on a custom type that declares `[key: 'sym]: V` / `[key: string]: V` (read/write/delete); named fields use dot syntax |
| `call builtin map_has(m, k)` / `map_remove(m, k)` / `map_filter(m, pred)` / `map_find(m, pred)` | map membership, delete, and higher-order filter/find (§v0.2.5) |
| `match x { C { … } \| _ { … } }` | **sugar** — desugars to `x is C` guarded dispatch rules; checked exhaustive statically |
| `if (cond) { … } else { … }` | **sugar** — desugars to guarded dispatch rules |
| `while [constraints] (cond) { … }` | **sugar** — desugars to a self-referential rule; the `[…]` invariant is optional (and can be omitted entirely — inferred), legacy `[inv: …]` still accepted |

`if`/`while` are pure syntax: `sugar.rs` expands them into plain rules with fresh
labels before checking/running, so the semantics is unchanged by construction.
Conditions are parenthesized atoms (`(x > 0) && (s == "hi")`, `!(x == null)`, …).

Debug: `LB_TRACE=1` traces each executed op, `LB_DUMP=1` dumps the desugared rules.

### Error messages

Every error is meant to be actionable:

- **Parse errors** carry `line L, col C:` and a readable token description, e.g.
  `line 1, col 44: bad right-hand side for 'x +=': expected a number or 'x.field', got string "nope"`.
- **Static errors** name the rule, the state and the op index:
  `rule start (at start, op #2 Drop("h")): drop(h): link grade is ω (shared), need exactly 1 (linear). a borrow on h is still live …`.
  Guard-overlap errors print both offending guards; unknown `fn`/labels list the known ones.
- **Runtime errors** are wrapped with the pc: `at pc=(start,2) in rule 'start' op Drop("h"): …`,
  and the heap's drop/borrow failures explain the exact-link rule (§2) that blocked them.

### Values (`cnst` sort)

`int` · `float` · `string` · `bool` · `symbol` (`'name`) · **`@label`** (first-class label,
`goto *x`) · **`fn name`** (first-class function, `call *x`) · **`builtin name`**
(first-class built-in, `call *x`, §9.9) · **`null`** (null literal, e.g. as a call argument).

### Custom types

`type T = { f1: int, f2: @U, … }` declares an object shape. Field sorts are
`int | float | string | bool | sym | @U` (pointer to type `U`). **Subtyping**:
`type D = B { … }` makes `D` extend `B` — `D` inherits `B`'s fields (its own
entries override same-named ones, both are checked via the *effective* field
list) and `D <: B` holds transitively, so a pointer field `@B` accepts any
subtype of `B`. Cyclic or unknown `extends` chains are rejected at compile
time. `alloc(x, T)`
creates a `T`; every `x.f = …` write and `y = x.f` read is checked against the
declared sort — **at compile time** (static sort lattice: each var carries a
`Sort`; at a join, two different sorts join to ⊤ and ⊤ matches no field sort,
so an unprovable write is rejected statically) and at runtime as a backstop.
The checker also tracks var → type name in the lattice so field sorts stay
resolvable at join points where the abstract heap is not joined. Pointer
fields are real link-graph edges: `h.next = t` joins
`Field(h, next)` into `t`'s link, so `h.next != null` guards and multi-hop reads
work — and the §2 exact-link drop rule refuses to free an object while a
`Field` port still points at it (`examples/bad-ptr-drop.lb`).

### Invariants (`[constraints]`)

`[constraints]` on a rule declare the pattern that must hold when the rule's
label is reached — for loop rules this is the loop invariant, and it is what lets
`drop(h)` type-check: `h:1` says the head link is *linear* (grade 1), i.e. no borrow
is alive. The `inv:` prefix used to be written inside the brackets
(`[inv: h:own, h:1]`) and is redundant here — `[h:own, h:1]` is the canonical
form, while the legacy prefix is still accepted. In v1 invariants are **optional**:
omitted ones are inferred (see above), and an explicit `[…]` overrides the
inference. With the inter-rule fixpoint plus §9.10 `var x: T` declarations, a
`while` usually needs no invariant annotation at all — `while (cond) { … }` is
enough even when the body handles `own` values and the loop is followed by
`drop(h)`.

## Examples

62 files: 21 positive (exit 0) and 41 `bad-*` negative tests (exit 1).

| file | what it shows |
|---|---|
| `examples/list-sum.lb` | list traversal with invariant-licensed `drop` |
| `examples/compute.lb` | arithmetic on vars and field reads (`acc` ends at 6) |
| `examples/dispatch.lb` | all value sorts in guards |
| `examples/call-and-labels.lb` | functions + first-class labels |
| `examples/fn-value.lb` | **first-class functions**: `cb = fn helper; call *cb` |
| `examples/typed-list.lb` | **custom type** `List` with a `@List` pointer field: real link edges, `h = move h.next` list walk, sum = 6, tail dropped |
| `examples/sugar-if-while.lb` | `if`/`else` + `while` with `inv:` desugaring |
| `examples/array-basics.lb` | **fixed-size arrays**: `alloc(a, [int; 4])`, literal/variable `int` indices, `len(a)`, and a `[@Box; 2]` pointer array |
| `examples/adt-shapes.lb` | **ADTs (sum types)**: `type Shape = Circle {…} | Square {…} | Point`, `alloc(x, Circle)`, `x is Circle` guards, statically-exhaustive `match`, `@Shape` width subtyping, acc = 21 |
| `examples/subtype.lb` | **subtyping**: `type D = B { … }`, `D <: B` transitive, `@B` field accepts a `D`, inherited fields readable/writable |
| `examples/priority-catchall.lb` | **priorities (§9.5)**: `priority (specific > fallback)` inside `state 'work` lets overlapping guards coexist — highest priority fires; acc = 10 not 99 |
| `examples/state-relations.lb` | **named paths (§9.6)**: `path 'to_fin = 'start -> 'mid => 'fin !'err` — mid dominates fin, is its only predecessor, err excluded; acc = 7 |
| `examples/goto-star.lb` | **§9.7 sugar**: `goto(loop, *)` passes the whole current scope into the target state |
| `examples/goto-at.lb` | **§9.7 sugar**: `goto(mid2, @)` forwards the same entry interface the current state was entered with |
| `examples/call-builtin.lb` | **§9.9**: built-ins callable via `call builtin name(…)` and as first-class values (`op = builtin drop; call *op(h)`); acc = 42 |
| `examples/state-signature.lb` | **§9.9**: `state 'mid(n: int, acc: int)` entry-interface signature checked at every `goto('mid, …)`; acc = 6 |
| `examples/var-decl.lb` | **§9.10**: `var x: int` declaration-only variables; assigned on both branches before the read; acc = 6 |
| `examples/array-hof.lb` | **higher-order array built-ins**: `array_filter` / `array_find` / `array_sort` / `array_count` with `fn` callbacks + var-to-var guards (`a < b`); acc = 20 |
| `examples/union-sig.lb` | **union types & function-signature types**: `int \| string` in vars/fields/arrays/fn returns, nominal `fn double(…) -> int` and structural `fn(int) -> int`; acc = 2 |
| `examples/map-basics.lb` | **v0.2.5 maps**: `map['sym, int]` / `map[string, int]`, literal/var indexing, `len`, delete, `map_has`/`map_remove`/`map_filter`/`map_find`; acc = 19 |
| `examples/grow-array.lb` | **v0.2.5 Goose grow arrays**: `int[>..]` / `int[>..<]`, `.push()`, `.pop()`, `.len`, indexing; acc = 35 |
| `examples/grow-array-ptr.lb` | **v0.2.5 `Node[>..]`**: pointer elements + stable ref from `.push()`; acc = 2 |
| `examples/method-calls.lb` | **v0.2.5 member builtins**: `m.has`, `m.remove`, `a.filter`, `a.count`, `a.drop`; acc = 2 |
| `examples/link-depth.lb` | **v0.2.5 `link(a, c, 2)`**: bounded-depth link guard dispatches on the pointer graph; v = 42 |
| `examples/fn-defaults.lb` | **v0.2.5 fn defaults & named args**: `call(f)`, `call(f, 10, b = 20)`, all-named calls; acc = 115 |
| `examples/bad-fn-default-order.lb` | **parse error (v0.2.5)**: required parameter after a defaulted parameter |
| `examples/bad-fn-named-arg.lb` | **rejected statically (v0.2.5)**: unknown named parameter `nope` |
| `examples/fn-expr-defaults.lb` | **v0.2.5 expression defaults**: arithmetic, unary `-`, logical, calls in defaults & named args; acc = 50 |
| `examples/bad-fn-expr-default.lb` | **rejected statically (v0.2.5)**: `1 + true` in an `int` default |
| `examples/expr-everywhere.lb` | **v0.2.5 expressions in all value positions**: assignments, field/array writes, `+=`, `ret`, guard RHS; acc = 47 |
| `examples/custom-index.lb` | **v0.2.5 index signatures**: `type Box = { next: @Box, [key: 'sym]: int }` — `b['val]` reads/writes index-signature entries (not named fields); `StrBox` with `[key: string]: int`; acc = 11 |
| `examples/bad-drop-borrow.lb` | **rejected**: drop with live borrow (static + runtime) |
| `examples/bad-double-drop.lb` | **rejected**: double free (static + runtime) |
| `examples/bad-join-grade.lb` | **rejected statically**: a `borrow` on one incoming path raises the joined link grade to ω, so `drop` after the join is refused |
| `examples/bad-type-write.lb` | **rejected statically**: writing a string into an `int` field |
| `examples/bad-type-write-var.lb` | **rejected statically**: writing a `string` var into an `int` field |
| `examples/bad-type-join.lb` | **rejected statically**: var sort is ⊤ at a join (string on one path, int on the other), so the field write is unprovable |
| `examples/bad-type-ptr-mismatch.lb` | **rejected statically**: pointer field `@List` assigned an object of type `Other` |
| `examples/bad-call-var.lb` | **rejected statically**: `call *x` where `x` holds an int, not a fn |
| `examples/bad-ptr-drop.lb` | **rejected**: drop of an object still pointed to by a `Field` port (exact-link rule, §2) |
| `examples/bad-subtype.lb` | **rejected statically**: `@B` field assigned an unrelated type `S` |
| `examples/bad-subtype-cycle.lb` | **rejected statically**: cyclic `extends` chain |
| `examples/bad-adt-ptr.lb` | **rejected statically**: `@Shape` field assigned an object of unrelated type `Other` (width subtyping is by ADT, not by name) |
| `examples/bad-adt-nonexhaustive.lb` | **rejected statically**: `match` missing the `Point` arm and no `_` — non-exhaustive match |
| `examples/bad-adt-field.lb` | **rejected statically**: reading `c.side` in the `Circle` arm — variant `Circle` declares no `side` |
| `examples/bad-dead-state.lb` | **rejected statically**: a state never targeted by any goto/fn/`@label` — dead rule (typo check) |
| `examples/bad-priority-overlap.lb` | **rejected statically**: overlapping guards at the *same* priority level (no directive separates them) |
| `examples/bad-priority-unknown.lb` | **rejected statically**: priority names a nonexistent rule |
| `examples/bad-priority-wrong-label.lb` | **rejected statically**: priority lists a rule under the wrong label |
| `examples/bad-state-after.lb` | **rejected statically**: `path 'gate = 'mid => 'fin` violated — allowed predecessors [mid], found [mid, work] |
| `examples/bad-state-not.lb` | **rejected statically**: `path 'clean = 'start -> 'fin !'err` — exclusion 'err violated, err lies on a path to fin |
| `examples/bad-scope-var.lb` | **rejected statically (§9.7)**: `goto(work, ghost)` passes a var not defined in the source state |
| `examples/bad-scope-goto-arg.lb` | **parse error (§9.7)**: `goto(work, 1)` — goto args must be variables, not literals |
| `examples/bad-scope-read.lb` | **rejected (§9.7)**: reading/passing a var that the empty `goto(work)` interface did not carry into 'work |
| `examples/bad-goto-star-mix.lb` | **parse error (§9.7)**: `goto(work, *, n)` — `*` must stand alone |
| `examples/bad-goto-at-mix.lb` | **parse error (§9.7)**: `goto(work, @, n)` — `@` must stand alone |
| `examples/bad-sort-reassign.lb` | **rejected statically (§9.8)**: `x = 1; x = "s"` — one variable holds one sort |
| `examples/bad-sort-join.lb` | **rejected statically (§9.8)**: `s` arrives at the join as string on one path, int on the other — sort conflict |
| `examples/bad-state-signature.lb` | **rejected statically (§9.9)**: `goto` passes a string where the state signature declares `int` |
| `examples/bad-builtin-kind.lb` | **rejected statically (§9.9)**: `call *x` where `x` holds an int, not a callable |
| `examples/bad-var-unassigned.lb` | **rejected statically (§9.10)**: reading a `var`-declared var before assigning it |
| `examples/bad-var-branch.lb` | **rejected statically (§9.10)**: var assigned on only one `if` branch — still unassigned after the join |
| `examples/bad-var-goto.lb` | **rejected statically (§9.10)**: cross-state `goto(work, x)` passes a declared-but-unassigned var |
| `examples/bad-var-redeclare.lb` | **rejected statically (§9.10)**: `var x: int` declared twice in the same rule |
| `examples/bad-array-hof-callback.lb` | **rejected statically**: higher-order array built-in callback is an int, not a `fn` value |
| `examples/bad-array-hof-signature.lb` | **rejected statically**: callback `fn` signature mismatches the operation's arity |
| `examples/bad-union-assign.lb` | **rejected statically**: assigning `bool` to `var u: int \| string` |
| `examples/bad-bare-fn-type.lb` | **parse error**: bare `fn` is no longer a type — use `fn name(…) -> T` or `fn(…) -> T` |
| `examples/bad-fn-signature.lb` | **rejected statically**: assigning `fn other` to a nominal `fn double(…) -> int` type |
| `examples/bad-map-key.lb` | **rejected statically (v0.2.5)**: `'a` (sym) key used on `map[string, int]` |
| `examples/bad-map-value.lb` | **rejected statically (v0.2.5)**: `bool` value written into `map['sym, int]` |
| `examples/bad-grow-only-pop.lb` | **rejected statically (v0.2.5)**: `.pop()` on grow-only `int[>..]` |
| `examples/bad-grow-ptr-drop.lb` | **rejected statically (v0.2.5)**: `drop` blocked by a pointer element still joined to a grow array slot |
| `examples/bad-custom-index-field.lb` | **rejected statically (v0.2.5)**: `Box` declares no index signature, so `b['val]` is rejected even though `val` is a named field — use dot syntax `b.val` |

## Architecture

```
src/ast.rs       AST: Program { rules, fns, types, priorities, paths, path_uses, state_sigs, matches }
src/parser.rs    hand-rolled lexer + parser (rule sugar: optional at(name), parens; §9.9 builtin forms)
src/sugar.rs     desugaring: if/while/match → rules, implicit end + goto(end), call-builtin lowering
src/builtins.rs  §9.9 built-in registry: Builtin enum + dependent CallSig/ParamType
src/heap.rs      the bigraph: frames stack, objs, dense link partition; drop = exact-link match
src/checker.rs   static checker: kinds + grades, z3 guard exclusivity, named paths, state sigs
src/bytecode.rs  flat instruction arena (Ins) over interned u32 operands
src/sym.rs       process-global interner: every name → one u32 id
src/runner.rs    dynamic runner: pc = (label_id, opidx), matcher-enforced safety
src/opt.rs       optimization layer: precomputed rule/priority/type indexes
src/compile.rs   comptime path specialization: literal-fact dispatch pruning
src/main.rs      built-in suite + `run <file>` CLI (prints all final vars)
```

`src/opt.rs` builds a `ProgramIndex` once per run: `at(label) → rules`,
`(label, rule) → priority`, cached effective fields and the full `extends`
subtype relation, and function entries. The runner uses it so each step is a
constant-time lookup instead of rescanning all rules, the priority list, and
each type's inheritance chain. The checker reuses the priority index for its
guard-exclusivity pass. The lexer likewise computes line starts once and only
formats locations on error paths (previously it rescanned the source for every
token). None of this changes semantics — the indexes answer exactly the same
questions as the old linear scans.

`src/compile.rs` (v0.2) adds a comptime **dispatch plan**: a literal-fact
fixpoint over the goto CFG (keep-if-equal at joins) decides which guards can
fire at each label. Statically false candidates are pruned, and when one
candidate remains with a statically true guard the runner skips guard
evaluation and priority sorting (direct dispatch). It also prunes guards Z3
proves unsatisfiable, resolves `goto *x` / `call *x` when the target is a known
constant, pins a rule's selection across its ops when no guard input changes,
and evaluates remaining guards in priority order with shared atoms cached.
Null checks, unresolvable indirect jumps and joins with conflicting facts stay
dynamic. `Add` is not folded, so loops converge. Runtime safety checks — the
exact-link `drop`, borrows, field sorts and subtyping — are unchanged: the
matcher remains the backstop. The [optimization roadmap](optimization-roadmap.md)
records the larger changes still to come.

## Architecture notes (checker)

The static checker is a **worklist fixpoint over labels**, not per-rule: each
state gets an abstract summary; rules are transfer functions; summaries
**join on a true lattice** when several rules target the same label:

- `grades`: var → link grade in the chain lattice `0 < 1 < ω` (null < linear < shared), join = `max` — a borrow on *any* incoming path makes the joined grade ω;
- `alive`: own vars known live, join = union over vars that are own after the join;
- literal values (`lit`): join keeps the value only if equal on both sides, else ⊤;
- var kinds: join = meet (`own` survives only if own on both sides);
- static sorts (`sorts`) and var→type-name (`types`): keep only if equal on both sides, else ⊤;
- §9.10 definite-assignment (`unassigned`): **must-analysis** — join = **union**
  (a declared var is unassigned at a join if unassigned on *any* incoming
  path), so a var assigned on only one `if` branch stays unassigned after
  the join, and a `while` body's assignment does not count after the loop;
- the **abstract heap itself is joined** (`Heap::join_heaps`): link partitions union (union-find over ports), objects union by id, field/var values keep-if-equal. The first inflow into a label seeds (bottom), later inflows join.

`drop(x)` then requires grade(x) = 1 **and** x alive — so `bad-join-grade.lb`
(one branch borrows `h`, the other doesn't) is rejected at the join, not just at
runtime. An explicit `[…]` invariant is *verified* against the incoming summary
(and only seeds the entry label), so loop invariant declarations can be omitted
in favor of the inferred flow. Field writes/reads move real `Value`s (`h.val = 3`, `acc += h.val`),
so examples actually compute — see `examples/compute.lb` (`acc` ends at 6).

Cross-state gotos project the summary onto the listed interface (§9.7), and —
when the target state declares an entry signature — the projection is checked
against it (§9.9): explicit lists and `@` must match the declared params exactly,
`*` must cover them (extras tolerated).

## Known v1 limitations

- invariant inference is per-rule, not a real loop-invariant fixpoint (v2 item).
- Named paths (§9.6) are dominance / predecessor-set / avoidance checks over
  the goto CFG; when any `goto *x` exists the checks are skipped entirely,
  so a path assertion is never falsely accepted.
- Custom types support nominal **subtyping** via `extends` (checked
  statically and at runtime); there is no structural typing yet. Pointer
  fields support single edges; fixed-size `int`-indexed arrays `[T; n]` are
  supported, but map-like `string`/`sym` indexing is not.
- The §9.9 callable surface covers **built-ins and fns only** — a program (rule
  set) is not a first-class value.
- No I/O, no concurrency, no bounds safety (`obj[n]`), no cycle GC.
- The Rocq machine-checked proof of the core calculus is not done yet (see §10 of the idea doc).
