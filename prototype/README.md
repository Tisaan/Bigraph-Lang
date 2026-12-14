# λ-bigraph prototype

A working prototype of the ideas in [`../ideas/bigraph-memory-safety.md`](../ideas/bigraph-memory-safety.md):
a rule-based language where **program state is a bigraph** (place graph = memory layout,
link graph = pointers) and **memory safety is enforced by pattern matching** —
a `drop` only fires when the target link is *exactly* `{own(x), selfOf(s)}`, so
use-after-free and double-free are unconstructible, statically *and* dynamically.

## Build & run

```sh
./build.sh                 # builds and runs the built-in test suite (6 cases)

# run a single example file (after build):
./target/debug/lambda_bigraph run examples/list-sum.lb        # ok
./target/debug/lambda_bigraph run examples/bad-drop-borrow.lb  # rejected, exit 1
```

Positive examples exit 0; the two `bad-*.lb` files are negative tests and exit 1
with the static error on stderr.

Z3 is taken from the Python `z3-solver` wheel (`pip install z3-solver`); `build.sh` wires
headers + dylib automatically. Rust via `rustup`.

## The language (v1 surface syntax)

A program is a list of **rules** and optional **fn declarations**:

```
fn helper = hstart                      // function whose entry is a rule label

rule name [ inv: x:own, h:1, ... ] {   // optional invariant annotation (loop rules)
  when at(label) && <guards>            // guards: null checks, comparisons, equality
  => op; op; op                         // effects, separated by ';'
}
```

### Guards

| syntax | meaning |
|---|---|
| `at(lbl)` | program counter is at `lbl` (required) |
| `x = null` / `x != null` | `x` is null / not null (also `x.field`) |
| `x < n`, `x <= n`, `x > n`, `x >= n` | numeric comparison (z3-checked) |
| `x = lit` / `x != lit` | equality with a literal of any sort |

Guards on the same `at(label)` must be mutually exclusive (checked with z3).

### Effects (ops)

| op | meaning |
|---|---|
| `goto lbl` / `goto(lbl)` / `goto *x` | jump (direct, or indirect through a label var) |
| `call(f)` / `ret` | push/pop a frame; return to the op after the call |
| `alloc(x, f1, f2, …)` | allocate a heap object, `x` becomes the owning handle |
| `borrow(y, x)` or `y = &x` | shared borrow: joins `y`'s link with `x`'s (grade 1 → ω) |
| `read(y, x, f)` — `y = x.f` | read a field (pointer reads yield a `ref`, never an `own`) |
| `write(x, f, y)` | write a field |
| `move(y, x)` — `y = move x` | move the owning handle |
| `drop(x)` | free — **only legal when the link is exactly `{own(x), selfOf}`** |
| `x = lit` | assign a value: `42`, `2.5`, `"str"`, `true`, `'sym`, `@label` |
| `x += n` | numeric add |
| `x += h.next.val` | sugar: add a (data) field |

### Values (`cnst` sort)

`int` · `float` · `string` · `bool` · `symbol` (`'name`) · **`@label`** (first-class label)

### Invariants (`inv:`)

`inv:` annotations on a rule declare the pattern that must hold when the rule's
label is reached — for loop rules this is the loop invariant, and it is what lets
`drop(h)` type-check: `h:1` says the head link is *linear* (grade 1), i.e. no borrow
is alive.

## Examples

| file | what it shows |
|---|---|
| `examples/list-sum.lb` | list traversal with invariant-licensed `drop` |
| `examples/dispatch.lb` | all five value sorts in guards |
| `examples/call-and-labels.lb` | functions + first-class labels |
| `examples/bad-drop-borrow.lb` | **rejected**: drop with live borrow (static + runtime) |
| `examples/bad-double-drop.lb` | **rejected**: double free (static + runtime) |

## Architecture

```
src/ast.rs       AST: Program { rules, fns }, Rule, Guard, Op, Value
src/parser.rs    hand-rolled lexer + parser
src/heap.rs      the bigraph: frames stack, objs, link partition; drop = exact-link match
src/checker.rs   static checker: kinds + grades, z3 guard exclusivity
src/runner.rs    dynamic runner: pc = (label, op-index), matcher-enforced safety
src/main.rs      built-in suite + `run <file>` CLI
```

## Known v1 limitations

- Static checking is per-rule (each rule checked against a fresh abstract heap seeded
  from its own `inv:`) — no inter-rule flow yet.
- Object data fields aren't numerically modeled (`acc += h.next.val` is a no-op).
- No I/O, no concurrency, no user-defined structured data beyond flat objects.
- The Rocq machine-checked proof of the core calculus is not done yet (see §10 of the idea doc).
