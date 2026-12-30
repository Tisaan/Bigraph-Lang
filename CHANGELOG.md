# Changelog

## 0.2.6 — 2026-12-30

On top of 0.2.5:

- **General expressions in guards**: Guard RHS now accepts general
  expressions (not just constants) — arithmetic, field access, indexing, and
  calls to simple-pure functions. `when (x > y * 2)` and
  `when (x == call(base, 4))` both work. Calls in guards require the function
  to be *simple-pure* (body contains only `Assign`/`Add`/`EvalExpr`/`Ret` with
  literal and local-var operands).
- **Compile-time constant folding for pure calls**: Calls to simple-pure
  functions with all-literal arguments are evaluated at compile time during
  desugaring and replaced with literals. `call(base, 4)` becomes `5`.
- **Counterexample-driven error messages with colored output**: When Z3 finds
  overlapping guards (SAT), the error message now includes a counterexample
  showing variable values that satisfy both guards, with ANSI color coding.
  Example: `rules 'r1' and 'r2' ... counterexample: x = 4.0`.
- **Simplified SMT-inferred loop invariants**: Loop rules (self-goto) without
  explicit `inv:` annotations now automatically get constraints inferred from
  guard checks. If the guard tests `x == null`, the inferred invariant includes
  `x: null`; `x != null` implies `x: notnull`. Numeric bounds (`x < 4`,
  `x >= 0`) and boolean equalities (`flag == true`) are also inferred and
  verified against known literal values in the summary.
- **Lossless type projection via `ParamType::FullType`**: `FnSig::call_sig()`
  now emits `ParamType::FullType(Type)` when full parameter/return types are
  available, preserving `@T`, `[T; n]`, `map[K, V]`, fn signatures, and unions
  that would be erased by the `(VarKind, Option<Sort>)` projection. The checker
  validates arguments and return bindings against the full type.
- **Deep structural type checking (issues 1+6)**: Call arguments and return
  values are now checked against full structural types — arrays compare element
  types and lengths, maps compare key/value types, handles compare target type
  names. `Type::fits()` provides structural subtyping; `Summary::reconstruct_type()`
  rebuilds a `Type` from the checker's parallel maps so `Type` serves as the
  unified representation at the call-checking boundary. Fn values are resolved
  to their full `FnSigType` via the program, enabling detailed signature
  comparison at the call site.
- **Indirect calls in expressions (`Expr::CallVar`)**: `call *f(args)` now
  works in any expression position, not just as a statement — `ret call *f(x)`,
  `x = call *f(y) + 1`, etc. Added `Expr::CallVar` variant, parser support,
  and flattening to `Op::CallVar` pre-ops.
- **General expressions in `ret`**: `ret` now accepts arbitrary expressions
  like `ret n.val + a[0]` and `ret a[0] + a[1] * 2`. Fixed the parser's field
  fast-path to only trigger when the field access is the complete expression.
- **Chained indexing**: `a[0][0]` now works in expressions. `Expr::Index` takes
  `Box<Expr>` as its base, and `flatten_expr` recursively flattens nested
  indexing into separate `ArrayRead` pre-ops. The `ArrayRead` builtin's return
  type propagation now registers nested containers correctly.
- **Chained field access**: `a[0].field` now works. `Expr::Field` takes
  `Box<Expr>` as its base, enabling arbitrary chained access like
  `a[0][0].field` and `a[0].field.subfield`.
- **Audit fixes — soundness & correctness**:
  - `eval_isnull_at` now correctly treats `Some(Value::Null)` as null
  - Numeric guards reject non-numeric operands instead of coercing to 0.0
  - Cross-state `goto` clears the destination scope before transferring vars
  - Self-move (`x = move x`) is a no-op instead of corrupting the heap
  - Recursion depth limits in runner (`do_call`) and parser (`parse_expr`)
  - `join_heaps` deduplicates ports (was double-counting shared ports)
  - `Heap::drop` cleans up stale `values`/`field_values` entries

## 0.2.5 — 2026-12-24

On top of 0.2.4 (v0.2.4 is frozen):

- **Map type and symbol/string indexing**: `map['sym, V]` and
  `map[string, V]` allocated with `alloc(m, map[K, V])`. Symbol and string keys
  are separate sorts; keys can be literals (`'a`, `"a"`) or variables of the
  matching sort. `m[k] = v`, `v = m[k]`, `m[k] = null` (delete), `len(m)`.
  Values may be data sorts, union types or `@Type` pointers (real link edges
  subject to the §2 exact-link `drop` rule).
- **Map collection built-ins**: `map_has(m, k)`, `map_remove(m, k)`,
  `map_filter(m, pred)` (returns a new map of the same key/value sorts),
  `map_find(m, pred)` (first matching value or `null`), with `fn` callback
  checking like the array higher-order ops.
- Maps are `own` handles usable in `var m: map[K, V]`, fn params/returns, and
  state entry signatures; `map[K, V]` is not allowed as a custom-type field or
  array element sort (those would need link-edge ownership rules of their own).
  Arrays remain `int`-indexed.
- **Custom-type index signatures**: a product type may declare at most one
  index signature — `[key: 'sym]: V` or `[key: string]: V` — which is the only
  thing that enables bracket indexing (`b['val]`, `b[k] = v`, `b['val] = null`,
  reads/writes/delete governed by the signature's key and value sorts).
  Named fields are dot-only (`b.next`); a type without an index signature
  rejects all bracket indexing at compile time, even for indices matching a
  field name. Index-signature entries reuse the map rules: pointer values
  (`@T`) join real link edges, so a live entry blocks `drop(b)` until removed
  (§2 exact-link rule). Index signatures are not allowed on ADT variants.
- **Builtins as member methods**: every builtin is callable on its main
  argument — `a.push(v)`, `a.pop()`, `a.filter(f)`, `a.find(f)`, `a.sort(c)`,
  `a.count()`, `m.has(k)`, `m.remove(k)`, `h.drop()`, `x.add(n)`, `a.len` —
  while `call builtin …` and first-class `builtin name` stay supported.
- **Goose-style resizable arrays**: `T[>..]` (grow-only) and `T[>..<]`
  (grow-shrink), following [Goose](https://github.com/aardappel/goose).
  Growth never moves existing slots, so references into the array stay
  valid across pushes; `a.push(node)` on a `@T` array returns a stable ref.
  `a.pop()` (grow-shrink only) returns the last element; `a.len` / `len(a)`
  is the live length and `a[i]` has a dynamic bound. Pointer elements join
  real link edges, so a live element blocks `drop` (§2 exact-link rule).
- **Link pattern with search depth**: `when (link(x, y, depth)) => …` —
  §8.1 structural guard evaluated at runtime (not an SMT constraint).
  Default depth 1 is a direct `@T` field edge (`x`'s object points at `y`'s);
  `depth > 1` (literal or int var) bounds the number of hops; `depth <= 0`
  is unbounded reachability (≥ 0 hops, the former `link*`).
- **Optional / default / named arguments**: `fn f(a: int, b: int = 2)` makes
  defaulted parameters optional (required params must come first); call sites
  may use named arguments `call(f, 1, b = 5)` in any order after positional
  ones. `sugar::resolve_call_args` expands defaults and reorders named args
  into positional form before checking; duplicates, unknown names and missing
  required parameters are compile errors. Default values are general
  expressions (literals, caller-scope vars, arithmetic `+ - * / %`, unary `-`,
  comparisons, logical `&& || !`, parentheses, `call(f, …)`), evaluated at the
  call site only when omitted and type-checked against the parameter's sort.
  The same expression grammar is now accepted wherever a value was accepted:
  assignments, field and array writes, `+=`, `ret`, calls and guard RHS
  (constant-folded for z3).
- **Unified call checking**: `CallSig` / `ParamType` (dependent parameter
  types `ReceiverKey`, `ReceiverElem`, `ReceiverIndex`, plus `Kind` /
  `OwnMove` for user functions) replace per-op checks; `Builtin::sig()` /
  `sig_of()` are removed, and `FnSig::call_sig` brings user `fn` calls under
  the same `Summary::check_call`.
- **Numeric grades (R5)**: invariant constraints accept exact counts `[h: 2]`;
  checked against the {0,1,ω} lattice as 0 → null, 1 → linear, n ≥ 2 → ω.
- New examples: `map-basics.lb`, `custom-index.lb` (positive),
  `bad-map-key.lb`, `bad-map-value.lb`, `bad-custom-index-field.lb`,
  `grow-array.lb`, `grow-array-ptr.lb`, `method-calls.lb`, `link-depth.lb`
  (positive), `bad-grow-only-pop.lb`, `bad-grow-ptr-drop.lb` (negative).
  182 unit tests + 18-case suite, 74 examples (33 positive exit 0, 41 `bad-*` exit 1).
  The suite now covers maps, index signatures, Goose grow arrays, stable
  pointer refs, `link`, numeric grades, and static + dynamic negative cases.
- Docs: Maps section + ops table + example index in the language reference,
  README tour / status / releases, guides, safety model, tutorial.

## 0.2.4 — 2026-12-23 (retagged)

The `v0.2.4` tag was force-moved to this release (superseding the earlier
0.2.4 commit; includes all of 0.2.5 below):

- **Higher-order array built-ins** (v0.2.4): `array_filter(a, pred)`,
  `array_find(a, pred)`, `array_sort(a, cmp)` and `array_count(a)` take declared
  `fn` values as callbacks over fixed-size arrays `[T; n]` (data elements).
  `filter` and `sort` return a **new** `[T; n]` array (the source is borrowed,
  not consumed); `filter` packs kept elements from index 0 and leaves trailing
  slots empty (`null`), which `array_count` counts. `find` returns the first
  truthy element or `null`. Callbacks can also be supplied via first-class
  built-in values (`bf = builtin array_filter; out = call *bf(a, pred)`).
- **Callback checking**: the checker verifies the callback var holds a `fn`
  value and, when the fn name is known, checks arity, parameter sorts against
  the array element sort, and the return sort (`int|bool` predicate, `int`
  comparator). The runner invokes callbacks in their own frame per element /
  comparison; §9.10 definite assignment guards the array/callback args too.
- **Var-to-var numeric guards**: `a < b`, `a <= b`, `a > b`, `a >= b` (SMT
  discharged, with `Not` flipping) so comparator fns can compare two arguments.
- **Union types and function-signature types**: `T1 | T2 | …` is allowed in
  every type position (`var`, fn params/returns, state entry signatures, typed
  fields, array elements), with kind-coherent unions (value sorts or handles).
  Function-signature types come in nominal `fn name(p: T, …) -> T` and
  structural `fn(T, …) -> T` forms; they are checked on assignment and on
  `call *f(…)`. Bare `fn` in type position is now a hard parse error
  (`var f: fn`, params/fields `fn`), while `f = fn helper` values are unchanged.
- **Invariant syntax cleanup**: `inv:` is no longer needed inside `[…]` —
  `rule r [h:own, h:1]` and `while [h:own, h:1] (cond) {…}` are canonical;
  legacy `[inv: …]` is still accepted for compatibility. Loop invariants
  themselves remain optional (inferred from the incoming flow).
- New examples: `array-hof.lb`, `union-sig.lb` (positive),
  `bad-array-hof-callback.lb`, `bad-array-hof-signature.lb`,
  `bad-union-assign.lb`, `bad-bare-fn-type.lb`, `bad-fn-signature.lb`
  (negative). 121 tests, 57 examples (19 positive exit 0, 38 `bad-*` exit 1).
- Docs: higher-order array built-ins + var-to-var guards in the language
  reference (grammar, guard table, ops table, example index), README tour /
  status / releases, guides, safety model, tutorial.

## 0.2.5 — 2026-12-21

On top of 0.2.4 (§9.9 uniform callable surface + state entry signatures):

- **§9.10 declaration-only variables**: `var x: T` declares `x` with a
  kind/sort but no value yet. `T` is the same type set as fn parameters
  (`int | float | string | bool | sym | label | fn | own | ref | const`).
  One declaration per variable — a second `var x: …` in the same rule is a
  compile error. The declared sort is enforced by §9.8 as usual.
- **Definite-assignment check** (static, must-analysis): a declared var must
  be assigned on *every* path before it is read (`acc += x`, `drop(x)`, call
  args, …), before it crosses a state boundary (`goto('s, x)`, `goto('s, *)`,
  `goto('s, @)`), and before the program halts. At joins the unassigned set
  joins by **union** — a var assigned on only one `if` branch stays
  unassigned after the join, and a `while` loop may run zero times. Reads and
  cross-state gotos of unassigned vars are compile errors.
- AST/bytecode: `Op::Declare(name, VarKind, Option<Sort>)` /
  `Ins::Declare(u32, VarKind, Option<Sort>)`; the runner treats it as a no-op
  (the checker is authoritative). Backward compatible: plain assignments still
  introduce+value a var in one step.
- New examples: `var-decl.lb` (positive), `bad-var-unassigned.lb`,
  `bad-var-branch.lb`, `bad-var-goto.lb`, `bad-var-redeclare.lb` (negative).
  New tests: parser (`var x: T` → `Op::Declare`, all type keywords), checker
  (unassigned read / one-branch / zero-trip-loop / re-declare / sort-mismatch /
  cross-goto / `*` / drop-before-assign rejected; both-branches and own+alloc
  accepted), runner (var-decl program runs, acc correct). 104 unit tests.
- Docs: §9.10 in the language reference (syntax, definite-assignment rules,
  ops-table row, example index, checker-notes join rule), README quick tour +
  status + releases, tutorial step, guides checklist, safety-model note.
- Gates: fmt, clippy -D warnings, 104 tests, 6-case suite (debug + release),
  50 examples (17 positive exit 0, 33 `bad-*` exit 1), links OK.

## 0.2.4 — 2026-12-21

On top of 0.2.3 (state-scoped variables + `goto(*)`/`goto(@)` sugar):

- **§9.9 uniform callable surface**: the function-like instructions (`alloc`,
  `borrow`, `read`, `write`, `write_null`, `move`, `move_field`, `drop`, `len`,
  `array_read`, `array_write`, `add`) are also **built-in functions** callable
  via `call builtin name(args)` / `dst = call builtin name(args)`; the old
  dedicated syntax remains as sugar and lowers to the same ops, so ownership /
  exact-link drop semantics (§2) are unchanged.
- **First-class built-ins**: `op = builtin drop` yields a `Value::Builtin`;
  `call *op(h)` is statically checked against the built-in registry signature
  (`src/builtins.rs`) and dispatched at runtime to the same op.
- **State entry-interface signatures**: `state 'mid(n: int, acc: int) { … }`
  declares the params every `goto('mid, …)` must supply — explicit lists and
  `@` match exactly (arity + kinds + sorts), `*` requires all declared params
  (extra vars tolerated). Checked in the checker's propagation loop.
- `goto`, `ret`, `call` stay special control-flow instructions.
- Plain `dst = src` on a value var is now a copy (`Op::Copy`), not an
  ownership move.
- New examples: `call-builtin.lb`, `state-signature.lb` (positive),
  `bad-state-signature.lb`, `bad-builtin-kind.lb` (negative). New tests:
  parser (state header sig, `builtin` value, builtin call lowering), checker
  (goto-vs-signature, `call *builtin`), runner (end-to-end builtin calls).
- Docs: full documentation rewrite for v0.2.4 — §9.9 in the language reference
  (grammar, built-in call table, state header signatures, example index),
  README quick tour, tutorial step 9, guides §3c/§8/§11, safety-model §8,
  optimization roadmap note. 89 unit tests.
- Gates: fmt, clippy -D warnings, 89 tests, 6-case suite (debug + release),
  45 examples (16 positive exit 0, 29 `bad-*` exit 1), links OK.

## 0.2.3 — 2026-12-21

On top of 0.2.2 (state-centric syntax, named paths, required `rule start`):

- **State-scoped variables (§9.7)**: `goto('state, x, y)` carries only the listed
  variables into the target state's entry interface; `goto('state)` passes
  nothing. Own handles move (link rewired, source loses the binding); value
  variables copy. Literal goto args are a parse error; passing an undefined var
  or reading a var not carried is an error. Same-state gotos (loop back-edges,
  sugar labels) share the full scope; `call`/`ret` move values across fn
  frames. Final vars print as `state.name = value`.
- **One variable, one sort (§9.8)**: a var may hold only one static sort in its
  whole scope. Reassignment to a different sort is a compile error
  (`variable 'x' already holds sort int — one variable holds one sort (§9.8)`),
  and so is a join where the same var arrives with two different sorts
  (`variable 's' receives different sorts on different paths into a state …`).
  The numeric family (int/float/`num` from `+=`) is compatible; ⊤ never
  conflicts; handles are governed by §2/§9.7, not this rule.
- `goto('state, *)` sugar: passes the **whole current scope** into the target
  state; it must stand alone (`goto('state, *, n)` is a parse error). Works in
  the parser, checker (projection keeps everything), compile facts, and
  runner (expands to all vars of the source scope, own handles still move).
- `goto('state, @)` sugar: forwards the **same entry interface** the current
  state was entered with; it must stand alone (`goto('state, @, n)` is a parse
  error). A bare `@` lexes as a new token (distinct from `@label` values).
  Works in the parser (`Arg::SameAsEntry`), checker (projection = incoming
  summary, not post-body context), compile facts, and runner (expands to the
  recorded entry interface of the current scope).
- New negative examples: `bad-scope-var.lb`, `bad-scope-goto-arg.lb`,
  `bad-scope-read.lb`, `bad-sort-reassign.lb`, `bad-sort-join.lb`,
  `bad-goto-star-mix.lb`, `bad-goto-at-mix.lb`; new positive `goto-star.lb`,
  `goto-at.lb`.
- Docs: §9.7 + §9.8 in the language reference, README, guides, safety model,
  tutorial. 82 unit tests.
- Gates: fmt, clippy -D warnings, 82 tests, 6-case suite (debug + release),
  41 examples (14 positive exit 0, 27 `bad-*` exit 1), links OK.

## 0.2.2 — 2026-12-18

**Breaking syntax change** (see `ideas/0.2.2-new-syntax.md`): states now own
their rules and priorities; state relations become **named paths**; variables
become **state-scoped** (§9.7).

- A state is `state 'name [on 'path, …] { … }`; state names start with `'`.
  Rules and `priority (a > b)` directives live **inside** the state body —
  top-level `rule`/`priority` declarations and the old `state a { after: …;
  not: … }` form are gone.
- A rule is `rule n { [when (cond) =>] ops }`: no `at()` in its guard (the
  enclosing state is the label), and `when … =>` is optional for unconditional
  rules.
- State relations (§9.6) are now **named paths**: `path 'gate = 'start -> 'mid => 'fin`
  attached with `state 'fin [on 'gate]`. Links are static assertions over the
  goto CFG: `'a -> 'b` is **dominance** (every entry→'b path passes through
  'a), `'a => 'b` is a direct predecessor — several `=>` sources on one state
  union into its allowed-predecessor set — and `!'c` excludes `'c` from all
  entry→endpoint paths. A trailing arrow with no target opens the path (the
  attaching state becomes its endpoint); `use 'base` extends an earlier path.
  If any rule uses `goto *x`/`call *x`, path checks are skipped (conservative).
- Function bodies may omit a trailing `ret`: an implicit unit `ret` is added
  in desugar.
- The entry rule `start` is now **required**: `state 'start { rule start { … } }`
  — the implicit `start` that jumped to the first rule is gone (parse error
  when missing; `rule start` must live in `state 'start`). Only the halt label
  `end` stays implicit.
- **State-scoped variables (§9.7)**: `goto('state, x, y)` carries only the
  listed variables into the target state — the entry interface.
  `goto('state)` passes **nothing**. Goto arguments must be variables
  (literals are a parse error) and must be defined in the source state
  (compile error otherwise). Own handles **move** (link rewired into the
  target scope, source loses the binding); value variables **copy**. Reading
  a var that was not carried is an error. Same-state gotos (loop back-edges,
  sugar `__if_*`/`__while_*`/`__match_*` labels) share the full scope.
  `call`/`ret` move args/results across fn frames the same way. Final vars
  print as `state.name = value`. New negative examples: `bad-scope-var.lb`,
  `bad-scope-goto-arg.lb`, `bad-scope-read.lb`.
- All 35 examples, the built-in suite and every test fixture were migrated;
  every doc snippet re-verified (§9.7 in the language reference, README,
  guides, safety model, tutorial). 74 unit tests.
- Gates: fmt, clippy -D warnings, 74 tests, 6-case suite (debug + release),
  35 examples (12 positive exit 0, 23 `bad-*` exit 1), links OK.

## 0.2.1 — 2026-12-16

Breaking change: functions are independent of rules.

- `fn name = label` is now a **parse error**; functions no longer alias rule
  labels and have no `at()` precondition.
- New declaration `fn name(p1: T, …) -> R { ops }` with explicit parameters,
  return type and body. `call(f, args)` / `dst = call(f, args)` and
  `call *cb(args)` / `dst = call *cb(args)` pass values by copy, `own` handles
  by move and `ref` handles by borrowing; `ret v` binds into the caller's `dst`.
- Call results and function values carry signatures, so dynamic dispatch
  (`call *cb`) is statically checked. Returning a borrow is rejected.
- Function bodies compile to unguarded rules at reserved labels; the checker
  seeds them from declared parameters. The built-in suite and `call-and-labels`
  / `fn-value` examples were migrated; docs and the design log updated.
- Fixed-size arrays `[T; n]`: `alloc(a, [int; 4])`, `a[i]` read/write,
  `a[i] = null` for pointer elements, `len(a)`. Indices are `int` only;
  literal indices are bounds-checked statically and all accesses are checked
  by the runtime matcher. `string`/`sym` keys and a generic `Index` protocol
  are recorded as deferred.
- ADTs (sum types): `type Shape = Circle { r: int } | Square { side: int } | Point`.
  `alloc(x, Circle)` tags the new object with the immutable variant `Circle`
  (heap metadata; the exact-link `drop` rule is unchanged). `x is Circle` is a
  guard (rules and `if`/`while` conditions); `match x { Circle { … } | _ { … } }`
  desugars to `IsCtor`-guarded dispatch rules (the `_` arm negates the named
  constructors, so z3 exclusivity still holds) and is checked **statically
  exhaustive**. Field access is variant-checked (every possible variant must
  declare the field). `@Shape` accepts any variant of the ADT (width subtyping);
  product `extends` depth subtyping is unchanged. `x += y` (variable rhs) added.
- State relationships (§9.6): new top-level directive
  `state a { after: b; not: c }`, checked statically over the goto CFG
  (`src/checker.rs::check_state_rels`). `after: b` means `b` dominates `a`
  (every path from the entry to `a` passes through `b`); `not: c` means no
  path to `a` visits `c`. Violations are compile errors, like the dead-state
  and priority checks. Indirect control flow (`goto *x` / `call *x`) is
  handled conservatively (edges to every declared state — sound, never a
  false rejection). New examples: `state-relations.lb`, `bad-state-after.lb`,
  `bad-state-not.lb`. New checker tests (dominance, forbidden reachability,
  unknown-state typo checks, indirect-goto conservatism).
- Representation pass (semantics unchanged; output verified byte-identical to
  the previous build on the suite, all 29 examples and `LB_TRACE`):
  - New `src/sym.rs`: one process-global interner maps every label, variable,
    field name, dotted path and array index slot to a stable `u32`, so the hot
    loop never clones or re-splits strings. The checker's heap-join
    `PartialEq` relies on this (ports from different heaps compare equal
    iff structurally equal).
  - New `src/bytecode.rs`: the desugared program lowers once into a flat
    instruction arena with interned operands; guards compile to a postfix atom
    pool with a per-guard cache; the comptime dispatch plan is re-keyed to
    `u32` ids. The pc stays a logical `(label_id, opidx)` — guards
    re-dispatch every step unless pinned — and error messages/`LB_TRACE` are
    unchanged.
  - Dense heap (`src/heap.rs`): field ports key on `(obj, interned_field_id)`;
    each link keeps member counters plus the singled-out own/self ports, so
    the §2 exact-link `drop` check is O(1) instead of cloning the member set;
    return addresses are `(label_id, opidx)` instead of `"label#opidx"`.
  - The link partition is still the semantic model and `drop` still fires only
    when the link is exactly `{own(x), selfOf(s)}` — the runtime safety
    backstop is untouched (no machine-checked proof yet).
- Deeper test suite (57 unit tests): IR-lowering checks in `src/bytecode.rs`
  (block/arena partition, interned operands, postfix guard pool, fn labels,
  `op_to_ast` round-trip, numeric array-slot interning), heap unit tests in
  `src/heap.rs` (exact-link counters, borrow/pointer-field blocking of drop,
  move-along-edge, frame transfer/ret, array slots, cross-heap structural
  port equality, lattice join), and end-to-end runner tests in `src/runner.rs`
  (loops + drop, typed-list move walk, fn/label/indirect call, priority,
  arrays, ADT match, sugar, floats — plus runtime rejections: drop-with-borrow,
  double-drop, UAF read/write, drop-through-field, move-into-occupied,
  stuck goto, wrong-sort write, OOB, step limit, no-guard halt, and the
  byte-exact error message shape).
- `run <file>` now prints the final value of **every** top-level variable
  (sorted by name), not just `acc`: value vars as `name = Int(5)` etc.,
  handle vars as `name = own(obj N)` / `ref(obj N)` / `null`
  (`Runner::final_vars`, `src/runner.rs`).
- Ergonomic sugar (fully backward compatible — explicit forms unchanged):
  - In a rule, `at(name)` may be omitted when it equals the rule name:
    `rule work { when n == 1 => … }` ≡ `when at(work) && n == 1`; bare
    `when =>` means `when at(name) =>`. Guard parens are optional in this
    position (`when n == 1`, `when h.next == null`); still required in
    `if`/`while` conditions.
  - A rule whose effect does not end in `goto`/`ret` gets an implicit
    `goto(end)` (desugar, `src/sugar.rs`) — no trailing `goto(end)` needed.
  - `done` documented as a halt label like `end` (no forwarding rule needed);
    the 32 examples were migrated to the short forms.
- Verified: 65 unit tests, 6-case suite, 32 examples.

## 0.2.0 — 2026-12-15

Comptime path specialization.

- New `src/compile.rs`: a literal-fact fixpoint over the goto CFG (keep-if-equal
  at joins) decides which guards can fire at each label. Statically false
  candidates are pruned; when exactly one candidate remains with a statically
  true guard, the runner skips guard evaluation and priority sorting entirely
  (direct dispatch). Everything else uses the ordinary dynamic matcher.
- Cheap specializations in the same release:
  - `goto *x` / `call *x` compile to direct `goto` / `call` when the held label
    or function is a known constant.
  - Rule selection is pinned for a rule's whole body when its effects cannot
    write any guard input (including competing guards and dotted field paths).
  - Remaining guards are evaluated in precomputed priority order with shared
    atoms cached, stopping at the first true rule; no per-step priority sort.
  - Z3 prunes guards proven unsatisfiable under the incoming facts (shared with
    the checker's exclusivity encoding).
- `Add` values are deliberately not folded, so the fixpoint converges in loops;
  joins use keep-if-equal, so conflicting branches never produce a false fact.
- `docs/optimization-roadmap.md` records the remaining, bigger items (flat
  bytecode, typed/dense value layout, speculative fast paths).
- Runtime safety checks (exact-link `drop`, borrows, field sorts/subtyping) are
  unchanged — the matcher remains the backstop.
- Verified: 12 unit tests, 6-case suite, 24 examples.

## 0.1.0 — 2026-12-15

First tagged release of the λ-bigraph prototype.

### What's in it

- **Rule language**: `at(label)` program counter, guarded rules, explicit
  per-state priorities, `if`/`while` sugar, custom types with nominal
  `extends` subtyping, first-class labels and functions.
- **Safety by pattern matching**: `drop` fires only when the link is exactly
  `{own(x), selfOf(s)}`. The static checker (worklist fixpoint + Z3 guard
  exclusivity) and the dynamic runner agree on all 24 example programs
  (9 positive, 15 negative).
- **Equality syntax**: guards and conditions use `==`; a bare `=` is rejected
  there and remains assignment in effects. All examples and docs migrated.

### Fixes in this release

- Cross-branch double-drop: the checker's `alive` lattice join no longer
  marks a var alive when some incoming path already dropped it.
- Fractional guard overlap: Z3 constants use exact rationals instead of
  truncating literals to `i32`, so overlapping guards can't be declared
  exclusive by mistake.
- `y = &x` borrow sugar now lexes and parses (bare `&` support).

### Engineering

- Optimization layer (`src/opt.rs`): precomputed rule/priority/type
  indexes reused by the runner and checker; lexer line/column locations are
  computed lazily from precomputed line starts.
- rustfmt applied; clippy clean with `-D warnings`; 7 regression tests.
- `./build.sh --release` now runs the release binary.

### Known limitations

See `docs/language-reference.md` → Known v1 limitations (no Rocq proof, no SMT
invariant inference, no I/O/concurrency/arrays/cycle GC).
