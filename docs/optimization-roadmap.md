# Optimization roadmap

This document records what the prototype already does at compile time and what
is deliberately left for later. It is a *design note*, not a commitment: none of
the "bigger" items below are implemented.

## Already implemented

- **v0.1 — index layer** (`src/opt.rs`): `at(label) → rules`, `(label, rule) →
  priority`, cached effective fields, the full `extends` subtype matrix, and
  function entries. The lexer computes line starts once and only formats error
  locations when needed.
- **v0.2 — comptime dispatch** (`src/compile.rs`): a literal-fact fixpoint over
  the goto CFG (keep-if-equal at joins), statically false guards pruned, and
  direct dispatch for labels with a single statically true guard.
- **Cheap specialization (same v0.2 release)**:
  1. `goto *x` / `call *x` become direct `goto` / `call` when the held label or
     function is a compile-time constant.
  2. Rule selection is pinned for the whole rule body when the static
     dependency check proves no guard input is written by its effects.
  3. Remaining candidates are evaluated in precomputed priority order with
     common guard atoms cached (CSE), stopping at the first true rule.
  4. Z3 proves guards unsatisfiable under the incoming facts, pruning branches
     that literal facts alone cannot rule out.

Runtime safety checks — the exact-link `drop`, borrows, field sorts and
subtyping — were not removed. The matcher remains the backstop because the
core calculus has no machine-checked proof yet.

## Bigger items (not implemented)

### 5. Flat bytecode with resolved jumps

Replace `pc = (label, opidx)` plus per-step `Op` cloning with basic blocks and
direct block indices; resolve `goto l` to an offset at compile time and fuse
straight-line rule chains into superinstructions. The checker's `goto_targets`
already gives the CFG. This would remove label-string lookups and per-step
allocation, and make loop bodies a single fused step. Every instruction would
need source `(label, opidx)` metadata to keep error messages and `LB_TRACE`
faithful.

### 6. Typed/dense value layout

Where the checker proves a variable's `Sort`, store it in a typed slot instead
of the `Value` enum, and index fields by `(type, field)` offsets instead of
`(Name, String)` hash keys. This is the deepest change: it touches the heap
representation, `field_values`, and every read/write site. The payoff is the
disappearance of per-field hashing and enum dispatch in hot loops. It needs a
careful story for joins, where sorts degrade to ⊤ and values must fall back to
the generic representation.

### 7. Speculative fast paths with deoptimization

Compile a `drop` (and possibly `borrow`) for the proven grade-1 / no-field-port
case: a quick link-size check with a fallback to the full exact-link matcher.
This is listed last on purpose — without the Rocq proof, making the fast path
authoritative would trade away the operational safety guarantee. Keep the
matcher as the final arbiter even when the static proof is strong.

## Constraints that apply to all future work

- Joins degrade facts to ⊤; never "pick a branch" — a merge must keep only what
  every incoming path agrees on (the `alive` and `lit` lattices already follow
  this rule).
- Nullness, field paths and indirect control flow with no static target stay
  dynamic.
- Any comptime decision that affects safety must keep the runtime matcher as
  backstop; any decision that affects diagnostics must preserve source PCs and
  trace output.
