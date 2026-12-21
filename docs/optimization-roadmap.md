# Optimization roadmap

This document records what the prototype already does at compile time and what
is deliberately left for later. It is a *design note*, not a commitment: the
"bigger" items still listed below are not implemented.

## Already implemented

- **v0.1 — index layer** (`src/opt.rs`): `(label, rule) → priority`, cached
  effective fields, the full `extends` subtype matrix, and function entries.
  The lexer computes line starts once and only formats error locations when
  needed. (The string-keyed `at(label) → rules` map moved into the bytecode
  layer in v0.2.1; tests keep a `cfg(test)` copy.)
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
- **v0.2.1 — flat bytecode IR + dense interned heap** (`src/bytecode.rs`,
  `src/sym.rs`, `src/heap.rs`):
  1. Every source name (labels, vars, field names, dotted paths, array index
     slots) is interned once to a `u32` through one process-global interner,
     so the hot loop never clones or re-splits strings.
  2. The desugared program is lowered once into a flat instruction arena
     (`Ins` with interned operands); the runner fetches ops by array index
     instead of cloning `Op`s per step. The pc stays a logical
     `(label_id, opidx)` pair — guards re-dispatch every step (pinned only
     when proven safe), so `goto l` lowers to a label id, not a raw offset.
  3. Guards compile to a postfix atom pool evaluated with a per-guard cache.
  4. The comptime plan is re-keyed from strings to interned `u32`s once per
     run, so candidate lookup at a label is one `u32` hash probe.
  5. The heap is dense: field ports key on `(obj, interned_field_id)` instead
     of `(obj, String)`, links keep member *counters* (the §2 exact-link `drop`
     check is O(1) instead of cloning the member set), and return addresses
     are `(label_id, opidx)` pairs instead of `"label#opidx"` strings.
  6. Source `(label, opidx)` metadata rides on the lowering, so error messages
     and `LB_TRACE` are byte-identical to the AST-level runner (verified by
     diffing old vs new binaries over all 32 examples + suite + trace mode).

- **v0.2.4 — callable built-ins** (`src/builtins.rs`): `call builtin name(…)`
  and `builtin name` values lower to the *same* arena ops as the dedicated
  syntax, so the dispatch plan above is untouched; `call *x` with a builtin
  constant resolves to the direct op exactly like a known fn constant.

Runtime safety checks — the exact-link `drop`, borrows, field sorts and
subtyping — were not removed. The matcher remains the backstop because the
core calculus has no machine-checked proof yet.

## Bigger items (not implemented)

### 5. Superinstructions / offset-resolved jumps

The v0.2.1 arena keeps the logical pc; resolving `goto l` to a raw instruction
offset and fusing straight-line rule chains into superinstructions would make
loop bodies a single fused step. This needs care: guards re-evaluate per step
(unless pinned), so a raw offset jump must still land on a block boundary that
re-runs dispatch. The checker's `goto_targets` already gives the CFG.

### 6. Typed value slots

Where the checker proves a variable's `Sort`, store it in a typed slot instead
of the `Value` enum (the interned dense heap of v0.2.1 removed the per-field
string hashing, but values are still enum-tagged). This is the deepest change:
it touches the heap representation, `field_values`, and every read/write site.
It needs a careful story for joins, where sorts degrade to ⊤ and values must
fall back to the generic representation.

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
