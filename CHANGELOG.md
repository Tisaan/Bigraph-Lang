# Changelog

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

- Optimization layer (`prototype/src/opt.rs`): precomputed rule/priority/type
  indexes reused by the runner and checker; lexer line/column locations are
  computed lazily from precomputed line starts.
- rustfmt applied; clippy clean with `-D warnings`; 7 regression tests.
- `./build.sh --release` now runs the release binary.

### Known limitations

See `prototype/README.md` → Known v1 limitations (no Rocq proof, no SMT
invariant inference, no I/O/concurrency/arrays/cycle GC).
