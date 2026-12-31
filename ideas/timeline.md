# Timeline
>Done during 0.2.2

## 0.2.3
- explicite context passing
- variabele can hold one type not type T
## 0.2.4
- rewrite of builti--in call
- array method: filter, find, sort, count
- Union and function signature type
## 0.2.5
- Map
- resizable array (Goose-style T[>..] / T[>..<], a.push/a.pop, member builtins)
- index signature
- numeric grade (R5, [h: n])
- Deeper link pattern (link(x, y, depth))
- optinal paramater
## 0.2.6
- [x] Counterexample-driven error messages (Z-3), colored error message
- [ ] path-sensitive join pruning with z3
- [x] SMT-inferred loop invariants (simplified: Null/NotNull from guards)
- [x] General expressions in guards (EqExpr/NeExpr/CmpExpr)
- [x] Compile-time constant folding for pure calls
- [x] ParamType::FullType — lossless type projection
- [x] Deep structural type checking (Issues 1+6)
- [x] Expr::CallVar — indirect calls in expressions
- [x] General expressions in ret
- [x] Chained indexing (a[0][0])
- [x] Chained field access (a[0].field)
- [x] Audit fixes: eval_isnull_at, numeric guards, cross-state scope, self-move, recursion limits, join_heaps dedup, heap destruction cleanup, higher-order callback depth limit, Z3 eq_v per literal, can_pin read/write sets, Issue 4 runtime type checking (primitives + handles + containers)
## 0.3.X
- IO
- Effect
- repl
- General expressions on LHS of guard comparisons (currently LHS must be a
  simple var; RHS can be arbitrary expressions via EqExpr/NeExpr/CmpExpr).
  Would require: Z3 encoding of expression evaluation, runtime expression
  evaluation in guard context, static analysis of expression purity.

## 0.4.X
- Concurent
- comptime

## 0.5.X
- Rocq Prover