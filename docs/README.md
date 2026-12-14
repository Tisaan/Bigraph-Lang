# Documentation — λ-bigraph

| doc | who it's for |
|---|---|
| [`tutorial.md`](tutorial.md) | **new users** — build your first program in 9 short steps (all snippets verified against the prototype) |
| [`guides.md`](guides.md) | **practitioners** — task recipes: dispatch tables, state machines, priorities/catch-alls, error handling, list walks, borrows, subtyping, debugging |
| [`safety-model.md`](safety-model.md) | **anyone wondering "why is this safe?"** — the bigraph model of memory, the exact-link `drop` rule, link grades, the sort lattice, §9.5 priorities, and v1 limits |
| [`../prototype/README.md`](../prototype/README.md) | **language reference** — full syntax/ops/guards table, error formats, checker architecture, example index, known limitations |
| [`../ideas/bigraph-memory-safety.md`](../ideas/bigraph-memory-safety.md) | **design doc** — core calculus, safety theorems, restrictions R1–R4, SMT division of labor, build plan, AS-BUILT log |

Quick start (build + run an example):

```sh
cd ../prototype
./build.sh                                  # builds + runs the built-in suite
./target/debug/lambda_bigraph run examples/typed-list.lb
```
