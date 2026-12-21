# Documentation — λ-bigraph

| doc | who it's for |
|---|---|
| [`tutorial.md`](tutorial.md) | **new users** — build your first program in 10 short steps, ending with built-ins and state signatures (§9.9); all snippets verified against the prototype |
| [`guides.md`](guides.md) | **practitioners** — task recipes: dispatch tables, state machines + named paths, priorities/catch-alls, error handling, list walks, borrows, subtyping, built-in calls, debugging |
| [`safety-model.md`](safety-model.md) | **anyone wondering "why is this safe?"** — the bigraph model of memory, the exact-link `drop` rule, link grades, the sort lattice, §9.5 priorities, §9.6 named paths, §9.7 scopes, §9.8 one-sort, §9.9 callables/signatures, and v1 limits |
| [`language-reference.md`](language-reference.md) | **language reference** — full syntax/ops/guards table (incl. `call builtin …` and `state 'name(params)`), error formats, checker architecture, index of all 45 examples, known limitations |
| [`optimization-roadmap.md`](optimization-roadmap.md) | **optimization notes** — what is specialized at compile time today, and the bigger changes (superinstructions, typed value slots, speculative fast paths) left for later |
| [`../ideas/bigraph-memory-safety.md`](../ideas/bigraph-memory-safety.md) | **design doc** — core calculus, safety theorems, restrictions R1–R4, SMT division of labor, build plan, AS-BUILT log |

Quick start (build + run an example):

```sh
./build.sh                                  # builds + runs the built-in suite (from repo root)
./target/debug/lambda_bigraph run examples/call-builtin.lb
```
