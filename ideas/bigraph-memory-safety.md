# λ-bigraph: a core calculus with structural memory safety

*Idea — 2026-12-11. Status: sketch, not yet validated by a full proof.*

**Design in one paragraph.** A program state is a closed bigraph: the *place graph* is the memory layout (one `root`, stack `frame`s, heap `obj`s), the *link graph* is the pointer structure (an address is a name; a link groups every port that references the same target together with the target's `self` port). Execution is bigraphical reaction: each language operation is a rule `L ⇒ R`. Memory safety is then the invariant *"every address name referenced by a port belongs to a live object on the same link"* — and the one rule that could break it (`drop`) has its safety premise *built into pattern matching*, not asserted separately.

## 1. States

A state `G` is written as a nested term (places) plus a link set:

```
root(
  frame( own(x), ref(y) ),
  obj(self: s, f)
)
links:  {x, s, y}   {f, t}   {z}
```

**Name sorts:** `A` (address), `D` (data), `I` (inner/null). Links only join compatible sorts. A singleton link `{x}` means "port `x` is null".

**Controls:**

| control | ports | meaning |
|---|---|---|
| `root` | — | unique top node; parent of frames and objects |
| `frame` | — (children are locals) | one stack frame |
| `own(x)` | 1, A-sorted | local holding an **owning** reference (linear) |
| `ref(x)` | 1, A-sorted | local holding a **shared** borrow |
| `cnst(x)` | 1, D-sorted | local holding a data value |
| `obj(self: s, f₁…fₙ)` | `self` A-sorted + fields | heap object; `self` is its address |

**Well-formedness** `W(G)`: exactly one `root`; `obj`s are children of `root`; locals are children of a `frame`; every port is on exactly one link; an A-sorted link contains exactly one A-name (the target's address) plus the target's `self` port plus any number of referencing ports.

**Key invariant — the safety property:**

> **Inv(G):** every link containing an A-name `s` also contains the `self` port of exactly one `obj` whose self name is `s`, and at most one `own` port.
>
> *Dangling pointer* := an A-name on a link whose object is gone. *Use-after-free / double-free state* := a reachable state containing a dangling name.

## 2. Reaction rules

Context notation: `F[–]` is a frame with a hole, `C` the rest under `root`. `s#` = fresh name. The crucial device: **an A-name that is an *inner* name of the redex can only match a link with exactly the redex's endpoints — the context cannot extend it. An *outer* name (interface) may be extended.** `drop` uses the first; everything else uses the second.

**alloc(x)** — x must be null:
```
root( F[own(x)], C )          root( F[own(x)], C, obj(self: s#, f₁…fₙ) )
links: {x}            ⇒       links: {x, s#}, {f₁}, …, {fₙ}
```

**borrow(y := &x)** — s is *outer* in the redex, so existing refs don't block:
```
root( F[own(x)], obj(self: s, …), C )   links ⊇ {x, s}
⇒  root( F[own(x), ref(y)], obj(self: s, …), C )   links: {x, s} ↦ {x, s, y}
```

**read(y := x.f)** — copying a pointer field yields a `ref`, never an `own`:
```
links ⊇ {x, s} (s outer), {f, t} (t outer),  obj(self: s, …, f, …)
⇒  add ref(y),  links: {y, t}
```
(`t` is referenced by port `f`, so by Inv its object is alive — this is where the invariant *pays off*.)

**write(x.f := y)** — y may be a `ref` (copy) or `own` (move); the type system decides:
```
links ⊇ {x, s}, {f, u}, {y, t}   (s, t outer)
⇒  links: {f, t}, {y, t}, and {u} loses its port (name-only idle edge)
```

**move(y := x)**:
```
links: {x, s} (s outer)   ⇒   links: {y, s}, {x}
nodes: own(x) ⇒ own(x), own(y)
```

**drop(x)** — *the* rule:
```
root( F[own(x)], obj(self: s, f₁…fₙ), C )
redex links: {x, s} with s INNER in the redex, field links arbitrary
⇒  root( F[own(x)], C )
links: {x} (null); each field link simply loses the fᵢ endpoint
```
Because `s` is inner in the redex, matching requires the host link to be **exactly** `{x, s}`. If any `ref` (or another `own`) references `s`, the host link is `{x, s, y…}` → **no match**. The "no outstanding references" premise is enforced by the matcher, for free.

**end-scope** — pop a frame whose owns are all null:
```
root( F[own(x₁)…own(xₖ), ref(y₁)…], C )   with each {xᵢ} singleton
⇒  root( C )        (ref ports vanish; their links lose an endpoint)
```

## 3. Example trace — use-after-free is unconstructible

```
S0: root(frame(own(x)))                     links: {x}
S1: alloc      → root(frame(own(x)), obj(self: s, f))     links: {x, s}, {f}
S2: borrow y   → + ref(y)                   links: {x, s, y}, {f}
S3: drop(x) at S2: redex needs link exactly {x, s};
    host link is {x, s, y}  →  NO MATCH. Program is stuck on drop,
    but no unsafe state exists. (Static typing rejects this earlier — §5.)
S4: end-scope removes ref(y)                links: {x, s}, {f}
S5: drop(x) now matches → obj removed, links: {x}, {f}→idle
    A second drop(x): needs a link {x, s} with a live obj — no obj, no match.
    Double-free is likewise unreachable.
```

## 4. Theorem 1 — dynamic safety (preservation)

> **Theorem (Preservation).** If `W(G)` and `Inv(G)` and `G → G′`, then `W(G′)` and `Inv(G′)`.
>
> **Corollary (memory safety).** From any initial state (one root, one frame, all locals null, optionally some consistent objects), no reachable state contains a dangling address. Use-after-free and double-free are unreachable.

*Proof sketch:* induction on the rule. `alloc` introduces a fresh name together with its object — Inv holds. `borrow`/`read`/`write`/`move` only add endpoints to existing links or rewire links whose targets stay alive (by Inv at the source state). `end-scope` removes only null owns and ref ports — removing a *ref* endpoint never dangles anything; removing a null own removes no reference. `drop` removes an `obj` whose address `s` is referenced, by the exact-link matching condition, only by the `own(x)` port that becomes null in the result — so `s` ends up on no referencing link. ∎

**This is the honest answer to the "unconstructible vs smuggled invariant" question:** dangling-freedom *is* an invariant, and you *do* prove it by induction — but every case is local, and the one rule that could violate it carries its own premise in the pattern. You never maintain or check a global invariant separately; the invariant is what the rules preserve, and the preservation cases are one-liners because the premises live inside the rules.

## 5. Theorem 2 — the static layer (linear links)

The reaction system above is safe **even without types** (safety is dynamic). Types buy you *compile-time* rejection and progress:

- Judgment `Γ ⊢ G`, with `Γ` mapping locals to `Own | Ref | Data`.
- Linearity: at most one `own` port per A-name (enforced by construction: `move` requires a fresh target local; `read` only produces `ref`).
- Borrow check: `drop(x)` is well-typed only if no `Ref` local in `Γ` aliases `x`'s target. Lifetimes are **non-lexical** — a borrow ends when its last link endpoint disappears (`end-scope` or overwrite), because a reference *is* a link endpoint, not a region.

> **Theorem (Subject reduction + progress).** If `Γ ⊢ G` and `G → G′`, then `Γ′ ⊢ G′`. If `Γ ⊢ G` and `G` is not final, some rule matches. Consequently a well-typed program never gets stuck on `drop` — the premise is guaranteed statically — and Inv holds throughout. **Type error or safe execution; no runtime memory checks needed.**

## 6. What this deliberately does not give you (yet)

- **Bounds safety** — add sized object types `obj[n]` and index predicates (this is where refinement types plug back in, one layer up).
- **Cycles** — `drop` is blocked on cyclic structures (the exact-link condition fails). Fix: a GC *rule* "an `obj` with no path from any `frame` port is collectable" — reachability in the link graph, which bigraphs express naturally.
- **Concurrency** — two rules contending for the same link = a data race, detected structurally; add `lock` nodes for synchronization.
- **Pointer arithmetic** — encode as indexed field ports.
- **Performance** — you would not run bigraph matching. The bigraph semantics is the *specification*; the linear type system of §5 is the *efficient checker*, and you prove once that the checker refines the semantics (compilation/refinement theorem — stated, not done here).

## 7. Verdict

The idea survives its own document: memory safety is a preservation lemma over 7 rules, the critical premise of `drop` is a matching condition rather than a global invariant, and the type system is a static, non-lexical-lifetime front-end to the same structure. The open risks are not in the safety proof but in (a) whether users accept "who holds the link" as the mental model instead of scopes, and (b) whether the semantics scales to real language features (effects, concurrency) without the rule set becoming unmanageable.

## 8. Pattern types (deep dive)

The most bigraph-native option: **a type is a bigraph pattern `P`, and `G : P` means "state `G` matches pattern `P`", where matching is bigraph embedding** — places match by control + nesting, links match by partition refinement:

```
G : P   ⟺   ∃ context C, substitution σ.  G = C[P·σ]
```

Types are *shapes of states*: "this frame owns exactly one live heap object" is a type; "no link crosses from inside this region to outside" is a type.

### 8.1 Pattern language

Two layers, mirroring the two graphs.

**Place patterns** (tree-shaped):
```
Pat    ::= root( Pat* ) | frame( LocPat* ) | obj( self: ?s, FieldPat* ) | hole
LocPat ::= own(?x) | ref(?x) | cnst(?v)
```
`?x, ?s, ?v` are pattern variables (bind names/values).

**Link patterns** (refinements on how ports are linked):
```
?x ~ ?y        ports x and y share a link
?x ⊥           port x is null (singleton link)
link(?x, ?s)   x references the object at address s
link*(?x, ?s)  reachability: a path of ≥ 0 links from x to s
?x : 1 / ω / 0   graded refinement — linear / shared / null
```

Example type — "a frame holding one owning handle to an object whose fields are all null":
```
root( frame( own(?x) ), obj(self: ?s, ?f₁…?fₙ) )
with link(?x, ?s), ?x : 1, ?fᵢ ⊥
```

### 8.2 Subtyping = pattern inclusion

```
P <: Q   ⟺   every state matching P also matches Q
         ⟺   Q is a coarsening of P: delete subtrees, merge links,
               relax grades upward (1 <: ω, 0 <: ω), rename variables
```

Grades form the borrow-checking content: adding a reference moves a link `1 → ω`; when the last `ref` endpoint disappears the grade drops back — lifetimes are non-lexical as *subtyping facts*.

### 8.3 Typing rules (selected)

Judgment `Γ ⊢ e : P ⇒ Q` — "running `e` takes a state matching `P` to one matching `Q`" (a structural pre/post pair):

```
ALLOC:   ⊢ alloc(x) :  root(frame(own(?x)⊥ …))  ⇒  root(frame(own(?x)) …, obj(self:?s, …))
                       with link(?x,?s), ?x:1
BORROW:  ⊢ borrow(y := &x) :  P with link(?x,?s), ?x:1  ⇒  P + ref(?y), ?x:ω
DROP:    ⊢ drop(x) :  P with link(?x,?s), ?x:1, obj(self:?s)  ⇒  P minus obj, ?x:0
                 — rejected statically if the pattern says ?x:ω
```

Note: **`drop`'s precondition is literally the pattern precondition `?x : 1`** — one fact, used by both the type checker and (in dynamic mode) the runtime matcher.

### 8.4 What pattern types buy

1. **Invariants as types.** Data-structure invariants (list acyclicity, tree occupancy) are patterns the compiler checks at every use — separation-logic assertions, but as the type system itself.
2. **One vocabulary everywhere.** The borrow checker, the runtime matcher, and the Inv safety proof all speak bigraph embedding. Theorem 2 becomes *matching preservation*: if `Γ ⊢ e : P ⇒ Q` and `G` matches `P`, the reduct matches `Q`.
3. **Gradual mode for free.** A cast `? : P` inserts a runtime pattern check — the same matcher that runs the program. Static and dynamic checks are one operation at two times.
4. **No separate region analysis.** Lifetimes = link endpoint counts = grades.

### 8.5 Recursive patterns

For recursive structures, patterns need a fixpoint constructor — e.g. `List(?x) = ?x⊥ ∨ (obj(self:?s, next:?n) with link(?x,?s) ∧ List(?n))`. Recursive pattern types are exactly **regular tree grammars over the bigraph**, so inclusion stays decidable (the DTD analogy).

### 8.6 Restrictions — adopted minimal set (decided 2026-12-11)

Inference = pattern synthesis + generalization across program points. The restrictions are **independent axes**, not an all-or-nothing bundle. We adopt a **minimal viable set** of hard requirements, keep one pragmatic restriction as the starting point, and treat the rest as a budget to relax later, one at a time:

**Hard requirements (v1 — dropping these breaks decidability/tractability):**

- **R1. Bounded reachability.** Cap `link*` at depth k. k=1 is all `drop` needs (exact-link condition); small k gives "acyclic", "no external refs". Unbounded reachability makes subtyping intractable.
- **R2. Tree-shaped place patterns, fixed controls/arity.** Recursion only via the explicit fixpoint of §8.5 (regular fragment — decidable inclusion, DTD analogy). General graph-pattern containment is NP-hard.
- **R3. Variables bind single names/ports, never link partitions.** Binding whole partitions reintroduces the hard cases of graph matching.

**Starting point (v1 — relaxable in v2):**

- **R4. Loop invariants are annotated, not inferred.** Local inference is trivial (most precise pattern = the state itself); generalization at CFG joins is the hard part. v1 requires user-written loop invariants as patterns ("infer locally, annotate globally"). A future version may infer them with widening over the pattern lattice, at the cost of precision.

**Deferred (not required in v1 — each relaxable independently later):**

- **R5. Finite grade lattice {0, 1, ω}.** v1 keeps inference on the 3-point lattice; numeric grades ("exactly n refs") may appear later as user assertions checked by counting, not inferred.
- **R6. Syntactic field sensitivity.** Named ports only, no computed field selection in patterns (pointer arithmetic stays out of scope per §6). Relaxable later via an SMT layer, paying solver cost per check.
- **R7. Single root, frames as the only regions.** A scope restriction, not a theoretical one: v1 inference assumes the W(G) discipline of §1; new region kinds (concurrency) narrow where inference runs vs. where users annotate.

With R1–R4: local inference is exact and cheap; subtyping is decidable; the annotation burden lands only on loop invariants and recursive type definitions, both of which are patterns the user can read like a picture of the heap. Relaxation roadmap: v2 = inferred loop invariants (drop R4), v3 = SMT-backed computed fields/bounds (drop R6), numeric grades (R5) and new region kinds (R7) as needed.

### 8.7 Role of SMT

SMT lowers the cost of *checking*, not of *inference* — but in specific contexts it can also shrink the *set of possible patterns* at a point (pruning = precision, not per-step speed).

**Division of labor:**

1. **Structural layer (cheap, syntactic):** place patterns, link matching, grades in {0,1,ω}, k-bounded reachability — done by the matcher/fixpoint, never encoded in SMT. This is the inference path and stays polynomial.
2. **Arithmetic layer (SMT):** everything about *data* — values, bounds (`obj[n]`, index < n), numeric grades if added later, k-bounded reachability as a quantifier-free boolean formula of size O(k·n²). Inference proposes, SMT disposes. Failed checks yield a satisfying assignment = the counterexample ("port ?y holds the extra ref"), which also solves the error-rendering problem.

**Where SMT pruning lowers the candidate pattern set:**

- **Path-sensitive joins:** encode each incoming branch's path condition + pattern constraints; SMT prunes infeasible branches *before* the lattice join, keeping the post-join pattern set smaller and more precise (symbolic-execution-style path pruning). Pays off when branches carry arithmetic conditions.
- **Candidate refinement filtering:** when synthesis proposes refinements for a variable (`?x : 1 | ω | 0`, "f points to a live obj" vs "f ⊥"), SMT refutes candidates inconsistent with current constraints before structural matching commits.
- **Loop-invariant inference (relaxing R4):** the arithmetic part of invariants ("index < n") is classical SMT territory (IC3/PDR, CEGAR over candidate predicates); the structural part (places + links) still comes from the fixpoint.

**Where SMT does not help:** purely structural patterns with no data constraints (nothing to refute — pure overhead); unbounded quantifiers (outside the decidable fragment); and SMT calls *inside* the per-node fixpoint loop (worst-case cost explodes; pruning only wins if it cuts lattice height enough to save iterations). Rule of thumb: SMT at join points and candidate-generation points, never per-node, and never for pure structural matching.

### 8.8 Open problems

- **Error rendering:** solved in the arithmetic layer by SMT counterexamples; the structural layer still needs a hand-rolled diff ("port ?y holds a live ref — expected ?x : 1").
- **Interaction with effects/concurrency (§6):** pattern types describe a single heap; extending to shared regions needs either locks as controls in patterns or a separate effect layer.
- **Compilation:** proving the pattern checker refines the bigraph semantics (the Theorem-3 compilation lemma of §6) is the main remaining proof obligation.

## 9. Control flow as rules (option 1, adopted 2026-12-11)

Decision: **control flow is not surface syntax — a program is a set of named reaction rules, and a special `at(label)` node is the program counter.** Sequence, branch, and loop all fall out of rule matching. This makes inference mostly syntax-directed (see §9.3).

### 9.1 Surface syntax

```
program := rule*
rule    := "rule" NAME ("[" "inv:" pattern "]")? "{" "when" guard "=>" effect "}"
guard   := predicate over data ports (cnst values, grades) — SMT-checkable
effect  := state rewrite: create/remove nodes, rewire links, move at(l)
```

Effects are exactly the §2 rules (`alloc`, `borrow`, `drop`, …) plus moving the `at` token.

### 9.2 The three control-flow shapes

**Sequence** — rules chained by labels:
```
rule a { when at(a)        => at(b) + alloc(x) }
rule b { when at(b)        => at(c) + write(x.f, 42) }
rule c { when at(c)        => at(done) + drop(x) }
```

**Conditional** — two rules on the same label, complementary guards (side conditions, as in bigraph tools):
```
rule c_then { when at(c) ∧ ?v > 0  => at(t) + ... }
rule c_else { when at(c) ∧ ?v ≤ 0  => at(e) + ... }
```
Guards must be mutually exclusive — checkable by SMT (`guard_i ∧ guard_j` unsat) — or a priority order is declared.

**Loop** — a rule whose RHS contains its own `at` label; the R4 invariant hangs on the rule as a pattern:
```
rule sum_loop [ inv: root(frame(own(?h), cnst(?acc)), List(?h) with link*(?n, ?s)) ] {
  when at(loop) ∧ ?n ≠ ⊥
  => at(loop) + read(?t := ?h.next) + acc := ?acc + ?t }
rule sum_exit { when at(loop) ∧ ?n = ⊥  => at(done) }
```

### 9.3 Why this makes inference cheap

- **Rules *are* typed rules.** The §8.3 judgment `Γ ⊢ e : P ⇒ Q` is now literally the rule's signature `P_label ⊢ rule : P_label′`, checked once per rule, syntax-directed. No separate CFG pass.
- **The only fixpoint is at self-referential rules** (labels on both sides) — exactly the annotated loops (R4). Everywhere else: single pass, linear in number of rules.
- **No CFG exists to analyze.** Join points are rule-label collisions, and the invariant annotation *is* the join summary — R4 stops being a compromise and becomes the natural place the invariant lives.
- **Guards give path-sensitive pruning for free** (§8.7): two rules on `at(c)` with SMT-refutable guards never both fire.

### 9.4 Example: sum a list, then drop it

```
rule start  { when at(start)   => at(loop), acc := 0 }
rule loop   [ inv: root(frame(own(?h), cnst(?acc)), List(?h)) ] {
              when at(loop) ∧ ?h.next ≠ ⊥
              => at(loop), acc := ?acc + ?h.next.val }
rule exit   { when at(loop) ∧ ?h.next = ⊥  => at(free), drop(?h) }
rule done   { when at(free)     => at(end) }
```

`drop(?h)` type-checks *because the invariant pattern says the head link is grade 1* — the loop invariant is doing the borrow checking.

### 9.5 Costs and mitigations

- **Readability:** real programs become rule sets. Mitigation: keep surface sugar (`if`/`while`) that **desugars to rules** — analysis runs on the desugared rule set, which is semantics-preserving by construction since execution was always rule-driven.
- **Non-determinism:** several rules may match one `at` label. Discipline: guards mutually exclusive (SMT-checked) or declared priorities — the same side-condition mechanism bigraph tools already have.
- **Deep recursion = deep place graph** (call stacks are frames, already place-graph nodes) — no new problem.

## 10. Build plan — v1 (decided 2026-12-11)

**Artifacts:** (a) type-checker prototype in a host language, (b) machine-checked core calculus + preservation proof in Rocq. The checker's correctness is argued against the formalization, not itself machine-checked.

**Done means (v1):** a small suite of rule programs — list sum + drop (§9.4), a stack with a protocol type, a tree traversal — that all (i) type-check statically, with `drop` accepted only via grade-1 invariants, and (ii) run dynamically with the matcher enforcing Inv; plus negative tests showing use-after-free / double-free are rejected statically *and* unmatchable dynamically.

**Phases:**

1. **Rocq formalization** (`proofs/`): bigraph syntax (place tree + link partition), W/Inv, the 7 §2 rules as relations, Preservation (Theorem 1) machine-checked. Small enough to be a background track; gates any future compiler (Theorem 3).
2. **Parser + AST** (`src/`): §9.1 rule language, incl. `inv:` pattern annotations and guards.
3. **Structural matcher**: pattern embedding (§8.1–8.2), grades {0,1,ω}, k-bounded `link*` (R1–R3), hash-consed patterns.
4. **Type checker**: rules as `P ⇒ Q` judgments (§8.3), syntax-directed single pass (§9.3), invariant annotations at self-referential rules (R4), guards + exclusivity discharged to Z3 (§8.7).
5. **Suite + negative tests** as above.

*AS-BUILT (2026-12-11):* `Lang/` (Rust) implements phases 2–5. `./build.sh` runs a 6-case suite: (a) sum-then-drop type-checks (invariant `h:1` on the loop/exit/free rules licenses `drop(h)`) and runs to `done`; (b) drop-with-live-borrow is rejected statically ("link grade is 2, need exactly 1") *and* unmatchable at runtime; (c) double-drop rejected on both layers; (d) typed-values dispatch — `cnst` values are `int | float | string | bool | symbol` (`Value` in `ast.rs`), guards support `==`/`!=` on any sort and `<,<=,>,>=` on numerics, numeric Eq/Ne go to z3 as Real constraints, other sorts as booleans; (e) `fn f(p: sort) -> sort { ... }` declarations with `dst = call(f, args)`/`ret v` (real frame stack in the heap, return address = `rule#opidx`); (f) first-class labels — `x = @lbl; goto *x`, with `label` as a var kind (`inv: x:label`). Z3 comes from the `z3-solver` pip wheel (headers + dylib); guard exclusivity is checked with z3, `Unknown` treated as permissive in v1. Known v1 simplifications: each rule is checked against a fresh abstract heap seeded from its own `inv:` (no inter-rule flow yet — single-pass, CFG-lite); object data fields aren't numerically modeled (`acc += h.next.val` is a no-op on values); `move` is a port rewire; float comparisons in z3 use integer-scaled reals; vars are frame-scoped at runtime but the static checker is still per-rule. Phase 1 (Rocq) not started — it remains the top proof obligation. *AS-BUILT (2026-12-11, later):* `Lang/examples/*.lb` — runnable programs (list-sum, dispatch, call-and-labels, sugar-if-while, compute, plus two negative tests) via `lambda_bigraph run <file>`; language doc in `Lang/docs/language-reference.md`. *AS-BUILT (2026-12-14):* surface sugar landed — `if/else` and `while [inv:…] (cond) {…}` in `sugar.rs` desugar to guarded rule chains before checking/running (the §9.5 promise); duplicate rule labels are now legal and mean guard disjunction; runner fixed to evaluate field-path null guards (`h.next = null`) and per-op PCs. *AS-BUILT (2026-12-14, sugar 2):* implicit `start`/`end` rules and **inferred `inv:`** (R4 relaxed in practice): kinds from op usage, own vars grade `1` unless borrowed somewhere; explicit `inv:` still overrides. *AS-BUILT (2026-12-14, checker rework — closes the two biggest v1 gaps):* **(#1) inter-rule dataflow** — the checker is now a worklist fixpoint over labels (summaries flow along goto edges, join at shared labels; `inv:` verified against the incoming summary, only seeding the entry) instead of per-rule fresh heaps; **(#2) real data fields** — `x.f = lit` / `x.f = y` / `y = x.f` / `acc += h.f` move actual `Value`s through `heap.field_values`, so `examples/compute.lb` computes `acc = 3+2+1 = 6` end-to-end. Remaining known approximation: the summary join keeps the "richer" heap (heuristic, not a true lattice join). *AS-BUILT (2026-12-14, lattice join):* the heuristic join is replaced by a **true lattice join** in `checker.rs` — per-label summaries carry `grades` (var → grade in the chain `0 < 1 < ω`, join = max), `alive` (own vars live on all paths, join = union over own-after-join), `lit` (join = keep-if-equal, else ⊤) and kinds (meet). `drop(x)` requires grade(x)=1 and x alive, so a borrow on a single incoming path poisons the join (`examples/bad-join-grade.lb` is rejected statically: "link grade is ω, need exactly 1"). The seeded entry label is never joined into. *AS-BUILT (2026-12-14, diagnostics):* all three layers now emit located, actionable errors — the parser tracks byte offsets and reports `line L, col C:` with human-readable token descriptions (the lexer no longer panics on bad chars/unterminated strings/overflowing ints); checker errors name `rule (at label, op #i)` and explain the lattice reason (grade ω ⇒ live borrow), guard-exclusivity now compares *all* pairs of rules on a label with exact negation handling (`Not(Eq)` → `Ne`, so desugared `if/else` dispatch rules are provably exclusive) and prints both guards; runtime errors are wrapped with `at pc=(label,opidx)` and heap drop/borrow failures cite the §2 exact-link match. Duplicate fixpoint messages are deduped. *AS-BUILT (2026-12-14, first-class fns + custom types):* **`fn name` as a value** (`Value::Fn`, `VarKind::Fn`) with **`call *x`** (`Op::CallVar`) — validated statically against the `fn` declarations and at runtime, so `cb = fn helper; call *cb` works (`examples/fn-value.lb`). **Custom types** (`type T = { f: sort, … }`, sorts `int|float|string|bool|sym|@U`): `alloc(x, T)` stamps the object with its type; data-field writes/reads are sort-checked statically (checker, via the abstract heap's `type_name`) and at runtime; **pointer fields `@U` are real link-graph edges** — `x.f = y` joins `Field(x,f)` into `y`'s link, `x.f = null` clears it, `y = x.f` binds a `ref` to the target link, multi-hop reads (`h.next.val`) and null guards walk edges, and `y = move x.f` moves ownership along an edge (list walk `h = move h.next`). The §2 exact-link drop rule now requires the link to be *exactly* `{own(x), selfOf}` — a `Field` port on the link also blocks the drop, so freeing an object still pointed to by another object's field is refused (`examples/bad-ptr-drop.lb`, statically via grade ω and at runtime by the matcher). `examples/typed-list.lb` sums a typed 3-node list (acc = 5 with per-node add + move). New negative examples: `bad-type-write.lb` (sort mismatch), `bad-call-var.lb` (call *x with x:int). *AS-BUILT (2026-12-14, static sorts at joins):* typed-field writes are now checked **at compile time through joins** — the per-label summary carries a static `Sort` per var (lattice join: equal sorts keep, mismatch → ⊤; the first inflow into a label seeds it instead of joining with an all-⊤ bottom) and a var → type-name map (keep-if-equal) that survives merges where the abstract heap is not joined. `Sort::Top` matches no field sort, so `p.x = s` with `s : string` on one path and `s : int` on the other is rejected statically ("static sort unknown (⊤)") — `examples/bad-type-join.lb`; `bad-type-write-var.lb` (provably string var into int field) and `bad-type-ptr-mismatch.lb` (pointee type ≠ `@U` target) are also rejected at compile time. Runtime sort checks remain as a backstop. *AS-BUILT (2026-12-14, heap join + cleanup + subtyping):* the summary join now performs a **true lattice join of the abstract heap** (`Heap::join_heaps`: union-find over link partitions, objects union by id, field/var values keep-if-equal, links canonicalized so the fixpoint's `PartialEq` converges); `alloc` is idempotent in the transfer function so loop re-evaluation doesn't grow the abstract heap forever. Cleanup: removed the unused `thiserror` dep and dead code (`run_file`, `Port::Cnst`, `Heap::frame`/`link_members`, dead `MoveField` block). **Nominal subtyping**: `type D = B { … }` extends `B` — effective fields = base fields overridden by own; `is_subtype` walks the extends chain (transitive, reflexive); cyclic/unknown extends rejected at declaration check. Pointer fields `@B` accept any subtype of `B`, statically (via heap or the lattice `types` map) and at runtime as backstop. Examples: `subtype.lb` (positive, transitive), `bad-subtype.lb`, `bad-subtype-cycle.lb` (rejected). *AS-BUILT (2026-12-14, dead-state check):* the checker now reports any declared state (an `at(l)` label) that is never targeted — no `goto`, no `fn` entry, no `@label` reference — as an error ("dead rule, typo in a goto target?"); `end`/`done`/the entry are always live, and programs using indirect `goto *x`/`call *x` conservatively count every declared label as reachable. `examples/bad-dead-state.lb` is rejected. *AS-BUILT (2026-12-14, §9.5 priorities implemented):* `priority lbl: r1 > r2 > …` top-level directive declares the firing order of rules guarding `at(lbl)` — among rules whose guard is true, the earliest in the list wins (unlisted = last, source order; stable). z3 exclusivity is now only enforced between rules at the *same* priority level, so catch-all rules (`when at(work)`) can coexist with specific handlers — `examples/priority-catchall.lb` (acc = 10 via the specific rule, not 99 via the fallback). `check_priorities` rejects unknown labels/rules, duplicate entries, and rules listed under the wrong label (`bad-priority-unknown.lb`, `bad-priority-wrong-label.lb`); same-level overlap is still rejected (`bad-priority-overlap.lb`). The runner selects via `priority_of` + stable sort, so the old implicit source-order rule is now the documented tie-break.

**Out of scope for v1:** I/O, functions as first-class, concurrency (§6), surface sugar beyond minimal desugaring, performance, numeric grades (R5), SMT-backed computed fields (R6), new region kinds (R7), machine-checked proofs.
