# Experiments as Programs — Project Plan

A Rocq framework for writing a scientific experiment as a **program** over a
causal model, so that a design can be checked before anyone runs it.

A causal graph has no order and no record of what was written down; a program
has both. So a program can catch acts in the wrong order, a column never
measured, or an observed column read as a randomized one. Long version:
`docs/scope.tex`.

Built on `dsep-core/` (Anna's code, read-only). Probability from infotheo.
Every theorem, with a one-line meaning: `docs/theorems.md`.

**Words.**

| word | means |
|---|---|
| **row** (`log`) | one unit's finite record of what was read |
| **row law** | the distribution of that record |
| **column** | one node's N values across the sample |
| **dataset** | all measured columns together |

---

## 1. The language

A program is a causal model plus a list of operations.

```coq
Record experiment := { init_graph : aug_graph;      (* dag + a label per node *)
                       init_fun   : @graphfun nat;  (* a mechanism per node *)
                       ops        : operations }.   (* Main.v *)

Inductive operation :=
  | Intervene (n : node) (v : nat)   (* force n to v *)
  | Randomize (n r : node)           (* n takes the coin of allocation node r *)
  | Measure   (n : node).            (* write n's current value to the row *)

Inductive node_label := Treatment | Response | Unmeasurable | Allocation | Unlabeled.
```

```
program = ⟨ G , F , p ⟩     G : labelled dag
                            F : node ↦ (own noise, parent values) ↦ value
                            p : list of operations
```

Well-formed: every node named is in G; `Randomize n r` needs
`label r = Allocation` and `label n ≠ Allocation`; `Measure n` needs
`label n ∉ {Unmeasurable, Allocation}`. In the initial graph an allocation
node touches no edge (`alloc_isolated`). F reads only the parents G declares
(`dag_fun_compatible`).

An allocation node is not a variable of the world: it only owns an exogenous
slot for the experimenter's coin (D18).

**Typed surface** (`TypedExp.v`): nodes are `Node G` and values are `dom n`,
so naming a node outside G is a type error. `elab_exp` compiles it down.

```coq
Inductive toperation := TIntervene (n : Node G) (v : dom n)
                      | TRandomize (n r : Node G) | TMeasure (n : Node G).
Record texperiment := { te_labels; te_mech; te_ops; te_size : nat }.
```

## 2. Operational semantics — one unit

State ⟨G, F, row⟩. A unit is handed its noise U and runs deterministically.

```coq
Definition apply_op_total U st op :=                          (* Main.v *)
  match op with
  | Intervene n v => mk_unit_state (cut_aug n G) (do_graphfun n v F) L
  | Randomize n r => mk_unit_state (wire_aug n r G) (randomize_graphfun n F) L
  | Measure n     => mk_unit_state G F (L ++ [(n, eval (dag G) F n U)])
  end.
```

```
Intervene n v   :  ⟨G,F,L⟩ ↦ ⟨ G∖→n        , F[n ↦ const v]     , L ⟩
Randomize n r   :  ⟨G,F,L⟩ ↦ ⟨ G∖→n + r→n  , F[n ↦ read parent] , L ⟩
Measure n       :  ⟨G,F,L⟩ ↦ ⟨ G           , F                  , L · (n, value of n at U) ⟩
```

Surgery changes graph and mechanisms together, in one state. Only `Measure`
produces data, so only `Measure` depends on *when* it runs.

A unit cannot flip a coin: per unit, `Randomize n r` is `Intervene n` at the
value of r (`randomize_semantic_do`). The randomness is in the draw of U. The
coin reaches n through the edge r → n, so F is the same for every unit.

## 3. Denotational semantics — laws

State ⟨G, F, j, μ⟩, with μ a joint law on (noise × row) and j the next cell to
fill. Only `Measure` touches μ.

```coq
Definition dstep d op :=                                      (* Denot.v *)
  match op with
  | TIntervene n v => ⟨ cut_aug n G , do_graphfun n v F       , j   , μ ⟩
  | TRandomize n r => ⟨ wire_aug n r G , randomize_graphfun n F , j , μ ⟩
  | TMeasure m     => ⟨ G , F , j+1 , (w,r) ↦ (w, r[j := value of m at w]) pushed along μ ⟩
  end.
Definition denot te := snd # (d_law (foldl dstep (dinit te) (te_ops te))).
```

```
start:  μ₀ = P_U ⊗ δ_row0          P_U(w) = ∏ₙ Pₙ(w n)
⟦p⟧  =  snd_# μ_final
```

Why F is in the state: two models can share a joint over values and disagree on
every intervention, so a law over values alone cannot interpret `Intervene`.
Why noise and row share one law: the row is a function of the noise, and
cutting that link breaks conditioning on the recorded treatment.

## 4. Sampling

```
s = (w₁, …, w_N)  i.i.d. from P_U        sample N = 'rV[context dom]_N
row of unit i = the operational run at wᵢ
emp(s)(v) = #{ i : sᵢ = v } / N
```

Rows are indexed by **read**, not by node (`logrec`), so a node read twice gets
two cells. The dataset addresses columns by node with an `is_measured` ticket.

---

## What is proved

No admits. Axioms: boolp's three (plus Stdlib funext where dsep-core's
lemmas already use it).

- **Adequacy I**, every program, no hypotheses (`denot_adequacy`):
  `⟦p⟧ = (w ↦ row of the operational run at w)_# P_U`.
- **Adequacy II**, every program (`denot_converges`):
  `Pr[ ∃ r. |emp(r) − ⟦p⟧(r)| ≥ ε ] ≤ #|rows|·δ` for N large.
- **The trial's meaning** (`denot_rand_mixture`):
  `⟦randomize a r ; measure ms⟧ = x ~ Q_a ; P(ms | do(a := x))`, where
  `Q_a = (x ↦ dec a (F_r (enc r x)))_# P_r` is the allocation law (D20).
  Hypotheses: r isolated, r ≠ a, r not measured.
- **Identification, per arm and between arms**, for
  `randomize a r ; measure a ; measure ms`: `rand_many_cond`,
  `rand_many_contrast`, `rand_many_contrast_mean`, conditions `Q_a(x) ≠ 0`; all
  values and all arms at once by a union bound
  (`rand_many_emp_cond_converges_all_arms`).
- **Per-unit runner** is total and agrees with the partial one
  (`run_unit_total_correct`). The wiring `r → n` keeps the graph acyclic
  (`contains_cycle_wire`). Per unit, randomize is intervene at the coin's value
  (`randomize_semantic_do`).
- **Elaboration** reads parents by node correctly (`solve_unfold`, M5e).
- **Confounding** is a real inequation (`obs3_is_not_do_mixture`).
- **Backdoor**: syntactic ⟺ semantic (`backdoor_correspondence`), multi-treatment
  versions, and the set criterion is not the conjunction of single ones
  (`backdoor_set_not_each`). After `randomize T A ; measure R`, ∅ is a backdoor
  set: T's only edge is A → T, and A touches nothing else
  (`simple_rct_syntactically_correct`).

Note for the defense: Adequacy I has a short proof because both semantics share
`eval` and the surgery. Expect "how independent is the denotation?".

## Where things live

| file | holds |
|---|---|
| `Main.v` | labels (incl. `Allocation`), operations, well-formedness, the surgeries `cut_aug` / `wire_aug`, `unit_state`, the runner, `eval`, backdoor, `simple_rct` |
| `Correctness.v` | surgery facts, acyclicity of the wiring, `parent_induction`, `randomize_semantic_do`, runner correctness, backdoor for the RCT |
| `Prob.v` | typed boundary (`Node`, `dom`, `context`, `elab`), infotheo wrappers, `fdist_context`, `solve_do`, `solve_rand`, `alloc` / `coin`, `emp_rV`, `solve_unfold` |
| `TypedExp.v` | typed operations, row laws, `cPr`, the allocation law `fdist_alloc`, sample, dataset, identification, convergence |
| `Denot.v` | denotational semantics, both adequacy theorems, `denot_rand_mixture` |
| `Rct2.v`, `Rct3.v` | two-node and confounded trials, each with a coin node; `Rct3` is the one that computes numbers |
| `BackdoorSet.v` | multi-treatment backdoor |
| `Demo.v` | drives the runner for the web demo; no proof depends on it |

---

## To do

### Open questions (Blanca decides)

1. **Should `log_val` carry an `is_measured` ticket?** Today it returns
   `dec n 0` for an unmeasured node (pitfall 2).
2. **Review the M4d build choices**: rows by position, placeholder `dec _ 0`
   for unwritten cells, row type as parameter `ms`, nat-level G and F in the
   state, a separate file.
3. **Union bound over arms**: bounded by `#|dom a|` or by the support of `Q_a`?

### Later

- Identification for more shapes: `intervene`, a baseline read before
  randomizing, several randomized nodes (factorial), vectors of treatments and
  responses. A protocol-shape checker so the shape hypothesis is checked, not
  eyeballed.
- **Theorem B, distributional**: the row identifies `P(R | do(T))` via backdoor.
- **Two models, same joint, different `do`**, as a theorem.
- **`Filter`** (D11) — selection; breaks the product law.
- **Balanced allocation** — units become dependent; needs a new sampling layer.
- **`Seq`/`If`** — adaptive designs; the graph layer becomes an over-approximation.
- Frontdoor, do-calculus, ID algorithm, instrumental variables.
- **The web demo** (`demo/`): `Demo.v` has `Randomize n r` and allocation
  labels, but the OCaml wrapper and `index.html` still send one-argument
  randomize. Re-extract and update them.
- Outside the code: check the framework expresses real historical experiments.

---

## Pitfalls

1. **Measuring an unmeasurable node** — guarded by well-formedness.
2. **Reading a column nobody measured** — guarded in the dataset, not in `log_val` (open question 2).
3. **Acting in the wrong order** — order is free; both semantics get it right.
4. **Randomization must balance the baseline** — guarded by D18: the coin is
   the slot of an isolated node, so no read but the randomized node's can see
   it. Any change that routes the coin back through nature's noise brings the
   problem back.
5. **Conditioning on something the protocol made** — needs `Filter`.
6. **Zero-probability conditioning** — side condition `Q_a(x) ≠ 0`.
7. **Claiming an effect on a node the protocol never touches** — not guarded.

---

## Decisions in force

Full reasoning: `docs/archive/RAE_plan-2026-11-18-long.md` and git history.

| # | decision | why |
|---|---|---|
| D1 | the node set never changes; surgery only edits edges | variables stay; relationships change |
| D2 | `P` is an input, not part of the model | a model is not tied to one population |
| D4 | infotheo `fdist` over `R` | bigop, lra, CI machinery |
| D5 | mechanisms stay `nat`; encode only at the probability boundary | reuses dsep-core verbatim |
| D7 | the sample is not part of the experiment | a protocol, not a cohort |
| D8 | parents addressed by node, never by position | re-spelling the dag must not change meaning |
| D9 | `context` = noise, `world` = solved values, `raw_context` = nat-coded | one meaning each |
| D10 | noise space = value space | they coincide at source nodes anyway |
| D11 | `Filter` deferred | breaks the product law and decidable equality |
| D12 | typed surface compiles down; `operation` is not retyped | keeps mathcomp out of `Main.v` |
| D13 | sample size is a field of `texperiment` | N is pre-registered |
| D14 | dataset columns carry an `is_measured` ticket | no fake data for unmeasured nodes |
| D16 | one state, one step: graph and mechanisms move together | no parallel graph-only layer |
| D17 | `Intervene` and `Randomize` stay separate | merging makes "is this randomized?" undecidable |
| D18 | the coin lives on its own isolated `Allocation` node, `Randomize n r`, wired `r → n` (built 2026-12-08) | the old own-slot coin (D3) forced allocation law = `P_a`, made randomizing a source a no-op, broke baseline balance; wiring keeps F the same for every unit |
| D19 | denotational state is ⟨G, F, j, μ⟩ with μ a law on (noise × row) (2026-11-23) | a law over values loses noise correlations (XOR example) |
| D20 | the allocation law is named, `Q_a = (x ↦ dec a (F_r (enc r x)))_# P_r`, not forced to be `P_r` (2026-12-08) | no hypothesis on r's type, code or mechanism; `Q_a = P_r` when r echoes its noise and shares a's type and code (the examples) |

---

## Conventions

- Rocq 9.1.0, mathcomp 2.5.0, mathcomp-analysis, infotheo 0.9.7, HB.
- Build: `make -j4`; logical paths in `_CoqProject`.
- `dsep-core/` is read-only, vanilla Rocq.
- SSReflect and infotheo live in `Prob.v`, `TypedExp.v`, `Denot.v`. `Main.v`
  and `Correctness.v` stay vanilla Rocq.
- Design choices are decided with Blanca, then logged above.
- Blanca commits; Claude does not commit or push.
