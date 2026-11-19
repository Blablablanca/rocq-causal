# Experiments as Programs — Project Plan

A Rocq framework for writing a scientific experiment as a **program** over a
causal model, so that a design can be checked before anyone runs it.

Why: experiments go wrong in ways a causal graph cannot show — acts in the
wrong order, a column that was never measured, an observed column read as a
randomized one. A graph has no order and no record of what was written down.
A program has both. See `docs/scope.tex` for the long version of this claim.

Built on `dsep-core/` (Anna's code, read-only). Probability from infotheo.
The long earlier version of this plan is kept at
`docs/archive/RAE_plan-2026-11-18-long.md`.

---

## The skeleton

Five steps. Everything else in this file hangs off one of them.

### 1. The program

A program is a causal model plus a list of things to do to it.

```coq
Record experiment := {            (* Main.v *)
  init_graph : aug_graph;         (* dag + one label per node *)
  init_fun   : @graphfun nat;     (* one mechanism per node *)
  ops        : operations;
}.

Inductive operation :=
  | Intervene (n : node) (v : nat)   (* force n to v *)
  | Randomize (n : node)             (* n takes the experimenter's draw *)
  | Measure   (n : node).            (* write n's current value to the log *)
```

```
program  =  ⟨ G , F , p ⟩       G : a labelled dag
                                F : node ↦ (own noise, parent values) ↦ value
                                p : a list of operations
```

The glue condition is that F reads only the parents G declares
(`dag_fun_compatible`). Every operation has to keep it true.

Labels mark what cannot be done: an `Unmeasurable` node cannot be read.
`Treatment` / `Response` / `Unlabeled` are the rest.

The typed surface (`TypedExp.v`) is the same thing with a value type per node,
plus the sample size, and `elab_exp` compiles it down:

```coq
Record texperiment := { te_labels; te_mech; te_ops; te_size : nat }.
```

Nodes there are `Node G`, so an operation naming a node outside G is a **type
error**, not a proof obligation.

### 2. Denotational semantics — the world as it is

Every node is a random variable, and the program means a distribution.

Each node starts with its own private noise, independent of all the others:

```coq
Lemma fdist_contextE w :                             (* Prob.v *)
  fdist_context w = \prod_(n : Node G) P n (w n).
```

```
P_U(w)  =  ∏_{n ∈ V} P_n(w n)
```

`P` is a free parameter — any distribution per node. Nothing is assumed
uniform anywhere in the development. Solving turns noise into node values:

```
⟦G,F⟧  =  push P_U forward along  solve : context → world
```

Read this as the true distribution the experiment is trying to learn.

**Missing: each operation as a map on distributions.** Right now the
distribution side is a wrapper around the per-unit run, not a semantics of its
own. That is **M4d**, and it is the main gap. Two constraints found while
scoping it:

- the state must carry the mechanisms, not just a law over values, because
  `Measure` reads the mechanisms at the moment it runs;
- *"`Intervene` gives X a new marginal"* cannot be defined on distributions
  alone. A marginal does not fix a joint, and `do` does not factor through the
  observational joint at all (two models can share a joint and differ on every
  intervention). It has to be surgery on F, then pushforward.

**The product form is a starting value, not an invariant.** It survives all
three current operations. It would not survive selection (`Filter`, D11):
conditioning on solved values makes the noises dependent, which is exactly
selection bias.

### 3. Operational semantics — one experimental unit

One unit, concrete numbers, graph surgery at every step.

```coq
Record unit_state := {             (* Main.v *)
  cur_graph : aug_graph;
  cur_fun   : @graphfun nat;
  log       : assignments nat;
}.

Definition apply_op_total (U : raw_context) (st : unit_state) (op : operation) :=
  match op with
  | Intervene n v => mk_unit_state (cut_aug n (cur_graph st))
                       (do_graphfun n v (cur_fun st)) (log st)
  | Randomize n   => mk_unit_state (cut_aug n (cur_graph st))
                       (randomize_graphfun n (cur_fun st)) (log st)
  | Measure n     => mk_unit_state (cur_graph st) (cur_fun st)
                       (log st ++ [(n, eval (dag (cur_graph st))
                                            (cur_fun st) n U)])
  end.
```

```
⟦Intervene n v⟧ ⟨G,F,L⟩ = ⟨ G∖→n , F[n ↦ const v] , L ⟩
⟦Randomize n⟧   ⟨G,F,L⟩ = ⟨ G∖→n , F[n ↦ own noise] , L ⟩
⟦Measure n⟧     ⟨G,F,L⟩ = ⟨ G , F , L · (n, value of n under ⟨G,F⟩ at U) ⟩
```

Both surgeries cut **every arrow into n** and rewrite that node's mechanism, at
the same time, in one state (D16). `Measure` changes nothing and is the only
operation that produces data — so it is the only one whose result depends on
*when* it runs.

Values are not stored in the dag. They are computed on demand from the unit's
noise draw `U` by `eval`, which is dsep-core's solver made total.

The post-experiment dag is just the graph part of the real run, and it depends
on neither the mechanisms nor the unit (`cur_graph_run_unit_total`). The static
checks (backdoor and friends) read that graph.

### 4. Sampling and the dataset

A sample of N units is a **row vector** of noise draws — not a collection of
dags:

```coq
Definition sample (N : nat) := 'rV[context dom]_N.         (* TypedExp.v *)
Definition fdist_sample (N : nat) : R.-fdist (sample N) := (fdist_context P) `^ N.
Definition log_sample e n N (s : sample N) : 'rV[dom n]_N :=
  \row_i log_val e (s ``_ i) n.
```

```
s = (w₁, …, w_N)  drawn i.i.d. from P_U
column for node n  =  ( value n logs at w₁ , … , value n logs at w_N )
```

`log_sample` runs the **same** protocol at each unit, so one column per
measured node. Many columns at once is the `dataset` (D14), addressed by node
with an `is_measured` ticket so there is no column for a node nobody measured.

The empirical distribution is counting, written as a pushforward of the uniform
law on indices:

```coq
Definition emp_rV (A : finType) (N : nat) (s : 'rV[A]_N.+1) : R.-fdist A :=
  dmap (fun i : 'I_N.+1 => s ``_ i) (dunif (card_ord N.+1)).
```

```
emp(s)(v)  =  #{ i : sᵢ = v } / (N+1)
```

### 5. Adequacy

Two different theorems get called this, and the plan should keep them apart.

**Adequacy I — the sample finds the truth.** The empirical distribution of a
logged column converges to that column's true law, for any `P`.

```
emp(column for n)  →  ⟦ the law the denotational side gives n ⟧    as N → ∞
```

Status: proved **per value**, via the weak law — `emp_lln_any`,
`emp_cond_converges`, and the ε/δ forms on both worked trials. Two gaps: a
union bound over `#|dom n|` to get all values at once (cheapest open item),
and the variance constant is still abstract. This is the half that is close to
routine.

**Adequacy II — the two semantics agree.** Running the distribution semantics
on the op list equals running each unit and pushing forward.

```
⟦p⟧_dist (P_U)  =  push P_U forward along (λ w. run p on unit w)
```

Status: **not stated, because the right-hand side is currently the definition
of the left**. This is the real content, and it is blocked on M4d (step 2).
Not trivial: it is the commuting square between two interpretations of one
syntax, and once `If` arrives it becomes an inequation, not an equation.

A note on *"for any distribution compatible with the dag"*: what we quantify
over is any **per-node noise family** `P`. By the usual SCM argument that
reaches every joint the dag allows, but it is a different parameterisation —
we never range over Markov-compatible joints directly.

---

## Where things live

| file | holds |
|---|---|
| `Main.v` | labels, `aug_graph`, operations, `unit_state`, the per-unit runner, `eval`, backdoor checks |
| `Correctness.v` | graph-surgery facts, `randomize_semantic_do`, `eval_cut_randomize`, runner correctness |
| `Prob.v` | the typed boundary (`Node`, `dom`, `context`, `to_assign`, `elab`), infotheo wrappers, `fdist_context`, `solve_do`/`fdist_do`, `emp_rV` |
| `TypedExp.v` | typed operations and experiments, the laws (`fdist_log_val`, `cPr`), the sample layer, the dataset, the concentration layer |
| `Rct2.v` | two-node trial `T → R`, concrete and at arbitrary domains (k-arm) |
| `Rct3.v` | confounded trial on `G₃`; the only numeric computation in the development |
| `BackdoorSet.v` | multi-treatment backdoor criteria |
| `Demo.v` | drives the real runner for an interface; no proof depends on it |

---

## What is proved

- **Per-unit semantics is total and correct.** `eval` never falls back to its
  default under well-formedness; `run_unit_total` agrees with the partial
  runner (`run_unit_total_correct`).
- **One state, one step** (D16). Surgery rewrites graph and mechanisms
  together; the post-experiment dag is a projection of the real run, not a
  second semantics.
- **Randomize is the same surgery as do.** `randomize_semantic_do`: reading a
  randomized node gives the same value as forcing it to that unit's own draw.
- **The trial identifies the causal law, one arm at a time.** For a protocol
  `randomize a ; measure a ; measure m₁ … m_k`:

  ```
  P_e( row = y | recorded treatment = x )  =  P( row = y | do(a := x) )
  ```

  for each `x` with `P_a(x) ≠ 0` (`rand_many_cond`). The vector is the
  **measured** nodes; there is still exactly one randomized node.
- **The randomized column's law is that node's own law**: `P_a`, arbitrary. So
  arm count and allocation ratio are both free (`rand_many_fst_law`).
- **Confounding is a real inequation**, not a remark: `obs3_is_not_do_mixture`.
- **Empirical frequencies converge to the causal quantity**, per value, with
  ε/δ bounds (`rct3_emp_converges_eps_delta`, `rand_many_emp_cond_converges_all`).
- **Backdoor**: `syntactic_backdoor` ⟺ `semantic_backdoor`, plus the
  multi-treatment versions and a proof the set criterion is *not* the
  conjunction of single ones.
- Axioms used: boolp's three, nowhere else. No admits.

---

## What is not proved yet

Roughly in order.

- **M4d — the distribution semantics of a program.** Step 2 above. Build a
  second interpretation of the same op list by recursion, each operation a map
  on distributions. Do **not** split the syntax by level: the theorems put one
  protocol text on both sides, and two syntaxes turn adequacy from a theorem
  into a definition.
- **Open question — is the current operational semantics right?** Blanca is not
  sure she agrees with it. Settle before M4d, since the distribution side has
  to match whatever it settles to. Material: the three transformation rules
  above, and the baseline-measurement defect below.
- **The contrast theorem.** Every identification result is per-arm. Nothing
  says *"the difference between arm x and arm x′ is identified"*, which is the
  first statement needing two arms at once and the place where "this is a
  trial, not a `do`" becomes formal. Side condition: `P_a(x) ≠ 0` **and**
  `P_a(x′) ≠ 0`. Note "not a point mass" is the wrong condition — three arms
  with `P_a` supported on `{x₁,x₃}` is not a point mass yet cannot compare
  `x₁` with `x₂`.
- **Union bound** over `#|dom n|`, to turn per-value convergence into all
  values at once. Cheapest item on the list.
- **M5e — general elaboration correctness**: `solve F w n = F n (w n) (λp. solve F w p)`.
  Diagnosed: the obstacle is the **positional ↔ keyed** parent correspondence,
  not the encoding. dsep-core hands a mechanism its parents as a list in
  `find_parents` order; `elab` reads a parent by node. Needs a ~10-line lemma
  about `get_parent_assignments` plus dependent funext. No graph induction
  expected. Range closure is *not* involved.
- **Multiple randomized nodes** (factorial designs). All 15 theorem hypotheses that name a protocol
  randomize exactly one node.
- **Theorem B, distributional** — the log identifies `P(R | do(T))`, combining
  backdoor correspondence with full support on the coin and independence of
  confounders.
- **Baseline measurement before randomization** — see pitfalls.
- **Two models, same joint, different `do`** — would turn `scope.tex`'s "the
  graph is an input" paragraph into a theorem.
- **A protocol-shape checker**, so the syntactic hypothesis of `rand_many_cond`
  is machine-checked instead of eyeballed.
- **Vectors of treatments and responses** — do not hard-code `|T| = |R| = 1`.
- **`Seq`/`If`** — adaptive designs and dynamic treatment regimes. The
  post-experiment dag stops being single-valued, so the graph layer becomes a
  sound over-approximation (join of branches).
- **Later criteria**: frontdoor, the three do-calculus rules, the ID algorithm,
  instrumental variables (needs non-compliance, and brings back an explicit
  randomizer node), testable implications.
- **Outside the codebase**: curate historical and natural experiments, check
  the framework can express them.

---

## Pitfalls the design must keep catching

1. **Measuring an unmeasurable node.** Guarded: `wf_operation` requires
   `label_of ag n <> Unmeasurable` for `Measure`, and the typed layer reduces
   to exactly that one obligation (`twf_operation`) because membership is a
   type. A concrete protocol discharges it by computation.
2. **Reading a column nobody measured.** `log_val` is *total*: a node with no
   log entry comes back as `dec n 0` — a believable number for data that does
   not exist. The dataset layer blocks this with an `is_measured` ticket (D14),
   but `log_val` itself does not. **Open design question, see below.**
3. **Acting in the wrong order.** The whole point of `Measure` being the only
   time-sensitive operation. There is no longer an ordering restriction in the
   language (`measures_last` deleted 2026-11-03), so order is free and the
   semantics has to get it right.
4. **Baseline measurement before randomization is currently wrong.** One slot
   `w(a)` serves as both nature's noise at `a` and the experimenter's coin
   (D3). So `measure y ; randomize x ; measure y` reads the same number twice
   where it should read a natural draw then an independent coin. No proved
   theorem is affected — every proved protocol does all surgery first — but a
   standard trial step is inexpressible. Fixing it means giving the coin its
   own coordinate. **Open design question.**
5. **Conditioning on something the protocol made.** Splitting on a
   post-treatment quantity, or on who survived, brings back the dependence
   randomizing removed. Needs `Filter` (D11) to be stateable at all.
6. **Zero-probability conditioning.** Conditioning needs positive mass, and
   unlike `Measure`-on-`None` this is *not* removable by well-formedness — it
   depends on the numbers. Currently a side condition (`P a x != 0`).
7. **Claiming an effect on a node the protocol never touches.** Nothing
   compares the estimand to the acts. Not guarded.

---

## Details skipped in the skeleton

Kept here so they are not lost.

- **Encode / decode.** Mechanisms stay `nat`-valued so dsep-core is reused
  verbatim (D5). Typing happens only at the probability boundary: `enc n`,
  `dec n`, with `encK : cancel (enc n) (dec n)`. `to_assign` carries a typed
  draw down to the `assignments nat` the solver wants, and `to_assign_get` is
  the read-after-write fact. Note `enc n (dec n m) = m` is **false** in
  general (`dec` is total on `nat`, `enc`'s range is not) and is never needed.
- **Where probability comes from.** infotheo's `R.-fdist A` over a `realType`,
  behind a narrow wrapper layer in `Prob.v` (`dret`/`dmap`/`dbind`/`dunif`
  plus two congruence lemmas). Nodes become a finType as
  `Node G := seq_sub (nodes_in_graph G)`.
- **Finite sample space is not a finite population.** `R.-fdist A` needs the
  *sample space* finite, which `context dom` is. The population is a
  distribution, not a list — each unit is a fresh draw, so the population is
  idealised and only the sample is finite. What finiteness really costs is
  continuous outcomes.
- **What infotheo did not ship**, and `Prob.v` had to build: the heterogeneous
  dependent product `fdist_context` (infotheo has only the homogeneous `` `^ ``),
  `emp_rV` and its bridge to the weak law, `dmap_split_off`, `fdist_context_pair`.
- **Conditional probability** needed no new type: infotheo's `cPr` applies to
  our events as they stand.
- **Nothing downstream of `to_assign` computes by `reflexivity`** (`enum Node`
  does not reduce), so per-node laws can be stated but not evaluated. The
  concrete trials are kept alongside the abstract ones because they are the
  versions that compute.
- **Universal assumptions** are documented in `Experiment/Main.v`'s header. Two
  that matter here: noises are mutually independent (true of the *initial* law
  only), and noise space = value space (D10), which rules out principal strata
  for now. UA6 "population is finite" is **misworded** — it is the sample that
  is finite.

---

## Decision log

One line each. Full reasoning for every entry is in
`docs/archive/RAE_plan-2026-11-18-long.md`.

| # | decision | why |
|---|---|---|
| D1 | The node set never changes; `Randomize n` cuts incoming edges | the variables are always there; we only change their relationships |
| D2 | `P` is an input, not a field of the model | a model is not tied to one population |
| D3 | Shadow encoding: a randomized node reads its own noise slot | matches the mechanism the code already had; cost is pitfall 4 |
| D4 | infotheo `fdist` over `R`, not a homemade layer | brings bigop/lra/CI machinery; our theorems are symbolic anyway |
| D5 | mechanisms stay `nat`-valued; encode only at the probability boundary | reuses dsep-core verbatim; cost sits in one bridge file |
| D6 | no fixed coin: abstract `d_n` | proves a stronger theorem; uniform is a corollary. Superseded in part by D8 |
| D7 | `sample` is not a field of `experiment` | an experiment is a protocol, not a protocol plus a cohort |
| D8 | parents addressed **by node**, never by position | re-spelling the dag used to silently change what a mechanism meant |
| D9 | `context` = noise draw, `world` = solved values, `raw_context` = nat-coded | one meaning each, everywhere |
| D10 | noise space = value space | a source node takes its noise as its value, so they coincide there anyway |
| D11 | `Filter` deferred (design kept) | loses decidable equality on operations and breaks the product law |
| D12 | a typed operation **surface** that compiles down, not a retyped `operation` | keeps mathcomp out of `Main.v`; avoids transports from a moving `Node G` |
| D13 | sample **size** is a field of `texperiment`; the sample is not | N is pre-registered design; a size names no population |
| D14 | dataset columns carry an `is_measured` ticket | a total version would hand back fake data for an unmeasured node |
| D15 | the coin is a **parameter** of the semantics, not a field or an argument | no theorem needs to *read* it, only to substitute it |
| D16 | **one state, one step**: graph and mechanisms move together | implements D1; deletes the whole parallel graph-only layer |
| D17 | `Intervene` and `Randomize` stay **separate** constructors | merging deletes nothing, makes "is this randomized?" undecidable, and does not buy real stochastic interventions (only pushforwards of `P_a` are reachable) |

---

## Open design questions

Each needs a decision before the code moves.

1. **Should `log_val` carry an `is_measured` ticket?** Today it is total and
   silently returns `dec n 0` for an unmeasured node (pitfall 2). The dataset
   layer already uses a ticket. Trade-off: a ticket makes the error impossible
   but every statement about a logged value grows a hypothesis.
2. **Should the experimenter's coin get its own coordinate?** This is what
   would fix baseline measurement (pitfall 4). Costs a change to D3 and widens
   the noise space.
3. **Should `Randomize`'s semantics become literally `Intervene` at this
   unit's own draw?** Would delete `randomize_graphfun`, `solve_rand*`,
   `randomize_semantic_do` and `eval_cut_randomize`. Reverses D3, touches
   `Prob.v`, adds an `odflt 0` wart, and does not fix pitfall 4. *Currently on
   hold at Blanca's instruction.*
4. **How general should Adequacy II be stated?** Per-protocol, or for every op
   list at once? Tied to M4d.

---

## Conventions

- Rocq 9.1.0, mathcomp 2.5.0, mathcomp-analysis, infotheo 0.9.7, HB.
- Build: `make -j4`. Logical paths are four `-Q` mappings into `dsep-core/`
  plus `-Q Experiment Experiment`; see `_CoqProject`.
- `dsep-core/` is **read-only**, vanilla Rocq (`nat`/`List`/`lia`).
- **Style boundary**: SSReflect and infotheo live inside `Prob.v` and
  `TypedExp.v`. The causal proofs in `Main.v` and `Correctness.v` stay vanilla
  Rocq. Do not let `fdist`/bigop names leak into them.
- Keep simplifying assumptions in module headers.
- Designer's choices are decided with Blanca first, then logged above.
- Blanca commits; Claude does not commit or push.
