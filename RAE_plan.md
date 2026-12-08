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

**Words, one meaning each.** "Log" is finite and belongs to one unit; the
probabilistic object is its *law*.

| word | means | level |
|---|---|---|
| `log` / **row** | one unit's finite record of what was read | individual |
| **row law** | the distribution of that record | population |
| **column** | one node's N values across the sample | sample |
| **dataset** | all the measured columns together | sample |

Step 2 outputs a row law; step 4 draws N rows from it.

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
  | Randomize (n : node) (r : node)  (* n takes the draw parked at slot r *)
  | Measure   (n : node).            (* write n's current value to the log *)
```

```
program  =  ⟨ G , F , p ⟩       G : a labelled dag
                                F : node ↦ (own noise, parent values) ↦ value
                                p : a list of operations
```

The glue condition is that F reads only the parents G declares
(`dag_fun_compatible`). Every operation has to keep it true.

Labels mark what cannot be done:

```coq
Inductive node_label := Treatment | Response | Unmeasurable | Allocation | Unlabeled.
```

An `Unmeasurable` node cannot be read. An `Allocation` node is not a variable
of the world at all — it exists only to own an exogenous slot for the
experimenter (D18), so it cannot be read either, and in the **initial**
graph it must be isolated:

```coq
(* on the operation *)
| Randomize n r =>
    node_in_graph n (dag ag) = true
    /\ node_in_graph r (dag ag) = true
    /\ label_of ag r = Allocation
    /\ r <> n
| Measure n =>
    node_in_graph n (dag ag) = true
    /\ label_of ag n <> Unmeasurable
    /\ label_of ag n <> Allocation

(* on the initial graph *)
forall r, label_of ag r = Allocation ->
  find_parents r (dag ag) = [] /\ find_children r (dag ag) = []
```

Each clause earns its place. `r <> n` is the precise statement of "do not
reuse nature's slot" — `Randomize n n` *is* the old D3 behaviour. **No
children** is the one needed for soundness: `U r` is independent of every
other slot by the product form, so balance is automatic unless `r` is an
ancestor of something measured. **No parents** is what keeps the graph acyclic
after `Randomize` adds `r → n`: surgery never gives `r` a parent, so no path
can end at `r`, so the new edge can close no cycle. Rejecting `Measure r`
is not needed for soundness (it would just return the assignment again) but
catches a real design error: a "covariate" that is by construction equal to
the treatment.

The graph clause constrains `init_graph` only, not every state: `Randomize n r`
wires `r → n` (step 3), so after a run an allocation node's children are
exactly the nodes it randomized. Using one `r` for two nodes therefore gives
them the **same** assignment — legal, occasionally wanted, but not two
independent draws.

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
own. That is **M4d**, and it is the main gap. What was settled about its shape
(2026-11-18):

**The state is three things, not one distribution.**

```
⟨  a joint law over (noise , row)  ,  F  ,  G  ⟩

initial:  P_U ⊗ δ_[]      — a product, because the row is empty
later:    not a product
```

Same three components the operational state carries, which is what lets the
two be compared at all (step 5).

*Why `F` has to be there.* Intervention is **not a function of the
observational joint**. Two models can share a joint over node values and
disagree on every intervention:

```
A:   X → Y                      P(Y | do(X=x))  =  P(Y | X=x)
B:   Z → X,  Z → Y              P(Y | do(X=x))  =  P(Y)
```

Same input, two answers — so no such function exists. A semantics whose state
is a law over *values* cannot interpret `Intervene`; it has to do surgery on
`F` and push forward again. `Measure` also reads the mechanisms at the moment
it runs, which is the second reason `F` is in the state.

*Why the row is in the same joint.* `⟦p⟧ = (noise law) ⊗ (row law)` is wrong:
the row is a deterministic function of the noise, so one `Measure` makes the
two maximally dependent. It has to be one joint — which is exactly what makes
conditioning on a recorded treatment meaningful (`rand_many_cond`).

*Do not type the state law as a per-node family* `forall n, R.-fdist (dom n)`.
Tempting, because `P` arrives in that shape, but it cannot hold the row.
`R.-fdist (context dom)` is already the type in the code; keep it.

**No operation does surgery on the law** (D18). All three leave the exogenous
law alone: `Intervene` and `Randomize` are mechanism surgery, `Measure` only
extends the row. So the semantics has exactly one probabilistic object — the
law fixed before the run — and everything else is deterministic bookkeeping
plus a pushforward.

**The product form over the noise is a value, not an invariant.** It survives
all three current operations. It would not survive selection
(`Filter`, D11): conditioning on solved values makes the noises dependent,
which is exactly selection bias.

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
  | Randomize n r => mk_unit_state (add_edge r n (cut_aug n (cur_graph st)))
                       (read_parent_graphfun n (cur_fun st)) (log st)
  | Measure n     => mk_unit_state (cur_graph st) (cur_fun st)
                       (log st ++ [(n, eval (dag (cur_graph st))
                                            (cur_fun st) n U)])
  end.
```

```
⟦Intervene n v⟧ ⟨G,F,L⟩ = ⟨ G∖→n          , F[n ↦ const v]     , L ⟩
⟦Randomize n r⟧ ⟨G,F,L⟩ = ⟨ (G∖→n) + r→n  , F[n ↦ read parent] , L ⟩
⟦Measure n⟧     ⟨G,F,L⟩ = ⟨ G             , F                  , L · (n, value of n under ⟨G,F⟩ at U) ⟩
```

Both surgeries cut **every arrow into n** and rewrite that node's mechanism, at
the same time, in one state (D16). `Randomize` then adds **one arrow back**,
`r → n`, so after the surgery `n`'s parent list is exactly `[r]` and "read
your parent" is unambiguous. The node set is still untouched — adding an edge
changes no vertex (D1). `Measure` changes nothing and is the only
operation that produces data — so it is the only one whose result depends on
*when* it runs.

**A unit cannot flip a coin** (D18). Nothing inside one unit's execution is
random — it is a deterministic function of what the unit was handed. So
`Randomize n r` is just `Intervene n v` at the value this unit was allocated,
and the randomness lives one level up, in the draw (step 4). The allocation
rides in the same `U`, in the slot of an allocation node `r`, so the runner
needs no extra input. It reaches `n` through the edge `r → n` rather than being
baked in as a constant — that is what keeps `F` the **same for every unit**,
which Adequacy II needs (D18).

Values are not stored in the dag. They are computed on demand from `U` by
`eval`, which is dsep-core's solver made total.

The post-experiment dag is just the graph part of the real run, and it depends
on neither the mechanisms nor the unit (`cur_graph_run_unit_total`). The static
checks (backdoor and friends) read that graph.

### 4. Sampling and the dataset

A sample of N units is a **row vector** of draws — not a collection of dags:

```coq
Definition sample (N : nat) := 'rV[context dom]_N.         (* TypedExp.v *)
Definition fdist_sample (N : nat) : R.-fdist (sample N) := (fdist_context P) `^ N.
Definition log_sample e n N (s : sample N) : 'rV[dom n]_N :=
  \row_i log_val e (s ``_ i) n.
```

```
s = (w₁, …, w_N)  drawn i.i.d. from P_U,  independently across units (D18)
column for node n  =  ( value n logs at w₁ , … , value n logs at w_N )
```

Each unit's draw carries nature's noise **and** its allocations, because an
allocation node is just a node and `context dom` gives every node a slot
(D18). So the allocation law for `a` is `P_r`, free and independent of
everything by the product form — no second law, no second draw. A node nobody
randomizes simply has no allocation node, and a `P_r` for an unused slot is as
harmless as a `P_n` for a node nobody measures.

`log_sample` runs the **same** protocol at each unit, so one column per
measured node. All the columns together are the `dataset` (D14), addressed by
node with an `is_measured` ticket so there is no column for a node nobody
measured.

One unit's row is indexed by **position**, not by node:

```coq
Definition logrec (k : nat) (ms : k.-tuple (Node G)) : finType :=
  {dffun forall i : 'I_k, dom (tnth ms i)}.
```

```
row  r = ( r₁ , … , r_k )      rᵢ ∈ dom (mᵢ)      one cell per READ, not per node
```

so a node read twice — baseline and endpoint — gets two cells, with different
laws. A row law is therefore a **joint** over the reads, and collapses to one
node's marginal (`fdist_log_val`) only when the protocol reads once.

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

Four layers, three gaps. The plan should keep them apart.

```
emp(column for n)                the sample      N units
    |   weak law, per value                          proved
fdist_log_val e n                the population  push P_U along the per-unit run
    |   commuting square                             proved, one shape at a time
fdist_do (te_mech te) a x        the theory      built from ⟨G,F⟩ only, no op list
    |   recursion over the op list                   MISSING — M4d
⟦p⟧_dist P_U                     the semantics   not written yet
```

**Gap 1 — the sample finds the population.** `emp_lln_any`, with no hypothesis
on the protocol or even the graph:

```
Pr[ |emp(n = v) − fdist_log_val e n v| ≥ ε ]  ≤  V / ((N+1)·ε²)
```

`fdist_log_val e n = dmap (λ w. log_val e w n) P_U` is the push of the draw
along the **operational** run, so this gap is pure probability — nothing
denotational on either side. Calling it "the sample finds the truth" is wrong:
it finds the population this protocol actually produces. Two holes: a union
bound over `#|dom n|` to get all values at once (cheapest open item), and the
variance constant is abstract. This is the half close to routine.

**Gap 2 — the population is the theory.** `fdist_do` and `fdist_do_rec` are
built from `solve_do` on the mechanism family and mention **no op list**, so
they are a denotation — of one `do`, not of a program. `rand_many_joint`,
`rand_many_cond` and `rand_full_emp_cond_converges` close the square against
them for the shape `randomize a ; measure a ; measure ms`. So the full chain,
empirical up to interventional law, is proved — but one protocol family at a
time, by hand, with the shape as a hypothesis.

**Gap 3 — M4d, the semantics of a program.** No `⟦·⟧_dist` is defined by
recursion over an op list, so the general statement

```
⟦p⟧_dist (P_U)  =  dmap (λ w. run p on unit w) (P_U)
```

cannot be written: with no second interpretation, the right side *is* the
definition of the left. This is the real content. Not trivial — it is the
commuting square between two readings of one syntax, and once `If` arrives it
becomes an inequation, not an equation. Closing it turns gap 2 from a family
of hand-proved cases into one induction.

**What counts as agreeing: the row, and only the row.** Not the final state,
and not the last read — the observable is every value the protocol *recorded*,
whenever in the run it was recorded. A baseline cell read before randomization
is as much part of the dataset as an endpoint cell. So the two semantics match
exactly when they give the same **row law**, and each cell's law is fixed by
the state at the moment of that read.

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
- **Backdoor correctness, respelled for the wired `r`** (D18). The old argument
  was "randomizing `T` leaves it with no incident edges". With `r → T` present
  it becomes: `T`'s only parent is an allocation node, whose only children are
  the nodes it randomized, so no path can leave `T` backwards and continue.
  Still the `Z = ∅` case. Touches `simple_rct_syntactically_correct` and the
  `Rct2`/`Rct3` examples.
- **M5e — general elaboration correctness**: `solve F w n = F n (w n) (λp. solve F w p)`.
  Diagnosed: the obstacle is the **positional ↔ keyed** parent correspondence,
  not the encoding. dsep-core hands a mechanism its parents as a list in
  `find_parents` order; `elab` reads a parent by node. Needs a ~10-line lemma
  about `get_parent_assignments` plus dependent funext. No graph induction
  expected. Range closure is *not* involved.
- **Balanced allocation.** D18 draws the assignment i.i.d. per unit. Real
  trials usually allocate exactly half, by permuting a fixed vector — which
  makes units **dependent**, so `` `^N `` and the i.i.d. weak law no longer
  apply. A genuinely different sampling layer; deferred on purpose.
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
   `label_of ag n <> Unmeasurable` for `Measure` — and, since D18, also
   `<> Allocation` — while the typed layer reduces to exactly those label
   obligations (`twf_operation`), because membership is a type. A concrete
   protocol discharges them by computation.
2. **Reading a column nobody measured.** `log_val` is *total*: a node with no
   log entry comes back as `dec n 0` — a believable number for data that does
   not exist. The dataset layer blocks this with an `is_measured` ticket (D14),
   but `log_val` itself does not. **Open design question, see below.**
3. **Acting in the wrong order.** The whole point of `Measure` being the only
   time-sensitive operation. There is no longer an ordering restriction in the
   language (`measures_last` deleted 2026-11-03), so order is free and the
   semantics has to get it right.
4. **Randomization must balance the baseline.** Under the single-slot design
   (D3) one slot `w(a)` served as both nature's noise at `a` and the
   experimenter's coin, so a pre-randomization read of anything downstream of
   `a` was correlated with the assignment — randomization failing to balance
   baseline covariates, which is the one property an RCT exists to deliver.
   **D18 fixes this** by making the allocation an independent draw. Keep it
   fixed: any later change that routes the assignment back through nature's
   noise brings it straight back.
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
| D1 | The node set never changes; surgery only adds and removes edges | the variables are always there; we only change their relationships |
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
| D17 | `Intervene` and `Randomize` stay **separate** constructors | merging deletes nothing and makes "is this randomized?" undecidable. A third reason — "merging does not buy stochastic interventions" — **died with D18**, which makes the allocation law free. |
| D18 | **2026-11-20: the experimenter's coin is an independent exogenous slot, parked on an isolated extra node**, named as an argument: `Randomize n r`, with `r` labelled `Allocation`. A unit's execution is deterministic — it cannot flip anything — so the coin must arrive in the draw. `Randomize a` installs `const (U r)` for an isolated node `r` with `dom r = dom a`, and the allocation law is just `P_r`. | Reusing nature's own slot (D3) forced the allocation law to equal `P_a`, made randomizing a source node a no-op, and broke baseline balance (pitfall 4). *Alt 1:* widen each node's noise slot to a pair — changes `dom`, `enc`/`dec` and D10. *Alt 2:* a second `context` beside the first (`full_context`, with its own law `q`) — changes no existing type but retypes the population law everywhere and adds a parameter, ~4× the diff. The extra node needs **no new type, no new parameter, no runner argument, and no change to `fdist_context`**, because `context dom` already gives every node a slot: declaring a node *is* declaring a slot. **`r` is wired**: `Randomize n r` cuts `n`'s incoming edges and then adds `r → n`, installing "read your parent" instead of `const (U r)`. Forced, not cosmetic — dsep-core hands a mechanism only its own slot and its parents' values, so a *unit-independent* mechanism yielding `U r` exists only when `r` is a parent of `n`; and `nodefun` cannot be widened, since dsep-core is read-only and both semantics run its solver. Baking in `const (U r)` would make `F` differ from unit to unit, forcing the denotational state to carry `F : noise → mechanisms` — a per-unit re-run in disguise, which is the vacuity M4d exists to remove. Bonus: the post-experiment graph now *shows* the randomization — `T ← r` with `r` exogenous is the picture of why a trial identifies the effect — and it is the shape IV and non-compliance need. Extra cost: the backdoor argument stops being "T has no incident edges" (see *not proved yet*), and `Allocation` isolation becomes a condition on `init_graph` rather than an invariant. Consequences: **no operation does law surgery**, and `Randomize` is a stochastic intervention with `Intervene` its point-mass case, both literally. Costs: the graph carries nodes that are not variables of the world (marked by a new `Allocation` label, so they are at least checkable and unreadable), and in the typed layer the slot gives `w r : dom r` where a `dom n` is wanted, so the 15 `rand_*` theorems gain a hypothesis `dom r = dom n` with one `ecast` confined to `log_val_randomized` — `erefl` on any concrete protocol. Carrying that equality *inside* `TRandomize` was rejected: a proof term in `toperation` would kill decidable equality, which is the surviving leg of D17. |

---

## Open design questions

Each needs a decision before the code moves.

1. **Should `log_val` carry an `is_measured` ticket?** Today it is total and
   silently returns `dec n 0` for an unmeasured node (pitfall 2). The dataset
   layer already uses a ticket. Trade-off: a ticket makes the error impossible
   but every statement about a logged value grows a hypothesis.
2. **How general should Adequacy II be stated?** Per-protocol, or for every op
   list at once? Tied to M4d.
*Also settled 2026-11-20:* `Randomize` names its slot as an **argument**,
`Randomize n r`, not as a field on `aug_graph`. A field would give a node one
allocation slot forever, so **crossover designs** — two independent draws for
the same node — would be inexpressible. (D15's objection to `TRandomize n d`
does not apply: `r` is a node, not a distribution, so the typed layer stays
`R`-free.)

*Settled 2026-11-20 (D18):* the coin gets its own coordinate — which also
answers "should `Randomize` become `Intervene` at a drawn value": yes, at the
**allocation** draw, not at nature's noise.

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
