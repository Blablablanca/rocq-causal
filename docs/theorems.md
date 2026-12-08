# Proved results

Every `Theorem` and `Corollary` in the build, plus the key lemmas. All end in
`Qed`; there are no admits. Line numbers are from 2026-12-08.

Not listed: about 140 helper lemmas, and `Example`s (concrete checks by
`reflexivity`).

**Notation used below**

```
w                 one unit's noise draw (a "context"); one value per node
P_U = ⊗ₙ Pₙ       the law of w: each node's noise drawn on its own
wf                G is well formed and has no cycle
ops = [...]       the protocol's operation list
rand a r / meas n Randomize a with the coin of allocation node r / Measure n
iso r             r is isolated in G: no edge touches it (D18)
coin x            r's mechanism applied to noise x, read as a value of a
Q_a = coin_# P_r  the allocation law: the law of the arm a unit is given
log_e(w, n)       the value unit w logs for node n under protocol e
P_e(n = v)        the law of that logged value over w ~ P_U
P(n = v | do(a := x))      the interventional law (surgery on F, then push P_U)
P(ms = y | do(a := x))     the same for a list of nodes ms, read as one table y
solve F w n       node n's value in the world that w gives, under mechanisms F
row               one cell per read, in program order (the typed table logrec ms)
⟦p⟧               the denotation: the law of the row program p produces
```

---

## 1. Semantics

How one unit runs a protocol, and the law over units.

**eval_find_value** · [Main.v:213](../Experiment/Main.v:213)
In a wf graph with every noise given, the solver always returns a value.
```
wf, U complete, u ∈ G  ⟹  find_value G g u U = Some (eval G g u U)
```

**apply_op_preserves_wf** · [Main.v:603](../Experiment/Main.v:603)
One step keeps the unit's state well formed.
```
wf st,  apply_op U st op = Some st'  ⟹  wf st'
```

**run_unit_preserves_wf** · [Main.v:657](../Experiment/Main.v:657)
A whole run keeps the state well formed.
```
wf st,  run_unit U st p = Some st'  ⟹  wf st'
```

**measure_total** · [Main.v:688](../Experiment/Main.v:688)
The log grows by exactly one entry per `Measure`.
```
run_unit U st p = Some st'  ⟹  |log st'| = |log st| + #{Measure in p}
```

**apply_op_total_correct** · [Main.v:763](../Experiment/Main.v:763)
On a well-formed step, the partial and total step functions agree.
```
wf, U complete, wf_op op  ⟹  apply_op U st op = Some (apply_op_total U st op)
```

**cur_graph_run_unit_total** · [Main.v:802](../Experiment/Main.v:802)
The graph after a run depends only on the graph before it, not on the noise.
```
G(st) = G(st')  ⟹  G(run U st p) = G(run U' st' p)
```

**cur_graph_run_unit_total_U** · [Main.v:815](../Experiment/Main.v:815)
Special case: two units with different noise end with the same graph.
```
G(run U st p) = G(run U' st p)
```

**cur_fun_run_unit_total**, **cur_fun_run_unit_total_U** · [Main.v:828](../Experiment/Main.v:828), [Main.v:840](../Experiment/Main.v:840)
The mechanisms after a run also depend only on the structural state before it, never on the unit. So the structural part (G, F) is shared by all units.
```
G(st) = G(st'),  F(st) = F(st')  ⟹  F(run U st p) = F(run U' st' p)          F(run U st p) = F(run U' st p)
```

**run_unit_total_correct** · [Correctness.v:361](../Experiment/Correctness.v:361)
A well-formed protocol never fails; the partial runner equals the total one.
```
wf, U complete, allocation nodes parentless, ∀op ∈ p. wf_op op  ⟹  run_unit U st p = Some (run_unit_total U st p)
```

**run_measures_log** · [Correctness.v:916](../Experiment/Correctness.v:916)
Measuring a list of nodes appends their solved values, in order.
```
log(run U ⟨G, F, L⟩ [meas m | m ← ms]) = L ++ [(m, eval G F m U) | m ← ms]
```

**log_run_measures** · [Correctness.v:946](../Experiment/Correctness.v:946)
So the logged value of a measured node is its solved value.
```
n ∈ ms  ⟹  log(run U ⟨G, F, []⟩ [meas ms])(n) = Some (eval G F n U)
```

**G_well_formed_wire**, **contains_cycle_wire** · [Correctness.v:197](../Experiment/Correctness.v:197), [Correctness.v:271](../Experiment/Correctness.v:271)
The `Randomize n r` surgery (cut n's incoming edges, add r → n) keeps the graph well formed, and acyclic when r has no parents.
```
wf G, n, r ∈ G  ⟹  wf (cut n G + r→n)          wf, acyclic, r ≠ n, pa(r) = ∅  ⟹  acyclic (cut n G + r→n)
```

**parent_induction** · [Correctness.v:399](../Experiment/Correctness.v:399)
Induction along parents in an acyclic graph.
```
wf, acyclic,  (∀w. (∀p ∈ pa(w). P p) ⟹ P w)  ⟹  ∀w ∈ G. P w
```

**randomize_semantic_do** · [Correctness.v:470](../Experiment/Correctness.v:470)
Randomizing n with the coin of a parentless node r is setting n to r's value. A unit's run is deterministic: randomize is intervene at the value that unit was given.
```
wf, r ≠ n, pa(r) = ∅, U complete  ⟹  find_value (cut n G + r→n) (rand_n g) w U = do(n := eval G g r U) at w
```

**eval_wire_randomize** · [Correctness.v:548](../Experiment/Correctness.v:548)
The same through the total evaluator, on the state's graph after a `Randomize n r` step.
```
eval (wire n r ag) (rand_n g) w U = eval (do n G) (do_n (eval G g r U) g) w U
```

**find_value_childless_noise** · [Correctness.v:569](../Experiment/Correctness.v:569)
A node with no children has its noise read by itself alone.
```
(∀k ≠ r. U(k) = U'(k)),  r has no children,  x ≠ r  ⟹  find_value G g x U = find_value G g x U'
```

**semantic_do_self** · [Correctness.v:893](../Experiment/Correctness.v:893)
Setting n to v makes n equal v.
```
wf, U complete  ⟹  do(n := v) at n = Some v
```

**do_idem** · [Correctness.v:164](../Experiment/Correctness.v:164)
Cutting the same node twice is cutting it once.
```
do n (do n G) = do n G
```

**find_value_U_ext** · [Correctness.v:809](../Experiment/Correctness.v:809)
The solver sees the noise only through lookups.
```
(∀k. U(k) = U'(k))  ⟹  find_value G g u U = find_value G g u U'
```

**find_value_cons_redundant** · [Correctness.v:820](../Experiment/Correctness.v:820)
Writing a noise value that is already there changes nothing.
```
U(k) = Some v  ⟹  find_value G g u ((k,v) :: U) = find_value G g u U
```

**find_value_U_ext_ignore** · [Correctness.v:873](../Experiment/Correctness.v:873)
If b's mechanism ignores its own noise, the solver ignores U at b.
```
(∀k ≠ b. U(k) = U'(k)),  g_b ignores its noise  ⟹  find_value G g u U = find_value G g u U'
```

**fdist_contextE** · [Prob.v:1406](../Experiment/Prob.v:1406)
The noise law is a product.
```
P_U(w) = ∏ₙ Pₙ(w n)
```

**fdist_context_marginal** · [Prob.v:1412](../Experiment/Prob.v:1412)
One node's noise has its own law.
```
(w ↦ w n)_# P_U = Pₙ
```

**fdist_context_pair** · [Prob.v:1440](../Experiment/Prob.v:1440)
Two different nodes' noises are independent.
```
x ≠ y  ⟹  (w ↦ (w x, w y))_# P_U = P_x ⊗ P_y
```

**big_context_off** · [Prob.v:1494](../Experiment/Prob.v:1494)
A sum that does not look at slot a gives the same total whatever a is fixed to.
```
q, h ignore w a  ⟹  Σ_{w a = x, q w} h w = Σ_{w a = y, q w} h w
```

**dmap_split_off** · [Prob.v:1516](../Experiment/Prob.v:1516)
If F ignores slot a except through its first argument, then a's draw splits off as an independent first step.
```
F x ignores w a  ⟹  law of (w a, F (w a) w) = x ~ P_a ; y ~ (F x)_# P_U ; return (x, y)
```

**fdist_worldE** · [Prob.v:1624](../Experiment/Prob.v:1624)
The law of worlds is the noise law pushed through the solver.
```
P_world(v) = Σ_{w : solve F w = v} P_U(w)
```

**fdist_world_marginal** · [Prob.v:1641](../Experiment/Prob.v:1641)
Its marginal at n is n's observational law.
```
(v ↦ v n)_# P_world = P(n)
```

**log_val_measure** · [TypedExp.v:260](../Experiment/TypedExp.v:260)
Measuring one node logs its solved value.
```
ops = [meas n]  ⟹  log_e(w, n) = solve F w n
```

**log_val_rand_fst**, **log_val_rand_snd** · [TypedExp.v:762](../Experiment/TypedExp.v:762), [TypedExp.v:772](../Experiment/TypedExp.v:772)
In "randomize a with r, measure a, measure n", both logged values come from the randomized model.
```
ops = [rand a r; meas a; meas n]  ⟹  log_e(w, a) = solve_rand a r w a,   log_e(w, n) = solve_rand a r w n
```

**log_val_randomized** · [TypedExp.v:891](../Experiment/TypedExp.v:891)
The same for any list of measured nodes after one `Randomize`.
```
ops = rand a r :: [meas ns],  n ∈ ns  ⟹  log_e(w, n) = solve_rand a r w n
```

### Denotational semantics (M4d)

The same program read on laws ([Denot.v](../Experiment/Denot.v)). The state is
`⟨G, F, j, μ⟩` with `μ` a law on (noise, row). `Intervene` and `Randomize`
change only `G` and `F`; `Measure` pushes `μ` forward, writing cell `j`.
`⟦p⟧ = snd_# μ`.

**wcell_rowof** · [Denot.v:91](../Experiment/Denot.v:91)
Writing the next cell of a row is appending to the log.
```
wcell |L| c (rowof L) = rowof (L ++ [(m, c)])
```

**drun_law** · [Denot.v:161](../Experiment/Denot.v:161)
The invariant: the law the fold carries is always the noise paired with the operational row.
```
∀w. |L w| = j  ⟹  μ after q, started from (w ↦ (w, rowof (L w)))_# P_U
                   = (w ↦ (w, rowof (log (run_w q from L w))))_# P_U
```

**denot_adequacy** (Adequacy I) · [Denot.v:189](../Experiment/Denot.v:189)
The denotation of any program is the law of the row its operational run produces. No hypotheses.
```
⟦p⟧ = (w ↦ row of run_w p)_# P_U
```

---

## 2. Elaboration

The typed layer (values in `dom n`, parents read by node) matches the nat layer
dsep-core runs.

**to_assign_get** · [Prob.v:520](../Experiment/Prob.v:520)
Writing a typed noise draw as a nat list and reading node i back gives i's code.
```
to_assign(w)(i) = Some (enc_i (w i))
```

**to_assign_complete** · [Prob.v:566](../Experiment/Prob.v:566)
A typed draw gives every node a noise value.
```
to_assign(w) assigns every node of G
```

**elab_compatible** · [Prob.v:655](../Experiment/Prob.v:655)
An elaborated mechanism reads only its declared parents.
```
elab F is compatible with G
```

**find_value_to_assign** · [Prob.v:690](../Experiment/Prob.v:690)
On a typed draw the solver never falls back to its default.
```
wf  ⟹  find_value G (elab F) n (to_assign w) = Some (eval …)
```

**solve_source** · [Prob.v:726](../Experiment/Prob.v:726)
A parentless node takes its mechanism applied to its own noise.
```
wf, pa(n) = ∅, F n u _ = g u  ⟹  solve F w n = g (w n)
```

**parent_assignments_eval** · [Prob.v:754](../Experiment/Prob.v:754)
What dsep-core hands a mechanism is the list of its parents' solved values.
```
find_values L = Some Pv,  L' ⊆ L,  get_parent_assignments Pv L' = Some pa
  ⟹  pa = [eval m | m ← L']
```

**nth_default_map_index** · [Prob.v:779](../Experiment/Prob.v:779)
Reading a list member by its position gives that member's entry.
```
x ∈ L  ⟹  nth (map f L) (index x L) = f x
```

**solve_unfold** (M5e) · [Prob.v:801](../Experiment/Prob.v:801)
The solver computes what the typed mechanism says, at every node.
```
wf  ⟹  solve F w n = F n (w n) (λ p. solve F w p)
```

**solve_doE** · [Prob.v:845](../Experiment/Prob.v:845)
`solve_do` is the solver on the cut graph with a's mechanism set to a constant.
```
solve_do a v w n = dec_n (eval (do a G) (do_a v (elab F)) n (to_assign w))
```

**solve_do_off** · [Prob.v:862](../Experiment/Prob.v:862)
After do(a := v), a's own noise is never read.
```
(∀m ≠ a. w m = w' m)  ⟹  solve_do a v w n = solve_do a v w' n
```

**solve_do_self** · [Prob.v:886](../Experiment/Prob.v:886)
Setting a to v makes a equal v.
```
wf  ⟹  solve_do a v w a = v
```

**eval_do_dec** · [Prob.v:943](../Experiment/Prob.v:943)
Intervening at two codes that decode to the same value of a changes no typed value: children read a only through `dec a`.
```
wf, dec_a c = dec_a c'  ⟹  dec_n (eval (do a G) (do_a c F) n) = dec_n (eval (do a G) (do_a c' F) n)
```

**solve_randE** · [Prob.v:1016](../Experiment/Prob.v:1016)
Randomizing a with r's coin is setting a to the coin that unit was allocated.
```
wf, r ≠ a, pa(r) = ∅  ⟹  solve_rand a r w n = solve_do a (alloc a r w) w n
```

**solve_rand_self** · [Prob.v:1041](../Experiment/Prob.v:1041)
So a randomized node logs its allocated coin.
```
wf, r ≠ a, pa(r) = ∅  ⟹  solve_rand a r w a = alloc a r w
```

**alloc_coin**, **alloc_slot** · [Prob.v:1056](../Experiment/Prob.v:1056), [Prob.v:1072](../Experiment/Prob.v:1072)
The allocated coin depends on r's own slot alone.
```
wf, pa(r) = ∅  ⟹  alloc a r w = coin (w r)          w r = w' r  ⟹  alloc a r w = alloc a r w'
```

**solve_do_off_childless** · [Prob.v:1092](../Experiment/Prob.v:1092)
After do(a := v), a childless node's noise reaches no other node.
```
wf, r has no children, n ≠ r, (∀m ≠ r. w m = w' m)  ⟹  solve_do a v w n = solve_do a v w' n
```

**elab_op_wf**, **elab_ops_wf** · [TypedExp.v:89](../Experiment/TypedExp.v:89), [TypedExp.v:101](../Experiment/TypedExp.v:101)
A well-formed typed operation (or list) elaborates to a well-formed nat one.
```
twf op  ⟹  wf_op (elab op)          ∀op ∈ p. twf op  ⟹  ∀op ∈ elab p. wf_op op
```

**elab_exp_wf** · [TypedExp.v:173](../Experiment/TypedExp.v:173)
A well-formed typed experiment elaborates to a well-formed experiment.
```
wf ag,  allocation nodes isolated,  ∀op ∈ ops. twf op  ⟹  wf (elab_exp te)
```

**elab_measures** · [TypedExp.v:882](../Experiment/TypedExp.v:882)
Elaborating a list of measures gives the same list of measures.
```
elab [meas n | n ← ns] = [Measure (id n) | n ← ns]
```

---

## 3. Identification

What a protocol logs equals a causal quantity.

**Pr_outcome** · [TypedExp.v:602](../Experiment/TypedExp.v:602)
The chance that a unit logs v is the logged law at v.
```
P_U{ w | log_e(w, n) = v } = P_e(n = v)
```

**cPr_outcome_eq** · [TypedExp.v:648](../Experiment/TypedExp.v:648)
If the joint law of two logged values is "draw m, then draw n from k(m)", the conditional is k.
```
P_e(m = u) ≠ 0,  P_e(m, n) = u ~ P_e(m) ; v ~ k u  ⟹  P_e(n = v | m = u) = k u v
```

**cPr_obs_eq** · [TypedExp.v:1013](../Experiment/TypedExp.v:1013)
The same for any two functions of the noise.
```
P(f = u) ≠ 0,  law(f, g) = u ~ law f ; v ~ k u  ⟹  P(g = v | f = u) = k u v
```

**measure_source_law** · [TypedExp.v:279](../Experiment/TypedExp.v:279)
Measuring a parentless node logs its mechanism pushed over its noise.
```
wf, pa(n) = ∅, ops = [meas n], F n u _ = g u  ⟹  P_e(n) = g_# Pₙ
```

**measure_source_law_echo** · [TypedExp.v:297](../Experiment/TypedExp.v:297)
If that mechanism just copies its noise, the logged law is the noise law.
```
… F n u _ = u  ⟹  P_e(n) = Pₙ
```

**split_coin** · [TypedExp.v:722](../Experiment/TypedExp.v:722)
A joint that draws a unit's coin and then anything that does not read r's slot is drawn by first drawing the arm from Q_a.
```
T x ignores w r  ⟹  law of (coin (w r), T (coin (w r)) w) = x ~ Q_a ; y ~ (T x)_# P_U ; (x, y)
```

**rand_full_fst_law** · [TypedExp.v:791](../Experiment/TypedExp.v:791)
After randomizing a, the logged a has the allocation law.
```
wf, iso r, r ≠ a, ops = [rand a r; meas a; meas n]  ⟹  P_e(a) = Q_a
```

**rand_full_joint** · [TypedExp.v:808](../Experiment/TypedExp.v:808)
The logged pair is: draw the arm x, then draw n from its do-law.
```
wf, iso r, r ≠ a, n ≠ r, ops = [rand a r; meas a; meas n]  ⟹  P_e(a, n) = x ~ Q_a ; y ~ P(n | do(a := x)) ; (x, y)
```

**rand_full_cond** · [TypedExp.v:838](../Experiment/TypedExp.v:838)
So the outcome law within arm x is the interventional law.
```
… same,  Q_a(x) ≠ 0  ⟹  P_e(n = y | a = x) = P(n = y | do(a := x))
```

**rand_many_fst_law** · [TypedExp.v:1031](../Experiment/TypedExp.v:1031)
With many measured nodes, the logged a still has the allocation law.
```
wf, iso r, r ≠ a, ops = rand a r :: meas a :: [meas ms]  ⟹  P_e(a) = Q_a
```

**rand_many_joint** · [TypedExp.v:938](../Experiment/TypedExp.v:938)
The logged arm and whole table: draw the arm, then the whole table from its do-law.
```
wf, iso r, r ≠ a, r ∉ ms, ops = rand a r :: meas a :: [meas ms]  ⟹  P_e(a, ms) = x ~ Q_a ; y ~ P(ms | do(a := x)) ; (x, y)
```

**rand_many_cond** · [TypedExp.v:1049](../Experiment/TypedExp.v:1049)
The whole table's law within arm x is the interventional joint law.
```
… same,  Q_a(x) ≠ 0  ⟹  P_e(ms = y | a = x) = P(ms = y | do(a := x))
```

**rand_many_contrast** · [TypedExp.v:1081](../Experiment/TypedExp.v:1081)
The difference a trial reports between two filled arms is the difference of the do-laws.
```
… same,  Q_a(x) ≠ 0,  Q_a(x′) ≠ 0
  ⟹  P_e(ms = y | a = x) − P_e(ms = y | a = x′) = P(ms = y | do(a := x)) − P(ms = y | do(a := x′))
```

**rand_many_contrast_mean** · [TypedExp.v:1104](../Experiment/TypedExp.v:1104)
The same for the average of any score f; with f an outcome score, this is the average treatment effect.
```
… same hypotheses  ⟹  Σ_y f(y)·P_e(ms = y | a = x) − Σ_y f(y)·P_e(ms = y | a = x′)
                      = Σ_y f(y)·P(ms = y | do(a := x)) − Σ_y f(y)·P(ms = y | do(a := x′))
```

**denot_rand** · [Denot.v:229](../Experiment/Denot.v:229)
The denotation of "randomize a with r, then measure ms": each unit's row is its table under do(a := its coin).
```
wf, iso r, r ≠ a, ops = rand a r :: [meas ms]  ⟹  ⟦p⟧ = (w ↦ [solve_do a (coin (w r)) w m | m ← ms])_# P_U
```

**denot_rand_mixture** · [Denot.v:256](../Experiment/Denot.v:256)
The theoretical distribution of a randomized trial: draw the arm from the allocation law, then the whole table from that arm's interventional law. With ms = a :: ms′ this is the RCT.
```
wf, iso r, r ≠ a, r ∉ ms, ops = rand a r :: [meas ms]  ⟹  ⟦p⟧ = x ~ Q_a ; P(ms | do(a := x))
```

**rand_many_pair** · [TypedExp.v:1130](../Experiment/TypedExp.v:1130)
One column of that table, paired with the arm.
```
… n ∈ a :: ms, n ≠ r  ⟹  P_e(a, n) = x ~ Q_a ; y ~ P(n | do(a := x)) ; (x, y)
```

**rand_many_cond_col** · [TypedExp.v:1161](../Experiment/TypedExp.v:1161)
One column's law within arm x is its interventional law.
```
… n ∈ a :: ms, n ≠ r,  Q_a(x) ≠ 0  ⟹  P_e(n = v | a = x) = P(n = v | do(a := x))
```

### Worked examples

Rct2 is `T → R`. T's natural mechanism is biased (everyone gets placebo).
Rct3 is `Z → X → Y`, `Z → Y`, where Z is age, a confounder. Each graph also has
an isolated allocation node A holding the coin; A echoes its noise and shares
the treatment's type, so Q = P_A.

**rct2_log_law** · [Rct2.v:212](../Experiment/Rct2.v:212)
Randomize T, measure R: R is logged as h of the two noises.
```
P_e(R) = (w ↦ h (w A) (w R))_# P_U
```

**rct2_correct** · [Rct2.v:229](../Experiment/Rct2.v:229)
That is a mixture over the coin; the biased mechanism is gone.
```
P_e(R) = t ~ P_A ; h(t, ·)_# P_R
```

**rct2g_log_law**, **rct2_correct_gen** · [Rct2.v:420](../Experiment/Rct2.v:420), [Rct2.v:432](../Experiment/Rct2.v:432)
The same for any finite domains and any bias.
```
P_e(R) = (w ↦ h (w A) (w R))_# P_U = t ~ P_A ; h(t, ·)_# P_R
```

**rct3_log_law** · [Rct3.v:235](../Experiment/Rct3.v:235)
Randomize X with A's coin, measure Y: Y is logged as h₃ of the coin and Z's noise.
```
P_e(Y) = (w ↦ h₃ (w A) (w Z))_# P_U
```

**rct3_correct** · [Rct3.v:251](../Experiment/Rct3.v:251)
It splits into a mixture: randomization breaks the confounding.
```
P_e(Y) = t ~ P_A ; h₃(t, ·)_# P_Z
```

**fdist_do_rct3_Y** · [Rct3.v:296](../Experiment/Rct3.v:296)
The interventional law of Y at X = t.
```
P(Y | do(X := t)) = h₃(t, ·)_# P_Z
```

**rct3_is_mixture_of_do** · [Rct3.v:313](../Experiment/Rct3.v:313)
So the trial's Y law is a mixture of do-laws.
```
P_e(Y) = t ~ P_A ; P(Y | do(X := t))
```

**obs3_log_law** · [Rct3.v:515](../Experiment/Rct3.v:515)
Just measuring Y (no randomization) mixes in the bias.
```
P_obs(Y) = (a ↦ h₃ (bias a) a)_# P_Z
```

**rct3_differs_from_obs3** · [Rct3.v:562](../Experiment/Rct3.v:562)
For a concrete P₃, the trial and the observational study log different Y laws.
```
P_rct(Y) ≠ P_obs(Y)
```

**obs3_is_not_do_mixture** · [Rct3.v:577](../Experiment/Rct3.v:577)
So the observational law is not the mixture of do-laws.
```
P_obs(Y) ≠ t ~ P_A ; P(Y | do(X := t))
```

**rct3_full_joint**, **rct3_full_Y_law**, **rct3_full_cond** · [Rct3.v:675](../Experiment/Rct3.v:675), [Rct3.v:695](../Experiment/Rct3.v:695), [Rct3.v:711](../Experiment/Rct3.v:711)
Randomize X, measure X and Y: the pair, the Y marginal, and the per-arm law.
```
P_e(X, Y) = x ~ P_A ; y ~ P(Y | do(X := x)) ; (x, y)
P_e(Y)    = x ~ P_A ; P(Y | do(X := x))
P_A(x) ≠ 0  ⟹  P_e(Y = y | X = x) = P(Y = y | do(X := x))
```

**rct3_cov_joint**, **rct3_cov_cond**, **rct3_cov_Y_cond** · [Rct3.v:895](../Experiment/Rct3.v:895), [Rct3.v:912](../Experiment/Rct3.v:912), [Rct3.v:933](../Experiment/Rct3.v:933)
Also measure the covariate Z: the table (Y, Z) per arm is its do-law.
```
P_e(X, (Y,Z)) = x ~ P_A ; y ~ P((Y,Z) | do(X := x)) ; (x, y)
P_A(x) ≠ 0  ⟹  P_e((Y,Z) = y | X = x) = P((Y,Z) = y | do(X := x))
P_A(x) ≠ 0  ⟹  P_e(Y = y | X = x) = P(Y = y | do(X := x))
```

---

## 4. Convergence

What N units report gets close to the law.

**sum_iidE** · [Prob.v:168](../Experiment/Prob.v:168)
The i.i.d. sum is the sum of the row of copies.
```
sum_iid_{n+1} f = Σᵢ fᵢ
```

**emp_rV_sum_iid** · [Prob.v:270](../Experiment/Prob.v:270)
An empirical frequency is an i.i.d. average of indicators.
```
emp(f(s))(v) = (Σᵢ 1[f(sᵢ) = v]) / (N+1)
```

**ratio_close** · [Prob.v:364](../Experiment/Prob.v:364)
If numerator and denominator are each within δ, the ratio is within 4δ/b.
```
0 ≤ a ≤ b,  2δ ≤ b,  |â − a| ≤ δ,  |b̂ − b| ≤ δ  ⟹  |â/b̂ − a/b| ≤ 4δ/b
```

**emp_event_lln** · [TypedExp.v:1226](../Experiment/TypedExp.v:1226)
Weak law for any event: the sample fraction is near its probability.
```
Pr( |freq_N(A) − P_U(A)| ≥ ε ) ≤ V(1_A) / ((N+1) ε²)
```

**emp_freqE** · [TypedExp.v:1248](../Experiment/TypedExp.v:1248)
A column's reported frequency is the event fraction for "logged v".
```
emp_freq_N(n, v) = freq_N{ w | log_e(w, n) = v }
```

**measure_lln_any**, **emp_lln_any** · [TypedExp.v:1258](../Experiment/TypedExp.v:1258), [TypedExp.v:1278](../Experiment/TypedExp.v:1278)
Weak law for any protocol's logged value, with no hypothesis.
```
Pr( |emp_freq_N(n, v) − P_e(n = v)| ≥ ε ) ≤ V / ((N+1) ε²)
```

**measure_source_lln**, **measure_source_emp_lln** · [TypedExp.v:357](../Experiment/TypedExp.v:357), [TypedExp.v:488](../Experiment/TypedExp.v:488)
The same for a measured parentless node, with the target written as g_# Pₙ.
```
Pr( |emp_freq_N(n, v) − (g_# Pₙ)(v)| ≥ ε ) ≤ V / ((N+1) ε²)
```

**measure_source_empirical_rV** · [TypedExp.v:453](../Experiment/TypedExp.v:453)
If a sample's empirical law is exactly P_U, the logged column's is exactly g_# Pₙ.
```
emp(s) = P_U  ⟹  emp(log column of s) = g_# Pₙ
```

**measure_source_dataset** · [TypedExp.v:1902](../Experiment/TypedExp.v:1902)
The same, read from the dataset layer.
```
emp(s) = P_U  ⟹  emp(dataset column n) = g_# Pₙ
```

**emp_cond_bound** · [TypedExp.v:1326](../Experiment/TypedExp.v:1326)
Chebyshev for a conditional frequency.
```
0 < δ,  2δ ≤ P(B),  4δ/P(B) < ε
  ⟹  Pr( |freq(A | B) − P(A | B)| ≥ ε ) ≤ (V(1_{A∩B}) + V(1_B)) / ((N+1) δ²)
```

**emp_cond_converges** · [TypedExp.v:1368](../Experiment/TypedExp.v:1368)
A conditional frequency converges.
```
P(B) > 0  ⟹  ∃N₀ ∀N ≥ N₀.  Pr( |freq(A | B) − P(A | B)| ≥ ε ) ≤ δ
```

**pr_cond_off** · [TypedExp.v:1437](../Experiment/TypedExp.v:1437)
Bridge: "off by ε" as a probability equals the mass of the "off" set.
```
Pr[ |freq(A | B) − θ| ≥ ε ] = Pr{ s | ε ≤ |freq_s(A | B) − θ| }
```

**emp_cond_bound_fam**, **emp_cond_converges_fam** · [TypedExp.v:1447](../Experiment/TypedExp.v:1447), [TypedExp.v:1468](../Experiment/TypedExp.v:1468)
A whole family of conditionals with one condition B converges at once.
```
P(B) > 0  ⟹  ∃N₀ ∀N ≥ N₀.  Pr( ∃i. |freq(Aᵢ | B) − P(Aᵢ | B)| ≥ ε ) ≤ δ
```

**rand_full_emp_cond_converges** · [TypedExp.v:1529](../Experiment/TypedExp.v:1529)
In a trial, the reported outcome frequency in arm x converges to the do-law.
```
Q_a(x) > 0  ⟹  ∃N₀ ∀N ≥ N₀.  Pr( |freq(n = y | a = x) − P(n = y | do(a := x))| ≥ ε ) ≤ δ
```

**rand_full_emp_cond_converges_all** · [TypedExp.v:1555](../Experiment/TypedExp.v:1555)
… for all outcome values y at once.
```
Q_a(x) > 0  ⟹  ∃N₀ ∀N ≥ N₀.  Pr( ∃y. |freq(n = y | a = x) − P(n = y | do(a := x))| ≥ ε ) ≤ δ
```

**rand_many_emp_cond_converges_all** · [TypedExp.v:1585](../Experiment/TypedExp.v:1585)
… for every cell of arm x's whole table at once.
```
Q_a(x) > 0  ⟹  ∃N₀ ∀N ≥ N₀.  Pr( ∃y. |freq(ms = y | a = x) − P(ms = y | do(a := x))| ≥ ε ) ≤ δ
```

**cheb_tail_small** · [TypedExp.v:1626](../Experiment/TypedExp.v:1626)
A Chebyshev tail eventually drops below any δ.
```
0 < d, 0 < δ  ⟹  ∃N₀ ∀N ≥ N₀.  C / ((N+1) d) ≤ δ
```

**union_converges** · [TypedExp.v:1643](../Experiment/TypedExp.v:1643)
Union bound: per-index convergence gives convergence for all indices, at #|S| times the δ.
```
(∀i ∈ S ∃N₀ ∀N ≥ N₀. Pr(E_N i) ≤ δ)  ⟹  ∃N₀ ∀N ≥ N₀. Pr(⋃_{i∈S} E_N i) ≤ #|S| · δ
```

**emp_lln_all** · [TypedExp.v:1680](../Experiment/TypedExp.v:1680)
A whole reported column is close to its law, at every value at once.
```
∃N₀ ∀N ≥ N₀.  Pr( ∃v ∈ dom n. |emp_freq_N(n, v) − P_e(n = v)| ≥ ε ) ≤ #|dom n| · δ
```

**emp_obs_converges_all** · [TypedExp.v:1732](../Experiment/TypedExp.v:1732)
For any finite-valued observable f of a unit (for example its whole log as a row), the table of f over N units is close to the law of f, at every value at once.
```
∃N₀ ∀N ≥ N₀.  Pr( ∃b ∈ B. |emp(f(s₁), …, f(s_{N+1}))(b) − (f_# P_U)(b)| ≥ ε ) ≤ #|B| · δ
```

**denot_converges** (Adequacy II) · [Denot.v:207](../Experiment/Denot.v:207)
Run any program operationally on N units: the empirical law of their rows converges to the denotation, at every row at once.
```
∃N₀ ∀N ≥ N₀.  Pr( ∃r. |emp(row₁, …, row_{N+1})(r) − ⟦p⟧(r)| ≥ ε ) ≤ #|rows| · δ
```

**rand_full_emp_cond_converges_all_arms**, **rand_many_emp_cond_converges_all_arms** · [TypedExp.v:1783](../Experiment/TypedExp.v:1783), [TypedExp.v:1819](../Experiment/TypedExp.v:1819)
Every arm with positive mass, and every cell, at once.
```
∃N₀ ∀N ≥ N₀.  Pr( ∃x, Q_a(x) > 0. ∃y. |freq(ms = y | a = x) − P(ms = y | do(a := x))| ≥ ε ) ≤ #|dom a| · δ
```

### Worked examples

**rct2_emp_converges**, **rct2_emp_converges_eps_delta** · [Rct2.v:491](../Experiment/Rct2.v:491), [Rct2.v:515](../Experiment/Rct2.v:515)
Rct2's reported R frequency converges to the mixture law.
```
Pr( |emp_freq_N(R, v) − (t ~ P_A ; h(t, ·)_# P_R)(v)| ≥ ε ) ≤ V / ((N+1) ε²)    and so  ≤ δ eventually
```

**rct3_emp_converges**, **rct3_emp_converges_eps_delta** · [Rct3.v:366](../Experiment/Rct3.v:366), [Rct3.v:386](../Experiment/Rct3.v:386)
Rct3's reported Y frequency converges to the mixture of do-laws.
```
Pr( |emp_freq_N(Y, v) − (t ~ P_A ; P(Y | do(X := t)))(v)| ≥ ε ) ≤ V / ((N+1) ε²)    and so  ≤ δ eventually
```

**rct3_full_emp_cond_converges**, **rct3_full_emp_cond_converges_all** · [Rct3.v:756](../Experiment/Rct3.v:756), [Rct3.v:788](../Experiment/Rct3.v:788)
Rct3's per-arm Y frequency converges to the do-law, for one y or all y.
```
P_A(x) > 0  ⟹  ∃N₀ ∀N ≥ N₀.  Pr( ∃y. |freq(Y = y | X = x) − P(Y = y | do(X := x))| ≥ ε ) ≤ δ
```

---

## 5. Backdoor

Graph conditions for when randomization (or adjustment) identifies an effect.

**backdoor_correspondence** · [Main.v:901](../Experiment/Main.v:901)
The graph test for a backdoor set agrees with the meaning test.
```
syntactic_backdoor G T R Z  ⟺  semantic_backdoor G T R Z
  (no z ∈ Z is a descendant of T,  and  T ⟂ R | Z  in G minus T's outgoing edges)
```

**simple_rct_syntactically_correct** · [Correctness.v:726](../Experiment/Correctness.v:726)
After "randomize T with A, measure R", the empty set is a backdoor set.
```
wf ag, allocation nodes isolated, T a treatment, A an allocation node, R a response
  ⟹  syntactic_backdoor (post_dag (simple_rct T A R)) T R ∅
```

**wired_edge_touching**, **wired_no_TR_path** · [Correctness.v:627](../Experiment/Correctness.v:627), [Correctness.v:648](../Experiment/Correctness.v:648)
After the RCT surgery (and removing T's outgoing edges), the only edge touching T or A is A → T, so no simple path leaves T and reaches R.
```
(x, y) touches T or A  ⟹  (x, y) = (A, T)          no simple path T ⇝ R
```

**dsep_bool_of_no_acyclic_path** · [Correctness.v:693](../Experiment/Correctness.v:693)
No simple path between u and v means u and v are d-separated.
```
wf, no self-loops, no simple path u ⇝ v  ⟹  u ⟂ v | Z
```

**d_separated_sets_single** · [BackdoorSet.v:76](../Experiment/BackdoorSet.v:76)
Set d-separation on singletons is plain d-separation.
```
{u} ⟂ {v} | Z  ⟺  u ⟂ v | Z
```

**syntactic_backdoor_set_dsep** · [BackdoorSet.v:121](../Experiment/BackdoorSet.v:121)
The backdoor test for a set of treatments, unfolded.
```
backdoor_set G Xs R Z  =  (∀x ∈ Xs. no z ∈ Z is a descendant of x)  ∧  Xs ⟂ {R} | Z  in G minus Xs's outgoing edges
```

**syntactic_backdoor_set_single**, **syntactic_backdoor_gen_single** · [BackdoorSet.v:110](../Experiment/BackdoorSet.v:110), [BackdoorSet.v:171](../Experiment/BackdoorSet.v:171)
For one treatment and one response, the set versions are the old test.
```
backdoor_set G [x] R Z = backdoor G x R Z          backdoor_gen G [x] [R] W = backdoor G x R W
```

**backdoor_set_not_each** · [BackdoorSet.v:212](../Experiment/BackdoorSet.v:212)
A set can pass the backdoor test while some member fails it alone.
```
∃ G Xs R Z.  backdoor_set G Xs R Z  ∧  ¬ (∀x ∈ Xs. backdoor G x R Z)
```
