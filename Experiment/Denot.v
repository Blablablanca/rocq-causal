Set Warnings "-notation-overridden,-deprecated-library-file,-ambiguous-paths".
From HB Require Import structures.
From mathcomp Require Import all_ssreflect all_algebra finalg reals matrix.
From mathcomp Require boolp.
From infotheo Require Import ssr_ext ssralg_ext fdist proba.
From DAGs Require Import Basics_Constr Descendants CycleDetection.
From CausalDiagrams Require Import Assignments.
From Semantics Require Import FunctionRepresentation FindValue.
From Experiment Require Main.
From Experiment Require Import Prob TypedExp.

Set Implicit Arguments.
Unset Strict Implicit.

Local Open Scope fdist_scope.
Local Open Scope ring_scope.
Local Open Scope vec_ext_scope.

(* ===================================================================== *)
(* M4d: THE DENOTATIONAL SEMANTICS OF A PROGRAM                           *)
(* --------------------------------------------------------------------- *)
(* The operational semantics (Main.v) runs ONE unit: a fixed noise draw   *)
(* w, a state ⟨G, F, log⟩, and each operation a map on that state.  Here  *)
(* the same program text is read a second way, on LAWS (option B,         *)
(* decided 2026-11-23):                                                   *)
(*                                                                        *)
(*     state    ⟨ G , F , j , μ ⟩      μ a law on (noise , row)            *)
(*     initial  ⟨ G₀, F₀, 0 , P_U ⊗ δ_r₀ ⟩                                 *)
(*     Intervene / Randomize   change G and F;  μ unchanged               *)
(*     Measure m               μ′ = ((w, r) ↦ (w, r[j := value of m]))_# μ *)
(*     ⟦p⟧ = snd_# μ_final                                                *)
(*                                                                        *)
(* Every step is a map on laws.  The noise stays inside μ because a later *)
(* read can depend on the same noise as an earlier one (the XOR example). *)
(* G and F are plain data next to the law: they do not depend on the unit *)
(* ([Main.cur_graph_run_unit_total_U], [Main.cur_fun_run_unit_total_U]).  *)
(*                                                                        *)
(* A ROW is the typed table [logrec ms], one cell per READ, filled by     *)
(* POSITION: the j-th [Measure] writes cell j.  Cells not yet written     *)
(* hold the placeholder [dec _ 0].  [ms] is the list of nodes the program *)
(* measures, so the row type is fixed before the run and finite, which    *)
(* is what lets μ be an [fdist].                                          *)
(*                                                                        *)
(* ADEQUACY I ([denot_adequacy]): ⟦p⟧ is the law of the operational row,  *)
(* for EVERY program, with no hypothesis.                                 *)
(* ADEQUACY II ([denot_converges]): the empirical law of the rows that N  *)
(* operational runs produce converges to ⟦p⟧.                              *)
(* ===================================================================== *)

Section Denot.
Variable G : graph.
Unset Implicit Arguments.
Variable dom : Node G -> finType.
Variable enc : forall n : Node G, dom n -> nat.
Variable dec : forall n : Node G, nat -> dom n.
Set Implicit Arguments.
Variable R : realType.
Variable P : forall n : Node G, R.-fdist (dom n).
Hypothesis encK : forall n : Node G, cancel (enc n) (dec n).

Local Notation PU := (fdist_context P).

(* the row type: one cell per read, cell i in the domain of the i-th
   measured node *)
Variable k : nat.
Variable ms : k.-tuple (Node G).

Local Notation row := (logrec dom ms).

(* --- rows ------------------------------------------------------------- *)

(* write the code c into cell j *)
Definition wcell (j : nat) (c : nat) (r : row) : row :=
  [ffun i => if val i == j then dec (tnth ms i) c else r i].

(* the row an operational log gives: cell i is the i-th entry of the log,
   read by POSITION (not by node), decoded into cell i's domain; cells past
   the end of the log hold the placeholder *)
Definition rowof (L : assignments nat) : row :=
  [ffun i => dec (tnth ms i)
               (if (val i < size L)%N then seq.nth 0 [seq x.2 | x <- L] i else 0)].

(* the empty row *)
Definition row0 : row := rowof [::].

(* Main.v appends with Stdlib's [List.app]; it is mathcomp's [cat] *)
Lemma app_cat (T : Type) (s1 s2 : list T) : List.app s1 s2 = cat s1 s2.
Proof. by elim: s1 => //= x s1 ->. Qed.

(* writing the next cell is appending to the log *)
Lemma wcell_rowof (L : assignments nat) (m : node) (c : nat) :
  wcell (size L) c (rowof L) = rowof (cat L [:: (m, c)]).
Proof.
apply/ffunP => i; rewrite !ffunE size_cat /= addn1 ltnS.
case: (ltngtP (val i) (size L)) => Hi.
- by rewrite map_cat nth_cat size_map Hi.
- by [].
- by rewrite map_cat nth_cat size_map Hi ltnn subnn.
Qed.

(* --- the denotational state ------------------------------------------ *)

Record dstate : Type := mk_dstate {
  d_graph : Main.aug_graph;            (* G : the current graph             *)
  d_fun   : @graphfun nat;             (* F : the current mechanisms        *)
  d_pos   : nat;                       (* j : the next cell to write        *)
  d_law   : R.-fdist (context dom * row);  (* μ : law on (noise, row)       *)
}.

(* one operation, as a map on denotational states.  The structural half
   is the same surgery the operational step performs; only [Measure]
   touches the law, by a pushforward. *)
Definition dstep (d : dstate) (op : toperation dom) : dstate :=
  match op with
  | TIntervene n v =>
      mk_dstate (Main.cut_aug (ssval n) (d_graph d))
                (Main.do_graphfun (ssval n) (enc n v) (d_fun d))
                (d_pos d) (d_law d)
  | TRandomize n r =>
      mk_dstate (Main.wire_aug (ssval n) (ssval r) (d_graph d))
                (Main.randomize_graphfun (ssval n) (d_fun d))
                (d_pos d) (d_law d)
  | TMeasure m =>
      mk_dstate (d_graph d) (d_fun d) (d_pos d).+1
        (dmap (fun p : context dom * row =>
                 (p.1, wcell (d_pos d)
                         (Main.eval (Main.dag (d_graph d)) (d_fun d)
                                    (ssval m) (to_assign enc p.1))
                         p.2))
              (d_law d))
  end.

(* a whole program: the fold *)
Definition drun (d : dstate) (p : list (toperation dom)) : dstate :=
  foldl dstep d p.

(* the initial state of an experiment: noise drawn from P_U, empty row *)
Definition dinit (te : texperiment dom) : dstate :=
  mk_dstate (te_aug te) (elab enc dec (te_mech te)) 0
            (dmap (fun w : context dom => (w, row0)) PU).

(* THE DENOTATION: the law of the row a program produces *)
Definition denot (te : texperiment dom) : R.-fdist row :=
  dmap (fun p : context dom * row => p.2) (d_law (drun (dinit te) (te_ops te))).

(* --- the operational row ---------------------------------------------- *)

(* the row unit w produces when the program is run on it, operationally *)
Definition op_row (te : texperiment dom) (w : context dom) : row :=
  rowof (Main.log (Main.run_unit_total (to_assign enc w)
                     (Main.init_state (elab_exp enc dec te))
                     (Main.ops (elab_exp enc dec te)))).

(* --- adequacy I ------------------------------------------------------- *)

(* THE INVARIANT.  Started from a law of the form (w ↦ (w, rowof (L w)))_# P_U
   with every L w of the same length j, the fold stays of that form, and
   the log it tracks is the operational log of the same program:
       μ_q = (w ↦ (w, rowof (log (run_w q))))_# P_U
   No hypothesis on the graph or the program: both runners are total. *)
Lemma drun_law (q : list (toperation dom)) (ag : Main.aug_graph)
    (f : @graphfun nat) (j : nat) (L : context dom -> assignments nat) :
  (forall w, size (L w) = j) ->
  d_law (drun (mk_dstate ag f j (dmap (fun w => (w, rowof (L w))) PU)) q)
  = dmap (fun w => (w, rowof (Main.log
            (Main.run_unit_total (to_assign enc w)
               (Main.mk_unit_state ag f (L w)) (elab_ops enc q))))) PU.
Proof.
elim: q ag f j L => [|op q IH] ag f j L HL //=.
case: op => [n v|n r|m] /=.
- exact: IH.
- exact: IH.
- rewrite dmap_comp.
  have -> : (fun p : context dom * row =>
               (p.1, wcell j (Main.eval (Main.dag ag) f (ssval m)
                                        (to_assign enc p.1)) p.2))
            \o (fun w => (w, rowof (L w)))
          = (fun w => (w, rowof (List.app (L w) [:: (ssval m,
               Main.eval (Main.dag ag) f (ssval m) (to_assign enc w))])))
    by apply: boolp.funext => w /=; rewrite app_cat -(HL w) (wcell_rowof _ (ssval m)).
  apply: (IH ag f j.+1) => w.
  by rewrite app_cat size_cat HL addn1.
Qed.

(* ADEQUACY I.  The denotation of a program is the law of the row its
   operational run produces:
       ⟦p⟧ = (w ↦ row of run_w p)_# P_U
   for every typed experiment, with no hypothesis. *)
Theorem denot_adequacy (te : texperiment dom) :
  denot te = dmap (op_row te) PU.
Proof.
rewrite /denot /dinit.
rewrite -/row0 (_ : row0 = rowof [::]) //.
rewrite (@drun_law (te_ops te) (te_aug te) (elab enc dec (te_mech te)) 0
           (fun _ => [::])) // dmap_comp.
by apply: dmap_eq.
Qed.

(* --- adequacy II ------------------------------------------------------ *)

(* ADEQUACY II.  Run the program operationally on N units drawn i.i.d.
   from P_U; the empirical law of the rows they log converges to the
   denotation, at every row at once:
       ∃ N₀. ∀ N ≥ N₀.
         Pr( ∃ r. |emp(row₁, …, row_{N+1})(r) − ⟦p⟧(r)| ≥ ε )  ≤  #|rows| · δ
   For every typed experiment.  Call it with δ / #|rows| for a plain δ. *)
Theorem denot_converges (te : texperiment dom) (eps delta : R) :
  0 < eps -> 0 < delta ->
  exists N0 : nat, forall N : nat, (N0 <= N)%N ->
    Pr (fdist_sample P N.+1)
       (\bigcup_(r : row)
          [set s : sample dom N.+1 |
             eps <= `|emp_rV (\row_i op_row te (s ``_ i)) r - denot te r|])
    <= #|row|%:R * delta.
Proof.
move=> Heps Hdelta.
rewrite denot_adequacy.
exact: (@emp_obs_converges_all G dom R P row (op_row te) eps delta Heps Hdelta).
Qed.

(* --- randomized trials ------------------------------------------------ *)

(* THE DENOTATION OF "randomize a with r ; measure ms", pointwise.  Each
   unit's row is the table it would show under do(a := its allocated coin):
       ⟦rand a r ; meas ms⟧ = (w ↦ [ solve_do a (coin (w r)) w m | m ← ms ])_# P_U
   The row type is the measured list itself, so cell i is the i-th
   measured node.  The RCT shape "randomize a r ; measure a ; measure ms′"
   is the case ms = a :: ms′. *)
Theorem denot_rand (te : texperiment dom) (a r : Node G) :
  G_well_formed G = true -> contains_cycle G = false -> isolated r -> r != a ->
  te_ops te = @TRandomize G dom a r :: map (@TMeasure G dom) ms ->
  denot te
  = dmap (fun w : context dom =>
            [ffun i => solve_do enc dec (te_mech te) a
                         (coin enc dec (te_mech te) a r (w r)) w (tnth ms i)]
            : row) PU.
Proof.
move=> Hwf Hcyc Hiso Hra Hops.
rewrite denot_adequacy; apply: dmap_eq => w.
rewrite /op_row /elab_exp /= Hops /= /elab_ops elab_measures.
rewrite Correctness.run_measures_log /=.
apply/ffunP => i; rewrite !ffunE !size_map size_tuple ltn_ord.
rewrite (nth_map (0%N, 0%N)); last by rewrite !size_map size_tuple.
rewrite (nth_map (ssval (tnth ms i))); last by rewrite size_map size_tuple.
rewrite (nth_map (tnth ms i)); last by rewrite size_tuple.
rewrite -tnth_nth /=.
exact: (solve_rand_coin encK (te_mech te) w (tnth ms i) Hwf Hcyc Hiso Hra).
Qed.

(* THE THEORETICAL DISTRIBUTION OF A RANDOMIZED TRIAL.  Draw the arm from
   the allocation law Q_a, then the whole table from that arm's
   interventional law:
       ⟦rand a r ; meas ms⟧ = x ~ Q_a ; P(ms | do(a := x))
   With ms = a :: ms′ this is the RCT; its first cell is then the arm.
   The measured list may not read the coin node r. *)
Theorem denot_rand_mixture (te : texperiment dom) (a r : Node G) :
  G_well_formed G = true -> contains_cycle G = false -> isolated r -> r != a ->
  r \notin ms ->
  te_ops te = @TRandomize G dom a r :: map (@TMeasure G dom) ms ->
  denot te = dbind (fdist_alloc enc dec P (te_mech te) a r)
                   (fun x => fdist_do_rec enc dec P (te_mech te) x ms).
Proof.
move=> Hwf Hcyc Hiso Hra Hms Hops.
rewrite (denot_rand Hwf Hcyc Hiso Hra Hops).
set c := coin enc dec (te_mech te) a r.
set F := fun (x : dom a) (w : context dom) =>
           [ffun i => solve_do enc dec (te_mech te) a x w (tnth ms i)] : row.
have Hoff : forall (x : dom a) (w w' : context dom),
    (forall m : Node G, m != r -> w m = w' m) -> F x w = F x w'.
  move=> x w w' H; apply/ffunP => i; rewrite /F !ffunE.
  have Hnr : tnth ms i != r by apply/eqP => E; move: Hms; rewrite -E mem_tnth.
  exact: (@solve_do_off_iso G dom enc dec (te_mech te) a r (tnth ms i) x w w'
            Hwf Hcyc Hiso Hnr H).
have Hsplit := @split_coin G dom enc dec R P (te_mech te) a r row F Hoff.
have -> : dmap (fun w : context dom => F (c (w r)) w) PU
        = dmap (fun p : dom a * row => p.2)
               (dmap (fun w : context dom => (c (w r), F (c (w r)) w)) PU)
  by rewrite dmap_comp.
rewrite Hsplit dmap_dbind; apply: dbind_eq => x.
by rewrite dmap_pair_snd.
Qed.

End Denot.
