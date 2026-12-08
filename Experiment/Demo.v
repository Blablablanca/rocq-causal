(* =====================================================================
   Demo support
   ---------------------------------------------------------------------
   This file exists so an interface can DRIVE the real runner instead of
   reimplementing it.  Nothing here is used by any proof in the
   development; deleting it changes no theorem.

   Two things an interface cannot hand to Rocq directly:

   - a [graphfun], which is a FUNCTION [node -> nodefun nat].  So F
     arrives as a finite table and [graphfun_of_tables] builds the
     function from it.
   - a [unit_state], whose [cur_fun] field is again a function and so
     cannot be displayed.  So [snapshot] reports the SOLVED value of
     every node instead, which is what one actually wants to look at.

   Everything else -- [apply_op_total], [eval], [find_value] -- is the
   development's own code, called unchanged.
   ===================================================================== *)

From DAGs Require Import Basics Descendants CycleDetection TopologicalSort PathFinding.
From Stdlib Require Import Lia Bool.
From CausalDiagrams Require Import Assignments Interventions DSeparation.
From Semantics Require Import FunctionRepresentation FindValue EquateValues.
From Utils Require Import Lists Logic.
From Experiment Require Import Main BackdoorSet.
Import ListNotations.

(* =====================================================================
   F as data
   ===================================================================== *)

(* A node's mechanism as a finite table.  A row maps an (unobserved value,
   parent values) pair to a result; [nodefun nat] is exactly
   [nat * list nat -> nat], so a row is a point of that function's graph.
   Parent values are in [find_parents] order, the same order the solver
   passes them in.  First match wins; anything unmatched falls through to
   the default. *)
Definition frow : Type := (nat * list nat) * nat.

Record ftable : Type := mk_ftable {
  ft_rows : list frow;
  ft_dflt : nat;
}.

Fixpoint nat_list_eqb (a b : list nat) : bool :=
  match a, b with
  | [], []           => true
  | x :: a', y :: b' => andb (x =? y) (nat_list_eqb a' b')
  | _, _             => false
  end.

Fixpoint lookup_frow (rows : list frow) (key : nat * list nat) (d : nat) : nat :=
  match rows with
  | []           => d
  | (k, v) :: rs => if andb (fst k =? fst key) (nat_list_eqb (snd k) (snd key))
                    then v
                    else lookup_frow rs key d
  end.

Definition nodefun_of_table (t : ftable) : nodefun nat :=
  fun val => lookup_frow (ft_rows t) val (ft_dflt t).

(* Nodes with no table get [dflt].  Supplying [mk_ftable [] 0] as the
   default makes unspecified nodes constantly 0; supplying a table whose
   rows are empty but whose default differs lets the interface show what
   an unspecified mechanism does. *)
Definition graphfun_of_tables (ts : assignments ftable) (dflt : ftable)
    : @graphfun nat :=
  fun n => match get_assigned_value ts n with
           | Some t => nodefun_of_table t
           | None   => nodefun_of_table dflt
           end.

(* the mechanism that makes a node read its own unobserved value -- what an
   allocation node does with its coin.  Exposed so an interface can offer
   it as a preset. *)
Definition ftable_source : nodefun nat := f_unobs nat.

(* =====================================================================
   Observing a run
   ===================================================================== *)

(* [cur_fun] is a function and cannot be shown.  Its observable content is
   the value it gives every node, which is what [eval] computes -- against
   the state's OWN graph, which a surgery has already cut.  A cut deletes
   only edges, so the node set the snapshot ranges over never changes. *)
Definition snapshot (U : raw_context) (st : unit_state) : assignments nat :=
  map (fun n => (n, eval (dag (cur_graph st)) (cur_fun st) n U))
      (nodes_in_graph (dag (cur_graph st))).

Record step : Type := mk_step {
  sp_op     : option operation;   (* [None] marks the state before any op *)
  sp_dag    : graph;              (* the state's graph AFTER this op *)
  sp_log    : assignments nat;
  sp_values : assignments nat;
}.

(* [sp_dag] is what makes the merged state visible: a surgery rewrites the
   graph and the mechanism family together, so an interface that showed only
   the values would still be hiding half of what [apply_op_total] did.
   Labels are dropped here because [label_of] is a function and cannot be
   marshalled out; [cut_aug] preserves them anyway. *)

Fixpoint trace_from (U : raw_context) (st : unit_state)
    (p : operations) : list step :=
  match p with
  | []       => []
  | op :: p' =>
      let st' := apply_op_total U st op in
      mk_step (Some op) (dag (cur_graph st')) (log st') (snapshot U st')
        :: trace_from U st' p'
  end.

Definition trace (ag : aug_graph) (U : raw_context) (gf : @graphfun nat)
    (p : operations) : list step :=
  let st0 := mk_unit_state ag gf [] in
  mk_step None (dag ag) [] (snapshot U st0) :: trace_from U st0 p.

(* the log of the final step, which is the dataset row the protocol
   produces *)
Fixpoint last_log (d : assignments nat) (ss : list step) : assignments nat :=
  match ss with
  | []       => d
  | s :: ss' => last_log (sp_log s) ss'
  end.

(* the trace really is the run: what an interface displays at the end of a
   protocol is what [run_unit_total] computes, so the picture cannot drift
   from the development's own runner *)
Lemma trace_last_log : forall (p : operations)
    (U : raw_context) (st : unit_state),
  log (run_unit_total U st p) = last_log (log st) (trace_from U st p).
Proof.
  induction p as [| op p IH]; intros U st.
  - reflexivity.
  - simpl. apply IH.
Qed.

(* =====================================================================
   The checks an interface must display
   ===================================================================== *)

(* [eval] is only the solver's answer when the graph is well formed and
   acyclic ([Main.eval_find_value]); outside that the [0] default is
   reachable and the numbers mean nothing.  An interface that hides this
   would be lying, so these are exported alongside the trace. *)
Definition demo_wf (V : nodes) (E : edges) : bool := G_well_formed (V, E).
Definition demo_acyclic (V : nodes) (E : edges) : bool :=
  negb (contains_cycle (V, E)).
Definition demo_parents (V : nodes) (E : edges) (n : node) : nodes :=
  find_parents n (V, E).
Definition demo_topo (V : nodes) (E : edges) : option nodes :=
  topological_sort (V, E).

(* labels from two lists: allocation nodes (which hold a [Randomize]
   coin, D18) and unmeasurable nodes; everything else is unlabeled *)
Definition demo_label (unmeas alloc : nodes) (n : node) : node_label :=
  if existsb (fun m => m =? n) alloc then Allocation
  else if existsb (fun m => m =? n) unmeas then Unmeasurable
  else Unlabeled.

Definition demo_aug (V : nodes) (E : edges) (unmeas alloc : nodes) : aug_graph :=
  mk_aug_graph (V, E) (demo_label unmeas alloc).

(* the boolean form of [Main.wf_operation], so the interface can grey out an
   operation the development would reject.  Proved equivalent below rather
   than left as a lookalike. *)
Definition demo_op_runnable (V : nodes) (E : edges) (unmeas alloc : nodes)
    (op : operation) : bool :=
  let ag := demo_aug V E unmeas alloc in
  match op with
  | Intervene n _ => node_in_graph n (dag ag)
  | Randomize n r => node_in_graph n (dag ag) && node_in_graph r (dag ag)
                     && node_label_eqb (label_of ag r) Allocation
                     && negb (node_label_eqb (label_of ag n) Allocation)
  | Measure n     => node_in_graph n (dag ag)
                     && negb (node_label_eqb (label_of ag n) Unmeasurable)
                     && negb (node_label_eqb (label_of ag n) Allocation)
  end.

Lemma node_label_eqb_false : forall l1 l2,
  node_label_eqb l1 l2 = false <-> l1 <> l2.
Proof.
  intros l1 l2. split.
  - intros H E. subst l2. rewrite node_label_eqb_refl in H. discriminate H.
  - intros H. destruct (node_label_eqb l1 l2) eqn:E; [| reflexivity].
    apply node_label_eqb_eq in E. contradiction.
Qed.

Lemma demo_op_runnable_correct : forall (V : nodes) (E : edges)
    (unmeas alloc : nodes) (op : operation),
  demo_op_runnable V E unmeas alloc op = true
  <-> wf_operation (demo_aug V E unmeas alloc) op.
Proof.
  intros V E unmeas alloc op.
  unfold demo_op_runnable, wf_operation.
  destruct op as [n v | n r | n];
    rewrite ?andb_true_iff, ?negb_true_iff, ?node_label_eqb_eq, ?node_label_eqb_false;
    tauto.
Qed.

(* =====================================================================
   The back-door check, run against whatever graph the state now has
   ===================================================================== *)

(* [Main.syntactic_backdoor] is stated for ONE treatment.  Run it against the
   graph a protocol has arrived at and it answers "is the effect of t on r
   identified here", which is exactly what a surgery is supposed to buy. *)
Definition demo_backdoor (V : nodes) (E : edges) (t r : node) (Z : nodes)
    : bool :=
  syntactic_backdoor (V, E) t r Z.

(* There is no multi-treatment back-door criterion in the development, so a
   question about a VECTOR of treatments can only be answered here as the
   conjunction of the single-treatment checks.  That is a weaker and
   genuinely different statement: the joint criterion treats a path that
   leaves one treatment and enters another differently.  The name says which
   one this is. *)
Definition demo_backdoor_each (V : nodes) (E : edges) (Xs : nodes) (r : node)
    (Z : nodes) : bool :=
  forallb (fun t => demo_backdoor V E t r Z) Xs.

(* the real joint criterion, which deletes the arrows out of EVERY treatment
   before testing separation.  Strictly weaker than [demo_backdoor_each]:
   see [BackdoorSet.backdoor_set_not_each]. *)
Definition demo_backdoor_set (V : nodes) (E : edges) (Xs : nodes) (r : node)
    (Z : nodes) : bool :=
  syntactic_backdoor_set (V, E) Xs r Z.

(* the published criterion (Maathuis & Colombo 2015) *)
Definition demo_backdoor_gen (V : nodes) (E : edges) (Xs : nodes) (r : node)
    (Z : nodes) : bool :=
  syntactic_backdoor_gen (V, E) Xs [r] Z.

(* =====================================================================
   Entry point
   ===================================================================== *)

(* everything as plain data, so the extracted version is callable from an
   interface with no Rocq values in hand *)
(* [unmeas] is threaded in so the state carries the REAL labels, rather than
   a flat [Unlabeled] that would disagree with [demo_op_runnable]. *)
Definition run_demo (V : nodes) (E : edges) (tables : assignments ftable)
    (dflt : ftable) (U : raw_context) (unmeas alloc : nodes)
    (p : operations) : list step :=
  trace (demo_aug V E unmeas alloc) U (graphfun_of_tables tables dflt) p.
