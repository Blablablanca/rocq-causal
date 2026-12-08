From DAGs Require Import Basics Descendants CycleDetection.
From Stdlib Require Import Lia Bool List.
From CausalDiagrams Require Import Assignments Interventions DSeparation.
From Semantics Require Import FunctionRepresentation FindValue EquateValues SemanticSeparationDef SemanticDSepEquiv.
From Utils Require Import Lists EqType List_Relations Logic.
Import ListNotations.

(*
"
Universal Assumptions:
1. there's no measurement error
2. all exogenous variables are mutually independent
3. An experiment is measuring the treatment vector's effect on the reponse vector
4. Every node (including unmeasurable) has a declared finite domain;
    Unmeasurable restricts observation, not existence.
    - this means we only deal with finite probability. no measure theory.
5. dag's are finite
6. the sample is finite (the population is a distribution)
"
*)

(* ===================================================================== *)
(* Node labels                                                           *)
(* ===================================================================== *)

Inductive node_label : Type :=
  | Treatment
  | Response      (* sometimes a proxy *)
  | Unmeasurable  (* nodes that can't be measured *)
  | Allocation    (* not a variable of the world: holds the experimenter's
                     coin for a [Randomize] (D18); can't be measured *)
  | Unlabeled.    (* default label *)
(* the causal query in an experiment will be list Treatment -> list Response *)

Definition node_label_eqb (r1 r2 : node_label) : bool :=
  match r1, r2 with
  | Treatment,          Treatment          => true
  | Response,           Response           => true
  | Unmeasurable,       Unmeasurable       => true
  | Allocation,         Allocation         => true
  | Unlabeled,          Unlabeled          => true
  | _,                  _                  => false
  end.

Lemma node_label_eqb_refl : forall r, node_label_eqb r r = true.
Proof. intros []; reflexivity. Qed.

Lemma node_label_eqb_eq : forall r1 r2, node_label_eqb r1 r2 = true <-> r1 = r2.
Proof. intros [] []; simpl; split; intro H; try reflexivity; try discriminate; try congruence. Qed.

(* specify size of the node domain so that we can abstract it to be [n] *)
Definition node_card : Type := node -> nat.

(* The values of node n's domain, as a list: [0; ...; dom n - 1] *)
Definition node_dom (d : node_card) (n : node) : list nat := seq 0 (d n).

(* ===================================================================== *)
(* Augmented graph                                                       *)
(* ===================================================================== *)

(* The structural layer is value-free: it carries only the DAG and the labels
   needed to locate T / R / Unmeasurable.  Node domains ([node_card]) are
   value-space metadata and belong to the denotation -- [Prob.v] already takes
   [dom : node_card] as its own parameter -- so they are NOT a field here. *)
Record aug_graph : Type := mk_aug_graph {
  dag      : graph;
  label_of : node -> node_label;
}.

(* Example: x -> y and x <- z -> y, where x:Treatment, y:Response.
   Node ids: x = 1, y = 2, z = 3. z is an (unlabeled) confounder of x and y.
   Node 4 is an isolated allocation node: it holds the coin for
   randomizing x (D18), and touches no edge. *)
Definition G_3 : aug_graph :=
  mk_aug_graph
    ([1; 2; 3; 4], [(1, 2); (3, 1); (3, 2)])
    (fun n => match n with
              | 1 => Treatment
              | 2 => Response
              | 4 => Allocation
              | _ => Unlabeled
              end).

Definition nodes_with_label (ag : aug_graph) (r : node_label) : nodes :=
  filter (fun n => node_label_eqb (label_of ag n) r) (nodes_in_graph (dag ag)).

Definition treatment_nodes (ag : aug_graph) : nodes :=
  nodes_with_label ag Treatment.

Definition response_nodes (ag : aug_graph) : nodes :=
  nodes_with_label ag Response.

Definition is_unmeasurable (ag : aug_graph) (n : node) : bool :=
  node_label_eqb (label_of ag n) Unmeasurable.

Definition measurable_nodes (ag : aug_graph) : nodes :=
  filter (fun n => negb (is_unmeasurable ag n)) (nodes_in_graph (dag ag)).

(* a well-formed aug_graph is an acyclic, well-formed DAG with >=1 treatment and
   response node.  (The old "every node has a nonempty domain" clause moved out
   with [dom]: it is a value-space condition for the denotation layer.) *)
Definition wf_aug_graph (ag : aug_graph) : Prop :=
  G_well_formed (dag ag) = true /\
  contains_cycle (dag ag) = false /\
  treatment_nodes ag <> [] /\
  response_nodes ag <> [].

Example wf_G_3 : wf_aug_graph G_3.
Proof.
  repeat split; try reflexivity; try discriminate.
Qed.

Lemma wf_has_treatment : forall ag,
  wf_aug_graph ag ->
  exists t, In t (treatment_nodes ag).
Proof.
  intros ag [_ [_ [Hne _]]].
  destruct (treatment_nodes ag) as [| t rest] eqn:Heq.
  - contradiction.
  - exists t. left. reflexivity.
Qed.

Lemma wf_has_response : forall ag,
  wf_aug_graph ag ->
  exists r, In r (response_nodes ag).
Proof.
  intros ag [_ [_ [_ Hne]]].
  destruct (response_nodes ag) as [| r rest] eqn:Heq.
  - contradiction.
  - exists r. left. reflexivity.
Qed.

(* ===================================================================== *)
(* Operations and operationss                                               *)
(* ===================================================================== *)

(* Values are nat codes in 0 .. dom n - 1 (Universal Assumption 4); the range
   check [v < dom n] is a value-space condition and now lives with the
   denotation layer, not in the structural [wf_operation] below. *)
(* The three operations span what an experimenter can do to a causal model
   -- act on it and look at it:

     Intervene / Randomize   DOING     (surgery: n is cut from its parents)
     Measure                 SEEING    (record n's current value)

   A third mode, SELECTING (deciding which units are in the study: inclusion
   criteria, stratification, loss to follow-up), is deliberately absent for
   now.  It is conditioning rather than surgery, so it would be the only
   operation acting on the POPULATION rather than on a unit, and the only
   one that changes the distribution by renormalising.  See the deferred
   entry in RAE_plan.md for the design as far as it was worked out. *)
Inductive operation : Type :=
  | Intervene (n : node) (v : nat)   (* do(n=v): set n to a specific value *)
  | Randomize (n r : node)           (* RCT: n takes the coin held by allocation node r *)
  | Measure   (n : node).            (* record n's current value into the log *)


Definition operations : Type := list operation.

Definition wf_operation (ag : aug_graph) (op : operation) : Prop :=
  match op with
  | Intervene n v =>
      node_in_graph n (dag ag) = true
  | Randomize n r =>
      node_in_graph n (dag ag) = true /\ node_in_graph r (dag ag) = true
      /\ label_of ag r = Allocation /\ label_of ag n <> Allocation
  | Measure n =>
      node_in_graph n (dag ag) = true /\ label_of ag n <> Unmeasurable
      /\ label_of ag n <> Allocation
  end.

(* D18.  The coin for [Randomize n r] is the exogenous slot of an
   allocation node r.  [label n <> Allocation] forbids randomizing a coin,
   which is what keeps allocation nodes parentless along a run (so wiring
   r -> n can close no cycle); it also gives r <> n.  [Measure] may not
   read a coin: a "covariate" equal by construction to the treatment is a
   design error.  In the INITIAL graph an allocation node must touch no
   edge at all: [alloc_isolated] below. *)

Definition wf_operations (ag : aug_graph) (prog : operations) : Prop :=
  Forall (wf_operation ag) prog.

(* ===================================================================== *)
(* Graph- and function-surgery helpers                                   *)
(* ===================================================================== *)

Definition do_graphfun {X: Type} (a: node) (alpha: X) (g: graphfun): graphfun :=
  fun w => if (w =? a)
           then f_constant X alpha  (* ignore parents and unobs term *)
           else g w.

Definition semantic_do {X: Type} (a: node) (alpha: X)
  (G: graph) (g: graphfun) (u: node) (U: assignments X): option X :=
  find_value (do a G) (do_graphfun a alpha g) u U [].

(* ===================================================================== *)
(* Total node evaluation (M2)                                             *)
(* --------------------------------------------------------------------- *)
(* [find_value] is total under well-formedness -- dsep-core's              *)
(* [find_value_existence]: a well-formed acyclic graph with a COMPLETE     *)
(* exogenous assignment [U] assigns every in-graph node a value.  [eval]   *)
(* packages that as an OPTION-FREE evaluator.  The [0] default is provably *)
(* dead code under wf (see [eval_find_value]) -- it is NOT a clamp; it     *)
(* only names the value [find_value] already computes.  This is the total  *)
(* "solve" the distribution semantics (M4) wraps in [fdistmap], so the     *)
(* outcome law ranges over worlds, not option-worlds. *)
Definition eval (G : graph) (g : @graphfun nat) (u : node) (U : assignments nat) : nat :=
  match find_value G g u U [] with
  | Some v => v
  | None   => 0
  end.

Lemma eval_find_value :
  forall (G : graph) (g : @graphfun nat) (u : node) (U : assignments nat),
  G_well_formed G = true ->
  contains_cycle G = false ->
  is_assignment_for U (nodes_in_graph G) = true ->
  node_in_graph u G = true ->
  find_value G g u U [] = Some (eval G g u U).
Proof.
  intros G g u U Hwf Hcyc HU Hu.
  destruct (find_value_existence nat G g U [] u
              (conj Hwf Hcyc) (conj HU Hu)) as [v Hv].
  unfold eval. rewrite Hv. reflexivity.
Qed.

Definition remove_incoming (n : node) (G : graph) : graph :=
  (fst G, remove_edges_into n (snd G)).

(* dag and nodefun are compatible iff |domain of nodefun n| <= |pa(n)| for all n in G *)
Definition dag_fun_compatible (G : graph) (g : @graphfun nat) : Prop :=
  forall (n : node) (u : nat) (pa1 pa2 : list nat),
    node_in_graph n G = true ->
    (forall i, i < length (find_parents n G) -> nth_error pa1 i = nth_error pa2 i) ->
    g n (u, pa1) = g n (u, pa2).

Definition remove_edges_out_of (n : node) (E : edges) : edges :=
  filter (fun edg => negb (fst edg =? n)) E.

Definition remove_outgoing (n : node) (G : graph) : graph :=
  (fst G, remove_edges_out_of n (snd G)).

Definition no_descendant_of_b (T : node) (G : graph) (Z : nodes) : bool :=
  forallb (fun z => negb (member z (find_descendants T G))) Z.

(* ---- Edge removal (remove_outgoing) preserves well-formedness/acyclicity ---- *)

Lemma remove_outgoing_pair : forall (T : node) (V : nodes) (E : edges),
  remove_outgoing T (V, E) = (V, filter (fun edg => negb (fst edg =? T)) E).
Proof. reflexivity. Qed.

Lemma G_well_formed_filter_edges : forall (V : nodes) (E : edges) (P : edge -> bool),
  G_well_formed (V, E) = true -> G_well_formed (V, filter P E) = true.
Proof.
  intros V E P H.
  cbn [G_well_formed] in *.
  apply split_and_true in H. destruct H as [HAB HC].
  apply split_and_true in HAB. destruct HAB as [HA HB].
  apply split_and_true. split. apply split_and_true. split.
  - apply forallb_forall. intros e He.
    apply filter_In in He. destruct He as [HeE _].
    rewrite forallb_forall in HA. apply HA. exact HeE.
  - exact HB.
  - apply forallb_forall. intros e He.
    apply filter_In in He as He'. destruct He' as [HeE HPe].
    rewrite <- (count_edge_filter E e P HPe).
    rewrite forallb_forall in HC. apply HC. exact HeE.
Qed.

Lemma G_well_formed_remove_outgoing : forall (T : node) (G : graph),
  G_well_formed G = true -> G_well_formed (remove_outgoing T G) = true.
Proof.
  intros T [V E] H. rewrite remove_outgoing_pair.
  apply G_well_formed_filter_edges. exact H.
Qed.

Lemma is_edge_remove_outgoing : forall (T : node) (G : graph) (e : edge),
  is_edge e (remove_outgoing T G) = true -> is_edge e G = true.
Proof.
  intros T [V E] [u v] H.
  rewrite remove_outgoing_pair in H. cbn [is_edge] in H |- *.
  apply split_and_true in H. destruct H as [Huv Hme].
  rewrite Huv. simpl.
  apply member_edge_In_equiv. apply member_edge_In_equiv in Hme.
  apply filter_In in Hme. destruct Hme as [Hme _]. exact Hme.
Qed.

Lemma dir_path_helper_remove_outgoing : forall (L : nodes) (T : node) (G : graph),
  is_dir_path_in_graph_helper L (remove_outgoing T G) = true ->
  is_dir_path_in_graph_helper L G = true.
Proof.
  intros L T G. induction L as [| h t IH].
  - intros _. reflexivity.
  - destruct t as [| h' t'].
    + intros _. reflexivity.
    + intros H. simpl in H. apply split_and_true in H. destruct H as [He Hrest].
      simpl. apply split_and_true. split.
      * apply is_edge_remove_outgoing with (T := T). exact He.
      * apply IH. exact Hrest.
Qed.

Lemma is_directed_path_remove_outgoing : forall (p : path) (T : node) (G : graph),
  is_directed_path_in_graph p (remove_outgoing T G) = true ->
  is_directed_path_in_graph p G = true.
Proof.
  intros [[u v] l] T G H.
  unfold is_directed_path_in_graph in *.
  apply dir_path_helper_remove_outgoing with (T := T). exact H.
Qed.

Lemma contains_cycle_remove_outgoing : forall (T : node) (G : graph),
  G_well_formed G = true -> contains_cycle G = false ->
  contains_cycle (remove_outgoing T G) = false.
Proof.
  intros T G Hwf Hcyc.
  apply contains_cycle_false_complete.
  - apply G_well_formed_remove_outgoing. exact Hwf.
  - intros p Hp.
    apply (contains_cycle_false_correct G p Hwf Hcyc).
    apply is_directed_path_remove_outgoing with (T := T). exact Hp.
Qed.

(* 3 node example
     - g(z) = U_z
     - g(x) = if z = 1 then 0 else 1
     - g(y) = x + z *)
Definition g_3 : @graphfun nat :=
  fun n =>
    match n with
    | 1 => fun val => if nth_default (fst val) (snd val) 0 =? 1 then 0 else 1
    (* val is (unobs, list parents) *)
    | 2 => fun val => nth_default (fst val) (snd val) 0
                    + nth_default (fst val) (snd val) 1
    | 3 => f_unobs nat
    | _ => f_unobs nat
    end.

Lemma nth_default_agree : forall (l1 l2 : list nat) (i d : nat),
  nth_error l1 i = nth_error l2 i -> nth_default d l1 i = nth_default d l2 i.
Proof. intros l1 l2 i d H. unfold nth_default. rewrite H. reflexivity. Qed.

Example g_3_compatible : dag_fun_compatible (dag G_3) g_3.
Proof.
  unfold dag_fun_compatible.
  intros n u pa1 pa2 Hin Hagree.
  destruct n as [| [| [| [| n']]]]; simpl in Hin; try discriminate; simpl in Hagree.
  - assert (H0 : nth_default u pa1 0 = nth_default u pa2 0)
      by (apply nth_default_agree, Hagree; lia).
    change (g_3 1 (u, pa1)) with (if nth_default u pa1 0 =? 1 then 0 else 1).
    change (g_3 1 (u, pa2)) with (if nth_default u pa2 0 =? 1 then 0 else 1).
    rewrite H0. reflexivity.
  - change (g_3 2 (u, pa1)) with (nth_default u pa1 0 + nth_default u pa1 1).
    change (g_3 2 (u, pa2)) with (nth_default u pa2 0 + nth_default u pa2 1).
    f_equal; apply nth_default_agree, Hagree; lia.
  - reflexivity.
  - reflexivity.
Qed.

(* ===================================================================== *)
(* Causal model record                                                   *)
(* ===================================================================== *)

(* A causal model is <G, F>: the aug_graph is the syntax, the graphfun is the semantics (how).
  Both the abstract program and the experiment program take a [model] as input. *)
Record model : Type := mk_model {
  structure : aug_graph;
  mech      : @graphfun nat;
}.

Definition wf_model (M : model) : Prop :=
  wf_aug_graph (structure M) /\
  dag_fun_compatible (dag (structure M)) (mech M).

Example M_3 : model := mk_model G_3 g_3.

Example wf_M_3 : wf_model M_3.
Proof. split. exact wf_G_3. exact g_3_compatible. Qed.

(* ===================================================================== *)
(* Experiment record                                                     *)
(* ===================================================================== *)

(* VOCABULARY.  A CONTEXT is one experimental unit: a concrete instantiation
   of all "unobservables" (the exogenous draw).  The name [world] is
   reserved for the ENDOGENOUS outcome (solved node values).

   [raw_context] is the nat-CODED form of a context -- the runtime
   representation [find_value] consumes in its [U] slot.  The typed form
   lives in [Prob.v] as [context], bridged by [Prob.to_assign].  This file
   has no finType machinery, so it can only speak the raw form; the two
   names are kept distinct so "context" denotes exactly one thing across
   the development. *)
Definition raw_context : Type := assignments nat.

(* An EXPERIMENT is a protocol, not a protocol-plus-population: the units
   it runs on are an argument to the runner ([run_all]), not a field.
   A fixed [sample] field would conflate the protocol with the population
   it happens to be run on, and would make the same protocol over a
   different cohort a different [experiment]. *)
Record experiment : Type := mk_experiment {
  init_graph : aug_graph;
  init_fun   : @graphfun nat;
  ops        : operations;
}.

(* D18: in the initial graph an allocation node touches no edge.  No
   parents keeps the run acyclic (see [alloc_parentless] below); no children
   is what makes the coin independent of everything measured. *)
Definition alloc_isolated (ag : aug_graph) : Prop :=
  forall r u v, label_of ag r = Allocation ->
    In (u, v) (snd (dag ag)) -> u <> r /\ v <> r.

Definition experiment_wf (e : experiment) : Prop :=
  wf_aug_graph (init_graph e) /\
  alloc_isolated (init_graph e) /\
  wf_operations (init_graph e) (ops e) /\
  dag_fun_compatible (dag (init_graph e)) (init_fun e).

(* ===================================================================== *)
(* Concrete (per-unit) semantics                                         *)
(* ===================================================================== *)

Record unit_state : Type := mk_unit_state {
  cur_graph : aug_graph;
  cur_fun   : @graphfun nat;
  log       : assignments nat;
}.

(* "G and F always align" is an invariant of ONE state, not an agreement
   between two layers: the mechanism family reads only the parents the
   state's own graph declares. *)
Definition unit_state_wf (st : unit_state) : Prop :=
  dag_fun_compatible (dag (cur_graph st)) (cur_fun st).

(* the structural half of a surgery: cut the target loose from its parents.
   Labels are untouched, and [remove_incoming] only deletes EDGES, so the
   node set never changes (D1) -- which is what keeps the typed layer's
   [Node G] stable across a run. *)
Definition cut_aug (n : node) (ag : aug_graph) : aug_graph :=
  mk_aug_graph (remove_incoming n (dag ag)) (label_of ag).

(* D18: [Randomize n r] cuts n loose and then wires ONE arrow back, r -> n,
   so afterwards n's parent list is exactly [r].  Adding an edge moves no
   node (D1). *)
Definition add_edge (u v : node) (G : graph) : graph :=
  (fst G, (u, v) :: snd G).

Definition wire_aug (n r : node) (ag : aug_graph) : aug_graph :=
  mk_aug_graph (add_edge r n (remove_incoming n (dag ag))) (label_of ag).

(* along a run, an allocation node never gains a parent *)
Definition alloc_parentless (ag : aug_graph) : Prop :=
  forall r u, label_of ag r = Allocation -> ~ In (u, r) (snd (dag ag)).

(* the measured footprint is just the log's keys -- no separate field, and
   no simulation lemma to maintain *)
Definition measured (st : unit_state) : nodes := map fst (log st).

(* "take the value of your (first) parent": after the wiring, n's only
   parent is its allocation node, so n takes the coin.  The mechanism is the
   SAME for every unit -- the coin arrives through the edge, not baked in as
   a constant (D18). *)
Definition f_parent : nodefun nat := fun val => nth_default (fst val) (snd val) 0.

Definition randomize_graphfun (n : node) (g : @graphfun nat) : @graphfun nat :=
  fun w => if w =? n then f_parent else g w.

(* ONE semantics.  Each surgery rewrites the graph and the mechanism family
   TOGETHER: [Intervene] cuts n loose from its parents and makes f_n a
   constant; [Randomize n r] cuts n loose, wires r -> n, and makes f_n read
   that one parent.  [Measure] changes neither, yet is the only op that
   produces data and the only one that READS the model -- so it is the only
   one that can tell two orderings apart. *)
Definition apply_op (U : raw_context) (st : unit_state) (op : operation)
    : option unit_state :=
  match op with
  | Intervene n v =>
      Some (mk_unit_state (cut_aug n (cur_graph st))
                          (do_graphfun n v (cur_fun st)) (log st))
  | Randomize n r =>
      Some (mk_unit_state (wire_aug n r (cur_graph st))
                          (randomize_graphfun n (cur_fun st)) (log st))
  | Measure n =>
      match find_value (dag (cur_graph st)) (cur_fun st) n U [] with
      | Some v => Some (mk_unit_state (cur_graph st) (cur_fun st)
                                      (log st ++ [(n, v)]))
      | None   => None
      end
  end.

(* ---- Helper lemmas: how find_parents/node_in_graph interact with surgery ---- *)

Lemma find_parents_from_edges_remove_neq : forall (n w : node) (E : edges),
  w <> n ->
  find_parents_from_edges w (remove_edges_into n E) = find_parents_from_edges w E.
Proof.
  intros n w E Hneq.
  induction E as [| [u v] t IH].
  - reflexivity.
  - simpl. destruct (v =? n) eqn:Hvn.
    + simpl. assert (Hvw: (v =? w) = false).
      { apply Nat.eqb_eq in Hvn. subst v. apply Nat.eqb_neq. auto. }
      rewrite Hvw. apply IH.
    + simpl. destruct (v =? w) eqn:Hvw.
      * f_equal. apply IH.
      * apply IH.
Qed.

Lemma find_parents_from_edges_remove_self : forall (n : node) (E : edges),
  find_parents_from_edges n (remove_edges_into n E) = [].
Proof.
  intros n E.
  induction E as [| [u v] t IH].
  - reflexivity.
  - simpl. destruct (v =? n) eqn:Hvn.
    + apply IH.
    + simpl. rewrite Hvn. apply IH.
Qed.

Lemma find_parents_remove_incoming_neq : forall (n w : node) (G : graph),
  w <> n ->
  find_parents w (remove_incoming n G) = find_parents w G.
Proof.
  intros n w [V E] Hneq. unfold remove_incoming, find_parents. simpl.
  apply find_parents_from_edges_remove_neq. exact Hneq.
Qed.

Lemma find_parents_remove_incoming_self : forall (n : node) (G : graph),
  find_parents n (remove_incoming n G) = [].
Proof.
  intros n [V E]. unfold remove_incoming, find_parents. simpl.
  apply find_parents_from_edges_remove_self.
Qed.

Lemma node_in_graph_remove_incoming : forall (n w : node) (G : graph),
  node_in_graph w (remove_incoming n G) = node_in_graph w G.
Proof.
  intros n w [V E]. reflexivity.
Qed.

Lemma nodes_in_graph_remove_incoming : forall (n : node) (G : graph),
  nodes_in_graph (remove_incoming n G) = nodes_in_graph G.
Proof. intros n [V E]. reflexivity. Qed.

Lemma nodes_in_graph_cut_aug : forall (n : node) (ag : aug_graph),
  nodes_in_graph (dag (cut_aug n ag)) = nodes_in_graph (dag ag).
Proof. intros n ag. apply nodes_in_graph_remove_incoming. Qed.

(* a cut moves no node and no label, so an operation that was well-formed
   stays well-formed: this is what lets the hypotheses of the one-step
   correctness lemma travel along a whole run *)
Lemma wf_operation_same_nodes : forall (ag ag' : aug_graph) (op : operation),
  (forall w, node_in_graph w (dag ag') = node_in_graph w (dag ag)) ->
  label_of ag' = label_of ag ->
  wf_operation ag op -> wf_operation ag' op.
Proof.
  intros ag ag' op Hn Hl Hop.
  destruct op as [m v | m r | m]; unfold wf_operation in *; rewrite ?Hn, ?Hl; exact Hop.
Qed.

Lemma wf_operation_cut_aug : forall (ag : aug_graph) (n : node) (op : operation),
  wf_operation ag op -> wf_operation (cut_aug n ag) op.
Proof.
  intros ag n op. apply wf_operation_same_nodes; [| reflexivity].
  intro w. apply node_in_graph_remove_incoming.
Qed.

Lemma node_in_graph_wire_aug : forall (n r w : node) (ag : aug_graph),
  node_in_graph w (dag (wire_aug n r ag)) = node_in_graph w (dag ag).
Proof. intros n r w ag. unfold wire_aug. cbn [dag]. destruct (dag ag) as [V E]. reflexivity. Qed.

Lemma nodes_in_graph_wire_aug : forall (n r : node) (ag : aug_graph),
  nodes_in_graph (dag (wire_aug n r ag)) = nodes_in_graph (dag ag).
Proof. intros n r ag. unfold wire_aug. cbn [dag]. destruct (dag ag) as [V E]. reflexivity. Qed.

Lemma wf_operation_wire_aug : forall (ag : aug_graph) (n r : node) (op : operation),
  wf_operation ag op -> wf_operation (wire_aug n r ag) op.
Proof.
  intros ag n r op. apply wf_operation_same_nodes; [| reflexivity].
  intro w. apply node_in_graph_wire_aug.
Qed.

(* after the wiring, n's parent list is exactly [r]; every other node keeps
   the parents it had *)
Lemma find_parents_wire_self : forall (n r : node) (G : graph),
  find_parents n (add_edge r n (remove_incoming n G)) = [r].
Proof.
  intros n r [V E]. unfold add_edge, remove_incoming, find_parents. cbn [fst snd].
  cbn [find_parents_from_edges]. rewrite Nat.eqb_refl.
  f_equal. apply find_parents_from_edges_remove_self.
Qed.

Lemma find_parents_wire_neq : forall (n r w : node) (G : graph),
  w <> n ->
  find_parents w (add_edge r n (remove_incoming n G)) = find_parents w G.
Proof.
  intros n r w [V E] Hwn. unfold add_edge, remove_incoming, find_parents. cbn [fst snd].
  cbn [find_parents_from_edges].
  assert (Hnw : (n =? w) = false) by (apply Nat.eqb_neq; intro H; apply Hwn; symmetry; exact H).
  rewrite Hnw. apply find_parents_from_edges_remove_neq. exact Hwn.
Qed.

Lemma apply_op_preserves_wf : forall (U : raw_context) (st st' : unit_state) (op : operation),
  unit_state_wf st ->
  apply_op U st op = Some st' ->
  unit_state_wf st'.
Proof.
  intros U st st' op Hwf Hop.
  destruct op as [n v | n r | n]; simpl in Hop.
  - (* Intervene n v: the cut deletes exactly the edges the new mechanism
       stops reading, so compatibility survives *)
    inversion Hop; subst; clear Hop.
    unfold unit_state_wf, dag_fun_compatible, cut_aug in *.
    cbn [cur_graph cur_fun log dag label_of] in *.
    intros w u pa1 pa2 Hin Hagree.
    unfold do_graphfun.
    destruct (w =? n) eqn:Hwn.
    + reflexivity.
    + apply Nat.eqb_neq in Hwn.
      rewrite node_in_graph_remove_incoming in Hin.
      rewrite (find_parents_remove_incoming_neq n w (dag (cur_graph st)) Hwn) in Hagree.
      apply Hwf; assumption.
  - (* Randomize n r: n's one parent is r, and [f_parent] reads position 0 *)
    inversion Hop; subst; clear Hop.
    unfold unit_state_wf, dag_fun_compatible in *.
    cbn [cur_graph cur_fun log] in *.
    intros w u pa1 pa2 Hin Hagree.
    rewrite node_in_graph_wire_aug in Hin.
    unfold wire_aug in Hagree. cbn [dag] in Hagree.
    unfold randomize_graphfun.
    destruct (w =? n) eqn:Hwn.
    + apply Nat.eqb_eq in Hwn. subst w.
      rewrite find_parents_wire_self in Hagree.
      unfold f_parent. cbn [fst snd].
      apply nth_default_agree. apply Hagree. simpl. lia.
    + apply Nat.eqb_neq in Hwn.
      rewrite (find_parents_wire_neq n r w (dag (cur_graph st)) Hwn) in Hagree.
      apply Hwf; assumption.
  - (* Measure n: changes neither component *)
    destruct (find_value (dag (cur_graph st)) (cur_fun st) n U []) eqn:Hfv.
    + inversion Hop; subst; clear Hop.
      unfold unit_state_wf in *. simpl. apply Hwf.
    + discriminate Hop.
Qed.

Fixpoint run_unit (U : raw_context) (st : unit_state) (p : operations)
    : option unit_state :=
  match p with
  | []       => Some st
  | op :: p' =>
      match apply_op U st op with
      | Some st' => run_unit U st' p'
      | None     => None
      end
  end.

Lemma run_unit_preserves_wf : forall (U : raw_context) (p : operations) (st st' : unit_state),
  unit_state_wf st ->
  run_unit U st p = Some st' ->
  unit_state_wf st'.
Proof.
  intros U p.
  induction p as [| op p' IH]; intros st st' Hwf Hrun.
  - simpl in Hrun. inversion Hrun; subst. exact Hwf.
  - simpl in Hrun. destruct (apply_op U st op) as [st_mid|] eqn:Hop.
    + apply (IH st_mid st').
      * exact (apply_op_preserves_wf U st st_mid op Hwf Hop).
      * exact Hrun.
    + discriminate Hrun.
Qed.

Lemma run_unit_app : forall (U : raw_context) (p1 p2 : operations) (st st' : unit_state),
  run_unit U st (p1 ++ p2) = Some st' <->
  exists st_mid, run_unit U st p1 = Some st_mid /\ run_unit U st_mid p2 = Some st'.
Proof.
  intros U p1.
  induction p1 as [| op p1' IH]; intros p2 st st'.
  - simpl. split.
    + intros H. exists st. split; [reflexivity | exact H].
    + intros [st_mid [Heq H]]. inversion Heq; subst. exact H.
  - simpl. destruct (apply_op U st op) as [st1|] eqn:Hop.
    + apply IH.
    + split.
      * discriminate.
      * intros [st_mid [H1 _]]. discriminate H1.
Qed.

Lemma measure_total : forall (U : raw_context) (p : operations) (st st' : unit_state),
  run_unit U st p = Some st' ->
  length (log st') =
    length (log st) +
    length (filter (fun op => match op with Measure _ => true | _ => false end) p).
Proof.
  intros U p.
  induction p as [| op p' IH]; intros st st' Hrun.
  - simpl in Hrun. inversion Hrun; subst. simpl. lia.
  - simpl in Hrun.
    destruct (apply_op U st op) as [st1|] eqn:Hop; [| discriminate Hrun].
    specialize (IH st1 st' Hrun).
    destruct op as [n v | n r | n]; simpl in Hop.
    + inversion Hop; subst. simpl in IH. simpl. lia.
    + inversion Hop; subst. simpl in IH. simpl. lia.
    + destruct (find_value (dag (cur_graph st)) (cur_fun st) n U []) as [v|] eqn:Hfv;
        [| discriminate Hop].
      inversion Hop; subst. simpl in IH.
      rewrite length_app in IH. simpl in IH.
      simpl. lia.
Qed.

Fixpoint run_all (e : experiment) (us : list raw_context)
    : option (list (assignments nat)) :=
  match us with
  | [] => Some []
  | U :: rest =>
      let init_st := mk_unit_state (init_graph e) (init_fun e) [] in
      match run_unit U init_st (ops e) with
      | None     => None
      | Some st' =>
          match run_all e rest with
          | None      => None
          | Some logs => Some (log st' :: logs)
          end
      end
  end.

(* the units are supplied here, not stored in [e]: an experiment is a
   protocol, and which units it is run on is a separate question *)
Definition concrete_logs (e : experiment) (us : list raw_context)
    : option (list (assignments nat)) :=
  run_all e us.

(* ===================================================================== *)
(* Total per-unit semantics, and selection                               *)
(* --------------------------------------------------------------------- *)
(* [apply_op]/[run_unit] above are partial because [Measure] can hit a     *)
(* failed solve.  [eval] already shows that default is dead under          *)
(* well-formedness (M2), so the total versions below just use it, and      *)
(* [run_unit_total_correct] proves the two agree -- which frees the        *)
(* [option] to carry the one thing that is genuinely partial about running *)
(* a unit.  Nothing in the current operation set is genuinely partial, so  *)
(* the total version is the one the distribution layer will use.           *)
(* ===================================================================== *)

Definition apply_op_total (U : raw_context) (st : unit_state)
    (op : operation) : unit_state :=
  match op with
  | Intervene n v => mk_unit_state (cut_aug n (cur_graph st))
                                   (do_graphfun n v (cur_fun st)) (log st)
  | Randomize n r => mk_unit_state (wire_aug n r (cur_graph st))
                                   (randomize_graphfun n (cur_fun st)) (log st)
  | Measure n     => mk_unit_state (cur_graph st) (cur_fun st)
                                   (log st ++ [(n, eval (dag (cur_graph st))
                                                        (cur_fun st) n U)])
  end.

Fixpoint run_unit_total (U : raw_context) (st : unit_state)
    (p : operations) : unit_state :=
  match p with
  | []       => st
  | op :: p' => run_unit_total U (apply_op_total U st op) p'
  end.

Lemma apply_op_total_correct : forall (U : raw_context)
    (st : unit_state) (op : operation),
  G_well_formed (dag (cur_graph st)) = true ->
  contains_cycle (dag (cur_graph st)) = false ->
  is_assignment_for U (nodes_in_graph (dag (cur_graph st))) = true ->
  wf_operation (cur_graph st) op ->
  apply_op U st op = Some (apply_op_total U st op).
Proof.
  intros U st op Hwf Hcyc HU Hop.
  destruct op as [n v | n r | n]; simpl; try reflexivity.
  (* Measure: the solve is defined, so the [eval] default is not taken *)
  destruct Hop as [Hin _].
  rewrite (eval_find_value (dag (cur_graph st)) (cur_fun st) n U Hwf Hcyc HU Hin).
  reflexivity.
Qed.

(* The whole-run version of the lemma above is [Correctness.run_unit_total_correct]:
   it needs [G_well_formed] and [contains_cycle] to SURVIVE each cut, and those
   two facts are proved there. *)

(* ===================================================================== *)
(* The post-experiment graph, as a projection of the one semantics       *)
(* ===================================================================== *)

Definition init_state (e : experiment) : unit_state :=
  mk_unit_state (init_graph e) (init_fun e) [].

(* The graph a protocol leaves behind.  No second traversal of the operation
   list: this is the graph component of the SAME run, and [Measure] is the
   only op that reads [U], so the component does not depend on which unit the
   protocol was run on -- [cur_graph_run_unit_total_U] below.  The [[]] is
   therefore an arbitrary choice, not a claim about an empty unit. *)
Definition post_experiment_dag (e : experiment) : graph :=
  dag (cur_graph (run_unit_total [] (init_state e) (ops e))).

(* The structural component of a run depends only on the structural component
   of where it started: not on the mechanisms, and not on the unit.  This is
   the commuting square of RAE_plan.md section 3 -- now a projection lemma
   about ONE semantics rather than a soundness theorem between two. *)
Lemma cur_graph_run_unit_total : forall (p : operations) (U U' : raw_context)
    (st st' : unit_state),
  cur_graph st = cur_graph st' ->
  cur_graph (run_unit_total U st p) = cur_graph (run_unit_total U' st' p).
Proof.
  induction p as [| op p' IH]; intros U U' st st' Heq.
  - exact Heq.
  - simpl. apply IH. destruct op as [n v | n r | n]; simpl.
    + rewrite Heq. reflexivity.
    + rewrite Heq. reflexivity.
    + exact Heq.
Qed.

Corollary cur_graph_run_unit_total_U : forall (p : operations) (U U' : raw_context)
    (st : unit_state),
  cur_graph (run_unit_total U st p) = cur_graph (run_unit_total U' st p).
Proof.
  intros p U U' st. apply cur_graph_run_unit_total. reflexivity.
Qed.

(* The same for the MECHANISM component: the mechanisms a run leaves behind
   depend only on the structural state it started from, never on the unit.
   With [cur_graph_run_unit_total] this says the whole structural part
   (G, F) of a run is shared by every unit -- so a semantics on laws can
   carry it as plain data next to the law, and only [Measure] touches the
   law. *)
Lemma cur_fun_run_unit_total : forall (p : operations) (U U' : raw_context)
    (st st' : unit_state),
  cur_graph st = cur_graph st' ->
  cur_fun st = cur_fun st' ->
  cur_fun (run_unit_total U st p) = cur_fun (run_unit_total U' st' p).
Proof.
  induction p as [| op p' IH]; intros U U' st st' Hg Hf.
  - exact Hf.
  - simpl. apply IH; destruct op as [n v | n r | n]; simpl;
      try rewrite Hg; try rewrite Hf; reflexivity.
Qed.

Corollary cur_fun_run_unit_total_U : forall (p : operations) (U U' : raw_context)
    (st : unit_state),
  cur_fun (run_unit_total U st p) = cur_fun (run_unit_total U' st p).
Proof.
  intros p U U' st. apply cur_fun_run_unit_total; reflexivity.
Qed.

(* ===================================================================== *)
(* Backdoor criterion — syntactic and semantic                           *)
(* ===================================================================== *)

Definition dedup (Z : nodes) : nodes := nodup Nat.eq_dec Z.

Lemma In_dedup : forall (x : node) (Z : nodes), In x (dedup Z) <-> In x Z.
Proof. intros x Z. unfold dedup. apply nodup_In. Qed.

Lemma member_dedup : forall (x : node) (Z : nodes), member x (dedup Z) = member x Z.
Proof.
  intros x Z. destruct (member x Z) eqn:HZ.
  - apply member_In_equiv in HZ. apply member_In_equiv. apply In_dedup. exact HZ.
  - apply member_In_equiv_F in HZ. apply member_In_equiv_F. rewrite In_dedup. exact HZ.
Qed.

Lemma subset_dedup : forall (Z L : nodes), subset Z L = true -> subset (dedup Z) L = true.
Proof.
  intros Z L H. unfold subset in *. apply forallb_forall. intros x Hx.
  rewrite In_dedup in Hx. rewrite forallb_forall in H. apply H. exact Hx.
Qed.

Lemma NoDup_each_node_appears_once : forall (l : nodes),
  NoDup l -> each_node_appears_once l.
Proof.
  intros l. induction l as [| h t IH]; intros Hnd.
  - intros u Hin. inversion Hin.
  - apply NoDup_cons_iff in Hnd. destruct Hnd as [Hnh Hndt].
    intros u Hin. simpl in Hin. simpl. destruct (h =? u) eqn:Hhu.
    + apply Nat.eqb_eq in Hhu. subst h.
      rewrite (not_member_count_0 t u (proj2 (member_In_equiv_F t u) Hnh)).
      reflexivity.
    + apply Nat.eqb_neq in Hhu. destruct Hin as [Heq | Hin'].
      * exfalso. apply Hhu. exact Heq.
      * specialize (IH Hndt). apply IH. exact Hin'.
Qed.

Lemma each_node_appears_once_dedup : forall (Z : nodes),
  each_node_appears_once (dedup Z).
Proof.
  intros Z. apply NoDup_each_node_appears_once. unfold dedup. apply NoDup_nodup.
Qed.

Definition syntactic_backdoor (G : graph) (T R : node) (Z : nodes) : bool :=
  no_descendant_of_b T G (dedup Z)
  && d_separated_bool T R (remove_outgoing T G) (dedup Z).

Definition semantic_backdoor (X : Type) `{EqType X}
    (G : graph) (T R : node) (Z : nodes) : Prop :=
  no_descendant_of_b T G (dedup Z) = true /\
  semantically_separated X (remove_outgoing T G) T R (dedup Z).

(* [each_node_appears_once] is discharged internally now, because both
   predicates condition on [dedup Z], which is duplicate-free by construction. *)
Theorem backdoor_correspondence {X : Type} `{EqType X} :
  forall (G : graph) (T R : node) (Z : nodes),
    node_in_graph R G = true -> T <> R ->
    generic_graph_and_type_properties_hold X G ->
    subset Z (nodes_in_graph G) = true ->
    member T Z = false -> member R Z = false ->
    syntactic_backdoor G T R Z = true <-> semantic_backdoor X G T R Z.
Proof.
  intros G T R Z HRin HTR Hgen HZsub HTZ HRZ.
  destruct Hgen as [Hxy [Hwf Hcyc]].
  assert (Hnodes : nodes_in_graph (remove_outgoing T G) = nodes_in_graph G)
    by (destruct G as [V E]; reflexivity).
  assert (HRin' : node_in_graph R (remove_outgoing T G) = true)
    by (destruct G as [V E]; exact HRin).
  assert (HZsub' : subset (dedup Z) (nodes_in_graph (remove_outgoing T G)) = true).
  { rewrite Hnodes. apply subset_dedup. exact HZsub. }
  assert (Hwf' : G_well_formed (remove_outgoing T G) = true)
    by (apply G_well_formed_remove_outgoing; exact Hwf).
  assert (Hcyc' : contains_cycle (remove_outgoing T G) = false)
    by (apply contains_cycle_remove_outgoing; [ exact Hwf | exact Hcyc ]).
  assert (HTZ' : member T (dedup Z) = false) by (rewrite member_dedup; exact HTZ).
  assert (HRZ' : member R (dedup Z) = false) by (rewrite member_dedup; exact HRZ).
  pose proof (semantic_and_d_separation_equivalent (X := X)
                (remove_outgoing T G) T R
                (conj HTR (conj (conj Hxy (conj Hwf' Hcyc')) HRin'))
                (dedup Z)
                (conj HZsub' (conj (each_node_appears_once_dedup Z) (conj HTZ' HRZ')))) as Hequiv.
  unfold syntactic_backdoor, semantic_backdoor.
  split.
  - intro Hsyn. apply andb_prop in Hsyn. destruct Hsyn as [Hnd Hdsep].
    split; [ exact Hnd | apply (proj2 Hequiv); exact Hdsep ].
  - intros [Hnd Hsem].
    apply andb_true_intro.
    split; [ exact Hnd | apply (proj1 Hequiv); exact Hsem ].
Qed.

(* ===================================================================== *)
(* Simplified randomized controlled trial (RCT)                          *)
(* ===================================================================== *)

(* A [simple_rct] is an experiment over ANY causal DAG [G] and graphfun [F]
   whose program randomizes the treatment node [T] with the coin held by
   allocation node [A], and then measures the response node [R].  It
   carries no sample: the units are supplied when it is run.  For now we
   take a single treatment and a single response node.  The correctness
   statement is in [Correctness.v] ([simple_rct_syntactically_correct]). *)
Definition simple_rct (G : aug_graph) (F : @graphfun nat)
    (T A R : node) : experiment :=
  mk_experiment G F [Randomize T A; Measure R].

(* The post-experiment DAG of a [simple_rct]: randomizing [T] deletes [T]'s
   incoming edges and wires A -> T; measuring is inert on the structural
   layer. *)
Lemma post_dag_simple_rct : forall (G : aug_graph) (F : @graphfun nat)
    (T A R : node),
  post_experiment_dag (simple_rct G F T A R)
  = add_edge A T (remove_incoming T (dag G)).
Proof. reflexivity. Qed.

(* Membership in [nodes_with_label] recovers both graph-membership and the
   label of the node -- lets a caller say "T is the treatment node" with one
   hypothesis. *)
Lemma In_nodes_with_label_inv : forall (ag : aug_graph) (r : node_label) (n : node),
  In n (nodes_with_label ag r) ->
  node_in_graph n (dag ag) = true /\ label_of ag n = r.
Proof.
  intros ag r n Hin. unfold nodes_with_label in Hin.
  apply filter_In in Hin. destruct Hin as [Hin Hlab].
  split.
  - destruct (dag ag) as [V E]. unfold nodes_in_graph in Hin.
    unfold node_in_graph. apply member_In_equiv. exact Hin.
  - apply node_label_eqb_eq. exact Hlab.
Qed.
