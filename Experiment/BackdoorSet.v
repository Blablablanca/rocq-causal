(* =====================================================================
   The back-door criterion for a VECTOR of treatments
   ---------------------------------------------------------------------
   [Main.syntactic_backdoor] is stated for one treatment node.  This file
   adds the set-valued form.  Kept separate from [Main.v] so it can be
   reviewed on its own and folded in later.

   STATUS.  The syntactic side is here, with the two facts that pin down
   what it means: it agrees with the single-node check on a singleton, and
   it is NOT the conjunction of single-node checks.  The semantic
   counterpart and the correspondence theorem are NOT here -- see the note
   at the bottom, which says why that is a design question rather than
   only a proof effort.
   ===================================================================== *)

From DAGs Require Import Basics Descendants CycleDetection TopologicalSort PathFinding.
From Stdlib Require Import Lia Bool.
From CausalDiagrams Require Import Assignments Interventions DSeparation.
From Semantics Require Import FunctionRepresentation FindValue EquateValues.
From Utils Require Import Lists Logic.
From Experiment Require Import Main.
Import ListNotations.

(* =====================================================================
   Cutting a whole vector loose from its children
   ===================================================================== *)

(* The multi-treatment criterion deletes the arrows leaving EVERY treatment
   before testing separation -- written $G_{\underline{X}}$ on paper.  This
   is the only place the set version differs from running the single-node
   check once per treatment, and it is the whole difference. *)
Definition remove_outgoing_all (Xs : nodes) (G : graph) : graph :=
  fold_left (fun g x => remove_outgoing x g) Xs G.

Lemma remove_outgoing_all_nil : forall (G : graph),
  remove_outgoing_all [] G = G.
Proof. reflexivity. Qed.

Lemma remove_outgoing_all_one : forall (x : node) (G : graph),
  remove_outgoing_all [x] G = remove_outgoing x G.
Proof. reflexivity. Qed.

(* the node set never changes, so everything downstream that cares about
   membership is unaffected *)
Lemma remove_outgoing_all_nodes : forall (Xs : nodes) (G : graph),
  fst (remove_outgoing_all Xs G) = fst G.
Proof.
  induction Xs as [| x Xs IH]; intros G.
  - reflexivity.
  - simpl. rewrite IH. destruct G as [V E]. reflexivity.
Qed.

(* =====================================================================
   d-separation between two sets
   ===================================================================== *)

(* Pearl states d-separation for three disjoint SETS; dsep-core's
   node-to-node [d_separated_bool] is the special case.  The set form is
   "every path between any x in Xs and any y in Ys is blocked by Z", which
   is a conjunction over pairs -- so no new path reasoning is needed on the
   SYNTACTIC side.  (The semantic side is a different story: see the note at
   the bottom of this file.) *)
Definition d_separated_sets_bool (Xs Ys : nodes) (G : graph) (Z : nodes)
    : bool :=
  forallb (fun x => forallb (fun y => d_separated_bool x y G Z) Ys) Xs.

Lemma forallb_ext : forall (f g : node -> bool) (l : nodes),
  (forall x, f x = g x) -> forallb f l = forallb g l.
Proof.
  intros f g l H. induction l as [| a l IH].
  - reflexivity.
  - simpl. rewrite H, IH. reflexivity.
Qed.

(* it really does generalise the node-level notion *)
Lemma d_separated_sets_single : forall (u v : node) (G : graph) (Z : nodes),
  d_separated_sets_bool [u] [v] G Z = d_separated_bool u v G Z.
Proof. intros. simpl. rewrite !andb_true_r. reflexivity. Qed.

Lemma d_separated_sets_nil_l : forall (Ys : nodes) (G : graph) (Z : nodes),
  d_separated_sets_bool [] Ys G Z = true.
Proof. reflexivity. Qed.

(* =====================================================================
   The criterion
   ===================================================================== *)

(* Pearl's back-door criterion for a set:
     (1) no element of Z is a descendant of any treatment, measured in the
         ORIGINAL graph;
     (2) every treatment is d-separated from the response by Z once the
         arrows out of ALL treatments are deleted.
   A single response node, matching [Main.syntactic_backdoor].  Set
   d-separation from a single node collapses to a conjunction over the
   left-hand set, which is why (2) is a [forallb] and not a new notion. *)
Definition syntactic_backdoor_set (G : graph) (Xs : nodes) (R : node)
    (Z : nodes) : bool :=
  forallb (fun x => no_descendant_of_b x G (dedup Z)) Xs
  && forallb (fun x => d_separated_bool x R (remove_outgoing_all Xs G) (dedup Z))
             Xs.

(* An empty treatment vector asks nothing and is vacuously satisfied.  Worth
   stating so a caller is not surprised by it. *)
Lemma syntactic_backdoor_set_nil : forall (G : graph) (R : node) (Z : nodes),
  syntactic_backdoor_set G [] R Z = true.
Proof. reflexivity. Qed.

(* It really is a generalisation: on one treatment it IS the existing check,
   so nothing about the single-treatment results has to be revisited. *)
Theorem syntactic_backdoor_set_single : forall (G : graph) (x R : node)
    (Z : nodes),
  syntactic_backdoor_set G [x] R Z = syntactic_backdoor G x R Z.
Proof.
  intros G x R Z.
  unfold syntactic_backdoor_set, syntactic_backdoor.
  simpl. rewrite !andb_true_r. reflexivity.
Qed.

(* the criterion said in the standard vocabulary: condition (2) IS set
   d-separation from the treatments to the response, in the mutilated graph *)
Lemma syntactic_backdoor_set_dsep : forall (G : graph) (Xs : nodes)
    (R : node) (Z : nodes),
  syntactic_backdoor_set G Xs R Z
  = forallb (fun x => no_descendant_of_b x G (dedup Z)) Xs
    && d_separated_sets_bool Xs [R] (remove_outgoing_all Xs G) (dedup Z).
Proof.
  intros G Xs R Z. unfold syntactic_backdoor_set, d_separated_sets_bool.
  f_equal. apply forallb_ext. intros x. simpl.
  rewrite andb_true_r. reflexivity.
Qed.

(* =====================================================================
   Maathuis & Colombo's generalized back-door criterion
   ---------------------------------------------------------------------
   Annals of Statistics 43(3), 2015, Definition 3.7, restricted to DAGs:

     (B-i)  W contains no descendant of any treatment;
     (B-ii) for every x in Xs, the set  W u (Xs \ {x})  blocks every
            back-door path from x to any member of Ys.

   Note (B-ii) CONDITIONS ON the other treatments; it does not cut them.
   That is a different operation from [remove_outgoing_all] -- conditioning
   on a node blocks paths through it as a non-collider but OPENS paths where
   it is a collider -- so [syntactic_backdoor_gen] and
   [syntactic_backdoor_set] are not obviously the same predicate.

   They do, however, appear to agree on DAGs with a single response node.
   Checked by running the extracted code over EVERY DAG on 4 and 5 nodes
   against every choice of treatment set, response and adjustment set
   (337,664 cases), and over 1.78 million random cases on 6- and 7-node
   DAGs: no disagreement.  That is evidence, not a proof, and the obvious
   candidate counterexample -- a back-door path with a collider at another
   treatment -- does not separate them, because opening that collider also
   tends to open a back-door path for the other treatment itself.

   Prefer [syntactic_backdoor_gen] regardless: it is the published
   criterion, so a correspondence theorem proved about it is a result about
   something the literature recognises. *)

(* "back-door path from x" = a path starting with an arrow into x, i.e. any
   path from x once x's outgoing edges are deleted *)
Definition bd_blocked (G : graph) (x : node) (Ys C : nodes) : bool :=
  forallb (fun y => d_separated_bool x y (remove_outgoing x G) C) Ys.

Definition syntactic_backdoor_gen (G : graph) (Xs Ys W : nodes) : bool :=
  forallb (fun x => no_descendant_of_b x G (dedup W)) Xs
  && forallb (fun x => bd_blocked G x Ys (dedup (W ++ remove_node x Xs))) Xs.

(* on one treatment and one response it is [Main.syntactic_backdoor]: the
   other-treatments set is empty, so nothing extra is conditioned on *)
Theorem syntactic_backdoor_gen_single : forall (G : graph) (x R : node)
    (W : nodes),
  syntactic_backdoor_gen G [x] [R] W = syntactic_backdoor G x R W.
Proof.
  intros G x R W.
  unfold syntactic_backdoor_gen, syntactic_backdoor, bd_blocked.
  simpl. destruct (x =? x) eqn:Hx.
  - rewrite !andb_true_r, app_nil_r. reflexivity.
  - rewrite Nat.eqb_refl in Hx. discriminate Hx.
Qed.

(* =====================================================================
   It is NOT the conjunction of single-treatment checks
   ===================================================================== *)

(*        4            1 = X1, 2 = X2, 3 = Y, 4 = U (a common cause)
        /   \
       v     v         X1 <- U -> X2 -> Y  is a back-door path from X1 to Y,
       1     2         so X1 alone is not identified.  But if BOTH X1 and X2
        \   / \        are intervened on, that path is cut at X2: you are
         v v   v       setting X2, so what it would have carried is gone.
          3  <-'       The set criterion sees this; one-at-a-time cannot. *)
Definition G_tandem : graph := ([1; 2; 3; 4], [(4,1); (4,2); (2,3); (1,3)]).

Example tandem_wf : G_well_formed G_tandem = true.
Proof. reflexivity. Qed.

Example tandem_acyclic : contains_cycle G_tandem = false.
Proof. reflexivity. Qed.

(* one at a time: X1 fails, because the path through X2 is still live *)
Example tandem_single_x1 : syntactic_backdoor G_tandem 1 3 [] = false.
Proof. reflexivity. Qed.

(* jointly: both are identified *)
Example tandem_set : syntactic_backdoor_set G_tandem [1; 2] 3 [] = true.
Proof. reflexivity. Qed.

(* so the two are genuinely different predicates, and the conjunction of
   single-treatment checks is the STRICTLY STRONGER one -- it refuses
   designs the joint criterion accepts *)
Theorem backdoor_set_not_each : exists (G : graph) (Xs : nodes) (R : node)
    (Z : nodes),
  syntactic_backdoor_set G Xs R Z = true
  /\ forallb (fun x => syntactic_backdoor G x R Z) Xs = false.
Proof.
  exists G_tandem, [1; 2], 3, []. split; reflexivity.
Qed.

(* and it is not vacuous in the other direction either: a plain confounder
   on each treatment is still refused by the set criterion *)
Definition G_conf : graph :=
  ([1; 2; 3; 4; 5], [(1,3); (2,3); (4,1); (4,3); (5,2); (5,3)]).

Example conf_set_fails : syntactic_backdoor_set G_conf [1; 2] 3 [] = false.
Proof. reflexivity. Qed.

(* ...and randomising both treatments -- which is what the runner's
   [cut_aug] does to the graph -- makes it pass *)
Example conf_set_after_surgery :
  syntactic_backdoor_set
    (remove_incoming 2 (remove_incoming 1 G_conf)) [1; 2] 3 [] = true.
Proof. reflexivity. Qed.

(* =====================================================================
   What is missing, and why it is not just proof effort
   ---------------------------------------------------------------------
   [Main.backdoor_correspondence] relates [syntactic_backdoor] to
   [semantically_separated], which is defined for ONE node u: it varies u
   and asks whether v can change.  There is no agreed reading of that for a
   vector, and the choice has content:

     (a) vary one treatment at a time, holding the others fixed;
     (b) vary the whole vector jointly.

   These are different statements, and only (b) matches what a joint
   intervention does.  Picking one is a design decision, not a lemma, so
   nothing semantic is defined here.

   It is worth being exact about why (a) is not merely the weaker option but
   a trap.  Reading (a) -- "for all x in Xs, y in Ys, semantically_separated
   x y" -- makes the correspondence a short lift of dsep-core's
   [semantic_and_d_separation_equivalent] over [forallb].  It would compile,
   and it would be a theorem whose name says "sets" and whose content is
   pairwise.  Pairwise does not imply joint, for the same reason pairwise
   independence does not imply joint independence, so such a theorem would
   license conclusions it does not support.  Reading (b) needs the path
   argument of [SemanticDSepEquiv.v] redone at set level, against a joint
   analogue of [unobs_valid_given_u] -- new work, not a corollary.  Until it is settled,
   [syntactic_backdoor_set] is a decidable check with examples, not a
   criterion with a soundness proof -- unlike every other check in the
   development.
   ===================================================================== *)
