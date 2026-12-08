From DAGs Require Import Basics Descendants CycleDetection TopologicalSort PathFinding.
From Stdlib Require Import Lia Bool.
From CausalDiagrams Require Import Assignments Interventions DSeparation.
From Semantics Require Import FunctionRepresentation FindValue EquateValues.
From Utils Require Import Lists Logic.
From Experiment Require Import Main.
Import ListNotations.

(* =====================================================================
   Surgery facts, and "randomize n r" correctness
   ===================================================================== *)

Lemma do_remove_incoming : forall (n : node) (G : graph),
  do n G = remove_incoming n G.
Proof. intros n [V E]. reflexivity. Qed.

Lemma In_remove_edges_into : forall (n : node) (E : edges) (e : edge),
  In e (remove_edges_into n E) -> In e E /\ snd e <> n.
Proof.
  intros n E [u w] H. unfold remove_edges_into in H. apply filter_In in H.
  destruct H as [H1 H2]. simpl in H2. simpl. split.
  - exact H1.
  - intros F. subst w. rewrite Nat.eqb_refl in H2. discriminate H2.
Qed.

Lemma member_edge_remove_edges_into : forall (n : node) (E : edges) (e : edge),
  member_edge e (remove_edges_into n E) = true -> member_edge e E = true.
Proof.
  intros n E e H. apply member_edge_In_equiv. apply member_edge_In_equiv in H.
  apply In_remove_edges_into in H. destruct H as [H _]. exact H.
Qed.

Lemma count_edge_remove_edges_into_other : forall (n : node) (E : edges) (eu ev : node),
  (ev =? n) = false ->
  count_edge (eu, ev) (remove_edges_into n E) = count_edge (eu, ev) E.
Proof.
  intros n E eu ev Hev. induction E as [| [hu hv] t IH].
  - reflexivity.
  - unfold remove_edges_into in *. simpl.
    destruct (hv =? n) eqn:Hhv.
    + apply Nat.eqb_eq in Hhv. subst hv. simpl.
      assert (Hnev: (n =? ev) = false).
      { rewrite Nat.eqb_sym. exact Hev. }
      rewrite Hnev. rewrite andb_false_r. exact IH.
    + simpl. destruct ((hu =? eu) && (hv =? ev)) eqn:He.
      * rewrite IH. reflexivity.
      * exact IH.
Qed.

Lemma G_well_formed_do : forall (n : node) (G : graph),
  G_well_formed G = true -> G_well_formed (do n G) = true.
Proof.
  intros n [V E] Hwf.
  pose proof Hwf as Hwf0.
  unfold G_well_formed in Hwf.
  apply split_and_true in Hwf. destruct Hwf as [Hwf HC].
  apply split_and_true in Hwf. destruct Hwf as [HA HB].
  unfold do, G_well_formed.
  apply split_and_true. split. apply split_and_true. split.
  - apply <- forallb_forall. intros e He.
    apply In_remove_edges_into in He. destruct He as [HeE _].
    exact (forallb_true _ _ e E HeE HA).
  - exact HB.
  - apply <- forallb_forall. intros [a b] He.
    apply In_remove_edges_into in He. destruct He as [HeE Hbn].
    simpl in Hbn.
    assert (Hbn': (b =? n) = false) by (apply Nat.eqb_neq; exact Hbn).
    cbv beta. rewrite (count_edge_remove_edges_into_other n E a b Hbn').
    exact (forallb_true _ _ (a, b) E HeE HC).
Qed.

Lemma dir_path_helper_impl : forall (L : nodes) (G1 G2 : graph),
  (forall a b, In a L -> is_edge (a, b) G1 = true -> is_edge (a, b) G2 = true) ->
  is_dir_path_in_graph_helper L G1 = true ->
  is_dir_path_in_graph_helper L G2 = true.
Proof.
  intros L G1 G2 Himpl H. induction L as [| h t IH].
  - reflexivity.
  - destruct t as [| h' t'].
    + reflexivity.
    + simpl in H. apply split_and_true in H. destruct H as [He Hrest].
      simpl. apply split_and_true. split.
      * apply Himpl. { left. reflexivity. } exact He.
      * apply IH.
        -- intros a b Ha Hab. apply Himpl. { right. exact Ha. } exact Hab.
        -- exact Hrest.
Qed.

Lemma is_edge_do : forall (a b n : node) (G : graph),
  is_edge (a, b) (do n G) = true -> is_edge (a, b) G = true.
Proof.
  intros a b n [V E] H. simpl in H. simpl.
  apply split_and_true in H. destruct H as [H Hme].
  apply split_and_true in H. destruct H as [Ha Hb].
  apply member_edge_remove_edges_into in Hme.
  rewrite Ha. rewrite Hb. rewrite Hme. reflexivity.
Qed.

Lemma contains_cycle_do : forall (n : node) (G : graph),
  G_well_formed G = true ->
  contains_cycle G = false ->
  contains_cycle (do n G) = false.
Proof.
  intros n G Hwf Hcyc.
  apply contains_cycle_false_complete.
  - apply G_well_formed_do. exact Hwf.
  - intros p Hp.
    apply (contains_cycle_false_correct G p Hwf Hcyc).
    destruct p as [[a b] int].
    apply dir_path_helper_impl with (G1 := do n G).
    + intros x y _ Hxy. apply is_edge_do with (n := n). exact Hxy.
    + exact Hp.
Qed.

Lemma do_value_at_n : forall (V : nodes) (E : edges) (g : @graphfun nat)
    (n : node) (v : nat) (U : assignments nat),
  G_well_formed (V, E) = true ->
  contains_cycle (V, E) = false ->
  member n V = true ->
  is_assignment_for U V = true ->
  find_value (do n (V, E)) (do_graphfun n v g) n U [] = Some v.
Proof.
  intros V E g n v U Hwf Hcyc Hn HU.
  assert (HGdwf: G_well_formed (do n (V, E)) = true) by (apply G_well_formed_do; auto).
  assert (HGdcyc: contains_cycle (do n (V, E)) = false) by (apply contains_cycle_do; auto).
  assert (HUd: is_assignment_for U (nodes_in_graph (do n (V, E))) = true) by (simpl; exact HU).
  assert (HnGd: node_in_graph n (do n (V, E)) = true) by (simpl; exact Hn).
  destruct (find_value_evaluates_to_g (do n (V, E)) (do_graphfun n v g) U n
              (conj (conj HGdwf HGdcyc) (conj HUd HnGd)))
    as [P [HP [pa [Hpa [unobs [Hunobs Hval]]]]]].
  assert (Hps: find_parents n (do n (V, E)) = []).
  { rewrite do_remove_incoming. apply find_parents_remove_incoming_self. }
  rewrite Hps in HP, Hpa.
  simpl in HP. inversion HP. subst P.
  simpl in Hpa. inversion Hpa. subst pa.
  rewrite Hval. unfold do_graphfun. rewrite Nat.eqb_refl. reflexivity.
Qed.

Lemma find_values_cross : forall (X : Type) (ps : nodes) (G1 G2 : graph)
    (g1 g2 : @graphfun X) (U1 U2 : assignments X),
  (forall p, In p ps -> find_value G1 g1 p U1 [] = find_value G2 g2 p U2 []) ->
  find_values G1 g1 ps U1 [] = find_values G2 g2 ps U2 [].
Proof.
  intros X ps G1 G2 g1 g2 U1 U2 H. induction ps as [| h t IH].
  - reflexivity.
  - simpl. rewrite (H h (or_introl eq_refl)).
    destruct (find_value G2 g2 h U2 []) eqn:Hh.
    + rewrite IH.
      * reflexivity.
      * intros p Hp. apply H. right. exact Hp.
    + reflexivity.
Qed.

Lemma filter_idem : forall (A : Type) (p : A -> bool) (l : list A),
  filter p (filter p l) = filter p l.
Proof.
  intros A p l. induction l as [| x l' IH]; [reflexivity |].
  simpl. destruct (p x) eqn:Hx.
  - simpl. rewrite Hx, IH. reflexivity.
  - exact IH.
Qed.

(* Cutting the same node twice is cutting it once. *)
Lemma do_idem : forall (n : node) (G : graph), do n (do n G) = do n G.
Proof.
  intros n [V E]. unfold do, remove_edges_into. f_equal. apply filter_idem.
Qed.

(* The three hypotheses every value-level lemma carries SURVIVE a cut, so
   they can travel along a whole protocol. *)
Lemma G_well_formed_cut_aug : forall (n : node) (ag : aug_graph),
  G_well_formed (dag ag) = true -> G_well_formed (dag (cut_aug n ag)) = true.
Proof.
  intros n ag H. unfold cut_aug. cbn [dag].
  rewrite <- do_remove_incoming. apply G_well_formed_do. exact H.
Qed.

Lemma contains_cycle_cut_aug : forall (n : node) (ag : aug_graph),
  G_well_formed (dag ag) = true -> contains_cycle (dag ag) = false ->
  contains_cycle (dag (cut_aug n ag)) = false.
Proof.
  intros n ag Hwf Hcyc. unfold cut_aug. cbn [dag].
  rewrite <- do_remove_incoming. apply contains_cycle_do; assumption.
Qed.

(* ---- the D18 wiring: cut n, then add r -> n ---- *)

Lemma count_edge_remove_edges_into_self : forall (n u : node) (E : edges),
  count_edge (u, n) (remove_edges_into n E) = 0.
Proof.
  intros n u E. induction E as [| [hu hv] t IH]; [reflexivity |].
  unfold remove_edges_into in *. simpl. destruct (hv =? n) eqn:Hhv; simpl.
  - exact IH.
  - rewrite Hhv, andb_false_r. exact IH.
Qed.

Lemma G_well_formed_wire : forall (n r : node) (G : graph),
  G_well_formed G = true -> node_in_graph n G = true -> node_in_graph r G = true ->
  G_well_formed (add_edge r n (remove_incoming n G)) = true.
Proof.
  intros n r [V E] Hwf Hn Hr.
  pose proof (G_well_formed_do n (V, E) Hwf) as Hd.
  unfold do in Hd. unfold add_edge, remove_incoming. cbn [fst snd].
  simpl in Hn, Hr.
  unfold G_well_formed in Hd |- *.
  apply split_and_true in Hd. destruct Hd as [Hd HC].
  apply split_and_true in Hd. destruct Hd as [HA HB].
  apply split_and_true. split. apply split_and_true. split.
  - simpl. rewrite Hr, Hn. exact HA.
  - exact HB.
  - simpl. rewrite !Nat.eqb_refl. simpl.
    rewrite count_edge_remove_edges_into_self. simpl.
    apply forallb_forall. intros [a b] Hab.
    pose proof Hab as Hab'. apply In_remove_edges_into in Hab'.
    destruct Hab' as [_ Hbn]. simpl in Hbn.
    assert (Hnb : (n =? b) = false) by (apply Nat.eqb_neq; intro H; apply Hbn; symmetry; exact H).
    rewrite Hnb, andb_false_r.
    exact (forallb_true _ _ (a, b) _ Hab HC).
Qed.

(* the new edge points INTO n, so a node with no parents keeps none *)
Lemma is_edge_wire_target : forall (n r a b : node) (V : nodes) (E : edges),
  r <> n -> (forall u, ~ In (u, r) E) ->
  is_edge (a, b) (add_edge r n (remove_incoming n (V, E))) = true -> b <> r.
Proof.
  intros n r a b V E Hrn Hno H Hb. subst b.
  unfold add_edge, remove_incoming in H. cbn [fst snd is_edge] in H.
  apply split_and_true in H. destruct H as [_ Hme].
  simpl in Hme. apply orb_true_iff in Hme. destruct Hme as [Heq | Hme].
  - apply split_and_true in Heq. destruct Heq as [_ Hnr].
    apply Nat.eqb_eq in Hnr. apply Hrn. symmetry. exact Hnr.
  - apply member_edge_In_equiv in Hme. apply In_remove_edges_into in Hme.
    destruct Hme as [Hme _]. exact (Hno a Hme).
Qed.

Lemma is_edge_wire_other : forall (n r a b : node) (V : nodes) (E : edges),
  a <> r ->
  is_edge (a, b) (add_edge r n (remove_incoming n (V, E))) = true ->
  is_edge (a, b) (do n (V, E)) = true.
Proof.
  intros n r a b V E Har H.
  unfold add_edge, remove_incoming in H. cbn [fst snd is_edge] in H. unfold do. cbn [is_edge].
  apply split_and_true in H. destruct H as [Hab Hme]. rewrite Hab. simpl.
  simpl in Hme. apply orb_true_iff in Hme. destruct Hme as [Heq | Hme].
  - apply split_and_true in Heq. destruct Heq as [Hra _].
    apply Nat.eqb_eq in Hra. exfalso. apply Har. symmetry. exact Hra.
  - exact Hme.
Qed.

Lemma dir_path_helper_tail : forall (h : node) (L : nodes) (G : graph),
  is_dir_path_in_graph_helper (h :: L) G = true -> is_dir_path_in_graph_helper L G = true.
Proof.
  intros h [| h' t] G H; [reflexivity |].
  simpl in H. apply split_and_true in H. exact (proj2 H).
Qed.

(* along a directed path in the wired graph, r can only come first *)
Lemma dir_path_wire_no_r : forall (n r : node) (V : nodes) (E : edges) (L : nodes) (h : node),
  r <> n -> (forall u, ~ In (u, r) E) ->
  is_dir_path_in_graph_helper (h :: L) (add_edge r n (remove_incoming n (V, E))) = true ->
  ~ In r L.
Proof.
  intros n r V E L. induction L as [| x t IH]; intros h Hrn Hno H Hin.
  - destruct Hin.
  - simpl in H. apply split_and_true in H. destruct H as [He Hrest].
    destruct Hin as [Hx | Hin].
    + subst x. exact (is_edge_wire_target n r h r V E Hrn Hno He eq_refl).
    + exact (IH x Hrn Hno Hrest Hin).
Qed.

Lemma contains_cycle_wire : forall (n r : node) (G : graph),
  G_well_formed G = true -> contains_cycle G = false ->
  node_in_graph n G = true -> node_in_graph r G = true -> r <> n ->
  (forall u, ~ In (u, r) (snd G)) ->
  contains_cycle (add_edge r n (remove_incoming n G)) = false.
Proof.
  intros n r [V E] Hwf Hcyc Hn Hr Hrn Hno. cbn [snd] in Hno.
  pose proof (G_well_formed_do n (V, E) Hwf) as Hdwf.
  pose proof (contains_cycle_do n (V, E) Hwf Hcyc) as Hdcyc.
  apply contains_cycle_false_complete.
  { apply G_well_formed_wire; assumption. }
  intros [[u v] l] Hp. unfold is_directed_path_in_graph in Hp.
  cbn [app] in Hp.
  pose proof (dir_path_wire_no_r n r V E (l ++ [v]) u Hrn Hno Hp) as Hnr.
  (* a helper path avoiding r uses only edges of the cut graph *)
  assert (Hcut : forall L, ~ In r L ->
            is_dir_path_in_graph_helper L (add_edge r n (remove_incoming n (V, E))) = true ->
            is_dir_path_in_graph_helper L (do n (V, E)) = true).
  { intros L HL HLp. apply dir_path_helper_impl with (G1 := add_edge r n (remove_incoming n (V, E))).
    - intros a b Ha Hab. apply (is_edge_wire_other n r a b V E); [| exact Hab].
      intro Har. subst a. exact (HL Ha).
    - exact HLp. }
  destruct (Nat.eq_dec u r) as [Hur | Hur].
  - (* the path starts at r; its tail is a path of the cut graph *)
    subst u.
    pose proof (Hcut (l ++ [v]) Hnr (dir_path_helper_tail r (l ++ [v]) _ Hp)) as Ht.
    apply acyclic_path_spec.
    destruct l as [| h t].
    + repeat split.
      * intro Hrv. apply Hnr. left. symmetry. exact Hrv.
      * intro H. destruct H.
      * intro H. destruct H.
      * constructor.
    + assert (Hht : acyclic_path_2 (h, v, t)).
      { apply (contains_cycle_false_correct (do n (V, E)) (h, v, t) Hdwf Hdcyc).
        unfold is_directed_path_in_graph. exact Ht. }
      apply acyclic_path_spec in Hht. destruct Hht as [Hhv [Hht [Hvt Hnd]]].
      repeat split.
      * intro Hrv. apply Hnr. apply in_or_app. right. left. symmetry. exact Hrv.
      * intro Hin. apply Hnr. apply in_or_app. left. exact Hin.
      * intros [Hvh | Hin]; [apply Hhv; exact Hvh | exact (Hvt Hin)].
      * constructor; assumption.
  - (* the path avoids r altogether *)
    apply (contains_cycle_false_correct (do n (V, E)) (u, v, l) Hdwf Hdcyc).
    unfold is_directed_path_in_graph. cbn [app].
    apply Hcut; [| exact Hp].
    intros [Hru | Hin]; [apply Hur; exact Hru | exact (Hnr Hin)].
Qed.

Lemma G_well_formed_wire_aug : forall (n r : node) (ag : aug_graph),
  G_well_formed (dag ag) = true -> node_in_graph n (dag ag) = true ->
  node_in_graph r (dag ag) = true ->
  G_well_formed (dag (wire_aug n r ag)) = true.
Proof. intros n r ag. unfold wire_aug. cbn [dag]. apply G_well_formed_wire. Qed.

Lemma contains_cycle_wire_aug : forall (n r : node) (ag : aug_graph),
  G_well_formed (dag ag) = true -> contains_cycle (dag ag) = false ->
  node_in_graph n (dag ag) = true -> node_in_graph r (dag ag) = true -> r <> n ->
  (forall u, ~ In (u, r) (snd (dag ag))) ->
  contains_cycle (dag (wire_aug n r ag)) = false.
Proof. intros n r ag. unfold wire_aug. cbn [dag]. apply contains_cycle_wire. Qed.

(* allocation nodes stay parentless along a run *)
Lemma alloc_parentless_cut_aug : forall (n : node) (ag : aug_graph),
  alloc_parentless ag -> alloc_parentless (cut_aug n ag).
Proof.
  intros n ag H r u Hr Hin. unfold cut_aug, remove_incoming in Hin. cbn [dag label_of snd] in *.
  apply In_remove_edges_into in Hin. exact (H r u Hr (proj1 Hin)).
Qed.

Lemma alloc_parentless_wire_aug : forall (n r : node) (ag : aug_graph),
  label_of ag n <> Allocation ->
  alloc_parentless ag -> alloc_parentless (wire_aug n r ag).
Proof.
  intros n r ag Hn H r' u Hr' Hin. unfold wire_aug, add_edge, remove_incoming in Hin.
  cbn [dag label_of fst snd] in *.
  destruct Hin as [Heq | Hin].
  - injection Heq as _ Hnr. subst r'. exact (Hn Hr').
  - apply In_remove_edges_into in Hin. exact (H r' u Hr' (proj1 Hin)).
Qed.

Lemma alloc_isolated_parentless : forall (ag : aug_graph),
  alloc_isolated ag -> alloc_parentless ag.
Proof.
  intros ag H r u Hr Hin. destruct (H r u r Hr Hin) as [_ Hrr]. apply Hrr. reflexivity.
Qed.

(* The whole-run counterpart of [Main.apply_op_total_correct]: the partial
   runner and the total one agree on a whole protocol.  It lives here rather
   than in Main.v precisely because it needs the preservation facts above. *)
Lemma run_unit_total_correct : forall (p : operations) (U : raw_context)
    (st : unit_state),
  G_well_formed (dag (cur_graph st)) = true ->
  contains_cycle (dag (cur_graph st)) = false ->
  is_assignment_for U (nodes_in_graph (dag (cur_graph st))) = true ->
  alloc_parentless (cur_graph st) ->
  Forall (wf_operation (cur_graph st)) p ->
  run_unit U st p = Some (run_unit_total U st p).
Proof.
  induction p as [| op p' IH]; intros U st Hwf Hcyc HU Hal Hops.
  - reflexivity.
  - inversion Hops as [| op0 p0 Hop Hp']; subst.
    simpl. rewrite (apply_op_total_correct U st op Hwf Hcyc HU Hop).
    destruct op as [n v | n r | n]; cbn [apply_op_total cur_graph].
    + apply IH.
      * apply G_well_formed_cut_aug. exact Hwf.
      * apply contains_cycle_cut_aug; assumption.
      * cbn [cur_graph]. rewrite nodes_in_graph_cut_aug. exact HU.
      * apply alloc_parentless_cut_aug. exact Hal.
      * eapply Forall_impl; [| exact Hp'].
        intros a Ha. apply wf_operation_cut_aug. exact Ha.
    + destruct Hop as [Hn [Hr [Hlr Hln]]].
      assert (Hrn : r <> n) by (intro E; subst r; exact (Hln Hlr)).
      apply IH.
      * apply G_well_formed_wire_aug; assumption.
      * apply contains_cycle_wire_aug; try assumption.
        intro u. exact (Hal r u Hlr).
      * cbn [cur_graph]. rewrite nodes_in_graph_wire_aug. exact HU.
      * apply alloc_parentless_wire_aug; assumption.
      * eapply Forall_impl; [| exact Hp'].
        intros a Ha. apply wf_operation_wire_aug. exact Ha.
    + apply IH; assumption.
Qed.

(* ---- induction along parents ----
   In an acyclic graph a property holds everywhere once it holds at a node
   whenever it holds at all of that node's parents.  This is the topological-
   order induction every value-level proof below needs, stated once. *)
Lemma parent_induction : forall (G : graph) (P : node -> Prop),
  G_well_formed G = true -> contains_cycle G = false ->
  (forall w, node_in_graph w G = true ->
     (forall p, In p (find_parents w G) -> P p) -> P w) ->
  forall w, node_in_graph w G = true -> P w.
Proof.
  intros [V E] P Hwf Hcyc Hstep.
  destruct (topo_sort_exists_for_acyclic (V, E) (conj Hwf Hcyc)) as [ts Hts].
  assert (Hmain : forall (i : nat) (w : node), member w V = true ->
            (exists j, index ts w = Some j /\ j <= i) -> P w).
  { induction i as [| i' IH]; intros w Hw [j [Hj Hji]];
      apply Hstep; try (simpl; exact Hw); intros p Hp;
      destruct (topo_sort_parents (V, E) w p ts (conj Hwf (conj Hcyc Hts)) Hp)
        as [ip [jw [Hip [Hjw Hlt]]]];
      rewrite Hj in Hjw; injection Hjw as Hjw; subst jw.
    - lia.
    - apply IH.
      + apply edge_from_parent_to_child in Hp as Hedge.
        destruct (edge_corresponds_to_nodes_in_well_formed (V, E) p w
                    (conj Hwf Hedge)) as [Hp1 _].
        simpl in Hp1. exact Hp1.
      + exists ip. split; [symmetry; exact Hip | lia]. }
  intros w Hw. simpl in Hw.
  assert (HIn : In w ts).
  { apply (topo_sort_contains_nodes (V, E) ts Hts w). simpl. exact Hw. }
  destruct (proj1 (index_exists ts w) HIn) as [j Hj].
  apply (Hmain j w Hw). exists j. split; [symmetry; exact Hj | lia].
Qed.

Lemma find_parents_no_in_edge : forall (r : node) (V : nodes) (E : edges),
  (forall u, ~ In (u, r) E) -> find_parents r (V, E) = [].
Proof.
  intros r V E Hno.
  destruct (find_parents r (V, E)) as [| p ps] eqn:H; [reflexivity |].
  exfalso. assert (Hp : In p (find_parents r (V, E))) by (rewrite H; left; reflexivity).
  apply edge_from_parent_to_child in Hp. simpl in Hp.
  apply member_edge_In_equiv in Hp. exact (Hno p Hp).
Qed.

Lemma find_parents_parentless : forall (r : node) (G : graph),
  (forall u, ~ In (u, r) (snd G)) -> find_parents r G = [].
Proof. intros r [V E]. apply find_parents_no_in_edge. Qed.

(* a parentless node is computed from its own noise alone, so two models
   that give it the same mechanism give it the same value *)
Lemma find_value_source_agree : forall (G1 G2 : graph) (g1 g2 : @graphfun nat)
    (U : assignments nat) (r : node),
  G_well_formed G1 = true -> contains_cycle G1 = false ->
  G_well_formed G2 = true -> contains_cycle G2 = false ->
  is_assignment_for U (nodes_in_graph G1) = true ->
  is_assignment_for U (nodes_in_graph G2) = true ->
  node_in_graph r G1 = true -> node_in_graph r G2 = true ->
  find_parents r G1 = [] -> find_parents r G2 = [] ->
  (forall val, g1 r val = g2 r val) ->
  find_value G1 g1 r U [] = find_value G2 g2 r U [].
Proof.
  intros G1 G2 g1 g2 U r Hwf1 Hcyc1 Hwf2 Hcyc2 HU1 HU2 Hr1 Hr2 Hp1 Hp2 Hg.
  destruct (find_value_evaluates_to_g G1 g1 U r (conj (conj Hwf1 Hcyc1) (conj HU1 Hr1)))
    as [P1 [HP1 [pa1 [Hpa1 [u1 [Hu1 Hv1]]]]]].
  destruct (find_value_evaluates_to_g G2 g2 U r (conj (conj Hwf2 Hcyc2) (conj HU2 Hr2)))
    as [P2 [HP2 [pa2 [Hpa2 [u2 [Hu2 Hv2]]]]]].
  rewrite Hp1 in Hpa1. rewrite Hp2 in Hpa2.
  simpl in Hpa1, Hpa2. injection Hpa1 as Hpa1. injection Hpa2 as Hpa2. subst pa1 pa2.
  rewrite Hu1 in Hu2. injection Hu2 as Hu2. subst u2.
  rewrite Hv1, Hv2, Hg. reflexivity.
Qed.

(* THE RANDOMIZE/DO BRIDGE (D18).  Randomizing n with the coin of a
   parentless node r and then solving is intervening on n at the value r
   takes.  Each unit's run is deterministic: randomize is intervene, at the
   value that unit was allocated. *)
Theorem randomize_semantic_do : forall (G : graph) (g : @graphfun nat)
    (n r w : node) (U : assignments nat),
  G_well_formed G = true -> contains_cycle G = false ->
  node_in_graph n G = true -> node_in_graph r G = true -> r <> n ->
  (forall u, ~ In (u, r) (snd G)) ->
  is_assignment_for U (nodes_in_graph G) = true ->
  node_in_graph w G = true ->
  find_value (add_edge r n (remove_incoming n G)) (randomize_graphfun n g) w U []
  = semantic_do n (eval G g r U) G g w U.
Proof.
  intros [V E] g n r w U Hwf Hcyc Hn Hr Hrn Hno HU Hw. cbn [snd] in Hno.
  unfold semantic_do.
  set (G1 := add_edge r n (remove_incoming n (V, E))).
  set (c := eval (V, E) g r U).
  assert (Hwf1 : G_well_formed G1 = true) by (apply G_well_formed_wire; assumption).
  assert (Hcyc1 : contains_cycle G1 = false) by (apply contains_cycle_wire; assumption).
  assert (Hwf2 : G_well_formed (do n (V, E)) = true) by (apply G_well_formed_do; exact Hwf).
  assert (Hcyc2 : contains_cycle (do n (V, E)) = false) by (apply contains_cycle_do; assumption).
  assert (HU1 : is_assignment_for U (nodes_in_graph G1) = true) by exact HU.
  assert (HU2 : is_assignment_for U (nodes_in_graph (do n (V, E))) = true) by exact HU.
  revert w Hw.
  apply (parent_induction G1 (fun x => find_value G1 (randomize_graphfun n g) x U []
           = find_value (do n (V, E)) (do_graphfun n c g) x U []) Hwf1 Hcyc1).
  intros x Hx IH.
  assert (Hx2 : node_in_graph x (do n (V, E)) = true) by exact Hx.
  destruct (find_value_evaluates_to_g G1 (randomize_graphfun n g) U x
              (conj (conj Hwf1 Hcyc1) (conj HU1 Hx)))
    as [P1 [HP1 [pa1 [Hpa1 [u1 [Hu1 Hv1]]]]]].
  rewrite Hv1.
  destruct (Nat.eq_dec x n) as [-> | Hxn].
  - (* the randomized node takes the value of its one parent, r *)
    simpl in Hn, HU.
    rewrite (do_value_at_n V E g n c U Hwf Hcyc Hn HU).
    unfold randomize_graphfun. rewrite Nat.eqb_refl. unfold f_parent. cbn [fst snd].
    unfold G1 in HP1, Hpa1. rewrite find_parents_wire_self in HP1, Hpa1.
    (* r reads the same in all three models *)
    assert (Hr1 : find_value G1 (randomize_graphfun n g) r U []
                  = find_value (do n (V, E)) (do_graphfun n c g) r U [])
      by (apply IH; unfold G1; rewrite find_parents_wire_self; left; reflexivity).
    assert (Hr2 : find_value (do n (V, E)) (do_graphfun n c g) r U []
                  = find_value (V, E) g r U []).
    { assert (Hrd : node_in_graph r (do n (V, E)) = true) by (apply do_preserves_nodes; exact Hr).
      assert (Hp0 : find_parents r (V, E) = []) by (apply find_parents_no_in_edge; exact Hno).
      assert (Hpd : find_parents r (do n (V, E)) = []).
      { rewrite do_remove_incoming, find_parents_remove_incoming_neq by exact Hrn. exact Hp0. }
      assert (Hg : forall val, do_graphfun n c g r val = g r val).
      { intro val. unfold do_graphfun.
        assert (Hrn' : (r =? n) = false) by (apply Nat.eqb_neq; exact Hrn).
        rewrite Hrn'. reflexivity. }
      apply find_value_source_agree; assumption. }
    assert (Hc : find_value (V, E) g r U [] = Some c)
      by (apply eval_find_value; assumption).
    rewrite Hr2, Hc in Hr1.
    simpl in HP1. unfold G1 in Hr1. rewrite Hr1 in HP1.
    injection HP1 as HP1. subst P1.
    simpl in Hpa1. rewrite Nat.eqb_refl in Hpa1. injection Hpa1 as Hpa1. subst pa1.
    reflexivity.
  - (* every other node: same parents, same noise, same mechanism *)
    destruct (find_value_evaluates_to_g (do n (V, E)) (do_graphfun n c g) U x
                (conj (conj Hwf2 Hcyc2) (conj HU2 Hx2)))
      as [P2 [HP2 [pa2 [Hpa2 [u2 [Hu2 Hv2]]]]]].
    rewrite Hv2.
    assert (Hps1 : find_parents x G1 = find_parents x (V, E))
      by (apply find_parents_wire_neq; exact Hxn).
    assert (Hps2 : find_parents x (do n (V, E)) = find_parents x (V, E))
      by (rewrite do_remove_incoming; apply find_parents_remove_incoming_neq; exact Hxn).
    rewrite Hps1 in HP1, Hpa1, IH. rewrite Hps2 in HP2, Hpa2.
    assert (HPP : Some P1 = Some P2).
    { rewrite <- HP1, <- HP2. apply find_values_cross. exact IH. }
    injection HPP as HPP. subst P2.
    rewrite <- Hpa1 in Hpa2. injection Hpa2 as Hpa2. subst pa2.
    rewrite Hu1 in Hu2. injection Hu2 as Hu2. subst u2.
    assert (Hxn' : (x =? n) = false) by (apply Nat.eqb_neq; exact Hxn).
    unfold randomize_graphfun, do_graphfun. rewrite Hxn'. reflexivity.
Qed.

(* the same at the state level, through the total evaluator: after a
   [Randomize n r] step, every node reads as under do(n := value of r) *)
Corollary eval_wire_randomize : forall (ag : aug_graph) (g : @graphfun nat)
    (n r w : node) (U : raw_context),
  G_well_formed (dag ag) = true -> contains_cycle (dag ag) = false ->
  node_in_graph n (dag ag) = true -> node_in_graph r (dag ag) = true -> r <> n ->
  (forall u, ~ In (u, r) (snd (dag ag))) ->
  is_assignment_for U (nodes_in_graph (dag ag)) = true ->
  node_in_graph w (dag ag) = true ->
  eval (dag (wire_aug n r ag)) (randomize_graphfun n g) w U
  = eval (do n (dag ag)) (do_graphfun n (eval (dag ag) g r U) g) w U.
Proof.
  intros ag g n r w U Hwf Hcyc Hn Hr Hrn Hno HU Hw.
  unfold eval at 1. unfold wire_aug. cbn [dag].
  rewrite (randomize_semantic_do (dag ag) g n r w U); try assumption.
  unfold semantic_do, eval. reflexivity.
Qed.

(* A CHILDLESS node's noise is read by that node alone.  Two exogenous
   assignments that differ only at r give every OTHER node the same value,
   because no mechanism but r's own sees r.  This is why the coin of an
   allocation node (D18) is independent of everything but what it is wired
   into. *)
Lemma find_value_childless_noise : forall (G : graph) (g : @graphfun nat)
    (r x : node) (U1 U2 : assignments nat),
  G_well_formed G = true -> contains_cycle G = false ->
  is_assignment_for U1 (nodes_in_graph G) = true ->
  is_assignment_for U2 (nodes_in_graph G) = true ->
  (forall k, k <> r -> get_assigned_value U1 k = get_assigned_value U2 k) ->
  (forall v, ~ In (r, v) (snd G)) ->
  node_in_graph x G = true -> x <> r ->
  find_value G g x U1 [] = find_value G g x U2 [].
Proof.
  intros G g r x U1 U2 Hwf Hcyc HU1 HU2 Hoff Hno Hx.
  revert x Hx.
  apply (parent_induction G (fun x => x <> r -> find_value G g x U1 [] = find_value G g x U2 [])
           Hwf Hcyc).
  intros x Hx IH Hxr.
  destruct (find_value_evaluates_to_g G g U1 x (conj (conj Hwf Hcyc) (conj HU1 Hx)))
    as [P1 [HP1 [pa1 [Hpa1 [u1 [Hu1 Hv1]]]]]].
  destruct (find_value_evaluates_to_g G g U2 x (conj (conj Hwf Hcyc) (conj HU2 Hx)))
    as [P2 [HP2 [pa2 [Hpa2 [u2 [Hu2 Hv2]]]]]].
  rewrite Hv1, Hv2.
  assert (HPP : Some P1 = Some P2).
  { rewrite <- HP1, <- HP2. apply find_values_cross.
    intros p Hp. apply IH; [exact Hp |].
    intro Hpr. subst p. apply edge_from_parent_to_child in Hp.
    destruct G as [V E]. simpl in Hp. apply member_edge_In_equiv in Hp.
    exact (Hno x Hp). }
  injection HPP as HPP. subst P2.
  rewrite <- Hpa1 in Hpa2. injection Hpa2 as Hpa2. subst pa2.
  rewrite (Hoff x Hxr) in Hu1. rewrite Hu1 in Hu2. injection Hu2 as Hu2. subst u2.
  reflexivity.
Qed.

(* three-node example *)

Example rct_G_3_stratum_1_value :
  semantic_do 1 1 (dag G_3) g_3 2 [(1, 0); (2, 0); (3, 1); (4, 0)] = Some 2.
Proof. reflexivity. Qed.

(* Syntactic correctness of a simplified RCT *)

Lemma is_edge_In_edges : forall (e : edge) (V : nodes) (E : edges),
  is_edge e (V, E) = true -> In e E.
Proof.
  intros [u w] V E H. simpl in H.
  apply andb_prop in H. destruct H as [_ Hme].
  apply member_edge_In_equiv. exact Hme.
Qed.

Lemma not_In_is_edge_false : forall (e : edge) (V : nodes) (E : edges),
  ~ In e E -> is_edge e (V, E) = false.
Proof.
  intros [u w] V E Hni. simpl.
  apply member_edge_In_equiv_false in Hni. rewrite Hni. apply andb_false_r.
Qed.

(* In the post-experiment graph of an RCT -- T cut, A -> T wired, T's
   outgoing edges removed for the backdoor check -- the ONLY edge touching T
   or the allocation node A is A -> T itself, since A touched nothing before. *)
Lemma wired_edge_touching : forall (T A x y : node) (G : graph),
  T <> A ->
  (forall u v, In (u, v) (snd G) -> u <> A /\ v <> A) ->
  is_edge (x, y) (remove_outgoing T (add_edge A T (remove_incoming T G))) = true ->
  x = T \/ y = T \/ x = A \/ y = A ->
  x = A /\ y = T.
Proof.
  intros T A x y [V E] HTA Hiso H Hd. cbn [snd] in Hiso.
  unfold remove_outgoing, add_edge, remove_incoming in H. cbn [fst snd] in H.
  apply is_edge_In_edges in H. unfold remove_edges_out_of in H.
  apply filter_In in H. destruct H as [Hin Hf]. cbn [fst] in Hf.
  destruct Hin as [Heq | Hin].
  - injection Heq as Hx Hy. split; symmetry; assumption.
  - apply In_remove_edges_into in Hin. destruct Hin as [HinE HyT]. cbn [snd] in HyT.
    apply negb_true_iff in Hf. apply Nat.eqb_neq in Hf.
    destruct (Hiso x y HinE) as [HxA HyA].
    exfalso. destruct Hd as [H | [H | [H | H]]]; contradiction.
Qed.

(* Hence no acyclic undirected path joins T to R: it would have to leave T
   through A, and A leads nowhere else. *)
Lemma wired_no_TR_path : forall (T A R : node) (G : graph) (l : nodes),
  T <> A -> R <> A -> T <> R ->
  (forall u v, In (u, v) (snd G) -> u <> A /\ v <> A) ->
  is_path_in_graph (T, R, l) (remove_outgoing T (add_edge A T (remove_incoming T G))) = true ->
  acyclic_path_2 (T, R, l) -> False.
Proof.
  intros T A R G l HTA HRA HTR Hiso Hpath Hacyc.
  set (G' := remove_outgoing T (add_edge A T (remove_incoming T G))) in Hpath.
  assert (Hedge : forall x y, is_edge (x, y) G' = true ->
            x = T \/ y = T \/ x = A \/ y = A -> x = A /\ y = T)
    by (intros x y; apply wired_edge_touching; assumption).
  unfold is_path_in_graph in Hpath.
  destruct l as [| a l'].
  - cbn [app] in Hpath. unfold G' in Hpath. cbn [is_path_in_graph_helper] in Hpath.
    fold G' in Hpath. rewrite andb_true_r in Hpath.
    apply orb_true_iff in Hpath. destruct Hpath as [H | H].
    + destruct (Hedge T R H (or_introl eq_refl)) as [HTA' _]. exact (HTA HTA').
    + destruct (Hedge R T H (or_intror (or_introl eq_refl))) as [HRA' _]. exact (HRA HRA').
  - cbn [app] in Hpath.
    destruct (l' ++ [R]) as [| b rest] eqn:Hl.
    { destruct l'; discriminate Hl. }
    unfold G' in Hpath. cbn [is_path_in_graph_helper] in Hpath. fold G' in Hpath.
    apply andb_prop in Hpath. destruct Hpath as [H1 Hpath].
    apply andb_prop in Hpath. destruct Hpath as [H2 _].
    (* first hop: T ~ a forces a = A *)
    assert (HaA : a = A).
    { apply orb_true_iff in H1. destruct H1 as [H | H].
      - destruct (Hedge T a H (or_introl eq_refl)) as [HTA' _]. contradiction.
      - destruct (Hedge a T H (or_intror (or_introl eq_refl))) as [HaA _]. exact HaA. }
    subst a.
    (* second hop: A ~ b forces b = T *)
    assert (HbT : b = T).
    { apply orb_true_iff in H2. destruct H2 as [H | H].
      - destruct (Hedge A b H (or_intror (or_intror (or_introl eq_refl)))) as [_ HbT]. exact HbT.
      - destruct (Hedge b A H (or_intror (or_intror (or_intror eq_refl)))) as [_ HAT].
        exfalso. apply HTA. symmetry. exact HAT. }
    subst b.
    destruct l' as [| c l''].
    + injection Hl as HTR'. exact (HTR (eq_sym HTR')).
    + injection Hl as HcT _. subst c.
      destruct Hacyc as [_ [HTint _]]. apply HTint. right. left. reflexivity.
Qed.

(* If no acyclic undirected path joins u and v, they are d-separated given any Z:
   [d_separated_bool] quantifies over exactly those paths. *)
Lemma dsep_bool_of_no_acyclic_path : forall (u v : node) (G : graph) (Z : nodes),
  G_well_formed G = true ->
  no_one_cycles (snd G) = true ->
  (forall l, is_path_in_graph (u, v, l) G = true -> acyclic_path_2 (u, v, l) -> False) ->
  d_separated_bool u v G Z = true.
Proof.
  intros u v G Z Hwf Hloop Hno.
  unfold d_separated_bool. apply forallb_forall. intros p Hp.
  destruct p as [[u' v'] l].
  assert (Hv : v' = v).
  { destruct G as [V E]. unfold find_all_paths_from_start_to_end in Hp.
    apply filter_In in Hp. destruct Hp as [_ Hend].
    apply Nat.eqb_eq in Hend. simpl in Hend. congruence. }
  assert (Hu : u' = u).
  { destruct G as [V E]. unfold find_all_paths_from_start_to_end in Hp.
    apply filter_In in Hp. destruct Hp as [Hp _].
    assert (Hbase : forall q, In q (edges_as_paths_from_start u E) -> path_start q = u).
    { intros [[qa qb] qc] Hq.
      pose proof (edges_as_paths_from_start_helper u qa qb qc E Hq) as HH.
      simpl. exact HH. }
    pose proof (extend_paths_from_start_iter_start u
                  (edges_as_paths_from_start u E) E (length V) Hbase (u', v', l) Hp) as Hs.
    simpl in Hs. congruence. }
  subst u' v'.
  exfalso. apply (Hno l).
  - apply paths_start_to_end_valid; assumption.
  - apply (paths_start_to_end_acyclic u v l G); assumption.
Qed.

(* D18 respelling.  The old argument was "randomizing T leaves it with no
   incident edges".  With A -> T wired, T's only edge comes from the
   allocation node, whose only edge is that one, so no path leaves T and
   reaches R.  Still the Z = [] case. *)
Theorem simple_rct_syntactically_correct :
  forall (G : aug_graph) (F : @graphfun nat) (T A R : node),
    wf_aug_graph G ->
    alloc_isolated G ->
    In T (treatment_nodes G) ->             (* T is the treatment node *)
    In A (nodes_with_label G Allocation) -> (* A holds the coin *)
    In R (response_nodes G) ->              (* R is the response node *)
    syntactic_backdoor (post_experiment_dag (simple_rct G F T A R)) T R [] = true.
Proof.
  intros G F T A R Hwf Hiso HT HA HR.
  destruct Hwf as [HGwf [HGcyc _]].
  destruct (In_nodes_with_label_inv G Treatment T HT) as [HTin HTl].
  destruct (In_nodes_with_label_inv G Allocation A HA) as [HAin HAl].
  destruct (In_nodes_with_label_inv G Response R HR) as [HRin HRl].
  assert (HTA : T <> A) by (intro E; subst; rewrite HTl in HAl; discriminate HAl).
  assert (HRA : R <> A) by (intro E; subst; rewrite HRl in HAl; discriminate HAl).
  assert (HTR : T <> R) by (intro E; subst; rewrite HTl in HRl; discriminate HRl).
  assert (HAiso : forall u v, In (u, v) (snd (dag G)) -> u <> A /\ v <> A)
    by (intros u v Huv; exact (Hiso A u v HAl Huv)).
  assert (HAno : forall u, ~ In (u, A) (snd (dag G)))
    by (intros u Hu; destruct (HAiso u A Hu) as [_ H]; apply H; reflexivity).
  assert (Hwfw : G_well_formed (add_edge A T (remove_incoming T (dag G))) = true)
    by (apply G_well_formed_wire; assumption).
  assert (Hcycw : contains_cycle (add_edge A T (remove_incoming T (dag G))) = false)
    by (apply contains_cycle_wire; try assumption; intro E; apply HTA; symmetry; exact E).
  rewrite post_dag_simple_rct.
  unfold syntactic_backdoor.
  cbn [dedup nodup no_descendant_of_b forallb andb].
  apply dsep_bool_of_no_acyclic_path.
  - apply G_well_formed_remove_outgoing. exact Hwfw.
  - apply contains_cycle_no_self_loop.
    + apply G_well_formed_remove_outgoing. exact Hwfw.
    + apply contains_cycle_remove_outgoing; assumption.
  - intros l Hpath Hacyc.
    exact (wired_no_TR_path T A R (dag G) l HTA HRA HTR HAiso Hpath Hacyc).
Qed.

(* =====================================================================
   The exogenous assignment matters only pointwise
   ---------------------------------------------------------------------
   [randomize_semantic_do] writes the drawn value at the HEAD of the
   exogenous list, as [(n, v) :: U].  The typed layer hands the engine
   [to_assign w] instead, which already maps n -- to the same value, since
   that is where the draw came from.  So the two differ as LISTS while
   agreeing as LOOKUPS, and bridging them needs only that [find_value]
   cannot tell the difference.

   It cannot, and unconditionally: [get_value_of_node] reads U in exactly
   one place, [get_assigned_value U u], and the recursion over the
   topological order passes U along untouched.  No well-formedness,
   acyclicity or completeness hypothesis is involved.
   ===================================================================== *)

Lemma get_values_from_topo_sort_U_ext {X: Type} :
  forall (ts : nodes) (G : graph) (g : graphfun) (U U' A A_eval : assignments X),
  (forall k : node, get_assigned_value U k = get_assigned_value U' k) ->
  get_values_from_topo_sort ts G g U A A_eval
  = get_values_from_topo_sort ts G g U' A A_eval.
Proof.
  intros ts G g U U' A A_eval HU. revert A_eval.
  induction ts as [| u ts' IH]; intros A_eval.
  - reflexivity.
  - simpl.
    assert (Hv: get_value_of_node u G g U A A_eval
                = get_value_of_node u G g U' A A_eval).
    { unfold get_value_of_node. rewrite HU. reflexivity. }
    rewrite Hv.
    destruct (get_value_of_node u G g U' A A_eval) as [x|] eqn:Hx.
    + apply IH.
    + reflexivity.
Qed.

Lemma get_values_U_ext {X: Type} :
  forall (G : graph) (g : graphfun) (U U' A : assignments X),
  (forall k : node, get_assigned_value U k = get_assigned_value U' k) ->
  get_values G g U A = get_values G g U' A.
Proof.
  intros G g U U' A HU. unfold get_values.
  destruct (topological_sort G) as [ts|] eqn:Hts.
  - apply get_values_from_topo_sort_U_ext. exact HU.
  - reflexivity.
Qed.

Theorem find_value_U_ext {X: Type} :
  forall (G : graph) (g : graphfun) (u : node) (U U' A : assignments X),
  (forall k : node, get_assigned_value U k = get_assigned_value U' k) ->
  find_value G g u U A = find_value G g u U' A.
Proof.
  intros G g u U U' A HU. unfold find_value.
  rewrite (get_values_U_ext G g U U' A HU). reflexivity.
Qed.

(* The case the bridge needs: prepending an entry the list already carries
   is invisible, because [get_assigned_value] takes the FIRST match. *)
Corollary find_value_cons_redundant {X: Type} :
  forall (G : graph) (g : graphfun) (u k : node) (v : X) (U A : assignments X),
  get_assigned_value U k = Some v ->
  find_value G g u ((k, v) :: U) A = find_value G g u U A.
Proof.
  intros G g u k v U A Hk. apply find_value_U_ext.
  intros j. simpl. destruct (k =? j) eqn:Hkj.
  - apply Nat.eqb_eq in Hkj. subst j. symmetry. exact Hk.
  - reflexivity.
Qed.

(* ---------------------------------------------------------------------
   ...and a node whose mechanism ignores its noise does not read it

   [find_value_U_ext] is too blunt for the do-surgered model: the engine
   DOES look up the intervened node's slot -- [get_value_of_node] consults
   [get_assigned_value U u] before calling the mechanism -- so two
   assignments differing there are not interchangeable in general.  What
   saves the surgered case is that the constant mechanism discards the
   value it is handed.  So the slot is read for its Some/None status only,
   and any two assignments that both supply it agree.
   --------------------------------------------------------------------- *)

Lemma get_values_from_topo_sort_U_ext_ignore {X: Type} :
  forall (ts : nodes) (G : graph) (g : graphfun) (b : node) (xb yb : X)
         (U U' A A_eval : assignments X),
  (forall k : node, k <> b -> get_assigned_value U k = get_assigned_value U' k) ->
  get_assigned_value U b = Some xb ->
  get_assigned_value U' b = Some yb ->
  (forall (r1 r2 : X) (p : list X), g b (r1, p) = g b (r2, p)) ->
  get_values_from_topo_sort ts G g U A A_eval
  = get_values_from_topo_sort ts G g U' A A_eval.
Proof.
  intros ts G g b xb yb U U' A A_eval Hoff Hb Hb' Hign. revert A_eval.
  induction ts as [| u ts' IH]; intros A_eval.
  - reflexivity.
  - simpl.
    assert (Hv: get_value_of_node u G g U A A_eval
                = get_value_of_node u G g U' A A_eval).
    { unfold get_value_of_node.
      destruct (get_assigned_value A u) as [z|] eqn:HA; [reflexivity|].
      destruct (Nat.eq_dec u b) as [Hub | Hub].
      - subst u. rewrite Hb. rewrite Hb'.
        destruct (get_parent_assignments A_eval (find_parents b G)) as [p|] eqn:Hp.
        + rewrite (Hign xb yb p). reflexivity.
        + reflexivity.
      - rewrite (Hoff u Hub). reflexivity. }
    rewrite Hv.
    destruct (get_value_of_node u G g U' A A_eval) as [x|] eqn:Hx.
    + apply IH.
    + reflexivity.
Qed.

Theorem find_value_U_ext_ignore {X: Type} :
  forall (G : graph) (g : graphfun) (u b : node) (xb yb : X)
         (U U' A : assignments X),
  (forall k : node, k <> b -> get_assigned_value U k = get_assigned_value U' k) ->
  get_assigned_value U b = Some xb ->
  get_assigned_value U' b = Some yb ->
  (forall (r1 r2 : X) (p : list X), g b (r1, p) = g b (r2, p)) ->
  find_value G g u U A = find_value G g u U' A.
Proof.
  intros G g u b xb yb U U' A Hoff Hb Hb' Hign.
  unfold find_value, get_values.
  destruct (topological_sort G) as [ts|] eqn:Hts; [| reflexivity].
  rewrite (get_values_from_topo_sort_U_ext_ignore ts G g b xb yb U U' A nil
             Hoff Hb Hb' Hign).
  reflexivity.
Qed.

(* [do_value_at_n] with the graph left abstract, phrased through
   [semantic_do] so the typed layer can use it directly: the intervened
   node takes the value it was set to. *)
Corollary semantic_do_self : forall (G : graph) (g : @graphfun nat) (n : node)
    (v : nat) (U : assignments nat),
  G_well_formed G = true ->
  contains_cycle G = false ->
  node_in_graph n G = true ->
  is_assignment_for U (nodes_in_graph G) = true ->
  semantic_do n v G g n U = Some v.
Proof.
  intros [V E] g n v U Hwf Hcyc Hn HU. unfold semantic_do.
  simpl in Hn, HU. apply do_value_at_n; assumption.
Qed.

(* =====================================================================
   Reading a MANY-COLUMN log

   A [Measure] step leaves BOTH components of the state alone -- graph and
   mechanism family -- and only appends to the log, so a whole run of
   [Measure]s evaluates every node against the SAME model and the log it
   builds is just the list of those values, in program order.  That is [run_measures_log].  Composed with
   dsep-core's first-match append lemmas it says what an experimenter's
   table contains, for a measured list of any length.
   ===================================================================== *)

Lemma run_measures_log : forall (ag : aug_graph) (U : raw_context) (gf : @graphfun nat)
    (L : assignments nat) (ms : nodes),
  log (run_unit_total U (mk_unit_state ag gf L) (map Measure ms))
  = L ++ map (fun m => (m, eval (dag ag) gf m U)) ms.
Proof.
  intros ag U gf L ms. revert L. induction ms as [| m ms IH]; intros L.
  - simpl. rewrite app_nil_r. reflexivity.
  - simpl. rewrite (IH (L ++ [(m, eval (dag ag) gf m U)])).
    rewrite <- app_assoc. reflexivity.
Qed.

(* first-match on that log: a node the protocol measured reads back its own
   evaluated value.  Duplicates are harmless -- every occurrence of [n]
   carries the same value, so returning the first returns that value. *)
Lemma get_assigned_value_measures : forall (G0 : graph) (gf : @graphfun nat)
    (U : raw_context) (ms : nodes) (n : node),
  In n ms ->
  get_assigned_value (map (fun m => (m, eval G0 gf m U)) ms) n
  = Some (eval G0 gf n U).
Proof.
  intros G0 gf U ms n. induction ms as [| m ms IH]; intros Hin.
  - destruct Hin.
  - simpl. destruct (m =? n) eqn:Hmn.
    + apply Nat.eqb_eq in Hmn. rewrite Hmn. reflexivity.
    + apply IH. destruct Hin as [Hme | Hin]; [| exact Hin].
      rewrite Hme in Hmn. rewrite Nat.eqb_refl in Hmn. discriminate Hmn.
Qed.

(* the two combined, in the shape the typed layer needs: an empty initial
   log, so the whole table is the measured list's values *)
Corollary log_run_measures : forall (ag : aug_graph) (U : raw_context)
    (gf : @graphfun nat) (ms : nodes) (n : node),
  In n ms ->
  get_assigned_value
    (log (run_unit_total U (mk_unit_state ag gf nil) (map Measure ms))) n
  = Some (eval (dag ag) gf n U).
Proof.
  intros ag U gf ms n Hin. rewrite run_measures_log. simpl.
  apply get_assigned_value_measures. exact Hin.
Qed.

(* =====================================================================
   Surgery cannot carry order
   ===================================================================== *)

(* [do_graphfun] overrides one node's mechanism and leaves the rest alone, so
   two overrides on DISTINCT nodes commute.  Nothing causal is involved: it is
   the ordinary fact that updating a function at two different keys is
   order-free.  This is why "do(a:=al) then do(b:=be)" and the joint
   "do(a:=al, b:=be)" denote the same model, and hence why the order of a
   protocol's interventions is not observable -- only [Measure], which reads
   [cur_fun] at the moment it runs, can tell two orderings apart.

   Stated pointwise on purpose.  [graphfun] is a function type, so equating two
   of them outright needs functional extensionality, and this file is
   axiom-free vanilla Rocq; pointwise agreement is all [find_value] ever uses
   of a [graphfun]. *)
Lemma do_graphfun_comm {X : Type} (a b : node) (al be : X)
    (g : @graphfun X) (w : node) :
  a <> b ->
  do_graphfun a al (do_graphfun b be g) w
  = do_graphfun b be (do_graphfun a al g) w.
Proof.
  intros Hab. unfold do_graphfun.
  destruct (w =? a) eqn:Hwa; destruct (w =? b) eqn:Hwb; try reflexivity.
  apply Nat.eqb_eq in Hwa. apply Nat.eqb_eq in Hwb.
  exfalso. apply Hab. rewrite <- Hwa. exact Hwb.
Qed.

(* the other half: on the SAME node the later override wins, so a repeated
   intervention collapses to its last write.  Together with
   [do_graphfun_comm] this says a sequence of interventions is remembered
   only as an assignment map -- no sequencing survives. *)
Lemma do_graphfun_last {X : Type} (a : node) (al be : X)
    (g : @graphfun X) (w : node) :
  do_graphfun a al (do_graphfun a be g) w = do_graphfun a al g w.
Proof.
  unfold do_graphfun. destruct (w =? a) eqn:Hwa; reflexivity.
Qed.
