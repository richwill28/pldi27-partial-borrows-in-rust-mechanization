(*! The typing invariants along views LLBC+ runs: on a state whose
    references fit and whose labels are typed, [place_type] is the type of
    the value at the place, and every run keeps both invariants. *)

From Stdlib Require Import List PeanoNat.
Require Import Mechanization.semantics.views.combined.PlusSemantics.
Require Import Mechanization.proofs.views.symbolic.operations.ValueOperations.
Require Import Mechanization.proofs.views.spec.StateWF.
Require Import Mechanization.proofs.views.combined.PlusSemantics.
Require Import Mechanization.proofs.views.invariants.RefsFit.
Require Import Mechanization.proofs.views.common.operations.ViewsOperations.
Require Import Mechanization.proofs.views.invariants.LabelsTyped.
Require Import Mechanization.semantics.common.data.Base Mechanization.proofs.common.lib Mechanization.proofs.common.operations.CommonOperations.
Require Import Mechanization.proofs.views.combined.FreshLabel.
Import ListNotations.

(** * The type of a place *)

Lemma fp_applies_push o pi seg w x :
  fp_applies pi o w -> dp_applies [seg] w x -> fp_applies (push_backf seg pi) o x.
Proof.
  intros [b [Hg Hd]] Hs; exists b; split; [exact Hg |].
  exact (dp_applies_app _ _ _ _ _ Hd Hs).
Qed.

(** The shared-entry case reads the loan's value and walks the entry's
    annotation; the label typing makes the two types equal. *)
Lemma place_address_aux_type Γ o pi0 w pctx k pi v :
  refs_fit o -> labels_typed Γ o ->
  place_address_aux o pi0 w pctx k pi -> fp_applies pi0 o w -> fp_applies pi o v ->
  projected_type (ty_of w) pctx = Some (ty_of v).
Proof.
  intros Hf Ht H; induction H; intros Hw Hv; simpl.
  - rewrite (fp_applies_det _ _ _ _ Hv Hw); reflexivity.
  - apply (IHplace_address_aux Hf Ht); [apply (fp_applies_push _ _ _ _ _ Hw); constructor; constructor | exact Hv].
  - apply (IHplace_address_aux Hf Ht); [apply (fp_applies_push _ _ _ _ _ Hw); constructor; constructor | exact Hv].
  - apply (IHplace_address_aux Hf Ht); [apply (fp_applies_push _ _ _ _ _ Hw); constructor; constructor | exact Hv].
  - apply (IHplace_address_aux Hf Ht); [apply (fp_applies_push _ _ _ _ _ Hw); constructor; constructor | exact Hv].
  - apply (IHplace_address_aux Hf Ht); [apply (fp_applies_push _ _ _ _ _ Hw); constructor; constructor | exact Hv].
  - pose proof (fp_applies_fit _ _ _ Hw Hf) as Hc; simpl in Hc.
    destruct (content_fit_entry _ _ _ _ Hc H) as [Hft _]; simpl in Hft.
    rewrite (projected_type_vp _ _ _ _ Hft).
    apply (IHplace_address_aux Hf Ht); [apply (fp_applies_push _ _ _ _ _ Hw); econstructor; [exact H | constructor] | exact Hv].
  - pose proof (fp_applies_fit _ _ _ Hw Hf) as Hc; simpl in Hc.
    destruct (content_fit_entry _ _ _ _ Hc H) as [Hft _]; simpl in Hft.
    rewrite (projected_type_vp _ _ _ _ Hft).
    pose proof (content_typed_entry _ _ _ _ (fp_applies_typed _ _ _ _ Hw Ht) H) as E1; simpl in E1.
    pose proof (proj1 (fp_applies_typed _ _ _ _ H0 Ht)) as E2.
    replace u with (ty_of v0) by congruence.
    exact (IHplace_address_aux Hf Ht H0 Hv).
Qed.

Lemma place_type_sound Γ o p k pi v :
  refs_fit o -> labels_typed Γ o -> place_address o p k pi -> fp_applies pi o v ->
  place_type o p = Some (ty_of v).
Proof.
  intros Hf Ht [bigv [Hg Hpa]] Hv; unfold place_type; rewrite Hg.
  apply (place_address_aux_type _ _ _ _ _ _ _ _ Hf Ht Hpa); [| exact Hv].
  unfold state_get in Hg; destruct (frames o) as [| f fr] eqn:E; [discriminate |].
  injection Hg as <-; exists (frame_get (snd p) f); split; [| constructor].
  simpl; rewrite E; reflexivity.
Qed.

(** A borrow of one part gets an annotation its entry fits. *)
Lemma borrow_at_fits Γ o p t q k b o' :
  refs_fit o -> labels_typed Γ o -> place_type o p = Some t -> view_applicable t (SingleView q k) ->
  borrow_at o (projection_compose (fst p) (vp_to_projection q), snd p) k b o' ->
  entry_fits t q b /\ entry_fit b.
Proof.
  intros Hf Ht Hpt [u Hu] H.
  assert (Hp : forall pi v km, place_address o (projection_compose (fst p) (vp_to_projection q), snd p) km pi ->
                 fp_applies pi o v -> entry_fits t q (BMut 0 v) /\ val_fit v).
  { intros pi v km Hpa Hv; split; [| exact (fp_applies_fit _ _ _ Hv Hf)].
    pose proof (place_type_sound _ _ _ _ _ _ Hf Ht Hpa Hv) as E.
    unfold place_type in E, Hpt; simpl in E.
    destruct (state_get (snd p) o) as [w |]; [| discriminate].
    rewrite projected_type_compose, Hpt, (viewpoint_type_projected _ _ _ Hu) in E; simpl; congruence. }
  destruct H as [o o' p' v l (pi & [Hpa Hv] & _) _ _ _ | o o' p' pi v l [Hpa Hv] _ _ _].
  - exact (Hp _ _ _ Hpa Hv).
  - destruct (Hp _ _ _ Hpa Hv) as [E _]; split; [exact E | exact I].
Qed.

(** * Reading back a write *)

(** * Borrows *)

Lemma borrow_at_tys o p k b o' : borrow_at o p k b o' -> state_tys o' = state_tys o.
Proof.
  destruct 1 as [o o' p v l (pi & _ & Hu) _ _ _ | o o' p pi v l _ _ _ Hs].
  - exact (state_updates_tys _ _ _ _ Hu).
  - destruct Hs; [reflexivity | | apply push_abs_tys].
    match goal with Hu : state_updates _ _ _ _ |- _ => exact (state_updates_tys _ _ _ _ Hu) end.
Qed.

Lemma typed_upd_agree Γ l t o w :
  ~ state_contains_loc l o -> (forall x, val_contains_loc x w -> state_contains_loc x o) ->
  val_typed Γ w -> val_typed (upd Γ l t) w.
Proof.
  intros Hn Hw; apply typed_agree; intros x Hx; unfold upd.
  destruct (Nat.eqb_spec x l) as [-> | _]; [exfalso; exact (Hn (Hw _ Hx)) | reflexivity].
Qed.

(** One entry: the state keeps both invariants, the entry fits and is typed
    under a typing that agrees with the old one on every label of [o]. *)
Lemma borrow_at_typed Γ o p k b o' :
  borrow_at o p k b o' -> refs_fit o -> labels_typed Γ o ->
  refs_fit o' /\ entry_fit b /\
  exists Γ', labels_typed Γ' o' /\ entry_typed Γ' b /\
    (forall w, (forall x, val_contains_loc x w -> state_contains_loc x o) -> val_typed Γ w -> val_typed Γ' w).
Proof.
  intros H Hf Ht; destruct H as [o o' p v l (pi & [Hpa Hv] & Hu) Hnb Hnl Hfresh | o o' p pi v l [Hpa Hv] Hnb Hnl Hs].
  - pose proof (labels_typed_upd _ _ (ty_of v) _ Hfresh Ht) as Ht'.
    split; [exact (state_updates_fit _ _ _ _ Hu Hf I) |].
    split; [exact (fp_applies_fit _ _ _ Hv Hf) |].
    exists (upd Γ l (ty_of v)); split; [| split].
    + exact (state_updates_typed _ _ _ _ _ Hu Ht' (upd_eq _ _ _)).
    + simpl; split; [apply upd_eq | exact (fp_applies_typed _ _ _ _ Hv Ht')].
    + intros w Hw; exact (typed_upd_agree _ _ _ _ _ Hfresh Hw).
  - destruct Hs as [pi l0 v0 o | pi v l o o' Hpi Hnl0 Hfresh Hu | pi v l o r i dp2 lk vk Hpi Hnl0 Hfresh Hdp Hk].
    + split; [exact Hf |]; split; [exact I |]; exists Γ; split; [exact Ht |].
      split; [simpl; exact (proj1 (fp_applies_typed _ _ _ _ Hv Ht)) | intros w _ Hw; exact Hw].
    + pose proof (labels_typed_upd _ _ (ty_of v) _ Hfresh Ht) as Ht'.
      split; [exact (state_updates_fit _ _ _ _ Hu Hf (fp_applies_fit _ _ _ Hv Hf)) |].
      split; [exact I |]; exists (upd Γ l (ty_of v)); split; [| split].
      * exact (state_updates_typed _ _ _ _ _ Hu Ht' (conj (upd_eq _ _ _) (fp_applies_typed _ _ _ _ Hv Ht'))).
      * apply upd_eq.
      * intros w Hw; exact (typed_upd_agree _ _ _ _ _ Hfresh Hw).
    + pose proof (labels_typed_upd _ _ (ty_of v) _ Hfresh Ht) as Ht'.
      split.
      { apply (push_abs_fit _ _ Hf); intros e [<- | [<- | []]]; simpl; [split; [reflexivity | exact I] | apply sym_of_fit]. }
      split; [exact I |]; exists (upd Γ l (ty_of v)); split; [| split].
      * apply (push_abs_typed _ _ _ Ht'); intros e [<- | [<- | []]]; simpl.
        -- exact (proj1 (fp_applies_typed _ _ _ _ Hk Ht')).
        -- rewrite ty_of_sym_of; split; [apply upd_eq | apply sym_of_typed].
      * apply upd_eq.
      * intros w Hw; exact (typed_upd_agree _ _ _ _ _ Hfresh Hw).
Qed.

(** The labels of the entry a borrow creates: in the state it leaves, or in
    the content a mutable entry took out of it. *)
Lemma borrow_at_entry_labels o p k b o' :
  borrow_at o p k b o' ->
  forall x, entry_contains_loc x b -> state_contains_loc x o' \/ val_contains_loc x (entry_content b).
Proof.
  intros H x Hx; destruct H as [o o' p v l (pi & _ & Hu) _ _ _ | o o' p pi v l [_ Hv] _ _ Hs].
  - destruct Hx as [-> | Hx]; [left | right; exact Hx].
    exact (SCL _ _ _ _ (state_updates_applies _ _ _ _ Hu) (IsMutLoan _ _)).
  - left; simpl in Hx; subst x.
    destruct Hs as [pi l0 v0 o | pi v l o o' _ _ _ Hu | pi v l o r i dp2 lk vk _ _ _ _ _].
    + exact (SCL _ _ _ _ Hv (IsShrLoan _ _)).
    + exact (SCL _ _ _ _ (state_updates_applies _ _ _ _ Hu) (IsShrLoan _ _)).
    + refine (SCL _ (InAbs 0 1, []) _ _ _ (IsShrLoan _ _)).
      exists (VShrLoan l (sym_of (ty_of v))); split; [reflexivity | constructor].
Qed.

Lemma pop_anon_fit h o : refs_fit (push_anon h o) -> refs_fit o.
Proof. intros Hf x Hx; exact (Hf _ (push_anon_vals _ _ _ Hx)). Qed.

Lemma pop_anon_typed Γ h o : labels_typed Γ (push_anon h o) -> labels_typed Γ o.
Proof. intros Ht x Hx; exact (Ht _ (push_anon_vals _ _ _ Hx)). Qed.

Lemma entry_content_fit b : entry_fit b -> val_fit (entry_content b).
Proof. destruct b; simpl; tauto. Qed.

Lemma entry_content_typed Γ b : entry_typed Γ b -> val_typed Γ (entry_content b).
Proof. destruct b; simpl; tauto. Qed.

Lemma borrow_evals_typed Γ o p V bc o' t :
  borrow_evals o p V bc o' -> refs_fit o -> labels_typed Γ o ->
  place_type o p = Some t -> view_applicable t V ->
  refs_fit o' /\ exists Γ', labels_typed Γ' o' /\ content_fit t bc /\ content_typed Γ' bc.
Proof.
  intros H Hf Ht Hpt Hva; destruct H as [o o' p q k b Hb | o0 o1 o2 p k0 k1 b0 b1 Hb0 Hb1].
  - destruct (borrow_at_fits _ _ _ _ _ _ _ _ Hf Ht Hpt Hva Hb) as [Hft Hfe].
    destruct (borrow_at_typed _ _ _ _ _ _ Hb Hf Ht) as (Hf' & _ & Γ' & Ht' & Hbt & _).
    split; [exact Hf' |]; exists Γ'; split; [exact Ht' | split; [split; assumption | exact Hbt]].
  - destruct Hva as (a & c & ->).
    assert (Hv0 : view_applicable (TPair a c) (SingleView VP0 k0)) by (eexists; reflexivity).
    assert (Hv1 : view_applicable (TPair a c) (SingleView VP1 k1)) by (eexists; reflexivity).
    destruct (borrow_at_fits _ _ _ _ _ _ _ _ Hf Ht Hpt Hv0 Hb0) as [F0 E0].
    destruct (borrow_at_typed _ _ _ _ _ _ Hb0 Hf Ht) as (Hf1 & _ & Γ1 & Ht1 & T0 & _).
    assert (Hpt1 : place_type o1 p = Some (TPair a c))
      by (rewrite (place_type_tys _ _ _ (borrow_at_tys _ _ _ _ _ Hb0)); exact Hpt).
    set (h := entry_content b0) in Hb1.
    pose proof (push_anon_fit _ _ Hf1 (entry_content_fit _ E0)) as Hf1'.
    pose proof (push_anon_typed _ _ _ Ht1 (entry_content_typed _ _ T0)) as Ht1'.
    assert (Hpt1' : place_type (push_anon h o1) p = Some (TPair a c))
      by (rewrite (place_type_tys _ _ _ (push_anon_tys _ _)); exact Hpt1).
    destruct (borrow_at_fits _ _ _ _ _ _ _ _ Hf1' Ht1' Hpt1' Hv1 Hb1) as [F1 E1].
    destruct (borrow_at_typed _ _ _ _ _ _ Hb1 Hf1' Ht1') as (Hf2 & _ & Γ2 & Ht2 & T1 & Hag).
    split; [exact (pop_anon_fit _ _ Hf2) |]; exists Γ2; split; [exact (pop_anon_typed _ _ _ Ht2) |].
    split; [simpl; tauto |].
    simpl; split; [| exact T1].
    refine (Hag (VBorrow TUnit (SingleBorrow VPEpsilon b0)) _ T0).
    intros x Hx; destruct (borrow_at_entry_labels _ _ _ _ _ Hb0 _ (entry_labels_single _ _ _ _ Hx)) as [Hin | Hin].
    + destruct (vals_contains_loc _ _ Hin) as [w [Hw Hc]].
      exact (contains_loc_vals _ _ _ (push_anon_vals _ _ _ Hw) Hc).
    + refine (contains_loc_vals _ _ h _ Hin); unfold state_vals; simpl.
      apply in_or_app; right; left; reflexivity.
Qed.

Lemma op_evals_typed Γ o op v o' :
  op_evals o op v o' -> refs_fit o -> labels_typed Γ o ->
  refs_fit o' /\ labels_typed Γ o' /\ val_fit v /\ val_typed Γ v.
Proof.
  induction 1; intros Hf Ht.
  - destruct H as (pi & [_ Hv] & Hu).
    split; [exact (state_updates_fit _ _ _ _ Hu Hf (bot_of_fit _)) |].
    split; [exact (state_updates_typed _ _ _ _ _ Hu Ht (bot_of_typed _ _)) |].
    split; [exact (fp_applies_fit _ _ _ Hv Hf) | exact (fp_applies_typed _ _ _ _ Hv Ht)].
  - destruct (IHop_evals1 Hf Ht) as (Hf1 & Ht1 & F0 & T0).
    destruct (IHop_evals2 Hf1 Ht1) as (Hf2 & Ht2 & F1 & T1).
    simpl; tauto.
  - simpl; exact (IHop_evals Hf Ht).
  - simpl; exact (IHop_evals Hf Ht).
  - simpl; tauto.
Qed.

Lemma rv_evals_typed Γ o r v o' :
  rv_evals o r v o' -> refs_fit o -> labels_typed Γ o ->
  refs_fit o' /\ exists Γ', labels_typed Γ' o' /\ val_fit v /\ val_typed Γ' v.
Proof.
  destruct 1 as [o op v o' Hop | o o' p V t bc Hpt Hva Hbe]; intros Hf Ht.
  - destruct (op_evals_typed _ _ _ _ _ Hop Hf Ht) as (? & ? & ? & ?); split; [assumption | exists Γ; tauto].
  - exact (borrow_evals_typed _ _ _ _ _ _ _ Hbe Hf Ht Hpt Hva).
Qed.

Lemma assign_val_typed Γ o p v o' :
  assign_val_evals o p v o' -> refs_fit o -> labels_typed Γ o -> val_fit v -> val_typed Γ v ->
  refs_fit o' /\ labels_typed Γ o'.
Proof.
  destruct 1 as [o v p vp o' (pi & [_ Hvp] & Hu) _]; intros Hf Ht Fv Tv.
  split; [apply push_anon_fit | apply push_anon_typed].
  - exact (state_updates_fit _ _ _ _ Hu Hf Fv).
  - exact (fp_applies_fit _ _ _ Hvp Hf).
  - exact (state_updates_typed _ _ _ _ _ Hu Ht Tv).
  - exact (fp_applies_typed _ _ _ _ Hvp Ht).
Qed.

Definition typing_wf (o : state) : Prop := refs_fit o /\ exists Γ, labels_typed Γ o.

Lemma assign_typed o p r o' : assign_evals o p r o' -> typing_wf o -> typing_wf o'.
Proof.
  destruct 1 as [o r v o1 p o' Hr Ha]; intros [Hf [Γ Ht]].
  destruct (rv_evals_typed _ _ _ _ _ Hr Hf Ht) as (Hf1 & Γ1 & Ht1 & Fv & Tv).
  destruct (assign_val_typed _ _ _ _ _ Ha Hf1 Ht1 Fv Tv) as [? ?]; split; [assumption | exists Γ1; assumption].
Qed.

Lemma pop_frame_typed Γ o v o' :
  pop_frame o v o' -> refs_fit o -> labels_typed Γ o ->
  refs_fit o' /\ labels_typed Γ o' /\ val_fit v /\ val_typed Γ v.
Proof.
  destruct 1 as [o fr v vi vl Hfr _ _ _ _]; intros Hf Ht.
  assert (Hin : forall x, In x (state_vals {| frames := fr; anons := vi :: vl :: anons o; abs := abs o |}) -> In x (state_vals o)).
  { intros x Hx; unfold state_vals in *; rewrite Hfr; simpl in *.
    rewrite !in_app_iff in Hx; simpl in Hx; try rewrite !in_app_iff in Hx; rewrite !in_app_iff; tauto. }
  assert (Hv : In v (state_vals o)) by (unfold state_vals; rewrite Hfr; simpl; auto).
  split; [| split; [| split]].
  - intros x Hx; exact (Hf _ (Hin _ Hx)).
  - intros x Hx; exact (Ht _ (Hin _ Hx)).
  - exact (Hf _ Hv).
  - exact (Ht _ Hv).
Qed.

Lemma exit_fn_typed p r r' :
  exit_fn p r r' -> (forall r0 o, r = Finished r0 o -> typing_wf o) ->
  forall r0 o, r' = Finished r0 o -> typing_wf o.
Proof.
  destruct 1 as [p | p o | p v o o1 o2 Hpop Ha]; intros H r0 o' E; try discriminate.
  - injection E as <- <-; exact (H _ _ eq_refl).
  - injection E as <- <-; destruct (H _ _ eq_refl) as [Hf [Γ Ht]].
    destruct (pop_frame_typed _ _ _ _ Hpop Hf Ht) as (Hf1 & Ht1 & Fv & Tv).
    destruct (assign_val_typed _ _ _ _ _ Ha Hf1 Ht1 Fv Tv); split; [assumption | exists Γ; assumption].
Qed.

Definition res_wf (R : list stmt_res) : Prop :=
  forall r o, In (Finished r o) R -> typing_wf o.

