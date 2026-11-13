(*! [refs_fit] survives every refinement step and every reorganisation of
    views LLBC+: no rule writes a reference whose annotation disagrees with
    its entries. *)

From Stdlib Require Import List Permutation Relations.Relation_Operators.
Require Import Mechanization.semantics.views.combined.PlusSemantics.
Require Import Mechanization.proofs.views.symbolic.operations.ValueOperations.
Require Import Mechanization.proofs.views.spec.StateWF.
Require Import Mechanization.proofs.views.combined.PlusSemantics.
Require Import Mechanization.semantics.common.data.Base Mechanization.proofs.common.lib Mechanization.proofs.common.operations.CommonOperations.
Require Import Mechanization.proofs.views.combined.FreshLabel.
Require Import Mechanization.proofs.views.combined.Relabel.
Import ListNotations.

(** * Values *)

Lemma content_fit_entry t bc q b :
  content_fit t bc -> vp_applies q bc b -> entry_fits t q b /\ entry_fit b.
Proof. intros H He; inversion He; subst; simpl in H; tauto. Qed.

Lemma content_fit_update t bc q b b' bc' :
  content_fit t bc -> vp_applies q bc b -> borrow_updates q bc b' bc' ->
  entry_fits t q b' -> entry_fit b' -> content_fit t bc'.
Proof. intros H He Hb Hf Hf'; destruct Hb; inversion He; subst; simpl in *; tauto. Qed.

Lemma borrow_updates_old q bc b' bc' : borrow_updates q bc b' bc' -> exists b, vp_applies q bc b.
Proof. destruct 1; eexists; constructor. Qed.

Lemma fit_dp dp v x : dp_applies dp v x -> val_fit v -> val_fit x.
Proof.
  induction 1; simpl; try tauto.
  intro Hv; apply IHdp_applies; exact (proj2 (content_fit_entry _ _ _ _ Hv H)).
Qed.

Lemma val_updates_fit dp v w v' : val_updates dp v w v' -> val_fit v -> val_fit w -> val_fit v'.
Proof.
  induction 1; simpl; try tauto.
  intros Hv Hw.
  destruct (content_fit_entry _ _ _ _ Hv H) as [Hft Hfe]; simpl in Hft, Hfe.
  apply (content_fit_update _ _ _ _ _ _ Hv H H1); simpl; [| exact (IHval_updates Hfe Hw)].
  rewrite Hft, (val_updates_ty _ _ _ _ H0); reflexivity.
Qed.

Lemma no_locs_fit v : val_has_no_locs v -> val_fit v.
Proof.
  induction v; simpl; intro Hn; auto.
  - split.
    + apply IHv1; intros l Hc; inversion Hc; subst; apply (Hn l); econstructor; [apply DPPair0; eassumption | eassumption].
    + apply IHv2; intros l Hc; inversion Hc; subst; apply (Hn l); econstructor; [apply DPPair1; eassumption | eassumption].
  - apply IHv; intros l Hc; inversion Hc; subst; apply (Hn l); econstructor; [apply DPLeft; eassumption | eassumption].
  - apply IHv; intros l Hc; inversion Hc; subst; apply (Hn l); econstructor; [apply DPRight; eassumption | eassumption].
  - apply IHv; intros l1 Hc; inversion Hc; subst; apply (Hn l1); econstructor; [apply DPUnloan; eassumption | eassumption].
  - match goal with |- content_fit _ ?x => rename x into bcv end.
    assert (Hlive : forall q b, vp_applies q bcv b -> match b with BDead _ => True | _ => False end).
    { intros q b He; destruct b as [l a | l u | k]; [| | exact I]; exfalso.
      - apply (Hn l); econstructor; [apply DPNil | apply IsMutEntry; econstructor; exact He].
      - apply (Hn l); econstructor; [apply DPNil | apply IsShrEntry; econstructor; exact He]. }
    destruct bcv as [q b | b1 b2].
    + specialize (Hlive q b (EntrySingle _ _)); destruct b; try contradiction; simpl; tauto.
    + pose proof (Hlive VP0 b1 (EntryDouble0 _ _)); pose proof (Hlive VP1 b2 (EntryDouble1 _ _)).
      destruct b1, b2; try contradiction; simpl; tauto.
Qed.

Lemma sym_of_fit t : val_fit (sym_of t).
Proof. induction t; simpl; auto. Qed.

Lemma bot_of_fit t : val_fit (bot_of t).
Proof. induction t; simpl; auto. Qed.

Lemma dead_fit t bc : all_dead bc = true -> val_fit (VBorrow t bc).
Proof. destruct bc as [q b | b0 b1]; [destruct b | destruct b0, b1]; simpl; try discriminate; tauto. Qed.

Lemma strip_outer_loans_fit v :
  no_mut_loans v -> no_borrows v -> no_bottoms v -> val_fit (strip_outer_loans v).
Proof.
  intros Hsm Hsb Hsn; rewrite (strip_outer_loans_total_eq v Hsm Hsb Hsn); clear Hsm Hsb Hsn.
 induction v; simpl; auto using sym_of_fit. 
Qed.

Lemma relabel_fit l0 l1 : forall v, val_fit v -> val_fit (relabel_val l0 l1 v).
Proof.
  apply (val_ind_mut (fun v => val_fit v -> val_fit (relabel_val l0 l1 v))
           (fun b => entry_fit b -> entry_fit (relabel_entry (relabel_val l0 l1) l0 l1 b) /\
                     forall t q, entry_fits t q b -> entry_fits t q (relabel_entry (relabel_val l0 l1) l0 l1 b))
           (fun bc => forall t, content_fit t bc ->
              content_fit t (match bc with
                             | SingleBorrow q b => SingleBorrow q (relabel_entry (relabel_val l0 l1) l0 l1 b)
                             | DoubleBorrow b0 b1 =>
                                 DoubleBorrow (relabel_entry (relabel_val l0 l1) l0 l1 b0)
                                              (relabel_entry (relabel_val l0 l1) l0 l1 b1)
                             end))); simpl; try tauto.
  - intros t b IH H; exact (IH t H).
  - intros l a Ha Hf; split; [exact (Ha Hf) | intros t q E; rewrite relabel_val_ty; exact E].
  - intros q b Hb t [Hft Hfe]; destruct (Hb Hfe) as [H1 H2]; split; [exact (H2 t q Hft) | exact H1].
  - intros b0 Hb0 b1 Hb1 t (F0 & F1 & E0 & E1).
    destruct (Hb0 E0) as [A0 B0], (Hb1 E1) as [A1 B1]; repeat split; auto.
Qed.

Lemma end_elem_fit e e' : end_elem e e' -> val_fit e -> val_fit e'.
Proof.
  destruct 1 as [t b b' He]; destruct He; simpl; intros [Hf _]; split; auto.
  - rewrite ty_of_sym_of; exact Hf.
  - apply sym_of_fit.
Qed.

Lemma to_abs_fit : forall v a, to_abs v a -> forall r e, In r a -> In e r -> val_fit e.
Proof.
  apply (to_abs_mut (fun v a _ => forall r e, In r a -> In e r -> val_fit e)
           (fun b a _ => forall r e, In r a -> In e r -> val_fit e)
           (fun bc a _ => forall r e, In r a -> In e r -> val_fit e)); simpl.
  - intros _ _ r e [].
  - intros; eauto.
  - intros l t r e [<- | []] [<- | []]; exact I.
  - intros l c Hn r e [<- | []] [<- | []]; exact (no_locs_fit _ Hn).
  - intros vl al _ IHl vr ar _ IHr r e Hr; apply in_app_or in Hr as [Hr | Hr]; eauto.
  - intros; eauto.
  - intros l t r e [<- | []] [<- | []]; simpl; split; reflexivity || exact I.
  - intros l v va _ _ _ IH r e [<- | []] [<- | Hin].
    + simpl; split; [reflexivity | exact I].
    + apply in_concat in Hin as [r' [Hr' He]]; eauto.
  - intros _ r e [].
  - intros; eauto.
  - intros b0 b1 a0 a1 _ IH0 _ IH1 r e Hr; apply in_app_or in Hr as [Hr | Hr]; eauto.
Qed.

Lemma merge_abs_in : forall a0 a1 a, merge_abs a0 a1 a -> forall e, In e a -> In e a0 \/ In e a1.
Proof.
  intros a0 a1 a Hm; induction Hm as [a0 a1 | l t a0 a1 a Hm IH | l w t a0 a1 a Hin0 Hm IH]; intros e Hin.
  - apply in_app_or; exact Hin.
  - destruct (IH e Hin) as [Hx | Hx]; [left | right]; right; exact Hx.
  - destruct (IH e Hin) as [Hx | Hx]; [left; exact Hx | right; right; exact Hx].
Qed.

(** * States *)

Lemma fp_applies_fit fp o x : fp_applies fp o x -> refs_fit o -> val_fit x.
Proof. intros [b [Hg Hd]] Hf; exact (fit_dp _ _ _ Hd (Hf _ (state_get_va_in _ _ _ Hg))). Qed.

Lemma state_updates_fit fp o w o' : state_updates fp o w o' -> refs_fit o -> val_fit w -> refs_fit o'.
Proof.
  intros (b & b' & Hg & Hv & Hs) Hf Hw x Hx.
  destruct (state_set_va_vals _ _ _ _ _ Hs Hx) as [Hin | ->]; [exact (Hf _ Hin) |].
  exact (val_updates_fit _ _ _ _ Hv (Hf _ (state_get_va_in _ _ _ Hg)) Hw).
Qed.

(** Writing an entry that fits wherever the old one did. *)
Lemma state_updates_entry_fit fea o b b' o' :
  fea_applies fea o b -> state_updates_entry fea o b' o' -> refs_fit o ->
  (forall t q, entry_fits t q b -> entry_fits t q b') -> entry_fit b' -> refs_fit o'.
Proof.
  intros Ha Hu Hf Hfits Hfe.
  destruct (fea_applies_inv _ _ _ Ha) as (t & bc & Hfp & He).
  destruct (state_updates_entry_inv _ _ _ _ Hu) as (t2 & bc2 & bc' & Hfp2 & Hb & Hup).
  pose proof (fp_applies_det _ _ _ _ Hfp2 Hfp) as E; injection E as -> ->; clear Hfp2.
  apply (state_updates_fit _ _ _ _ Hup Hf); simpl.
  pose proof (fp_applies_fit _ _ _ Hfp Hf) as Hc; simpl in Hc.
  destruct (content_fit_entry _ _ _ _ Hc He) as [Hft _].
  exact (content_fit_update _ _ _ _ _ _ Hc He Hb (Hfits _ _ Hft) Hfe).
Qed.

Lemma give_back_fit fp w o v o' : give_back fp w o v o' -> refs_fit o -> val_fit v -> refs_fit o'.
Proof.
  destruct 1 as [fp w o v o' _ _ Hu | v e FR an ahd ahd' atl abtl _].
  - exact (state_updates_fit _ _ _ _ Hu).
  - intros Hf _ x Hx; apply Hf; unfold state_vals in *; simpl in *.
    apply in_app_or in Hx as [Hx | Hx]; [apply in_or_app; left; exact Hx |].
    apply in_app_or in Hx as [Hx | Hx]; [apply in_or_app; right; apply in_or_app; left; exact Hx |].
    apply in_or_app; right; apply in_or_app; right.
    rewrite concat_app in *; simpl in *.
    apply in_app_or in Hx as [Hx | Hx]; apply in_or_app; [left; exact Hx | right].
    apply in_app_or in Hx as [Hx | Hx]; apply in_or_app; [left | right; exact Hx].
    apply in_app_or in Hx as [Hx | Hx]; apply in_or_app; [left; exact Hx | right; right; exact Hx].
Qed.

Lemma push_anon_fit v o : refs_fit o -> val_fit v -> refs_fit (push_anon v o).
Proof.
  intros Hf Hv x Hx; unfold state_vals in Hx; simpl in Hx.
  apply in_app_or in Hx as [Hx | [<- | Hx]]; [| exact Hv |]; apply Hf; unfold state_vals.
  - apply in_or_app; left; exact Hx.
  - apply in_or_app; right; apply in_app_or in Hx as [Hx | Hx]; apply in_or_app; [left | right]; exact Hx.
Qed.

Lemma push_abs_fit a o : refs_fit o -> (forall e, In e a -> val_fit e) -> refs_fit (push_abs a o).
Proof.
  intros Hf Ha x Hx; unfold state_vals in Hx; simpl in Hx.
  apply in_app_or in Hx as [Hx | Hx]; [apply Hf; apply in_or_app; left; exact Hx |].
  apply in_app_or in Hx as [Hx | Hx]; [apply Hf; apply in_or_app; right; apply in_or_app; left; exact Hx |].
  apply in_app_or in Hx as [Hx | Hx]; [exact (Ha _ Hx) |].
  apply Hf; apply in_or_app; right; apply in_or_app; right; exact Hx.
Qed.

(** States with the same frames whose anons and abstraction elements are
    among the old ones, or fit. *)
Lemma refs_fit_parts fr an ab an' ab' :
  refs_fit {| frames := fr; anons := an; abs := ab |} ->
  (forall x, In x an' -> In x an \/ val_fit x) ->
  (forall x, In x (concat ab') -> In x (concat ab) \/ val_fit x) ->
  refs_fit {| frames := fr; anons := an'; abs := ab' |}.
Proof.
  intros Hf Han Hab x Hx; unfold state_vals in Hx; simpl in Hx.
  apply in_app_or in Hx as [Hx | Hx]; [apply Hf; apply in_or_app; left; exact Hx |].
  apply in_app_or in Hx as [Hx | Hx].
  - destruct (Han _ Hx) as [Hin | Hv]; [| exact Hv].
    apply Hf; apply in_or_app; right; apply in_or_app; left; exact Hin.
  - destruct (Hab _ Hx) as [Hin | Hv]; [| exact Hv].
    apply Hf; apply in_or_app; right; apply in_or_app; right; exact Hin.
Qed.

(** * The steps *)

Lemma replace_entries_at_fit feas olds news o o' :
  replace_entries_at feas olds news o o' ->
  Forall2 (fun b b' => (forall t q, entry_fits t q b -> entry_fits t q b') /\ entry_fit b') olds news ->
  refs_fit o -> refs_fit o'.
Proof.
  induction 1; intros H2 Hf; [exact Hf |].
  inversion H2 as [| ? ? ? ? [Hft Hfe] H2']; subst.
  exact (state_updates_entry_fit _ _ _ _ _ H0 H1 (IHreplace_entries_at H2' Hf) Hft Hfe).
Qed.

Lemma le1_refs_fit o o' : le1 o o' -> refs_fit o -> refs_fit o'.
Proof.
  intros H Hf; destruct H.
  (* LeToAbs *)
  - apply (refs_fit_parts _ _ _ _ _ Hf).
    + intros x Hx; left; right; exact Hx.
    + intros x Hx; rewrite concat_app in Hx; apply in_app_or in Hx as [Hx | Hx]; [| left; exact Hx].
      right; apply in_concat in Hx as [r [Hr He]]; exact (to_abs_fit _ _ H _ _ Hr He).
  (* LeToSymbolic *)
  - exact (state_updates_fit _ _ _ _ H0 Hf I).
  (* LeMoveValue *)
  - apply push_anon_fit; [exact (state_updates_fit _ _ _ _ H0 Hf I) | exact (fp_applies_fit _ _ _ H Hf)].
  (* LeMoveEntry *)
  - destruct (fea_applies_inv _ _ _ H1) as (t & bc & Hfp & He).
    pose proof (proj2 (content_fit_entry _ _ _ _ (fp_applies_fit _ _ _ Hfp Hf) He)) as Hv.
    apply push_anon_fit; [exact (state_updates_entry_fit _ _ _ _ _ H1 H2 Hf (fun _ _ _ => I) I) |].
    simpl; split; [reflexivity | exact Hv].
  (* LeMergeAbs *)
  - apply (refs_fit_parts _ _ _ _ _ Hf); [intros x Hx; left; exact Hx |].
    intros x Hx; left; simpl in *; apply in_app_or in Hx as [Hx | Hx]; [| rewrite app_assoc; apply in_or_app; right; exact Hx].
    rewrite app_assoc; apply in_or_app; left; apply in_or_app.
    exact (merge_abs_in _ _ _ H _ Hx).
  (* LeReborrowMutBorrow *)
  - apply push_anon_fit.
    + apply (state_updates_entry_fit _ _ _ _ _ H0 H1 Hf); [intros t q E; exact E |].
      destruct (fea_applies_inv _ _ _ H0) as (t & bc & Hfp & He).
      pose proof (fp_applies_fit _ _ _ Hfp Hf) as Hc; exact (proj2 (content_fit_entry _ _ _ _ Hc He)).
    + simpl; split; [reflexivity | exact I].
  (* LeEndSharedLoan *)
  - apply (give_back_fit _ _ _ _ _ H0 Hf).
    exact (fp_applies_fit _ _ _ (give_back_applies _ _ _ _ _ H0) Hf).
  (* LeReborrowSharedBorrow *)
  - apply push_abs_fit.
    + destruct H4 as [feas Hr]; apply (replace_entries_at_fit _ _ _ _ _ Hr); [| exact Hf].
      clear; induction n; simpl; constructor; [split; [intros t q E; exact E | exact I] | exact IHn].
    + intros e [<- | [<- | []]]; simpl; [split; [reflexivity | exact I] | apply strip_outer_loans_fit; assumption].
  (* LePermAbs *)
  - apply (refs_fit_parts _ _ _ _ _ Hf); [intros x Hx; left; exact Hx |].
    intros x Hx; left; apply in_concat in Hx as [r [Hr Hx]]; apply in_concat; exists r;
      split; [exact (Permutation_in _ (Permutation_sym H) Hr) | exact Hx].
  (* LePermInAbs *)
  - apply (refs_fit_parts _ _ _ _ _ Hf); [intros x Hx; left; exact Hx |].
    intros x Hx; left; simpl in *; apply in_app_or in Hx as [Hx | Hx]; apply in_or_app;
      [left; exact (Permutation_in _ (Permutation_sym H) Hx) | right; exact Hx].
  (* LePermAnons *)
  - apply (refs_fit_parts _ _ _ _ _ Hf); [| intros x Hx; left; exact Hx].
    intros x Hx; left; exact (Permutation_in _ (Permutation_sym H) Hx).
  (* LeAbsDropCoveredBorrow *)
  - apply (refs_fit_parts _ _ _ _ _ Hf); [intros x Hx; left; exact Hx |].
    intros x Hx; left; simpl in *; right; exact Hx.
  (* LeEmptyAbs *)
  - apply (refs_fit_parts _ _ _ _ _ Hf); intros x Hx; left; exact Hx.
  (* LeAnonValue *)
  - exact (push_anon_fit _ _ Hf (bot_of_fit _)).
  (* LeAnonDead *)
  - match goal with E : all_dead _ = true |- _ => exact (push_anon_fit _ _ Hf (dead_fit _ _ E)) end.
  (* LeFreshSharedBorrow *)
  - apply (push_anon_fit _ _ Hf); simpl; split; [reflexivity | exact I].
  (* LeRename *)
  - intros x Hx; rewrite state_vals_relabel in Hx.
    apply in_map_iff in Hx as [y [<- Hy]]; exact (relabel_fit _ _ _ (Hf _ Hy)).
Qed.

Lemma env_reorg_refs_fit o o' : env_reorg o o' -> refs_fit o -> refs_fit o'.
Proof.
  intros H Hf; destruct H.
  (* ReorgEndShrLoan *)
  - match goal with Hg : give_back _ _ _ _ _ |- _ =>
      exact (give_back_fit _ _ _ _ _ Hg Hf (fp_applies_fit _ _ _ (give_back_applies _ _ _ _ _ Hg) Hf)) end.
  (* ReorgEndShrEntry *)
  - match goal with Ha : fea_applies _ _ _, Hu : state_updates_entry _ _ _ _ |- _ =>
      exact (state_updates_entry_fit _ _ _ _ _ Ha Hu Hf (fun _ _ _ => I) I) end.
  (* ReorgEndMutEntry *)
  - match goal with Ha : fea_applies _ _ (BMut _ ?v), Hg : give_back _ _ _ _ _, Hu : state_updates_entry _ _ _ _ |- _ =>
      destruct (fea_applies_inv _ _ _ Ha) as (t & bc & Hfp & He);
      pose proof (proj2 (content_fit_entry _ _ _ _ (fp_applies_fit _ _ _ Hfp Hf) He)) as Hv;
      destruct (state_updates_entry_inv _ _ _ _ Hu) as (t2 & bc2 & bc' & Hfp2 & Hb & Hup);
      apply (give_back_fit _ _ _ _ _ Hg); [| exact Hv];
      apply (state_updates_fit _ _ _ _ Hup Hf); simpl;
      pose proof (fp_applies_fit _ _ _ Hfp2 Hf) as Hc; simpl in Hc;
      destruct (borrow_updates_old _ _ _ _ Hb) as [b0 Hb0] end.
    exact (content_fit_update _ _ _ _ _ _ Hc Hb0 Hb I I).
  (* ReorgDropDead *)
  - match goal with Hu : state_updates _ _ _ _ |- _ => exact (state_updates_fit _ _ _ _ Hu Hf (bot_of_fit _)) end.
  (* ReorgEndAbstraction *)
  - apply (refs_fit_parts _ _ _ _ _ Hf).
    + intros x Hx; apply in_app_or in Hx as [Hx | Hx]; [| left; exact Hx].
      right; unfold end_abstraction in *.
      destruct (Forall2_In_r _ _ _ _ H Hx) as [e [He Hee]].
      apply (end_elem_fit _ _ Hee), Hf; unfold state_vals; simpl.
      apply in_or_app; right; apply in_or_app; right; rewrite concat_app; simpl.
      apply in_or_app; right; apply in_or_app; left; exact He.
    + intros x Hx; left; rewrite !concat_app in *; simpl in *.
      apply in_app_or in Hx as [Hx | Hx]; apply in_or_app; [left; exact Hx | right; apply in_or_app; right].
      exact Hx.
Qed.

