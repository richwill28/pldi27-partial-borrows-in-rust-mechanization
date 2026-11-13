(*! A label typing [Γ] survives every reorganisation of views LLBC+, and
    every refinement step up to a change of [Γ]: [LeReborrowMutBorrow] and
    [LeReborrowSharedBorrow] extend it at their fresh label, [LeRename]
    composes it with the swap. *)

From Stdlib Require Import List Permutation Relations.Relation_Operators PeanoNat.
Require Import Mechanization.semantics.views.combined.PlusSemantics.
Require Import Mechanization.proofs.views.symbolic.operations.ValueOperations.
Require Import Mechanization.proofs.views.spec.StateWF.
Require Import Mechanization.proofs.views.combined.PlusSemantics.
Require Import Mechanization.proofs.views.invariants.RefsFit.
Require Import Mechanization.semantics.common.data.Base Mechanization.proofs.common.lib Mechanization.proofs.common.operations.CommonOperations.
Require Export Mechanization.proofs.views.combined.Relabel.
Require Import Mechanization.proofs.views.combined.FreshLabel.
Import ListNotations.

Definition upd (Γ : loc -> ty) (l : loc) (t : ty) : loc -> ty :=
  fun x => if Nat.eqb x l then t else Γ x.

Lemma upd_eq Γ l t : upd Γ l t l = t.
Proof. unfold upd; rewrite Nat.eqb_refl; reflexivity. Qed.

(** * Values *)

Lemma content_typed_entry Γ bc q b : content_typed Γ bc -> vp_applies q bc b -> entry_typed Γ b.
Proof. intros H He; inversion He; subst; simpl in H; tauto. Qed.

Lemma content_typed_update Γ bc q b' bc' :
  content_typed Γ bc -> borrow_updates q bc b' bc' -> entry_typed Γ b' -> content_typed Γ bc'.
Proof. intros H Hb Hb'; destruct Hb; simpl in *; tauto. Qed.

Lemma typed_dp Γ dp v x : dp_applies dp v x -> val_typed Γ v -> val_typed Γ x.
Proof.
  induction 1; simpl; try tauto.
  intro Hv; apply IHdp_applies; exact (proj2 (content_typed_entry _ _ _ _ Hv H)).
Qed.

Lemma val_updates_typed Γ dp v w v' : val_updates dp v w v' -> val_typed Γ v -> val_typed Γ w -> val_typed Γ v'.
Proof.
  induction 1; simpl; try tauto.
  - intros [E Hv] Hw; split; [rewrite (val_updates_ty _ _ _ _ H); exact E | exact (IHval_updates Hv Hw)].
  - intros Hv Hw.
    destruct (content_typed_entry _ _ _ _ Hv H) as [E Hvo].
    apply (content_typed_update _ _ _ _ _ Hv H1); simpl.
    split; [rewrite (val_updates_ty _ _ _ _ H0); exact E | exact (IHval_updates Hvo Hw)].
Qed.

Lemma sym_of_typed Γ t : val_typed Γ (sym_of t).
Proof. induction t; simpl; auto. Qed.

Lemma bot_of_typed Γ t : val_typed Γ (bot_of t).
Proof. induction t; simpl; auto. Qed.

Lemma dead_typed Γ t bc : all_dead bc = true -> val_typed Γ (VBorrow t bc).
Proof. destruct bc as [q b | b0 b1]; [destruct b | destruct b0, b1]; simpl; try discriminate; tauto. Qed.

Lemma strip_outer_loans_typed Γ v :
  no_mut_loans v -> no_borrows v -> no_bottoms v -> val_typed Γ (strip_outer_loans v).
Proof.
  intros Hsm Hsb Hsn; rewrite (strip_outer_loans_total_eq v Hsm Hsb Hsn); clear Hsm Hsb Hsn.
 induction v; simpl; auto using sym_of_typed. 
Qed.

Lemma relabel_typed Γ l0 l1 :
  forall v, val_typed Γ v -> val_typed (fun x => Γ (ren l0 l1 x)) (relabel_val l0 l1 v).
Proof.
  apply (val_ind_mut
           (fun v => val_typed Γ v -> val_typed (fun x => Γ (ren l0 l1 x)) (relabel_val l0 l1 v))
           (fun b => entry_typed Γ b ->
                     entry_typed (fun x => Γ (ren l0 l1 x)) (relabel_entry (relabel_val l0 l1) l0 l1 b))
           (fun bc => content_typed Γ bc ->
              content_typed (fun x => Γ (ren l0 l1 x))
                (match bc with
                 | SingleBorrow q b => SingleBorrow q (relabel_entry (relabel_val l0 l1) l0 l1 b)
                 | DoubleBorrow b0 b1 =>
                     DoubleBorrow (relabel_entry (relabel_val l0 l1) l0 l1 b0)
                                  (relabel_entry (relabel_val l0 l1) l0 l1 b1)
                 end)));
    simpl; intros; rewrite ?ren_ren, ?relabel_val_ty; tauto.
Qed.

(** Two typings that agree on the labels of a value type it alike. *)
Lemma typed_agree Γ Γ' :
  forall v, (forall x, val_contains_loc x v -> Γ x = Γ' x) -> val_typed Γ v -> val_typed Γ' v.
Proof.
  apply (val_ind_mut
           (fun v => (forall x, val_contains_loc x v -> Γ x = Γ' x) -> val_typed Γ v -> val_typed Γ' v)
           (fun b => (forall x, entry_contains_loc x b -> Γ x = Γ' x) -> entry_typed Γ b -> entry_typed Γ' b)
           (fun bc => (forall q b x, vp_applies q bc b -> entry_contains_loc x b -> Γ x = Γ' x) ->
                      content_typed Γ bc -> content_typed Γ' bc)); simpl.
  - tauto.
  - intros a IHa b IHb Hg [Ha Hb]; split.
    + apply IHa; [intros x Hc; apply Hg; inversion Hc; subst; econstructor; [apply DPPair0; eassumption | eassumption] | exact Ha].
    + apply IHb; [intros x Hc; apply Hg; inversion Hc; subst; econstructor; [apply DPPair1; eassumption | eassumption] | exact Hb].
  - intros a IHa t Hg Ha; apply IHa; [intros x Hc; apply Hg; inversion Hc; subst; econstructor; [apply DPLeft; eassumption | eassumption] | exact Ha].
  - intros t a IHa Hg Ha; apply IHa; [intros x Hc; apply Hg; inversion Hc; subst; econstructor; [apply DPRight; eassumption | eassumption] | exact Ha].
  - tauto.
  - intros l t Hg E; rewrite <- (Hg l (VCL _ _ _ _ (DPNil _) (IsMutLoan _ _))); exact E.
  - intros l a IHa Hg [E Ha]; split.
    + rewrite <- (Hg l (VCL _ _ _ _ (DPNil _) (IsShrLoan _ _))); exact E.
    + apply IHa; [intros x Hc; apply Hg; inversion Hc; subst; econstructor; [apply DPUnloan; eassumption | eassumption] | exact Ha].
  - intros t bc IH Hg Hc; apply IH; [| exact Hc].
    intros q b x He Hx; exact (Hg x (entry_contains_in t _ _ _ _ He Hx)).
  - tauto.
  - tauto.
  - intros l a IHa Hg [E Ha]; split.
    + rewrite <- (Hg l (or_introl eq_refl)); exact E.
    + apply IHa; [intros x Hc; exact (Hg x (or_intror Hc)) | exact Ha].
  - intros l u Hg E; rewrite <- (Hg l eq_refl); exact E.
  - tauto.
  - intros q b IH Hg Hb; apply IH; [intros x Hx; exact (Hg q b x (EntrySingle _ _) Hx) | exact Hb].
  - intros b0 IH0 b1 IH1 Hg [H0 H1]; split.
    + apply IH0; [intros x Hx; exact (Hg _ _ x (EntryDouble0 _ _) Hx) | exact H0].
    + apply IH1; [intros x Hx; exact (Hg _ _ x (EntryDouble1 _ _) Hx) | exact H1].
Qed.

Lemma typed_upd_fresh Γ l t v : ~ val_contains_loc l v -> val_typed Γ v -> val_typed (upd Γ l t) v.
Proof.
  intros Hn; apply typed_agree; intros x Hx; unfold upd.
  destruct (Nat.eqb_spec x l) as [-> | _]; [contradiction | reflexivity].
Qed.

Lemma end_elem_typed Γ e e' : end_elem e e' -> val_typed Γ e -> val_typed Γ e'.
Proof.
  destruct 1 as [t b b' He]; destruct He; simpl; [| tauto].
  intros [E _]; rewrite ty_of_sym_of; split; [exact E | apply sym_of_typed].
Qed.

Lemma to_abs_typed Γ : forall v a, to_abs v a -> val_typed Γ v -> forall r e, In r a -> In e r -> val_typed Γ e.
Proof.
  apply (to_abs_mut (fun v a _ => val_typed Γ v -> forall r e, In r a -> In e r -> val_typed Γ e)
           (fun b a _ => entry_typed Γ b -> forall r e, In r a -> In e r -> val_typed Γ e)
           (fun bc a _ => content_typed Γ bc -> forall r e, In r a -> In e r -> val_typed Γ e)); simpl.
  - intros _ _ _ r e [].
  - intros v v' t a [-> | ->] _ IH Hv; exact (IH Hv).
  - intros l t E r e [<- | []] [<- | []]; exact E.
  - intros l c _ H r e [<- | []] [<- | []]; exact H.
  - intros vl al Tl IHvl vr ar Tr IHvr [Hvl Hvr] r e Hin; apply in_app_or in Hin as [Hin | Hin]; eauto.
  - intros t bc a _ IH Hc; exact (IH Hc).
  - intros l t E r e [<- | []] [<- | []]; exact E.
  - intros l v va _ _ _ IH [E Hv] r e [<- | []] [<- | Hin].
    + simpl; split; [exact E | exact I].
    + apply in_concat in Hin as [r' [Hr' He]]; exact (IH Hv r' e Hr' He).
  - intros _ _ r e [].
  - intros q b a _ IH Hb; exact (IH Hb).
  - intros b0 b1 a0 a1 T0 IH0 T1 IH1 [H0 H1] r e Hr; apply in_app_or in Hr as [Hr | Hr]; eauto.
Qed.

(** * States *)

Lemma labels_typed_upd Γ l t o : ~ state_contains_loc l o -> labels_typed Γ o -> labels_typed (upd Γ l t) o.
Proof. intros Hn Ht w Hw; exact (typed_upd_fresh _ _ _ _ (fresh_vals _ _ _ Hn Hw) (Ht w Hw)). Qed.

Lemma fp_applies_typed Γ fp o x : fp_applies fp o x -> labels_typed Γ o -> val_typed Γ x.
Proof. intros [b [Hg Hd]] Ht; exact (typed_dp _ _ _ _ Hd (Ht _ (state_get_va_in _ _ _ Hg))). Qed.

Lemma state_updates_typed Γ fp o w o' :
  state_updates fp o w o' -> labels_typed Γ o -> val_typed Γ w -> labels_typed Γ o'.
Proof.
  intros (b & b' & Hg & Hv & Hs) Ht Hw x Hx.
  destruct (state_set_va_vals _ _ _ _ _ Hs Hx) as [Hin | ->]; [exact (Ht _ Hin) |].
  exact (val_updates_typed _ _ _ _ _ Hv (Ht _ (state_get_va_in _ _ _ Hg)) Hw).
Qed.

Lemma state_updates_entry_typed Γ fea o b' o' :
  state_updates_entry fea o b' o' -> labels_typed Γ o -> entry_typed Γ b' -> labels_typed Γ o'.
Proof.
  intros Hu Ht Hb'.
  destruct (state_updates_entry_inv _ _ _ _ Hu) as (t & bc & bc' & Hfp & Hb & Hup).
  apply (state_updates_typed _ _ _ _ _ Hup Ht); simpl.
  exact (content_typed_update _ _ _ _ _ (fp_applies_typed _ _ _ _ Hfp Ht) Hb Hb').
Qed.

Lemma push_anon_typed Γ v o : labels_typed Γ o -> val_typed Γ v -> labels_typed Γ (push_anon v o).
Proof.
  intros Ht Hv x Hx; unfold state_vals in Hx; simpl in Hx.
  apply in_app_or in Hx as [Hx | [<- | Hx]]; [| exact Hv |]; apply Ht; unfold state_vals.
  - apply in_or_app; left; exact Hx.
  - apply in_or_app; right; apply in_app_or in Hx as [Hx | Hx]; apply in_or_app; [left | right]; exact Hx.
Qed.

Lemma push_abs_typed Γ a o : labels_typed Γ o -> (forall e, In e a -> val_typed Γ e) -> labels_typed Γ (push_abs a o).
Proof.
  intros Ht Ha x Hx; unfold state_vals in Hx; simpl in Hx.
  apply in_app_or in Hx as [Hx | Hx]; [apply Ht; apply in_or_app; left; exact Hx |].
  apply in_app_or in Hx as [Hx | Hx]; [apply Ht; apply in_or_app; right; apply in_or_app; left; exact Hx |].
  apply in_app_or in Hx as [Hx | Hx]; [exact (Ha _ Hx) |].
  apply Ht; apply in_or_app; right; apply in_or_app; right; exact Hx.
Qed.

Lemma labels_typed_parts Γ fr an ab an' ab' :
  labels_typed Γ {| frames := fr; anons := an; abs := ab |} ->
  (forall x, In x an' -> In x an \/ val_typed Γ x) ->
  (forall x, In x (concat ab') -> In x (concat ab) \/ val_typed Γ x) ->
  labels_typed Γ {| frames := fr; anons := an'; abs := ab' |}.
Proof.
  intros Ht Han Hab x Hx; unfold state_vals in Hx; simpl in Hx.
  apply in_app_or in Hx as [Hx | Hx]; [apply Ht; apply in_or_app; left; exact Hx |].
  apply in_app_or in Hx as [Hx | Hx].
  - destruct (Han _ Hx) as [Hin | Hv]; [| exact Hv].
    apply Ht; apply in_or_app; right; apply in_or_app; left; exact Hin.
  - destruct (Hab _ Hx) as [Hin | Hv]; [| exact Hv].
    apply Ht; apply in_or_app; right; apply in_or_app; right; exact Hin.
Qed.

Lemma give_back_typed Γ fp w o v o' : give_back fp w o v o' -> labels_typed Γ o -> val_typed Γ v -> labels_typed Γ o'.
Proof.
  destruct 1 as [fp w o v o' _ _ Hu | v e FR an ahd ahd' atl abtl _].
  - exact (state_updates_typed _ _ _ _ _ Hu).
  - intros Ht _; apply (labels_typed_parts _ _ _ _ _ _ Ht); [intros x Hx; left; exact Hx |].
    intros x Hx; left; rewrite !concat_app in *; simpl in *; rewrite !in_app_iff in *; simpl in *.
    tauto.
Qed.

Lemma replace_entries_at_typed Γ feas olds news o o' :
  replace_entries_at feas olds news o o' -> Forall (entry_typed Γ) news ->
  labels_typed Γ o -> labels_typed Γ o'.
Proof.
  induction 1; intros Hn Ht; [exact Ht |].
  inversion Hn; subst.
  exact (state_updates_entry_typed _ _ _ _ _ H1 (IHreplace_entries_at H5 Ht) H4).
Qed.

(** * The steps *)

Lemma state_contains_typed Γ v o : state_contains v o -> labels_typed Γ o -> val_typed Γ v.
Proof. intros [fp H] Ht; exact (fp_applies_typed _ _ _ _ H Ht). Qed.

Lemma fea_typed Γ fea o b : fea_applies fea o b -> labels_typed Γ o -> entry_typed Γ b.
Proof.
  intros Ha Ht; destruct (fea_applies_inv _ _ _ Ha) as (t & bc & Hfp & He).
  exact (content_typed_entry _ _ _ _ (fp_applies_typed _ _ _ _ Hfp Ht) He).
Qed.

Lemma env_reorg_typed Γ o o' : env_reorg o o' -> labels_typed Γ o -> labels_typed Γ o'.
Proof.
  intros H Ht; destruct H.
  (* ReorgEndShrLoan *)
  - match goal with Hg : give_back _ _ _ _ _ |- _ =>
      exact (give_back_typed _ _ _ _ _ _ Hg Ht (proj2 (fp_applies_typed _ _ _ _ (give_back_applies _ _ _ _ _ Hg) Ht))) end.
  (* ReorgEndShrEntry *)
  - match goal with Hu : state_updates_entry _ _ _ _ |- _ =>
      exact (state_updates_entry_typed _ _ _ _ _ Hu Ht I) end.
  (* ReorgEndMutEntry *)
  - match goal with Ha : fea_applies _ _ (BMut _ ?v), Hg : give_back _ _ _ _ _, Hu : state_updates_entry _ _ _ _ |- _ =>
      pose proof (proj2 (fea_typed _ _ _ _ Ha Ht)) as Hv;
      exact (give_back_typed _ _ _ _ _ _ Hg (state_updates_entry_typed _ _ _ _ _ Hu Ht I) Hv) end.
  (* ReorgDropDead *)
  - match goal with Hu : state_updates _ _ _ _ |- _ => exact (state_updates_typed _ _ _ _ _ Hu Ht (bot_of_typed _ _)) end.
  (* ReorgEndAbstraction *)
  - apply (labels_typed_parts _ _ _ _ _ _ Ht).
    + intros x Hx; apply in_app_or in Hx as [Hx | Hx]; [| left; exact Hx].
      right; unfold end_abstraction in *.
      destruct (Forall2_In_r _ _ _ _ H Hx) as [e [He Hee]].
      apply (end_elem_typed _ _ _ Hee), Ht; unfold state_vals; simpl.
      apply in_or_app; right; apply in_or_app; right; rewrite concat_app; simpl.
      apply in_or_app; right; apply in_or_app; left; exact He.
    + intros x Hx; left; rewrite !concat_app in *; simpl in *.
      apply in_app_or in Hx as [Hx | Hx]; apply in_or_app; [left; exact Hx | right; apply in_or_app; right].
      exact Hx.
Qed.

Lemma le1_typed Γ o o' : le1 o o' -> labels_typed Γ o -> exists Γ', labels_typed Γ' o'.
Proof.
  intros H Ht; destruct H.
  (* LeToAbs *)
  - exists Γ; apply (labels_typed_parts _ _ _ _ _ _ Ht).
    + intros x Hx; left; right; exact Hx.
    + intros x Hx; rewrite concat_app in Hx; apply in_app_or in Hx as [Hx | Hx]; [| left; exact Hx].
      right; apply in_concat in Hx as [r [Hr He]].
      refine (to_abs_typed _ _ _ H _ _ _ Hr He).
      apply Ht; unfold state_vals; apply in_or_app; right; apply in_or_app; left; simpl; left; reflexivity.
  (* LeToSymbolic *)
  - exists Γ; exact (state_updates_typed _ _ _ _ _ H0 Ht I).
  (* LeMoveValue *)
  - exists Γ; apply push_anon_typed; [exact (state_updates_typed _ _ _ _ _ H0 Ht I) | exact (fp_applies_typed _ _ _ _ H Ht)].
  (* LeMoveEntry *)
  - exists Γ; apply push_anon_typed; [exact (state_updates_entry_typed _ _ _ _ _ H2 Ht I) | simpl; exact (fea_typed _ _ _ _ H1 Ht)].
  (* LeMergeAbs *)
  - exists Γ; apply (labels_typed_parts _ _ _ _ _ _ Ht); [intros x Hx; left; exact Hx |].
    intros x Hx; left; simpl in *; apply in_app_or in Hx as [Hx | Hx]; [| rewrite app_assoc; apply in_or_app; right; exact Hx].
    rewrite app_assoc; apply in_or_app; left; apply in_or_app.
    exact (merge_abs_in _ _ _ H _ Hx).
  (* LeReborrowMutBorrow *)
  - exists (upd Γ l1 (ty_of v)).
    pose proof (labels_typed_upd _ _ (ty_of v) _ H Ht) as Ht'.
    destruct (fea_typed _ _ _ _ H0 Ht') as [E0 _].
    apply push_anon_typed.
    + apply (state_updates_entry_typed _ _ _ _ _ H1 Ht'); simpl; split; [apply upd_eq | exact (proj2 (fea_typed _ _ _ _ H0 Ht'))].
    + simpl; split; [exact E0 | apply upd_eq].
  (* LeEndSharedLoan *)
  - exists Γ; exact (give_back_typed _ _ _ _ _ _ H0 Ht (proj2 (fp_applies_typed _ _ _ _ (give_back_applies _ _ _ _ _ H0) Ht))).
  (* LeReborrowSharedBorrow *)
  - exists (upd Γ l1 (ty_of v)).
    pose proof (labels_typed_upd _ _ (ty_of v) _ H Ht) as Ht'.
    destruct (state_contains_typed _ _ _ H3 Ht') as [E0 _].
    apply push_abs_typed.
    + destruct H4 as [feas Hr]; apply (replace_entries_at_typed _ _ _ _ _ _ Hr); [| exact Ht'].
      clear; induction n; simpl; constructor; [apply upd_eq | exact IHn].
    + intros e [<- | [<- | []]]; simpl; [exact E0 |].
      split; [rewrite ty_of_strip_outer_loans; apply upd_eq | apply strip_outer_loans_typed; assumption].
  (* LePermAbs *)
  - exists Γ; apply (labels_typed_parts _ _ _ _ _ _ Ht); [intros x Hx; left; exact Hx |].
    intros x Hx; left; apply in_concat in Hx as [r [Hr Hx]]; apply in_concat; exists r;
      split; [exact (Permutation_in _ (Permutation_sym H) Hr) | exact Hx].
  (* LePermInAbs *)
  - exists Γ; apply (labels_typed_parts _ _ _ _ _ _ Ht); [intros x Hx; left; exact Hx |].
    intros x Hx; left; simpl in *; apply in_app_or in Hx as [Hx | Hx]; apply in_or_app;
      [left; exact (Permutation_in _ (Permutation_sym H) Hx) | right; exact Hx].
  (* LePermAnons *)
  - exists Γ; apply (labels_typed_parts _ _ _ _ _ _ Ht); [| intros x Hx; left; exact Hx].
    intros x Hx; left; exact (Permutation_in _ (Permutation_sym H) Hx).
  (* LeAbsDropCoveredBorrow *)
  - exists Γ; apply (labels_typed_parts _ _ _ _ _ _ Ht); [intros x Hx; left; exact Hx |].
    intros x Hx; left; simpl in *; right; exact Hx.
  (* LeEmptyAbs *)
  - exists Γ; apply (labels_typed_parts _ _ _ _ _ _ Ht); intros x Hx; left; exact Hx.
  (* LeAnonValue *)
  - exists Γ; exact (push_anon_typed _ _ _ Ht (bot_of_typed _ _)).
  (* LeAnonDead *)
  - exists Γ; match goal with E : all_dead _ = true |- _ => exact (push_anon_typed _ _ _ Ht (dead_typed _ _ _ E)) end.
  (* LeFreshSharedBorrow *)
  - exists Γ; apply (push_anon_typed _ _ _ Ht); simpl.
    exact (proj1 (state_contains_typed _ _ _ H Ht)).
  (* LeRename *)
  - exists (fun x => Γ (ren l0 l1 x)); intros x Hx; rewrite state_vals_relabel in Hx.
    apply in_map_iff in Hx as [y [<- Hy]]; exact (relabel_typed _ _ _ _ (Ht _ Hy)).
Qed.

