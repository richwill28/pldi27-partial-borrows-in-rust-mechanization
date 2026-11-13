(*! Five of vanilla's eight invariants along views LLBC+ steps, one lemma
    per invariant and kind of step.  A property that only rules out some
    leaf values, as [sym_pair_free] does, holds of every top-level value
    along every step ([snob]).  The three label invariants are in
    Endpoints.v. *)

From Stdlib Require Import List Permutation Relations.Relation_Operators.
Require Import Mechanization.semantics.views.combined.PlusSemantics.
Require Import Mechanization.proofs.views.spec.StateWF.
Require Import Mechanization.proofs.views.combined.PlusSemantics.
Require Import Mechanization.proofs.views.common.operations.ViewsOperations.
Require Import Mechanization.proofs.views.symbolic.operations.ValueOperations.
Require Import Mechanization.proofs.views.invariants.RefsFit.
Require Import Mechanization.proofs.views.invariants.LabelsTyped.
Require Import Mechanization.proofs.views.invariants.TypingEval.
Require Import Mechanization.proofs.views.invariants.StateLabels.
Require Import Mechanization.proofs.views.invariants.Endpoints.
Require Import Mechanization.semantics.common.data.Base Mechanization.proofs.common.lib Mechanization.proofs.common.operations.CommonOperations.
Require Import Mechanization.proofs.views.combined.FreshLabel.
Import ListNotations.

Definition leafy (sv : val) : Prop :=
  match sv with VPair _ _ | VLeft _ _ | VRight _ _ | VShrLoan _ _ | VBorrow _ _ => False | _ => True end.

(** No subvalue of [v] is [B]. *)
Definition nob (B : val -> Prop) (v : val) : Prop := forall dq sv, dp_applies dq v sv -> ~ B sv.

Definition entry_nob (B : val -> Prop) (b : borrow_entry) : Prop := forall l v, b = BMut l v -> nob B v.

(** * Properties of every top-level value *)

Section All.
Variable P : val -> Prop.

Definition sall (o : state) : Prop := forall y, In y (state_vals o) -> P y.

Lemma sall_get va o v : sall o -> state_get_va va o = Some v -> P v.
Proof. intros H Hg; exact (H _ (state_get_va_in _ _ _ Hg)). Qed.

Lemma pop_frame_sall o v o' : pop_frame o v o' -> sall o -> sall o' /\ P v.
Proof.
  destruct 1 as [o fr v vi vl Hfr _ _ _ _]; intro Hs; split.
  - intros y Hy; apply Hs; unfold state_vals in *; rewrite Hfr; simpl in *.
    rewrite !in_app_iff in Hy; simpl in Hy; try rewrite !in_app_iff in Hy; rewrite !in_app_iff; tauto.
  - apply Hs; unfold state_vals; rewrite Hfr; simpl; auto.
Qed.

Lemma sall_set va v o o' : state_set_va va v o o' -> sall o -> P v -> sall o'.
Proof. intros Hs Ho Hv y Hy; destruct (state_set_va_vals _ _ _ _ _ Hs Hy) as [Hy' | ->]; [exact (Ho _ Hy') | exact Hv]. Qed.

Lemma sall_push_anon v o : sall o -> P v -> sall (push_anon v o).
Proof.
  intros Hf Hv x Hx; unfold state_vals in Hx; simpl in Hx.
  apply in_app_or in Hx as [Hx | [<- | Hx]]; [| exact Hv |]; apply Hf; unfold state_vals.
  - apply in_or_app; left; exact Hx.
  - apply in_or_app; right; apply in_app_or in Hx as [Hx | Hx]; apply in_or_app; [left | right]; exact Hx.
Qed.

Lemma sall_pop_anon v o : sall (push_anon v o) -> sall o.
Proof. intros H x Hx; exact (H _ (push_anon_vals _ _ _ Hx)). Qed.

Lemma sall_push_abs a o : sall o -> (forall e, In e a -> P e) -> sall (push_abs a o).
Proof.
  intros Hf Ha x Hx; unfold state_vals in Hx; simpl in Hx.
  apply in_app_or in Hx as [Hx | Hx]; [apply Hf; apply in_or_app; left; exact Hx |].
  apply in_app_or in Hx as [Hx | Hx]; [apply Hf; apply in_or_app; right; apply in_or_app; left; exact Hx |].
  apply in_app_or in Hx as [Hx | Hx]; [exact (Ha _ Hx) |].
  apply Hf; apply in_or_app; right; apply in_or_app; right; exact Hx.
Qed.

Lemma sall_parts fr an ab an' ab' :
  sall {| frames := fr; anons := an; abs := ab |} ->
  (forall x, In x an' -> In x an \/ P x) ->
  (forall x, In x (concat ab') -> In x (concat ab) \/ P x) ->
  sall {| frames := fr; anons := an'; abs := ab' |}.
Proof.
  intros Hf Han Hab x Hx; unfold state_vals in Hx; simpl in Hx.
  apply in_app_or in Hx as [Hx | Hx]; [apply Hf; apply in_or_app; left; exact Hx |].
  apply in_app_or in Hx as [Hx | Hx].
  - destruct (Han _ Hx) as [Hin | Hv]; [| exact Hv].
    apply Hf; apply in_or_app; right; apply in_or_app; left; exact Hin.
  - destruct (Hab _ Hx) as [Hin | Hv]; [| exact Hv].
    apply Hf; apply in_or_app; right; apply in_or_app; right; exact Hin.
Qed.

Lemma sall_drop_elem FR an ahd a_hd e a_tl atl :
  sall {| frames := FR; anons := an; abs := ahd ++ [a_hd ++ [e] ++ a_tl] ++ atl |} ->
  sall {| frames := FR; anons := an; abs := ahd ++ [a_hd ++ a_tl] ++ atl |}.
Proof.
  intros Hf x Hx; apply Hf; unfold state_vals in *; simpl in *.
  apply in_app_or in Hx as [Hx | Hx]; [apply in_or_app; left; exact Hx |].
  apply in_app_or in Hx as [Hx | Hx]; [apply in_or_app; right; apply in_or_app; left; exact Hx |].
  apply in_or_app; right; apply in_or_app; right.
  rewrite concat_app in *; simpl in *.
  apply in_app_or in Hx as [Hx | Hx]; apply in_or_app; [left; exact Hx | right].
  apply in_app_or in Hx as [Hx | Hx]; apply in_or_app; [left | right; exact Hx].
  apply in_app_or in Hx as [Hx | Hx]; apply in_or_app; [left; exact Hx | right; right; exact Hx].
Qed.

Lemma sall_relabel l0 l1 o : (forall v, P v -> P (relabel_val l0 l1 v)) -> sall o -> sall (relabel_state l0 l1 o).
Proof.
  intros Hr Hf x Hx; rewrite state_vals_relabel in Hx.
  apply in_map_iff in Hx as [y [<- Hy]]; exact (Hr _ (Hf _ Hy)).
Qed.

Lemma sall_perm_abs fr an ab ab' : Permutation ab ab' -> sall {| frames := fr; anons := an; abs := ab |} ->
  sall {| frames := fr; anons := an; abs := ab' |}.
Proof.
  intros Hp Hf; apply (sall_parts _ _ _ _ _ Hf); [intros x Hx; left; exact Hx |].
  intros x Hx; left; apply in_concat in Hx as [r [Hr Hx]]; apply in_concat; exists r;
    split; [exact (Permutation_in _ (Permutation_sym Hp) Hr) | exact Hx].
Qed.

Lemma sall_perm_in_abs fr an a a' tl : Permutation a a' -> sall {| frames := fr; anons := an; abs := a :: tl |} ->
  sall {| frames := fr; anons := an; abs := a' :: tl |}.
Proof.
  intros Hp Hf; apply (sall_parts _ _ _ _ _ Hf); [intros x Hx; left; exact Hx |].
  intros x Hx; left; simpl in *; apply in_app_or in Hx as [Hx | Hx]; apply in_or_app;
    [left; exact (Permutation_in _ (Permutation_sym Hp) Hx) | right; exact Hx].
Qed.

Lemma sall_perm_anons fr an an' ab : Permutation an an' -> sall {| frames := fr; anons := an; abs := ab |} ->
  sall {| frames := fr; anons := an'; abs := ab |}.
Proof.
  intros Hp Hf; apply (sall_parts _ _ _ _ _ Hf); [| intros x Hx; left; exact Hx].
  intros x Hx; left; exact (Permutation_in _ (Permutation_sym Hp) Hx).
Qed.

Lemma sall_merge fr an a0 a1 a tl : merge_abs a0 a1 a -> sall {| frames := fr; anons := an; abs := a0 :: a1 :: tl |} ->
  sall {| frames := fr; anons := an; abs := a :: tl |}.
Proof.
  intros Hm Hf; apply (sall_parts _ _ _ _ _ Hf); [intros x Hx; left; exact Hx |].
  intros x Hx; left; simpl in *; apply in_app_or in Hx as [Hx | Hx]; [| rewrite app_assoc; apply in_or_app; right; exact Hx].
  rewrite app_assoc; apply in_or_app; left; apply in_or_app.
  exact (merge_abs_in _ _ _ Hm _ Hx).
Qed.

Lemma sall_end_abstraction a res hd tl an fr :
  Forall2 (fun e e' => P e') a res ->
  sall {| frames := fr; abs := hd ++ [a] ++ tl; anons := an |} ->
  sall {| frames := fr; abs := hd ++ tl; anons := res ++ an |}.
Proof.
  intros H Hf; apply (sall_parts _ _ _ _ _ Hf).
  - intros x Hx; apply in_app_or in Hx as [Hx | Hx]; [| left; exact Hx].
    right; destruct (Forall2_In_r _ _ _ _ H Hx) as [e [_ He]]; exact He.
  - intros x Hx; left; rewrite !concat_app in *; simpl in *.
    apply in_app_or in Hx as [Hx | Hx]; apply in_or_app; [left; exact Hx | right; apply in_or_app; right].
    exact Hx.
Qed.

End All.

Definition snob (B : val -> Prop) (o : state) : Prop := sall (nob B) o.

Section Leaf.
Variable B : val -> Prop.
Hypothesis HB : forall sv, B sv -> leafy sv.

Lemma nob_sub dp v x : dp_applies dp v x -> nob B v -> nob B x.
Proof. intros Hd Hn dq sv Hs; exact (Hn _ _ (dp_applies_app _ _ _ _ _ Hd Hs)). Qed.

Lemma nob_leaf v : leafy v -> ~ B v -> nob B v.
Proof. intros Hl Hn dq sv Hd; destruct Hd; simpl in Hl; try contradiction; exact Hn. Qed.

Lemma nob_pair a b : nob B a -> nob B b -> nob B (VPair a b).
Proof.
  intros Ha Hb dq sv Hd; inversion Hd; subst;
    first [intro Hs; exact (HB _ Hs) | eapply Ha; eassumption | eapply Hb; eassumption].
Qed.

Lemma nob_left a t : nob B a -> nob B (VLeft a t).
Proof. intros Ha dq sv Hd; inversion Hd; subst; first [intro Hs; exact (HB _ Hs) | eapply Ha; eassumption]. Qed.

Lemma nob_right t a : nob B a -> nob B (VRight t a).
Proof. intros Ha dq sv Hd; inversion Hd; subst; first [intro Hs; exact (HB _ Hs) | eapply Ha; eassumption]. Qed.

Lemma nob_shr_loan l a : nob B a -> nob B (VShrLoan l a).
Proof. intros Ha dq sv Hd; inversion Hd; subst; first [intro Hs; exact (HB _ Hs) | eapply Ha; eassumption]. Qed.

Lemma nob_borrow t bc : (forall q b, vp_applies q bc b -> entry_nob B b) -> nob B (VBorrow t bc).
Proof.
  intros He dq sv Hd; inversion Hd as [| | | | | | t' bc' q l v0 sv' dp He' Hd']; subst;
    [intro Hs; exact (HB _ Hs) | exact (He _ _ He' _ _ eq_refl _ _ Hd')].
Qed.

Lemma nob_borrow_inv t bc q b : nob B (VBorrow t bc) -> vp_applies q bc b -> entry_nob B b.
Proof. intros Hn He l v -> dq sv Hd; exact (Hn _ _ (DPUnbor _ _ _ _ _ _ _ He Hd)). Qed.

Lemma nob_dead_ref t bc : all_dead bc = true -> nob B (VBorrow t bc).
Proof. intro E; apply nob_borrow; intros q b He l v ->; destruct (all_dead_no_mut _ _ _ _ E He). Qed.

Lemma val_updates_nob dp v w v' : val_updates dp v w v' -> nob B v -> nob B w -> nob B v'.
Proof.
  induction 1 as [v w _ | v w v' t pi _ IH | v w v' t pi _ IH | v0 v1 w v0' pi _ IH | v0 v1 w v1' pi _ IH
                 | v w v' l pi _ IH | t bc bc_new q pi l v_old w v_new He _ IH Hb]; intros Hv Hw.
  - exact Hw.
  - apply nob_left, IH; [exact (nob_sub _ _ _ (DPLeft _ _ _ _ (DPNil _)) Hv) | exact Hw].
  - apply nob_right, IH; [exact (nob_sub _ _ _ (DPRight _ _ _ _ (DPNil _)) Hv) | exact Hw].
  - apply nob_pair; [apply IH; [exact (nob_sub _ _ _ (DPPair0 _ _ _ _ (DPNil _)) Hv) | exact Hw] |].
    exact (nob_sub _ _ _ (DPPair1 _ _ _ _ (DPNil _)) Hv).
  - apply nob_pair; [exact (nob_sub _ _ _ (DPPair0 _ _ _ _ (DPNil _)) Hv) |].
    apply IH; [exact (nob_sub _ _ _ (DPPair1 _ _ _ _ (DPNil _)) Hv) | exact Hw].
  - apply nob_shr_loan, IH; [exact (nob_sub _ _ _ (DPUnloan _ _ _ _ (DPNil _)) Hv) | exact Hw].
  - apply nob_borrow; intros q' b' He'.
    destruct (borrow_updates_from _ _ _ _ _ _ Hb He') as [-> | Ho].
    + intros l' v' E; injection E as <- <-; apply IH; [exact (nob_borrow_inv _ _ _ _ Hv He _ _ eq_refl) | exact Hw].
    + exact (nob_borrow_inv _ _ _ _ Hv Ho).
Qed.

Lemma fp_applies_nob fp o x : fp_applies fp o x -> snob B o -> nob B x.
Proof. intros [b [Hg Hd]] Hs; exact (nob_sub _ _ _ Hd (Hs _ (state_get_va_in _ _ _ Hg))). Qed.

Lemma fea_applies_nob fea o b : fea_applies fea o b -> snob B o -> entry_nob B b.
Proof.
  intros Ha Hs; destruct (fea_applies_inv _ _ _ Ha) as (t & bc & Hfp & He).
  exact (nob_borrow_inv _ _ _ _ (fp_applies_nob _ _ _ Hfp Hs) He).
Qed.

Lemma state_updates_nob fp o w o' : state_updates fp o w o' -> snob B o -> nob B w -> snob B o'.
Proof.
  intros (b & b' & Hg & Hv & Hs) Ho Hw y Hy.
  destruct (state_set_va_vals _ _ _ _ _ Hs Hy) as [Hy' | ->]; [exact (Ho _ Hy') |].
  exact (val_updates_nob _ _ _ _ Hv (Ho _ (state_get_va_in _ _ _ Hg)) Hw).
Qed.

Lemma state_updates_entry_nob fea o b' o' :
  state_updates_entry fea o b' o' -> snob B o -> entry_nob B b' -> snob B o'.
Proof.
  intros (bv & bv' & Hg & (t & bc & bc' & Hd & Hb & Hu) & Hs) Ho He.
  apply (state_updates_nob (fst fea, fst (snd fea)) o (VBorrow t bc')); [exists bv, bv'; auto | exact Ho |].
  pose proof (nob_sub _ _ _ Hd (Ho _ (state_get_va_in _ _ _ Hg))) as Hr.
  apply nob_borrow; intros q b He'.
  destruct (borrow_updates_from _ _ _ _ _ _ Hb He') as [-> | Hold]; [exact He | exact (nob_borrow_inv _ _ _ _ Hr Hold)].
Qed.

Lemma give_back_nob fp w o v o' : give_back fp w o v o' -> snob B o -> nob B v -> snob B o'.
Proof.
  destruct 1 as [fp w o v o' _ _ Hu | v e FR an ahd ahd' atl abtl _].
  - exact (state_updates_nob _ _ _ _ Hu).
  - intros Hf _; exact (sall_drop_elem _ _ _ _ _ _ _ _ Hf).
Qed.

Lemma push_anon_nob v o : snob B o -> nob B v -> snob B (push_anon v o).
Proof. exact (sall_push_anon _ v o). Qed.

Lemma pop_anon_nob v o : snob B (push_anon v o) -> snob B o.
Proof. exact (sall_pop_anon _ v o). Qed.

Lemma push_abs_nob a o : snob B o -> (forall e, In e a -> nob B e) -> snob B (push_abs a o).
Proof. exact (sall_push_abs _ a o). Qed.

Lemma snob_parts fr an ab an' ab' :
  snob B {| frames := fr; anons := an; abs := ab |} ->
  (forall x, In x an' -> In x an \/ nob B x) ->
  (forall x, In x (concat ab') -> In x (concat ab) \/ nob B x) ->
  snob B {| frames := fr; anons := an'; abs := ab' |}.
Proof. exact (sall_parts _ fr an ab an' ab'). Qed.

Lemma replace_entries_at_nob feas olds news o o' :
  replace_entries_at feas olds news o o' -> Forall (entry_nob B) news -> snob B o -> snob B o'.
Proof.
  induction 1; intros H2 Hf; [exact Hf |].
  inversion H2 as [| ? ? He Hrest]; subst; exact (state_updates_entry_nob _ _ _ _ H1 (IHreplace_entries_at Hrest Hf) He).
Qed.

Section Values.
Hypothesis Hbot : forall t, nob B (bot_of t).
Hypothesis Hsym : forall t, nob B (sym_of t).
Hypothesis Hunit : ~ B VUnit.
Hypothesis Hvb : forall t, ~ B (VBot t).
Hypothesis Hml : forall l t, ~ B (VMutLoan l t).
Hypothesis Hig : forall t, ~ B (VIgnored t).
Hypothesis Hrel : forall l0 l1 sv, B (relabel_val l0 l1 sv) -> B sv.
Hypothesis Hshr : forall v, no_mut_loans v -> no_borrows v -> no_bottoms v -> nob B v -> nob B (strip_outer_loans v).
Hypothesis HtoSym : forall v, (forall ta tb, ty_of v <> TPair ta tb) -> ~ B (VSymbolic (ty_of v)).

Lemma nob_mut_loan l t : nob B (VMutLoan l t).
Proof. apply nob_leaf; [exact I | apply Hml]. Qed.

Lemma nob_shr_ref t q l u : nob B (VBorrow t (SingleBorrow q (BShared l u))).
Proof. apply nob_borrow; intros q' b He; inversion He; subst; intros l' v E; discriminate. Qed.

Lemma to_abs_nob : forall v a, to_abs v a -> nob B v -> forall r e, In r a -> In e r -> nob B e.
Proof.
  apply (to_abs_mut (fun v a _ => nob B v -> forall r e, In r a -> In e r -> nob B e)
           (fun b a _ => entry_nob B b -> forall r e, In r a -> In e r -> nob B e)
           (fun bc a _ => (forall q b, vp_applies q bc b -> entry_nob B b) -> forall r e, In r a -> In e r -> nob B e)).
  - intros ? ? ? r e [].
  - intros v v' t a [-> | ->] ? IH Hn; apply IH;
      [exact (nob_sub _ _ _ (DPLeft _ _ _ _ (DPNil _)) Hn) | exact (nob_sub _ _ _ (DPRight _ _ _ _ (DPNil _)) Hn)].
  - intros l t ? r e [<- | []] [<- | []]; apply nob_mut_loan.
  - intros l c ? Hn r e [<- | []] [<- | []]; exact Hn.
  - intros vl al vr ar ? IHl ? IHr Hn r0 e Hr; apply in_app_or in Hr as [Hr | Hr];
      [apply (IHl (nob_sub _ _ _ (DPPair0 _ _ _ _ (DPNil _)) Hn) r0) | apply (IHr (nob_sub _ _ _ (DPPair1 _ _ _ _ (DPNil _)) Hn) r0)];
      assumption.
  - intros t bc a ? IH Hn; apply IH; intros q b He; exact (nob_borrow_inv _ _ _ _ Hn He).
  - intros l t ? r e [<- | []] [<- | []]; apply nob_shr_ref.
  - intros l v va ? ? ? IH Hn r e [<- | []] [<- | Hin].
    + apply nob_borrow; intros q b He; inversion He; subst; intros l' v' E; injection E as <- <-.
      apply nob_leaf; [exact I | apply Hig].
    + apply in_concat in Hin as [r' [Hr' He]]; exact (IH (Hn _ _ eq_refl) r' e Hr' He).
  - intros ? ? r e [].
  - intros q b a ? IH Hn; apply IH, (Hn q); constructor.
  - intros b0 b1 a0 a1 ? IH0 ? IH1 Hn r e Hr; apply in_app_or in Hr as [Hr | Hr];
      [apply (IH0 (Hn VP0 b0 ltac:(constructor)) r) | apply (IH1 (Hn VP1 b1 ltac:(constructor)) r)]; assumption.
Qed.

Lemma end_elem_nob e e' : end_elem e e' -> nob B e'.
Proof.
  destruct 1 as [t b b' He]; apply nob_borrow; intros q b0 Hq; inversion Hq; subst.
  destruct He; intros l' v' E; [injection E as <- <-; apply Hsym | discriminate].
Qed.

Lemma relabel_nob l0 l1 v : nob B v -> nob B (relabel_val l0 l1 v).
Proof.
  intros Hn dq sv Hd Hs.
  pose proof (dp_relabel l0 l1 _ _ _ Hd) as Hd'; rewrite relabel_val_invol in Hd'.
  apply (Hn _ _ Hd'), (Hrel l0 l1); rewrite relabel_val_invol; exact Hs.
Qed.

Lemma le1_nob o o' : le1 o o' -> snob B o -> snob B o'.
Proof.
  intros H Hf; destruct H.
  (* LeToAbs *)
  - apply (snob_parts _ _ _ _ _ Hf).
    + intros x Hx; left; right; exact Hx.
    + intros x Hx; rewrite concat_app in Hx; apply in_app_or in Hx as [Hx | Hx]; [| left; exact Hx].
      right; apply in_concat in Hx as [r [Hr He]].
      refine (to_abs_nob _ _ H _ _ _ Hr He); apply Hf; unfold state_vals; simpl.
      apply in_or_app; right; left; reflexivity.
  (* LeToSymbolic *)
  - apply (state_updates_nob _ _ _ _ H0 Hf); apply nob_leaf; [exact I | apply HtoSym; assumption].
  (* LeMoveValue *)
  - apply push_anon_nob; [exact (state_updates_nob _ _ _ _ H0 Hf (nob_leaf (VBot _) I (Hvb _))) | exact (fp_applies_nob _ _ _ H Hf)].
  (* LeMoveEntry *)
  - apply push_anon_nob.
    + apply (state_updates_entry_nob _ _ _ _ H2 Hf); intros l' v' E; discriminate E.
    + apply nob_borrow; intros q b He; inversion He; subst; intros l' v' E; injection E as <- <-.
      exact (fea_applies_nob _ _ _ H1 Hf _ _ eq_refl).
  (* LeMergeAbs *)
  - apply (snob_parts _ _ _ _ _ Hf); [intros x Hx; left; exact Hx |].
    intros x Hx; left; simpl in *; apply in_app_or in Hx as [Hx | Hx]; [| rewrite app_assoc; apply in_or_app; right; exact Hx].
    rewrite app_assoc; apply in_or_app; left; apply in_or_app.
    exact (merge_abs_in _ _ _ H _ Hx).
  (* LeReborrowMutBorrow *)
  - apply push_anon_nob.
    + apply (state_updates_entry_nob _ _ _ _ H1 Hf); intros l v' E; injection E as <- <-.
      exact (fea_applies_nob _ _ _ H0 Hf _ _ eq_refl).
    + apply nob_borrow; intros q b He; inversion He; subst; intros l' v' E; injection E as <- <-; apply nob_mut_loan.
  (* LeEndSharedLoan *)
  - apply (give_back_nob _ _ _ _ _ H0 Hf).
    exact (nob_sub _ _ _ (DPUnloan _ _ _ _ (DPNil _)) (fp_applies_nob _ _ _ (give_back_applies _ _ _ _ _ H0) Hf)).
  (* LeReborrowSharedBorrow *)
  - apply push_abs_nob.
    + destruct H4 as [feas Hr]; apply (replace_entries_at_nob _ _ _ _ _ Hr); [| exact Hf].
      apply Forall_forall; intros b Hb; apply repeat_spec in Hb; subst b; intros l' v' E; discriminate.
    + destruct H3 as [fp Hfp]; pose proof (fp_applies_nob _ _ _ Hfp Hf) as Hl.
      intros e [<- | [<- | []]]; [apply nob_shr_ref |].
      apply nob_shr_loan, Hshr; [assumption | assumption | assumption | exact (nob_sub _ _ _ (DPUnloan _ _ _ _ (DPNil _)) Hl)].
  (* LePermAbs *)
  - apply (snob_parts _ _ _ _ _ Hf); [intros x Hx; left; exact Hx |].
    intros x Hx; left; apply in_concat in Hx as [r [Hr Hx]]; apply in_concat; exists r;
      split; [exact (Permutation_in _ (Permutation_sym H) Hr) | exact Hx].
  (* LePermInAbs *)
  - apply (snob_parts _ _ _ _ _ Hf); [intros x Hx; left; exact Hx |].
    intros x Hx; left; simpl in *; apply in_app_or in Hx as [Hx | Hx]; apply in_or_app;
      [left; exact (Permutation_in _ (Permutation_sym H) Hx) | right; exact Hx].
  (* LePermAnons *)
  - apply (snob_parts _ _ _ _ _ Hf); [| intros x Hx; left; exact Hx].
    intros x Hx; left; exact (Permutation_in _ (Permutation_sym H) Hx).
  (* LeAbsDropCoveredBorrow *)
  - apply (snob_parts _ _ _ _ _ Hf); [intros x Hx; left; exact Hx |].
    intros x Hx; left; simpl in *; right; exact Hx.
  (* LeEmptyAbs *)
  - apply (snob_parts _ _ _ _ _ Hf); intros x Hx; left; exact Hx.
  (* LeAnonValue *)
  - exact (push_anon_nob _ _ Hf (Hbot _)).
  (* LeAnonDead *)
  - match goal with E : all_dead _ = true |- _ => exact (push_anon_nob _ _ Hf (nob_dead_ref _ _ E)) end.
  (* LeFreshSharedBorrow *)
  - apply (push_anon_nob _ _ Hf); apply nob_shr_ref.
  (* LeRename *)
  - intros x Hx; rewrite state_vals_relabel in Hx.
    apply in_map_iff in Hx as [y [<- Hy]]; exact (relabel_nob _ _ _ (Hf _ Hy)).
Qed.

Lemma env_reorg_nob o o' : env_reorg o o' -> snob B o -> snob B o'.
Proof.
  intros H Hf; destruct H.
  (* ReorgEndShrLoan *)
  - apply (give_back_nob _ _ _ _ _ H0 Hf).
    exact (nob_sub _ _ _ (DPUnloan _ _ _ _ (DPNil _)) (fp_applies_nob _ _ _ (give_back_applies _ _ _ _ _ H0) Hf)).
  (* ReorgEndShrEntry *)
  - apply (state_updates_entry_nob _ _ _ _ H3 Hf); intros l' v E; discriminate.
  (* ReorgEndMutEntry *)
  - pose proof (state_updates_entry_nob _ _ _ _ H3 Hf ltac:(intros l' v' E; discriminate)) as Hf1.
    exact (give_back_nob _ _ _ _ _ H4 Hf1 (fea_applies_nob _ _ _ H1 Hf _ _ eq_refl)).
  (* ReorgDropDead *)
  - exact (state_updates_nob _ _ _ _ H1 Hf (Hbot _)).
  (* ReorgEndAbstraction *)
  - apply (snob_parts _ _ _ _ _ Hf).
    + intros x Hx; apply in_app_or in Hx as [Hx | Hx]; [| left; exact Hx].
      right; destruct (Forall2_In_r _ _ _ _ H Hx) as [e [_ Hee]]; exact (end_elem_nob _ _ Hee).
    + intros x Hx; left; rewrite !concat_app in *; simpl in *.
      apply in_app_or in Hx as [Hx | Hx]; apply in_or_app; [left; exact Hx | right; apply in_or_app; right].
      exact Hx.
Qed.

Lemma op_evals_nob o op v o' : op_evals o op v o' -> snob B o -> snob B o' /\ nob B v.
Proof.
  induction 1 as [o o' p v (pi & [_ Hfp] & Hu) _ _ | o0 o1 o2 op0 op1 v0 v1 _ IH0 _ IH1
                 | o o' op v t _ IH | o o' op v t _ IH | o]; intro Hf.
  - split; [exact (state_updates_nob _ _ _ _ Hu Hf (Hbot _)) | exact (fp_applies_nob _ _ _ Hfp Hf)].
  - destruct (IH0 Hf) as [Hf1 Hv0]; destruct (IH1 Hf1) as [Hf2 Hv1]; split; [exact Hf2 | apply nob_pair; assumption].
  - destruct (IH Hf) as [Hf1 Hv]; split; [exact Hf1 | apply nob_left; exact Hv].
  - destruct (IH Hf) as [Hf1 Hv]; split; [exact Hf1 | apply nob_right; exact Hv].
  - split; [exact Hf | apply nob_leaf; [exact I | exact Hunit]].
Qed.

Lemma borrow_at_nob o p k b o' : borrow_at o p k b o' -> snob B o -> snob B o' /\ entry_nob B b.
Proof.
  destruct 1 as [o o' p v l (pi & [_ Hfp] & Hu) _ _ _ | o o' p pi v l [_ Hfp] _ _ Hs]; intro Hf.
  - split; [exact (state_updates_nob _ _ _ _ Hu Hf (nob_mut_loan _ _)) |].
    intros l' v' E; injection E as <- <-; exact (fp_applies_nob _ _ _ Hfp Hf).
  - split; [| intros l' v' E; discriminate].
    pose proof (fp_applies_nob _ _ _ Hfp Hf) as Hv.
    destruct Hs as [pi l0 v0 o | pi v l o o' _ _ _ Hu | pi v l o r i dp2 lk vk _ _ _ _ _].
    + exact Hf.
    + exact (state_updates_nob _ _ _ _ Hu Hf (nob_shr_loan _ _ Hv)).
    + apply (push_abs_nob _ _ Hf); intros e [<- | [<- | []]]; [apply nob_shr_ref | apply nob_shr_loan, Hsym].
Qed.

Lemma entry_content_nob b : entry_nob B b -> nob B (entry_content b).
Proof. destruct b; simpl; intro H; [exact (H _ _ eq_refl) | |]; apply nob_leaf; exact I || exact Hunit. Qed.

Lemma borrow_evals_nob o p V bc o' :
  borrow_evals o p V bc o' -> snob B o -> snob B o' /\ forall q b, vp_applies q bc b -> entry_nob B b.
Proof.
  destruct 1 as [o o' p q k b H | o0 o1 o2 p k0 k1 b0 b1 H0 H1]; intro Hf.
  - destruct (borrow_at_nob _ _ _ _ _ H Hf) as [Hf' Hb]; split; [exact Hf' |].
    intros q' b' He; inversion He; subst; exact Hb.
  - destruct (borrow_at_nob _ _ _ _ _ H0 Hf) as [Hf1 Hb0].
    destruct (borrow_at_nob _ _ _ _ _ H1 (push_anon_nob _ _ Hf1 (entry_content_nob _ Hb0))) as [Hf2 Hb1].
    split; [exact (pop_anon_nob _ _ Hf2) |].
    intros q b He; inversion He; subst; assumption.
Qed.

Lemma rv_evals_nob o r v o' : rv_evals o r v o' -> snob B o -> snob B o' /\ nob B v.
Proof.
  destruct 1 as [o op v o' H | o o' p V t bc _ _ H]; intro Hf.
  - exact (op_evals_nob _ _ _ _ H Hf).
  - destruct (borrow_evals_nob _ _ _ _ _ H Hf) as [Hf' He]; split; [exact Hf' | exact (nob_borrow _ _ He)].
Qed.

Lemma assign_val_nob o p v o' : assign_val_evals o p v o' -> snob B o -> nob B v -> snob B o'.
Proof.
  destruct 1 as [o v p vp o' (pi & [_ Hfp] & Hu) _]; intros Hf Hv.
  exact (push_anon_nob _ _ (state_updates_nob _ _ _ _ Hu Hf Hv) (fp_applies_nob _ _ _ Hfp Hf)).
Qed.

Lemma assign_nob o p r o' : assign_evals o p r o' -> snob B o -> snob B o'.
Proof.
  destruct 1 as [o r v o1 p o' Hr Ha]; intro Hf.
  destruct (rv_evals_nob _ _ _ _ Hr Hf) as [Hf1 Hv]; exact (assign_val_nob _ _ _ _ Ha Hf1 Hv).
Qed.

Lemma exit_nob p o o' :
  exit_fn p (Finished RRet o) (Finished RUnit o') -> snob B o -> snob B o'.
Proof.
  inversion 1 as [| | p' v o_end o1 o2 Hpop Ha]; subst; intro Hf.
  destruct (pop_frame_sall _ _ _ _ Hpop Hf) as [Hf1 Hv].
  exact (assign_val_nob _ _ _ _ Ha Hf1 Hv).
Qed.

Lemma call_entry_nob o o1 op v tloc tret :
  op_evals o op v o1 -> snob B o ->
  snob B {| frames := {| locv := bot_of tloc; inv := v; retv := bot_of tret |} :: frames o1;
            anons := anons o1; abs := abs o1 |}.
Proof.
  intros Hop Hf; destruct (op_evals_nob _ _ _ _ Hop Hf) as [Hf1 Hv].
  intros x Hx; unfold state_vals in Hx; simpl in Hx.
  destruct Hx as [<- | [<- | [<- | Hx]]]; [apply Hbot | exact Hv | apply Hbot | apply Hf1; exact Hx].
Qed.

Lemma match_write_nob o o' pi' w t0 t1 :
  (w = VLeft (sym_of t0) t1 \/ w = VRight t0 (sym_of t1)) ->
  state_updates pi' o w o' -> snob B o -> snob B o'.
Proof.
  intros Hw Hu Hf; apply (state_updates_nob _ _ _ _ Hu Hf).
  destruct Hw as [-> | ->]; [apply nob_left | apply nob_right]; apply Hsym.
Qed.

End Values.
End Leaf.

(** * Symbolic leaves of pair type *)

Definition sym_pair (sv : val) : Prop := exists ta tb, sv = VSymbolic (TPair ta tb).

Lemma sym_pair_leafy sv : sym_pair sv -> leafy sv.
Proof. intros (ta & tb & ->); exact I. Qed.

Lemma no_sym_pair_nob w : no_sym_pair w <-> nob sym_pair w.
Proof.
  split.
  - intros H dq sv Hd (ta & tb & ->); exact (H (ex_intro _ dq (ex_intro _ ta (ex_intro _ tb Hd)))).
  - intros H (dq & ta & tb & Hd); exact (H _ _ Hd (ex_intro _ ta (ex_intro _ tb eq_refl))).
Qed.

Lemma sym_pair_free_snob o : sym_pair_free o <-> snob sym_pair o.
Proof.
  split; intros H y Hy; [apply no_sym_pair_nob, H, Hy | apply no_sym_pair_nob, H, Hy].
Qed.

Lemma sp_leaf v : leafy v -> (forall ta tb, v <> VSymbolic (TPair ta tb)) -> nob sym_pair v.
Proof. intros Hl Hn; apply (nob_leaf _ _ Hl); intros (ta & tb & E); exact (Hn ta tb E). Qed.

Lemma sp_bot t : nob sym_pair (bot_of t).
Proof.
  induction t; simpl; try (apply sp_leaf; [exact I | intros ? ? E; discriminate]).
  apply (nob_pair _ sym_pair_leafy); assumption.
Qed.

Lemma sp_sym t : nob sym_pair (sym_of t).
Proof.
  induction t; simpl; try (apply sp_leaf; [exact I | intros ? ? E; discriminate]).
  apply (nob_pair _ sym_pair_leafy); assumption.
Qed.

Lemma sp_rel l0 l1 sv : sym_pair (relabel_val l0 l1 sv) -> sym_pair sv.
Proof. destruct sv; simpl; intros (ta & tb & E); try discriminate; exists ta, tb; exact E. Qed.

Lemma sp_shr v :
  no_mut_loans v -> no_borrows v -> no_bottoms v -> nob sym_pair v -> nob sym_pair (strip_outer_loans v).
Proof.
  intros Hsm Hsb Hsn; rewrite (strip_outer_loans_total_eq v Hsm Hsb Hsn); clear Hsm Hsb Hsn.
  induction v; simpl; intro H; try exact H.
  - apply (nob_pair _ sym_pair_leafy); [apply IHv1 | apply IHv2];
      [exact (nob_sub _ _ _ _ (DPPair0 _ _ _ _ (DPNil _)) H) | exact (nob_sub _ _ _ _ (DPPair1 _ _ _ _ (DPNil _)) H)].
  - apply (nob_left _ sym_pair_leafy), IHv; exact (nob_sub _ _ _ _ (DPLeft _ _ _ _ (DPNil _)) H).
  - apply (nob_right _ sym_pair_leafy), IHv; exact (nob_sub _ _ _ _ (DPRight _ _ _ _ (DPNil _)) H).
  - apply sp_sym.
  - apply IHv; exact (nob_sub _ _ _ _ (DPUnloan _ _ _ _ (DPNil _)) H).
  - apply sp_leaf; [exact I | intros ? ? E; discriminate].
Qed.

Lemma sp_to_sym v : (forall ta tb, ty_of v <> TPair ta tb) -> ~ sym_pair (VSymbolic (ty_of v)).
Proof. intros H (ta & tb & E); injection E as E; exact (H _ _ E). Qed.

Ltac sp_args :=
  first [ exact sym_pair_leafy | exact sp_bot | exact sp_sym | exact sp_rel | exact sp_shr | exact sp_to_sym
        | intros (? & ? & E); discriminate | intros ? (? & ? & E); discriminate | intros ? ? (? & ? & E); discriminate | intros ? (? & ? & E); discriminate ].

Lemma env_reorg_sym_pair_free o o' : env_reorg o o' -> sym_pair_free o -> sym_pair_free o'.
Proof.
  intros H Hw; apply sym_pair_free_snob; eapply (env_reorg_nob sym_pair); try exact H; try sp_args.
  exact (proj1 (sym_pair_free_snob _) Hw).
Qed.

Lemma le1_sym_pair_free o o' : le1 o o' -> sym_pair_free o -> sym_pair_free o'.
Proof.
  intros H Hw; apply sym_pair_free_snob; eapply (le1_nob sym_pair); try exact H; try sp_args.
  exact (proj1 (sym_pair_free_snob _) Hw).
Qed.

Lemma le_sharp_sym_pair_free o o' : le_sharp o o' -> sym_pair_free o -> sym_pair_free o'.
Proof. induction 1; eauto using le1_sym_pair_free. Qed.

Lemma assign_sym_pair_free o p r o' : assign_evals o p r o' -> sym_pair_free o -> sym_pair_free o'.
Proof.
  intros H Hw; apply sym_pair_free_snob; eapply (assign_nob sym_pair); try exact H; try sp_args.
  exact (proj1 (sym_pair_free_snob _) Hw).
Qed.

Lemma exit_sym_pair_free p o o' :
  exit_fn p (Finished RRet o) (Finished RUnit o') -> sym_pair_free o -> sym_pair_free o'.
Proof.
  intros H Hw; apply sym_pair_free_snob; eapply (exit_nob sym_pair); try exact H; try sp_args.
  exact (proj1 (sym_pair_free_snob _) Hw).
Qed.

Lemma call_entry_sym_pair_free o o1 op v tloc tret :
  op_evals o op v o1 -> sym_pair_free o ->
  sym_pair_free {| frames := {| locv := bot_of tloc; inv := v; retv := bot_of tret |} :: frames o1;
                   anons := anons o1; abs := abs o1 |}.
Proof.
  intros H Hw; apply sym_pair_free_snob; eapply (call_entry_nob sym_pair); try exact H; try sp_args.
  exact (proj1 (sym_pair_free_snob _) Hw).
Qed.

Lemma match_write_sym_pair_free o o' pi' w t0 t1 :
  (w = VLeft (sym_of t0) t1 \/ w = VRight t0 (sym_of t1)) ->
  state_updates pi' o w o' -> sym_pair_free o -> sym_pair_free o'.
Proof.
  intros Hw' H Hw; apply sym_pair_free_snob;
    eapply (match_write_nob sym_pair); try exact H; try exact Hw'; try sp_args.
  exact (proj1 (sym_pair_free_snob _) Hw).
Qed.

(** * Shared loans *)

Definition mut_loan (sv : val) : Prop := exists l t, sv = VMutLoan l t.

Lemma mut_loan_leafy sv : mut_loan sv -> leafy sv.
Proof. intros (l & t & ->); exact I. Qed.

Lemma no_mut_loans_nob u : no_mut_loans u <-> nob mut_loan u.
Proof.
  split.
  - intros H dq sv Hd (l & t & ->); exact (H (ex_intro _ dq (ex_intro _ l (ex_intro _ t Hd)))).
  - intros H (dq & l & t & Hd); exact (H _ _ Hd (ex_intro _ l (ex_intro _ t eq_refl))).
Qed.

(** The content of a shared loan: no mutable loan, not itself a shared loan. *)
Definition good_loan (u : val) : Prop := nob mut_loan u /\ forall l2 u', u <> VShrLoan l2 u'.

Definition lw (v : val) : Prop := forall dp l u, dp_applies dp v (VShrLoan l u) -> good_loan u.

Lemma loans_wf_sall o : loans_wf o <-> sall lw o.
Proof.
  split.
  - intros [H1 H2] y Hy dp l u Hd; split; [apply no_mut_loans_nob; exact (H1 _ _ _ _ Hy Hd) | exact (H2 _ _ _ _ Hy Hd)].
  - intros H; split; intros w dp l u Hw Hd; [apply no_mut_loans_nob |]; apply (H _ Hw _ _ _ Hd).
Qed.

Lemma lw_sub dp v x : dp_applies dp v x -> lw v -> lw x.
Proof. intros Hd Hn dq l u Hs; exact (Hn _ _ _ (dp_applies_app _ _ _ _ _ Hd Hs)). Qed.

Lemma lw_leaf v : leafy v -> lw v.
Proof. intros Hl dq l u Hd; inversion Hd; subst; simpl in Hl; contradiction. Qed.

Lemma lw_pair a b : lw a -> lw b -> lw (VPair a b).
Proof. intros Ha Hb dq l u Hd; inversion Hd; subst; [eapply Ha | eapply Hb]; eassumption. Qed.

Lemma lw_left a t : lw a -> lw (VLeft a t).
Proof. intros Ha dq l u Hd; inversion Hd; subst; eapply Ha; eassumption. Qed.

Lemma lw_right t a : lw a -> lw (VRight t a).
Proof. intros Ha dq l u Hd; inversion Hd; subst; eapply Ha; eassumption. Qed.

Lemma lw_shr_loan l a : good_loan a -> lw a -> lw (VShrLoan l a).
Proof. intros Hg Ha dq l' u Hd; inversion Hd; subst; [exact Hg | eapply Ha; eassumption]. Qed.

Lemma lw_borrow t bc : (forall q l v, vp_applies q bc (BMut l v) -> lw v) -> lw (VBorrow t bc).
Proof.
  intros He dq l' u Hd; inversion Hd as [| | | | | | t' bc' q l v0 sv' dp He' Hd']; subst; exact (He _ _ _ He' _ _ _ Hd').
Qed.

Lemma lw_borrow_inv t bc q l v : lw (VBorrow t bc) -> vp_applies q bc (BMut l v) -> lw v.
Proof. intros Hn He dq l' u Hd; exact (Hn _ _ _ (DPUnbor _ _ _ _ _ _ _ He Hd)). Qed.

Lemma lw_root l u : lw (VShrLoan l u) -> good_loan u.
Proof. intro H; exact (H [] l u (DPNil _)). Qed.

Lemma lw_under_loan dp v x : dp_applies dp v x -> In PiUnloan dp -> lw v -> nob mut_loan x.
Proof.
  intros Hd Hin Hv; apply in_split in Hin as (d1 & d2 & ->).
  destruct (dp_applies_split _ _ _ _ Hd) as [w [H1 H2]].
  inversion H2 as [| | | | | v0 ? l ? H3 |]; subst.
  exact (nob_sub _ _ _ _ H3 (proj1 (lw_sub _ _ _ H1 Hv _ _ _ (DPNil _)))).
Qed.

Lemma val_updates_top_shr s pi u w v l u' : val_updates (s :: pi) u w v -> v = VShrLoan l u' -> exists l0 u0, u = VShrLoan l0 u0.
Proof. inversion 1; intro E; try discriminate; eauto. Qed.

Definition last_unloan (dp : direct_path) : Prop := exists d, dp = d ++ [PiUnloan].

Lemma last_unloan_cons s dp : last_unloan dp -> last_unloan (s :: dp).
Proof. intros [d ->]; exists (s :: d); reflexivity. Qed.

Lemma val_updates_lw dp v w v' :
  val_updates dp v w v' -> lw v -> lw w ->
  (In PiUnloan dp -> nob mut_loan w) -> (last_unloan dp -> forall l u, w <> VShrLoan l u) -> lw v'.
Proof.
  induction 1 as [v w _ | v w v' t pi Hu IH | v w v' t pi Hu IH | v0 v1 w v0' pi Hu IH | v0 v1 w v1' pi Hu IH
                 | v w v' l pi Hu IH | t bc bc_new q pi l v_old w v_new He Hu IH Hb]; intros Hv Hw Hin Hlast.
  - exact Hw.
  - apply lw_left, IH; [exact (lw_sub _ _ _ (DPLeft _ _ _ _ (DPNil _)) Hv) | exact Hw | intro I0; apply Hin; right; exact I0
                       | intro L; apply Hlast, last_unloan_cons, L].
  - apply lw_right, IH; [exact (lw_sub _ _ _ (DPRight _ _ _ _ (DPNil _)) Hv) | exact Hw | intro I0; apply Hin; right; exact I0
                        | intro L; apply Hlast, last_unloan_cons, L].
  - apply lw_pair; [| exact (lw_sub _ _ _ (DPPair1 _ _ _ _ (DPNil _)) Hv)].
    apply IH; [exact (lw_sub _ _ _ (DPPair0 _ _ _ _ (DPNil _)) Hv) | exact Hw | intro I0; apply Hin; right; exact I0
              | intro L; apply Hlast, last_unloan_cons, L].
  - apply lw_pair; [exact (lw_sub _ _ _ (DPPair0 _ _ _ _ (DPNil _)) Hv) |].
    apply IH; [exact (lw_sub _ _ _ (DPPair1 _ _ _ _ (DPNil _)) Hv) | exact Hw | intro I0; apply Hin; right; exact I0
              | intro L; apply Hlast, last_unloan_cons, L].
  - pose proof (lw_root _ _ Hv) as [Hm Hn].
    pose proof (lw_sub _ _ _ (DPUnloan _ _ _ _ (DPNil _)) Hv) as Hv'.
    apply lw_shr_loan; [split |].
    + exact (val_updates_nob _ mut_loan_leafy _ _ _ _ Hu Hm (Hin (or_introl eq_refl))).
    + intros l2 u2 E; destruct pi as [| s pi].
      * inversion Hu; subst; exact (Hlast (ex_intro _ [] eq_refl) _ _ eq_refl).
      * destruct (val_updates_top_shr _ _ _ _ _ _ _ Hu E) as (l0 & u0 & ->); exact (Hn _ _ eq_refl).
    + apply IH; [exact Hv' | exact Hw | intro I0; apply Hin; right; exact I0 | intro L; apply Hlast, last_unloan_cons, L].
  - apply lw_borrow; intros q' l' v' He'.
    destruct (borrow_updates_from _ _ _ _ _ _ Hb He') as [E | Ho].
    + injection E as <- <-; apply IH; [exact (lw_borrow_inv _ _ _ _ _ Hv He) | exact Hw | intro I0; apply Hin; right; exact I0
                                       | intro L; apply Hlast, last_unloan_cons, L].
    + exact (lw_borrow_inv _ _ _ _ _ Hv Ho).
Qed.

(** A write that brings no mutable loan and no shared loan, the shape of
    most writes. *)
Definition plain_write (w : val) : Prop := nob mut_loan w /\ forall l u, w <> VShrLoan l u.

Lemma state_updates_lw fp o w o' :
  state_updates fp o w o' -> sall lw o -> lw w ->
  (In PiUnloan (snd fp) -> nob mut_loan w) -> (last_unloan (snd fp) -> forall l u, w <> VShrLoan l u) -> sall lw o'.
Proof.
  intros (b & b' & Hg & Hv & Hs) Ho Hw Hin Hlast.
  apply (sall_set _ _ _ _ _ Hs Ho).
  exact (val_updates_lw _ _ _ _ Hv (sall_get _ _ _ _ Ho Hg) Hw Hin Hlast).
Qed.

Lemma state_updates_lw_plain fp o w o' : state_updates fp o w o' -> sall lw o -> lw w -> plain_write w -> sall lw o'.
Proof. intros Hu Ho Hw [Hm Hs]; apply (state_updates_lw _ _ _ _ Hu Ho Hw); [intros _; exact Hm | intros _; exact Hs]. Qed.

Lemma fp_applies_lw fp o x : fp_applies fp o x -> sall lw o -> lw x.
Proof. intros [b [Hg Hd]] Hs; exact (lw_sub _ _ _ Hd (sall_get _ _ _ _ Hs Hg)). Qed.

Lemma fp_under_loan fp o x : fp_applies fp o x -> In PiUnloan (snd fp) -> sall lw o -> nob mut_loan x.
Proof. intros [b [Hg Hd]] Hin Hs; exact (lw_under_loan _ _ _ Hd Hin (sall_get _ _ _ _ Hs Hg)). Qed.

Definition entry_lw (b : borrow_entry) : Prop := forall l v, b = BMut l v -> lw v.

(** An entry write whose new content is an old entry's, or none. *)
Lemma state_updates_entry_lw fea o b' o' :
  state_updates_entry fea o b' o' -> sall lw o ->
  (forall l v t bc, b' = BMut l v -> fp_applies (fea_path fea) o (VBorrow t bc) -> exists q0 l0, vp_applies q0 bc (BMut l0 v)) ->
  sall lw o'.
Proof.
  intros Hu Ho Hb'.
  destruct (state_updates_entry_inv _ _ _ _ Hu) as (t & bc & bc' & Hfp & Hb & Hup).
  pose proof (fp_applies_lw _ _ _ Hfp Ho) as Hr.
  assert (Hent : forall q l v, vp_applies q bc' (BMut l v) -> exists q0 l0, vp_applies q0 bc (BMut l0 v)).
  { intros q l v Hq; destruct (borrow_updates_from _ _ _ _ _ _ Hb Hq) as [E | Hold]; [| eauto].
    exact (Hb' _ _ _ _ (eq_sym E) Hfp). }
  apply (state_updates_lw _ _ _ _ Hup Ho).
  - apply lw_borrow; intros q l v Hq; destruct (Hent _ _ _ Hq) as (q0 & l0 & Hq0); exact (lw_borrow_inv _ _ _ _ _ Hr Hq0).
  - intro Hin; pose proof (fp_under_loan _ _ _ Hfp Hin Ho) as Hm.
    apply (nob_borrow _ mut_loan_leafy); intros q b0 Hq l v ->; destruct (Hent _ _ _ Hq) as (q0 & l0 & Hq0).
    exact (nob_borrow_inv _ _ _ _ _ Hm Hq0 _ _ eq_refl).
  - intros _ l u E; discriminate.
Qed.

Lemma entry_not_mut_lw fea o b' o' : state_updates_entry fea o b' o' -> sall lw o -> (forall l v, b' <> BMut l v) -> sall lw o'.
Proof. intros Hu Ho Hn; apply (state_updates_entry_lw _ _ _ _ Hu Ho); intros l v t bc E; exfalso; exact (Hn _ _ E). Qed.

Lemma entry_relabel_lw fea o l0 l1 v o' :
  fea_applies fea o (BMut l0 v) -> state_updates_entry fea o (BMut l1 v) o' -> sall lw o -> sall lw o'.
Proof.
  intros Ha Hu Ho; apply (state_updates_entry_lw _ _ _ _ Hu Ho); intros l v' t bc E Hfp; injection E as <- <-.
  destruct (fea_applies_inv _ _ _ Ha) as (t' & bc' & Hfp' & He).
  pose proof (fp_applies_det _ _ _ _ Hfp' Hfp) as E; injection E as -> ->; eauto.
Qed.

Lemma lw_bot t : lw (bot_of t).
Proof. induction t; simpl; try (apply lw_leaf; exact I); apply lw_pair; assumption. Qed.

Lemma lw_sym t : lw (sym_of t).
Proof. induction t; simpl; try (apply lw_leaf; exact I); apply lw_pair; assumption. Qed.

Lemma ml_bot t : nob mut_loan (bot_of t).
Proof.
  induction t; simpl; try (apply nob_leaf; [exact I | intros (? & ? & E); discriminate]).
  apply (nob_pair _ mut_loan_leafy); assumption.
Qed.

Lemma ml_sym t : nob mut_loan (sym_of t).
Proof.
  induction t; simpl; try (apply nob_leaf; [exact I | intros (? & ? & E); discriminate]).
  apply (nob_pair _ mut_loan_leafy); assumption.
Qed.

Lemma plain_bot t : plain_write (bot_of t).
Proof. split; [apply ml_bot | destruct t; intros l u E; discriminate]. Qed.

Lemma plain_sym t : plain_write (sym_of t).
Proof. split; [apply ml_sym | destruct t; intros l u E; discriminate]. Qed.

Lemma plain_leaf v : leafy v -> ~ mut_loan v -> plain_write v.
Proof. intros Hl Hm; split; [exact (nob_leaf _ _ Hl Hm) | intros l u ->; exact Hl]. Qed.

Lemma lw_strip_outer_loans v :
  no_mut_loans v -> no_borrows v -> no_bottoms v -> lw (strip_outer_loans v).
Proof.
  intros Hsm Hsb Hsn; rewrite (strip_outer_loans_total_eq v Hsm Hsb Hsn); clear Hsm Hsb Hsn.
  induction v; simpl; try (apply lw_leaf; exact I); try apply lw_sym; auto.
  - apply lw_pair; assumption.
  - apply lw_left; assumption.
  - apply lw_right; assumption.
Qed.

Lemma ml_strip_outer_loans v :
  no_mut_loans v -> no_borrows v -> no_bottoms v -> nob mut_loan (strip_outer_loans v).
Proof.
  intros Hsm Hsb Hsn; rewrite (strip_outer_loans_total_eq v Hsm Hsb Hsn); clear Hsm Hsb Hsn.
  induction v; simpl; try apply ml_sym; auto.
  all: try (apply nob_leaf; [exact I | intros (? & ? & E); discriminate]).
  - apply (nob_pair _ mut_loan_leafy); assumption.
  - apply (nob_left _ mut_loan_leafy); assumption.
  - apply (nob_right _ mut_loan_leafy); assumption.
Qed.

Lemma lw_shr_ref t q l u : lw (VBorrow t (SingleBorrow q (BShared l u))).
Proof. apply lw_borrow; intros q' l' v He; inversion He. Qed.

Lemma lw_dead_ref t bc : all_dead bc = true -> lw (VBorrow t bc).
Proof. intro E; apply lw_borrow; intros q l v He; destruct (all_dead_no_mut _ _ _ _ E He). Qed.

Lemma lw_relabel l0 l1 v : lw v -> lw (relabel_val l0 l1 v).
Proof.
  intros Hn dq l u Hd.
  pose proof (dp_relabel l0 l1 _ _ _ Hd) as Hd'; rewrite relabel_val_invol in Hd'; simpl in Hd'.
  destruct (Hn _ _ _ Hd') as [Hm Hs]; split.
  - rewrite <- (relabel_val_invol l0 l1 u); apply relabel_nob; [| exact Hm].
    intros a b sv (l' & t & E); destruct sv; simpl in E; try discriminate; do 2 eexists; reflexivity.
  - intros l2 u' ->; exact (Hs _ _ eq_refl).
Qed.

(** ** Paths *)

Lemma pa_no_unloan o pi v p k pi' :
  place_address_aux o pi v p k pi' -> k <> MImm -> ~ In PiUnloan (snd pi) -> ~ In PiUnloan (snd pi').
Proof.
  induction 1; intros Hk Hn; try exact Hn; try congruence;
    apply IHplace_address_aux; try assumption; intro Hc; apply in_push_back in Hc;
    destruct Hc as [Hc | Hc]; first [exact (Hn Hc) | discriminate Hc].
Qed.

Lemma last_push_back s dp : last_unloan (push_back s dp) -> s = PiUnloan.
Proof.
  unfold push_back; intros [d E]; apply app_inj_tail in E as [_ E]; congruence.
Qed.

Lemma fp_last_unloan fp o x : fp_applies fp o x -> last_unloan (snd fp) -> sall lw o -> forall l u, x <> VShrLoan l u.
Proof.
  intros [b [Hg Hd]] [d E] Hs l u ->; rewrite E in Hd.
  destruct (dp_applies_split _ _ _ _ Hd) as [w [H1 H2]].
  inversion H2 as [| | | | | v0 ? l0 ? H3 |]; subst; inversion H3; subst.
  exact (proj2 (lw_sub _ _ _ H1 (sall_get _ _ _ _ Hs Hg) _ _ _ (DPNil _)) _ _ eq_refl).
Qed.

Lemma pa_last_unloan o pi v p k pi' :
  place_address_aux o pi v p k pi' -> sall lw o -> fp_applies pi o v ->
  ~ last_unloan (snd pi) \/ (p <> PNil /\ forall l u, v <> VShrLoan l u) -> ~ last_unloan (snd pi').
Proof.
  induction 1 as [o pi v k | o pi v t p k pi' _ IH | o pi v t p k pi' _ IH | o pi v0 v1 p k pi' _ IH
                 | o pi v0 v1 p k pi' _ IH | o pi v p l pi' Hp _ IH | o pi t bc q l v p k pi' He Hk _ IH
                 | o pi pi' t bc q l u v p pi'' He Hfp _ IH]; intros Hs Ha Hc.
  - destruct Hc as [Hc | [Hc _]]; [exact Hc | contradiction].
  - apply IH; [exact Hs | exact (fp_applies_app _ _ _ _ _ Ha (DPLeft _ _ _ _ (DPNil _))) | left; intro L; discriminate (last_push_back _ _ L)].
  - apply IH; [exact Hs | exact (fp_applies_app _ _ _ _ _ Ha (DPRight _ _ _ _ (DPNil _))) | left; intro L; discriminate (last_push_back _ _ L)].
  - apply IH; [exact Hs | exact (fp_applies_app _ _ _ _ _ Ha (DPPair0 _ _ _ _ (DPNil _))) | left; intro L; discriminate (last_push_back _ _ L)].
  - apply IH; [exact Hs | exact (fp_applies_app _ _ _ _ _ Ha (DPPair1 _ _ _ _ (DPNil _))) | left; intro L; discriminate (last_push_back _ _ L)].
  - apply IH; [exact Hs | exact (fp_applies_app _ _ _ _ _ Ha (DPUnloan _ _ _ _ (DPNil _))) |].
    destruct Hc as [_ | [_ Hn]]; [| exfalso; exact (Hn _ _ eq_refl)].
    right; split; [exact Hp |].
    exact (proj2 (lw_root _ _ (fp_applies_lw _ _ _ Ha Hs))).
  - apply IH; [exact Hs | exact (fp_applies_app _ _ _ _ _ Ha (DPUnbor _ _ _ _ _ _ _ He (DPNil _))) | left; intro L; discriminate (last_push_back _ _ L)].
  - apply IH; [exact Hs | exact Hfp |]; left; intro L; exact (fp_last_unloan _ _ _ Hfp L Hs _ _ eq_refl).
Qed.

Lemma place_address_plain o p k pi :
  place_address o p k pi -> sall lw o -> ~ last_unloan (snd pi) /\ (k <> MImm -> ~ In PiUnloan (snd pi)).
Proof.
  intros [bigv [Hg Hpa]] Hs; split.
  - apply (pa_last_unloan _ _ _ _ _ _ Hpa Hs); [| left; intros [d E]; destruct d; discriminate].
    exists bigv; split; [| constructor]; unfold state_get in Hg; simpl.
    destruct (frames o); [discriminate | simpl; exact Hg].
  - intro Hk; exact (pa_no_unloan _ _ _ _ _ _ Hpa Hk (fun H => H)).
Qed.

(** ** Steps *)

Lemma to_abs_lw : forall v a, to_abs v a -> lw v -> forall r e, In r a -> In e r -> lw e.
Proof.
  apply (to_abs_mut (fun v a _ => lw v -> forall r e, In r a -> In e r -> lw e)
           (fun b a _ => entry_lw b -> forall r e, In r a -> In e r -> lw e)
           (fun bc a _ => (forall q l v, vp_applies q bc (BMut l v) -> lw v) -> forall r e, In r a -> In e r -> lw e)).
  - intros ? ? ? r e [].
  - intros v v' t a [-> | ->] ? IH Hn; apply IH;
      [exact (lw_sub _ _ _ (DPLeft _ _ _ _ (DPNil _)) Hn) | exact (lw_sub _ _ _ (DPRight _ _ _ _ (DPNil _)) Hn)].
  - intros l t ? r e [<- | []] [<- | []]; apply lw_leaf; exact I.
  - intros l c ? Hn r e [<- | []] [<- | []]; exact Hn.
  - intros vl al vr ar ? IHl ? IHr Hn r0 e Hr; apply in_app_or in Hr as [Hr | Hr];
      [apply (IHl (lw_sub _ _ _ (DPPair0 _ _ _ _ (DPNil _)) Hn) r0) | apply (IHr (lw_sub _ _ _ (DPPair1 _ _ _ _ (DPNil _)) Hn) r0)];
      assumption.
  - intros t bc a ? IH Hn; apply IH; intros q l v He; exact (lw_borrow_inv _ _ _ _ _ Hn He).
  - intros l t ? r e [<- | []] [<- | []]; apply lw_shr_ref.
  - intros l v va ? ? ? IH Hn r e [<- | []] [<- | Hin].
    + apply lw_borrow; intros q l' v' He; inversion He; subst; apply lw_leaf; exact I.
    + apply in_concat in Hin as [r' [Hr' He]]; exact (IH (Hn _ _ eq_refl) r' e Hr' He).
  - intros ? ? r e [].
  - intros q b a ? IH Hn; apply IH; intros l v ->; exact (Hn q l v ltac:(constructor)).
  - intros b0 b1 a0 a1 ? IH0 ? IH1 Hn r e Hr; apply in_app_or in Hr as [Hr | Hr];
      [apply (IH0 (fun l v E => Hn VP0 l v ltac:(subst; constructor)) r) | apply (IH1 (fun l v E => Hn VP1 l v ltac:(subst; constructor)) r)];
      assumption.
Qed.

Lemma end_elem_lw e e' : end_elem e e' -> lw e'.
Proof.
  destruct 1 as [t b b' He]; apply lw_borrow; intros q l v Hq; inversion Hq; subst.
  inversion He; subst; apply lw_sym.
Qed.

Lemma give_back_loan_lw fp o l v o' : give_back fp (VShrLoan l v) o v o' -> sall lw o -> sall lw o'.
Proof.
  intros Hg Ho; pose proof (fp_applies_lw _ _ _ (give_back_applies _ _ _ _ _ Hg) Ho) as Hl; pose proof (lw_root _ _ Hl) as [Hm Hn].
  inversion Hg as [fp1 w o1 v1 o1' _ _ Hu | v1 e FR an ahd ahd' atl abtl _]; subst.
  - apply (state_updates_lw _ _ _ _ Hu Ho (lw_sub _ _ _ (DPUnloan _ _ _ _ (DPNil _)) Hl)); intros _; [exact Hm | exact Hn].
  - exact (sall_drop_elem _ _ _ _ _ _ _ _ Ho).
Qed.

Lemma no_loans_plain v : no_loans v -> plain_write v.
Proof.
  intros [Hm Hs]; split; [apply no_mut_loans_nob; exact Hm |].
  intros l u ->; exact (Hs (ex_intro _ [] (ex_intro _ l (ex_intro _ u (DPNil _))))).
Qed.

Lemma give_back_plain_lw fp w o v o' : give_back fp w o v o' -> sall lw o -> lw v -> plain_write v -> sall lw o'.
Proof.
  destruct 1 as [fp w o v o' _ _ Hu | v e FR an ahd ahd' atl abtl _]; intros Ho Hv Hp.
  - exact (state_updates_lw_plain _ _ _ _ Hu Ho Hv Hp).
  - exact (sall_drop_elem _ _ _ _ _ _ _ _ Ho).
Qed.

Lemma env_reorg_lw o o' : env_reorg o o' -> sall lw o -> sall lw o'.
Proof.
  intros H Hf; destruct H.
  (* ReorgEndShrLoan *)
  - exact (give_back_loan_lw _ _ _ _ _ H0 Hf).
  (* ReorgEndShrEntry *)
  - apply (entry_not_mut_lw _ _ _ _ H3 Hf); intros l' v E; discriminate.
  (* ReorgEndMutEntry *)
  - pose proof (entry_not_mut_lw _ _ _ _ H3 Hf ltac:(intros l' v' E; discriminate)) as Hf1.
    destruct (fea_applies_inv _ _ _ H1) as (t & bc & Hfp & He).
    apply (give_back_plain_lw _ _ _ _ _ H4 Hf1); [exact (lw_borrow_inv _ _ _ _ _ (fp_applies_lw _ _ _ Hfp Hf) He) |].
    exact (no_loans_plain _ H2).
  (* ReorgDropDead *)
  - exact (state_updates_lw_plain _ _ _ _ H1 Hf (lw_bot _) (plain_bot _)).
  (* ReorgEndAbstraction *)
  - apply (sall_end_abstraction _ _ _ _ _ _ _ (Forall2_impl _ end_elem_lw H) Hf).
Qed.

Lemma le1_lw o o' : le1 o o' -> sall lw o -> sall lw o'.
Proof.
  intros H Hf; destruct H.
  (* LeToAbs *)
  - apply (sall_parts _ _ _ _ _ _ Hf).
    + intros x Hx; left; right; exact Hx.
    + intros x Hx; rewrite concat_app in Hx; apply in_app_or in Hx as [Hx | Hx]; [| left; exact Hx].
      right; apply in_concat in Hx as [r [Hr He]].
      refine (to_abs_lw _ _ H _ _ _ Hr He); apply Hf; unfold state_vals; simpl.
      apply in_or_app; right; left; reflexivity.
  (* LeToSymbolic *)
  - exact (state_updates_lw_plain _ _ _ _ H0 Hf (lw_leaf (VSymbolic _) I) (plain_leaf (VSymbolic _) I ltac:(intros (? & ? & E); discriminate))).
  (* LeMoveValue *)
  - apply sall_push_anon; [| exact (fp_applies_lw _ _ _ H Hf)].
    exact (state_updates_lw_plain _ _ _ _ H0 Hf (lw_leaf (VBot _) I) (plain_leaf (VBot _) I ltac:(intros (? & ? & E); discriminate))).
  (* LeMoveEntry *)
  - apply sall_push_anon; [exact (entry_not_mut_lw _ _ _ _ H2 Hf (fun l' v' E => ltac:(discriminate E))) |].
    destruct (fea_applies_inv _ _ _ H1) as (t0 & bc0 & Hp & He0).
    apply lw_borrow; intros q l' v' He; inversion He; subst.
    exact (lw_borrow_inv _ _ _ _ _ (fp_applies_lw _ _ _ Hp Hf) He0).
  (* LeMergeAbs *)
  - exact (sall_merge _ _ _ _ _ _ _ H Hf).
  (* LeReborrowMutBorrow *)
  - apply sall_push_anon; [exact (entry_relabel_lw _ _ _ _ _ _ H0 H1 Hf) |].
    apply lw_borrow; intros q l v' He; inversion He; subst; apply (lw_leaf (VMutLoan _ _)); exact I.
  (* LeEndSharedLoan *)
  - exact (give_back_loan_lw _ _ _ _ _ H0 Hf).
  (* LeReborrowSharedBorrow *)
  - apply sall_push_abs.
    + destruct H4 as [feas Hr]; clear H3; revert Hr; generalize (repeat (BShared l0 (ty_of v)) n) as olds.
      assert (Hn : Forall (fun b => forall l v, b <> BMut l v) (repeat (BShared l1 (ty_of v)) n))
        by (apply Forall_forall; intros b Hb; apply repeat_spec in Hb; subst b; intros l v' E; discriminate).
      revert Hn; generalize (repeat (BShared l1 (ty_of v)) n) as news; intros news Hn olds Hr.
      induction Hr as [| feas bs bs' fea b b' o0 o1 o2 Hr IH _ Hu]; [exact Hf |].
      inversion Hn as [| ? ? Hb' Hn']; subst; eapply entry_not_mut_lw; [exact Hu | apply IH; auto | exact Hb'].
    + destruct H3 as [fp Hfp]; pose proof (fp_applies_lw _ _ _ Hfp Hf) as Hl.
      intros e [<- | [<- | []]]; [apply lw_shr_ref |].
      apply lw_shr_loan; [split; [apply ml_strip_outer_loans; assumption | apply strip_outer_loans_not_loan] | apply lw_strip_outer_loans; assumption].
  (* LePermAbs *)
  - exact (sall_perm_abs _ _ _ _ _ H Hf).
  (* LePermInAbs *)
  - exact (sall_perm_in_abs _ _ _ _ _ _ H Hf).
  (* LePermAnons *)
  - exact (sall_perm_anons _ _ _ _ _ H Hf).
  (* LeAbsDropCoveredBorrow *)
  - apply (sall_parts _ _ _ _ _ _ Hf); [intros x Hx; left; exact Hx |].
    intros x Hx; left; simpl in *; right; exact Hx.
  (* LeEmptyAbs *)
  - apply (sall_parts _ _ _ _ _ _ Hf); intros x Hx; left; exact Hx.
  (* LeAnonValue *)
  - exact (sall_push_anon _ _ _ Hf (lw_bot _)).
  (* LeAnonDead *)
  - match goal with E : all_dead _ = true |- _ => exact (sall_push_anon _ _ _ Hf (lw_dead_ref _ _ E)) end.
  (* LeFreshSharedBorrow *)
  - exact (sall_push_anon _ _ _ Hf (lw_shr_ref _ _ _ _)).
  (* LeRename *)
  - exact (sall_relabel _ _ _ _ (lw_relabel _ _) Hf).
Qed.

Lemma read_write_mut_lw o p k v w o' :
  read_write o p k v w o' -> k <> MImm -> sall lw o -> lw w -> sall lw o' /\ lw v.
Proof.
  intros (pi & [Hpa Hfp] & Hu) Hk Ho Hw.
  destruct (place_address_plain _ _ _ _ Hpa Ho) as [Hl Hn].
  split; [| exact (fp_applies_lw _ _ _ Hfp Ho)].
  apply (state_updates_lw _ _ _ _ Hu Ho Hw); intro H; exfalso; [exact (Hn Hk H) | exact (Hl H)].
Qed.

Lemma op_evals_lw o op v o' : op_evals o op v o' -> sall lw o -> sall lw o' /\ lw v.
Proof.
  induction 1 as [o o' p v Hrw _ _ | o0 o1 o2 op0 op1 v0 v1 _ IH0 _ IH1 | o o' op v t _ IH | o o' op v t _ IH | o]; intro Hf.
  - exact (read_write_mut_lw _ _ _ _ _ _ Hrw ltac:(discriminate) Hf (lw_bot _)).
  - destruct (IH0 Hf) as [Hf1 Hv0]; destruct (IH1 Hf1) as [Hf2 Hv1]; split; [exact Hf2 | apply lw_pair; assumption].
  - destruct (IH Hf) as [Hf1 Hv]; split; [exact Hf1 | apply lw_left; exact Hv].
  - destruct (IH Hf) as [Hf1 Hv]; split; [exact Hf1 | apply lw_right; exact Hv].
  - split; [exact Hf | apply lw_leaf; exact I].
Qed.

Lemma borrow_at_lw o p k b o' : borrow_at o p k b o' -> sall lw o -> sall lw o' /\ entry_lw b.
Proof.
  destruct 1 as [o o' p v l Hrw _ _ _ | o o' p pi v l [Hpa Hfp] _ Hnm Hs]; intro Hf.
  - destruct (read_write_mut_lw _ _ _ _ _ _ Hrw ltac:(discriminate) Hf (lw_leaf (VMutLoan _ _) I)) as [Hf' Hv].
    split; [exact Hf' | intros l' v' E; injection E as <- <-; exact Hv].
  - split; [| intros l' v' E; discriminate].
    pose proof (fp_applies_lw _ _ _ Hfp Hf) as Hv.
    destruct Hs as [pi l0 v0 o | pi v l o o' _ Hnl _ Hu | pi v l o r i dp2 lk vk _ _ _ _ _].
    + exact Hf.
    + destruct (place_address_plain _ _ _ _ Hpa Hf) as [Hl _].
      apply (state_updates_lw _ _ _ _ Hu Hf).
      * apply lw_shr_loan; [split; [apply no_mut_loans_nob; exact Hnm | exact Hnl] | exact Hv].
      * intros _; apply (nob_shr_loan _ mut_loan_leafy), no_mut_loans_nob; exact Hnm.
      * intro L; exfalso; exact (Hl L).
    + apply (sall_push_abs _ _ _ Hf); intros e [<- | [<- | []]]; [apply lw_shr_ref |].
      apply lw_shr_loan; [apply plain_sym | apply lw_sym].
Qed.

Lemma borrow_evals_lw o p V bc o' :
  borrow_evals o p V bc o' -> sall lw o -> sall lw o' /\ forall q l v, vp_applies q bc (BMut l v) -> lw v.
Proof.
  destruct 1 as [o o' p q k b H | o0 o1 o2 p k0 k1 b0 b1 H0 H1]; intro Hf.
  - destruct (borrow_at_lw _ _ _ _ _ H Hf) as [Hf' Hb]; split; [exact Hf' |].
    intros q' l v He; inversion He; subst; exact (Hb _ _ eq_refl).
  - destruct (borrow_at_lw _ _ _ _ _ H0 Hf) as [Hf1 Hb0].
    assert (Hc : lw (entry_content b0)) by (destruct b0; simpl; [exact (Hb0 _ _ eq_refl) | apply lw_leaf; exact I | apply lw_leaf; exact I]).
    destruct (borrow_at_lw _ _ _ _ _ H1 (sall_push_anon _ _ _ Hf1 Hc)) as [Hf2 Hb1].
    split; [exact (sall_pop_anon _ _ _ Hf2) |].
    intros q l v He; inversion He; subst; [exact (Hb0 _ _ eq_refl) | exact (Hb1 _ _ eq_refl)].
Qed.

Lemma rv_evals_lw o r v o' : rv_evals o r v o' -> sall lw o -> sall lw o' /\ lw v.
Proof.
  destruct 1 as [o op v o' H | o o' p V t bc _ _ H]; intro Hf.
  - exact (op_evals_lw _ _ _ _ H Hf).
  - destruct (borrow_evals_lw _ _ _ _ _ H Hf) as [Hf' He]; split; [exact Hf' | exact (lw_borrow _ _ He)].
Qed.

Lemma assign_val_lw o p v o' : assign_val_evals o p v o' -> sall lw o -> lw v -> sall lw o'.
Proof.
  destruct 1 as [o v p vp o' Hrw _]; intros Hf Hv.
  destruct (read_write_mut_lw _ _ _ _ _ _ Hrw ltac:(discriminate) Hf Hv) as [Hf' Hp].
  exact (sall_push_anon _ _ _ Hf' Hp).
Qed.

Lemma env_reorg_loans_wf o o' : env_reorg o o' -> loans_wf o -> loans_wf o'.
Proof. intros H Hw; apply loans_wf_sall; exact (env_reorg_lw _ _ H (proj1 (loans_wf_sall _) Hw)). Qed.

Lemma le1_loans_wf o o' : le1 o o' -> loans_wf o -> loans_wf o'.
Proof. intros H Hw; apply loans_wf_sall; exact (le1_lw _ _ H (proj1 (loans_wf_sall _) Hw)). Qed.

Lemma le_sharp_loans_wf o o' : le_sharp o o' -> loans_wf o -> loans_wf o'.
Proof. induction 1; eauto using le1_loans_wf. Qed.

Lemma assign_loans_wf o p r o' : assign_evals o p r o' -> loans_wf o -> loans_wf o'.
Proof.
  destruct 1 as [o r v o1 p o' Hr Ha]; intro Hw; apply loans_wf_sall.
  destruct (rv_evals_lw _ _ _ _ Hr (proj1 (loans_wf_sall _) Hw)) as [Hf1 Hv]; exact (assign_val_lw _ _ _ _ Ha Hf1 Hv).
Qed.

Lemma exit_loans_wf p o o' :
  exit_fn p (Finished RRet o) (Finished RUnit o') -> loans_wf o -> loans_wf o'.
Proof.
  inversion 1 as [| | p' v o_end o1 o2 Hpop Ha]; subst; intro Hw; apply loans_wf_sall.
  destruct (pop_frame_sall _ _ _ _ Hpop (proj1 (loans_wf_sall _) Hw)) as [Hf1 Hv].
  exact (assign_val_lw _ _ _ _ Ha Hf1 Hv).
Qed.

Lemma call_entry_loans_wf o o1 op v tloc tret :
  op_evals o op v o1 -> loans_wf o ->
  loans_wf {| frames := {| locv := bot_of tloc; inv := v; retv := bot_of tret |} :: frames o1;
              anons := anons o1; abs := abs o1 |}.
Proof.
  intros Hop Hw; apply loans_wf_sall; destruct (op_evals_lw _ _ _ _ Hop (proj1 (loans_wf_sall _) Hw)) as [Hf1 Hv].
  intros x Hx; unfold state_vals in Hx; simpl in Hx.
  destruct Hx as [<- | [<- | [<- | Hx]]]; [apply lw_bot | exact Hv | apply lw_bot | apply Hf1; exact Hx].
Qed.

Lemma match_write_loans_wf o o' p pi pi' v w l t0 t1 :
  read_at o p MImm pi v ->
  (v = VSymbolic (TSum t0 t1) /\ pi' = pi \/
   v = VShrLoan l (VSymbolic (TSum t0 t1)) /\ pi' = push_backf PiUnloan pi) ->
  (w = VLeft (sym_of t0) t1 \/ w = VRight t0 (sym_of t1)) ->
  state_updates pi' o w o' -> loans_wf o -> loans_wf o'.
Proof.
  intros _ _ Hw' Hu Hw; apply loans_wf_sall; apply (state_updates_lw_plain _ _ _ _ Hu (proj1 (loans_wf_sall _) Hw)).
  - destruct Hw' as [-> | ->]; [apply lw_left | apply lw_right]; apply lw_sym.
  - destruct Hw' as [-> | ->]; (split; [| intros ? ? E; discriminate]);
      [apply (nob_left _ mut_loan_leafy) | apply (nob_right _ mut_loan_leafy)]; apply ml_sym.
Qed.

(** * Properties by position: frame slots and anons, abstraction elements *)

Definition in_abs (va : val_addr) : Prop := exists r i, va = InAbs r i.

Section Pos.
Variables Pf Pa : val -> Prop.

Definition spos (o : state) : Prop :=
  (forall y, In y (frame_vals o ++ anons o) -> Pf y) /\ (forall a y, In a (abs o) -> In y a -> Pa y).

Lemma pop_frame_spos o v o' : pop_frame o v o' -> spos o -> spos o' /\ Pf v.
Proof.
  destruct 1 as [o fr v vi vl Hfr _ _ _ _]; intros [Hf Ha]; split; [split |].
  - intros y Hy; apply Hf; unfold frame_vals in *; rewrite Hfr; simpl in *.
    rewrite !in_app_iff in Hy; simpl in Hy; try rewrite !in_app_iff in Hy; rewrite !in_app_iff; tauto.
  - exact Ha.
  - apply Hf; unfold frame_vals; rewrite Hfr; simpl; auto.
Qed.

Lemma spos_get va o v : spos o -> state_get_va va o = Some v -> (in_abs va -> Pa v) /\ (~ in_abs va -> Pf v).
Proof.
  intros [Hf Ha] Hg; destruct va as [n x | n | r i]; simpl in Hg.
  - split; [intros (r & i & E); discriminate | intros _; apply Hf, in_or_app; left].
    destruct (nth_error (frames o) n) as [f |] eqn:E; [| discriminate]; injection Hg as <-.
    unfold frame_vals; apply in_flat_map; exists f; split; [exact (nth_error_In _ _ E) | destruct x; simpl; auto].
  - split; [intros (r & i & E); discriminate | intros _; apply Hf, in_or_app; right; exact (nth_error_In _ _ Hg)].
  - split; [intros _ | intros Hn; exfalso; exact (Hn (ex_intro _ r (ex_intro _ i eq_refl)))].
    unfold get_abs in Hg; destruct (nth_error (abs o) r) as [a |] eqn:E; [| discriminate].
    exact (Ha a v (nth_error_In _ _ E) (nth_error_In _ _ Hg)).
Qed.

Lemma spos_set va v o o' : state_set_va va v o o' -> spos o -> (~ in_abs va -> Pf v) -> (in_abs va -> Pa v) -> spos o'.
Proof.
  destruct 1 as [n v fr an an' ab Hlu | n x v fr fr' f an ab Hn Hlu | i v ahd atl ra ra' fr an abb aba Hlu];
    intros [Hf Ha] Hnf Hna; split; unfold frame_vals in *; simpl in *.
  - intros y Hy; apply in_app_or in Hy as [Hy | Hy]; [apply Hf, in_or_app; left; exact Hy |].
    destruct (list_update_In _ _ _ _ _ Hlu Hy) as [-> | Hy']; [apply Hnf; intros (r & i & E); discriminate | apply Hf, in_or_app; right; exact Hy'].
  - exact Ha.
  - intros y Hy; apply in_app_or in Hy as [Hy | Hy]; [| apply Hf, in_or_app; right; exact Hy].
    apply in_flat_map in Hy as [g [Hg Hy]].
    destruct (list_update_In _ _ _ _ _ Hlu Hg) as [-> | Hg'].
    + destruct x; simpl in Hy; destruct Hy as [<- | [<- | [<- | []]]];
        first [apply Hnf; intros (r & i & E); discriminate
              | apply Hf, in_or_app; left; apply in_flat_map; exists f; split; [exact (nth_error_In _ _ Hn) | simpl; tauto]].
    + apply Hf, in_or_app; left; apply in_flat_map; exists g; split; assumption.
  - exact Ha.
  - exact Hf.
  - intros a y Ha' Hy; subst aba abb; apply in_app_or in Ha' as [Ha' | [<- | Ha']].
    + apply (Ha a); [apply in_or_app; left |]; assumption.
    + destruct (list_update_In _ _ _ _ _ Hlu Hy) as [-> | Hy'].
      * apply Hna; eexists; eexists; reflexivity.
      * apply (Ha ra); [apply in_or_app; right; left; reflexivity | exact Hy'].
    + apply (Ha a); [apply in_or_app; right; right |]; assumption.
Qed.

Lemma spos_push_anon v o : spos o -> Pf v -> spos (push_anon v o).
Proof.
  intros [Hf Ha] Hv; split; [| exact Ha]; unfold frame_vals in *; simpl.
  intros y Hy; apply in_app_or in Hy as [Hy | [<- | Hy]]; [apply Hf, in_or_app; left; exact Hy | exact Hv | apply Hf, in_or_app; right; exact Hy].
Qed.

Lemma spos_pop_anon v o : spos (push_anon v o) -> spos o.
Proof.
  intros [Hf Ha]; split; [| exact Ha]; unfold frame_vals in *; simpl in *.
  intros y Hy; apply Hf; apply in_app_or in Hy as [Hy | Hy]; apply in_or_app; [left; exact Hy | right; right; exact Hy].
Qed.

Lemma spos_push_abs a o : spos o -> (forall e, In e a -> Pa e) -> spos (push_abs a o).
Proof. intros [Hf Ha] He; split; [exact Hf |]; intros a' y [<- | Ha'] Hy; [exact (He _ Hy) | exact (Ha _ _ Ha' Hy)]. Qed.

Lemma spos_parts fr an ab an' ab' :
  spos {| frames := fr; anons := an; abs := ab |} ->
  (forall x, In x an' -> In x an \/ Pf x) ->
  (forall a x, In a ab' -> In x a -> (exists a0, In a0 ab /\ In x a0) \/ Pa x) ->
  spos {| frames := fr; anons := an'; abs := ab' |}.
Proof.
  intros [Hf Ha] Han Hab; split; unfold frame_vals in *; simpl in *.
  - intros y Hy; apply in_app_or in Hy as [Hy | Hy]; [apply Hf, in_or_app; left; exact Hy |].
    destruct (Han _ Hy) as [Hy' | Hp]; [apply Hf, in_or_app; right; exact Hy' | exact Hp].
  - intros a y Ha' Hy; destruct (Hab _ _ Ha' Hy) as [(a0 & Ha0 & Hy0) | Hp]; [exact (Ha _ _ Ha0 Hy0) | exact Hp].
Qed.

Lemma spos_drop_elem FR an ahd a_hd e a_tl atl :
  spos {| frames := FR; anons := an; abs := ahd ++ [a_hd ++ [e] ++ a_tl] ++ atl |} ->
  spos {| frames := FR; anons := an; abs := ahd ++ [a_hd ++ a_tl] ++ atl |}.
Proof.
  intro H; apply (spos_parts _ _ _ _ _ H); [intros x Hx; left; exact Hx |].
  intros a x Ha Hx; left; apply in_app_or in Ha as [Ha | [<- | Ha]].
  - exists a; split; [apply in_or_app; left |]; assumption.
  - exists (a_hd ++ [e] ++ a_tl); split; [apply in_or_app; right; left; reflexivity |].
    apply in_app_or in Hx as [Hx | Hx]; apply in_or_app; [left | right; right]; exact Hx.
  - exists a; split; [apply in_or_app; right; right |]; assumption.
Qed.

Lemma spos_relabel l0 l1 o :
  (forall v, Pf v -> Pf (relabel_val l0 l1 v)) -> (forall v, Pa v -> Pa (relabel_val l0 l1 v)) ->
  spos o -> spos (relabel_state l0 l1 o).
Proof.
  intros Hrf Hra [Hf Ha]; split; unfold frame_vals, relabel_state in *; simpl in *.
  - intros y Hy; apply in_app_or in Hy as [Hy | Hy].
    + apply in_flat_map in Hy as [g [Hg Hy]]; apply in_map_iff in Hg as [f [<- Hf']].
      simpl in Hy; destruct Hy as [<- | [<- | [<- | []]]]; apply Hrf, Hf, in_or_app; left; apply in_flat_map;
        exists f; split; simpl; auto.
    + apply in_map_iff in Hy as [x [<- Hx]]; apply Hrf, Hf, in_or_app; right; exact Hx.
  - intros a y Ha' Hy; apply in_map_iff in Ha' as [a0 [<- Ha0]]; apply in_map_iff in Hy as [x [<- Hx]].
    exact (Hra _ (Ha _ _ Ha0 Hx)).
Qed.

Lemma spos_perm_abs fr an ab ab' : Permutation ab ab' -> spos {| frames := fr; anons := an; abs := ab |} ->
  spos {| frames := fr; anons := an; abs := ab' |}.
Proof.
  intros Hp H; apply (spos_parts _ _ _ _ _ H); [intros x Hx; left; exact Hx |].
  intros a x Ha Hx; left; exists a; split; [exact (Permutation_in _ (Permutation_sym Hp) Ha) | exact Hx].
Qed.

Lemma spos_perm_in_abs fr an a a' tl : Permutation a a' -> spos {| frames := fr; anons := an; abs := a :: tl |} ->
  spos {| frames := fr; anons := an; abs := a' :: tl |}.
Proof.
  intros Hp H; apply (spos_parts _ _ _ _ _ H); [intros x Hx; left; exact Hx |].
  intros b x [<- | Hb] Hx; left; [exists a; split; [left; reflexivity | exact (Permutation_in _ (Permutation_sym Hp) Hx)] |].
  exists b; split; [right |]; assumption.
Qed.

Lemma spos_perm_anons fr an an' ab : Permutation an an' -> spos {| frames := fr; anons := an; abs := ab |} ->
  spos {| frames := fr; anons := an'; abs := ab |}.
Proof.
  intros Hp H; apply (spos_parts _ _ _ _ _ H); [| intros a x Ha Hx; left; exists a; split; assumption].
  intros x Hx; left; exact (Permutation_in _ (Permutation_sym Hp) Hx).
Qed.

Lemma spos_merge fr an a0 a1 a tl : merge_abs a0 a1 a -> spos {| frames := fr; anons := an; abs := a0 :: a1 :: tl |} ->
  spos {| frames := fr; anons := an; abs := a :: tl |}.
Proof.
  intros Hm H; apply (spos_parts _ _ _ _ _ H); [intros x Hx; left; exact Hx |].
  intros b x [<- | Hb] Hx; left.
  - destruct (merge_abs_in _ _ _ Hm _ Hx) as [Hx' | Hx']; [exists a0 | exists a1]; split; simpl; auto.
  - exists b; split; [right; right |]; assumption.
Qed.

Lemma spos_end_abstraction a res hd tl an fr :
  Forall2 (fun e e' => Pf e') a res ->
  spos {| frames := fr; abs := hd ++ [a] ++ tl; anons := an |} ->
  spos {| frames := fr; abs := hd ++ tl; anons := res ++ an |}.
Proof.
  intros H Hs; apply (spos_parts _ _ _ _ _ Hs).
  - intros x Hx; apply in_app_or in Hx as [Hx | Hx]; [| left; exact Hx].
    right; destruct (Forall2_In_r _ _ _ _ H Hx) as [e [_ He]]; exact He.
  - intros b x Hb Hx; left; exists b; split; [| exact Hx].
    apply in_app_or in Hb as [Hb | Hb]; apply in_or_app; [left | right; right]; exact Hb.
Qed.

Lemma spos_to_abs fr v an ab a :
  (forall r e, In r a -> In e r -> Pa e) ->
  spos {| frames := fr; anons := v :: an; abs := ab |} -> spos {| frames := fr; anons := an; abs := a ++ ab |}.
Proof.
  intros He H; apply (spos_parts _ _ _ _ _ H); [intros x Hx; left; right; exact Hx |].
  intros b x Hb Hx; apply in_app_or in Hb as [Hb | Hb]; [right; exact (He _ _ Hb Hx) | left; exists b; split; assumption].
Qed.

Lemma spos_drop_covered fr an tl a e : spos {| frames := fr; anons := an; abs := (e :: a) :: tl |} ->
  spos {| frames := fr; anons := an; abs := a :: tl |}.
Proof.
  intro H; apply (spos_parts _ _ _ _ _ H); [intros x Hx; left; exact Hx |].
  intros b x [<- | Hb] Hx; left; [exists (e :: a); split; [left | right]; auto | exists b; split; [right |]; auto].
Qed.

Lemma spos_empty_abs fr an ab : spos {| frames := fr; anons := an; abs := ab |} -> spos {| frames := fr; anons := an; abs := [] :: ab |}.
Proof.
  intro H; apply (spos_parts _ _ _ _ _ H); [intros x Hx; left; exact Hx |].
  intros b x [<- | Hb] Hx; [destruct Hx | left; exists b; split; assumption].
Qed.

End Pos.

Lemma pa_same_va o pi v p k pi' : place_address_aux o pi v p k pi' -> k <> MImm -> fst pi' = fst pi.
Proof. induction 1; intro Hk; try congruence; rewrite IHplace_address_aux by exact Hk; reflexivity. Qed.

Lemma place_address_frame o p k pi : place_address o p k pi -> k <> MImm -> fst pi = Inframes 0 (snd p).
Proof. intros [bigv [_ Hpa]] Hk; exact (pa_same_va _ _ _ _ _ _ Hpa Hk). Qed.

Lemma frame_not_abs n x : ~ in_abs (Inframes n x).
Proof. intros (r & i & E); discriminate. Qed.

(** * Ignored values *)

Definition ig (sv : val) : Prop := exists t, sv = VIgnored t.

Lemma ig_leafy sv : ig sv -> leafy sv.
Proof. intros (t & ->); exact I. Qed.

Lemma no_ignored_nob u : no_ignored u <-> nob ig u.
Proof.
  split.
  - intros H dq sv Hd (t & ->); exact (H (ex_intro _ dq (ex_intro _ t Hd))).
  - intros H (dq & t & Hd); exact (H _ _ Hd (ex_intro _ t eq_refl)).
Qed.

Definition ig_elem (y : val) : Prop := nob ig y \/ ignored_home y.

Lemma ignored_wf_spos o : ignored_wf o <-> spos (nob ig) ig_elem o.
Proof.
  split.
  - intros [H1 H2]; split; [intros y Hy; apply no_ignored_nob, H1, Hy |].
    intros a y Ha Hy; destruct (H2 a y Ha Hy) as [H | H]; [left; apply no_ignored_nob; exact H | right; exact H].
  - intros [H1 H2]; split; [intros y Hy; apply no_ignored_nob, H1, Hy |].
    intros a y Ha Hy; destruct (H2 a y Ha Hy) as [H | H]; [left; apply no_ignored_nob; exact H | right; exact H].
Qed.

Lemma home_sub y dq x : ignored_home y -> dp_applies dq y x -> nob ig x -> False.
Proof.
  intros (l & t & u & ->) Hd Hn.
  inversion Hd as [| | | | | | t' bc q l' v0 sv' dp He Hd']; subst.
  - apply (Hn [PiUnbor VPEpsilon] (VIgnored u)); [eapply DPUnbor; [constructor | constructor] | exists u; reflexivity].
  - inversion He; subst; inversion Hd'; subst; exact (Hn [] _ (DPNil _) (ex_intro _ u eq_refl)).
Qed.

Lemma in_abs_dec va : in_abs va \/ ~ in_abs va.
Proof. destruct va as [n x | n | r i]; [right; apply frame_not_abs | right; intros (r & i & E); discriminate | left; exists r, i; reflexivity]. Qed.

(** A write whose old value and new value hold no [VIgnored]. *)
Lemma state_updates_ig fp o w o' old :
  state_updates fp o w o' -> fp_applies fp o old -> nob ig old -> nob ig w ->
  spos (nob ig) ig_elem o -> spos (nob ig) ig_elem o'.
Proof.
  intros (b & b' & Hg & Hv & Hs) [b0 [Hg0 Hd0]] Hold Hw Ho.
  rewrite Hg in Hg0; injection Hg0 as <-.
  destruct (spos_get _ _ _ _ _ Ho Hg) as [Ha Hf].
  assert (Hb : nob ig b).
  { destruct (in_abs_dec (fst fp)) as [Hin | Hin]; [| exact (Hf Hin)].
    destruct (Ha Hin) as [H | H]; [exact H | exfalso; exact (home_sub _ _ _ H Hd0 Hold)]. }
  pose proof (val_updates_nob _ ig_leafy _ _ _ _ Hv Hb Hw) as Hb'.
  apply (spos_set _ _ _ _ _ _ Hs Ho); [intros _; exact Hb' | intros _; left; exact Hb'].
Qed.

Lemma ig_strip_outer_loans v :
  no_mut_loans v -> no_borrows v -> no_bottoms v -> nob ig v -> nob ig (strip_outer_loans v).
Proof.
  intros Hsm Hsb Hsn; rewrite (strip_outer_loans_total_eq v Hsm Hsb Hsn); clear Hsm Hsb Hsn.
  induction v; simpl; intro H; try exact H.
  - apply (nob_pair _ ig_leafy); [apply IHv1 | apply IHv2];
      [exact (nob_sub _ _ _ _ (DPPair0 _ _ _ _ (DPNil _)) H) | exact (nob_sub _ _ _ _ (DPPair1 _ _ _ _ (DPNil _)) H)].
  - apply (nob_left _ ig_leafy), IHv; exact (nob_sub _ _ _ _ (DPLeft _ _ _ _ (DPNil _)) H).
  - apply (nob_right _ ig_leafy), IHv; exact (nob_sub _ _ _ _ (DPRight _ _ _ _ (DPNil _)) H).
  - clear; induction t; simpl; try (apply nob_leaf; [exact I | intros (? & E); discriminate]).
    apply (nob_pair _ ig_leafy); assumption.
  - apply IHv; exact (nob_sub _ _ _ _ (DPUnloan _ _ _ _ (DPNil _)) H).
  - apply nob_leaf; [exact I | intros (? & E); discriminate].
Qed.

Lemma ig_sym t : nob ig (sym_of t).
Proof.
  induction t; simpl; try (apply nob_leaf; [exact I | intros (? & E); discriminate]).
  apply (nob_pair _ ig_leafy); assumption.
Qed.

Lemma ig_bot t : nob ig (bot_of t).
Proof.
  induction t; simpl; try (apply nob_leaf; [exact I | intros (? & E); discriminate]).
  apply (nob_pair _ ig_leafy); assumption.
Qed.

Lemma ig_leaf v : leafy v -> (forall t, v <> VIgnored t) -> nob ig v.
Proof. intros Hl Hn; apply (nob_leaf _ _ Hl); intros (t & E); exact (Hn t E). Qed.

Lemma ig_rel l0 l1 sv : ig (relabel_val l0 l1 sv) -> ig sv.
Proof. destruct sv; simpl; intros (t0 & E); try discriminate; exists t0; exact E. Qed.

Lemma ig_elem_relabel l0 l1 v : ig_elem v -> ig_elem (relabel_val l0 l1 v).
Proof.
  intros [H | (l & t & u & ->)]; [left; exact (relabel_nob _ ig_rel _ _ _ H) | right; exists (ren l0 l1 l), t, u; reflexivity].
Qed.

Lemma ig_shr_ref t q l u : nob ig (VBorrow t (SingleBorrow q (BShared l u))).
Proof. apply (nob_borrow _ ig_leafy); intros q' b He; inversion He; subst; intros l' v E; discriminate. Qed.

(** An entry write whose new content is an old entry's, or none. *)
Lemma state_updates_entry_ig fea o b' o' :
  state_updates_entry fea o b' o' -> spos (nob ig) ig_elem o ->
  (forall l v t bc, b' = BMut l v -> fp_applies (fea_path fea) o (VBorrow t bc) -> exists q0 l0, vp_applies q0 bc (BMut l0 v)) ->
  spos (nob ig) ig_elem o'.
Proof.
  intros (bv & bv' & Hg & (t & bc & bc' & Hd & Hb & Hu) & Hs) Ho Hb'.
  assert (Hfp : fp_applies (fea_path fea) o (VBorrow t bc)) by (exists bv; split; assumption).
  assert (Hent : forall q l v, vp_applies q bc' (BMut l v) -> exists q0 l0, vp_applies q0 bc (BMut l0 v)).
  { intros q l v Hq; destruct (borrow_updates_from _ _ _ _ _ _ Hb Hq) as [E | Hold]; [| eauto].
    exact (Hb' _ _ _ _ (eq_sym E) Hfp). }
  assert (Hnew : nob ig (VBorrow t bc) -> nob ig (VBorrow t bc')).
  { intro Hr; apply (nob_borrow _ ig_leafy); intros q b0 Hq l v ->; destruct (Hent _ _ _ Hq) as (q0 & l0 & Hq0).
    exact (nob_borrow_inv _ _ _ _ _ Hr Hq0 _ _ eq_refl). }
  destruct (spos_get _ _ _ _ _ Ho Hg) as [Ha Hf].
  destruct (in_abs_dec (fst fea)) as [Hin | Hin].
  - destruct (Ha Hin) as [Hn | Hh].
    + pose proof (val_updates_nob _ ig_leafy _ _ _ _ Hu Hn (Hnew (nob_sub _ _ _ _ Hd Hn))) as Hn'.
      apply (spos_set _ _ _ _ _ _ Hs Ho); [intros _; exact Hn' | intros _; left; exact Hn'].
    + destruct Hh as (l & t0 & u & ->).
      inversion Hd as [| | | | | | t' bc0 q l' v0 sv' dp He Hd']; subst.
      * apply (spos_set _ _ _ _ _ _ Hs Ho); [intro Hn; exfalso; exact (Hn Hin) | intros _].
        inversion Hu; subst; [| exfalso; congruence]; inversion Hb; subst.
        assert (Eq : snd (snd fea) = VPEpsilon) by (inversion Hb; reflexivity); rewrite Eq in *.
        destruct b' as [l1 v1 | l1 u1 | k].
        -- destruct (Hent VPEpsilon l1 v1 ltac:(constructor)) as (q0 & l0 & Hq0); inversion Hq0; subst.
           right; exists l1, t, u; reflexivity.
        -- left; apply ig_shr_ref.
        -- left; apply (nob_borrow _ ig_leafy); intros q b0 Hq; inversion Hq; subst; intros l' v E; discriminate.
      * inversion He; subst; inversion Hd'.
  - pose proof (Hf Hin) as Hn.
    pose proof (val_updates_nob _ ig_leafy _ _ _ _ Hu Hn (Hnew (nob_sub _ _ _ _ Hd Hn))) as Hn'.
    apply (spos_set _ _ _ _ _ _ Hs Ho); [intros _; exact Hn' | intro H; exfalso; exact (Hin H)].
Qed.

Notation iw := (spos (nob ig) ig_elem).

Lemma home_subs y dq x : ignored_home y -> dp_applies dq y x -> x = y \/ ig x.
Proof.
  intros (l & t & u & ->) Hd; inversion Hd as [| | | | | | t' bc q l' v0 sv' dp He Hd']; subst; [left; reflexivity |].
  inversion He; subst; inversion Hd'; subst; right; exists u; reflexivity.
Qed.

Lemma fp_ig fp o x : fp_applies fp o x -> iw o -> (~ in_abs (fst fp) \/ (forall t, x <> VIgnored t) /\ ~ ignored_home x) -> nob ig x.
Proof.
  intros [b [Hg Hd]] Ho Hc; destruct (spos_get _ _ _ _ _ Ho Hg) as [Ha Hf].
  destruct (in_abs_dec (fst fp)) as [Hin | Hin]; [| exact (nob_sub _ _ _ _ Hd (Hf Hin))].
  destruct (Ha Hin) as [Hn | Hh]; [exact (nob_sub _ _ _ _ Hd Hn) |].
  destruct Hc as [Hc | [Hni Hnh]]; [contradiction |].
  destruct (home_subs _ _ _ Hh Hd) as [-> | (t & ->)]; [contradiction | exfalso; exact (Hni t eq_refl)].
Qed.

Lemma fp_ig_frame fp o x : fp_applies fp o x -> iw o -> ~ in_abs (fst fp) -> nob ig x.
Proof. intros H Ho Hn; exact (fp_ig _ _ _ H Ho (or_introl Hn)). Qed.

Lemma fp_ig_loan fp o l v : fp_applies fp o (VShrLoan l v) -> iw o -> nob ig v.
Proof.
  intros H Ho; apply (nob_sub _ _ (VShrLoan l v) _ (DPUnloan _ _ l _ (DPNil _))).
  apply (fp_ig _ _ _ H Ho); right; split; [intros t E; discriminate | intros (l' & t & u & E); discriminate].
Qed.

Lemma dead_ig t bc : all_dead bc = true -> nob ig (VBorrow t bc).
Proof.
  intro Hd; apply (nob_borrow _ ig_leafy); intros q b He l v ->.
  inversion He; subst; simpl in Hd; try discriminate; apply andb_prop in Hd as [H1 H2]; discriminate.
Qed.

Lemma to_abs_ig : forall v a, to_abs v a -> nob ig v -> forall r e, In r a -> In e r -> ig_elem e.
Proof.
  apply (to_abs_mut (fun v a _ => nob ig v -> forall r e, In r a -> In e r -> ig_elem e)
           (fun b a _ => entry_nob ig b -> forall r e, In r a -> In e r -> ig_elem e)
           (fun bc a _ => (forall q b, vp_applies q bc b -> entry_nob ig b) -> forall r e, In r a -> In e r -> ig_elem e)).
  - intros ? ? ? r e [].
  - intros v v' t a [-> | ->] ? IH Hn; apply IH;
      [exact (nob_sub _ _ _ _ (DPLeft _ _ _ _ (DPNil _)) Hn) | exact (nob_sub _ _ _ _ (DPRight _ _ _ _ (DPNil _)) Hn)].
  - intros l t ? r e [<- | []] [<- | []]; left; apply ig_leaf; [exact I | intros ? E; discriminate].
  - intros l c ? Hn r e [<- | []] [<- | []]; left; exact Hn.
  - intros vl al vr ar ? IHl ? IHr Hn r0 e Hr; apply in_app_or in Hr as [Hr | Hr];
      [apply (IHl (nob_sub _ _ _ _ (DPPair0 _ _ _ _ (DPNil _)) Hn) r0) | apply (IHr (nob_sub _ _ _ _ (DPPair1 _ _ _ _ (DPNil _)) Hn) r0)];
      assumption.
  - intros t bc a ? IH Hn; apply IH; intros q b He; exact (nob_borrow_inv _ _ _ _ _ Hn He).
  - intros l t ? r e [<- | []] [<- | []]; left; apply ig_shr_ref.
  - intros l v va ? ? ? IH Hn r e [<- | []] [<- | Hin].
    + right; exists l, (ty_of v), (ty_of v); reflexivity.
    + apply in_concat in Hin as [r' [Hr' He]]; exact (IH (Hn _ _ eq_refl) r' e Hr' He).
  - intros ? ? r e [].
  - intros q b a ? IH Hn; apply IH, (Hn q); constructor.
  - intros b0 b1 a0 a1 ? IH0 ? IH1 Hn r e Hr; apply in_app_or in Hr as [Hr | Hr];
      [apply (IH0 (Hn VP0 b0 ltac:(constructor)) r) | apply (IH1 (Hn VP1 b1 ltac:(constructor)) r)]; assumption.
Qed.

Lemma end_elem_ig e e' : end_elem e e' -> nob ig e'.
Proof.
  destruct 1 as [t b b' He]; apply (nob_borrow _ ig_leafy); intros q b0 Hq; inversion Hq; subst.
  inversion He; subst; intros l' v' E; [injection E as <- <-; apply ig_sym | discriminate].
Qed.

Lemma give_back_ig fp o v o' old :
  give_back fp old o v o' -> nob ig old -> nob ig v -> iw o -> iw o'.
Proof.
  destruct 1 as [fp old o v o' _ Ha Hu | v e FR an ahd ahd' atl abtl _]; intros Hold Hv Ho.
  - exact (state_updates_ig _ _ _ _ _ Hu Ha Hold Hv Ho).
  - exact (spos_drop_elem _ _ _ _ _ _ _ _ _ Ho).
Qed.

Lemma entry_not_mut_ig fea o b' o' : state_updates_entry fea o b' o' -> iw o -> (forall l v, b' <> BMut l v) -> iw o'.
Proof. intros Hu Ho Hn; apply (state_updates_entry_ig _ _ _ _ Hu Ho); intros l v t bc E; exfalso; exact (Hn _ _ E). Qed.

Lemma entry_relabel_ig fea o l0 l1 v o' :
  fea_applies fea o (BMut l0 v) -> state_updates_entry fea o (BMut l1 v) o' -> iw o -> iw o'.
Proof.
  intros Ha Hu Ho; apply (state_updates_entry_ig _ _ _ _ Hu Ho); intros l v' t bc E Hfp; injection E as <- <-.
  destruct (fea_applies_inv _ _ _ Ha) as (t' & bc' & Hfp' & He).
  pose proof (fp_applies_det _ _ _ _ Hfp' Hfp) as E; injection E as -> ->; eauto.
Qed.

Lemma give_back_owner_ig fp o l t v o' :
  give_back fp (VMutLoan l t) o v o' -> iw o -> nob ig v -> iw o'.
Proof.
  intros Hg Ho Hv; inversion Hg as [fp1 w o1 v1 o1' Hn Ha Hu | v1 e FR an ahd ahd' atl abtl _]; subst.
  - apply (state_updates_ig _ _ _ _ _ Hu Ha); [| exact Hv | exact Ho].
    apply ig_leaf; [exact I | intros ? E; discriminate].
  - exact (spos_drop_elem _ _ _ _ _ _ _ _ _ Ho).
Qed.

Lemma env_reorg_ig o o' : env_reorg o o' -> iw o -> iw o'.
Proof.
  intros H Hf; destruct H.
  (* ReorgEndShrLoan *)
  - pose proof (give_back_applies _ _ _ _ _ H0) as Ha.
    apply (give_back_ig _ _ _ _ _ H0); [| exact (fp_ig_loan _ _ _ _ Ha Hf) | exact Hf].
    apply (fp_ig _ _ _ Ha Hf); right; split; [intros t E; discriminate | intros (l' & t & u & E); discriminate].
  (* ReorgEndShrEntry *)
  - apply (entry_not_mut_ig _ _ _ _ H3 Hf); intros l' v E; discriminate.
  (* ReorgEndMutEntry *)
  - pose proof (entry_not_mut_ig _ _ _ _ H3 Hf ltac:(intros l' v' E; discriminate)) as Hf1.
    destruct (fea_applies_inv _ _ _ H1) as (t & bc & Hfp & He).
    pose proof (fp_ig_frame _ _ _ Hfp Hf H0) as Hr.
    exact (give_back_owner_ig _ _ _ _ _ _ H4 Hf1 (nob_borrow_inv _ _ _ _ _ Hr He _ _ eq_refl)).
  (* ReorgDropDead *)
  - exact (state_updates_ig _ _ _ _ _ H1 H (dead_ig _ _ H0) (ig_bot _) Hf).
  (* ReorgEndAbstraction *)
  - exact (spos_end_abstraction _ _ _ _ _ _ _ _ (Forall2_impl _ end_elem_ig H) Hf).
Qed.

Lemma le1_ig o o' : le1 o o' -> iw o -> iw o'.
Proof.
  intros H Hf; destruct H.
  (* LeToAbs *)
  - eapply spos_to_abs; [| exact Hf].
    intros r e Hr He; refine (to_abs_ig _ _ H _ _ _ Hr He).
    apply (proj1 Hf); unfold frame_vals; simpl; apply in_or_app; right; left; reflexivity.
  (* LeToSymbolic *)
  - apply (state_updates_ig _ _ _ _ _ H0 H); [apply no_ignored_nob; exact H3 | apply ig_leaf; [exact I | intros ? E; discriminate] | exact Hf].
  (* LeMoveValue *)
  - assert (Hn : ~ in_abs (fst fp)) by (intro C; apply H2; left; exact C).
    pose proof (fp_ig_frame _ _ _ H Hf Hn) as Hv.
    apply spos_push_anon; [| exact Hv].
    exact (state_updates_ig _ _ _ _ _ H0 H Hv (ig_leaf (VBot _) I ltac:(intros ? E; discriminate)) Hf).
  (* LeMoveEntry *)
  - apply spos_push_anon; [exact (entry_not_mut_ig _ _ _ _ H2 Hf (fun l' v' E => ltac:(discriminate E))) |].
    destruct (fea_applies_inv _ _ _ H1) as (t0 & bc0 & Hp & He0).
    pose proof (nob_sub ig [PiUnbor (fea_vp fea)] _ _ (DPUnbor _ _ _ _ _ _ _ He0 (DPNil _)) (fp_ig_frame _ _ _ Hp Hf (fun C => H C))) as Hv.
    apply (nob_borrow _ ig_leafy); intros q b He; inversion He; subst; intros l' v' E; injection E as <- <-; exact Hv.
  (* LeMergeAbs *)
  - exact (spos_merge _ _ _ _ _ _ _ _ H Hf).
  (* LeReborrowMutBorrow *)
  - apply spos_push_anon; [exact (entry_relabel_ig _ _ _ _ _ _ H0 H1 Hf) |].
    apply (nob_borrow _ ig_leafy); intros q b He; inversion He; subst; intros l v' E; injection E as <- <-.
    apply ig_leaf; [exact I | intros ? E; discriminate].
  (* LeEndSharedLoan *)
  - inversion H0 as [fp1 w o1 v1 o1' Hn Ha Hu | v1 e FR an ahd ahd' atl abtl _]; subst.
    + apply (state_updates_ig _ _ _ _ _ Hu Ha); [| exact (fp_ig_loan _ _ _ _ Ha Hf) | exact Hf].
      apply (fp_ig_frame _ _ _ Ha Hf Hn).
    + exact (spos_drop_elem _ _ _ _ _ _ _ _ _ Hf).
  (* LeReborrowSharedBorrow *)
  - apply spos_push_abs.
    + destruct H4 as [feas Hr]; clear H3; revert Hr; generalize (repeat (BShared l0 (ty_of v)) n) as olds.
      assert (Hn : Forall (fun b => forall l v, b <> BMut l v) (repeat (BShared l1 (ty_of v)) n))
        by (apply Forall_forall; intros b Hb; apply repeat_spec in Hb; subst b; intros l v' E; discriminate).
      revert Hn; generalize (repeat (BShared l1 (ty_of v)) n) as news; intros news Hn olds Hr.
      induction Hr as [| feas bs bs' fea b b' o0 o1 o2 Hr IH _ Hu]; [exact Hf |].
      inversion Hn as [| ? ? Hb' Hn']; subst; eapply entry_not_mut_ig; [exact Hu | apply IH; auto | exact Hb'].
    + destruct H3 as [fp Hfp]; pose proof (fp_ig_loan _ _ _ _ Hfp Hf) as Hl.
      intros e [<- | [<- | []]]; left; [apply ig_shr_ref |].
      apply (nob_shr_loan _ ig_leafy), ig_strip_outer_loans; [assumption .. | exact Hl].
  (* LePermAbs *)
  - eapply spos_perm_abs; [exact H | exact Hf].
  (* LePermInAbs *)
  - eapply spos_perm_in_abs; [exact H | exact Hf].
  (* LePermAnons *)
  - eapply spos_perm_anons; [exact H | exact Hf].
  (* LeAbsDropCoveredBorrow *)
  - eapply spos_drop_covered; exact Hf.
  (* LeEmptyAbs *)
  - eapply spos_empty_abs; exact Hf.
  (* LeAnonValue *)
  - exact (spos_push_anon _ _ _ _ Hf (ig_bot _)).
  (* LeAnonDead *)
  - match goal with E : all_dead _ = true |- _ => exact (spos_push_anon _ _ _ _ Hf (nob_dead_ref _ ig_leafy _ _ E)) end.
  (* LeFreshSharedBorrow *)
  - exact (spos_push_anon _ _ _ _ Hf (ig_shr_ref _ _ _ _)).
  (* LeRename *)
  - apply (spos_relabel _ _ _ _ _); [intros v Hv; exact (relabel_nob _ ig_rel _ _ _ Hv) | apply ig_elem_relabel | exact Hf].
Qed.

Lemma read_write_frame_ig o p k v w o' :
  read_write o p k v w o' -> k <> MImm -> iw o -> nob ig w -> iw o' /\ nob ig v.
Proof.
  intros (pi & [Hpa Hfp] & Hu) Hk Ho Hw.
  assert (Hn : ~ in_abs (fst pi)) by (rewrite (place_address_frame _ _ _ _ Hpa Hk); apply frame_not_abs).
  pose proof (fp_ig_frame _ _ _ Hfp Ho Hn) as Hv.
  split; [exact (state_updates_ig _ _ _ _ _ Hu Hfp Hv Hw Ho) | exact Hv].
Qed.

Lemma op_evals_ig o op v o' : op_evals o op v o' -> iw o -> iw o' /\ nob ig v.
Proof.
  induction 1 as [o o' p v Hrw _ _ | o0 o1 o2 op0 op1 v0 v1 _ IH0 _ IH1 | o o' op v t _ IH | o o' op v t _ IH | o]; intro Hf.
  - exact (read_write_frame_ig _ _ _ _ _ _ Hrw ltac:(discriminate) Hf (ig_bot _)).
  - destruct (IH0 Hf) as [Hf1 Hv0]; destruct (IH1 Hf1) as [Hf2 Hv1]; split; [exact Hf2 | apply (nob_pair _ ig_leafy); assumption].
  - destruct (IH Hf) as [Hf1 Hv]; split; [exact Hf1 | apply (nob_left _ ig_leafy); exact Hv].
  - destruct (IH Hf) as [Hf1 Hv]; split; [exact Hf1 | apply (nob_right _ ig_leafy); exact Hv].
  - split; [exact Hf | apply ig_leaf; [exact I | intros ? E; discriminate]].
Qed.

Lemma borrow_at_ig o p k b o' : borrow_at o p k b o' -> iw o -> iw o' /\ entry_nob ig b.
Proof.
  destruct 1 as [o o' p v l Hrw _ _ _ | o o' p pi v l [Hpa Hfp] _ _ Hs]; intro Hf.
  - destruct (read_write_frame_ig _ _ _ _ _ _ Hrw ltac:(discriminate) Hf (ig_leaf (VMutLoan _ _) I ltac:(intros ? E; discriminate)))
      as [Hf' Hv].
    split; [exact Hf' | intros l' v' E; injection E as <- <-; exact Hv].
  - split; [| intros l' v' E; discriminate].
    destruct Hs as [pi l0 v0 o | pi v l o o' Hna _ _ Hu | pi v l o r i dp2 lk vk _ _ _ _ _].
    + exact Hf.
    + assert (Hn : ~ in_abs (fst pi)) by (intros (r & i & E); exact (Hna r i E)).
      pose proof (fp_ig_frame _ _ _ Hfp Hf Hn) as Hv.
      exact (state_updates_ig _ _ _ _ _ Hu Hfp Hv (nob_shr_loan _ ig_leafy _ _ Hv) Hf).
    + apply (spos_push_abs _ _ _ _ Hf); intros e [<- | [<- | []]]; left; [apply ig_shr_ref |].
      apply (nob_shr_loan _ ig_leafy), ig_sym.
Qed.

Lemma borrow_evals_ig o p V bc o' :
  borrow_evals o p V bc o' -> iw o -> iw o' /\ forall q b, vp_applies q bc b -> entry_nob ig b.
Proof.
  destruct 1 as [o o' p q k b H | o0 o1 o2 p k0 k1 b0 b1 H0 H1]; intro Hf.
  - destruct (borrow_at_ig _ _ _ _ _ H Hf) as [Hf' Hb]; split; [exact Hf' |].
    intros q' b' He; inversion He; subst; exact Hb.
  - destruct (borrow_at_ig _ _ _ _ _ H0 Hf) as [Hf1 Hb0].
    assert (Hc : nob ig (entry_content b0))
      by (destruct b0; simpl; [exact (Hb0 _ _ eq_refl) | |]; apply ig_leaf; (exact I || intros ? E; discriminate)).
    destruct (borrow_at_ig _ _ _ _ _ H1 (spos_push_anon _ _ _ _ Hf1 Hc)) as [Hf2 Hb1].
    split; [exact (spos_pop_anon _ _ _ _ Hf2) |].
    intros q b He; inversion He; subst; assumption.
Qed.

Lemma rv_evals_ig o r v o' : rv_evals o r v o' -> iw o -> iw o' /\ nob ig v.
Proof.
  destruct 1 as [o op v o' H | o o' p V t bc _ _ H]; intro Hf.
  - exact (op_evals_ig _ _ _ _ H Hf).
  - destruct (borrow_evals_ig _ _ _ _ _ H Hf) as [Hf' He]; split; [exact Hf' | exact (nob_borrow _ ig_leafy _ _ He)].
Qed.

Lemma assign_val_ig o p v o' : assign_val_evals o p v o' -> iw o -> nob ig v -> iw o'.
Proof.
  destruct 1 as [o v p vp o' Hrw _]; intros Hf Hv.
  destruct (read_write_frame_ig _ _ _ _ _ _ Hrw ltac:(discriminate) Hf Hv) as [Hf' Hp].
  exact (spos_push_anon _ _ _ _ Hf' Hp).
Qed.

Lemma env_reorg_ignored_wf o o' : env_reorg o o' -> ignored_wf o -> ignored_wf o'.
Proof. intros H Hw; apply ignored_wf_spos; exact (env_reorg_ig _ _ H (proj1 (ignored_wf_spos _) Hw)). Qed.

Lemma le1_ignored_wf o o' : le1 o o' -> ignored_wf o -> ignored_wf o'.
Proof. intros H Hw; apply ignored_wf_spos; exact (le1_ig _ _ H (proj1 (ignored_wf_spos _) Hw)). Qed.

Lemma assign_ignored_wf o p r o' : assign_evals o p r o' -> ignored_wf o -> ignored_wf o'.
Proof.
  destruct 1 as [o r v o1 p o' Hr Ha]; intro Hw; apply ignored_wf_spos.
  destruct (rv_evals_ig _ _ _ _ Hr (proj1 (ignored_wf_spos _) Hw)) as [Hf1 Hv]; exact (assign_val_ig _ _ _ _ Ha Hf1 Hv).
Qed.

Lemma exit_ignored_wf p o o' :
  exit_fn p (Finished RRet o) (Finished RUnit o') -> ignored_wf o -> ignored_wf o'.
Proof.
  inversion 1 as [| | p' v o_end o1 o2 Hpop Ha]; subst; intro Hw; apply ignored_wf_spos.
  destruct (pop_frame_spos _ _ _ _ _ Hpop (proj1 (ignored_wf_spos _) Hw)) as [Hf1 Hv].
  exact (assign_val_ig _ _ _ _ Ha Hf1 Hv).
Qed.

Lemma call_entry_ignored_wf o o1 op v tloc tret :
  op_evals o op v o1 -> ignored_wf o ->
  ignored_wf {| frames := {| locv := bot_of tloc; inv := v; retv := bot_of tret |} :: frames o1;
                anons := anons o1; abs := abs o1 |}.
Proof.
  intros Hop Hw; apply ignored_wf_spos; destruct (op_evals_ig _ _ _ _ Hop (proj1 (ignored_wf_spos _) Hw)) as [[Hf1 Ha1] Hv].
  split; [| exact Ha1]; intros x Hx; unfold frame_vals in Hx; simpl in Hx.
  destruct Hx as [<- | [<- | [<- | Hx]]]; [apply ig_bot | exact Hv | apply ig_bot | apply Hf1; exact Hx].
Qed.

Lemma match_write_ignored_wf o o' p pi pi' v w l t0 t1 :
  read_at o p MImm pi v ->
  (v = VSymbolic (TSum t0 t1) /\ pi' = pi \/
   v = VShrLoan l (VSymbolic (TSum t0 t1)) /\ pi' = push_backf PiUnloan pi) ->
  (w = VLeft (sym_of t0) t1 \/ w = VRight t0 (sym_of t1)) ->
  state_updates pi' o w o' -> ignored_wf o -> ignored_wf o'.
Proof.
  intros [_ Hfp] Hv Hw' Hu Hw; apply ignored_wf_spos.
  assert (Hold : fp_applies pi' o (VSymbolic (TSum t0 t1))).
  { destruct Hv as [[-> ->] | [-> ->]]; [exact Hfp | exact (fp_applies_app _ _ _ _ _ Hfp (DPUnloan _ _ _ _ (DPNil _)))]. }
  apply (state_updates_ig _ _ _ _ _ Hu Hold); [apply ig_leaf; [exact I | intros ? E; discriminate] | | exact (proj1 (ignored_wf_spos _) Hw)].
  destruct Hw' as [-> | ->]; [apply (nob_left _ ig_leafy) | apply (nob_right _ ig_leafy)]; apply ig_sym.
Qed.

(** * Abstraction elements *)

Notation aw := (spos (fun _ => True) elem_shape).

Lemma abs_locs_wf_spos o : abs_locs_wf o <-> aw o.
Proof. split; [intro H; split; [intros; exact I | exact H] | intros [_ H]; exact H]. Qed.

Lemma leaf_no_locs v : leafy v -> (forall l t, v <> VMutLoan l t) -> val_has_no_locs v.
Proof.
  intros Hl Hm x Hc; inversion Hc as [? dp ? sv Hd Hb]; subst; inversion Hd; subst; simpl in Hl; try contradiction.
  inversion Hb as [? ? Hme | ? ? Hs | ? ? | ? ?]; subst; simpl in Hl; try contradiction.
  - inversion Hme; subst; exact Hl.
  - inversion Hs; subst; exact Hl.
  - exact (Hm _ _ eq_refl).
Qed.

Lemma elem_has_loc e : elem_shape e -> exists l, val_contains_loc l e.
Proof.
  destruct 1; eexists; apply vcl_here;
    [apply IsMutLoan | apply IsShrLoan | apply IsShrEntry; econstructor; constructor | apply IsMutEntry; econstructor; constructor].
Qed.

Lemma elem_updates e dq w e' x :
  elem_shape e -> val_updates dq e w e' -> dp_applies dq e x -> val_has_no_locs x -> val_has_no_locs w -> elem_shape e'.
Proof.
  intros He Hu Hd Hx Hw.
  destruct dq as [| s dq].
  - inversion Hd; subst; destruct (elem_has_loc _ He) as [l Hl]; exfalso; exact (Hx _ Hl).
  - assert (Hsub : forall c c', val_updates dq c w c' -> val_has_no_locs c -> val_has_no_locs c').
    { intros c c' Hcu Hc y Hy; destruct (val_updates_locs _ _ _ _ _ Hcu Hy) as [H | H]; [exact (Hc _ H) | exact (Hw _ H)]. }
    destruct He as [l t | l c Hc | l t u | l t c Hc]; inversion Hu; subst.
    + constructor; exact (Hsub _ _ ltac:(eassumption) Hc).
    + match goal with Hv : vp_applies _ (SingleBorrow _ (BShared _ _)) (BMut _ _) |- _ => inversion Hv end.
    + match goal with Hv : vp_applies _ (SingleBorrow _ (BMut _ _)) (BMut _ _), Hb : borrow_updates _ _ _ _ |- _ =>
        inversion Hv; subst; inversion Hb; subst end.
      constructor; exact (Hsub _ _ ltac:(eassumption) Hc).
Qed.

Lemma state_updates_aw fp o w o' :
  state_updates fp o w o' -> aw o ->
  (in_abs (fst fp) -> exists old, fp_applies fp o old /\ val_has_no_locs old /\ val_has_no_locs w) -> aw o'.
Proof.
  intros (b & b' & Hg & Hv & Hs) Ho Hc.
  apply (spos_set _ _ _ _ _ _ Hs Ho); [intros; exact I | intro Hin].
  destruct (Hc Hin) as (old & [b0 [Hg0 Hd0]] & Hold & Hw).
  rewrite Hg in Hg0; injection Hg0 as <-.
  exact (elem_updates _ _ _ _ _ (proj1 (spos_get _ _ _ _ _ Ho Hg) Hin) Hv Hd0 Hold Hw).
Qed.

Lemma state_updates_frame_aw fp o w o' : state_updates fp o w o' -> aw o -> ~ in_abs (fst fp) -> aw o'.
Proof. intros Hu Ho Hn; apply (state_updates_aw _ _ _ _ Hu Ho); intro H; contradiction. Qed.

Lemma elem_entry_root e dq t bc q b :
  elem_shape e -> dp_applies dq e (VBorrow t bc) -> vp_applies q bc b -> (forall k, b <> BDead k) ->
  dq = [] /\ e = VBorrow t bc /\ bc = SingleBorrow VPEpsilon b.
Proof.
  intros He Hd Hq Hb.
  assert (Hloc : exists l, val_contains_loc l (VBorrow t bc)).
  { destruct b as [l c | l u | k]; [| | exfalso; exact (Hb k eq_refl)]; exists l;
      [exact (entry_contains_in _ _ _ _ _ Hq (or_introl eq_refl)) | exact (entry_contains_in _ _ _ _ _ Hq eq_refl)]. }
  destruct Hloc as [l Hl].
  destruct He as [l0 t0 | l0 c Hc | l0 t0 u | l0 t0 c Hc]; inversion Hd; subst.
  - exfalso; exact (Hc l (sub_loc _ _ _ _ ltac:(eassumption) Hl)).
  - inversion Hq; subst; auto.
  - match goal with Hv : vp_applies _ (SingleBorrow VPEpsilon (BShared _ _)) _ |- _ => inversion Hv end.
  - inversion Hq; subst; auto.
  - exfalso; match goal with Hv : vp_applies _ _ (BMut _ ?v0), Hs : dp_applies _ ?v0 _ |- _ => inversion Hv; subst; exact (Hc l (sub_loc _ _ _ _ Hs Hl)) end.
Qed.

(** An entry write that relabels a live entry of the same kind and content,
    or writes outside the abstractions. *)
Lemma state_updates_entry_aw fea o b' o' :
  state_updates_entry fea o b' o' -> aw o ->
  (in_abs (fst fea) -> exists b, fea_applies fea o b /\
     ((exists l v l', b = BMut l v /\ b' = BMut l' v) \/ (exists l u l', b = BShared l u /\ b' = BShared l' u))) ->
  aw o'.
Proof.
  intros (bv & bv' & Hg & (t & bc & bc' & Hd & Hb & Hu) & Hs) Ho Hc.
  apply (spos_set _ _ _ _ _ _ Hs Ho); [intros; exact I | intro Hin].
  destruct (Hc Hin) as (b & [bv0 [Hg0 (t0 & bc0 & Hd0 & Hq0)]] & Hk).
  rewrite Hg in Hg0; injection Hg0 as <-.
  pose proof (dp_applies_det _ _ _ _ Hd0 Hd) as E; injection E as -> ->.
  pose proof (proj1 (spos_get _ _ _ _ _ Ho Hg) Hin) as He.
  destruct (elem_entry_root _ _ _ _ _ _ He Hd Hq0) as (Hdq & -> & ->);
    [destruct Hk as [(? & ? & ? & -> & _) | (? & ? & ? & -> & _)]; intros k E; discriminate |].
  rewrite Hdq in Hu; inversion Hu; subst; inversion Hq0; subst; inversion Hb; subst.
  assert (Eq : snd (snd fea) = VPEpsilon) by (inversion Hb; reflexivity); rewrite Eq in *.
  destruct Hk as [(l & v & l' & E1 & ->) | (l & u & l' & E1 & ->)]; subst; inversion He; subst; constructor; assumption.
Qed.

Lemma entry_frame_aw fea o b' o' : state_updates_entry fea o b' o' -> aw o -> ~ in_abs (fst fea) -> aw o'.
Proof. intros Hu Ho Hn; apply (state_updates_entry_aw _ _ _ _ Hu Ho); intro H; contradiction. Qed.

Lemma to_abs_aw : forall v a, to_abs v a -> forall r e, In r a -> In e r -> elem_shape e.
Proof.
  apply (to_abs_mut (fun v a _ => forall r e, In r a -> In e r -> elem_shape e)
           (fun b a _ => forall r e, In r a -> In e r -> elem_shape e)
           (fun bc a _ => forall r e, In r a -> In e r -> elem_shape e)); simpl.
  - intros ? ? r e [].
  - intros; eauto.
  - intros l t r e [<- | []] [<- | []]; constructor.
  - intros l c Hn r e [<- | []] [<- | []]; constructor; exact Hn.
  - intros vl al vr ar ? IHl ? IHr r0 e Hr; apply in_app_or in Hr as [Hr | Hr]; eauto.
  - intros; eauto.
  - intros l t r e [<- | []] [<- | []]; constructor.
  - intros l v va ? ? ? IH r e [<- | []] [<- | Hin].
    + constructor; apply ignored_has_no_locs.
    + apply in_concat in Hin as [r' [Hr' He]]; eauto.
  - intros ? r e [].
  - intros; eauto.
  - intros b0 b1 a0 a1 ? IH0 ? IH1 r e Hr; apply in_app_or in Hr as [Hr | Hr]; eauto.
Qed.

Lemma elem_shape_relabel l0 l1 e : elem_shape e -> elem_shape (relabel_val l0 l1 e).
Proof.
  destruct 1 as [l t | l c Hc | l t u | l t c Hc]; simpl.
  - constructor.
  - rewrite (relabel_val_absent _ _ _ (Hc _) (Hc _)); constructor; exact Hc.
  - constructor.
  - rewrite (relabel_val_absent _ _ _ (Hc _) (Hc _)); constructor; exact Hc.
Qed.

Lemma give_back_frame_aw fp w o v o' : give_back fp w o v o' -> aw o -> aw o'.
Proof.
  destruct 1 as [fp w o v o' Hn _ Hu | v e FR an ahd ahd' atl abtl _]; intro Ho.
  - exact (state_updates_frame_aw _ _ _ _ Hu Ho Hn).
  - exact (spos_drop_elem _ _ _ _ _ _ _ _ _ Ho).
Qed.

Lemma replace_entries_aw feas olds news o o' :
  replace_entries_at feas olds news o o' ->
  Forall2 (fun b b' => exists l u l', b = BShared l u /\ b' = BShared l' u) olds news -> aw o -> aw o'.
Proof.
  induction 1 as [| feas bs bs' fea b b' o0 o1 o2 Hr IH Ha Hu]; intros Hn Hf; [exact Hf |].
  inversion Hn as [| ? ? ? ? Hbb Hn']; subst.
  eapply state_updates_entry_aw; [exact Hu | exact (IH Hn' Hf) | intros _; exists b; split; [exact Ha | right; exact Hbb]].
Qed.

Lemma env_reorg_aw o o' : env_reorg o o' -> aw o -> aw o'.
Proof.
  intros H Hf; destruct H.
  - exact (give_back_frame_aw _ _ _ _ _ H0 Hf).
  - exact (entry_frame_aw _ _ _ _ H3 Hf H0).
  - exact (give_back_frame_aw _ _ _ _ _ H4 (entry_frame_aw _ _ _ _ H3 Hf H0)).
  - apply (state_updates_aw _ _ _ _ H1 Hf); intros _; exists (VBorrow t bc).
    split; [exact H | split; [exact (dead_no_locs _ _ H0) | intro x; apply bot_of_no_locs]].
  - eapply spos_end_abstraction; [| exact Hf]; eapply Forall2_impl; [| exact H]; intros; exact I.
Qed.

Lemma le1_aw o o' : le1 o o' -> aw o -> aw o'.
Proof.
  intros H Hf; destruct H.
  - eapply spos_to_abs; [| exact Hf]; exact (to_abs_aw _ _ H).
  - apply (state_updates_aw _ _ _ _ H0 Hf); intros _; exists v; split; [exact H | split; [exact H1 |]].
    apply leaf_no_locs; [exact I | intros ? ? E; discriminate].
  - apply spos_push_anon; [| exact I].
    exact (state_updates_frame_aw _ _ _ _ H0 Hf (fun C => H2 (or_introl C))).
  - apply spos_push_anon; [| exact I].
    apply (state_updates_entry_aw _ _ _ _ H2 Hf); intros C; exfalso; exact (H C).
  - exact (spos_merge _ _ _ _ _ _ _ _ H Hf).
  - apply spos_push_anon; [| exact I].
    apply (state_updates_entry_aw _ _ _ _ H1 Hf); intros _; exists (BMut l0 v); split; [exact H0 | left; eauto].
  - exact (give_back_frame_aw _ _ _ _ _ H0 Hf).
  - apply spos_push_abs.
    + destruct H4 as [feas Hr]; apply (replace_entries_aw _ _ _ _ _ Hr); [| exact Hf].
      apply Forall2_repeat; eauto.
    + intros e [<- | [<- | []]]; constructor; apply strip_outer_loans_no_locs; assumption.
  - eapply spos_perm_abs; [exact H | exact Hf].
  - eapply spos_perm_in_abs; [exact H | exact Hf].
  - eapply spos_perm_anons; [exact H | exact Hf].
  - eapply spos_drop_covered; exact Hf.
  - eapply spos_empty_abs; exact Hf.
  - exact (spos_push_anon _ _ _ _ Hf I).
  - exact (spos_push_anon _ _ _ _ Hf I).
  - exact (spos_push_anon _ _ _ _ Hf I).
  - apply (spos_relabel _ _ _ _ _); [intros; exact I | apply elem_shape_relabel | exact Hf].
Qed.

Lemma read_write_frame_aw o p k v w o' : read_write o p k v w o' -> k <> MImm -> aw o -> aw o'.
Proof.
  intros (pi & [Hpa _] & Hu) Hk Ho; apply (state_updates_frame_aw _ _ _ _ Hu Ho).
  rewrite (place_address_frame _ _ _ _ Hpa Hk); apply frame_not_abs.
Qed.

Lemma op_evals_aw o op v o' : op_evals o op v o' -> aw o -> aw o'.
Proof. induction 1; eauto using read_write_frame_aw. intro Ho; exact (read_write_frame_aw _ _ _ _ _ _ H ltac:(discriminate) Ho). Qed.

Lemma borrow_at_aw o p k b o' : borrow_at o p k b o' -> aw o -> aw o'.
Proof.
  destruct 1 as [o o' p v l Hrw _ _ _ | o o' p pi v l _ _ _ Hs]; intro Hf.
  - exact (read_write_frame_aw _ _ _ _ _ _ Hrw ltac:(discriminate) Hf).
  - destruct Hs as [pi l0 v0 o | pi v l o o' Hna _ _ Hu | pi v l o r i dp2 lk vk _ _ _ _ _].
    + exact Hf.
    + apply (state_updates_frame_aw _ _ _ _ Hu Hf); intros (r & i & E); exact (Hna r i E).
    + apply (spos_push_abs _ _ _ _ Hf); intros e [<- | [<- | []]]; constructor; apply sym_of_no_locs.
Qed.

Lemma assign_val_aw o p v o' : assign_val_evals o p v o' -> aw o -> aw o'.
Proof.
  destruct 1 as [o v p vp o' Hrw _]; intro Hf.
  exact (spos_push_anon _ _ _ _ (read_write_frame_aw _ _ _ _ _ _ Hrw ltac:(discriminate) Hf) I).
Qed.

Lemma env_reorg_abs_locs_wf o o' : env_reorg o o' -> abs_locs_wf o -> abs_locs_wf o'.
Proof. intros H Hw; apply abs_locs_wf_spos; exact (env_reorg_aw _ _ H (proj1 (abs_locs_wf_spos _) Hw)). Qed.

Lemma le1_abs_locs_wf o o' : le1 o o' -> abs_locs_wf o -> abs_locs_wf o'.
Proof. intros H Hw; apply abs_locs_wf_spos; exact (le1_aw _ _ H (proj1 (abs_locs_wf_spos _) Hw)). Qed.

Lemma assign_abs_locs_wf o p r o' : assign_evals o p r o' -> abs_locs_wf o -> abs_locs_wf o'.
Proof.
  destruct 1 as [o r v o1 p o' Hr Ha]; intro Hw; apply abs_locs_wf_spos.
  apply (assign_val_aw _ _ _ _ Ha); destruct Hr as [o2 op v2 o3 H | o2 o3 p2 V t bc _ _ H].
  - exact (op_evals_aw _ _ _ _ H (proj1 (abs_locs_wf_spos _) Hw)).
  - destruct H as [o4 o5 p3 q k b H | o0 o4 o5 p3 k0 k1 b0 b1 H0 H1].
    + exact (borrow_at_aw _ _ _ _ _ H (proj1 (abs_locs_wf_spos _) Hw)).
    + pose proof (borrow_at_aw _ _ _ _ _ H0 (proj1 (abs_locs_wf_spos _) Hw)) as H2.
      exact (spos_pop_anon _ _ _ _ (borrow_at_aw _ _ _ _ _ H1 (spos_push_anon _ _ _ _ H2 I))).
Qed.

Lemma exit_abs_locs_wf p o o' :
  exit_fn p (Finished RRet o) (Finished RUnit o') -> abs_locs_wf o -> abs_locs_wf o'.
Proof.
  inversion 1 as [| | p' v o_end o1 o2 Hpop Ha]; subst; intro Hw; apply abs_locs_wf_spos.
  destruct (pop_frame_spos _ _ _ _ _ Hpop (proj1 (abs_locs_wf_spos _) Hw)) as [Hf1 _].
  exact (assign_val_aw _ _ _ _ Ha Hf1).
Qed.

Lemma call_entry_abs_locs_wf o o1 op v tloc tret :
  op_evals o op v o1 -> abs_locs_wf o ->
  abs_locs_wf {| frames := {| locv := bot_of tloc; inv := v; retv := bot_of tret |} :: frames o1;
                 anons := anons o1; abs := abs o1 |}.
Proof.
  intros Hop Hw; apply abs_locs_wf_spos; destruct (op_evals_aw _ _ _ _ Hop (proj1 (abs_locs_wf_spos _) Hw)) as [_ Ha1].
  split; [intros; exact I | exact Ha1].
Qed.

Lemma match_write_abs_locs_wf o o' p pi pi' v w l t0 t1 :
  read_at o p MImm pi v ->
  (v = VSymbolic (TSum t0 t1) /\ pi' = pi \/
   v = VShrLoan l (VSymbolic (TSum t0 t1)) /\ pi' = push_backf PiUnloan pi) ->
  (w = VLeft (sym_of t0) t1 \/ w = VRight t0 (sym_of t1)) ->
  state_updates pi' o w o' -> abs_locs_wf o -> abs_locs_wf o'.
Proof.
  intros [_ Hfp] Hv Hw' Hu Hw; apply abs_locs_wf_spos.
  apply (state_updates_aw _ _ _ _ Hu (proj1 (abs_locs_wf_spos _) Hw)); intros _; exists (VSymbolic (TSum t0 t1)).
  split; [destruct Hv as [[-> ->] | [-> ->]]; [exact Hfp | exact (fp_applies_app _ _ _ _ _ Hfp (DPUnloan _ _ _ _ (DPNil _)))] |].
  split; [apply leaf_no_locs; [exact I | intros ? ? E; discriminate] |].
  intros x Hx; destruct Hw' as [-> | ->]; [apply vcl_left in Hx | apply vcl_right in Hx]; exact (sym_of_no_locs _ _ Hx).
Qed.

(** * Bottoms *)

Definition bt (sv : val) : Prop := (exists t, sv = VBot t) \/ (exists t bc, sv = VBorrow t bc /\ has_dead_entry bc).

Notation inside := dp_inside_borrowed_val.

(** No bottom, a dead entry counted as one. *)
Definition clean (u : val) : Prop := forall dq sv, dp_applies dq u sv -> ~ bt sv.

Definition bp (v : val) : Prop := forall dp sv, dp_applies dp v sv -> inside dp -> ~ bt sv.

Lemma no_bottoms_clean u : no_bottoms u <-> clean u.
Proof.
  split.
  - intros H dq sv Hd [(t & ->) | (t & bc & -> & Hdead)]; apply H; [left | right]; eauto 6.
  - intros H [(dp & t & Hd) | (dp & t & bc & Hd & Hdead)];
      [exact (H _ _ Hd (or_introl (ex_intro _ t eq_refl))) | exact (H _ _ Hd (or_intror (ex_intro _ t (ex_intro _ bc (conj eq_refl Hdead)))))].
Qed.

Lemma bots_plain_sall o : bots_plain o <-> sall bp o.
Proof.
  split.
  - intros H y Hy dp sv Hd Hin [(t & ->) | (t & bc & -> & Hdead)]; destruct (H _ Hy) as [H1 H2];
      [exact (H1 _ _ Hd Hin) | exact (H2 _ _ _ Hd Hdead Hin)].
  - intros H y Hy; split; [intros dp t Hd Hin | intros dp t bc Hd Hdead Hin]; apply (H _ Hy _ _ Hd Hin); [left | right]; eauto.
Qed.

Lemma clean_sub dp v x : dp_applies dp v x -> clean v -> clean x.
Proof. intros Hd Hc dq sv Hs; exact (Hc _ _ (dp_applies_app _ _ _ _ _ Hd Hs)). Qed.

Lemma clean_bp v : clean v -> bp v.
Proof. intros H dp sv Hd _; exact (H _ _ Hd). Qed.

Lemma bp_sub dp v x : dp_applies dp v x -> bp v -> bp x.
Proof. intros Hd Hb dq sv Hs Hin; exact (Hb _ _ (dp_applies_app _ _ _ _ _ Hd Hs) (inside_app_r _ _ Hin)). Qed.

Lemma bp_under dp v x : dp_applies dp v x -> inside dp -> bp v -> clean x.
Proof. intros Hd Hin Hb dq sv Hs; exact (Hb _ _ (dp_applies_app _ _ _ _ _ Hd Hs) (inside_app_l _ _ Hin)). Qed.

Lemma bp_pair a b : bp a -> bp b -> bp (VPair a b).
Proof.
  intros Ha Hb dq sv Hd Hin; inversion Hd; subst; [exfalso; exact (not_inside_nil Hin) | eapply Ha | eapply Hb];
    try eassumption; eapply inside_proj; eassumption.
Qed.

Lemma bp_left a t : bp a -> bp (VLeft a t).
Proof.
  intros Ha dq sv Hd Hin; inversion Hd; subst; [exfalso; exact (not_inside_nil Hin) | eapply Ha];
    try eassumption; eapply inside_proj; eassumption.
Qed.

Lemma bp_right t a : bp a -> bp (VRight t a).
Proof.
  intros Ha dq sv Hd Hin; inversion Hd; subst; [exfalso; exact (not_inside_nil Hin) | eapply Ha];
    try eassumption; eapply inside_proj; eassumption.
Qed.

Lemma bp_shr_loan l a : clean a -> bp (VShrLoan l a).
Proof.
  intros Ha dq sv Hd Hin; inversion Hd; subst; [exfalso; exact (not_inside_nil Hin) |].
  eapply Ha; eassumption.
Qed.

Lemma bp_borrow t bc : (forall q l v, vp_applies q bc (BMut l v) -> clean v) -> bp (VBorrow t bc).
Proof.
  intros He dq sv Hd Hin; inversion Hd as [| | | | | | t' bc' q l v0 sv' dp He' Hd']; subst;
    [exfalso; exact (not_inside_nil Hin) | exact (He _ _ _ He' _ _ Hd')].
Qed.

Lemma bp_dead_ref t bc : all_dead bc = true -> bp (VBorrow t bc).
Proof. intro E; apply bp_borrow; intros q l v He; destruct (all_dead_no_mut _ _ _ _ E He). Qed.

Lemma bp_leaf v : leafy v -> bp v.
Proof. intros Hl dq sv Hd Hin; inversion Hd; subst; simpl in Hl; try contradiction; exfalso; exact (not_inside_nil Hin). Qed.

Lemma bp_entry t bc q l v : bp (VBorrow t bc) -> vp_applies q bc (BMut l v) -> clean v.
Proof. intros Hb He; exact (bp_under [PiUnbor q] _ _ (DPUnbor _ _ _ _ _ _ _ He (DPNil _)) (or_intror (ex_intro _ q (or_introl eq_refl))) Hb). Qed.

Lemma bp_loan l u : bp (VShrLoan l u) -> clean u.
Proof. intro Hb; exact (bp_under [PiUnloan] _ _ (DPUnloan _ _ _ _ (DPNil _)) (or_introl (or_introl eq_refl)) Hb). Qed.

Lemma clean_leaf v : leafy v -> (forall t, v <> VBot t) -> clean v.
Proof.
  intros Hl Hb dq sv Hd; inversion Hd; subst; simpl in Hl; try contradiction.
  intros [(t & ->) | (t & bc & E & _)]; [exact (Hb t eq_refl) | subst; exact Hl].
Qed.

Lemma clean_pair a b : clean a -> clean b -> clean (VPair a b).
Proof.
  intros Ha Hb dq sv Hd; inversion Hd; subst; [intros [(t & E) | (t & bc & E & _)]; discriminate | eapply Ha | eapply Hb]; eassumption.
Qed.

Lemma clean_left a t : clean a -> clean (VLeft a t).
Proof. intros Ha dq sv Hd; inversion Hd; subst; [intros [(t' & E) | (t' & bc & E & _)]; discriminate | eapply Ha; eassumption]. Qed.

Lemma clean_right t a : clean a -> clean (VRight t a).
Proof. intros Ha dq sv Hd; inversion Hd; subst; [intros [(t' & E) | (t' & bc & E & _)]; discriminate | eapply Ha; eassumption]. Qed.

Lemma clean_shr_loan l a : clean a -> clean (VShrLoan l a).
Proof. intros Ha dq sv Hd; inversion Hd; subst; [intros [(t' & E) | (t' & bc & E & _)]; discriminate | eapply Ha; eassumption]. Qed.

Lemma clean_borrow t bc : ~ has_dead_entry bc -> (forall q l v, vp_applies q bc (BMut l v) -> clean v) -> clean (VBorrow t bc).
Proof.
  intros Hn He dq sv Hd; inversion Hd as [| | | | | | t' bc' q l v0 sv' dp He' Hd']; subst; [| exact (He _ _ _ He' _ _ Hd')].
  intros [(t' & E) | (t' & bc' & E & Hdead)]; [discriminate | injection E as <- <-; exact (Hn Hdead)].
Qed.

Lemma clean_root_ref t bc : clean (VBorrow t bc) -> ~ has_dead_entry bc.
Proof. intros H Hd; exact (H [] _ (DPNil _) (or_intror (ex_intro _ t (ex_intro _ bc (conj eq_refl Hd))))). Qed.

Lemma dead_entry_update q bc l v bc' :
  borrow_updates q bc (BMut l v) bc' -> has_dead_entry bc' -> has_dead_entry bc.
Proof.
  intros Hb (q' & k & He); destruct (borrow_updates_from _ _ _ _ _ _ Hb He) as [E | Ho]; [discriminate | exists q', k; exact Ho].
Qed.

Lemma clean_updates dp v w v' : val_updates dp v w v' -> clean v -> clean w -> clean v'.
Proof.
  induction 1 as [v w _ | v w v' t pi _ IH | v w v' t pi _ IH | v0 v1 w v0' pi _ IH | v0 v1 w v1' pi _ IH
                 | v w v' l pi _ IH | t bc bc_new q pi l v_old w v_new He _ IH Hb]; intros Hv Hw.
  - exact Hw.
  - apply clean_left, IH; [exact (clean_sub _ _ _ (DPLeft _ _ _ _ (DPNil _)) Hv) | exact Hw].
  - apply clean_right, IH; [exact (clean_sub _ _ _ (DPRight _ _ _ _ (DPNil _)) Hv) | exact Hw].
  - apply clean_pair; [apply IH; [exact (clean_sub _ _ _ (DPPair0 _ _ _ _ (DPNil _)) Hv) | exact Hw] | exact (clean_sub _ _ _ (DPPair1 _ _ _ _ (DPNil _)) Hv)].
  - apply clean_pair; [exact (clean_sub _ _ _ (DPPair0 _ _ _ _ (DPNil _)) Hv) | apply IH; [exact (clean_sub _ _ _ (DPPair1 _ _ _ _ (DPNil _)) Hv) | exact Hw]].
  - apply clean_shr_loan, IH; [exact (clean_sub _ _ _ (DPUnloan _ _ _ _ (DPNil _)) Hv) | exact Hw].
  - apply clean_borrow.
    + intro Hd; exact (clean_root_ref _ _ Hv (dead_entry_update _ _ _ _ _ Hb Hd)).
    + intros q' l' v' He'; destruct (borrow_updates_from _ _ _ _ _ _ Hb He') as [E | Ho].
      * injection E as <- <-; apply IH; [exact (clean_sub _ _ _ (DPUnbor _ _ _ _ _ _ _ He (DPNil _)) Hv) | exact Hw].
      * exact (clean_sub _ _ _ (DPUnbor _ _ _ _ _ _ _ Ho (DPNil _)) Hv).
Qed.

Lemma val_updates_bp dp v w v' : val_updates dp v w v' -> bp v -> bp w -> (inside dp -> clean w) -> bp v'.
Proof.
  induction 1 as [v w _ | v w v' t pi Hu IH | v w v' t pi Hu IH | v0 v1 w v0' pi Hu IH | v0 v1 w v1' pi Hu IH
                 | v w v' l pi Hu IH | t bc bc_new q pi l v_old w v_new He Hu IH Hb]; intros Hv Hw Hin.
  - exact Hw.
  - apply bp_left, IH; [exact (bp_sub _ _ _ (DPLeft _ _ _ _ (DPNil _)) Hv) | exact Hw | intro I0; apply Hin, inside_cons, I0].
  - apply bp_right, IH; [exact (bp_sub _ _ _ (DPRight _ _ _ _ (DPNil _)) Hv) | exact Hw | intro I0; apply Hin, inside_cons, I0].
  - apply bp_pair; [apply IH; [exact (bp_sub _ _ _ (DPPair0 _ _ _ _ (DPNil _)) Hv) | exact Hw | intro I0; apply Hin, inside_cons, I0]
                   | exact (bp_sub _ _ _ (DPPair1 _ _ _ _ (DPNil _)) Hv)].
  - apply bp_pair; [exact (bp_sub _ _ _ (DPPair0 _ _ _ _ (DPNil _)) Hv)
                   | apply IH; [exact (bp_sub _ _ _ (DPPair1 _ _ _ _ (DPNil _)) Hv) | exact Hw | intro I0; apply Hin, inside_cons, I0]].
  - apply bp_shr_loan; apply (clean_updates _ _ _ _ Hu (bp_loan _ _ Hv)), Hin; left; left; reflexivity.
  - apply bp_borrow; intros q' l' v' He'; destruct (borrow_updates_from _ _ _ _ _ _ Hb He') as [E | Ho].
    + injection E as <- <-; apply (clean_updates _ _ _ _ Hu (bp_entry _ _ _ _ _ Hv He)), Hin; right; exists q; left; reflexivity.
    + exact (bp_entry _ _ _ _ _ Hv Ho).
Qed.

Lemma state_updates_bp fp o w o' :
  state_updates fp o w o' -> sall bp o -> bp w -> (inside (snd fp) -> clean w) -> sall bp o'.
Proof.
  intros (b & b' & Hg & Hv & Hs) Ho Hw Hin.
  apply (sall_set _ _ _ _ _ Hs Ho); exact (val_updates_bp _ _ _ _ Hv (sall_get _ _ _ _ Ho Hg) Hw Hin).
Qed.

Lemma state_updates_clean fp o w o' : state_updates fp o w o' -> sall bp o -> clean w -> sall bp o'.
Proof. intros Hu Ho Hw; exact (state_updates_bp _ _ _ _ Hu Ho (clean_bp _ Hw) (fun _ => Hw)). Qed.

Lemma fp_applies_bp fp o x : fp_applies fp o x -> sall bp o -> bp x.
Proof. intros [b [Hg Hd]] Hs; exact (bp_sub _ _ _ Hd (sall_get _ _ _ _ Hs Hg)). Qed.

Lemma fp_bt_outside fp o x : fp_applies fp o x -> bt x -> sall bp o -> ~ inside (snd fp).
Proof. intros [b [Hg Hd]] Hx Hs Hin; exact (sall_get _ _ _ _ Hs Hg _ _ Hd Hin Hx). Qed.

(** An entry write whose new content is an old entry's, or none; a dead
    entry only outside every loan and entry. *)
Lemma state_updates_entry_bp fea o b' o' :
  state_updates_entry fea o b' o' -> sall bp o ->
  (forall l v t bc, b' = BMut l v -> fp_applies (fea_path fea) o (VBorrow t bc) -> exists q0 l0, vp_applies q0 bc (BMut l0 v)) ->
  (forall k, b' = BDead k -> ~ inside (fst (snd fea))) ->
  sall bp o'.
Proof.
  intros Hu Ho Hb' Hd.
  destruct (state_updates_entry_inv _ _ _ _ Hu) as (t & bc & bc' & Hfp & Hb & Hup).
  assert (Hent : forall q l v, vp_applies q bc' (BMut l v) -> exists q0 l0, vp_applies q0 bc (BMut l0 v)).
  { intros q l v Hq; destruct (borrow_updates_from _ _ _ _ _ _ Hb Hq) as [E | Hold]; [| eauto].
    exact (Hb' _ _ _ _ (eq_sym E) Hfp). }
  pose proof (fp_applies_bp _ _ _ Hfp Ho) as Hr.
  apply (state_updates_bp _ _ _ _ Hup Ho).
  - apply bp_borrow; intros q l v Hq; destruct (Hent _ _ _ Hq) as (q0 & l0 & Hq0); exact (bp_entry _ _ _ _ _ Hr Hq0).
  - intro Hin; destruct Hfp as [bv [Hg Hdp]].
    pose proof (bp_under _ _ _ Hdp Hin (sall_get _ _ _ _ Ho Hg)) as Hc.
    apply clean_borrow.
    + intros (q & k & Hq); destruct (borrow_updates_from _ _ _ _ _ _ Hb Hq) as [E | Hold].
      * subst b'; exact (Hd k eq_refl Hin).
      * exact (clean_root_ref _ _ Hc (ex_intro _ q (ex_intro _ k Hold))).
    + intros q l v Hq; destruct (Hent _ _ _ Hq) as (q0 & l0 & Hq0).
      exact (clean_sub _ _ _ (DPUnbor _ _ _ _ _ _ _ Hq0 (DPNil _)) Hc).
Qed.

Lemma entry_relabel_bp fea o l0 l1 v o' :
  fea_applies fea o (BMut l0 v) -> state_updates_entry fea o (BMut l1 v) o' -> sall bp o -> sall bp o'.
Proof.
  intros Ha Hu Ho; apply (state_updates_entry_bp _ _ _ _ Hu Ho); [| intros k E; discriminate].
  intros l v' t bc E Hfp; injection E as <- <-.
  destruct (fea_applies_inv _ _ _ Ha) as (t' & bc' & Hfp' & He).
  pose proof (fp_applies_det _ _ _ _ Hfp' Hfp) as E; injection E as -> ->; eauto.
Qed.

Lemma entry_dead_bp fea o k o' :
  state_updates_entry fea o (BDead k) o' -> ~ inside (fst (snd fea)) -> sall bp o -> sall bp o'.
Proof.
  intros Hu Hn Ho; apply (state_updates_entry_bp _ _ _ _ Hu Ho); [intros l v t bc E; discriminate | intros k' _; exact Hn].
Qed.

Lemma bp_bot t : bp (bot_of t).
Proof. induction t; simpl; try (apply bp_leaf; exact I); apply bp_pair; assumption. Qed.

Lemma clean_sym t : clean (sym_of t).
Proof. induction t; simpl; try (apply clean_leaf; [exact I | intros ? E; discriminate]); apply clean_pair; assumption. Qed.

Lemma clean_strip_outer_loans v :
  no_mut_loans v -> no_borrows v -> no_bottoms v -> clean v -> clean (strip_outer_loans v).
Proof.
  intros Hsm Hsb Hsn; rewrite (strip_outer_loans_total_eq v Hsm Hsb Hsn); clear Hsm Hsb Hsn.
  induction v; simpl; intro H; try exact H.
  - apply clean_pair; [apply IHv1 | apply IHv2]; [exact (clean_sub _ _ _ (DPPair0 _ _ _ _ (DPNil _)) H) | exact (clean_sub _ _ _ (DPPair1 _ _ _ _ (DPNil _)) H)].
  - apply clean_left, IHv; exact (clean_sub _ _ _ (DPLeft _ _ _ _ (DPNil _)) H).
  - apply clean_right, IHv; exact (clean_sub _ _ _ (DPRight _ _ _ _ (DPNil _)) H).
  - apply clean_sym.
  - apply IHv; exact (clean_sub _ _ _ (DPUnloan _ _ _ _ (DPNil _)) H).
  - apply clean_leaf; [exact I | intros ? E; discriminate].
Qed.

Lemma clean_shr_ref t q l u : clean (VBorrow t (SingleBorrow q (BShared l u))).
Proof.
  apply clean_borrow; [intros (q' & k & He); inversion He | intros q' l' v He; inversion He].
Qed.

Lemma dead_relabel l0 l1 bc : has_dead_entry (relabel_content l0 l1 bc) -> has_dead_entry bc.
Proof.
  intros (q & k & He); destruct bc as [q0 b | b0 b1]; simpl in He; inversion He; subst;
    match goal with H : relabel_entry _ _ _ ?b = _ |- _ => destruct b; simpl in H; try discriminate end;
    eexists; eexists; constructor.
Qed.

Lemma bt_relabel l0 l1 sv : bt (relabel_val l0 l1 sv) -> bt sv.
Proof.
  destruct sv; intros [(t' & E) | (t' & bc' & E & Hd)]; try discriminate; [left; exists t'; exact E |].
  right; exists t, b; split; [reflexivity |]; rewrite relabel_borrow in E; injection E as _ <-.
  exact (dead_relabel _ _ _ Hd).
Qed.

Lemma pa_move_outside o pi v p pi' : place_address_aux o pi v p MMove pi' -> ~ inside (snd pi) -> ~ inside (snd pi').
Proof.
  remember MMove as k eqn:Ek; induction 1; intros Hn; subst; try discriminate; auto;
    apply IHplace_address_aux; auto; intro Hc; apply inside_push_back in Hc as [Hc | [E | (q & E)]];
    first [exact (Hn Hc) | discriminate E].
Qed.

Lemma place_address_move_outside o p pi : place_address o p MMove pi -> ~ inside (snd pi).
Proof. intros [bigv [_ Hpa]]; exact (pa_move_outside _ _ _ _ _ Hpa not_inside_nil). Qed.

Lemma place_address_root o x k pi : place_address o (PNil, x) k pi -> snd pi = [].
Proof. intros [bigv [_ Hpa]]; simpl in Hpa; inversion Hpa; subst; [reflexivity | congruence]. Qed.

Lemma to_abs_bp : forall v a, to_abs v a -> bp v -> forall r e, In r a -> In e r -> bp e.
Proof.
  apply (to_abs_mut (fun v a _ => bp v -> forall r e, In r a -> In e r -> bp e)
           (fun b a _ => (forall l v, b = BMut l v -> clean v) -> forall r e, In r a -> In e r -> bp e)
           (fun bc a _ => (forall q l v, vp_applies q bc (BMut l v) -> clean v) -> forall r e, In r a -> In e r -> bp e)).
  - intros ? ? ? r e [].
  - intros v v' t a [-> | ->] ? IH Hn; apply IH;
      [exact (bp_sub _ _ _ (DPLeft _ _ _ _ (DPNil _)) Hn) | exact (bp_sub _ _ _ (DPRight _ _ _ _ (DPNil _)) Hn)].
  - intros l t ? r e [<- | []] [<- | []]; apply bp_leaf; exact I.
  - intros l c ? Hn r e [<- | []] [<- | []]; exact Hn.
  - intros vl al vr ar ? IHl ? IHr Hn r0 e Hr; apply in_app_or in Hr as [Hr | Hr];
      [apply (IHl (bp_sub _ _ _ (DPPair0 _ _ _ _ (DPNil _)) Hn) r0) | apply (IHr (bp_sub _ _ _ (DPPair1 _ _ _ _ (DPNil _)) Hn) r0)];
      assumption.
  - intros t bc a ? IH Hn; apply IH; intros q l v He; exact (bp_entry _ _ _ _ _ Hn He).
  - intros l t ? r e [<- | []] [<- | []]; exact (clean_bp _ (clean_shr_ref _ _ _ _)).
  - intros l v va ? ? ? IH Hn r e [<- | []] [<- | Hin].
    + apply bp_borrow; intros q l' v' He; inversion He; subst; apply clean_leaf; [exact I | intros ? E; discriminate].
    + apply in_concat in Hin as [r' [Hr' He]]; exact (IH (clean_bp _ (Hn _ _ eq_refl)) r' e Hr' He).
  - intros ? ? r e [].
  - intros q b a ? IH Hn; apply IH; intros l v ->; exact (Hn q l v ltac:(constructor)).
  - intros b0 b1 a0 a1 ? IH0 ? IH1 Hn r e Hr; apply in_app_or in Hr as [Hr | Hr];
      [apply (IH0 (fun l v E => Hn VP0 l v ltac:(subst; constructor)) r) | apply (IH1 (fun l v E => Hn VP1 l v ltac:(subst; constructor)) r)];
      assumption.
Qed.

Lemma end_elem_bp e e' : end_elem e e' -> bp e'.
Proof.
  destruct 1 as [t b b' He]; apply bp_borrow; intros q l v Hq; inversion Hq; subst.
  inversion He; subst; apply clean_sym.
Qed.

Lemma give_back_clean_bp fp w o v o' : give_back fp w o v o' -> sall bp o -> clean v -> sall bp o'.
Proof.
  destruct 1 as [fp w o v o' _ _ Hu | v e FR an ahd ahd' atl abtl _]; intros Ho Hv.
  - exact (state_updates_clean _ _ _ _ Hu Ho Hv).
  - exact (sall_drop_elem _ _ _ _ _ _ _ _ Ho).
Qed.

Lemma bp_relabel l0 l1 v : bp v -> bp (relabel_val l0 l1 v).
Proof.
  intros Hb dq sv Hd Hin Hs.
  pose proof (dp_relabel l0 l1 _ _ _ Hd) as Hd'; rewrite relabel_val_invol in Hd'.
  apply (Hb _ _ Hd' Hin), (bt_relabel l0 l1); rewrite relabel_val_invol; exact Hs.
Qed.

Lemma env_reorg_bp o o' : env_reorg o o' -> sall bp o -> sall bp o'.
Proof.
  intros H Hf; destruct H.
  (* ReorgEndShrLoan *)
  - exact (give_back_clean_bp _ _ _ _ _ H0 Hf (bp_loan _ _ (fp_applies_bp _ _ _ (give_back_applies _ _ _ _ _ H0) Hf))).
  (* ReorgEndShrEntry *)
  - exact (entry_dead_bp _ _ _ _ H3 (fun C => H C) Hf).
  (* ReorgEndMutEntry *)
  - destruct (fea_applies_inv _ _ _ H1) as (t & bc & Hfp & He).
    exact (give_back_clean_bp _ _ _ _ _ H4 (entry_dead_bp _ _ _ _ H3 (fun C => H C) Hf) (bp_entry _ _ _ _ _ (fp_applies_bp _ _ _ Hfp Hf) He)).
  (* ReorgDropDead *)
  - apply (state_updates_bp _ _ _ _ H1 Hf (bp_bot _)); intro Hin; exfalso.
    apply (fp_bt_outside _ _ _ H); [| exact Hf | exact Hin].
    right; exists t, bc; split; [reflexivity |].
    destruct bc as [q b | b0 b1]; simpl in H0; [destruct b; try discriminate | apply andb_prop in H0 as [E0 _]; destruct b0; try discriminate];
      eexists; eexists; constructor.
  (* ReorgEndAbstraction *)
  - exact (sall_end_abstraction _ _ _ _ _ _ _ (Forall2_impl _ end_elem_bp H) Hf).
Qed.

Lemma le1_bp o o' : le1 o o' -> sall bp o -> sall bp o'.
Proof.
  intros H Hf; destruct H.
  (* LeToAbs *)
  - apply (sall_parts _ _ _ _ _ _ Hf).
    + intros x Hx; left; right; exact Hx.
    + intros x Hx; rewrite concat_app in Hx; apply in_app_or in Hx as [Hx | Hx]; [| left; exact Hx].
      right; apply in_concat in Hx as [r [Hr He]].
      refine (to_abs_bp _ _ H _ _ _ Hr He); apply Hf; unfold state_vals; simpl.
      apply in_or_app; right; left; reflexivity.
  (* LeToSymbolic *)
  - exact (state_updates_clean _ _ _ _ H0 Hf (clean_leaf (VSymbolic _) I ltac:(intros ? E; discriminate))).
  (* LeMoveValue *)
  - apply sall_push_anon; [| exact (fp_applies_bp _ _ _ H Hf)].
    apply (state_updates_bp _ _ _ _ H0 Hf (bp_leaf (VBot _) I)); intro Hin; exfalso; apply H2; right; exact Hin.
  (* LeMoveEntry *)
  - apply sall_push_anon.
    + apply (state_updates_entry_bp _ _ _ _ H2 Hf); [intros l' v' t0 bc0 E; discriminate E | intros k E; exact H0].
    + destruct (fea_applies_inv _ _ _ H1) as (t0 & bc0 & Hp & He0); pose proof (fp_applies_bp _ _ _ Hp Hf) as Hb0.
      apply bp_borrow; intros q l' v' He; inversion He; subst.
      intros dq sv Hd; apply (Hb0 (PiUnbor (fea_vp fea) :: dq) sv (DPUnbor _ _ _ _ _ _ _ He0 Hd)).
      right; exists (fea_vp fea); left; reflexivity.
  (* LeMergeAbs *)
  - exact (sall_merge _ _ _ _ _ _ _ H Hf).
  (* LeReborrowMutBorrow *)
  - apply sall_push_anon; [exact (entry_relabel_bp _ _ _ _ _ _ H0 H1 Hf) |].
    apply bp_borrow; intros q l v' He; inversion He; subst; apply clean_leaf; [exact I | intros ? E; discriminate].
  (* LeEndSharedLoan *)
  - exact (give_back_clean_bp _ _ _ _ _ H0 Hf (bp_loan _ _ (fp_applies_bp _ _ _ (give_back_applies _ _ _ _ _ H0) Hf))).
  (* LeReborrowSharedBorrow *)
  - apply sall_push_abs.
    + destruct H4 as [feas Hr]; clear H3; revert Hr; generalize (repeat (BShared l0 (ty_of v)) n) as olds.
      assert (Hn : Forall (fun b => exists l u, b = BShared l u) (repeat (BShared l1 (ty_of v)) n))
        by (apply Forall_forall; intros b Hb; apply repeat_spec in Hb; subst b; eauto).
      revert Hn; generalize (repeat (BShared l1 (ty_of v)) n) as news; intros news Hn olds Hr.
      induction Hr as [| feas bs bs' fea b b' o0 o1 o2 Hr IH _ Hu]; [exact Hf |].
      inversion Hn as [| ? ? Hb' Hn']; subst.
      destruct Hb' as (l' & u' & ->).
      eapply state_updates_entry_bp; [exact Hu | apply IH; auto | intros l v' t bc E; discriminate | intros k E; discriminate].
    + intros e [<- | [<- | []]]; [exact (clean_bp _ (clean_shr_ref _ _ _ _)) |].
      apply bp_shr_loan, clean_strip_outer_loans; [assumption .. | apply no_bottoms_clean; assumption].
  (* LePermAbs *)
  - exact (sall_perm_abs _ _ _ _ _ H Hf).
  (* LePermInAbs *)
  - exact (sall_perm_in_abs _ _ _ _ _ _ H Hf).
  (* LePermAnons *)
  - exact (sall_perm_anons _ _ _ _ _ H Hf).
  (* LeAbsDropCoveredBorrow *)
  - apply (sall_parts _ _ _ _ _ _ Hf); [intros x Hx; left; exact Hx |].
    intros x Hx; left; simpl in *; right; exact Hx.
  (* LeEmptyAbs *)
  - apply (sall_parts _ _ _ _ _ _ Hf); intros x Hx; left; exact Hx.
  (* LeAnonValue *)
  - exact (sall_push_anon _ _ _ Hf (bp_bot _)).
  (* LeAnonDead *)
  - match goal with E : all_dead _ = true |- _ => exact (sall_push_anon _ _ _ Hf (bp_dead_ref _ _ E)) end.
  (* LeFreshSharedBorrow *)
  - exact (sall_push_anon _ _ _ Hf (clean_bp _ (clean_shr_ref _ _ _ _))).
  (* LeRename *)
  - exact (sall_relabel _ _ _ _ (bp_relabel _ _) Hf).
Qed.

Lemma op_evals_bp o op v o' : op_evals o op v o' -> sall bp o -> sall bp o' /\ clean v.
Proof.
  induction 1 as [o o' p v (pi & [Hpa Hfp] & Hu) Hnb _ | o0 o1 o2 op0 op1 v0 v1 _ IH0 _ IH1 | o o' op v t _ IH | o o' op v t _ IH | o]; intro Hf.
  - split; [| apply no_bottoms_clean; exact Hnb].
    apply (state_updates_bp _ _ _ _ Hu Hf (bp_bot _)); intro Hin; exfalso; exact (place_address_move_outside _ _ _ Hpa Hin).
  - destruct (IH0 Hf) as [Hf1 Hv0]; destruct (IH1 Hf1) as [Hf2 Hv1]; split; [exact Hf2 | apply clean_pair; assumption].
  - destruct (IH Hf) as [Hf1 Hv]; split; [exact Hf1 | apply clean_left; exact Hv].
  - destruct (IH Hf) as [Hf1 Hv]; split; [exact Hf1 | apply clean_right; exact Hv].
  - split; [exact Hf | apply clean_leaf; [exact I | intros ? E; discriminate]].
Qed.

Lemma borrow_at_bp o p k b o' : borrow_at o p k b o' -> sall bp o -> sall bp o' /\ (forall l v, b = BMut l v -> clean v).
Proof.
  destruct 1 as [o o' p v l (pi & _ & Hu) Hnb _ _ | o o' p pi v l _ Hnb _ Hs]; intro Hf.
  - split; [exact (state_updates_clean _ _ _ _ Hu Hf (clean_leaf (VMutLoan _ _) I ltac:(intros ? E; discriminate))) |].
    intros l' v' E; injection E as <- <-; apply no_bottoms_clean; exact Hnb.
  - split; [| intros l' v' E; discriminate].
    destruct Hs as [pi l0 v0 o | pi v l o o' _ _ _ Hu | pi v l o r i dp2 lk vk _ _ _ _ _].
    + exact Hf.
    + exact (state_updates_clean _ _ _ _ Hu Hf (clean_shr_loan _ _ (proj1 (no_bottoms_clean _) Hnb))).
    + apply (sall_push_abs _ _ _ Hf); intros e [<- | [<- | []]]; [exact (clean_bp _ (clean_shr_ref _ _ _ _)) |].
      apply bp_shr_loan, clean_sym.
Qed.

Lemma borrow_evals_bp o p V bc o' :
  borrow_evals o p V bc o' -> sall bp o -> sall bp o' /\ clean (VBorrow TUnit bc).
Proof.
  destruct 1 as [o o' p q k b H | o0 o1 o2 p k0 k1 b0 b1 H0 H1]; intro Hf.
  - destruct (borrow_at_bp _ _ _ _ _ H Hf) as [Hf' Hb]; split; [exact Hf' |].
    apply clean_borrow.
    + intros (q' & k' & He); inversion He; subst; inversion H.
    + intros q' l v He; inversion He; subst; exact (Hb _ _ eq_refl).
  - destruct (borrow_at_bp _ _ _ _ _ H0 Hf) as [Hf1 Hb0].
    assert (Hc : bp (entry_content b0))
      by (destruct b0; simpl; [exact (clean_bp _ (Hb0 _ _ eq_refl)) | apply bp_leaf; exact I | apply bp_leaf; exact I]).
    destruct (borrow_at_bp _ _ _ _ _ H1 (sall_push_anon _ _ _ Hf1 Hc)) as [Hf2 Hb1].
    split; [exact (sall_pop_anon _ _ _ Hf2) |].
    apply clean_borrow.
    + intros (q' & k' & He); inversion He; subst; [inversion H0 | inversion H1].
    + intros q l v He; inversion He; subst; [exact (Hb0 _ _ eq_refl) | exact (Hb1 _ _ eq_refl)].
Qed.

Lemma clean_retype t t' bc : clean (VBorrow t bc) -> clean (VBorrow t' bc).
Proof.
  intro H; apply clean_borrow; [exact (clean_root_ref _ _ H) |].
  intros q l v He; exact (clean_sub _ _ _ (DPUnbor _ _ _ _ _ _ _ He (DPNil _)) H).
Qed.

Lemma rv_evals_bp o r v o' : rv_evals o r v o' -> sall bp o -> sall bp o' /\ clean v.
Proof.
  destruct 1 as [o op v o' H | o o' p V t bc _ _ H]; intro Hf.
  - exact (op_evals_bp _ _ _ _ H Hf).
  - destruct (borrow_evals_bp _ _ _ _ _ H Hf) as [Hf' Hc]; split; [exact Hf' | exact (clean_retype _ _ _ Hc)].
Qed.

Lemma assign_val_bp o p v o' :
  assign_val_evals o p v o' -> sall bp o -> bp v -> (clean v \/ fst p = PNil) -> sall bp o'.
Proof.
  destruct 1 as [o v p vp o' (pi & [Hpa Hfp] & Hu) _]; intros Hf Hv Hc.
  apply sall_push_anon; [| exact (fp_applies_bp _ _ _ Hfp Hf)].
  apply (state_updates_bp _ _ _ _ Hu Hf Hv); intro Hin; destruct Hc as [Hc | Hp]; [exact Hc |].
  destruct p as [pc x]; simpl in Hp; subst pc.
  rewrite (place_address_root _ _ _ _ Hpa) in Hin; exfalso; exact (not_inside_nil Hin).
Qed.

Lemma env_reorg_bots_plain o o' : env_reorg o o' -> bots_plain o -> bots_plain o'.
Proof. intros H Hw; apply bots_plain_sall; exact (env_reorg_bp _ _ H (proj1 (bots_plain_sall _) Hw)). Qed.

Lemma le1_bots_plain o o' : le1 o o' -> bots_plain o -> bots_plain o'.
Proof. intros H Hw; apply bots_plain_sall; exact (le1_bp _ _ H (proj1 (bots_plain_sall _) Hw)). Qed.

Lemma assign_bots_plain o p r o' : assign_evals o p r o' -> bots_plain o -> bots_plain o'.
Proof.
  destruct 1 as [o r v o1 p o' Hr Ha]; intro Hw; apply bots_plain_sall.
  destruct (rv_evals_bp _ _ _ _ Hr (proj1 (bots_plain_sall _) Hw)) as [Hf1 Hv].
  exact (assign_val_bp _ _ _ _ Ha Hf1 (clean_bp _ Hv) (or_introl Hv)).
Qed.

Lemma exit_bots_plain p o o' :
  exit_fn p (Finished RRet o) (Finished RUnit o') -> bots_plain o -> bots_plain o'.
Proof.
  inversion 1 as [| | p' v o_end o1 o2 Hpop Ha]; subst; intro Hw; apply bots_plain_sall.
  pose proof Hpop as Hpop'; destruct Hpop' as [o0 fr v' vi vl _ _ _ Hnb _].
  destruct (pop_frame_sall _ _ _ _ Hpop (proj1 (bots_plain_sall _) Hw)) as [Hf1 Hv].
  exact (assign_val_bp _ _ _ _ Ha Hf1 Hv (or_introl (proj1 (no_bottoms_clean _) Hnb))).
Qed.

Lemma call_entry_bots_plain o o1 op v tloc tret :
  op_evals o op v o1 -> bots_plain o ->
  bots_plain {| frames := {| locv := bot_of tloc; inv := v; retv := bot_of tret |} :: frames o1;
                anons := anons o1; abs := abs o1 |}.
Proof.
  intros Hop Hw; apply bots_plain_sall; destruct (op_evals_bp _ _ _ _ Hop (proj1 (bots_plain_sall _) Hw)) as [Hf1 Hv].
  intros x Hx; unfold state_vals in Hx; simpl in Hx.
  destruct Hx as [<- | [<- | [<- | Hx]]]; [apply bp_bot | exact (clean_bp _ Hv) | apply bp_bot | apply Hf1; exact Hx].
Qed.

Lemma match_write_bots_plain o o' p pi pi' v w l t0 t1 :
  read_at o p MImm pi v ->
  (v = VSymbolic (TSum t0 t1) /\ pi' = pi \/
   v = VShrLoan l (VSymbolic (TSum t0 t1)) /\ pi' = push_backf PiUnloan pi) ->
  (w = VLeft (sym_of t0) t1 \/ w = VRight t0 (sym_of t1)) ->
  state_updates pi' o w o' -> bots_plain o -> bots_plain o'.
Proof.
  intros _ _ Hw' Hu Hw; apply bots_plain_sall; apply (state_updates_clean _ _ _ _ Hu (proj1 (bots_plain_sall _) Hw)).
  destruct Hw' as [-> | ->]; [apply clean_left | apply clean_right]; apply clean_sym.
Qed.
