(*! A shared loan of label [l0] whose content holds no bottom, mutable loan
    or reference keeps its content's [strip_outer_loans] along reorganisations
    ([fl]).  Such a content changes only when a shared loan nested in it
    ends, and [strip_outer_loans] drops shared loans. *)

From Stdlib Require Import List.
Require Import Mechanization.semantics.views.combined.PlusSemantics.
Require Import Mechanization.proofs.views.spec.StateWF.
Require Import Mechanization.proofs.views.combined.PlusSemantics.
Require Import Mechanization.proofs.views.symbolic.operations.ValueOperations.
Require Import Mechanization.proofs.views.invariants.StateLabels.
Require Import Mechanization.proofs.views.invariants.VanillaWF.
Import ListNotations.

Definition is_bot (sv : val) : Prop := exists t, sv = VBot t.

Lemma is_bot_leafy sv : is_bot sv -> leafy sv.
Proof. intros (t & ->); exact I. Qed.

Definition nbr (y : val) : Prop := forall d t bc, ~ dp_applies d y (VBorrow t bc).

Lemma nbr_sub d y x : dp_applies d y x -> nbr y -> nbr x.
Proof. intros Hd Hn d' t bc Hx; exact (Hn _ _ _ (dp_applies_app _ _ _ _ _ Hd Hx)). Qed.

Lemma val_updates_nbr d y w y' : val_updates d y w y' -> nbr y -> nbr w -> nbr y'.
Proof.
  induction 1 as [v w _ | v w v' t pi _ IH | v w v' t pi _ IH | v0 v1 w v0' pi _ IH | v0 v1 w v1' pi _ IH
                 | v w v' l pi _ IH | t bc bc_new q pi l v_old w v_new He _ IH Hb]; intros Hy Hw.
  - exact Hw.
  - intros d0 t0 bc0 Hd; inversion Hd; subst; exact (IH (nbr_sub _ _ _ (DPLeft _ _ _ _ (DPNil _)) Hy) Hw _ _ _ ltac:(eassumption)).
  - intros d0 t0 bc0 Hd; inversion Hd; subst; exact (IH (nbr_sub _ _ _ (DPRight _ _ _ _ (DPNil _)) Hy) Hw _ _ _ ltac:(eassumption)).
  - intros d0 t0 bc0 Hd; inversion Hd; subst.
    + exact (IH (nbr_sub _ _ _ (DPPair0 _ _ _ _ (DPNil _)) Hy) Hw _ _ _ ltac:(eassumption)).
    + exact (Hy _ _ _ (DPPair1 _ _ _ _ ltac:(eassumption))).
  - intros d0 t0 bc0 Hd; inversion Hd; subst.
    + exact (Hy _ _ _ (DPPair0 _ _ _ _ ltac:(eassumption))).
    + exact (IH (nbr_sub _ _ _ (DPPair1 _ _ _ _ (DPNil _)) Hy) Hw _ _ _ ltac:(eassumption)).
  - intros d0 t0 bc0 Hd; inversion Hd; subst; exact (IH (nbr_sub _ _ _ (DPUnloan _ _ _ _ (DPNil _)) Hy) Hw _ _ _ ltac:(eassumption)).
  - exfalso; exact (Hy [] _ _ (DPNil _)).
Qed.

Lemma val_updates_strip_outer_loans d v w v' x :
  val_updates d v w v' -> nbr v -> dp_applies d v x -> strip_outer_loans w = strip_outer_loans x -> strip_outer_loans v' = strip_outer_loans v.
Proof.
  intro Hu; revert x; induction Hu as [v w _ | v w v' t pi _ IH | v w v' t pi _ IH | v0 v1 w v0' pi _ IH | v0 v1 w v1' pi _ IH
                 | v w v' l pi _ IH | t bc bc_new q pi l v_old w v_new He _ IH Hb]; intros x Hnb Hx E; inversion Hx; subst; simpl.
  - exact E.
  - rewrite (IH _ (nbr_sub _ _ _ (DPLeft _ _ _ _ (DPNil _)) Hnb) ltac:(eassumption) E); reflexivity.
  - rewrite (IH _ (nbr_sub _ _ _ (DPRight _ _ _ _ (DPNil _)) Hnb) ltac:(eassumption) E); reflexivity.
  - rewrite (IH _ (nbr_sub _ _ _ (DPPair0 _ _ _ _ (DPNil _)) Hnb) ltac:(eassumption) E); reflexivity.
  - rewrite (IH _ (nbr_sub _ _ _ (DPPair1 _ _ _ _ (DPNil _)) Hnb) ltac:(eassumption) E); reflexivity.
  - exact (IH _ (nbr_sub _ _ _ (DPUnloan _ _ _ _ (DPNil _)) Hnb) ltac:(eassumption) E).
  - exfalso; exact (Hnb [] t bc (DPNil _)).
Qed.

Section Frozen.

Variables (l0 : loc) (u : val).

Definition frz (y : val) : Prop := nob is_bot y /\ nob mut_loan y /\ nbr y /\ strip_outer_loans y = u.

Definition fl (v : val) : Prop := forall d y, dp_applies d v (VShrLoan l0 y) -> frz y.

Lemma fl_sub dp v x : dp_applies dp v x -> fl v -> fl x.
Proof. intros Hd Hn dq y Hs; exact (Hn _ _ (dp_applies_app _ _ _ _ _ Hd Hs)). Qed.

Lemma fl_leaf v : leafy v -> fl v.
Proof. intros Hl dq y Hd; inversion Hd; subst; simpl in Hl; contradiction. Qed.

Lemma fl_pair a b : fl a -> fl b -> fl (VPair a b).
Proof. intros Ha Hb dq y Hd; inversion Hd; subst; [eapply Ha | eapply Hb]; eassumption. Qed.

Lemma fl_left a t : fl a -> fl (VLeft a t).
Proof. intros Ha dq y Hd; inversion Hd; subst; eapply Ha; eassumption. Qed.

Lemma fl_right t a : fl a -> fl (VRight t a).
Proof. intros Ha dq y Hd; inversion Hd; subst; eapply Ha; eassumption. Qed.

Lemma fl_shr_loan l a : (l = l0 -> frz a) -> fl a -> fl (VShrLoan l a).
Proof. intros Hg Ha dq y Hd; inversion Hd; subst; [exact (Hg eq_refl) | eapply Ha; eassumption]. Qed.

Lemma fl_borrow t bc : (forall q l v, vp_applies q bc (BMut l v) -> fl v) -> fl (VBorrow t bc).
Proof.
  intros He dq y Hd; inversion Hd as [| | | | | | t' bc' q l v0 sv' dp He' Hd']; subst; exact (He _ _ _ He' _ _ Hd').
Qed.

Lemma fl_borrow_inv t bc q l v : fl (VBorrow t bc) -> vp_applies q bc (BMut l v) -> fl v.
Proof. intros Hn He dq y Hd; exact (Hn _ _ (DPUnbor _ _ _ _ _ _ _ He Hd)). Qed.

Lemma fl_bot t : fl (bot_of t).
Proof. induction t; simpl; try (apply fl_leaf; exact I); apply fl_pair; assumption. Qed.

Lemma fl_sym t : fl (sym_of t).
Proof. induction t; simpl; try (apply fl_leaf; exact I); apply fl_pair; assumption. Qed.

Lemma frz_end d y l w : dp_applies d y (VShrLoan l w) -> frz y -> frz (val_set d y w).
Proof.
  intros Hd (Hb & Hm & Hn & Hp).
  assert (Hu : val_updates d y w (val_set d y w)) by (apply val_updates_set; split; [exists (VShrLoan l w); split; [exact Hd | reflexivity] | reflexivity]).
  pose proof (dp_applies_app _ _ _ _ _ Hd (DPUnloan _ _ _ _ (DPNil w))) as Hw.
  split; [| split; [| split]].
  - exact (val_updates_nob _ is_bot_leafy _ _ _ _ Hu Hb (nob_sub _ _ _ _ Hw Hb)).
  - exact (val_updates_nob _ mut_loan_leafy _ _ _ _ Hu Hm (nob_sub _ _ _ _ Hw Hm)).
  - exact (val_updates_nbr _ _ _ _ Hu Hn (nbr_sub _ _ _ Hw Hn)).
  - rewrite (val_updates_strip_outer_loans _ _ _ _ _ Hu Hn Hd eq_refl); exact Hp.
Qed.

Lemma val_updates_fl dp v w v' :
  val_updates dp v w v' -> fl v -> fl w ->
  (forall d1 d2 y, dp = d1 ++ PiUnloan :: d2 -> dp_applies d1 v (VShrLoan l0 y) -> frz (val_set d2 y w)) -> fl v'.
Proof.
  induction 1 as [v w _ | v w v' t pi Hu IH | v w v' t pi Hu IH | v0 v1 w v0' pi Hu IH | v0 v1 w v1' pi Hu IH
                 | v w v' l pi Hu IH | t bc bc_new q pi l v_old w v_new He Hu IH Hb]; intros Hv Hw Hc.
  - exact Hw.
  - apply fl_left, IH; [exact (fl_sub _ _ _ (DPLeft _ _ _ _ (DPNil _)) Hv) | exact Hw |].
    intros d1 d2 y E Hd; exact (Hc (PiProj 0 :: d1) d2 y ltac:(rewrite E; reflexivity) (DPLeft _ _ _ _ Hd)).
  - apply fl_right, IH; [exact (fl_sub _ _ _ (DPRight _ _ _ _ (DPNil _)) Hv) | exact Hw |].
    intros d1 d2 y E Hd; exact (Hc (PiProj 1 :: d1) d2 y ltac:(rewrite E; reflexivity) (DPRight _ _ _ _ Hd)).
  - apply fl_pair; [| exact (fl_sub _ _ _ (DPPair1 _ _ _ _ (DPNil _)) Hv)].
    apply IH; [exact (fl_sub _ _ _ (DPPair0 _ _ _ _ (DPNil _)) Hv) | exact Hw |].
    intros d1 d2 y E Hd; exact (Hc (PiProj 0 :: d1) d2 y ltac:(rewrite E; reflexivity) (DPPair0 _ _ _ _ Hd)).
  - apply fl_pair; [exact (fl_sub _ _ _ (DPPair0 _ _ _ _ (DPNil _)) Hv) |].
    apply IH; [exact (fl_sub _ _ _ (DPPair1 _ _ _ _ (DPNil _)) Hv) | exact Hw |].
    intros d1 d2 y E Hd; exact (Hc (PiProj 1 :: d1) d2 y ltac:(rewrite E; reflexivity) (DPPair1 _ _ _ _ Hd)).
  - apply fl_shr_loan.
    + intros ->; apply val_updates_set in Hu as [_ ->]; exact (Hc [] pi v eq_refl (DPNil _)).
    + apply IH; [exact (fl_sub _ _ _ (DPUnloan _ _ _ _ (DPNil _)) Hv) | exact Hw |].
      intros d1 d2 y E Hd; exact (Hc (PiUnloan :: d1) d2 y ltac:(rewrite E; reflexivity) (DPUnloan _ _ _ _ Hd)).
  - apply fl_borrow; intros q' l' v' He'.
    destruct (borrow_updates_from _ _ _ _ _ _ Hb He') as [E | Ho].
    + injection E as <- <-; apply IH; [exact (fl_borrow_inv _ _ _ _ _ Hv He) | exact Hw |].
      intros d1 d2 y E Hd; exact (Hc (PiUnbor q :: d1) d2 y ltac:(rewrite E; reflexivity) (DPUnbor _ _ _ _ _ _ _ He Hd)).
    + exact (fl_borrow_inv _ _ _ _ _ Hv Ho).
Qed.

Lemma fp_applies_fl fp o x : fp_applies fp o x -> sall fl o -> fl x.
Proof. intros [b [Hg Hd]] Hs; exact (fl_sub _ _ _ Hd (sall_get _ _ _ _ Hs Hg)). Qed.

Lemma state_updates_fl fp o w o' :
  state_updates fp o w o' -> sall fl o -> fl w ->
  (forall d1 d2 y, snd fp = d1 ++ PiUnloan :: d2 -> fp_applies (fst fp, d1) o (VShrLoan l0 y) -> frz (val_set d2 y w)) -> sall fl o'.
Proof.
  intros (b & b' & Hg & Hv & Hs) Ho Hw Hc; apply (sall_set _ _ _ _ _ Hs Ho).
  apply (val_updates_fl _ _ _ _ Hv (sall_get _ _ _ _ Ho Hg) Hw).
  intros d1 d2 y E Hd; exact (Hc d1 d2 y E (ex_intro _ b (conj Hg Hd))).
Qed.

(** A write over a mutable loan or a reference never lands inside a frozen
    content. *)
Lemma write_not_frozen fp o x w : fp_applies fp o x -> (mut_loan x \/ exists t bc, x = VBorrow t bc) -> sall fl o ->
  forall d1 d2 y, snd fp = d1 ++ PiUnloan :: d2 -> fp_applies (fst fp, d1) o (VShrLoan l0 y) -> frz (val_set d2 y w).
Proof.
  intros Hx Hk Ho d1 d2 y E Hy; destruct fp as [va d]; cbn [fst snd] in *; subst d.
  pose proof (fp_applies_below _ _ _ _ _ _ Hy Hx) as Hb; inversion Hb as [| | | | | v0 ? ? ? Hb' |]; subst.
  destruct (fp_applies_fl _ _ _ Hy Ho [] y (DPNil _)) as (_ & Hm & Hn & _).
  exfalso; destruct Hk as [Hk | (t & bc & ->)]; [exact (Hm _ _ Hb' Hk) | exact (Hn _ _ _ Hb')].
Qed.

Lemma entry_not_mut_fl fea o b' o' : state_updates_entry fea o b' o' -> sall fl o -> (forall l v, b' <> BMut l v) -> sall fl o'.
Proof.
  intros Hu Ho Hn; destruct (state_updates_entry_inv _ _ _ _ Hu) as (t & bc & bc' & Hfp & Hb & Hup).
  apply (state_updates_fl _ _ _ _ Hup Ho); [| exact (write_not_frozen _ _ _ _ Hfp (or_intror (ex_intro _ t (ex_intro _ bc eq_refl))) Ho)].
  apply fl_borrow; intros q l v Hq; destruct (borrow_updates_from _ _ _ _ _ _ Hb Hq) as [E | Hold].
  - exfalso; exact (Hn _ _ (eq_sym E)).
  - exact (fl_borrow_inv _ _ _ _ _ (fp_applies_fl _ _ _ Hfp Ho) Hold).
Qed.

Lemma end_elem_fl e e' : end_elem e e' -> fl e'.
Proof. destruct 1 as [t b b' Hb]; apply fl_borrow; intros q l v Hq; inversion Hq; subst; inversion Hb; subst; apply fl_sym. Qed.

Lemma env_reorg_fl o o' : env_reorg o o' -> sall fl o -> sall fl o'.
Proof.
  intros H Ho; destruct H as [l w pi o o' Hnb Hg | o o' fea l u' Hnbv Hna Hb Hl Hu
                           | o o1 o2 fea owner l w t' Hnbv Hna Hb Hnl Hu Hg | o o' pi t bc Hf Had Hu
                           | a res hd tl an fr He].
  (* ReorgEndShrLoan *)
  - remember (VShrLoan l w) as x eqn:Ex.
    destruct Hg as [fp x o w0 o' _ Hf Hu | w0 e FR an ahd ahd' atl abtl _]; [subst x | exact (sall_drop_elem _ _ _ _ _ _ _ _ Ho)].
    apply (state_updates_fl _ _ _ _ Hu Ho (fl_sub _ _ _ (DPUnloan _ _ _ _ (DPNil _)) (fp_applies_fl _ _ _ Hf Ho))).
    intros d1 d2 y E Hy; destruct fp as [va d]; cbn [fst snd] in *; subst d.
    pose proof (fp_applies_below _ _ _ _ _ _ Hy Hf) as Hb; inversion Hb as [| | | | | v0 ? ? ? Hb' |]; subst.
    exact (frz_end _ _ _ _ Hb' (fp_applies_fl _ _ _ Hy Ho [] y (DPNil _))).
  (* ReorgEndShrEntry *)
  - apply (entry_not_mut_fl _ _ _ _ Hu Ho); intros l' v E; discriminate.
  (* ReorgEndMutEntry *)
  - pose proof (entry_not_mut_fl _ _ _ _ Hu Ho ltac:(intros l' v' E; discriminate)) as Ho1.
    destruct (fea_applies_inv _ _ _ Hb) as (t & bc & Hfp & He).
    remember (VMutLoan l t') as x eqn:Ex.
    destruct Hg as [fp x o1' w0 o2' _ Hown Hup | w0 e FR an ahd ahd' atl abtl _]; [subst x | exact (sall_drop_elem _ _ _ _ _ _ _ _ Ho1)].
    apply (state_updates_fl _ _ _ _ Hup Ho1 (fl_borrow_inv _ _ _ _ _ (fp_applies_fl _ _ _ Hfp Ho) He)).
    exact (write_not_frozen _ _ _ _ Hown (or_introl (ex_intro _ l (ex_intro _ t' eq_refl))) Ho1).
  (* ReorgDropDead *)
  - exact (state_updates_fl _ _ _ _ Hu Ho (fl_bot _) (write_not_frozen _ _ _ _ Hf (or_intror (ex_intro _ t (ex_intro _ bc eq_refl))) Ho)).
  (* ReorgEndAbstraction *)
  - exact (sall_end_abstraction _ _ _ _ _ _ _ (Forall2_impl _ end_elem_fl He) Ho).
Qed.

End Frozen.
