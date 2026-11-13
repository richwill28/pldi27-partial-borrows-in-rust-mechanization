(*! Five of the eight invariants along LLBC+ steps, one lemma per invariant
    and kind of step.  A property that only rules out some leaf values, as
    [sym_pair_free] does, holds of every top-level value along every step
    ([snob]). *)

From Stdlib Require Import List Permutation.
Require Import Mechanization.semantics.vanilla.combined.PlusSemantics.
Require Import Mechanization.semantics.vanilla.combined.data.State Mechanization.semantics.vanilla.combined.PlusSemantics.
Require Import Mechanization.semantics.vanilla.symbolic.data.Values.
Require Import Mechanization.semantics.vanilla.symbolic.operations.ValueOperations.
Require Import Mechanization.syntax.vanilla.Syntax Mechanization.semantics.common.operations.CommonOperations Mechanization.semantics.vanilla.common.operations.VanillaOperations.
Require Import Mechanization.semantics.vanilla.common.operations.VanillaOperations.
Require Import Mechanization.proofs.vanilla.common.operations.VanillaOperations.
Require Import Mechanization.proofs.vanilla.spec.StateWF.
Require Import Mechanization.proofs.vanilla.combined.PlusSemantics.
Require Import Mechanization.proofs.vanilla.combined.FreshLabel.
Require Import Mechanization.proofs.vanilla.combined.Relabel.
Require Import Mechanization.proofs.vanilla.symbolic.operations.ValueOperations.
Require Import Mechanization.semantics.common.data.Base Mechanization.proofs.common.lib Mechanization.proofs.common.operations.CommonOperations.
Import ListNotations.

Definition leafy (sv : val) : Prop :=
  match sv with VPair _ _ | VLeft _ _ | VRight _ _ | VShrLoan _ _ | VMutBor _ _ => False | _ => True end.

(** No subvalue of [v] is [B]. *)
Definition nob (B : val -> Prop) (v : val) : Prop := forall dq sv, dp_applies dq v sv -> ~ B sv.

Lemma replace_values_at_pres (I : state -> Prop) x w :
  (forall fp o1 o2, fp_applies fp o1 x -> state_updates fp o1 w o2 -> I o1 -> I o2) ->
  forall fps vals vals' o o', replace_values_at fps vals vals' o o' ->
  (forall y, In y vals -> y = x) -> (forall y, In y vals' -> y = w) -> I o -> I o'.
Proof.
  intros Hs fps vals vals' o o' Hr; induction Hr as [o | fps vals vals' fp val val' o o' o'' Hr IH Ha Hu];
    intros Hx Hw Ho; [exact Ho |].
  apply (Hs fp o'); [rewrite <- (Hx val) by (left; reflexivity); exact Ha | rewrite <- (Hw val') by (left; reflexivity); exact Hu |].
  apply IH; [intros y Hy; apply Hx; right; exact Hy | intros y Hy; apply Hw; right; exact Hy | exact Ho].
Qed.

Lemma replace_shr_bors (I : state -> Prop) n l0 l1 t o o' :
  (forall fp o1 o2, fp_applies fp o1 (VShrBor l0 t) -> state_updates fp o1 (VShrBor l1 t) o2 -> I o1 -> I o2) ->
  replace_values (repeat (VShrBor l0 t) n) (repeat (VShrBor l1 t) n) o o' -> I o -> I o'.
Proof.
  intros Hs [fps Hr]; apply (replace_values_at_pres I _ _ Hs _ _ _ _ _ Hr); intros y Hy; exact (repeat_spec _ _ _ Hy).
Qed.

(** * Properties of every top-level value *)

Section All.
Variable P : val -> Prop.

Definition sall (o : state) : Prop := forall y, In y (state_vals o) -> P y.

Lemma sall_get va o v : sall o -> state_get_va va o = Some v -> P v.
Proof. intros H Hg; exact (H _ (state_vals_complete _ _ _ Hg)). Qed.

Lemma pop_frame_sall o v o' : pop_frame o v o' -> sall o -> sall o' /\ P v.
Proof.
  destruct 1 as [o fr v vi vl Hfr _ _ _ _]; intro Hs; split.
  - intros y Hy; apply Hs; unfold state_vals in *; rewrite Hfr; simpl in *.
    rewrite !in_app_iff in Hy; simpl in Hy; try rewrite !in_app_iff in Hy; rewrite !in_app_iff; tauto.
  - apply Hs; unfold state_vals; rewrite Hfr; simpl; auto.
Qed.

Lemma sall_set va v o o' : state_set_va va v o o' -> sall o -> P v -> sall o'.
Proof. intros Hs Ho Hv y Hy; destruct (state_set_va_vals _ _ _ _ _ Hs Hy) as [-> | Hy']; [exact Hv | exact (Ho _ Hy')]. Qed.

Lemma sall_push_anon v o : sall o -> P v -> sall (push_anon v o).
Proof.
  intros Hf Hv x Hx; unfold state_vals in Hx; simpl in Hx.
  apply in_app_or in Hx as [Hx | [<- | Hx]]; [| exact Hv |]; apply Hf; unfold state_vals.
  - apply in_or_app; left; exact Hx.
  - apply in_or_app; right; apply in_app_or in Hx as [Hx | Hx]; apply in_or_app; [left | right]; exact Hx.
Qed.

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

Lemma sall_merge fr an a0 a1 a tl : SymbolicSemantics.merge_abs a0 a1 a ->
  sall {| frames := fr; anons := an; abs := a0 :: a1 :: tl |} ->
  sall {| frames := fr; anons := an; abs := a :: tl |}.
Proof.
  intros Hm Hf; apply (sall_parts _ _ _ _ _ Hf); [intros x Hx; left; exact Hx |].
  intros x Hx; left; simpl in *; apply in_app_or in Hx as [Hx | Hx]; [| rewrite app_assoc; apply in_or_app; right; exact Hx].
  rewrite app_assoc; apply in_or_app; left; apply in_or_app.
  exact (merge_abs_In _ _ _ _ Hm Hx).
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

Lemma nob_mut_bor l a : nob B a -> nob B (VMutBor l a).
Proof. intros Ha dq sv Hd; inversion Hd; subst; first [intro Hs; exact (HB _ Hs) | eapply Ha; eassumption]. Qed.

Lemma val_updates_nob dp v w v' : vanilla.symbolic.operations.ValueOperations.val_updates dp v w v' -> nob B v -> nob B w -> nob B v'.
Proof.
  induction 1 as [v w _ | v w v' t pi _ IH | v w v' t pi _ IH | v0 v1 w v0' pi _ IH | v0 v1 w v1' pi _ IH
                 | v w v' l pi _ IH | v w v' l pi _ IH]; intros Hv Hw.
  - exact Hw.
  - apply nob_left, IH; [exact (nob_sub _ _ _ (DPLeft _ _ _ _ (DPNil _)) Hv) | exact Hw].
  - apply nob_right, IH; [exact (nob_sub _ _ _ (DPRight _ _ _ _ (DPNil _)) Hv) | exact Hw].
  - apply nob_pair; [apply IH; [exact (nob_sub _ _ _ (DPPair0 _ _ _ _ (DPNil _)) Hv) | exact Hw] |].
    exact (nob_sub _ _ _ (DPPair1 _ _ _ _ (DPNil _)) Hv).
  - apply nob_pair; [exact (nob_sub _ _ _ (DPPair0 _ _ _ _ (DPNil _)) Hv) |].
    apply IH; [exact (nob_sub _ _ _ (DPPair1 _ _ _ _ (DPNil _)) Hv) | exact Hw].
  - apply nob_shr_loan, IH; [exact (nob_sub _ _ _ (DPUnloan _ _ _ _ (DPNil _)) Hv) | exact Hw].
  - apply nob_mut_bor, IH; [exact (nob_sub _ _ _ (DPUnbor _ _ _ _ (DPNil _)) Hv) | exact Hw].
Qed.

Lemma fp_applies_nob fp o x : fp_applies fp o x -> snob B o -> nob B x.
Proof. intros [b [Hg Hd]] Hs; exact (nob_sub _ _ _ Hd (Hs _ (state_vals_complete _ _ _ Hg))). Qed.

Lemma state_updates_nob fp o w o' : state_updates fp o w o' -> snob B o -> nob B w -> snob B o'.
Proof.
  intros (b & b' & Hg & Hv & Hs) Ho Hw y Hy.
  destruct (state_set_va_vals _ _ _ _ _ Hs Hy) as [-> | Hy']; [| exact (Ho _ Hy')].
  exact (val_updates_nob _ _ _ _ Hv (Ho _ (state_vals_complete _ _ _ Hg)) Hw).
Qed.

Lemma give_back_nob fp w o v o' : give_back fp w o v o' -> snob B o -> nob B v -> snob B o'.
Proof.
  destruct 1 as [fp w o v o' _ _ Hu | v e FR an ahd ahd' atl abtl _].
  - exact (state_updates_nob _ _ _ _ Hu).
  - intros Hf _; exact (sall_drop_elem _ _ _ _ _ _ _ _ Hf).
Qed.

Lemma push_anon_nob v o : snob B o -> nob B v -> snob B (push_anon v o).
Proof. exact (sall_push_anon _ v o). Qed.

Lemma push_abs_nob a o : snob B o -> (forall e, In e a -> nob B e) -> snob B (push_abs a o).
Proof. exact (sall_push_abs _ a o). Qed.

Lemma snob_parts fr an ab an' ab' :
  snob B {| frames := fr; anons := an; abs := ab |} ->
  (forall x, In x an' -> In x an \/ nob B x) ->
  (forall x, In x (concat ab') -> In x (concat ab) \/ nob B x) ->
  snob B {| frames := fr; anons := an'; abs := ab' |}.
Proof. exact (sall_parts _ fr an ab an' ab'). Qed.

Section Values.
Hypothesis Hbot : forall t, nob B (bot_of t).
Hypothesis Hsym : forall t, nob B (sym_of t).
Hypothesis Hunit : ~ B VUnit.
Hypothesis Hvb : forall t, ~ B (VBot t).
Hypothesis Hml : forall l t, ~ B (VMutLoan l t).
Hypothesis Hsb : forall l t, ~ B (VShrBor l t).
Hypothesis Hig : forall t, ~ B (VIgnored t).
Hypothesis Hrel : forall l0 l1 sv, B (relabel_val l0 l1 sv) -> B sv.
Hypothesis Hshr : forall v, no_mut_loans v -> no_borrows v -> nob B v -> nob B (strip_outer_loans v).
Hypothesis HtoSym : forall v, (forall ta tb, ty_of v <> TPair ta tb) -> ~ B (VSymbolic (ty_of v)).

Lemma nob_mut_loan l t : nob B (VMutLoan l t).
Proof. apply nob_leaf; [exact I | apply Hml]. Qed.

Lemma nob_shr_bor l t : nob B (VShrBor l t).
Proof. apply nob_leaf; [exact I | apply Hsb]. Qed.

Lemma to_abs_nob v a : SymbolicSemantics.to_abs v a -> nob B v -> forall r e, In r a -> In e r -> nob B e.
Proof.
  induction 1 as [v _ | v v' t a [-> | ->] _ IH | l t | l c _ | vl al vr ar _ IHl _ IHr | l t | l v va _ _ _ IH];
    intro Hn.
  - intros r e [].
  - apply IH; exact (nob_sub _ _ _ (DPLeft _ _ _ _ (DPNil _)) Hn).
  - apply IH; exact (nob_sub _ _ _ (DPRight _ _ _ _ (DPNil _)) Hn).
  - intros r e [<- | []] [<- | []]; apply nob_mut_loan.
  - intros r e [<- | []] [<- | []]; exact Hn.
  - intros r0 e Hr; apply in_app_or in Hr as [Hr | Hr];
      [apply (IHl (nob_sub _ _ _ (DPPair0 _ _ _ _ (DPNil _)) Hn) r0) | apply (IHr (nob_sub _ _ _ (DPPair1 _ _ _ _ (DPNil _)) Hn) r0)];
      assumption.
  - intros r e [<- | []] [<- | []]; apply nob_shr_bor.
  - intros r e [<- | []] [<- | Hin].
    + apply nob_mut_bor, nob_leaf; [exact I | apply Hig].
    + apply in_concat in Hin as [r' [Hr' He]]; exact (IH (nob_sub _ _ _ (DPUnbor _ _ _ _ (DPNil _)) Hn) r' e Hr' He).
Qed.

Lemma end_elem_nob e e' : vanilla.symbolic.operations.ValueOperations.end_elem e e' -> nob B e'.
Proof. destruct 1; [apply nob_shr_bor | apply nob_mut_bor, Hsym]. Qed.

Lemma relabel_nob l0 l1 v : nob B v -> nob B (relabel_val l0 l1 v).
Proof.
  intros Hn dq sv Hd Hs.
  destruct (dp_applies_relabel_inv _ _ _ _ _ Hd) as [sv0 [Hd0 ->]].
  exact (Hn _ _ Hd0 (Hrel _ _ _ Hs)).
Qed.

Lemma le1_nob o o' : le1 o o' -> snob B o -> snob B o'.
Proof.
  intros H Hf; destruct H as
    [fr v an ab a Hto | fp v ov os Hfp Hu Hnl Hnb Hni Hty | fp ov ob v o' Hfp Hu Hnol Hpos Hty ->
    | fr an ab | fr an tl a0 a1 a Hm | l0 l1 fp v ob0 ob1 Hnc Hfp Hu | o l v o' Hc ->
    | o o' fp l v Hpos Hg Hnc | n l0 l1 v o o' Hnc Hnb Hnm Hnbr [fp Hfp] Hr
    | fr an ab1 ab2 Hp | fr an a a' tl Hp | fr an1 an2 ab Hp | t o
    | fr an tl a l t Hcov | l0 l1 o Hpre Hnc].
  (* LeToAbs *)
  - apply (snob_parts _ _ _ _ _ Hf).
    + intros x Hx; left; right; exact Hx.
    + intros x Hx; rewrite concat_app in Hx; apply in_app_or in Hx as [Hx | Hx]; [| left; exact Hx].
      right; apply in_concat in Hx as [r [Hr He]].
      refine (to_abs_nob _ _ Hto _ _ _ Hr He); apply Hf; unfold state_vals; simpl.
      apply in_or_app; right; left; reflexivity.
  (* LeToSymbolic *)
  - apply (state_updates_nob _ _ _ _ Hu Hf); apply nob_leaf; [exact I | apply HtoSym; assumption].
  (* LeMoveValue *)
  - apply push_anon_nob; [exact (state_updates_nob _ _ _ _ Hu Hf (nob_leaf (VBot _) I (Hvb _))) | exact (fp_applies_nob _ _ _ Hfp Hf)].
  (* LeEmptyAbs *)
  - apply (snob_parts _ _ _ _ _ Hf); intros x Hx; left; exact Hx.
  (* LeMergeAbs *)
  - exact (sall_merge _ _ _ _ _ _ _ Hm Hf).
  (* LeReborrowMutBorrow *)
  - pose proof (nob_sub _ _ _ (DPUnbor _ _ _ _ (DPNil _)) (fp_applies_nob _ _ _ Hfp Hf)) as Hv.
    apply push_anon_nob; [exact (state_updates_nob _ _ _ _ Hu Hf (nob_mut_bor _ _ Hv)) |].
    apply nob_mut_bor, nob_mut_loan.
  (* LeFreshSharedBorrow *)
  - exact (push_anon_nob _ _ Hf (nob_shr_bor _ _)).
  (* LeEndSharedLoan *)
  - apply (give_back_nob _ _ _ _ _ Hg Hf).
    exact (nob_sub _ _ _ (DPUnloan _ _ _ _ (DPNil _)) (fp_applies_nob _ _ _ (give_back_applies _ _ _ _ _ Hg) Hf)).
  (* LeReborrowSharedBorrow *)
  - apply push_abs_nob.
    + apply (replace_shr_bors (snob B) _ _ _ _ _ _ (fun fp' o1 o2 _ Hu Ho => state_updates_nob _ _ _ _ Hu Ho (nob_shr_bor _ _)) Hr Hf).
    + pose proof (fp_applies_nob _ _ _ Hfp Hf) as Hl.
      intros e [<- | [<- | []]]; [apply nob_shr_bor |].
      apply nob_shr_loan, Hshr; [assumption | assumption | exact (nob_sub _ _ _ (DPUnloan _ _ _ _ (DPNil _)) Hl)].
  (* LePermAbs *)
  - exact (sall_perm_abs _ _ _ _ _ Hp Hf).
  (* LePermInAbs *)
  - exact (sall_perm_in_abs _ _ _ _ _ _ Hp Hf).
  (* LePermAnons *)
  - exact (sall_perm_anons _ _ _ _ _ Hp Hf).
  (* LeAnonValue *)
  - exact (push_anon_nob _ _ Hf (Hbot _)).
  (* LeAbsDropCoveredBorrow *)
  - apply (snob_parts _ _ _ _ _ Hf); [intros x Hx; left; exact Hx |].
    intros x Hx; left; simpl in *; right; exact Hx.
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
  (* ReorgEndShrBor *)
  - exact (state_updates_nob _ _ _ _ H3 Hf (nob_leaf (VBot _) I (Hvb _))).
  (* ReorgEndMutBor *)
  - apply (give_back_nob _ _ _ _ _ H4 (state_updates_nob _ _ _ _ H3 Hf (nob_leaf (VBot _) I (Hvb _)))).
    exact (nob_sub _ _ _ (DPUnbor _ _ _ _ (DPNil _)) (fp_applies_nob _ _ _ H1 Hf)).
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

Lemma rv_evals_nob o r v o' : rv_evals o r v o' -> snob B o -> snob B o' /\ nob B v.
Proof.
  destruct 1 as [o op v o' H | o o' p v l (pi & [_ Hfp] & Hu) _ _ _ | o o' p pi v l [_ Hfp] _ _ Hs]; intro Hf.
  - exact (op_evals_nob _ _ _ _ H Hf).
  - split; [exact (state_updates_nob _ _ _ _ Hu Hf (nob_mut_loan _ _)) |].
    apply nob_mut_bor; exact (fp_applies_nob _ _ _ Hfp Hf).
  - split; [| apply nob_shr_bor].
    pose proof (fp_applies_nob _ _ _ Hfp Hf) as Hv.
    destruct Hs as [pi l0 v0 o | pi v l o o' _ _ _ Hu | pi v l o r i dp2 lk vk _ _ _ _ _].
    + exact Hf.
    + exact (state_updates_nob _ _ _ _ Hu Hf (nob_shr_loan _ _ Hv)).
    + apply (push_abs_nob _ _ Hf); intros e [<- | [<- | []]]; [apply nob_shr_bor | apply nob_shr_loan, Hsym].
Qed.

Lemma assign_val_nob o p v o' : assign_val_evals o p v o' -> snob B o -> nob B v -> snob B o'.
Proof.
  destruct 1 as [o v p vp o' o'' (pi & [_ Hfp] & Hu) _ ->]; intros Hf Hv.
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
  no_mut_loans v -> no_borrows v -> nob sym_pair v -> nob sym_pair (strip_outer_loans v).
Proof.
  intros Hsm Hsb; rewrite (strip_outer_loans_total_eq v Hsm Hsb); clear Hsm Hsb.
  induction v; simpl; intro H; try exact H; try apply sp_sym; try (apply sp_leaf; [exact I | intros ? ? E; discriminate]).
  - apply (nob_pair _ sym_pair_leafy); [apply IHv1 | apply IHv2];
      [exact (nob_sub _ _ _ _ (DPPair0 _ _ _ _ (DPNil _)) H) | exact (nob_sub _ _ _ _ (DPPair1 _ _ _ _ (DPNil _)) H)].
  - apply (nob_left _ sym_pair_leafy), IHv; exact (nob_sub _ _ _ _ (DPLeft _ _ _ _ (DPNil _)) H).
  - apply (nob_right _ sym_pair_leafy), IHv; exact (nob_sub _ _ _ _ (DPRight _ _ _ _ (DPNil _)) H).
  - apply IHv; exact (nob_sub _ _ _ _ (DPUnloan _ _ _ _ (DPNil _)) H).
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

Lemma lw_mut_bor l a : lw a -> lw (VMutBor l a).
Proof. intros Ha dq l' u Hd; inversion Hd; subst; eapply Ha; eassumption. Qed.

Lemma lw_root l u : lw (VShrLoan l u) -> good_loan u.
Proof. intro H; exact (H [] l u (DPNil _)). Qed.

Lemma lw_under_loan dp v x : dp_applies dp v x -> In PiUnloan dp -> lw v -> nob mut_loan x.
Proof.
  intros Hd Hin Hv; apply in_split in Hin as (d1 & d2 & ->).
  destruct (proj1 (dp_applies_concat _ _ _ _) Hd) as [w [H1 H2]].
  inversion H2 as [| | | | | v0 ? l ? H3 |]; subst.
  exact (nob_sub _ _ _ _ H3 (proj1 (lw_sub _ _ _ H1 Hv _ _ _ (DPNil _)))).
Qed.

Lemma val_updates_top_shr s pi u w v l u' :
  vanilla.symbolic.operations.ValueOperations.val_updates (s :: pi) u w v -> v = VShrLoan l u' -> exists l0 u0, u = VShrLoan l0 u0.
Proof. inversion 1; intro E; try discriminate; eauto. Qed.

Definition last_unloan (dp : direct_path) : Prop := exists d, dp = d ++ [PiUnloan].

Lemma last_unloan_cons s dp : last_unloan dp -> last_unloan (s :: dp).
Proof. intros [d ->]; exists (s :: d); reflexivity. Qed.

Lemma val_updates_lw dp v w v' :
  vanilla.symbolic.operations.ValueOperations.val_updates dp v w v' -> lw v -> lw w ->
  (In PiUnloan dp -> nob mut_loan w) -> (last_unloan dp -> forall l u, w <> VShrLoan l u) -> lw v'.
Proof.
  induction 1 as [v w _ | v w v' t pi Hu IH | v w v' t pi Hu IH | v0 v1 w v0' pi Hu IH | v0 v1 w v1' pi Hu IH
                 | v w v' l pi Hu IH | v w v' l pi Hu IH]; intros Hv Hw Hin Hlast.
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
  - apply lw_mut_bor, IH; [exact (lw_sub _ _ _ (DPUnbor _ _ _ _ (DPNil _)) Hv) | exact Hw | intro I0; apply Hin; right; exact I0
                         | intro L; apply Hlast, last_unloan_cons, L].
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

Lemma bor_relabel_lw fp o l0 l1 v o' :
  fp_applies fp o (VMutBor l0 v) -> state_updates fp o (VMutBor l1 v) o' -> sall lw o -> sall lw o'.
Proof.
  intros Hfp Hu Ho; pose proof (lw_sub _ _ _ (DPUnbor _ _ _ _ (DPNil _)) (fp_applies_lw _ _ _ Hfp Ho)) as Hv.
  apply (state_updates_lw _ _ _ _ Hu Ho (lw_mut_bor _ _ Hv)).
  - intro Hin; apply (nob_mut_bor _ mut_loan_leafy).
    exact (nob_sub _ _ _ _ (DPUnbor _ _ _ _ (DPNil _)) (fp_under_loan _ _ _ Hfp Hin Ho)).
  - intros _ l u E; discriminate.
Qed.

Lemma lw_bot t : lw (bot_of t).
Proof. induction t; simpl; try (apply lw_leaf; exact I); apply lw_pair; assumption. Qed.

Lemma lw_sym t : lw (sym_of t).
Proof. induction t; simpl; try (apply lw_leaf; exact I); apply lw_pair; assumption. Qed.

Lemma ml_sym t : nob mut_loan (sym_of t).
Proof.
  induction t; simpl; try (apply nob_leaf; [exact I | intros (? & ? & E); discriminate]).
  apply (nob_pair _ mut_loan_leafy); assumption.
Qed.

Lemma plain_sym t : plain_write (sym_of t).
Proof. split; [apply ml_sym | destruct t; intros l u E; discriminate]. Qed.

Lemma plain_leaf v : leafy v -> ~ mut_loan v -> plain_write v.
Proof. intros Hl Hm; split; [exact (nob_leaf _ _ Hl Hm) | intros l u ->; exact Hl]. Qed.

Lemma lw_strip_outer_loans v :
  no_mut_loans v -> no_borrows v -> lw (strip_outer_loans v).
Proof.
  intros Hsm Hsb; rewrite (strip_outer_loans_total_eq v Hsm Hsb); clear Hsm Hsb.
  induction v; simpl; try (apply lw_leaf; exact I); try apply lw_sym; auto.
  - apply lw_pair; assumption.
  - apply lw_left; assumption.
  - apply lw_right; assumption.
Qed.

Lemma ml_strip_outer_loans v :
  no_mut_loans v -> no_borrows v -> nob mut_loan (strip_outer_loans v).
Proof.
  intros Hsm Hsb; rewrite (strip_outer_loans_total_eq v Hsm Hsb); clear Hsm Hsb.
  induction v; simpl; try apply ml_sym; auto.
  all: try (apply nob_leaf; [exact I | intros (? & ? & E); discriminate]).
  - apply (nob_pair _ mut_loan_leafy); assumption.
  - apply (nob_left _ mut_loan_leafy); assumption.
  - apply (nob_right _ mut_loan_leafy); assumption.
Qed.

Lemma lw_relabel l0 l1 v : lw v -> lw (relabel_val l0 l1 v).
Proof.
  intros Hn dq l u Hd.
  destruct (dp_applies_relabel_inv _ _ _ _ _ Hd) as [sv [Hd' E]].
  destruct sv as [| | | | | | | k c | | |]; simpl in E; try discriminate; injection E as -> ->.
  destruct (Hn _ _ _ Hd') as [Hm Hs]; split.
  - apply relabel_nob; [| exact Hm].
    intros a b x (l' & t & E); destruct x; simpl in E; try discriminate; do 2 eexists; reflexivity.
  - intros l2 u' E; destruct c; simpl in E; try discriminate; exact (Hs _ _ eq_refl).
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
  destruct (proj1 (dp_applies_concat _ _ _ _) Hd) as [w [H1 H2]].
  inversion H2 as [| | | | | v0 ? l0 ? H3 |]; subst; inversion H3; subst.
  exact (proj2 (lw_sub _ _ _ H1 (sall_get _ _ _ _ Hs Hg) _ _ _ (DPNil _)) _ _ eq_refl).
Qed.

Lemma pa_last_unloan o pi v p k pi' :
  place_address_aux o pi v p k pi' -> sall lw o -> fp_applies pi o v ->
  ~ last_unloan (snd pi) \/ (p <> PNil /\ forall l u, v <> VShrLoan l u) -> ~ last_unloan (snd pi').
Proof.
  induction 1 as [o pi v k | o pi v t p k pi' _ IH | o pi v t p k pi' _ IH | o pi v0 v1 p k pi' _ IH
                 | o pi v0 v1 p k pi' _ IH | o pi v p l pi' Hp _ IH | o pi v p k l pi' Hk _ IH
                 | o pi pi' v t p l pi'' Hfp _ IH]; intros Hs Ha Hc.
  - destruct Hc as [Hc | [Hc _]]; [exact Hc | contradiction].
  - apply IH; [exact Hs | exact (fp_applies_app _ _ _ _ _ Ha (DPLeft _ _ _ _ (DPNil _))) | left; intro L; discriminate (last_push_back _ _ L)].
  - apply IH; [exact Hs | exact (fp_applies_app _ _ _ _ _ Ha (DPRight _ _ _ _ (DPNil _))) | left; intro L; discriminate (last_push_back _ _ L)].
  - apply IH; [exact Hs | exact (fp_applies_app _ _ _ _ _ Ha (DPPair0 _ _ _ _ (DPNil _))) | left; intro L; discriminate (last_push_back _ _ L)].
  - apply IH; [exact Hs | exact (fp_applies_app _ _ _ _ _ Ha (DPPair1 _ _ _ _ (DPNil _))) | left; intro L; discriminate (last_push_back _ _ L)].
  - apply IH; [exact Hs | exact (fp_applies_app _ _ _ _ _ Ha (DPUnloan _ _ _ _ (DPNil _))) |].
    destruct Hc as [_ | [_ Hn]]; [| exfalso; exact (Hn _ _ eq_refl)].
    right; split; [exact Hp |].
    exact (proj2 (lw_root _ _ (fp_applies_lw _ _ _ Ha Hs))).
  - apply IH; [exact Hs | exact (fp_applies_app _ _ _ _ _ Ha (DPUnbor _ _ _ _ (DPNil _))) | left; intro L; discriminate (last_push_back _ _ L)].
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

Lemma to_abs_lw v a : SymbolicSemantics.to_abs v a -> lw v -> forall r e, In r a -> In e r -> lw e.
Proof.
  induction 1 as [v _ | v v' t a [-> | ->] _ IH | l t | l c _ | vl al vr ar _ IHl _ IHr | l t | l v va _ _ _ IH];
    intro Hn.
  - intros r e [].
  - apply IH; exact (lw_sub _ _ _ (DPLeft _ _ _ _ (DPNil _)) Hn).
  - apply IH; exact (lw_sub _ _ _ (DPRight _ _ _ _ (DPNil _)) Hn).
  - intros r e [<- | []] [<- | []]; apply lw_leaf; exact I.
  - intros r e [<- | []] [<- | []]; exact Hn.
  - intros r0 e Hr; apply in_app_or in Hr as [Hr | Hr];
      [apply (IHl (lw_sub _ _ _ (DPPair0 _ _ _ _ (DPNil _)) Hn) r0) | apply (IHr (lw_sub _ _ _ (DPPair1 _ _ _ _ (DPNil _)) Hn) r0)];
      assumption.
  - intros r e [<- | []] [<- | []]; apply lw_leaf; exact I.
  - intros r e [<- | []] [<- | Hin].
    + apply lw_mut_bor, lw_leaf; exact I.
    + apply in_concat in Hin as [r' [Hr' He]]; exact (IH (lw_sub _ _ _ (DPUnbor _ _ _ _ (DPNil _)) Hn) r' e Hr' He).
Qed.

Lemma end_elem_lw e e' : vanilla.symbolic.operations.ValueOperations.end_elem e e' -> lw e'.
Proof. destruct 1; [apply lw_leaf; exact I | apply lw_mut_bor, lw_sym]. Qed.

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
  (* ReorgEndShrBor *)
  - exact (state_updates_lw_plain _ _ _ _ H3 Hf (lw_leaf (VBot _) I) (plain_leaf (VBot _) I ltac:(intros (? & ? & E); discriminate))).
  (* ReorgEndMutBor *)
  - pose proof (state_updates_lw_plain _ _ _ _ H3 Hf (lw_leaf (VBot _) I)
                  (plain_leaf (VBot _) I ltac:(intros (? & ? & E); discriminate))) as Hf1.
    apply (give_back_plain_lw _ _ _ _ _ H4 Hf1).
    + exact (lw_sub _ _ _ (DPUnbor _ _ _ _ (DPNil _)) (fp_applies_lw _ _ _ H1 Hf)).
    + exact (no_loans_plain _ H2).
  (* ReorgEndAbstraction *)
  - apply (sall_end_abstraction _ _ _ _ _ _ _ (Forall2_impl _ end_elem_lw H) Hf).
Qed.

Lemma le1_lw o o' : le1 o o' -> sall lw o -> sall lw o'.
Proof.
  intros H Hf; destruct H as
    [fr v an ab a Hto | fp v ov os Hfp Hu Hnl Hnb Hni Hty | fp ov ob v o' Hfp Hu Hnol Hpos Hty ->
    | fr an ab | fr an tl a0 a1 a Hm | l0 l1 fp v ob0 ob1 Hnc Hfp Hu | o l v o' Hc ->
    | o o' fp l v Hpos Hg Hnc | n l0 l1 v o o' Hnc Hnb Hnm Hnbr [fp Hfp] Hr
    | fr an ab1 ab2 Hp | fr an a a' tl Hp | fr an1 an2 ab Hp | t o
    | fr an tl a l t Hcov | l0 l1 o Hpre Hnc].
  (* LeToAbs *)
  - apply (sall_parts _ _ _ _ _ _ Hf).
    + intros x Hx; left; right; exact Hx.
    + intros x Hx; rewrite concat_app in Hx; apply in_app_or in Hx as [Hx | Hx]; [| left; exact Hx].
      right; apply in_concat in Hx as [r [Hr He]].
      refine (to_abs_lw _ _ Hto _ _ _ Hr He); apply Hf; unfold state_vals; simpl.
      apply in_or_app; right; left; reflexivity.
  (* LeToSymbolic *)
  - exact (state_updates_lw_plain _ _ _ _ Hu Hf (lw_leaf (VSymbolic _) I) (plain_leaf (VSymbolic _) I ltac:(intros (? & ? & E); discriminate))).
  (* LeMoveValue *)
  - apply sall_push_anon; [| exact (fp_applies_lw _ _ _ Hfp Hf)].
    exact (state_updates_lw_plain _ _ _ _ Hu Hf (lw_leaf (VBot _) I) (plain_leaf (VBot _) I ltac:(intros (? & ? & E); discriminate))).
  (* LeEmptyAbs *)
  - apply (sall_parts _ _ _ _ _ _ Hf); intros x Hx; left; exact Hx.
  (* LeMergeAbs *)
  - exact (sall_merge _ _ _ _ _ _ _ Hm Hf).
  (* LeReborrowMutBorrow *)
  - apply sall_push_anon; [exact (bor_relabel_lw _ _ _ _ _ _ Hfp Hu Hf) |].
    apply lw_mut_bor, (lw_leaf (VMutLoan _ _)); exact I.
  (* LeFreshSharedBorrow *)
  - exact (sall_push_anon _ _ _ Hf (lw_leaf (VShrBor _ _) I)).
  (* LeEndSharedLoan *)
  - exact (give_back_loan_lw _ _ _ _ _ Hg Hf).
  (* LeReborrowSharedBorrow *)
  - apply sall_push_abs.
    + apply (replace_shr_bors (sall lw) _ _ _ _ _ _
               (fun fp' o1 o2 _ Hu Ho => state_updates_lw_plain _ _ _ _ Hu Ho (lw_leaf (VShrBor _ _) I)
                                           (plain_leaf (VShrBor _ _) I ltac:(intros (? & ? & E); discriminate))) Hr Hf).
    + intros e [<- | [<- | []]]; [apply lw_leaf; exact I |].
      apply lw_shr_loan; [split; [apply ml_strip_outer_loans; assumption | apply strip_outer_loans_not_loan] | apply lw_strip_outer_loans; assumption].
  (* LePermAbs *)
  - exact (sall_perm_abs _ _ _ _ _ Hp Hf).
  (* LePermInAbs *)
  - exact (sall_perm_in_abs _ _ _ _ _ _ Hp Hf).
  (* LePermAnons *)
  - exact (sall_perm_anons _ _ _ _ _ Hp Hf).
  (* LeAnonValue *)
  - exact (sall_push_anon _ _ _ Hf (lw_bot _)).
  (* LeAbsDropCoveredBorrow *)
  - apply (sall_parts _ _ _ _ _ _ Hf); [intros x Hx; left; exact Hx |].
    intros x Hx; left; simpl in *; right; exact Hx.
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

Lemma rv_evals_lw o r v o' : rv_evals o r v o' -> sall lw o -> sall lw o' /\ lw v.
Proof.
  destruct 1 as [o op v o' H | o o' p v l Hrw _ _ _ | o o' p pi v l [Hpa Hfp] _ Hnm Hs]; intro Hf.
  - exact (op_evals_lw _ _ _ _ H Hf).
  - destruct (read_write_mut_lw _ _ _ _ _ _ Hrw ltac:(discriminate) Hf (lw_leaf (VMutLoan _ _) I)) as [Hf' Hv].
    split; [exact Hf' | apply lw_mut_bor; exact Hv].
  - split; [| apply lw_leaf; exact I].
    pose proof (fp_applies_lw _ _ _ Hfp Hf) as Hv.
    destruct Hs as [pi l0 v0 o | pi v l o o' _ Hnl _ Hu | pi v l o r i dp2 lk vk _ _ _ _ _].
    + exact Hf.
    + destruct (place_address_plain _ _ _ _ Hpa Hf) as [Hl _].
      apply (state_updates_lw _ _ _ _ Hu Hf).
      * apply lw_shr_loan; [split; [apply no_mut_loans_nob; exact Hnm | exact Hnl] | exact Hv].
      * intros _; apply (nob_shr_loan _ mut_loan_leafy), no_mut_loans_nob; exact Hnm.
      * intro L; exfalso; exact (Hl L).
    + apply (sall_push_abs _ _ _ Hf); intros e [<- | [<- | []]]; [apply lw_leaf; exact I |].
      apply lw_shr_loan; [apply plain_sym | apply lw_sym].
Qed.

Lemma assign_val_lw o p v o' : assign_val_evals o p v o' -> sall lw o -> lw v -> sall lw o'.
Proof.
  destruct 1 as [o v p vp o' o'' Hrw _ ->]; intros Hf Hv.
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

Lemma spos_merge fr an a0 a1 a tl : SymbolicSemantics.merge_abs a0 a1 a ->
  spos {| frames := fr; anons := an; abs := a0 :: a1 :: tl |} ->
  spos {| frames := fr; anons := an; abs := a :: tl |}.
Proof.
  intros Hm H; apply (spos_parts _ _ _ _ _ H); [intros x Hx; left; exact Hx |].
  intros b x [<- | Hb] Hx; left.
  - destruct (merge_abs_In _ _ _ _ Hm Hx) as [Hx' | Hx']; [exists a0 | exists a1]; split; simpl; auto.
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
  intros (l & t & ->) Hd Hn.
  inversion Hd as [| | | | | | v0 ? l' dp Hd']; subst.
  - apply (Hn [PiUnbor] (VIgnored t)); [exact (DPUnbor _ _ _ _ (DPNil _)) | exists t; reflexivity].
  - inversion Hd'; subst; exact (Hn [] _ (DPNil _) (ex_intro _ t eq_refl)).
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

Lemma ig_strip_outer_loans v :
  no_mut_loans v -> no_borrows v -> nob ig v -> nob ig (strip_outer_loans v).
Proof.
  intros Hsm Hsb; rewrite (strip_outer_loans_total_eq v Hsm Hsb); clear Hsm Hsb.
  induction v; simpl; intro H; try exact H; try apply ig_sym; try (apply ig_leaf; [exact I | intros ? E; discriminate]).
  - apply (nob_pair _ ig_leafy); [apply IHv1 | apply IHv2];
      [exact (nob_sub _ _ _ _ (DPPair0 _ _ _ _ (DPNil _)) H) | exact (nob_sub _ _ _ _ (DPPair1 _ _ _ _ (DPNil _)) H)].
  - apply (nob_left _ ig_leafy), IHv; exact (nob_sub _ _ _ _ (DPLeft _ _ _ _ (DPNil _)) H).
  - apply (nob_right _ ig_leafy), IHv; exact (nob_sub _ _ _ _ (DPRight _ _ _ _ (DPNil _)) H).
  - apply IHv; exact (nob_sub _ _ _ _ (DPUnloan _ _ _ _ (DPNil _)) H).
Qed.

Lemma ig_rel l0 l1 sv : ig (relabel_val l0 l1 sv) -> ig sv.
Proof. destruct sv; simpl; intros (t0 & E); try discriminate; exists t0; exact E. Qed.

Lemma ig_elem_relabel l0 l1 v : ig_elem v -> ig_elem (relabel_val l0 l1 v).
Proof.
  intros [H | (l & t & ->)]; [left; exact (relabel_nob _ ig_rel _ _ _ H) | right; exists (ren l0 l1 l), t; reflexivity].
Qed.

Notation iw := (spos (nob ig) ig_elem).

Lemma home_subs y dq x : ignored_home y -> dp_applies dq y x -> x = y \/ ig x.
Proof.
  intros (l & t & ->) Hd; inversion Hd as [| | | | | | v0 ? l' dp Hd']; subst; [left; reflexivity |].
  inversion Hd'; subst; right; exists t; reflexivity.
Qed.

(** A write that relabels a mutable borrow: inside an abstraction it keeps
    an [ignored_home] one. *)
Lemma bor_relabel_ig fp o l0 l1 v o' :
  fp_applies fp o (VMutBor l0 v) -> state_updates fp o (VMutBor l1 v) o' -> iw o -> iw o'.
Proof.
  intros [b0 [Hg0 Hd0]] (b & b' & Hg & Hv & Hs) Ho.
  rewrite Hg in Hg0; injection Hg0 as <-.
  destruct (spos_get _ _ _ _ _ Ho Hg) as [Ha Hf].
  assert (Hnew : nob ig b -> nob ig b').
  { intro Hb; apply (val_updates_nob _ ig_leafy _ _ _ _ Hv Hb).
    apply (nob_mut_bor _ ig_leafy); exact (nob_sub _ _ _ _ (DPUnbor _ _ _ _ (DPNil _)) (nob_sub _ _ _ _ Hd0 Hb)). }
  destruct (in_abs_dec (fst fp)) as [Hin | Hin].
  - destruct (Ha Hin) as [Hn | Hh].
    + apply (spos_set _ _ _ _ _ _ Hs Ho); [intros _; exact (Hnew Hn) | intros _; left; exact (Hnew Hn)].
    + destruct Hh as (l & t & ->).
      inversion Hd0 as [x E | | | | | | v0 ? l' dp Hd']; subst.
      * rewrite <- E in Hv; inversion Hv; subst.
        apply (spos_set _ _ _ _ _ _ Hs Ho); [intro Hn; exfalso; exact (Hn Hin) | intros _; right; exists l1, t; reflexivity].
      * inversion Hd'.
  - apply (spos_set _ _ _ _ _ _ Hs Ho); [intros _; exact (Hnew (Hf Hin)) | intro H; exfalso; exact (Hin H)].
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
  apply (fp_ig _ _ _ H Ho); right; split; [intros t E; discriminate | intros (l' & t & E); discriminate].
Qed.

Lemma to_abs_ig v a : SymbolicSemantics.to_abs v a -> nob ig v -> forall r e, In r a -> In e r -> ig_elem e.
Proof.
  induction 1 as [v _ | v v' t a [-> | ->] _ IH | l t | l c _ | vl al vr ar _ IHl _ IHr | l t | l v va _ _ _ IH];
    intro Hn.
  - intros r e [].
  - apply IH; exact (nob_sub _ _ _ _ (DPLeft _ _ _ _ (DPNil _)) Hn).
  - apply IH; exact (nob_sub _ _ _ _ (DPRight _ _ _ _ (DPNil _)) Hn).
  - intros r e [<- | []] [<- | []]; left; apply ig_leaf; [exact I | intros ? E; discriminate].
  - intros r e [<- | []] [<- | []]; left; exact Hn.
  - intros r0 e Hr; apply in_app_or in Hr as [Hr | Hr];
      [apply (IHl (nob_sub _ _ _ _ (DPPair0 _ _ _ _ (DPNil _)) Hn) r0) | apply (IHr (nob_sub _ _ _ _ (DPPair1 _ _ _ _ (DPNil _)) Hn) r0)];
      assumption.
  - intros r e [<- | []] [<- | []]; left; apply ig_leaf; [exact I | intros ? E; discriminate].
  - intros r e [<- | []] [<- | Hin].
    + right; exists l, (ty_of v); reflexivity.
    + apply in_concat in Hin as [r' [Hr' He]]; exact (IH (nob_sub _ _ _ _ (DPUnbor _ _ _ _ (DPNil _)) Hn) r' e Hr' He).
Qed.

Lemma end_elem_ig e e' : vanilla.symbolic.operations.ValueOperations.end_elem e e' -> nob ig e'.
Proof.
  destruct 1; [apply ig_leaf; [exact I | intros ? E; discriminate] | apply (nob_mut_bor _ ig_leafy), ig_sym].
Qed.

Lemma give_back_ig fp o v o' old :
  give_back fp old o v o' -> nob ig old -> nob ig v -> iw o -> iw o'.
Proof.
  destruct 1 as [fp old o v o' _ Ha Hu | v e FR an ahd ahd' atl abtl _]; intros Hold Hv Ho.
  - exact (state_updates_ig _ _ _ _ _ Hu Ha Hold Hv Ho).
  - exact (spos_drop_elem _ _ _ _ _ _ _ _ _ Ho).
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
    apply (fp_ig _ _ _ Ha Hf); right; split; [intros t E; discriminate | intros (l' & t & E); discriminate].
  (* ReorgEndShrBor *)
  - exact (state_updates_ig _ _ _ _ _ H3 H1 (ig_leaf (VShrBor _ _) I ltac:(intros ? E; discriminate))
             (ig_leaf (VBot _) I ltac:(intros ? E; discriminate)) Hf).
  (* ReorgEndMutBor *)
  - pose proof (fp_ig_frame _ _ _ H1 Hf H0) as Hr.
    pose proof (state_updates_ig _ _ _ _ _ H3 H1 Hr (ig_leaf (VBot _) I ltac:(intros ? E; discriminate)) Hf) as Hf1.
    exact (give_back_owner_ig _ _ _ _ _ _ H4 Hf1 (nob_sub _ _ _ _ (DPUnbor _ _ _ _ (DPNil _)) Hr)).
  (* ReorgEndAbstraction *)
  - exact (spos_end_abstraction _ _ _ _ _ _ _ _ (Forall2_impl _ end_elem_ig H) Hf).
Qed.

Lemma le1_ig o o' : le1 o o' -> iw o -> iw o'.
Proof.
  intros H Hf; destruct H as
    [fr v an ab a Hto | fp v ov os Hfp Hu Hnl Hnb Hni Hty | fp ov ob v o' Hfp Hu Hnol Hpos Hty ->
    | fr an ab | fr an tl a0 a1 a Hm | l0 l1 fp v ob0 ob1 Hnc Hfp Hu | o l v o' Hc ->
    | o o' fp l v Hpos Hg Hnc | n l0 l1 v o o' Hnc Hnb Hnm Hnbr [fp Hfp] Hr
    | fr an ab1 ab2 Hp | fr an a a' tl Hp | fr an1 an2 ab Hp | t o
    | fr an tl a l t Hcov | l0 l1 o Hpre Hnc].
  (* LeToAbs *)
  - eapply spos_to_abs; [| exact Hf].
    intros r e Hr He; refine (to_abs_ig _ _ Hto _ _ _ Hr He).
    apply (proj1 Hf); unfold frame_vals; simpl; apply in_or_app; right; left; reflexivity.
  (* LeToSymbolic *)
  - apply (state_updates_ig _ _ _ _ _ Hu Hfp); [apply no_ignored_nob; exact Hni | apply ig_leaf; [exact I | intros ? E; discriminate] | exact Hf].
  (* LeMoveValue *)
  - assert (Hn : ~ in_abs (fst fp)) by (intro C; apply Hpos; left; exact C).
    pose proof (fp_ig_frame _ _ _ Hfp Hf Hn) as Hv.
    apply spos_push_anon; [| exact Hv].
    exact (state_updates_ig _ _ _ _ _ Hu Hfp Hv (ig_leaf (VBot _) I ltac:(intros ? E; discriminate)) Hf).
  (* LeEmptyAbs *)
  - eapply spos_empty_abs; exact Hf.
  (* LeMergeAbs *)
  - exact (spos_merge _ _ _ _ _ _ _ _ Hm Hf).
  (* LeReborrowMutBorrow *)
  - apply spos_push_anon; [exact (bor_relabel_ig _ _ _ _ _ _ Hfp Hu Hf) |].
    apply (nob_mut_bor _ ig_leafy), ig_leaf; [exact I | intros ? E; discriminate].
  (* LeFreshSharedBorrow *)
  - exact (spos_push_anon _ _ _ _ Hf (ig_leaf (VShrBor _ _) I ltac:(intros ? E; discriminate))).
  (* LeEndSharedLoan *)
  - inversion Hg as [fp1 w o1 v1 o1' Hn Hfp Hu | v1 e FR an ahd ahd' atl abtl _]; subst.
    + apply (state_updates_ig _ _ _ _ _ Hu Hfp); [| exact (fp_ig_loan _ _ _ _ Hfp Hf) | exact Hf].
      apply (fp_ig_frame _ _ _ Hfp Hf Hn).
    + exact (spos_drop_elem _ _ _ _ _ _ _ _ _ Hf).
  (* LeReborrowSharedBorrow *)
  - apply spos_push_abs.
    + apply (replace_shr_bors iw _ _ _ _ _ _
               (fun fp' o1 o2 Ha Hu Ho => state_updates_ig _ _ _ _ _ Hu Ha (ig_leaf (VShrBor _ _) I ltac:(intros ? E; discriminate))
                                            (ig_leaf (VShrBor _ _) I ltac:(intros ? E; discriminate)) Ho) Hr Hf).
    + pose proof (fp_ig_loan _ _ _ _ Hfp Hf) as Hl.
      intros e [<- | [<- | []]]; left; [apply ig_leaf; [exact I | intros ? E; discriminate] |].
      apply (nob_shr_loan _ ig_leafy), ig_strip_outer_loans; [assumption .. | exact Hl].
  (* LePermAbs *)
  - eapply spos_perm_abs; [exact Hp | exact Hf].
  (* LePermInAbs *)
  - eapply spos_perm_in_abs; [exact Hp | exact Hf].
  (* LePermAnons *)
  - eapply spos_perm_anons; [exact Hp | exact Hf].
  (* LeAnonValue *)
  - exact (spos_push_anon _ _ _ _ Hf (ig_bot _)).
  (* LeAbsDropCoveredBorrow *)
  - eapply spos_drop_covered; exact Hf.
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

Lemma rv_evals_ig o r v o' : rv_evals o r v o' -> iw o -> iw o' /\ nob ig v.
Proof.
  destruct 1 as [o op v o' H | o o' p v l Hrw _ _ _ | o o' p pi v l [Hpa Hfp] _ _ Hs]; intro Hf.
  - exact (op_evals_ig _ _ _ _ H Hf).
  - destruct (read_write_frame_ig _ _ _ _ _ _ Hrw ltac:(discriminate) Hf (ig_leaf (VMutLoan _ _) I ltac:(intros ? E; discriminate)))
      as [Hf' Hv].
    split; [exact Hf' | apply (nob_mut_bor _ ig_leafy); exact Hv].
  - split; [| apply ig_leaf; [exact I | intros ? E; discriminate]].
    destruct Hs as [pi l0 v0 o | pi v l o o' Hna _ _ Hu | pi v l o r i dp2 lk vk _ _ _ _ _].
    + exact Hf.
    + assert (Hn : ~ in_abs (fst pi)) by (intros (r & i & E); exact (Hna r i E)).
      pose proof (fp_ig_frame _ _ _ Hfp Hf Hn) as Hv.
      exact (state_updates_ig _ _ _ _ _ Hu Hfp Hv (nob_shr_loan _ ig_leafy _ _ Hv) Hf).
    + apply (spos_push_abs _ _ _ _ Hf); intros e [<- | [<- | []]]; left; [apply ig_leaf; [exact I | intros ? E; discriminate] |].
      apply (nob_shr_loan _ ig_leafy), ig_sym.
Qed.

Lemma assign_val_ig o p v o' : assign_val_evals o p v o' -> iw o -> nob ig v -> iw o'.
Proof.
  destruct 1 as [o v p vp o' o'' Hrw _ ->]; intros Hf Hv.
  destruct (read_write_frame_ig _ _ _ _ _ _ Hrw ltac:(discriminate) Hf Hv) as [Hf' Hp].
  exact (spos_push_anon _ _ _ _ Hf' Hp).
Qed.

Lemma env_reorg_ignored_wf o o' : env_reorg o o' -> ignored_wf o -> ignored_wf o'.
Proof. intros H Hw; apply ignored_wf_spos; exact (env_reorg_ig _ _ H (proj1 (ignored_wf_spos _) Hw)). Qed.

Lemma le1_ignored_wf o o' : le1 o o' -> ignored_wf o -> ignored_wf o'.
Proof. intros H Hw; apply ignored_wf_spos; exact (le1_ig _ _ H (proj1 (ignored_wf_spos _) Hw)). Qed.

Lemma le_sharp_ignored_wf o o' : le_sharp o o' -> ignored_wf o -> ignored_wf o'.
Proof. induction 1; eauto using le1_ignored_wf. Qed.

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

Lemma leaf_no_locs v : leafy v -> (forall l t, v <> VMutLoan l t) -> (forall l t, v <> VShrBor l t) -> val_has_no_locs v.
Proof.
  intros Hl Hm Hs x Hc; inversion Hc as [? dp ? sv Hd Hb]; subst; inversion Hd; subst; simpl in Hl; try contradiction.
  destruct Hb; simpl in Hl; try contradiction; [exact (Hs _ _ eq_refl) | exact (Hm _ _ eq_refl)].
Qed.

Lemma val_updates_no_locs dq c w c' :
  vanilla.symbolic.operations.ValueOperations.val_updates dq c w c' -> val_has_no_locs c -> val_has_no_locs w -> val_has_no_locs c'.
Proof.
  induction 1 as [v w _ | v w v' t pi _ IH | v w v' t pi _ IH | v0 v1 w v0' pi _ IH | v0 v1 w v1' pi _ IH
                 | v w v' l pi _ IH | v w v' l pi _ IH]; intros Hc Hw.
  - exact Hw.
  - apply no_locs_left_of, IH; [exact (no_locs_sub _ _ _ (DPLeft _ _ _ _ (DPNil _)) Hc) | exact Hw].
  - apply no_locs_right_of, IH; [exact (no_locs_sub _ _ _ (DPRight _ _ _ _ (DPNil _)) Hc) | exact Hw].
  - apply no_locs_pair_of; [apply IH; [exact (no_locs_sub _ _ _ (DPPair0 _ _ _ _ (DPNil _)) Hc) | exact Hw] |].
    exact (no_locs_sub _ _ _ (DPPair1 _ _ _ _ (DPNil _)) Hc).
  - apply no_locs_pair_of; [exact (no_locs_sub _ _ _ (DPPair0 _ _ _ _ (DPNil _)) Hc) |].
    apply IH; [exact (no_locs_sub _ _ _ (DPPair1 _ _ _ _ (DPNil _)) Hc) | exact Hw].
  - exfalso; exact (Hc l (vcl_here _ _ (IsShrLoan _ _))).
  - exfalso; exact (Hc l (vcl_here _ _ (IsMutBor _ _))).
Qed.

Lemma elem_has_loc e : elem_shape e -> exists l, val_contains_loc l e.
Proof. destruct 1; eexists; apply vcl_here; constructor. Qed.

Lemma elem_updates e dq w e' x :
  elem_shape e -> vanilla.symbolic.operations.ValueOperations.val_updates dq e w e' -> dp_applies dq e x -> val_has_no_locs x -> val_has_no_locs w ->
  elem_shape e'.
Proof.
  intros He Hu Hd Hx Hw.
  destruct dq as [| s dq].
  - inversion Hd; subst; destruct (elem_has_loc _ He) as [l Hl]; exfalso; exact (Hx _ Hl).
  - destruct He as [l t | l c Hc | l t | l c Hc]; inversion Hu; subst;
      constructor; exact (val_updates_no_locs _ _ _ _ ltac:(eassumption) Hc Hw).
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

Lemma elem_root e dq x l : elem_shape e -> dp_applies dq e x -> val_contains_loc l x -> dq = [] /\ x = e.
Proof.
  intros He Hd Hl; destruct He as [l0 t | l0 c Hc | l0 t | l0 c Hc]; inversion Hd; subst; auto;
    exfalso; exact (Hc l (sub_loc _ _ _ _ ltac:(eassumption) Hl)).
Qed.

(** A write over a value holding a location: inside an abstraction that
    value is the whole element. *)
Lemma state_updates_relabel_aw fp o x w o' :
  fp_applies fp o x -> state_updates fp o w o' -> aw o -> (exists l, val_contains_loc l x) ->
  (elem_shape x -> elem_shape w) -> aw o'.
Proof.
  intros [b0 [Hg0 Hd0]] (b & b' & Hg & Hv & Hs) Ho [l Hl] Hx.
  rewrite Hg in Hg0; injection Hg0 as <-.
  apply (spos_set _ _ _ _ _ _ Hs Ho); [intros; exact I | intro Hin].
  pose proof (proj1 (spos_get _ _ _ _ _ Ho Hg) Hin) as He.
  destruct (elem_root _ _ _ _ He Hd0 Hl) as [Hdq ->].
  rewrite Hdq in Hv; inversion Hv; subst; exact (Hx He).
Qed.

Lemma to_abs_aw v a : SymbolicSemantics.to_abs v a -> forall r e, In r a -> In e r -> elem_shape e.
Proof.
  induction 1 as [v _ | v v' t a _ _ IH | l t | l c Hc | vl al vr ar _ IHl _ IHr | l t | l v va _ _ _ IH].
  - intros r e [].
  - exact IH.
  - intros r e [<- | []] [<- | []]; constructor.
  - intros r e [<- | []] [<- | []]; constructor; exact Hc.
  - intros r0 e Hr; apply in_app_or in Hr as [Hr | Hr]; eauto.
  - intros r e [<- | []] [<- | []]; constructor.
  - intros r e [<- | []] [<- | Hin].
    + constructor; apply leaf_no_locs; [exact I | intros ? ? E; discriminate | intros ? ? E; discriminate].
    + apply in_concat in Hin as [r' [Hr' He]]; eauto.
Qed.

Lemma elem_shape_relabel l0 l1 e : elem_shape e -> elem_shape (relabel_val l0 l1 e).
Proof.
  destruct 1 as [l t | l c Hc | l t | l c Hc]; simpl.
  - constructor.
  - rewrite (relabel_val_no_locs _ _ _ Hc); constructor; exact Hc.
  - constructor.
  - rewrite (relabel_val_no_locs _ _ _ Hc); constructor; exact Hc.
Qed.

Lemma give_back_frame_aw fp w o v o' : give_back fp w o v o' -> aw o -> aw o'.
Proof.
  destruct 1 as [fp w o v o' Hn _ Hu | v e FR an ahd ahd' atl abtl _]; intro Ho.
  - exact (state_updates_frame_aw _ _ _ _ Hu Ho Hn).
  - exact (spos_drop_elem _ _ _ _ _ _ _ _ _ Ho).
Qed.

Lemma env_reorg_aw o o' : env_reorg o o' -> aw o -> aw o'.
Proof.
  intros H Hf; destruct H.
  - exact (give_back_frame_aw _ _ _ _ _ H0 Hf).
  - exact (state_updates_frame_aw _ _ _ _ H3 Hf H0).
  - exact (give_back_frame_aw _ _ _ _ _ H4 (state_updates_frame_aw _ _ _ _ H3 Hf H0)).
  - eapply spos_end_abstraction; [| exact Hf]; eapply Forall2_impl; [| exact H]; intros; exact I.
Qed.

Lemma le1_aw o o' : le1 o o' -> aw o -> aw o'.
Proof.
  intros H Hf; destruct H as
    [fr v an ab a Hto | fp v ov os Hfp Hu Hnl Hnb Hni Hty | fp ov ob v o' Hfp Hu Hnol Hpos Hty ->
    | fr an ab | fr an tl a0 a1 a Hm | l0 l1 fp v ob0 ob1 Hnc Hfp Hu | o l v o' Hc ->
    | o o' fp l v Hpos Hg Hnc | n l0 l1 v o o' Hnc Hnb Hnm Hnbr [fp Hfp] Hr
    | fr an ab1 ab2 Hp | fr an a a' tl Hp | fr an1 an2 ab Hp | t o
    | fr an tl a l t Hcov | l0 l1 o Hpre Hnc].
  - eapply spos_to_abs; [| exact Hf]; exact (to_abs_aw _ _ Hto).
  - apply (state_updates_aw _ _ _ _ Hu Hf); intros _; exists v; split; [exact Hfp | split; [exact Hnl | apply sym_has_no_locs]].
  - apply spos_push_anon; [| exact I].
    exact (state_updates_frame_aw _ _ _ _ Hu Hf (fun C => Hpos (or_introl C))).
  - eapply spos_empty_abs; exact Hf.
  - exact (spos_merge _ _ _ _ _ _ _ _ Hm Hf).
  - apply spos_push_anon; [| exact I].
    apply (state_updates_relabel_aw _ _ _ _ _ Hfp Hu Hf (ex_intro _ l0 (vcl_here _ _ (IsMutBor _ _)))).
    intro He; inversion He; subst; constructor; assumption.
  - exact (spos_push_anon _ _ _ _ Hf I).
  - exact (give_back_frame_aw _ _ _ _ _ Hg Hf).
  - apply spos_push_abs.
    + apply (replace_shr_bors aw _ _ _ _ _ _
               (fun fp' o1 o2 Ha Hu Ho => state_updates_relabel_aw _ _ _ _ _ Ha Hu Ho (ex_intro _ _ (vcl_here _ _ (IsShrBor _ _)))
                                            (fun _ => ElemShrBor _ _)) Hr Hf).
    + intros e [<- | [<- | []]]; constructor; apply strip_outer_loans_no_locs; assumption.
  - eapply spos_perm_abs; [exact Hp | exact Hf].
  - eapply spos_perm_in_abs; [exact Hp | exact Hf].
  - eapply spos_perm_anons; [exact Hp | exact Hf].
  - exact (spos_push_anon _ _ _ _ Hf I).
  - eapply spos_drop_covered; exact Hf.
  - apply (spos_relabel _ _ _ _ _); [intros; exact I | apply elem_shape_relabel | exact Hf].
Qed.

Lemma read_write_frame_aw o p k v w o' : read_write o p k v w o' -> k <> MImm -> aw o -> aw o'.
Proof.
  intros (pi & [Hpa _] & Hu) Hk Ho; apply (state_updates_frame_aw _ _ _ _ Hu Ho).
  rewrite (place_address_frame _ _ _ _ Hpa Hk); apply frame_not_abs.
Qed.

Lemma op_evals_aw o op v o' : op_evals o op v o' -> aw o -> aw o'.
Proof.
  induction 1 as [o o' p v Hrw _ _ | o0 o1 o2 op0 op1 v0 v1 _ IH0 _ IH1 | o o' op v t _ IH | o o' op v t _ IH | o]; intro Ho.
  - exact (read_write_frame_aw _ _ _ _ _ _ Hrw ltac:(discriminate) Ho).
  - exact (IH1 (IH0 Ho)).
  - exact (IH Ho).
  - exact (IH Ho).
  - exact Ho.
Qed.

Lemma rv_evals_aw o r v o' : rv_evals o r v o' -> aw o -> aw o'.
Proof.
  destruct 1 as [o op v o' H | o o' p v l Hrw _ _ _ | o o' p pi v l _ _ _ Hs]; intro Hf.
  - exact (op_evals_aw _ _ _ _ H Hf).
  - exact (read_write_frame_aw _ _ _ _ _ _ Hrw ltac:(discriminate) Hf).
  - destruct Hs as [pi l0 v0 o | pi v l o o' Hna _ _ Hu | pi v l o r i dp2 lk vk _ _ _ _ _].
    + exact Hf.
    + apply (state_updates_frame_aw _ _ _ _ Hu Hf); intros (r & i & E); exact (Hna r i E).
    + apply (spos_push_abs _ _ _ _ Hf); intros e [<- | [<- | []]]; constructor; apply sym_of_no_locs.
Qed.

Lemma assign_val_aw o p v o' : assign_val_evals o p v o' -> aw o -> aw o'.
Proof.
  destruct 1 as [o v p vp o' o'' Hrw _ ->]; intro Hf.
  exact (spos_push_anon _ _ _ _ (read_write_frame_aw _ _ _ _ _ _ Hrw ltac:(discriminate) Hf) I).
Qed.

Lemma env_reorg_abs_locs_wf o o' : env_reorg o o' -> abs_locs_wf o -> abs_locs_wf o'.
Proof. intros H Hw; apply abs_locs_wf_spos; exact (env_reorg_aw _ _ H (proj1 (abs_locs_wf_spos _) Hw)). Qed.

Lemma le1_abs_locs_wf o o' : le1 o o' -> abs_locs_wf o -> abs_locs_wf o'.
Proof. intros H Hw; apply abs_locs_wf_spos; exact (le1_aw _ _ H (proj1 (abs_locs_wf_spos _) Hw)). Qed.

Lemma le_sharp_abs_locs_wf o o' : le_sharp o o' -> abs_locs_wf o -> abs_locs_wf o'.
Proof. induction 1; eauto using le1_abs_locs_wf. Qed.

Lemma assign_abs_locs_wf o p r o' : assign_evals o p r o' -> abs_locs_wf o -> abs_locs_wf o'.
Proof.
  destruct 1 as [o r v o1 p o' Hr Ha]; intro Hw; apply abs_locs_wf_spos.
  exact (assign_val_aw _ _ _ _ Ha (rv_evals_aw _ _ _ _ Hr (proj1 (abs_locs_wf_spos _) Hw))).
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
  split; [apply sym_has_no_locs |].
  destruct Hw' as [-> | ->]; [apply no_locs_left_of | apply no_locs_right_of]; apply sym_of_no_locs.
Qed.

(** * Bottoms *)

Definition bt (sv : val) : Prop := exists t, sv = VBot t.

Notation inside := dp_inside_borrowed_val.

Definition clean (u : val) : Prop := forall dq sv, dp_applies dq u sv -> ~ bt sv.

Definition bp (v : val) : Prop := forall dp sv, dp_applies dp v sv -> inside dp -> ~ bt sv.

Lemma no_bottoms_clean u : no_bottoms u <-> clean u.
Proof.
  split.
  - intros H dq sv Hd (t & ->); exact (H (ex_intro _ dq (ex_intro _ t Hd))).
  - intros H (dp & t & Hd); exact (H _ _ Hd (ex_intro _ t eq_refl)).
Qed.

Lemma bots_plain_sall o : bots_plain o <-> sall bp o.
Proof.
  split.
  - intros H y Hy dp sv Hd Hin (t & ->); exact (H _ Hy _ _ Hd Hin).
  - intros H y Hy dp t Hd Hin; exact (H _ Hy _ _ Hd Hin (ex_intro _ t eq_refl)).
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

Lemma bp_mut_bor l a : clean a -> bp (VMutBor l a).
Proof.
  intros Ha dq sv Hd Hin; inversion Hd; subst; [exfalso; exact (not_inside_nil Hin) |].
  eapply Ha; eassumption.
Qed.

Lemma bp_leaf v : leafy v -> bp v.
Proof. intros Hl dq sv Hd Hin; inversion Hd; subst; simpl in Hl; try contradiction; exfalso; exact (not_inside_nil Hin). Qed.

Lemma bp_bor l v : bp (VMutBor l v) -> clean v.
Proof. intro Hb; exact (bp_under [PiUnbor] _ _ (DPUnbor _ _ _ _ (DPNil _)) (or_intror (or_introl eq_refl)) Hb). Qed.

Lemma bp_loan l u : bp (VShrLoan l u) -> clean u.
Proof. intro Hb; exact (bp_under [PiUnloan] _ _ (DPUnloan _ _ _ _ (DPNil _)) (or_introl (or_introl eq_refl)) Hb). Qed.

Lemma clean_leaf v : leafy v -> (forall t, v <> VBot t) -> clean v.
Proof.
  intros Hl Hb dq sv Hd; inversion Hd; subst; simpl in Hl; try contradiction.
  intros (t & E); subst; exact (Hb t eq_refl).
Qed.

Lemma clean_pair a b : clean a -> clean b -> clean (VPair a b).
Proof.
  intros Ha Hb dq sv Hd; inversion Hd; subst; [intros (t & E); discriminate | eapply Ha | eapply Hb]; eassumption.
Qed.

Lemma clean_left a t : clean a -> clean (VLeft a t).
Proof. intros Ha dq sv Hd; inversion Hd; subst; [intros (t' & E); discriminate | eapply Ha; eassumption]. Qed.

Lemma clean_right t a : clean a -> clean (VRight t a).
Proof. intros Ha dq sv Hd; inversion Hd; subst; [intros (t' & E); discriminate | eapply Ha; eassumption]. Qed.

Lemma clean_shr_loan l a : clean a -> clean (VShrLoan l a).
Proof. intros Ha dq sv Hd; inversion Hd; subst; [intros (t' & E); discriminate | eapply Ha; eassumption]. Qed.

Lemma clean_mut_bor l a : clean a -> clean (VMutBor l a).
Proof. intros Ha dq sv Hd; inversion Hd; subst; [intros (t' & E); discriminate | eapply Ha; eassumption]. Qed.

Lemma clean_updates dp v w v' : vanilla.symbolic.operations.ValueOperations.val_updates dp v w v' -> clean v -> clean w -> clean v'.
Proof.
  induction 1 as [v w _ | v w v' t pi _ IH | v w v' t pi _ IH | v0 v1 w v0' pi _ IH | v0 v1 w v1' pi _ IH
                 | v w v' l pi _ IH | v w v' l pi _ IH]; intros Hv Hw.
  - exact Hw.
  - apply clean_left, IH; [exact (clean_sub _ _ _ (DPLeft _ _ _ _ (DPNil _)) Hv) | exact Hw].
  - apply clean_right, IH; [exact (clean_sub _ _ _ (DPRight _ _ _ _ (DPNil _)) Hv) | exact Hw].
  - apply clean_pair; [apply IH; [exact (clean_sub _ _ _ (DPPair0 _ _ _ _ (DPNil _)) Hv) | exact Hw] | exact (clean_sub _ _ _ (DPPair1 _ _ _ _ (DPNil _)) Hv)].
  - apply clean_pair; [exact (clean_sub _ _ _ (DPPair0 _ _ _ _ (DPNil _)) Hv) | apply IH; [exact (clean_sub _ _ _ (DPPair1 _ _ _ _ (DPNil _)) Hv) | exact Hw]].
  - apply clean_shr_loan, IH; [exact (clean_sub _ _ _ (DPUnloan _ _ _ _ (DPNil _)) Hv) | exact Hw].
  - apply clean_mut_bor, IH; [exact (clean_sub _ _ _ (DPUnbor _ _ _ _ (DPNil _)) Hv) | exact Hw].
Qed.

Lemma val_updates_bp dp v w v' : vanilla.symbolic.operations.ValueOperations.val_updates dp v w v' -> bp v -> bp w -> (inside dp -> clean w) -> bp v'.
Proof.
  induction 1 as [v w _ | v w v' t pi Hu IH | v w v' t pi Hu IH | v0 v1 w v0' pi Hu IH | v0 v1 w v1' pi Hu IH
                 | v w v' l pi Hu IH | v w v' l pi Hu IH]; intros Hv Hw Hin.
  - exact Hw.
  - apply bp_left, IH; [exact (bp_sub _ _ _ (DPLeft _ _ _ _ (DPNil _)) Hv) | exact Hw | intro I0; apply Hin, inside_cons, I0].
  - apply bp_right, IH; [exact (bp_sub _ _ _ (DPRight _ _ _ _ (DPNil _)) Hv) | exact Hw | intro I0; apply Hin, inside_cons, I0].
  - apply bp_pair; [apply IH; [exact (bp_sub _ _ _ (DPPair0 _ _ _ _ (DPNil _)) Hv) | exact Hw | intro I0; apply Hin, inside_cons, I0]
                   | exact (bp_sub _ _ _ (DPPair1 _ _ _ _ (DPNil _)) Hv)].
  - apply bp_pair; [exact (bp_sub _ _ _ (DPPair0 _ _ _ _ (DPNil _)) Hv)
                   | apply IH; [exact (bp_sub _ _ _ (DPPair1 _ _ _ _ (DPNil _)) Hv) | exact Hw | intro I0; apply Hin, inside_cons, I0]].
  - apply bp_shr_loan; apply (clean_updates _ _ _ _ Hu (bp_loan _ _ Hv)), Hin; left; left; reflexivity.
  - apply bp_mut_bor; apply (clean_updates _ _ _ _ Hu (bp_bor _ _ Hv)), Hin; right; left; reflexivity.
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

Lemma bor_relabel_bp fp o l0 l1 v o' :
  fp_applies fp o (VMutBor l0 v) -> state_updates fp o (VMutBor l1 v) o' -> sall bp o -> sall bp o'.
Proof.
  intros Hfp Hu Ho; pose proof (bp_bor _ _ (fp_applies_bp _ _ _ Hfp Ho)) as Hc.
  exact (state_updates_clean _ _ _ _ Hu Ho (clean_mut_bor _ _ Hc)).
Qed.

Lemma bp_bot t : bp (bot_of t).
Proof. induction t; simpl; try (apply bp_leaf; exact I); apply bp_pair; assumption. Qed.

Lemma clean_sym t : clean (sym_of t).
Proof. induction t; simpl; try (apply clean_leaf; [exact I | intros ? E; discriminate]); apply clean_pair; assumption. Qed.

Lemma clean_strip_outer_loans v :
  no_mut_loans v -> no_borrows v -> clean v -> clean (strip_outer_loans v).
Proof.
  intros Hsm Hsb; rewrite (strip_outer_loans_total_eq v Hsm Hsb); clear Hsm Hsb.
  induction v; simpl; intro H; try exact H; try apply clean_sym; try (apply clean_leaf; [exact I | intros ? E; discriminate]).
  - apply clean_pair; [apply IHv1 | apply IHv2]; [exact (clean_sub _ _ _ (DPPair0 _ _ _ _ (DPNil _)) H) | exact (clean_sub _ _ _ (DPPair1 _ _ _ _ (DPNil _)) H)].
  - apply clean_left, IHv; exact (clean_sub _ _ _ (DPLeft _ _ _ _ (DPNil _)) H).
  - apply clean_right, IHv; exact (clean_sub _ _ _ (DPRight _ _ _ _ (DPNil _)) H).
  - apply IHv; exact (clean_sub _ _ _ (DPUnloan _ _ _ _ (DPNil _)) H).
Qed.

Lemma bt_relabel l0 l1 sv : bt (relabel_val l0 l1 sv) -> bt sv.
Proof. destruct sv; intros (t' & E); try discriminate; exists t'; exact E. Qed.

Lemma pa_move_outside o pi v p pi' : place_address_aux o pi v p MMove pi' -> ~ inside (snd pi) -> ~ inside (snd pi').
Proof.
  remember MMove as k eqn:Ek; induction 1; intros Hn; subst; try discriminate; try congruence; auto;
    apply IHplace_address_aux; auto; intro Hc; apply inside_push_back in Hc as [Hc | [E | E]];
    first [exact (Hn Hc) | discriminate E].
Qed.

Lemma place_address_move_outside o p pi : place_address o p MMove pi -> ~ inside (snd pi).
Proof. intros [bigv [_ Hpa]]; exact (pa_move_outside _ _ _ _ _ Hpa not_inside_nil). Qed.

Lemma place_address_root o x k pi : place_address o (PNil, x) k pi -> snd pi = [].
Proof. intros [bigv [_ Hpa]]; simpl in Hpa; inversion Hpa; subst; [reflexivity | congruence]. Qed.

Lemma to_abs_bp v a : SymbolicSemantics.to_abs v a -> bp v -> forall r e, In r a -> In e r -> bp e.
Proof.
  induction 1 as [v _ | v v' t a [-> | ->] _ IH | l t | l c _ | vl al vr ar _ IHl _ IHr | l t | l v va _ _ _ IH];
    intro Hn.
  - intros r e [].
  - apply IH; exact (bp_sub _ _ _ (DPLeft _ _ _ _ (DPNil _)) Hn).
  - apply IH; exact (bp_sub _ _ _ (DPRight _ _ _ _ (DPNil _)) Hn).
  - intros r e [<- | []] [<- | []]; apply bp_leaf; exact I.
  - intros r e [<- | []] [<- | []]; exact Hn.
  - intros r0 e Hr; apply in_app_or in Hr as [Hr | Hr];
      [apply (IHl (bp_sub _ _ _ (DPPair0 _ _ _ _ (DPNil _)) Hn) r0) | apply (IHr (bp_sub _ _ _ (DPPair1 _ _ _ _ (DPNil _)) Hn) r0)];
      assumption.
  - intros r e [<- | []] [<- | []]; apply bp_leaf; exact I.
  - intros r e [<- | []] [<- | Hin].
    + apply bp_mut_bor, clean_leaf; [exact I | intros ? E; discriminate].
    + apply in_concat in Hin as [r' [Hr' He]]; exact (IH (bp_sub _ _ _ (DPUnbor _ _ _ _ (DPNil _)) Hn) r' e Hr' He).
Qed.

Lemma end_elem_bp e e' : vanilla.symbolic.operations.ValueOperations.end_elem e e' -> bp e'.
Proof. destruct 1; [apply bp_leaf; exact I | apply bp_mut_bor, clean_sym]. Qed.

Lemma give_back_clean_bp fp w o v o' : give_back fp w o v o' -> sall bp o -> clean v -> sall bp o'.
Proof.
  destruct 1 as [fp w o v o' _ _ Hu | v e FR an ahd ahd' atl abtl _]; intros Ho Hv.
  - exact (state_updates_clean _ _ _ _ Hu Ho Hv).
  - exact (sall_drop_elem _ _ _ _ _ _ _ _ Ho).
Qed.

Lemma bp_relabel l0 l1 v : bp v -> bp (relabel_val l0 l1 v).
Proof.
  intros Hb dq sv Hd Hin Hs.
  destruct (dp_applies_relabel_inv _ _ _ _ _ Hd) as [sv0 [Hd0 ->]].
  exact (Hb _ _ Hd0 Hin (bt_relabel _ _ _ Hs)).
Qed.

Lemma env_reorg_bp o o' : env_reorg o o' -> sall bp o -> sall bp o'.
Proof.
  intros H Hf; destruct H.
  (* ReorgEndShrLoan *)
  - exact (give_back_clean_bp _ _ _ _ _ H0 Hf (bp_loan _ _ (fp_applies_bp _ _ _ (give_back_applies _ _ _ _ _ H0) Hf))).
  (* ReorgEndShrBor *)
  - apply (state_updates_bp _ _ _ _ H3 Hf (bp_leaf (VBot _) I)); intro Hin; exfalso; exact (H Hin).
  (* ReorgEndMutBor *)
  - apply (give_back_clean_bp _ _ _ _ _ H4); [| exact (bp_bor _ _ (fp_applies_bp _ _ _ H1 Hf))].
    apply (state_updates_bp _ _ _ _ H3 Hf (bp_leaf (VBot _) I)); intro Hin; exfalso; exact (H Hin).
  (* ReorgEndAbstraction *)
  - exact (sall_end_abstraction _ _ _ _ _ _ _ (Forall2_impl _ end_elem_bp H) Hf).
Qed.

Lemma le1_bp o o' : le1 o o' -> sall bp o -> sall bp o'.
Proof.
  intros H Hf; destruct H as
    [fr v an ab a Hto | fp v ov os Hfp Hu Hnl Hnb Hni Hty | fp ov ob v o' Hfp Hu Hnol Hpos Hty ->
    | fr an ab | fr an tl a0 a1 a Hm | l0 l1 fp v ob0 ob1 Hnc Hfp Hu | o l v o' Hc ->
    | o o' fp l v Hpos Hg Hnc | n l0 l1 v o o' Hnc Hnb Hnm Hnbr [fp Hfp] Hr
    | fr an ab1 ab2 Hp | fr an a a' tl Hp | fr an1 an2 ab Hp | t o
    | fr an tl a l t Hcov | l0 l1 o Hpre Hnc].
  (* LeToAbs *)
  - apply (sall_parts _ _ _ _ _ _ Hf).
    + intros x Hx; left; right; exact Hx.
    + intros x Hx; rewrite concat_app in Hx; apply in_app_or in Hx as [Hx | Hx]; [| left; exact Hx].
      right; apply in_concat in Hx as [r [Hr He]].
      refine (to_abs_bp _ _ Hto _ _ _ Hr He); apply Hf; unfold state_vals; simpl.
      apply in_or_app; right; left; reflexivity.
  (* LeToSymbolic *)
  - exact (state_updates_clean _ _ _ _ Hu Hf (clean_leaf (VSymbolic _) I ltac:(intros ? E; discriminate))).
  (* LeMoveValue *)
  - apply sall_push_anon; [| exact (fp_applies_bp _ _ _ Hfp Hf)].
    apply (state_updates_bp _ _ _ _ Hu Hf (bp_leaf (VBot _) I)); intro Hin; exfalso; apply Hpos; right; exact Hin.
  (* LeEmptyAbs *)
  - apply (sall_parts _ _ _ _ _ _ Hf); intros x Hx; left; exact Hx.
  (* LeMergeAbs *)
  - exact (sall_merge _ _ _ _ _ _ _ Hm Hf).
  (* LeReborrowMutBorrow *)
  - apply sall_push_anon; [exact (bor_relabel_bp _ _ _ _ _ _ Hfp Hu Hf) |].
    apply bp_mut_bor, clean_leaf; [exact I | intros ? E; discriminate].
  (* LeFreshSharedBorrow *)
  - exact (sall_push_anon _ _ _ Hf (bp_leaf (VShrBor _ _) I)).
  (* LeEndSharedLoan *)
  - exact (give_back_clean_bp _ _ _ _ _ Hg Hf (bp_loan _ _ (fp_applies_bp _ _ _ (give_back_applies _ _ _ _ _ Hg) Hf))).
  (* LeReborrowSharedBorrow *)
  - apply sall_push_abs.
    + apply (replace_shr_bors (sall bp) _ _ _ _ _ _
               (fun fp' o1 o2 _ Hu Ho => state_updates_clean _ _ _ _ Hu Ho (clean_leaf (VShrBor _ _) I ltac:(intros ? E; discriminate)))
               Hr Hf).
    + intros e [<- | [<- | []]]; [exact (bp_leaf (VShrBor _ _) I) |].
      apply bp_shr_loan, clean_strip_outer_loans; [assumption .. | apply no_bottoms_clean; assumption].
  (* LePermAbs *)
  - exact (sall_perm_abs _ _ _ _ _ Hp Hf).
  (* LePermInAbs *)
  - exact (sall_perm_in_abs _ _ _ _ _ _ Hp Hf).
  (* LePermAnons *)
  - exact (sall_perm_anons _ _ _ _ _ Hp Hf).
  (* LeAnonValue *)
  - exact (sall_push_anon _ _ _ Hf (bp_bot _)).
  (* LeAbsDropCoveredBorrow *)
  - apply (sall_parts _ _ _ _ _ _ Hf); [intros x Hx; left; exact Hx |].
    intros x Hx; left; simpl in *; right; exact Hx.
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

Lemma rv_evals_bp o r v o' : rv_evals o r v o' -> sall bp o -> sall bp o' /\ clean v.
Proof.
  destruct 1 as [o op v o' H | o o' p v l (pi & _ & Hu) Hnb _ _ | o o' p pi v l _ Hnb _ Hs]; intro Hf.
  - exact (op_evals_bp _ _ _ _ H Hf).
  - split; [exact (state_updates_clean _ _ _ _ Hu Hf (clean_leaf (VMutLoan _ _) I ltac:(intros ? E; discriminate))) |].
    apply clean_mut_bor, no_bottoms_clean; exact Hnb.
  - split; [| apply clean_leaf; [exact I | intros ? E; discriminate]].
    destruct Hs as [pi l0 v0 o | pi v l o o' _ _ _ Hu | pi v l o r i dp2 lk vk _ _ _ _ _].
    + exact Hf.
    + exact (state_updates_clean _ _ _ _ Hu Hf (clean_shr_loan _ _ (proj1 (no_bottoms_clean _) Hnb))).
    + apply (sall_push_abs _ _ _ Hf); intros e [<- | [<- | []]]; [exact (bp_leaf (VShrBor _ _) I) |].
      apply bp_shr_loan, clean_sym.
Qed.

Lemma assign_val_bp o p v o' :
  assign_val_evals o p v o' -> sall bp o -> bp v -> (clean v \/ fst p = PNil) -> sall bp o'.
Proof.
  destruct 1 as [o v p vp o' o'' (pi & [Hpa Hfp] & Hu) _ ->]; intros Hf Hv Hc.
  apply sall_push_anon; [| exact (fp_applies_bp _ _ _ Hfp Hf)].
  apply (state_updates_bp _ _ _ _ Hu Hf Hv); intro Hin; destruct Hc as [Hc | Hp]; [exact Hc |].
  destruct p as [pc x]; simpl in Hp; subst pc.
  rewrite (place_address_root _ _ _ _ Hpa) in Hin; exfalso; exact (not_inside_nil Hin).
Qed.

Lemma env_reorg_bots_plain o o' : env_reorg o o' -> bots_plain o -> bots_plain o'.
Proof. intros H Hw; apply bots_plain_sall; exact (env_reorg_bp _ _ H (proj1 (bots_plain_sall _) Hw)). Qed.

Lemma le1_bots_plain o o' : le1 o o' -> bots_plain o -> bots_plain o'.
Proof. intros H Hw; apply bots_plain_sall; exact (le1_bp _ _ H (proj1 (bots_plain_sall _) Hw)). Qed.

Lemma le_sharp_bots_plain o o' : le_sharp o o' -> bots_plain o -> bots_plain o'.
Proof. induction 1; eauto using le1_bots_plain. Qed.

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

(** * Facts the simulation reads *)

Lemma bot_plain_bp x : bot_plain x <-> bp x.
Proof.
  split.
  - intros H dp sv Hd Hin (t & ->); exact (H _ _ Hd Hin).
  - intros H dp t Hd Hin; exact (H _ _ Hd Hin (ex_intro _ t eq_refl)).
Qed.

Lemma bot_of_plain t : bot_plain (bot_of t).
Proof. apply bot_plain_bp, bp_bot. Qed.

Lemma bot_plain_leaf x :
  match x with VBot _ | VUnit | VSymbolic _ | VIgnored _ | VMutLoan _ _ | VShrBor _ _ => True | _ => False end ->
  bot_plain x.
Proof. intro Hx; apply bot_plain_bp, bp_leaf; destruct x; try contradiction; exact I. Qed.

Lemma bot_plain_mutbor l c : no_bottoms c -> bot_plain (VMutBor l c).
Proof. intro Hc; apply bot_plain_bp, bp_mut_bor, no_bottoms_clean, Hc. Qed.

Lemma bot_plain_pair a b : bot_plain a -> bot_plain b -> bot_plain (VPair a b).
Proof. intros Ha Hb; apply bot_plain_bp, bp_pair; apply bot_plain_bp; assumption. Qed.

Lemma bot_plain_shrloan l c : no_bottoms c -> bot_plain (VShrLoan l c).
Proof. intro Hc; apply bot_plain_bp, bp_shr_loan, no_bottoms_clean, Hc. Qed.

Lemma no_bottoms_bot_plain x : no_bottoms x -> bot_plain x.
Proof. intros Hnb dp t Hd _; apply Hnb; exists dp, t; exact Hd. Qed.

Lemma abs_locs_wf_sub o r i dq x : abs_locs_wf o -> dq <> [] -> fp_applies (InAbs r i, dq) o x -> val_has_no_locs x.
Proof.
  intros Hwf Hne [b [Hb Hd]] l Hl; cbn [fst snd] in Hb, Hd.
  pose proof (proj1 (spos_get _ _ _ _ _ (proj1 (abs_locs_wf_spos o) Hwf) Hb) (ex_intro _ r (ex_intro _ i eq_refl))) as He.
  exact (Hne (proj1 (elem_root _ _ _ _ He Hd Hl))).
Qed.
