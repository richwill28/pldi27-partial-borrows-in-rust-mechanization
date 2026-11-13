(*! Refinement is kept by the branch a match takes: where the right side of
    [le_sharp] reads an injection, possibly under a shared loan, the left
    reads one of the same branch.  [loans_wf] on the left is needed:
    [LeEndSharedLoan] ends a loan directly inside another one, so the right
    reads [VShrLoan l (VLeft v t)] where the left holds
    [VShrLoan l (VShrLoan l2 (VLeft v t))], which no [EMatch*] rule accepts. *)

From Stdlib Require Import List Relations.Relation_Operators Permutation.
Require Import Mechanization.semantics.views.combined.PlusSemantics.
Require Import Mechanization.semantics.common.data.Base Mechanization.proofs.common.lib Mechanization.proofs.common.operations.CommonOperations.
Require Import Mechanization.proofs.views.common.operations.ViewsOperations.
Require Import Mechanization.proofs.views.symbolic.operations.ValueOperations.
Require Import Mechanization.proofs.views.combined.PlusSemantics.
Require Import Mechanization.proofs.views.combined.Relabel.
Require Import Mechanization.proofs.views.combined.LeVarPred.
Require Import Mechanization.proofs.views.spec.StateWF.
Require Import Mechanization.proofs.views.invariants.VanillaWF.
Require Import Mechanization.proofs.views.invariants.RefsFit.
Require Import Mechanization.proofs.views.invariants.LabelsTyped.
Require Import Mechanization.proofs.views.invariants.TypingEval.
Require Import Mechanization.proofs.views.invariants.StateLabels.
Require Import Mechanization.proofs.views.invariants.StateWFPreservation.
Require Import Mechanization.proofs.views.combined.FreshLabel.
Import ListNotations.

Definition under_loan (P : val -> Prop) (w : val) : Prop :=
  P w \/ exists l u, w = VShrLoan l u /\ P u.

(** The value an [EMatchLeft]/[EMatchRight] premise accepts. *)
Definition match_branch (C : val -> val) : val -> Prop :=
  under_loan (fun w => exists u, w = C u).

(** Same type and constructor; children and labels are free. *)
Definition same_head (x y : val) : Prop :=
  ty_of x = ty_of y /\
  match x, y with
  | VUnit, VUnit | VPair _ _, VPair _ _ | VLeft _ _, VLeft _ _ | VRight _ _, VRight _ _
  | VBot _, VBot _ | VMutLoan _ _, VMutLoan _ _ | VShrLoan _ _, VShrLoan _ _
  | VBorrow _ _, VBorrow _ _ | VSymbolic _, VSymbolic _ | VIgnored _, VIgnored _ => True
  | _, _ => False
  end.

Lemma same_head_refl x : same_head x x.
Proof. split; [reflexivity | destruct x; exact I]. Qed.

Lemma same_head_sym x y : same_head x y -> same_head y x.
Proof. intros [E H]; split; [symmetry; exact E | destruct x, y; simpl in H |- *; exact H]. Qed.

Lemma same_head_trans x y z : same_head x y -> same_head y z -> same_head x z.
Proof. intros [E1 H1] [E2 H2]; split; [exact (eq_trans E1 E2) | destruct x, y, z; simpl in H1, H2 |- *; auto]. Qed.


Lemma val_updates_head s dq v w v' : val_updates (s :: dq) v w v' -> same_head v v'.
Proof. intro H; split; [symmetry; exact (val_updates_ty _ _ _ _ H) | inversion H; exact I]. Qed.

Lemma relabel_head l l' u : same_head (relabel_val l l' u) u.
Proof. split; [apply relabel_val_ty | destruct u; exact I]. Qed.

Lemma under_loan_mono P Q w : (forall u, P u -> Q u) -> under_loan P w -> under_loan Q w.
Proof.
  intros HPQ [HP | [l [u [-> HP]]]]; [left; exact (HPQ _ HP) | right; exists l, u; split; [reflexivity | exact (HPQ _ HP)]].
Qed.

(** The values a match or a symbolic expansion can be on. *)
Definition shape_ok (u : val) : Prop :=
  match u with
  | VUnit | VBot _ | VMutLoan _ _ | VShrLoan _ _ | VBorrow _ _ | VSymbolic (TRef _ _) => False
  | _ => True
  end.

Lemma same_head_shape_ok x y : same_head x y -> shape_ok y -> shape_ok x.
Proof. intros [Hty Hh] Hy; destruct x, y; simpl in Hh, Hty; try contradiction; try exact Hy; subst; exact Hy. Qed.

Lemma same_head_not_sym x y t : same_head x y -> ty_of y = t -> y <> VSymbolic t -> x <> VSymbolic t.
Proof. intros [Hty Hh] Hyt Hne ->; apply Hne; destruct y; simpl in Hh; try contradiction; subst; reflexivity. Qed.

Definition not_nested (o : state) : Prop :=
  forall pil k k2 x, ~ fp_applies pil o (VShrLoan k (VShrLoan k2 x)).

Lemma loans_wf_not_nested o : loans_wf o -> not_nested o.
Proof. intros [_ Hn] pil k k2 x [b [Hg Hd]]; exact (Hn _ _ _ _ (state_get_va_in _ _ _ Hg) Hd _ _ eq_refl). Qed.

Lemma state_get_va_root x o : state_get x o = state_get_va (Inframes 0 x) o.
Proof. destruct o as [[| f fr] an ab]; reflexivity. Qed.

(** * Reads across a value relation

    [VR pil vl pi vr] relates the value [vl] the left holds at [pil] to the
    value [vr] the right holds at [pi]; [LR l' l] relates a left loan label
    to a right one.  The left may hold one shared loan the right lacks
    ([Hstep], [Hbor]: the "skip" branch); it never holds two in a row, since
    [ol] has no directly nested shared loan.  [P] is the shape a match
    accepts. *)
Section ReadSim.
Variable ol or : state.
Variable VR : full_path -> val -> full_path -> val -> Prop.
Variable LR : loc -> loc -> Prop.
Variable P : val -> Prop.
Hypothesis Hwf : not_nested ol.
Hypothesis Hstep : forall pil vl pi vr seg ur,
  fp_applies pil ol vl -> fp_applies pi or vr -> VR pil vl pi vr -> dp_applies [seg] vr ur ->
  (exists ul, dp_applies [seg] vl ul /\ VR (push_backf seg pil) ul (push_backf seg pi) ur) \/
  (exists k vl', vl = VShrLoan k vl' /\ VR (push_backf PiUnloan pil) vl' pi vr).
Hypothesis Hbor : forall pil vl pi t bc q l u,
  fp_applies pil ol vl -> fp_applies pi or (VBorrow t bc) -> VR pil vl pi (VBorrow t bc) -> vp_applies q bc (BShared l u) ->
  (exists t' bc' l' u', vl = VBorrow t' bc' /\ vp_applies q bc' (BShared l' u') /\ LR l' l) \/
  (exists k vl', vl = VShrLoan k vl' /\ VR (push_backf PiUnloan pil) vl' pi (VBorrow t bc)).
Hypothesis Hloan : forall fp l v, fp_applies fp or (VShrLoan l v) -> forall l', LR l' l ->
  exists fpl u', fp_applies fpl ol (VShrLoan l' u') /\ VR fpl (VShrLoan l' u') fp (VShrLoan l v).

Lemma skip_step pil k vl' pi vr seg ur :
  fp_applies pil ol (VShrLoan k vl') -> fp_applies pi or vr -> VR (push_backf PiUnloan pil) vl' pi vr ->
  dp_applies [seg] vr ur ->
  exists ul, dp_applies [seg] vl' ul /\ VR (push_backf seg (push_backf PiUnloan pil)) ul (push_backf seg pi) ur.
Proof.
  intros Hfp Hr Hvr Hd.
  destruct (Hstep _ _ _ _ _ _ (fp_applies_push _ _ _ _ _ Hfp (DPUnloan _ _ _ _ (DPNil _))) Hr Hvr Hd)
    as [H | [k2 [vl'' [-> _]]]]; [exact H |].
  exfalso; exact (Hwf _ _ _ _ Hfp).
Qed.

Lemma skip_bor pil k vl' pi t bc q l u :
  fp_applies pil ol (VShrLoan k vl') -> fp_applies pi or (VBorrow t bc) -> VR (push_backf PiUnloan pil) vl' pi (VBorrow t bc) ->
  vp_applies q bc (BShared l u) ->
  exists t' bc' l' u', vl' = VBorrow t' bc' /\ vp_applies q bc' (BShared l' u') /\ LR l' l.
Proof.
  intros Hfp Hr Hvr He.
  destruct (Hbor _ _ _ _ _ _ _ _ (fp_applies_push _ _ _ _ _ Hfp (DPUnloan _ _ _ _ (DPNil _))) Hr Hvr He)
    as [H | [k2 [vl'' [-> _]]]]; [exact H |].
  exfalso; exact (Hwf _ _ _ _ Hfp).
Qed.

(** The left takes the same projection, after at most one skipped loan. *)
Ltac proj_case seg pil Hr Hl Hvr IH :=
  match type of Hr with fp_applies _ _ ?vr =>
    let Hd := fresh "Hd" in
    assert (Hd : exists ur, dp_applies [seg] vr ur)
      by (eexists; first [apply DPLeft | apply DPRight | apply DPPair0 | apply DPPair1]; apply DPNil);
    let ur := fresh "ur" in destruct Hd as [ur Hd];
    let Hd2 := fresh "Hd2" in pose proof Hd as Hd2; inversion Hd2; subst;
    match goal with Hn : dp_applies [] _ _ |- _ => inversion Hn; subst end; clear Hd2;
    destruct (Hstep _ _ _ _ _ _ Hl Hr Hvr Hd) as [[ul [Hul Hrel]] | [k0 [vl0 [-> Hvr0]]]];
    [ destruct (IH (push_backf seg pil) ul (fp_applies_push _ _ _ _ _ Hr Hd) (fp_applies_push _ _ _ _ _ Hl Hul) Hrel)
        as [pil' [vl' [Hpa [Hfp' Hu]]]];
      exists pil', vl'; split; [| split; [exact Hfp' | exact Hu]];
      inversion Hul; subst; match goal with Hn : dp_applies [] _ _ |- _ => inversion Hn; subst end;
      first [ apply PAProjSumLeft; exact Hpa | apply PAProjSumRight; exact Hpa
            | apply PAProjPairLeft; exact Hpa | apply PAProjPairRight; exact Hpa ]
    | destruct (skip_step _ _ _ _ _ _ _ Hl Hr Hvr0 Hd) as [ul [Hul Hrel]];
      destruct (IH (push_backf seg (push_backf PiUnloan pil)) ul (fp_applies_push _ _ _ _ _ Hr Hd)
                 (fp_applies_push _ _ _ _ _ (fp_applies_push _ _ _ _ _ Hl (DPUnloan _ _ _ _ (DPNil _))) Hul) Hrel)
        as [pil' [vl' [Hpa [Hfp' Hu]]]];
      exists pil', vl'; split; [| split; [exact Hfp' | exact Hu]];
      apply PASharedLoan; [discriminate |];
      inversion Hul; subst; match goal with Hn : dp_applies [] _ _ |- _ => inversion Hn; subst end;
      first [ apply PAProjSumLeft; exact Hpa | apply PAProjSumRight; exact Hpa
            | apply PAProjPairLeft; exact Hpa | apply PAProjPairRight; exact Hpa ] ]
  end.

Lemma read_sim_aux :
  forall pi vr pc pi', place_address_aux or pi vr pc MImm pi' ->
  forall pil vl, fp_applies pi or vr -> fp_applies pil ol vl -> VR pil vl pi vr ->
  exists pil' vl', place_address_aux ol pil vl pc MImm pil' /\ fp_applies pil' ol vl' /\
    forall u, fp_applies pi' or u -> VR pil' vl' pi' u.
Proof.
  intros pi vr pc pi' H; remember MImm as k eqn:Ek; remember or as o eqn:Eo; induction H; try subst k; try subst o;
    intros pil vl Hr Hl Hvr; try (specialize (IHplace_address_aux eq_refl Hstep Hbor Hloan eq_refl)).
  (* PABase *)
  1:{ exists pil, vl; split; [apply PABase | split; [exact Hl |]].
      intros u Hu; rewrite (fp_applies_det _ _ _ _ Hu Hr); exact Hvr. }
  1: proj_case (PiProj 0) pil Hr Hl Hvr IHplace_address_aux.
  1: proj_case (PiProj 1) pil Hr Hl Hvr IHplace_address_aux.
  1: proj_case (PiProj 0) pil Hr Hl Hvr IHplace_address_aux.
  1: proj_case (PiProj 1) pil Hr Hl Hvr IHplace_address_aux.
  (* PASharedLoan *)
  1:{ assert (Hd : dp_applies [PiUnloan] (VShrLoan l v) v) by (constructor; constructor).
      destruct (Hstep _ _ _ _ _ _ Hl Hr Hvr Hd) as [[ul [Hul Hrel]] | [k0 [vl0 [-> Hvr0]]]].
      + destruct (IHplace_address_aux (push_backf PiUnloan pil) ul
                    (fp_applies_push _ _ _ _ _ Hr Hd) (fp_applies_push _ _ _ _ _ Hl Hul) Hrel)
          as [pil' [vl' [Hpa [Hfp' Hu]]]].
        exists pil', vl'; split; [| split; [exact Hfp' | exact Hu]].
        inversion Hul; subst; match goal with Hn : dp_applies [] _ _ |- _ => inversion Hn; subst end.
        apply PASharedLoan; [exact H | exact Hpa].
      + destruct (skip_step _ _ _ _ _ _ _ Hl Hr Hvr0 Hd) as [ul [Hul Hrel]].
        destruct (IHplace_address_aux (push_backf PiUnloan (push_backf PiUnloan pil)) ul
                    (fp_applies_push _ _ _ _ _ Hr Hd)
                    (fp_applies_push _ _ _ _ _ (fp_applies_push _ _ _ _ _ Hl (DPUnloan _ _ _ _ (DPNil _))) Hul) Hrel)
          as [pil' [vl' [Hpa [Hfp' Hu]]]].
        exists pil', vl'; split; [| split; [exact Hfp' | exact Hu]].
        apply PASharedLoan; [exact H |].
        inversion Hul; subst; match goal with Hn : dp_applies [] _ _ |- _ => inversion Hn; subst end.
        apply PASharedLoan; [exact H | exact Hpa]. }
  (* PADerefMutBor *)
  1:{ assert (Hd : dp_applies [PiUnbor q] (VBorrow t bc) v) by (eapply DPUnbor; [exact H | constructor]).
      destruct (Hstep _ _ _ _ _ _ Hl Hr Hvr Hd) as [[ul [Hul Hrel]] | [k0 [vl0 [-> Hvr0]]]].
      + destruct (IHplace_address_aux (push_backf (PiUnbor q) pil) ul
                    (fp_applies_push _ _ _ _ _ Hr Hd) (fp_applies_push _ _ _ _ _ Hl Hul) Hrel)
          as [pil' [vl' [Hpa [Hfp' Hu]]]].
        exists pil', vl'; split; [| split; [exact Hfp' | exact Hu]].
        inversion Hul as [| | | | | | t' bc' q' l' a' ? ? He' Hn]; subst; inversion Hn; subst.
        apply (PADerefMutBor _ _ _ _ _ l' ul); [exact He' | discriminate | exact Hpa].
      + destruct (skip_step _ _ _ _ _ _ _ Hl Hr Hvr0 Hd) as [ul [Hul Hrel]].
        destruct (IHplace_address_aux (push_backf (PiUnbor q) (push_backf PiUnloan pil)) ul
                    (fp_applies_push _ _ _ _ _ Hr Hd)
                    (fp_applies_push _ _ _ _ _ (fp_applies_push _ _ _ _ _ Hl (DPUnloan _ _ _ _ (DPNil _))) Hul) Hrel)
          as [pil' [vl' [Hpa [Hfp' Hu]]]].
        exists pil', vl'; split; [| split; [exact Hfp' | exact Hu]].
        apply PASharedLoan; [discriminate |].
        inversion Hul as [| | | | | | t' bc' q' l' a' ? ? He' Hn]; subst; inversion Hn; subst.
        apply (PADerefMutBor _ _ _ _ _ l' ul); [exact He' | discriminate | exact Hpa]. }
  (* PADerefSharedBor: jump to the related loan *)
  destruct (Hbor _ _ _ _ _ _ _ _ Hl Hr Hvr H) as [(t' & bc' & l' & u' & -> & He' & HLR) | [k0 [vl0 [-> Hvr0]]]].
  + destruct (Hloan _ _ _ H0 _ HLR) as [fpl [u'' [Hfpl Hrel]]].
    destruct (IHplace_address_aux fpl (VShrLoan l' u'') H0 Hfpl Hrel) as [pil' [vl' [Hpa [Hfp' Hu]]]].
    exists pil', vl'; split; [| split; [exact Hfp' | exact Hu]].
    apply PADerefSharedBor with (pi' := fpl) (l := l') (u := u') (v := u''); [exact He' | exact Hfpl | exact Hpa].
  + destruct (skip_bor _ _ _ _ _ _ _ _ _ Hl Hr Hvr0 H) as (t' & bc' & l' & u' & -> & He' & HLR).
    destruct (Hloan _ _ _ H0 _ HLR) as [fpl [u'' [Hfpl Hrel]]].
    destruct (IHplace_address_aux fpl (VShrLoan l' u'') H0 Hfpl Hrel) as [pil' [vl' [Hpa [Hfp' Hu]]]].
    exists pil', vl'; split; [| split; [exact Hfp' | exact Hu]].
    apply PASharedLoan; [discriminate |].
    apply PADerefSharedBor with (pi' := fpl) (l := l') (u := u') (v := u''); [exact He' | exact Hfpl | exact Hpa].
Qed.

Hypothesis Hframes : forall x b, state_get x or = Some b ->
  exists bl, state_get x ol = Some bl /\ VR (Inframes 0 x, []) bl (Inframes 0 x, []) b.

Lemma read_sim p pi v :
  read_at or p MImm pi v -> exists pil vl, read_at ol p MImm pil vl /\ VR pil vl pi v.
Proof.
  intros [[bigv [Hg Hpa]] Hfp].
  destruct (Hframes _ _ Hg) as [bl [Hgl Hvr]].
  destruct (read_sim_aux _ _ _ _ Hpa (Inframes 0 (snd p), []) bl
              ltac:(exists bigv; split; [exact (eq_trans (eq_sym (state_get_va_root _ _)) Hg) | constructor])
              ltac:(exists bl; split; [exact (eq_trans (eq_sym (state_get_va_root _ _)) Hgl) | constructor]) Hvr)
    as [pil [vl [Hpal [Hfpl Hu]]]].
  exists pil, vl; split; [split; [exists bl; split; [exact Hgl | exact Hpal] | exact Hfpl] | exact (Hu v Hfp)].
Qed.

Hypothesis Hhead : forall pil vl pi u, fp_applies pil ol vl -> fp_applies pi or u -> VR pil vl pi u -> P u -> under_loan P vl.

Lemma shape_sim pil vl pi w :
  fp_applies pil ol vl -> fp_applies pi or w -> VR pil vl pi w -> under_loan P w -> under_loan P vl.
Proof.
  intros Hfp Hr Hvr [HP | [l [u [-> HP]]]]; [exact (Hhead _ _ _ _ Hfp Hr Hvr HP) |].
  assert (Hd : dp_applies [PiUnloan] (VShrLoan l u) u) by (constructor; constructor).
  destruct (Hstep _ _ _ _ _ _ Hfp Hr Hvr Hd) as [[ul [Hul Hrel]] | [k [vl' [-> Hvr']]]].
  - inversion Hul; subst; match goal with Hn : dp_applies [] _ _ |- _ => inversion Hn; subst end.
    destruct (Hhead _ _ _ _ (fp_applies_push _ _ _ _ _ Hfp (DPUnloan _ _ _ _ (DPNil _))) (fp_applies_push _ _ _ _ _ Hr Hd) Hrel HP)
      as [HQ | [k2 [y [-> _]]]]; [right; exists l0, ul; split; [reflexivity | exact HQ] |].
    exfalso; exact (Hwf _ _ _ _ Hfp).
  - destruct (skip_step _ _ _ _ _ _ _ Hfp Hr Hvr' Hd) as [ul [Hul _]].
    inversion Hul; subst; exfalso; exact (Hwf _ _ _ _ Hfp).
Qed.

Lemma match_read_sim p w :
  read or p MImm w -> under_loan P w -> exists wl, read ol p MImm wl /\ under_loan P wl.
Proof.
  intros [pi Hr] Hb.
  destruct (read_sim _ _ _ Hr) as [pil [vl [Hrl Hvr]]].
  exists vl; split; [exists pil; exact Hrl | exact (shape_sim pil vl pi w (proj2 Hrl) (proj2 Hr) Hvr Hb)].
Qed.

End ReadSim.

(** * Rules that only move values: the read is the same on both sides *)

Definition from (ol : state) (y : val) : Prop :=
  (exists x dq, In x (state_vals ol) /\ dp_applies dq x y) \/ no_shr_loans y.

Lemma from_self ol : sall (from ol) ol.
Proof. intros y Hy; left; exists y, []; split; [exact Hy | constructor]. Qed.

Lemma loan_from ol or :
  sall (from ol) or -> forall fp l u, fp_applies fp or (VShrLoan l u) -> exists fpl, fp_applies fpl ol (VShrLoan l u).
Proof.
  intros Hsub fp l u [y [Hy Hd]].
  destruct (Hsub y (state_get_va_in _ _ _ Hy)) as [[x [dq [Hx Hdx]]] | Hno].
  - destruct (state_vals_va _ _ Hx) as [va Hva].
    exists (va, dq ++ snd fp), x; split; [exact Hva | exact (dp_applies_app _ _ _ _ _ Hdx Hd)].
  - exfalso; apply Hno; exists (snd fp), l, u; exact Hd.
Qed.

Lemma match_read_eq ol or P p w :
  (forall vl u, same_head vl u -> P u -> P vl) ->
  not_nested ol ->
  (forall x, state_get x or = state_get x ol) ->
  sall (from ol) or ->
  read or p MImm w -> under_loan P w -> exists wl, read ol p MImm wl /\ under_loan P wl.
Proof.
  intros Hhd Hwf Hfr Hsub.
  refine (match_read_sim ol or (fun _ vl _ vr => vl = vr) eq P Hwf _ _ _ _ _ p w).
  - intros pil vl pi vr seg ur _ _ <- Hd; left; exists ur; split; [exact Hd | reflexivity].
  - intros pil vl pi t bc q l u _ _ -> He; left; exists t, bc, l, u; split; [reflexivity | split; [exact He | reflexivity]].
  - intros fp l u Hfp l' <-; destruct (loan_from _ _ Hsub _ _ _ Hfp) as [fpl Hfpl].
    exists fpl, u; split; [exact Hfpl | reflexivity].
  - intros x b Hg; exists b; split; [rewrite <- Hfr; exact Hg | reflexivity].
  - intros pil vl pi u _ _ <- HP; left; exact (Hhd _ _ (same_head_refl _) HP).
Qed.

Lemma to_abs_from v a :
  to_abs v a -> forall r e, In r a -> In e r -> (exists dq, dp_applies dq v e) \/ no_shr_loans e.
Proof.
  apply (to_abs_mut (fun v a _ => forall r e, In r a -> In e r -> (exists dq, dp_applies dq v e) \/ no_shr_loans e)
           (fun b a _ => forall r e, In r a -> In e r -> (exists l c dq, b = BMut l c /\ dp_applies dq c e) \/ no_shr_loans e)
           (fun bc a _ => forall r e, In r a -> In e r ->
              (exists q l c dq, vp_applies q bc (BMut l c) /\ dp_applies dq c e) \/ no_shr_loans e)).
  - intros ? ? r e [].
  - intros v0 v' t a0 [-> | ->] ? IH r e Hr He; destruct (IH r e Hr He) as [[dq Hd] | Hn]; [| right; exact Hn | | right; exact Hn];
      left; eexists (PiProj _ :: dq); constructor; exact Hd.
  - intros l t r e [<- | []] [<- | []]; left; exists []; constructor.
  - intros l c ? r e [<- | []] [<- | []]; left; exists []; constructor.
  - intros vl al vr ar ? IHl ? IHr r e Hr He; apply in_app_or in Hr as [Hr | Hr];
      [destruct (IHl r e Hr He) as [[dq Hd] | Hn] | destruct (IHr r e Hr He) as [[dq Hd] | Hn]];
      try (right; exact Hn); left; eexists (PiProj _ :: dq); constructor; exact Hd.
  - intros t bc a0 ? IH r e Hr He; destruct (IH r e Hr He) as [(q0 & l0 & c0 & dq & Hq & Hd) | Hn]; [| right; exact Hn].
    left; exists (PiUnbor q0 :: dq); exact (DPUnbor _ _ _ _ _ _ _ Hq Hd).
  - intros l t r e [<- | []] [<- | []]; right; apply shr_ref_no_shr_loans.
  - intros l c va ? ? ? IH r e [<- | []] [<- | He]; [right; apply ignored_ref_no_shr_loans |].
    apply in_concat in He as [r' [Hr' He]]; destruct (IH r' e Hr' He) as [[dq Hd] | Hn]; [| right; exact Hn].
    left; exists l, c, dq; split; [reflexivity | exact Hd].
  - intros ? r e [].
  - intros q b a0 ? IH r e Hr He; destruct (IH r e Hr He) as [(l & c & dq & -> & Hd) | Hn]; [| right; exact Hn].
    left; exists q, l, c, dq; split; [constructor | exact Hd].
  - intros b0 b1 a0 a1 ? IH0 ? IH1 r e Hr He; apply in_app_or in Hr as [Hr | Hr];
      [destruct (IH0 r e Hr He) as [(l & c & dq & -> & Hd) | Hn] | destruct (IH1 r e Hr He) as [(l & c & dq & -> & Hd) | Hn]];
      try (right; exact Hn); left; [exists VP0, l, c, dq | exists VP1, l, c, dq]; split; [constructor | exact Hd | constructor | exact Hd].
Qed.

(** * A write: the right state is the left one with [w] over [old] at [fp] *)

Lemma val_updates_child s dq v w v' seg ur :
  val_updates (s :: dq) v w v' -> dp_applies [seg] v' ur ->
  exists ul, dp_applies [seg] v ul /\ (seg = s /\ val_updates dq ul w ur \/ seg <> s /\ ul = ur).
Proof.
  intros Hu Hd; inversion Hu; subst; inversion Hd; subst;
    match goal with Hn : dp_applies [] _ _ |- _ => inversion Hn; subst end;
    try (eexists; split;
      [ first [apply DPLeft | apply DPRight | apply DPPair0 | apply DPPair1 | apply DPUnloan]; apply DPNil
      | first [ left; split; [reflexivity | assumption] | right; split; [discriminate | reflexivity] ] ]).
  match goal with He : vp_applies ?q' _ (BMut _ ur), Hb : borrow_updates ?q _ _ _ |- _ =>
    destruct (viewpoint_eq_dec q' q) as [-> | Hne] end.
  - match goal with He : vp_applies _ _ (BMut _ ur), Hb : borrow_updates _ _ _ _ |- _ =>
      pose proof (vp_applies_det _ _ _ _ He (borrow_updates_new _ _ _ _ Hb)) as E; injection E as <- <- end.
    eexists; split; [eapply DPUnbor; [eassumption | apply DPNil] | left; split; [reflexivity | assumption]].
  - match goal with He : vp_applies _ _ (BMut _ ur), Hb : borrow_updates _ _ _ _ |- _ =>
      pose proof (borrow_updates_back _ _ _ _ _ _ Hb Hne He) as He' end.
    exists ur; split; [eapply DPUnbor; [exact He' | apply DPNil] | right; split; [congruence | reflexivity]].
Qed.

Lemma state_write_get_same fp o r w :
  state_get_va (fst fp) o = Some r -> state_get_va (fst fp) (state_write fp o w) = Some (val_set (snd fp) r w).
Proof. destruct fp; apply state_map_get_same. Qed.

Section WriteSim.
Variable ol om : state.
Variable fp : full_path.
Variable old w : val.
Variable P : val -> Prop.
Hypothesis Hhd : forall vl u, same_head vl u -> P u -> P vl.
Hypothesis Whead : P w -> under_loan P old.
Hypothesis Hold : fp_applies fp ol old.
Hypothesis Hup : state_updates fp ol w om.

Definition VRw (vl vr : val) : Prop :=
  vl = vr \/ exists dq, val_updates dq vl w vr /\ dp_applies dq vl old.

Hypothesis Wstep : forall seg ur, dp_applies [seg] w ur -> dp_applies [seg] old ur \/ (exists k, old = VShrLoan k w).
Hypothesis Wbor : forall t bc q l u, w = VBorrow t bc -> vp_applies q bc (BShared l u) ->
  (exists bc', old = VBorrow t bc' /\ vp_applies q bc' (BShared l u)) \/ (exists k, old = VShrLoan k w).
Hypothesis Wnode : forall l x, w <> VShrLoan l x.
Hypothesis Wloan : forall dq l u, dp_applies dq w (VShrLoan l u) -> exists dq0, dp_applies dq0 old (VShrLoan l u).

Lemma VRw_step pil vl vr seg ur :
  fp_applies pil ol vl -> VRw vl vr -> dp_applies [seg] vr ur ->
  (exists ul, dp_applies [seg] vl ul /\ VRw ul ur) \/ (exists k vl', vl = VShrLoan k vl' /\ VRw vl' vr).
Proof.
  intros _ [-> | [dq [Hvu Hdo]]] Hd; [left; exists ur; split; [exact Hd | left; reflexivity] |].
  destruct dq as [| s dq].
  - inversion Hvu; subst; inversion Hdo; subst.
    destruct (Wstep _ _ Hd) as [Hul | [k Eold]].
    + left; exists ur; split; [exact Hul | left; reflexivity].
    + right; exists k, w; split; [exact Eold | left; reflexivity].
  - destruct (val_updates_child _ _ _ _ _ _ _ Hvu Hd) as [ul [Hul [[-> Hvu'] | [_ ->]]]].
    + left; exists ul; split; [exact Hul |]; right; exists dq; split; [exact Hvu' | exact (dp_applies_cons_step _ _ _ _ _ Hdo Hul)].
    + left; exists ur; split; [exact Hul | left; reflexivity].
Qed.

Lemma VRw_bor pil vl t bc q l u :
  fp_applies pil ol vl -> VRw vl (VBorrow t bc) -> vp_applies q bc (BShared l u) ->
  (exists t' bc' l' u', vl = VBorrow t' bc' /\ vp_applies q bc' (BShared l' u') /\ l' = l) \/
  (exists k vl', vl = VShrLoan k vl' /\ VRw vl' (VBorrow t bc)).
Proof.
  intros _ [-> | [dq [Hvu Hdo]]] He; [left; exists t, bc, l, u; split; [reflexivity | split; [exact He | reflexivity]] |].
  destruct dq as [| s dq].
  - inversion Hvu; subst; inversion Hdo; subst.
    match goal with Ew : w = VBorrow _ _ |- _ =>
      destruct (Wbor _ _ _ _ _ Ew He) as [[bc' [Eold He']] | [k Eold]];
      [ left; exists t, bc', l, u; split; [exact Eold | split; [exact He' | reflexivity]]
      | right; exists k, w; split; [exact Eold | left; exact Ew] ] end.
  - inversion Hvu; subst.
    match goal with Hm : vp_applies ?q0 _ (BMut _ _), Hb : borrow_updates ?q0 _ _ _ |- _ =>
      destruct (viewpoint_eq_dec q q0) as [-> | Hne];
      [pose proof (vp_applies_det _ _ _ _ He (borrow_updates_new _ _ _ _ Hb)) as E; discriminate E |];
      left; eexists _, _, l, u; split; [reflexivity | split; [exact (borrow_updates_back _ _ _ _ _ _ Hb Hne He) | reflexivity]] end.
Qed.

Lemma VRw_head pil vl u : fp_applies pil ol vl -> VRw vl u -> P u -> under_loan P vl.
Proof.
  intros _ [-> | [dq [Hvu Hdo]]] HP; [left; exact (Hhd _ _ (same_head_refl _) HP) |].
  destruct dq as [| s dq].
  - inversion Hvu; subst; inversion Hdo; subst; exact (Whead HP).
  - left; exact (Hhd _ _ (val_updates_head _ _ _ _ _ Hvu) HP).
Qed.

Lemma VRw_loan_om fp0 l u :
  fp_applies fp0 om (VShrLoan l u) -> exists fpl u', fp_applies fpl ol (VShrLoan l u') /\ VRw (VShrLoan l u') (VShrLoan l u).
Proof.
  intros [bigv' [Hg' Hd0]].
  pose proof Hup as Hw; apply state_updates_write in Hw as [[old' [Hold' Hty]] Eom].
  rewrite (fp_applies_det _ _ _ _ Hold' Hold) in Hty; clear old' Hold'.
  destruct Hold as [r [Hg Hd]]; destruct fp0 as [va d0]; simpl in Hg', Hd0.
  destruct (val_addr_eq_dec va (fst fp)) as [-> | Hne].
  2:{ rewrite Eom in Hg'; unfold state_write in Hg'; rewrite (state_map_get_other _ _ _ _ Hne) in Hg'.
      exists (va, d0), u; split; [exists bigv'; split; assumption | left; reflexivity]. }
  rewrite Eom, (state_write_get_same _ _ _ _ Hg) in Hg'; injection Hg' as <-.
  destruct (dp_cases (snd fp) d0) as [[s ->] | [(seg & s & E) | Hdis]].
  - destruct (Wloan _ _ _ (val_map_below _ _ _ _ _ _ Hd Hd0)) as [dq0 Hdq0].
    exists (fst fp, snd fp ++ dq0), u; split; [exists r; split; [exact Hg | exact (dp_applies_app _ _ _ _ _ Hd Hdq0)] | left; reflexivity].
  - rewrite E in Hd; destruct (dp_applies_split _ _ _ _ Hd) as (y0 & Hy0 & Hs).
    unfold val_set in Hd0; rewrite E, val_map_app in Hd0.
    pose proof (dp_applies_det _ _ _ _ Hd0 (val_map_applies _ _ _ _ Hy0)) as Ey.
    inversion Hs; subst; simpl in Ey; try discriminate.
    injection Ey as <- ->.
    exists (fst fp, d0), v0; split; [exists r; split; [exact Hg | exact Hy0] |].
    right; exists (PiUnloan :: s); split; [| constructor; assumption].
    apply val_updates_set; split; [exists old; split; [constructor; assumption | exact Hty] | reflexivity].
  - pose proof (val_map_disjoint_applies _ _ (fun _ => old) _ _ Hdis Hd0) as H.
    unfold val_set in H; rewrite val_map_comp in H.
    change (val_map (snd fp) (fun x => old) r) with (val_set (snd fp) r old) in H; rewrite (val_set_self _ _ _ Hd) in H.
    exists (fst fp, d0), u; split; [exists r; split; [exact Hg | exact H] | left; reflexivity].
Qed.

End WriteSim.

Lemma match_read_write ol om or fp old w N P p w0 :
  (forall vl u, same_head vl u -> P u -> P vl) ->
  not_nested ol ->
  fp_applies fp ol old -> state_updates fp ol w om ->
  (forall seg ur, dp_applies [seg] w ur -> dp_applies [seg] old ur \/ (exists k, old = VShrLoan k w)) ->
  (forall t bc q l u, w = VBorrow t bc -> vp_applies q bc (BShared l u) ->
     (exists bc', old = VBorrow t bc' /\ vp_applies q bc' (BShared l u)) \/ (exists k, old = VShrLoan k w)) ->
  (P w -> under_loan P old) ->
  (forall l x, w <> VShrLoan l x) ->
  (forall dq l u, dp_applies dq w (VShrLoan l u) -> exists dq0, dp_applies dq0 old (VShrLoan l u)) ->
  (forall y, In y (state_vals or) -> In y (state_vals om) \/ In y N) ->
  (forall y, In y N -> forall dq l u, dp_applies dq y (VShrLoan l u) -> exists fpl, fp_applies fpl ol (VShrLoan l u)) ->
  (forall x, state_get x or = state_get x om) ->
  read or p MImm w0 -> under_loan P w0 -> exists wl, read ol p MImm wl /\ under_loan P wl.
Proof.
  intros Hhd Hwf Hold Hup Wstep Wbor Whead Wnode Wloan Hvals HN Hfr.
  refine (match_read_sim ol or (fun _ vl _ vr => VRw old w vl vr) eq P Hwf _ _ _ _ _ p w0).
  - intros pil vl pi vr seg ur Hpil _ Hvr Hd; eapply VRw_step; eassumption.
  - intros pil vl pi t bc q l u Hpil _ Hvr He; eapply VRw_bor; eassumption.
  - intros fp0 l u [y [Hy Hd]] l' ->.
    destruct (Hvals y (state_get_va_in _ _ _ Hy)) as [Hy' | Hy'].
    + destruct (state_vals_va _ _ Hy') as [va Hva].
      exact (VRw_loan_om _ _ _ _ _ Hold Hup Wloan (va, snd fp0) l u (ex_intro _ y (conj Hva Hd))).
    + destruct (HN y Hy' _ _ _ Hd) as [fpl Hfpl]; exists fpl, u; split; [exact Hfpl | left; reflexivity].
  - intros x b Hg; rewrite Hfr in Hg; rewrite state_get_va_root in Hg |- *.
    pose proof Hup as Hw; apply state_updates_write in Hw as [[old' [Hold' Hty]] Eom].
    rewrite (fp_applies_det _ _ _ _ Hold' Hold) in Hty; clear old' Hold'.
    destruct Hold as [r [Hgr Hd]].
    destruct (val_addr_eq_dec (Inframes 0 x) (fst fp)) as [E | E].
    + rewrite E, Eom, (state_write_get_same _ _ _ _ Hgr) in Hg; injection Hg as <-.
      exists r; split; [rewrite E; exact Hgr | right; exists (snd fp); split; [| exact Hd]].
      apply val_updates_set; split; [exists old; split; assumption | reflexivity].
    + rewrite Eom in Hg; unfold state_write in Hg; rewrite (state_map_get_other _ _ _ _ E) in Hg.
      exists b; split; [exact Hg | left; reflexivity].
  - intros pil vl pi u Hpil _ Hvr HP; eapply VRw_head; eassumption.
Qed.

(** * Relabelling *)

Lemma match_read_relabel ol l0 l1 P p w :
  (forall vl u, same_head vl u -> P u -> P vl) ->
  read (relabel_state l0 l1 ol) p MImm w -> under_loan P w ->
  exists wl, read ol p MImm wl /\ under_loan P wl.
Proof.
  intros Hhd Hr Hb.
  pose proof (read_relabel l0 l1 _ _ _ _ Hr) as Hr'; rewrite relabel_state_invol in Hr'.
  exists (relabel_val l0 l1 w); split; [exact Hr' |].
  destruct Hb as [HP | [l [u [-> HP]]]]; [left | right; simpl; eexists _, _; split; [reflexivity |]];
    exact (Hhd _ _ (relabel_head _ _ _) HP).
Qed.

(** * Retargeting shared entries to a fresh abstraction *)

Section Reborrow.
Variable l0 l1 : loc.
Variable t : ty.

(** Equal up to retargeting shared entries of [l0] to [l1]. *)
Inductive RB : val -> val -> Prop :=
| RB_refl : forall x, RB x x
| RB_pair : forall a a' b b', RB a a' -> RB b b' -> RB (VPair a b) (VPair a' b')
| RB_left : forall a a' t', RB a a' -> RB (VLeft a t') (VLeft a' t')
| RB_right : forall a a' t', RB a a' -> RB (VRight t' a) (VRight t' a')
| RB_loan : forall k a a', RB a a' -> RB (VShrLoan k a) (VShrLoan k a')
| RB_single : forall t' q b b', ERB b b' -> RB (VBorrow t' (SingleBorrow q b)) (VBorrow t' (SingleBorrow q b'))
| RB_double : forall t' b0 b0' b1 b1', ERB b0 b0' -> ERB b1 b1' ->
    RB (VBorrow t' (DoubleBorrow b0 b1)) (VBorrow t' (DoubleBorrow b0' b1'))
with ERB : borrow_entry -> borrow_entry -> Prop :=
| ERB_refl : forall b, ERB b b
| ERB_shr : ERB (BShared l0 t) (BShared l1 t)
| ERB_mut : forall k a a', RB a a' -> ERB (BMut k a) (BMut k a').

Lemma ERB_mode b b' : ERB b b' -> entry_mode b' = entry_mode b.
Proof. destruct 1; reflexivity. Qed.

Lemma RB_ty x y : RB x y -> ty_of x = ty_of y.
Proof.
  induction 1; simpl; try congruence.
  - rewrite (ERB_mode _ _ H); reflexivity.
  - rewrite (ERB_mode _ _ H), (ERB_mode _ _ H0); reflexivity.
Qed.

Lemma RB_head x y : RB x y -> same_head x y.
Proof. intro H; split; [exact (RB_ty _ _ H) | destruct H; try exact I; destruct x; exact I]. Qed.

Lemma ERB_mut_inv b k a' : ERB b (BMut k a') -> exists a, b = BMut k a /\ RB a a'.
Proof.
  intro H; inversion H; subst; [exists a'; split; [reflexivity | constructor] | exists a; split; [reflexivity | assumption]].
Qed.

Lemma ERB_shr_inv b : l0 <> l1 -> ERB b (BShared l0 t) -> b = BShared l0 t.
Proof. intros Hne H; inversion H; subst; [reflexivity | exfalso; apply Hne; congruence]. Qed.

Lemma RB_sub x y dq u : RB x y -> dp_applies dq y u -> exists u', dp_applies dq x u' /\ RB u' u.
Proof.
  intros H Hd; revert x H.
  induction Hd as [v | v0 v1 v dp Hv IH | v0 v1 v dp Hv IH | v0 v tt dp Hv IH | v0 v tt dp Hv IH | v0 v l dp Hv IH
                  | tb bc q l v0 v dp He Hv IH]; intros x H.
  1: exists x; split; [constructor | exact H].
  1-5: inversion H; subst;
    [ destruct (IH _ (RB_refl _)) as [u' [Hu' Hr]]; exists u'; split; [constructor; exact Hu' | exact Hr]
    | match goal with Hc : RB _ ?c, IH' : forall x, RB x ?c -> _ |- _ =>
        destruct (IH' _ Hc) as [u' [Hu' Hr]]; exists u'; split; [constructor; exact Hu' | exact Hr] end ].
  inversion H; subst.
  - destruct (IH _ (RB_refl _)) as [u' [Hu' Hr]]; exists u'; split; [exact (DPUnbor _ _ _ _ _ _ _ He Hu') | exact Hr].
  - inversion He; subst.
    match goal with HE : ERB _ (BMut _ _) |- _ => destruct (ERB_mut_inv _ _ _ HE) as [a [-> Ha]] end.
    destruct (IH _ Ha) as [u' [Hu' Hr]]; exists u'; split; [eapply DPUnbor; [constructor | exact Hu'] | exact Hr].
  - inversion He; subst;
      match goal with HE : ERB _ (BMut _ _) |- _ => destruct (ERB_mut_inv _ _ _ HE) as [a [-> Ha]] end;
      destruct (IH _ Ha) as [u' [Hu' Hr]]; exists u'; (split; [| exact Hr]);
      [exact (DPUnbor _ _ _ _ _ _ _ (EntryDouble0 _ _) Hu') | exact (DPUnbor _ _ _ _ _ _ _ (EntryDouble1 _ _) Hu')].
Qed.

Lemma RB_write dp y y1 y2 tb bc bc' q :
  l0 <> l1 -> RB y y1 ->
  dp_applies dp y1 (VBorrow tb bc) -> vp_applies q bc (BShared l0 t) -> borrow_updates q bc (BShared l1 t) bc' ->
  val_updates dp y1 (VBorrow tb bc') y2 -> RB y y2.
Proof.
  intros Hne HR Hd Hq Hb Hu; revert y HR Hd; remember (VBorrow tb bc') as wb eqn:Ewb.
  induction Hu as [v w Hty | v w v' t' pi Hu IH | v w v' t' pi Hu IH | v0 v1 w v0' pi Hu IH | v0 v1 w v0' pi Hu IH
                  | v w v' l pi Hu IH | tb0 bc0 bc_new q0 pi l v_old w v_new He Hu IH Hb0]; intros y HR Hd; subst.
  1:{ inversion Hd; subst; inversion Hb; subst; inversion Hq; subst; inversion HR; subst.
      all: try (match goal with HE : ERB _ (BShared l0 t) |- _ => rewrite (ERB_shr_inv _ Hne HE) end).
      all: constructor; first [apply ERB_shr | apply ERB_refl | assumption]. }
  all: inversion Hd as [| | | | | | ? ? ? ? ? ? ? He' Hd']; subst.
  1-5: inversion HR; subst;
    [ constructor; try (apply IH; [reflexivity | constructor | assumption]); constructor
    | constructor; try (apply IH; [reflexivity | assumption | assumption]); assumption ].
  pose proof (vp_applies_det _ _ _ _ He He') as E; injection E as <- <-.
  inversion HR; subst.
  - inversion Hb0; subst; inversion He; subst;
      [apply RB_single | apply RB_double; [| apply ERB_refl] | apply RB_double; [apply ERB_refl |]];
      apply ERB_mut; (apply IH; [reflexivity | constructor | exact Hd']).
  - inversion Hb0; subst; inversion He; subst.
    match goal with HE : ERB _ (BMut _ _) |- _ => destruct (ERB_mut_inv _ _ _ HE) as [a [-> Ha]] end.
    apply RB_single; apply ERB_mut; apply IH; [reflexivity | exact Ha | exact Hd'].
  - inversion Hb0; subst; inversion He; subst;
      match goal with HE : ERB _ (BMut _ _) |- _ => destruct (ERB_mut_inv _ _ _ HE) as [a [-> Ha]] end;
      [apply RB_double; [| assumption] | apply RB_double; [assumption |]];
      apply ERB_mut; (apply IH; [reflexivity | exact Ha | exact Hd']).
Qed.

Lemma rea_RB feas n o o' :
  l0 <> l1 ->
  replace_entries_at feas (repeat (BShared l0 t) n) (repeat (BShared l1 t) n) o o' ->
  forall va y', state_get_va va o' = Some y' -> exists y, state_get_va va o = Some y /\ RB y y'.
Proof.
  intros Hne H; remember (repeat (BShared l0 t) n) as olds eqn:Eo; remember (repeat (BShared l1 t) n) as news eqn:En.
  revert n Eo En; induction H as [o | feas bs bs' fea b b' o o1 o2 Hr IH Hfa Hup]; intros n Eo En.
  - intros va y' Hy; exists y'; split; [exact Hy | constructor].
  - destruct n as [| n]; [discriminate Eo |]; simpl in Eo, En; injection Eo as -> Eo; injection En as -> En.
    specialize (IH n Eo En); intros va y' Hy.
    destruct Hup as (big & big' & Hbig & (tb & bc & bc' & Hd & Hb & Hv) & Hset).
    destruct Hfa as (big0 & Hbig0 & (tb0 & bc0 & Hd0 & Hq)); rewrite Hbig in Hbig0; injection Hbig0 as <-.
    pose proof (dp_applies_det _ _ _ _ Hd Hd0) as E; injection E as <- <-.
    destruct (val_addr_eq_dec va (fst fea)) as [-> | Hne'].
    + rewrite (state_get_va_after_set _ _ _ _ Hset) in Hy; injection Hy as <-.
      destruct (IH _ _ Hbig) as [y [Hy0 HR]]; exists y; split; [exact Hy0 | exact (RB_write _ _ _ _ _ _ _ _ Hne HR Hd Hq Hb Hv)].
    + rewrite (state_set_va_other _ _ _ _ _ Hset Hne') in Hy; exact (IH _ _ Hy).
Qed.

Lemma ERB_mut_fwd k a b' : ERB (BMut k a) b' -> exists a', b' = BMut k a' /\ RB a a'.
Proof. intro H; inversion H; subst; [exists a; split; [reflexivity | constructor] | eexists; split; [reflexivity | eassumption]]. Qed.

Lemma RB_sub_inv x y dq u : RB x y -> dp_applies dq x u -> exists u', dp_applies dq y u' /\ RB u u'.
Proof.
  intros H Hd; revert y H.
  induction Hd as [v | v0 v1 v dp Hv IH | v0 v1 v dp Hv IH | v0 v tt dp Hv IH | v0 v tt dp Hv IH | v0 v l dp Hv IH
                  | tb bc q l v0 v dp He Hv IH]; intros y H.
  1: exists y; split; [constructor | exact H].
  1-5: inversion H; subst;
    [ destruct (IH _ (RB_refl _)) as [u' [Hu' Hr]]; exists u'; split; [constructor; exact Hu' | exact Hr]
    | match goal with IH' : forall y, RB ?a y -> _, Hc : RB ?a ?c |- _ =>
        destruct (IH' _ Hc) as [u' [Hu' Hr]]; exists u'; split; [constructor; exact Hu' | exact Hr] end ].
  inversion H; subst.
  - destruct (IH _ (RB_refl _)) as [u' [Hu' Hr]]; exists u'; split; [exact (DPUnbor _ _ _ _ _ _ _ He Hu') | exact Hr].
  - inversion He; subst.
    match goal with HE : ERB (BMut _ _) _ |- _ => destruct (ERB_mut_fwd _ _ _ HE) as [a' [-> Ha]] end.
    destruct (IH _ Ha) as [u' [Hu' Hr]]; exists u'; split; [eapply DPUnbor; [constructor | exact Hu'] | exact Hr].
  - inversion He; subst;
      match goal with HE : ERB (BMut _ _) _ |- _ => destruct (ERB_mut_fwd _ _ _ HE) as [a' [-> Ha]] end;
      destruct (IH _ Ha) as [u' [Hu' Hr]]; exists u'; (split; [| exact Hr]);
      [exact (DPUnbor _ _ _ _ _ _ _ (EntryDouble0 _ _) Hu') | exact (DPUnbor _ _ _ _ _ _ _ (EntryDouble1 _ _) Hu')].
Qed.

Lemma RB_dead_fwd tb bc y q k : RB (VBorrow tb bc) y -> vp_applies q bc (BDead k) ->
  exists bc', y = VBorrow tb bc' /\ vp_applies q bc' (BDead k).
Proof.
  intros H He; inversion H; subst; [exists bc; split; [reflexivity | exact He] |..];
    inversion He; subst; match goal with HE : ERB (BDead _) _ |- _ => inversion HE; subst end; eexists; (split; [reflexivity | constructor]).
Qed.

Lemma RB_dead x tb bc q k : RB x (VBorrow tb bc) -> vp_applies q bc (BDead k) ->
  exists bc', x = VBorrow tb bc' /\ vp_applies q bc' (BDead k).
Proof.
  intros H He; inversion H; subst; [exists bc; split; [reflexivity | exact He] |..];
    inversion He; subst; match goal with HE : ERB _ (BDead _) |- _ => inversion HE; subst end; eexists; (split; [reflexivity | constructor]).
Qed.

Lemma RB_clean x y : RB x y -> no_bottoms y -> no_mut_loans y -> no_bottoms x /\ no_mut_loans x.
Proof.
  intros H Hb Hm; split.
  - apply no_bottoms_clean; apply no_bottoms_clean in Hb.
    intros dq u Hu Bu; destruct (RB_sub_inv _ _ _ _ H Hu) as (u' & Hu' & HR); apply (Hb dq u' Hu').
    destruct Bu as [(tb & ->) | (tb & bc & -> & (q & k & Hd))].
    + inversion HR; subst; left; eexists; reflexivity.
    + destruct (RB_dead_fwd _ _ _ _ _ HR Hd) as (bc' & -> & Hd'); right; exists tb, bc'; split; [reflexivity | exists q, k; exact Hd'].
  - apply no_mut_loans_nob; apply no_mut_loans_nob in Hm.
    intros dq u Hu (k & tk & ->); destruct (RB_sub_inv _ _ _ _ H Hu) as (u' & Hu' & HR); inversion HR; subst.
    exact (Hm dq _ Hu' (ex_intro _ k (ex_intro _ tk eq_refl))).
Qed.

Lemma RB_notloan x y : RB x y -> (forall k w, y <> VShrLoan k w) -> forall k w, x <> VShrLoan k w.
Proof. intros H Hy k w ->; inversion H; subst; eapply Hy; reflexivity. Qed.

End Reborrow.

Lemma loan_no_mut_loans o fp l v : loans_wf o -> fp_applies fp o (VShrLoan l v) -> no_mut_loans v.
Proof. intros [Hm _] [b [Hg Hd]]; exact (Hm _ _ _ _ (state_get_va_in _ _ _ Hg) Hd). Qed.

Lemma vals_push_anon h o x : In x (state_vals (push_anon h o)) -> In x (state_vals o) \/ x = h.
Proof.
  unfold state_vals; simpl; intro Hx; apply in_app_or in Hx as [Hx | [<- | Hx]];
    [left; apply in_or_app; left; exact Hx | right; reflexivity | left; apply in_or_app; right; exact Hx].
Qed.

(** A loan of the right state outside the new abstraction: the same loan,
    up to retargeted entries inside it, sits at the same address on the left. *)
Ltac reborrow_loan_case HRB Hy' Hd HLR Hfresh va dq :=
  destruct (HRB _ _ Hy') as [y [Hy HRy]];
  destruct (RB_sub _ _ _ _ _ _ _ HRy Hd) as [u'' [Hu'' HRu]];
  inversion HRu; subst;
  destruct HLR as [[Hl ->] | [-> ->]];
  try (exfalso; apply Hfresh; refine (SCL _ (va, dq) _ _ (ex_intro _ y (conj Hy Hu'')) (IsShrLoan _ _)));
  (exists (va, dq); eexists; split; [exists y; split; [exact Hy | exact Hu''] | left; first [apply RB_refl | apply RB_loan; assumption]]).

(** Inside the new abstraction the right reads [strip_outer_loans] of what the left
    reads under the loan [l0]; [loans_wf] keeps mutable loans out of there,
    so [strip_outer_loans] changes no head the match looks at. *)
Lemma match_read_reborrow l0 l1 o o' n v P p w :
  (forall u, P u -> shape_ok u) ->
  (forall vl u, same_head vl u -> P u -> P vl) ->
  loans_wf o ->
  ~ state_contains_loc l1 o ->
  state_contains (VShrLoan l0 v) o -> no_borrows v ->
  replace_entries (repeat (BShared l0 (ty_of v)) n) (repeat (BShared l1 (ty_of v)) n) o o' ->
  read (push_abs [VBorrow (ty_of v) (SingleBorrow VPEpsilon (BShared l0 (ty_of v))); VShrLoan l1 (strip_outer_loans v)] o') p MImm w ->
  under_loan P w ->
  exists wl, read o p MImm wl /\ under_loan P wl.
Proof.
  intros HPs Hhd Hwf Hfresh Hc Hnbv [feas Hrv] Hr Hb.
  pose proof (loans_wf_not_nested _ Hwf) as Hn.
  set (t := ty_of v) in *.
  assert (Hne : l0 <> l1).
  1:{ intros <-; apply Hfresh; destruct Hc as [fp0 Hfp0]; exact (SCL _ _ _ _ Hfp0 (IsShrLoan _ _)). }
  pose proof (rea_RB l0 l1 t _ _ _ _ Hne Hrv) as HRB.
  set (VR := fun vl vr => RB l0 l1 t vl vr \/ (vr = strip_outer_loans vl /\ no_mut_loans vl /\ no_borrows vl)
    \/ (exists x, vl = VShrLoan l0 x /\ vr = VShrLoan l1 (strip_outer_loans x) /\ no_mut_loans x /\ no_borrows x)).
  set (LR := fun l' l => (l <> l1 /\ l' = l) \/ (l = l1 /\ l' = l0)).
  refine (match_read_sim o _ (fun _ vl _ vr => VR vl vr) LR P Hn _ _ _ _ _ p w Hr Hb).
  (* Hstep *)
  - intros pil vl pi vr seg ur Hpil _ [HR | [[-> [Hnm Hnbr]] | [x [-> [-> [Hnm Hnbr]]]]]] Hd.
    + destruct (RB_sub _ _ _ _ _ _ _ HR Hd) as [ul [Hul Hr']]; left; exists ul; split; [exact Hul | left; exact Hr'].
    + destruct vl as [| a b | a t0 | t0 a | t0 | k t0 | k x | t0 bc | t0 | t0]; simpl in Hd.
      1,5,9,10: inversion Hd.
      1: inversion Hd; subst; match goal with Hn0 : dp_applies [] _ _ |- _ => inversion Hn0; subst end;
         [left; exists a; split; [apply DPPair0; apply DPNil |]; right; left; split;
            [reflexivity | split; [exact (no_mut_loans_sub _ _ _ (DPPair0 _ _ _ _ (DPNil _)) Hnm) | exact (no_borrows_dp _ _ _ (DPPair0 _ _ _ _ (DPNil _)) Hnbr)]]
         | left; exists b; split; [apply DPPair1; apply DPNil |]; right; left; split;
            [reflexivity | split; [exact (no_mut_loans_sub _ _ _ (DPPair1 _ _ _ _ (DPNil _)) Hnm) | exact (no_borrows_dp _ _ _ (DPPair1 _ _ _ _ (DPNil _)) Hnbr)]]].
      1: inversion Hd; subst; match goal with Hn0 : dp_applies [] _ _ |- _ => inversion Hn0; subst end;
         left; exists a; split; [apply DPLeft; apply DPNil |]; right; left; split;
           [reflexivity | split; [exact (no_mut_loans_sub _ _ _ (DPLeft _ _ _ _ (DPNil _)) Hnm) | exact (no_borrows_dp _ _ _ (DPLeft _ _ _ _ (DPNil _)) Hnbr)]].
      1: inversion Hd; subst; match goal with Hn0 : dp_applies [] _ _ |- _ => inversion Hn0; subst end;
         left; exists a; split; [apply DPRight; apply DPNil |]; right; left; split;
           [reflexivity | split; [exact (no_mut_loans_sub _ _ _ (DPRight _ _ _ _ (DPNil _)) Hnm) | exact (no_borrows_dp _ _ _ (DPRight _ _ _ _ (DPNil _)) Hnbr)]].
      1: exfalso; apply Hnm; exists [], k, t0; constructor.
      1: right; exists k, x; split; [reflexivity |]; right; left; split;
        [reflexivity | split; [exact (no_mut_loans_sub _ _ _ (DPUnloan _ _ _ _ (DPNil _)) Hnm) | exact (no_borrows_dp _ _ _ (DPUnloan _ _ _ _ (DPNil _)) Hnbr)]].
      inversion Hd; subst; exfalso; apply (proj1 Hnbr); do 3 eexists; split; [apply DPNil | econstructor; eassumption].
    + inversion Hd; subst; match goal with Hn0 : dp_applies [] _ _ |- _ => inversion Hn0; subst end.
      left; exists x; split; [apply DPUnloan; apply DPNil | right; left; split; [reflexivity | split; [exact Hnm | exact Hnbr]]].
  (* Hbor *)
  - intros pil vl pi tb bc q l u Hpil _ [HR | [[E [_ Hnbr']] | [x [-> [E _]]]]] He.
    + assert (Hl1 : forall bc0 q0 u0, vl = VBorrow tb bc0 -> vp_applies q0 bc0 (BShared l u0) -> l <> l1)
        by (intros bc0 q0 u0 -> He0 ->; apply Hfresh; exact (SCL _ _ _ _ Hpil (IsShrEntry _ _ (HasShrEntry _ _ _ _ _ He0)))).
      inversion HR; subst.
      * left; exists tb, bc, l, u; split; [reflexivity | split; [exact He |]]; left; split; [exact (Hl1 _ _ _ eq_refl He) | reflexivity].
      * inversion He; subst; match goal with HE : ERB _ _ _ _ (BShared _ _) |- _ => inversion HE; subst end.
        -- left; eexists _, _, l, u; split; [reflexivity | split; [constructor |]]; left; split; [| reflexivity].
           eapply Hl1; [reflexivity | constructor].
        -- left; eexists _, _, l0, t; split; [reflexivity | split; [constructor |]]; right; split; reflexivity.
      * inversion He; subst; match goal with HE : ERB _ _ _ _ (BShared l _) |- _ => inversion HE; subst end.
        all: try (left; eexists _, _, l, u; split; [reflexivity | split; [constructor |]]; left; split; [| reflexivity];
                  eapply Hl1; [reflexivity | constructor]).
        all: left; eexists _, _, l0, t; split; [reflexivity | split; [constructor |]]; right; split; reflexivity.
    + exfalso; pose proof (strip_outer_loans_not_borrow vl tb bc Hnbr' (eq_sym E)) as Hd.
      destruct bc; inversion He; subst; simpl in Hd; try discriminate; apply Bool.andb_true_iff in Hd as [Hd0 Hd1]; discriminate.
    + discriminate E.
  (* Hloan *)
  - intros [va dq] l u Hfp l' HLR.
    destruct va as [m x | i | [| r] i].
    + destruct Hfp as [y' [Hy' Hd]]; change (state_get_va (Inframes m x) o' = Some y') in Hy'.
      reborrow_loan_case HRB Hy' Hd HLR Hfresh (Inframes m x) dq.
    + destruct Hfp as [y' [Hy' Hd]]; change (state_get_va (Anon i) o' = Some y') in Hy'.
      reborrow_loan_case HRB Hy' Hd HLR Hfresh (Anon i) dq.
    + destruct Hfp as [y' [Hy' Hd]]; simpl in Hy'.
      destruct i as [| [| i]]; simpl in Hy'; [| | destruct i; discriminate Hy']; injection Hy' as <-.
      * exfalso; inversion Hd; subst; match goal with H : vp_applies _ _ _ |- _ => inversion H end.
      * inversion Hd; subst.
        -- destruct HLR as [[Hl _] | [_ ->]]; [exfalso; exact (Hl eq_refl) |].
           destruct Hc as [fp0 Hfp0]; exists fp0, v; split; [exact Hfp0 |].
           right; right; exists v; split; [reflexivity | split; [reflexivity | split; [exact (loan_no_mut_loans _ _ _ _ Hwf Hfp0) | exact Hnbv]]].
        -- exfalso; destruct Hc as [fp0 Hfp0]; eapply (strip_outer_loans_no_locs v (loan_no_mut_loans _ _ _ _ Hwf Hfp0) Hnbv); eapply VCL; [eassumption | apply IsShrLoan].
    + destruct Hfp as [y' [Hy' Hd]]; change (state_get_va (InAbs r i) o' = Some y') in Hy'.
      reborrow_loan_case HRB Hy' Hd HLR Hfresh (InAbs r i) dq.
  (* Hframes *)
  - intros x b Hg; rewrite state_get_va_root in Hg |- *.
    destruct (HRB (Inframes 0 x) b Hg) as [bl [Hbl HRb]]; exists bl; split; [exact Hbl | left; exact HRb].
  (* Hhead *)
  - intros pil vl pi u Hpil _ [HR | [[-> [Hnm _]] | [x [-> [-> _]]]]] HP.
    + left; exact (Hhd _ _ (RB_head _ _ _ _ _ HR) HP).
    + assert (Hsh : forall x, match x with VMutLoan _ _ | VShrLoan _ _ | VBorrow _ _ => False | _ => True end ->
                    same_head x (strip_outer_loans x))
        by (intros x Hx; split; [symmetry; apply ty_of_strip_outer_loans | destruct x; simpl in Hx |- *; try exact I; contradiction]).
      destruct vl as [| a b | a t0 | t0 a | t0 | k t0 | k x | t0 bc | t0 | t0].
      1,2,3,4,5,9,10: left; (eapply Hhd; [apply Hsh; exact I | exact HP]).
      1: exfalso; apply Hnm; exists [], k, t0; apply DPNil.
      2: exfalso; exact (HPs _ HP).
      simpl in HP.
      destruct x as [| a b | a t0 | t0 a | t0 | k2 t0 | k2 y | t0 bc | t0 | t0].
      8: exfalso; exact (HPs _ HP).
      7: exfalso; exact (Hn _ _ _ _ Hpil).
      6: exfalso; apply Hnm; exists [PiUnloan], k2, t0; apply DPUnloan, DPNil.
      all: right; eexists k, _; split; [reflexivity | (eapply Hhd; [apply Hsh; exact I | exact HP])].
    + exfalso; exact (HPs _ HP).
Qed.

(** * The read of a match-shaped value survives every refinement step *)

Lemma read_shape_mono ol or P p w :
  (forall u, P u -> shape_ok u) ->
  (forall vl u, same_head vl u -> P u -> P vl) ->
  (forall v, P (VSymbolic (ty_of v)) -> val_has_no_locs v -> no_bottoms v -> under_loan P v) ->
  le_sharp ol or -> loans_wf ol ->
  read or p MImm w -> under_loan P w ->
  exists wl, read ol p MImm wl /\ under_loan P wl.
Proof.
  intros HPs Hhd Hsym Hle; revert w; induction Hle as [ol or Hle | o | ol om or H1 IH1 H2 IH2]; intros w Hwf Hr Hb.
  2: exists w; split; [exact Hr | exact (under_loan_mono _ _ _ (fun u => Hhd u u (same_head_refl u)) Hb)].
  2:{ destruct (IH2 w (le_sharp_loans_wf _ _ H1 Hwf) Hr Hb) as [wm [Hrm Hbm]]; exact (IH1 wm Hwf Hrm Hbm). }
  pose proof (loans_wf_not_nested _ Hwf) as Hn.
  destruct Hle as [frame v anons' abs' a Hta | fp v ov os Hfp Hup Hnl Hnb Hni Hnp | fp ov ob v Hfp Hup Hol Hin Hnp | fea l v o1 o2 Hna Hnbv Hbe Hue
                  | frame anons' abs_tl a0 a1 a Hm | l0 l1 fea v ob0 ob1 Hf Hb' Hup | o o' fp l v Hin Hgb Hnc
                  | k l0 l1 v o o' Hf Hnb Hnm Hnbr Hc Hrep | frame anons' abs1 abs2 Hp | frame anons' a a' abs_tl Hp
                  | frame anons1 anons2 abs' Hp | frame anons' abs_tl a l t Hcov | frame anons' abs'
                  | t o | t bc o Had | o l v Hc | l0 l1 o Hpre Hf].
  (* LeToAbs *)
  - refine (match_read_eq _ _ P p w Hhd Hn _ _ Hr Hb); [intro x; reflexivity |].
    apply (sall_parts _ _ _ _ _ _ (from_self _)); [intros x Hx; left; right; exact Hx |].
    intros x Hx; rewrite concat_app in Hx; apply in_app_or in Hx as [Hx | Hx]; [| left; exact Hx].
    right; apply in_concat in Hx as [r [Hr' He]].
    destruct (to_abs_from _ _ Hta _ _ Hr' He) as [[dq Hd] | Hno]; [| right; exact Hno].
    left; exists v, dq; split; [| exact Hd]; unfold state_vals; simpl; apply in_or_app; right; left; reflexivity.
  (* LeToSymbolic *)
  - refine (match_read_write ov os os fp v (VSymbolic (ty_of v)) [] P p w Hhd Hn Hfp Hup _ _ _ _ _ _ _ _ Hr Hb).
    + intros seg ur Hd; inversion Hd.
    + intros ? ? ? ? ? E; discriminate E.
    + intro HP; exact (Hsym _ HP Hnl Hnb).
    + intros ? ? E; discriminate E.
    + intros dq l u Hd; inversion Hd.
    + intros y Hy; left; exact Hy.
    + intros y [].
    + intro x; reflexivity.
  (* LeMoveValue *)
  - refine (match_read_write ov ob _ fp v (VBot (ty_of v)) [v] P p w Hhd Hn Hfp Hup _ _ _ _ _ _ _ _ Hr Hb).
    + intros seg ur Hd; inversion Hd.
    + intros ? ? ? ? ? E; discriminate E.
    + intro HP; destruct (HPs _ HP).
    + intros ? ? E; discriminate E.
    + intros dq l u Hd; inversion Hd.
    + intros y Hy; destruct (vals_push_anon _ _ _ Hy) as [Hy' | ->]; [left; exact Hy' | right; left; reflexivity].
    + intros y [<- | []] dq l u Hd; exists (fst fp, snd fp ++ dq); exact (fp_applies_app _ _ _ _ _ Hfp Hd).
    + intro x; reflexivity.
  (* LeMoveEntry *)
  - destruct (fea_applies_inv _ _ _ Hbe) as (tb & bc & Hp & He).
    pose proof (proj1 (state_updates_entry_kill _ _ _ _ _ Hbe eq_refl) Hue) as Eo2.
    rewrite (state_map_at _ _ _ _ Hp) in Eo2; simpl in Eo2.
    assert (Hupw : state_updates (fea_path fea) o1 (kill_node (fea_vp fea) TMut (VBorrow tb bc)) o2).
    1:{ apply state_updates_write; split; [| exact Eo2]; exists (VBorrow tb bc); split; [exact Hp |].
        simpl; rewrite (borrow_updates_view _ _ _ _ _ (borrow_updates_intro _ _ _ (BDead TMut) He) He); reflexivity. }
    assert (Hq : forall q' b, vp_applies q' (content_upd (fea_vp fea) (fun _ => BDead TMut) bc) b ->
                   (forall k, b <> BDead k) -> vp_applies q' bc b).
    1:{ intros q' b Hq' Hnd; destruct (viewpoint_eq_dec q' (fea_vp fea)) as [-> | Hne];
        [destruct (content_upd_same _ _ _ _ Hq') as [b0 [_ ->]]; destruct (Hnd TMut eq_refl) | exact (content_upd_back _ _ _ _ _ Hne Hq')]. }
    refine (match_read_write o1 o2 _ (fea_path fea) (VBorrow tb bc) _
              [VBorrow (ty_of v) (SingleBorrow VPEpsilon (BMut l v))] P p w Hhd Hn Hp Hupw
              _ _ _ _ _ _ _ _ Hr Hb); unfold kill_node.
    + intros seg ur Hd; left; inversion Hd; subst; match goal with Hn0 : dp_applies [] _ _ |- _ => inversion Hn0; subst end.
      eapply DPUnbor; [apply Hq; [eassumption | discriminate] | constructor].
    + intros tb' bc' q' l' u E He'; injection E as <- <-; left; exists bc; split; [reflexivity | apply Hq; [exact He' | discriminate]].
    + intro HP; destruct (HPs _ HP).
    + intros ? ? E; discriminate E.
    + intros dq l' u Hd; inversion Hd; subst; eexists (PiUnbor _ :: _); eapply DPUnbor; [apply Hq; [eassumption | discriminate] | eassumption].
    + intros y Hy; destruct (vals_push_anon _ _ _ Hy) as [Hy' | ->]; [left; exact Hy' | right; left; reflexivity].
    + intros y [<- | []] dq l' u Hd; inversion Hd; subst.
      match goal with H : vp_applies _ (SingleBorrow _ _) _ |- _ => inversion H; subst end.
      eexists; eapply (fp_applies_app _ _ _ _ _ Hp); eapply DPUnbor; [exact He | eassumption].
    + intro x; reflexivity.
  (* LeMergeAbs *)
  - refine (match_read_eq _ _ P p w Hhd Hn _ (sall_merge _ _ _ _ _ _ _ Hm (from_self _)) Hr Hb); intro x; reflexivity.
  (* LeReborrowMutBorrow *)
  - destruct (fea_applies_inv _ _ _ Hb') as (tb & bc & Hp & He).
    pose proof (proj1 (state_updates_entry_label _ _ _ l1 _ Hb') Hup) as Eob1.
    rewrite (state_map_at _ _ _ _ Hp) in Eob1; simpl in Eob1.
    assert (Hupw : state_updates (fea_path fea) ob0 (VBorrow tb (content_upd (fea_vp fea) (set_label l1) bc)) ob1).
    1:{ apply state_updates_write; split; [| exact Eob1].
        exists (VBorrow tb bc); split; [exact Hp | simpl; rewrite view_upd; reflexivity]. }
    refine (match_read_write ob0 ob1 _ (fea_path fea) (VBorrow tb bc) _
              [VBorrow (ty_of v) (SingleBorrow VPEpsilon (BMut l0 (VMutLoan l1 (ty_of v))))] P p w Hhd Hn Hp Hupw
              _ _ _ _ _ _ _ _ Hr Hb).
    + intros seg ur Hd; left; inversion Hd; subst; match goal with Hn0 : dp_applies [] _ _ |- _ => inversion Hn0; subst end.
      match goal with He' : vp_applies ?q' (content_upd _ _ _) (BMut _ ur) |- _ =>
        destruct (viewpoint_eq_dec q' (fea_vp fea)) as [-> | Hne];
        [ destruct (content_upd_same _ _ _ _ He') as [b0 [Hb0 Eb]]; rewrite (vp_applies_det _ _ _ _ Hb0 He) in Eb;
          simpl in Eb; injection Eb as E1 E2; subst; eapply DPUnbor; [exact He | constructor]
        | eapply DPUnbor; [exact (content_upd_back _ _ _ _ _ Hne He') | constructor] ] end.
    + intros tb' bc' q' l u E He'; injection E as <- <-; left.
      destruct (viewpoint_eq_dec q' (fea_vp fea)) as [-> | Hne].
      * destruct (content_upd_same _ _ _ _ He') as [b0 [Hb0 Eb]]; rewrite (vp_applies_det _ _ _ _ Hb0 He) in Eb; discriminate Eb.
      * exists bc; split; [reflexivity | exact (content_upd_back _ _ _ _ _ Hne He')].
    + intro HP; destruct (HPs _ HP).
    + intros ? ? E; discriminate E.
    + intros dq l u Hd; inversion Hd; subst.
      match goal with He' : vp_applies ?q' (content_upd _ _ _) (BMut _ _) |- _ =>
        destruct (viewpoint_eq_dec q' (fea_vp fea)) as [-> | Hne];
        [ destruct (content_upd_same _ _ _ _ He') as [b0 [Hb0 Eb]]; rewrite (vp_applies_det _ _ _ _ Hb0 He) in Eb;
          simpl in Eb; injection Eb as E1 E2; subst; eexists (PiUnbor _ :: _); eapply DPUnbor; [exact He | eassumption]
        | eexists (PiUnbor _ :: _); eapply DPUnbor; [exact (content_upd_back _ _ _ _ _ Hne He') | eassumption] ] end.
    + intros y Hy; destruct (vals_push_anon _ _ _ Hy) as [Hy' | ->]; [left; exact Hy' | right; left; reflexivity].
    + intros y [<- | []] dq l u Hd; exfalso; inversion Hd; subst.
      match goal with H : vp_applies _ _ _ |- _ => inversion H; subst end.
      match goal with H : dp_applies _ (VMutLoan _ _) _ |- _ => inversion H end.
    + intro x; reflexivity.
  (* LeEndSharedLoan *)
  - inversion Hgb as [fp' w1 o0 w0 o0' Hni Hfp Hup | w0 e FR an abs_hd a_hd a_tl abs_tl Hnl]; subst.
    2: refine (match_read_eq _ _ P p w Hhd Hn _ (sall_drop_elem _ _ _ _ _ _ _ _ (from_self _)) Hr Hb); intro x; reflexivity.
    refine (match_read_write _ _ _ fp (VShrLoan l v) v [] P p w Hhd Hn Hfp Hup _ _ _ _ _ _ _ _ Hr Hb).
    + intros seg ur _; right; exists l; reflexivity.
    + intros ? ? ? ? ? _ _; right; exists l; reflexivity.
    + intro HP; right; exists l, v; split; [reflexivity | exact HP].
    + intros l2 x ->; exact (Hn fp l l2 x Hfp).
    + intros dq l2 u Hd; exists (PiUnloan :: dq); apply DPUnloan; exact Hd.
    + intros y Hy; left; exact Hy.
    + intros y [].
    + intro x; reflexivity.
  (* LeReborrowSharedBorrow *)
  - exact (match_read_reborrow l0 l1 o o' k v P p w HPs Hhd Hwf Hf Hc Hnbr Hrep Hr Hb).
  (* LePermAbs *)
  - refine (match_read_eq _ _ P p w Hhd Hn _ (sall_perm_abs _ _ _ _ _ Hp (from_self _)) Hr Hb); intro x; reflexivity.
  (* LePermInAbs *)
  - refine (match_read_eq _ _ P p w Hhd Hn _ (sall_perm_in_abs _ _ _ _ _ _ Hp (from_self _)) Hr Hb); intro x; reflexivity.
  (* LePermAnons *)
  - refine (match_read_eq _ _ P p w Hhd Hn _ (sall_perm_anons _ _ _ _ _ Hp (from_self _)) Hr Hb); intro x; reflexivity.
  (* LeAbsDropCoveredBorrow *)
  - refine (match_read_eq _ _ P p w Hhd Hn _ _ Hr Hb); [intro x; reflexivity |].
    apply (sall_parts _ _ _ _ _ _ (from_self _)); [intros x Hx; left; exact Hx |].
    intros x Hx; left; simpl; right; exact Hx.
  (* LeEmptyAbs *)
  - refine (match_read_eq _ _ P p w Hhd Hn _ _ Hr Hb); [intro x; reflexivity |].
    apply (sall_parts _ _ _ _ _ _ (from_self _)); intros x Hx; left; exact Hx.
  (* LeAnonValue *)
  - refine (match_read_eq _ _ P p w Hhd Hn _ _ Hr Hb); [intro x; reflexivity |].
    apply (sall_push_anon _ _ _ (from_self _)); right; apply no_locs_no_shr_loans; intro l; apply bot_of_no_locs.
  (* LeAnonDead *)
  - refine (match_read_eq _ _ P p w Hhd Hn _ _ Hr Hb); [intro x; reflexivity |].
    apply (sall_push_anon _ _ _ (from_self _)); right; exact (dead_ref_no_shr_loans _ _ Had).
  (* LeFreshSharedBorrow *)
  - refine (match_read_eq _ _ P p w Hhd Hn _ _ Hr Hb); [intro x; reflexivity |].
    apply (sall_push_anon _ _ _ (from_self _)); right; apply shr_ref_no_shr_loans.
  (* LeRename *)
  - exact (match_read_relabel _ _ _ P _ _ Hhd Hr Hb).
Qed.
