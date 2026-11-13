(*! Refinement is kept by the branch a match takes: where the right side of
    [le_sharp] reads an injection, possibly under a shared loan, the left
    reads one of the same branch.  [loans_wf] on the left is needed:
    [LeEndSharedLoan] ends a loan directly inside another one, so the right
    reads [VShrLoan l (VLeft v t)] where the left holds
    [VShrLoan l (VShrLoan l2 (VLeft v t))], which no [EMatch*] rule accepts. *)

From Stdlib Require Import List Relations.Relation_Operators.
Require Import Mechanization.semantics.vanilla.combined.data.State Mechanization.semantics.vanilla.combined.PlusSemantics.
Require Import Mechanization.semantics.vanilla.symbolic.data.Values.
Require Import Mechanization.semantics.vanilla.combined.PlusSemantics.
Require Import Mechanization.proofs.vanilla.symbolic.operations.ValueOperations.
Require Import Mechanization.syntax.vanilla.Syntax Mechanization.semantics.common.operations.CommonOperations Mechanization.semantics.vanilla.common.operations.VanillaOperations.
Require Import Mechanization.semantics.common.data.Base Mechanization.proofs.common.lib Mechanization.proofs.common.operations.CommonOperations.
Require Import Mechanization.proofs.vanilla.invariants.VanillaWF.
Require Mechanization.proofs.vanilla.combined.Relabel.
Module RF := Mechanization.proofs.vanilla.combined.Relabel.
Require Mechanization.proofs.vanilla.symbolic.SymbolicSemantics.
Module sym_theory := Mechanization.proofs.vanilla.symbolic.SymbolicSemantics.
Require Import Mechanization.proofs.vanilla.combined.PlusSemantics.
Require Import Mechanization.semantics.vanilla.common.operations.VanillaOperations.
Require Import Mechanization.proofs.vanilla.spec.StateWF.
Module PS := Mechanization.proofs.vanilla.combined.PlusSemantics.
Import ListNotations.

Definition under_loan (P : val -> Prop)(w : val) : Prop :=
  P w \/ exists l u, w = VShrLoan l u /\ P u.

(** The value an [EMatchLeft]/[EMatchRight] premise accepts. *)
Definition match_branch (C : val -> val) : val -> Prop :=
  under_loan (fun w => exists u, w = C u).

(** Same type and constructor; children and labels are free. *)
Definition same_head (x y : val) : Prop :=
  ty_of x = ty_of y /\
  match x, y with
  | VUnit, VUnit | VPair _ _, VPair _ _ | VShrLoan _ _, VShrLoan _ _ | VMutBor _ _, VMutBor _ _ => True
  | VSymbolic t, VSymbolic t' | VBot t, VBot t' | VIgnored t, VIgnored t'
  | VMutLoan _ t, VMutLoan _ t' | VShrBor _ t, VShrBor _ t'
  | VLeft _ t, VLeft _ t' | VRight t _, VRight t' _ => t = t'
  | _, _ => False
  end.

(*@ struct *)
Lemma same_head_refl (x : val) : same_head x x.
Proof. split; [reflexivity | destruct x; simpl; auto]. Qed.

(*@ struct *)
Lemma same_head_sym (x y : val) : same_head x y -> same_head y x.
Proof. intros [Hty Hh]; split; [symmetry; exact Hty | destruct x, y; simpl in *; auto]. Qed.

(*@ struct *)
Lemma same_head_trans (x y z : val) : same_head x y -> same_head y z -> same_head x z.
Proof.
  intros [Hty Hh] [Hty' Hh']; split; [congruence | destruct x, y, z; simpl in *; auto; congruence].
Qed.

(*@ struct *)
Lemma val_updates_head (s : dp_segment)(dq : direct_path)(v w v' : val) :
  vanilla.symbolic.operations.ValueOperations.val_updates (s :: dq) v w v' -> same_head v v'.
Proof. intro H; split; [symmetry; exact (vanilla.symbolic.operations.ValueOperations.val_updates_ty _ _ _ _ H) | inversion H; simpl; auto]. Qed.

(*@ struct *)
Lemma relabel_head (l l' : loc)(u : val) : same_head (relabel_val l l' u) u.
Proof. split; [apply PS.relabel_val_ty | destruct u; simpl; auto]. Qed.

(*@ struct *)
Lemma under_loan_mono (P Q : val -> Prop)(w : val) :
  (forall u, P u -> Q u) -> under_loan P w -> under_loan Q w.
Proof.
  intros HPQ [HP | [l [u [-> HP]]]]; [left; exact (HPQ _ HP) | right; exists l, u; split; [reflexivity | exact (HPQ _ HP)]].
Qed.

(** The values a match or a symbolic expansion can be on. *)
Definition shape_ok (u : val) : Prop :=
  match u with
  | VUnit | VBot _ | VMutLoan _ _ | VMutBor _ _ | VShrLoan _ _ | VShrBor _ _ | VSymbolic (TRef _ _) => False
  | _ => True
  end.

(*@ struct *)
Lemma same_head_shape_ok (x y : val) : same_head x y -> shape_ok y -> shape_ok x.
Proof. intros [_ Hh] Hy; destruct x, y; simpl in Hh; try contradiction; subst; exact Hy. Qed.

(*@ struct *)
Lemma same_head_not_sym (x y : val)(t : ty) : same_head x y -> ty_of y = t -> y <> VSymbolic t -> x <> VSymbolic t.
Proof. intros [Hty Hh] Hyt Hne ->; apply Hne; destruct y; simpl in Hh; try contradiction; subst; reflexivity. Qed.

Definition not_nested (o : state) : Prop :=
  forall pil k k2 x, ~ fp_applies pil o (VShrLoan k (VShrLoan k2 x)).

Lemma loans_wf_not_nested (o : state) : loans_wf o -> not_nested o.
Proof. intros [_ Hn] pil k k2 x [b [Hg Hd]]; exact (Hn _ _ _ _ (state_vals_complete _ _ _ Hg) Hd _ _ eq_refl). Qed.

(*@ struct *)
Lemma fp_applies_step (fp : full_path)(o : state)(v u : val)(seg : dp_segment) :
  fp_applies fp o v -> dp_applies [seg] v u -> fp_applies (push_backf seg fp) o u.
Proof.
  intros [b [Hb Hd]] Hs; exists b; split; [exact Hb|].
  unfold push_backf, push_back; simpl; apply dp_applies_concat; exists v; split; assumption.
Qed.

(*@ struct *)
Lemma state_get_va_root (x : var)(o : state) : state_get_va (Inframes 0 x) o = state_get x o.
Proof. unfold state_get_va, state_get, frames_get; destruct (frames o); reflexivity. Qed.

(*@ struct *)
Lemma val_updates_child (s : dp_segment)(dq : direct_path)(b w b' : val)(seg : dp_segment)(u' : val) :
  vanilla.symbolic.operations.ValueOperations.val_updates (s :: dq) b w b' -> dp_applies [seg] b' u' ->
  exists u, dp_applies [seg] b u /\ ((seg = s /\ vanilla.symbolic.operations.ValueOperations.val_updates dq u w u') \/ (seg <> s /\ u = u')).
Proof.
  intros Hu Hs; inversion Hu; subst; inversion Hs; subst;
    match goal with Hn : dp_applies [] _ _ |- _ => inversion Hn; subst end.
  all: eexists; split; [constructor; constructor |].
  all: first [left; split; [reflexivity | assumption] | right; split; [discriminate | reflexivity]].
Qed.

(*@ struct *)
Lemma strip_outer_loans_no_loans (u : val)(dq : direct_path)(l : loc)(w : val) :
  no_mut_loans u -> no_borrows u -> ~ dp_applies dq (strip_outer_loans u) (VShrLoan l w).
Proof.
  intros Hsm Hsb; rewrite (strip_outer_loans_total_eq u Hsm Hsb); clear Hsm Hsb.
  revert dq; induction u; intros dq H; simpl in H;
    try solve [exfalso; destruct (sym_of_sub _ _ _ H) as [t' E]; destruct t'; discriminate E];
    inversion H; subst;
    try (eapply strip_outer_loans_not_loan; symmetry; eassumption); try discriminate;
    try (eapply IHu; eassumption); try (eapply IHu1; eassumption); try (eapply IHu2; eassumption).
Qed.

(*@ struct *)
Lemma strip_outer_loans_not_shrbor (u : val)(l : loc)(t : ty) :
  no_mut_loans u -> no_borrows u -> strip_outer_loans u <> VShrBor l t.
Proof.
  intros Hsm Hsb; rewrite (strip_outer_loans_total_eq u Hsm Hsb); clear Hsm Hsb.
 induction u; simpl; try discriminate; try exact IHu; match goal with |- sym_of ?x <> _ => destruct x; discriminate end. 
Qed.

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
Hypothesis Hbor : forall pil vl pi l t,
  fp_applies pil ol vl -> fp_applies pi or (VShrBor l t) -> VR pil vl pi (VShrBor l t) ->
  (exists l', vl = VShrBor l' t /\ LR l' l) \/
  (exists k vl', vl = VShrLoan k vl' /\ VR (push_backf PiUnloan pil) vl' pi (VShrBor l t)).
Hypothesis Hloan : forall fp l v, fp_applies fp or (VShrLoan l v) -> forall l', LR l' l ->
  exists fpl u', fp_applies fpl ol (VShrLoan l' u') /\ VR fpl (VShrLoan l' u') fp (VShrLoan l v).

Lemma skip_step (pil : full_path)(k : loc)(vl' : val)(pi : full_path)(vr : val)(seg : dp_segment)(ur : val) :
  fp_applies pil ol (VShrLoan k vl') -> fp_applies pi or vr -> VR (push_backf PiUnloan pil) vl' pi vr ->
  dp_applies [seg] vr ur ->
  exists ul, dp_applies [seg] vl' ul /\ VR (push_backf seg (push_backf PiUnloan pil)) ul (push_backf seg pi) ur.
Proof.
  intros Hfp Hr Hvr Hd.
  destruct (Hstep _ _ _ _ _ _ (fp_applies_step _ _ _ _ _ Hfp (DPUnloan _ _ _ _ (DPNil _))) Hr Hvr Hd)
    as [H | [k2 [vl'' [-> _]]]]; [exact H |].
  exfalso; exact (Hwf _ _ _ _ Hfp).
Qed.

Lemma skip_bor (pil : full_path)(k : loc)(vl' : val)(pi : full_path)(l : loc)(t : ty) :
  fp_applies pil ol (VShrLoan k vl') -> fp_applies pi or (VShrBor l t) -> VR (push_backf PiUnloan pil) vl' pi (VShrBor l t) ->
  exists l', vl' = VShrBor l' t /\ LR l' l.
Proof.
  intros Hfp Hr Hvr.
  destruct (Hbor _ _ _ _ _ (fp_applies_step _ _ _ _ _ Hfp (DPUnloan _ _ _ _ (DPNil _))) Hr Hvr)
    as [H | [k2 [vl'' [-> _]]]]; [exact H |].
  exfalso; exact (Hwf _ _ _ _ Hfp).
Qed.

(** The left takes the same step, after at most one skipped loan. *)
Ltac proj_case seg pil Hr Hl Hvr IH :=
  match type of Hr with fp_applies _ _ ?vr =>
    let Hd := fresh "Hd" in
    assert (Hd : exists ur, dp_applies [seg] vr ur)
      by (eexists; first [apply DPLeft | apply DPRight | apply DPPair0 | apply DPPair1 | apply DPUnbor]; apply DPNil);
    let ur := fresh "ur" in destruct Hd as [ur Hd];
    let Hd2 := fresh "Hd2" in pose proof Hd as Hd2; inversion Hd2; subst;
    match goal with Hn : dp_applies [] _ _ |- _ => inversion Hn; subst end; clear Hd2;
    destruct (Hstep _ _ _ _ _ _ Hl Hr Hvr Hd) as [[ul [Hul Hrel]] | [k0 [vl0 [-> Hvr0]]]];
    [ destruct (IH (push_backf seg pil) ul (fp_applies_step _ _ _ _ _ Hr Hd) (fp_applies_step _ _ _ _ _ Hl Hul) Hrel)
        as [pil' [vl' [Hpa [Hfp' Hu]]]];
      exists pil', vl'; split; [| split; [exact Hfp' | exact Hu]];
      inversion Hul; subst; match goal with Hn : dp_applies [] _ _ |- _ => inversion Hn; subst end;
      first [ apply PAProjSumLeft; exact Hpa | apply PAProjSumRight; exact Hpa
            | apply PAProjPairLeft; exact Hpa | apply PAProjPairRight; exact Hpa
            | apply PADerefMutBor; [discriminate | exact Hpa] ]
    | destruct (skip_step _ _ _ _ _ _ _ Hl Hr Hvr0 Hd) as [ul [Hul Hrel]];
      destruct (IH (push_backf seg (push_backf PiUnloan pil)) ul (fp_applies_step _ _ _ _ _ Hr Hd)
                 (fp_applies_step _ _ _ _ _ (fp_applies_step _ _ _ _ _ Hl (DPUnloan _ _ _ _ (DPNil _))) Hul) Hrel)
        as [pil' [vl' [Hpa [Hfp' Hu]]]];
      exists pil', vl'; split; [| split; [exact Hfp' | exact Hu]];
      apply PASharedLoan; [discriminate |];
      inversion Hul; subst; match goal with Hn : dp_applies [] _ _ |- _ => inversion Hn; subst end;
      first [ apply PAProjSumLeft; exact Hpa | apply PAProjSumRight; exact Hpa
            | apply PAProjPairLeft; exact Hpa | apply PAProjPairRight; exact Hpa
            | apply PADerefMutBor; [discriminate | exact Hpa] ] ]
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
                    (fp_applies_step _ _ _ _ _ Hr Hd) (fp_applies_step _ _ _ _ _ Hl Hul) Hrel)
          as [pil' [vl' [Hpa [Hfp' Hu]]]].
        exists pil', vl'; split; [| split; [exact Hfp' | exact Hu]].
        inversion Hul; subst; match goal with Hn : dp_applies [] _ _ |- _ => inversion Hn; subst end.
        apply PASharedLoan; [exact H | exact Hpa].
      + destruct (skip_step _ _ _ _ _ _ _ Hl Hr Hvr0 Hd) as [ul [Hul Hrel]].
        destruct (IHplace_address_aux (push_backf PiUnloan (push_backf PiUnloan pil)) ul
                    (fp_applies_step _ _ _ _ _ Hr Hd)
                    (fp_applies_step _ _ _ _ _ (fp_applies_step _ _ _ _ _ Hl (DPUnloan _ _ _ _ (DPNil _))) Hul) Hrel)
          as [pil' [vl' [Hpa [Hfp' Hu]]]].
        exists pil', vl'; split; [| split; [exact Hfp' | exact Hu]].
        apply PASharedLoan; [exact H |].
        inversion Hul; subst; match goal with Hn : dp_applies [] _ _ |- _ => inversion Hn; subst end.
        apply PASharedLoan; [exact H | exact Hpa]. }
  (* PADerefMutBor *)
  1: proj_case PiUnbor pil Hr Hl Hvr IHplace_address_aux.
  (* PADerefSharedBor: jump to the related loan *)
  destruct (Hbor _ _ _ _ _ Hl Hr Hvr) as [[l' [-> HLR]] | [k0 [vl0 [-> Hvr0]]]].
  + destruct (Hloan _ _ _ H _ HLR) as [fpl [u' [Hfpl Hrel]]].
    destruct (IHplace_address_aux fpl (VShrLoan l' u') H Hfpl Hrel) as [pil' [vl' [Hpa [Hfp' Hu]]]].
    exists pil', vl'; split; [| split; [exact Hfp' | exact Hu]].
    apply PADerefSharedBor with (pi' := fpl) (v := u'); [exact Hfpl | exact Hpa].
  + destruct (skip_bor _ _ _ _ _ _ Hl Hr Hvr0) as [l' [-> HLR]].
    destruct (Hloan _ _ _ H _ HLR) as [fpl [u' [Hfpl Hrel]]].
    destruct (IHplace_address_aux fpl (VShrLoan l' u') H Hfpl Hrel) as [pil' [vl' [Hpa [Hfp' Hu]]]].
    exists pil', vl'; split; [| split; [exact Hfp' | exact Hu]].
    apply PASharedLoan; [discriminate |].
    apply PADerefSharedBor with (pi' := fpl) (v := u'); [exact Hfpl | exact Hpa].
Qed.

Hypothesis Hframes : forall x b, state_get x or = Some b ->
  exists bl, state_get x ol = Some bl /\ VR (Inframes 0 x, []) bl (Inframes 0 x, []) b.

Lemma read_sim (p : place)(pi : full_path)(v : val) :
  read_at or p MImm pi v -> exists pil vl, read_at ol p MImm pil vl /\ VR pil vl pi v.
Proof.
  intros [[bigv [Hg Hpa]] Hfp].
  destruct (Hframes _ _ Hg) as [bl [Hgl Hvr]].
  destruct (read_sim_aux _ _ _ _ Hpa (Inframes 0 (snd p), []) bl
              ltac:(exists bigv; split; [exact (eq_trans (state_get_va_root _ _) Hg) | constructor])
              ltac:(exists bl; split; [exact (eq_trans (state_get_va_root _ _) Hgl) | constructor]) Hvr)
    as [pil [vl [Hpal [Hfpl Hu]]]].
  exists pil, vl; split; [split; [exists bl; split; [exact Hgl | exact Hpal] | exact Hfpl] | exact (Hu v Hfp)].
Qed.

Hypothesis Hhead : forall pil vl pi u, fp_applies pil ol vl -> fp_applies pi or u -> VR pil vl pi u -> P u -> under_loan P vl.

Lemma shape_sim (pil : full_path)(vl : val)(pi : full_path)(w : val) :
  fp_applies pil ol vl -> fp_applies pi or w -> VR pil vl pi w -> under_loan P w -> under_loan P vl.
Proof.
  intros Hfp Hr Hvr [HP | [l [u [-> HP]]]]; [exact (Hhead _ _ _ _ Hfp Hr Hvr HP) |].
  assert (Hd : dp_applies [PiUnloan] (VShrLoan l u) u) by (constructor; constructor).
  destruct (Hstep _ _ _ _ _ _ Hfp Hr Hvr Hd) as [[ul [Hul Hrel]] | [k [vl' [-> Hvr']]]].
  - inversion Hul; subst; match goal with Hn : dp_applies [] _ _ |- _ => inversion Hn; subst end.
    destruct (Hhead _ _ _ _ (fp_applies_step _ _ _ _ _ Hfp (DPUnloan _ _ _ _ (DPNil _))) (fp_applies_step _ _ _ _ _ Hr Hd) Hrel HP)
      as [HQ | [k2 [y [-> _]]]]; [right; exists l0, ul; split; [reflexivity | exact HQ] |].
    exfalso; exact (Hwf _ _ _ _ Hfp).
  - destruct (skip_step _ _ _ _ _ _ _ Hfp Hr Hvr' Hd) as [ul [Hul _]].
    inversion Hul; subst; exfalso; exact (Hwf _ _ _ _ Hfp).
Qed.

Lemma match_read_sim (p : place)(w : val) :
  read or p MImm w -> under_loan P w -> exists wl, read ol p MImm wl /\ under_loan P wl.
Proof.
  intros [pi Hr] Hb.
  destruct (read_sim _ _ _ Hr) as [pil [vl [Hrl Hvr]]].
  exists vl; split; [exists pil; exact Hrl | exact (shape_sim pil vl pi w (proj2 Hrl) (proj2 Hr) Hvr Hb)].
Qed.

End ReadSim.

(** * Rules that only move values: the read is the same on both sides *)

Definition from (ol : state)(y : val) : Prop :=
  (exists x dq, In x (state_vals ol) /\ dp_applies dq x y) \/ no_shr_loans y.

Lemma from_self (ol : state) : sall (from ol) ol.
Proof. intros y Hy; left; exists y, []; split; [exact Hy | constructor]. Qed.

Lemma loan_from (ol or : state) :
  sall (from ol) or -> forall fp l u, fp_applies fp or (VShrLoan l u) -> exists fpl, fp_applies fpl ol (VShrLoan l u).
Proof.
  intros Hsub fp l u [y [Hy Hd]].
  destruct (Hsub y (state_vals_complete _ _ _ Hy)) as [[x [dq [Hx Hdx]]] | Hno].
  - destruct (state_vals_addr _ _ Hx) as [va Hva].
    exists (va, dq ++ snd fp); exact (PS.fp_applies_app (va, dq) _ _ _ _ (ex_intro _ x (conj Hva Hdx)) Hd).
  - exfalso; apply Hno; exists (snd fp), l, u; exact Hd.
Qed.

Lemma match_read_eq (ol or : state)(P : val -> Prop)(p : place)(w : val) :
  (forall vl u, same_head vl u -> P u -> P vl) ->
  not_nested ol ->
  (forall x, state_get x or = state_get x ol) ->
  sall (from ol) or ->
  read or p MImm w -> under_loan P w -> exists wl, read ol p MImm wl /\ under_loan P wl.
Proof.
  intros Hhd Hwf Hfr Hsub.
  refine (match_read_sim ol or (fun _ vl _ vr => vl = vr) eq P Hwf _ _ _ _ _ p w).
  - intros pil vl pi vr seg ur _ _ <- Hd; left; exists ur; split; [exact Hd | reflexivity].
  - intros pil vl pi l t _ _ ->; left; exists l; split; reflexivity.
  - intros fp l u Hfp l' <-; destruct (loan_from _ _ Hsub _ _ _ Hfp) as [fpl Hfpl].
    exists fpl, u; split; [exact Hfpl | reflexivity].
  - intros x b Hg; exists b; split; [rewrite <- Hfr; exact Hg | reflexivity].
  - intros pil vl pi u _ _ <- HP; left; exact (Hhd _ _ (same_head_refl _) HP).
Qed.

(*@ struct *)
Lemma shr_bor_no_shr_loans (l : loc)(t : ty) : no_shr_loans (VShrBor l t).
Proof. intros [dq [l' [u Hd]]]; inversion Hd. Qed.

(*@ struct *)
Lemma no_shr_loans_mutbor_ignored (l : loc)(t : ty) : no_shr_loans (VMutBor l (VIgnored t)).
Proof.
  intros [dq [l0 [u Hd]]]; inversion Hd; subst.
  match goal with H : dp_applies _ (VIgnored _) _ |- _ => inversion H end.
Qed.

(** * A write: the right state is the left one with [w] over [old] at [fp] *)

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
  vl = vr \/ exists dq, vanilla.symbolic.operations.ValueOperations.val_updates dq vl w vr /\ dp_applies dq vl old.

Hypothesis Wstep : forall seg ur, dp_applies [seg] w ur -> dp_applies [seg] old ur \/ (exists k, old = VShrLoan k w).
Hypothesis Wbor : forall l t, w = VShrBor l t -> exists k, old = VShrLoan k w.
Hypothesis Wnode : forall l x, w <> VShrLoan l x.
Hypothesis Wloan : forall dq l u, dp_applies dq w (VShrLoan l u) -> exists dq0, dp_applies dq0 old (VShrLoan l u).

Lemma VRw_step (pil : full_path)(vl vr : val)(seg : dp_segment)(ur : val) :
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

Lemma VRw_bor (pil : full_path)(vl : val)(l : loc)(t : ty) :
  fp_applies pil ol vl -> VRw vl (VShrBor l t) ->
  (exists l', vl = VShrBor l' t /\ l' = l) \/ (exists k vl', vl = VShrLoan k vl' /\ VRw vl' (VShrBor l t)).
Proof.
  intros _ [-> | [dq [Hvu Hdo]]]; [left; exists l; split; reflexivity |].
  destruct dq as [| s dq].
  - inversion Hvu; subst; inversion Hdo; subst.
    match goal with Ew : w = VShrBor _ _ |- _ =>
      destruct (Wbor _ _ Ew) as [k Eold]; right; exists k, w; split; [exact Eold | left; exact Ew] end.
  - exfalso; inversion Hvu.
Qed.

Lemma VRw_head (pil : full_path)(vl u : val) :
  fp_applies pil ol vl -> VRw vl u -> P u -> under_loan P vl.
Proof.
  intros _ [-> | [dq [Hvu Hdo]]] HP; [left; exact (Hhd _ _ (same_head_refl _) HP) |].
  destruct dq as [| s dq].
  - inversion Hvu; subst; inversion Hdo; subst; exact (Whead HP).
  - left; exact (Hhd _ _ (val_updates_head _ _ _ _ _ Hvu) HP).
Qed.

Lemma VRw_loan_om (fp0 : full_path)(l : loc)(u : val) :
  fp_applies fp0 om (VShrLoan l u) -> exists fpl u', fp_applies fpl ol (VShrLoan l u') /\ VRw (VShrLoan l u') (VShrLoan l u).
Proof.
  intro Hat.
  destruct (PS.state_updates_applies_inv _ _ _ _ _ _ Hup Hat)
    as [[Eva [dq' [Edq Hd]]] | [[Hat' _] | [Eva [dp' [sv0 [E [Hne [Hat0 Hup']]]]]]]].
  - destruct (Wloan _ _ _ Hd) as [dq0 Hd0].
    exists (fst fp, snd fp ++ dq0), u; split; [exact (PS.fp_applies_app _ _ _ _ _ Hold Hd0) | left; reflexivity].
  - exists fp0, u; split; [exact Hat' | left; reflexivity].
  - destruct dp' as [| s rest]; [exact (False_ind _ (Hne eq_refl)) |].
    inversion Hup'; subst.
    exists fp0, v; split; [exact Hat0 |].
    right; exists (PiUnloan :: rest); split; [constructor; assumption |].
    destruct Hold as [x [Hx Hdx]]; destruct Hat0 as [x' [Hx' Hdx']].
    rewrite Eva, Hx in Hx'; injection Hx' as <-.
    rewrite E in Hdx; apply dp_applies_concat in Hdx as [m [Hm Hd']].
    rewrite (dp_applies_det _ _ _ _ Hm Hdx') in Hd'; exact Hd'.
Qed.

End WriteSim.

Lemma match_read_write (ol om or : state)(fp : full_path)(old w : val)(N : list val)(P : val -> Prop)(p : place)(w0 : val) :
  (forall vl u, same_head vl u -> P u -> P vl) ->
  not_nested ol ->
  fp_applies fp ol old -> state_updates fp ol w om ->
  (forall seg ur, dp_applies [seg] w ur -> dp_applies [seg] old ur \/ (exists k, old = VShrLoan k w)) ->
  (forall l t, w = VShrBor l t -> exists k, old = VShrLoan k w) ->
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
  - intros pil vl pi l t Hpil _ Hvr; eapply VRw_bor; eassumption.
  - intros fp0 l u [y [Hy Hd]] l' ->.
    destruct (Hvals y (state_vals_complete _ _ _ Hy)) as [Hy' | Hy'].
    + destruct (state_vals_addr _ _ Hy') as [va Hva].
      exact (VRw_loan_om _ _ _ _ _ Hold Hup Wloan (va, snd fp0) l u (ex_intro _ y (conj Hva Hd))).
    + destruct (HN y Hy' _ _ _ Hd) as [fpl Hfpl]; exists fpl, u; split; [exact Hfpl | left; reflexivity].
  - intros x b Hg; rewrite Hfr in Hg; rewrite <- state_get_va_root in Hg |- *.
    destruct Hup as [big [big' [Hbig [Hvu Hset]]]].
    destruct (val_addr_eq_dec (Inframes 0 x) (fst fp)) as [E | E].
    + rewrite E in Hg |- *; rewrite (state_get_va_after_set _ _ _ _ Hset) in Hg; injection Hg as <-.
      exists big; split; [exact Hbig | right; exists (snd fp); split; [exact Hvu |]].
      destruct Hold as [x0 [Hx0 Hd0]]; rewrite Hbig in Hx0; injection Hx0 as <-; exact Hd0.
    + rewrite (state_set_va_other _ _ _ _ _ Hset E) in Hg; exists b; split; [exact Hg | left; reflexivity].
  - intros pil vl pi u Hpil _ Hvr HP; eapply VRw_head; eassumption.
Qed.

(** * Relabelling *)

Lemma match_read_relabel (ol : state)(l0 l1 : loc)(P : val -> Prop)(p : place)(w : val) :
  (forall vl u, same_head vl u -> P u -> P vl) ->
  read (relabel_state l0 l1 ol) p MImm w -> under_loan P w ->
  exists wl, read ol p MImm wl /\ under_loan P wl.
Proof.
  intros Hhd Hr Hb.
  pose proof (RF.read_relabel l0 l1 _ _ _ _ Hr) as Hr'; rewrite RF.relabel_state_invol in Hr'.
  exists (relabel_val l0 l1 w); split; [exact Hr' |].
  destruct Hb as [HP | [l [u [-> HP]]]]; [left | right; simpl; eexists _, _; split; [reflexivity |]];
    exact (Hhd _ _ (relabel_head _ _ _) HP).
Qed.

(** * Retargeting shared borrows to a fresh abstraction *)

Section Reborrow.
Variable l0 l1 : loc.
Variable t : ty.

(** Equal up to retargeting borrows of [l0] to [l1]. *)
Inductive RB : val -> val -> Prop :=
| RB_refl : forall x, RB x x
| RB_bor : RB (VShrBor l0 t) (VShrBor l1 t)
| RB_pair : forall a a' b b', RB a a' -> RB b b' -> RB (VPair a b) (VPair a' b')
| RB_left : forall a a' t', RB a a' -> RB (VLeft a t') (VLeft a' t')
| RB_right : forall a a' t', RB a a' -> RB (VRight t' a) (VRight t' a')
| RB_loan : forall k a a', RB a a' -> RB (VShrLoan k a) (VShrLoan k a')
| RB_mutbor : forall k a a', RB a a' -> RB (VMutBor k a) (VMutBor k a').

(*@ struct *)
Lemma RB_head (x y : val) : RB x y -> same_head x y.
Proof.
  intro H; split; [induction H; simpl; congruence | destruct H; simpl; auto; apply same_head_refl].
Qed.

Lemma RB_sub (x y : val)(dq : direct_path)(u : val) :
  RB x y -> dp_applies dq y u -> exists u', dp_applies dq x u' /\ RB u' u.
Proof.
  intros H; revert dq u; induction H; intros dq u Hd.
  1: exists u; split; [exact Hd | constructor].
  1: inversion Hd; subst; exists (VShrBor l0 t); split; constructor.
  all: inversion Hd; subst; try (eexists; split; [apply DPNil | constructor; assumption]).
  all: match goal with IH : forall dq u, dp_applies dq ?c u -> _, Hs : dp_applies _ ?c _ |- _ =>
         destruct (IH _ _ Hs) as [u' [Hu' Hr]]; exists u'; split; [constructor; exact Hu' | exact Hr] end.
Qed.

Lemma RB_write (dq : direct_path)(y y1 y2 : val) :
  l0 <> l1 -> RB y y1 -> vanilla.symbolic.operations.ValueOperations.val_updates dq y1 (VShrBor l1 t) y2 -> dp_applies dq y1 (VShrBor l0 t) -> RB y y2.
Proof.
  intros Hne HR Hvu; remember (VShrBor l1 t) as wb eqn:Ewb; revert y HR Ewb; induction Hvu; intros y HR Ewb Hd; subst.
  1: inversion Hd; subst; inversion HR; subst; [apply RB_bor | exfalso; apply Hne; congruence].
  all: inversion Hd; subst; inversion HR; subst; constructor;
       first [ assumption | apply RB_refl | apply IHHvu; [first [assumption | apply RB_refl] | reflexivity | assumption] ].
Qed.

Lemma rva_RB (fps : list full_path)(n : nat)(o o' : state) :
  l0 <> l1 ->
  replace_values_at fps (repeat (VShrBor l0 t) n) (repeat (VShrBor l1 t) n) o o' ->
  forall va y', state_get_va va o' = Some y' -> exists y, state_get_va va o = Some y /\ RB y y'.
Proof.
  intros Hne H; remember (repeat (VShrBor l0 t) n) as olds eqn:Eo; remember (repeat (VShrBor l1 t) n) as news eqn:En.
  revert n Eo En; induction H as [o | fps vals vals' fp val val' o o1 o2 Hr IH Hfp Hup]; intros n Eo En.
  - intros va y' Hy; exists y'; split; [exact Hy | constructor].
  - destruct n as [|n]; [discriminate Eo |]; simpl in Eo, En; injection Eo as -> Eo; injection En as -> En.
    specialize (IH n Eo En); intros va y' Hy.
    destruct Hup as [big [big' [Hbig [Hvu Hset]]]].
    destruct (val_addr_eq_dec va (fst fp)) as [-> | Hne'].
    + rewrite (state_get_va_after_set _ _ _ _ Hset) in Hy; injection Hy as <-.
      destruct (IH _ _ Hbig) as [y [Hy0 HR]]; exists y; split; [exact Hy0 |].
      destruct Hfp as [big0 [Hbig0 Hd]]; rewrite Hbig in Hbig0; injection Hbig0 as <-.
      exact (RB_write _ _ _ _ Hne HR Hvu Hd).
    + rewrite (state_set_va_other _ _ _ _ _ Hset Hne') in Hy; exact (IH _ _ Hy).
Qed.

Lemma RB_sub_inv x y dq u : RB x y -> dp_applies dq x u -> exists u', dp_applies dq y u' /\ RB u u'.
Proof.
  intros H; revert dq u; induction H; intros dq u Hd.
  1: exists u; split; [exact Hd | constructor].
  1: inversion Hd; subst; exists (VShrBor l1 t); split; constructor.
  all: inversion Hd; subst; try (eexists; split; [apply DPNil | constructor; assumption]).
  all: match goal with IH : forall dq u, dp_applies dq ?c u -> _, Hs : dp_applies _ ?c _ |- _ =>
         destruct (IH _ _ Hs) as [u' [Hu' Hr]]; exists u'; split; [constructor; exact Hu' | exact Hr] end.
Qed.

Lemma RB_clean x y : RB x y -> no_bottoms y -> no_mut_loans y -> no_bottoms x /\ no_mut_loans x.
Proof.
  intros H Hb Hm; split.
  - intros (dq & t' & Hd); destruct (RB_sub_inv _ _ _ _ H Hd) as (u & Hu & HR); inversion HR; subst; apply Hb; exists dq, t'; exact Hu.
  - intros (dq & k & t' & Hd); destruct (RB_sub_inv _ _ _ _ H Hd) as (u & Hu & HR); inversion HR; subst; apply Hm; exists dq, k, t'; exact Hu.
Qed.

Lemma RB_notloan x y : RB x y -> (forall k u, y <> VShrLoan k u) -> forall k u, x <> VShrLoan k u.
Proof. intros H Hn k u ->; inversion H; subst; eapply Hn; reflexivity. Qed.

End Reborrow.

Lemma loan_no_mut_loans (o : state)(fp : full_path)(l : loc)(v : val) : loans_wf o -> fp_applies fp o (VShrLoan l v) -> no_mut_loans v.
Proof. intros [Hm _] [b [Hg Hd]]; exact (Hm _ _ _ _ (state_vals_complete _ _ _ Hg) Hd). Qed.

(** A loan of the right state outside the new abstraction: the same loan,
    up to retargeted borrows inside it, sits at the same address on the left. *)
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
Lemma match_read_reborrow (l0 l1 : loc)(o o' : state)(n : nat)(v : val)(P : val -> Prop)(p : place)(w : val) :
  (forall u, P u -> shape_ok u) ->
  (forall vl u, same_head vl u -> P u -> P vl) ->
  loans_wf o ->
  ~ state_contains_loc l1 o ->
  state_contains (VShrLoan l0 v) o -> no_borrows v ->
  replace_values (repeat (VShrBor l0 (ty_of v)) n) (repeat (VShrBor l1 (ty_of v)) n) o o' ->
  read (push_abs [VShrBor l0 (ty_of v); VShrLoan l1 (strip_outer_loans v)] o') p MImm w ->
  under_loan P w ->
  exists wl, read o p MImm wl /\ under_loan P wl.
Proof.
  intros HPs Hhd Hwf Hfresh Hc Hnbv [fps Hrv] Hr Hb.
  pose proof (loans_wf_not_nested _ Hwf) as Hn.
  set (t := ty_of v) in *.
  assert (Hne : l0 <> l1).
  1:{ intros <-; apply Hfresh; destruct Hc as [fp0 Hfp0]; exact (SCL _ _ _ _ Hfp0 (IsShrLoan _ _)). }
  pose proof (rva_RB l0 l1 t _ _ _ _ Hne Hrv) as HRB.
  set (VR := fun vl vr => RB l0 l1 t vl vr \/ (vr = strip_outer_loans vl /\ no_mut_loans vl /\ no_borrows vl)
    \/ (exists x, vl = VShrLoan l0 x /\ vr = VShrLoan l1 (strip_outer_loans x) /\ no_mut_loans x /\ no_borrows x)).
  set (LR := fun l' l => (l <> l1 /\ l' = l) \/ (l = l1 /\ l' = l0)).
  refine (match_read_sim o _ (fun _ vl _ vr => VR vl vr) LR P Hn _ _ _ _ _ p w Hr Hb).
  (* Hstep *)
  - intros pil vl pi vr seg ur Hpil _ [HR | [[-> [Hnm Hnbr]] | [x [-> [-> [Hnm Hnbr]]]]]] Hd.
    + destruct (RB_sub _ _ _ _ _ _ _ HR Hd) as [ul [Hul Hr']]; left; exists ul; split; [exact Hul | left; exact Hr'].
    + destruct vl as [| t0 | a b | a t0 | t0 a | t0 | k t0 | k x | k x | k t0 | t0]; simpl in Hd.
      1,2,6,11: inversion Hd.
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
      all: exfalso; solve [apply (proj1 Hnbr); do 3 eexists; apply DPNil | apply (proj2 Hnbr); do 3 eexists; apply DPNil].
    + inversion Hd; subst; match goal with Hn0 : dp_applies [] _ _ |- _ => inversion Hn0; subst end.
      left; exists x; split; [apply DPUnloan; apply DPNil | right; left; split; [reflexivity | split; [exact Hnm | exact Hnbr]]].
  (* Hbor *)
  - intros pil vl pi l t' Hpil _ [HR | [[E [Hnm' Hnbr']] | [x [-> [E _]]]]].
    + inversion HR; subst.
      * left; exists l; split; [reflexivity |]; left; split; [| reflexivity].
        intros ->; apply Hfresh; exact (SCL _ _ _ _ Hpil (IsShrBor _ _)).
      * left; exists l0; split; [reflexivity | right; split; reflexivity].
    + exfalso; exact (strip_outer_loans_not_shrbor vl l t' Hnm' Hnbr' (eq_sym E)).
    + discriminate E.
  (* Hloan *)
  - intros [va dq] l u Hfp l' HLR.
    destruct va as [m x | i | [| r] i].
    + destruct Hfp as [y' [Hy' Hd]]; change (state_get_va (Inframes m x) o' = Some y') in Hy'.
      reborrow_loan_case HRB Hy' Hd HLR Hfresh (Inframes m x) dq.
    + destruct Hfp as [y' [Hy' Hd]]; change (state_get_va (Inanons i) o' = Some y') in Hy'.
      reborrow_loan_case HRB Hy' Hd HLR Hfresh (Inanons i) dq.
    + destruct Hfp as [y' [Hy' Hd]]; simpl in Hy'.
      destruct i as [| [| i]]; simpl in Hy'; [| | destruct i; discriminate Hy']; injection Hy' as <-.
      * exfalso; inversion Hd.
      * inversion Hd; subst.
        -- destruct HLR as [[Hl _] | [_ ->]]; [exfalso; exact (Hl eq_refl) |].
           destruct Hc as [fp0 Hfp0]; exists fp0, v; split; [exact Hfp0 |].
           right; right; exists v; split; [reflexivity | split; [reflexivity | split; [exact (loan_no_mut_loans _ _ _ _ Hwf Hfp0) | exact Hnbv]]].
        -- exfalso; destruct Hc as [fp0 Hfp0]; eapply (strip_outer_loans_no_loans v); [exact (loan_no_mut_loans _ _ _ _ Hwf Hfp0) | exact Hnbv | eassumption].
    + destruct Hfp as [y' [Hy' Hd]]; change (state_get_va (InAbs r i) o' = Some y') in Hy'.
      reborrow_loan_case HRB Hy' Hd HLR Hfresh (InAbs r i) dq.
  (* Hframes *)
  - intros x b Hg; rewrite <- state_get_va_root in Hg |- *.
    destruct (HRB (Inframes 0 x) b Hg) as [bl [Hbl HRb]]; exists bl; split; [exact Hbl | left; exact HRb].
  (* Hhead *)
  - intros pil vl pi u Hpil _ [HR | [[-> [Hnm _]] | [x [-> [-> _]]]]] HP.
    + left; exact (Hhd _ _ (RB_head _ _ _ _ _ HR) HP).
    + assert (Hsh : forall x, match x with VMutLoan _ _ | VShrLoan _ _ | VMutBor _ _ | VShrBor _ _ => False | _ => True end ->
                    same_head x (strip_outer_loans x))
        by (intros x Hx; split; [symmetry; apply ty_of_strip_outer_loans | destruct x; simpl in Hx |- *; auto; contradiction]).
      destruct vl as [| t0 | a b | a t0 | t0 a | t0 | k t0 | k x | k x | k t0 | t0].
      1,2,3,4,5,6,11: left; (eapply Hhd; [apply Hsh; exact I | exact HP]).
      1: exfalso; apply Hnm; exists [], k, t0; apply DPNil.
      2,3: exfalso; exact (HPs _ HP).
      simpl in HP.
      destruct x as [| t0 | a b | a t0 | t0 a | t0 | k2 t0 | k2 y | k2 y | k2 t0 | t0].
      9,10: exfalso; exact (HPs _ HP).
      8: exfalso; exact (Hn _ _ _ _ Hpil).
      7: exfalso; apply Hnm; exists [PiUnloan], k2, t0; apply DPUnloan, DPNil.
      all: right; eexists k, _; split; [reflexivity | (eapply Hhd; [apply Hsh; exact I | exact HP])].
    + exfalso; exact (HPs _ HP).
Qed.

(** * The read of a match-shaped value survives every refinement step *)

Lemma read_shape_mono (ol or : state)(P : val -> Prop)(p : place)(w : val) :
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
  destruct Hle as [frame v anons' abs' a Hta | fp v ov os Hfp Hup Hnl Hnb Hni Hnp | fp ov ob v o' Hfp Hup Hol Hin Hnp Ho'
                  | frame anons' abs' | frame anons' abs_tl a0 a1 a Hm | l0 l1 fp v ob0 ob1 Hf Hfp Hup | o l v o' Hc Ho'
                  | o o' fp l v Hin Hgb Hnc | k l0 l1 v o o' Hf Hnb Hnm Hnbr Hc Hrep | frame anons' abs1 abs2 Hp
                  | frame anons' a a' abs_tl Hp | frame anons1 anons2 abs' Hp | t o | frame anons' abs_tl a l t Hcov
                  | l0 l1 o Hpre Hf].
  (* LeToAbs *)
  - refine (match_read_eq _ _ P p w Hhd Hn _ _ Hr Hb); [intro x; reflexivity |].
    apply (sall_parts _ _ _ _ _ _ (from_self _)); [intros x Hx; left; right; exact Hx |].
    intros x Hx; rewrite concat_app in Hx; apply in_app_or in Hx as [Hx | Hx]; [| left; exact Hx].
    right; destruct (PS.to_abs_In _ _ _ Hta Hx) as [[dq Hd] | [k [t ->]]]; [| right; apply no_shr_loans_mutbor_ignored].
    left; exists v, dq; split; [| exact Hd]; unfold state_vals; simpl; apply in_or_app; right; left; reflexivity.
  (* LeToSymbolic *)
  - refine (match_read_write ov os os fp v (VSymbolic (ty_of v)) [] P p w Hhd Hn Hfp Hup _ _ _ _ _ _ _ _ Hr Hb).
    + intros seg ur Hd; inversion Hd.
    + intros ? ? E; discriminate E.
    + intro HP; exact (Hsym _ HP Hnl Hnb).
    + intros ? ? E; discriminate E.
    + intros dq l u Hd; inversion Hd.
    + intros y Hy; left; exact Hy.
    + intros y [].
    + intro x; reflexivity.
  (* LeMoveValue *)
  - subst o'; refine (match_read_write ov ob _ fp v (VBot (ty_of v)) [v] P p w Hhd Hn Hfp Hup _ _ _ _ _ _ _ _ Hr Hb).
    + intros seg ur Hd; inversion Hd.
    + intros ? ? E; discriminate E.
    + intro HP; destruct (HPs _ HP).
    + intros ? ? E; discriminate E.
    + intros dq l u Hd; inversion Hd.
    + exact (PS.push_anon_vals ob v).
    + intros y [<- | []] dq l u Hd; exists (fst fp, snd fp ++ dq); exact (PS.fp_applies_app _ _ _ _ _ Hfp Hd).
    + intro x; reflexivity.
  (* LeEmptyAbs *)
  - refine (match_read_eq _ _ P p w Hhd Hn _ _ Hr Hb); [intro x; reflexivity |].
    apply (sall_parts _ _ _ _ _ _ (from_self _)); intros x Hx; left; exact Hx.
  (* LeMergeAbs *)
  - refine (match_read_eq _ _ P p w Hhd Hn _ (sall_merge _ _ _ _ _ _ _ Hm (from_self _)) Hr Hb); intro x; reflexivity.
  (* LeReborrowMutBorrow *)
  - refine (match_read_write ob0 ob1 _ fp (VMutBor l0 v) (VMutBor l1 v) [VMutBor l0 (VMutLoan l1 (ty_of v))] P p w Hhd Hn Hfp Hup
              _ _ _ _ _ _ _ _ Hr Hb).
    + intros seg ur Hd; left; inversion Hd; subst; match goal with Hn0 : dp_applies [] _ _ |- _ => inversion Hn0; subst end.
      apply DPUnbor; apply DPNil.
    + intros ? ? E; discriminate E.
    + intro HP; destruct (HPs _ HP).
    + intros ? ? E; discriminate E.
    + intros dq l u Hd; inversion Hd; subst; eexists (PiUnbor :: _); apply DPUnbor; eassumption.
    + exact (PS.push_anon_vals ob1 _).
    + intros y [<- | []] dq l u Hd; exfalso; inversion Hd; subst.
      match goal with H : dp_applies _ (VMutLoan _ _) _ |- _ => inversion H end.
    + intro x; reflexivity.
  (* LeFreshSharedBorrow *)
  - subst o'; refine (match_read_eq _ _ P p w Hhd Hn _ _ Hr Hb); [intro x; reflexivity |].
    apply (sall_push_anon _ _ _ (from_self _)); right; apply shr_bor_no_shr_loans.
  (* LeEndSharedLoan *)
  - inversion Hgb as [fp' w1 o0 w0 o0' Hni Hfp Hup | w0 e FR an abs_hd a_hd a_tl abs_tl Hnl]; subst.
    2: refine (match_read_eq _ _ P p w Hhd Hn _ (sall_drop_elem _ _ _ _ _ _ _ _ (from_self _)) Hr Hb); intro x; reflexivity.
    refine (match_read_write _ _ _ fp (VShrLoan l v) v [] P p w Hhd Hn Hfp Hup _ _ _ _ _ _ _ _ Hr Hb).
    + intros seg ur _; right; exists l; reflexivity.
    + intros ? ? _; exists l; reflexivity.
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
  (* LeAnonValue *)
  - refine (match_read_eq _ _ P p w Hhd Hn _ _ Hr Hb); [intro x; reflexivity |].
    apply (sall_push_anon _ _ _ (from_self _)); right; intros [dq [l [u Hd]]]; exact (bot_of_no_shr_loans _ _ _ _ Hd).
  (* LeAbsDropCoveredBorrow *)
  - refine (match_read_eq _ _ P p w Hhd Hn _ _ Hr Hb); [intro x; reflexivity |].
    apply (sall_parts _ _ _ _ _ _ (from_self _)); [intros x Hx; left; exact Hx |].
    intros x Hx; left; simpl; right; exact Hx.
  (* LeRename *)
  - exact (match_read_relabel _ _ _ P _ _ Hhd Hr Hb).
Qed.

