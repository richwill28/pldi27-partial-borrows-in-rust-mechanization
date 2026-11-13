(*! Reorganisation does not see a replacement of quiet subvalues (no
    location, no bottom) by other quiet ones of the same type: [vc L] relates
    two values equal up to such replacements [L], and every reorganisation
    step of one side is a step of the other, between related states. *)

From Stdlib Require Import List Arith Lia Relations.Relation_Operators Relations.Operators_Properties.
Require Import Mechanization.semantics.views.combined.PlusSemantics.
Require Import Mechanization.semantics.common.data.Base Mechanization.proofs.common.lib Mechanization.proofs.common.operations.CommonOperations.
Require Import Mechanization.proofs.views.combined.PlusSemantics.
Require Import Mechanization.proofs.views.symbolic.operations.ValueOperations.
Require Import Mechanization.proofs.views.invariants.RefsFit.
Require Import Mechanization.proofs.views.simulation.reorg.ReorgReorder.
Import ListNotations.

Definition quiet (v : val) : Prop := val_has_no_locs v /\ no_bottoms v.

(** The nodes a reorganisation reads or writes. *)
Definition active (v : val) : Prop :=
  (exists l u, v = VShrLoan l u) \/ (exists l t, v = VMutLoan l t) \/ (exists t bc, v = VBorrow t bc).

Lemma quiet_passive v d z : quiet v -> dp_applies d v z -> active z -> False.
Proof.
  intros [Hl Hb] Hd [(l & u & ->) | [(l & t & ->) | (t & bc & ->)]].
  - exact (Hl l (VCL _ _ _ _ Hd (IsShrLoan _ _))).
  - exact (Hl l (VCL _ _ _ _ Hd (IsMutLoan _ _))).
  - destruct bc as [q [l c | l u | k] | [l c | l u | k] b1].
    + exact (Hl l (VCL _ _ _ _ Hd (IsMutEntry _ _ (HasMutEntry _ _ _ _ _ (EntrySingle _ _))))).
    + exact (Hl l (VCL _ _ _ _ Hd (IsShrEntry _ _ (HasShrEntry _ _ _ _ _ (EntrySingle _ _))))).
    + apply Hb; right; exists d, t, (SingleBorrow q (BDead k)); split; [exact Hd | exists q, k; constructor].
    + exact (Hl l (VCL _ _ _ _ Hd (IsMutEntry _ _ (HasMutEntry _ _ _ _ _ (EntryDouble0 _ _))))).
    + exact (Hl l (VCL _ _ _ _ Hd (IsShrEntry _ _ (HasShrEntry _ _ _ _ _ (EntryDouble0 _ _))))).
    + apply Hb; right; exists d, t, (DoubleBorrow (BDead k) b1); split; [exact Hd | exists VP0, k; constructor].
Qed.

Section Congruence.

Variable L : val -> val -> Prop.
Hypothesis HL : forall x y, L x y -> quiet x /\ quiet y /\ ty_of x = ty_of y.

Inductive vc : val -> val -> Prop :=
  | VcRefl x : vc x x
  | VcLeaf x y : L x y -> vc x y
  | VcPair a a' b b' : vc a a' -> vc b b' -> vc (VPair a b) (VPair a' b')
  | VcLeft a a' t : vc a a' -> vc (VLeft a t) (VLeft a' t)
  | VcRight t a a' : vc a a' -> vc (VRight t a) (VRight t a')
  | VcLoan l a a' : vc a a' -> vc (VShrLoan l a) (VShrLoan l a')
  | VcBor t bc bc' : cc bc bc' -> vc (VBorrow t bc) (VBorrow t bc')
with ec : borrow_entry -> borrow_entry -> Prop :=
  | EcRefl b : ec b b
  | EcMut l c c' : vc c c' -> ec (BMut l c) (BMut l c')
with cc : borrow_content -> borrow_content -> Prop :=
  | CcSingle q b b' : ec b b' -> cc (SingleBorrow q b) (SingleBorrow q b')
  | CcDouble b0 b0' b1 b1' : ec b0 b0' -> ec b1 b1' -> cc (DoubleBorrow b0 b1) (DoubleBorrow b0' b1').

Scheme vc_mut := Induction for vc Sort Prop
  with ec_mut := Induction for ec Sort Prop
  with cc_mut := Induction for cc Sort Prop.

Lemma ec_mode b b' : ec b b' -> entry_mode b = entry_mode b'.
Proof. destruct 1; reflexivity. Qed.

Lemma cc_view bc bc' : cc bc bc' -> view_of bc = view_of bc'.
Proof. destruct 1; simpl; rewrite ?(ec_mode _ _ H), ?(ec_mode _ _ H0); reflexivity. Qed.

Lemma vc_ty x y : vc x y -> ty_of x = ty_of y.
Proof.
  induction 1; simpl; try congruence; [exact (proj2 (proj2 (HL _ _ H))) | rewrite (cc_view _ _ H); reflexivity].
Qed.

Lemma cc_vp bc bc' q b' : cc bc bc' -> vp_applies q bc' b' -> exists b, vp_applies q bc b /\ ec b b'.
Proof. destruct 1; intro Hv; inversion Hv; subst; eexists; split; (constructor || eassumption). Qed.

Lemma cc_vp_l bc bc' q b : cc bc bc' -> vp_applies q bc b -> exists b', vp_applies q bc' b' /\ ec b b'.
Proof. destruct 1; intro Hv; inversion Hv; subst; eexists; split; (constructor || eassumption). Qed.

Lemma ec_mut_r b l c' : ec b (BMut l c') -> exists c, b = BMut l c /\ vc c c'.
Proof. inversion 1; subst; eexists; split; [reflexivity | constructor | reflexivity | assumption]. Qed.

Lemma ec_mut_l b' l c : ec (BMut l c) b' -> exists c', b' = BMut l c' /\ vc c c'.
Proof. inversion 1; subst; eexists; split; [reflexivity | constructor | reflexivity | assumption]. Qed.

Lemma ec_other b b' : ec b b' -> (forall l c, b' <> BMut l c) -> b = b'.
Proof. destruct 1 as [b | l c c' Hv]; intro Hn; [reflexivity | exfalso; exact (Hn l c' eq_refl)]. Qed.

Lemma ec_other_l b b' : ec b b' -> (forall l c, b <> BMut l c) -> b = b'.
Proof. destruct 1 as [b | l c c' Hv]; intro Hn; [reflexivity | exfalso; exact (Hn l c eq_refl)]. Qed.

Lemma cc_refl bc : cc bc bc.
Proof. destruct bc; constructor; constructor. Qed.

Lemma cc_update bc bc' q b0' b1 b1' bc1' :
  cc bc bc' -> vp_applies q bc' b0' -> borrow_updates q bc' b1' bc1' -> ec b1 b1' ->
  exists bc1, borrow_updates q bc b1 bc1 /\ cc bc1 bc1'.
Proof.
  intros Hc Hv Hu He; destruct Hu; inversion Hc; subst; eexists; split; constructor; assumption.
Qed.

Lemma cc_dead bc bc' : cc bc bc' -> all_dead bc' = true -> bc = bc'.
Proof.
  destruct 1 as [q b b' H | b0 b0' b1 b1' H0 H1]; simpl; intro Ha.
  - rewrite (ec_other _ _ H); [reflexivity | intros l c ->; discriminate Ha].
  - apply andb_prop in Ha as [Ha0 Ha1].
    rewrite (ec_other _ _ H0), (ec_other _ _ H1); [reflexivity | intros l c ->; discriminate Ha1 | intros l c ->; discriminate Ha0].
Qed.

Lemma vc_leaf_quiet x y : L x y -> quiet y.
Proof. intro H; exact (proj1 (proj2 (HL _ _ H))). Qed.

(** The right side's active node at [d] has a related node at [d] on the left. *)
Lemma vc_at x y d z : vc x y -> dp_applies d y z -> active z -> exists z', dp_applies d x z' /\ vc z' z.
Proof.
  intros H Hd; revert x H; induction Hd as [v | v0 v1 v dp Hd IH | v0 v1 v dp Hd IH | v0 v t dp Hd IH | v0 v t dp Hd IH
                                          | v0 v l dp Hd IH | t bc q l v0 v dp He Hd IH]; intros x H Ha.
  1: exists x; split; [constructor | exact H].
  all: inversion H as [| x0 y0 HLx | a a' b b' Ha' Hb' | a a' t' Ha' | t' a a' Ha' | l' a a' Ha' | t' bc0 bc' Hc]; subst;
    try (exfalso; refine (quiet_passive _ _ _ (vc_leaf_quiet _ _ HLx) _ Ha); econstructor; eassumption).
  all: try (destruct (IH _ (VcRefl _) Ha) as (z' & Hz & Hv); exists z'; split; [econstructor; eassumption | exact Hv]).
  all: try (destruct (IH _ Ha' Ha) as (z' & Hz & Hv); exists z'; split; [econstructor; eassumption | exact Hv]).
  all: try (destruct (IH _ Hb' Ha) as (z' & Hz & Hv); exists z'; split; [econstructor; eassumption | exact Hv]).
  destruct (cc_vp _ _ _ _ Hc He) as (b & Hb & Heb); destruct (ec_mut_r _ _ _ Heb) as (c & -> & Hcv).
  destruct (IH _ Hcv Ha) as (z' & Hz & Hv); exists z'; split; [econstructor; eassumption | exact Hv].
Qed.

(** The right side's update at an active node is one of the left side. *)
Lemma vc_updates x y d z w w' y' :
  vc x y -> dp_applies d y z -> active z -> val_updates d y w' y' -> vc w w' -> exists x', val_updates d x w x' /\ vc x' y'.
Proof.
  intros H Hd Ha Hu; revert x z H Hd Ha.
  induction Hu as [v w0 Ht | v w0 v' t pi Hu IH | v w0 v' t pi Hu IH | v0 v1 w0 v0' pi Hu IH | v0 v1 w0 v1' pi Hu IH
                  | v w0 v' l pi Hu IH | t bc bc_new q pi l v_old w0 v_new He Hu IH Hb]; intros x z H Hd Ha Hw.
  1: exists w; split; [constructor; rewrite (vc_ty _ _ Hw), Ht; symmetry; exact (vc_ty _ _ H) | exact Hw].
  all: inversion Hd; subst.
  all: inversion H as [| x0 y0 HLx | a a' b b' Ha' Hb' | a a' t' Ha' | t' a a' Ha' | l' a a' Ha' | t' bc0 bc' Hc]; subst;
    try (exfalso; refine (quiet_passive _ _ _ (vc_leaf_quiet _ _ HLx) _ Ha); econstructor; eassumption).
  all: try (destruct (IH _ _ (VcRefl _) ltac:(eassumption) Ha Hw) as (x' & Hx & Hv); eexists; split;
             [econstructor; exact Hx | first [apply VcPair | apply VcLeft | apply VcRight | apply VcLoan]; first [exact Hv | apply VcRefl]]).
  all: try (destruct (IH _ _ Ha' ltac:(eassumption) Ha Hw) as (x' & Hx & Hv); eexists; split;
             [econstructor; exact Hx | first [apply VcPair | apply VcLeft | apply VcRight | apply VcLoan]; first [exact Hv | exact Hb' | apply VcRefl]]).
  all: try (destruct (IH _ _ Hb' ltac:(eassumption) Ha Hw) as (x' & Hx & Hv); eexists; split;
             [econstructor; exact Hx | first [apply VcPair | apply VcLeft | apply VcRight | apply VcLoan]; first [exact Hv | exact Ha' | apply VcRefl]]).
  all: match goal with He : vp_applies ?q ?bc (BMut ?l ?vo), H5 : vp_applies ?q ?bc (BMut ?l0 ?v0), H6 : dp_applies ?pi ?v0 _ |- _ =>
         pose proof (vp_applies_det _ _ _ _ He H5) as E; injection E as <- <-; rename H6 into Hdo end.
  1: { destruct (IH _ _ (VcRefl _) Hdo Ha Hw) as (x' & Hx & Hv).
       destruct (cc_update bc bc q _ (BMut l x') (BMut l v_new) bc_new (cc_refl bc) He Hb (EcMut _ _ _ Hv)) as (bc1 & Hb1 & Hc1).
       exists (VBorrow t bc1); split; [exact (VUnbor _ _ _ _ _ _ _ _ _ He Hx Hb1) | apply VcBor; exact Hc1]. }
  destruct (cc_vp _ _ _ _ Hc He) as (b & Hb0 & Heb); destruct (ec_mut_r _ _ _ Heb) as (c & -> & Hcv).
  destruct (IH _ _ Hcv Hdo Ha Hw) as (x' & Hx & Hv).
  destruct (cc_update bc0 bc q _ (BMut l x') (BMut l v_new) bc_new Hc He Hb (EcMut _ _ _ Hv)) as (bc1 & Hb1 & Hc1).
  exists (VBorrow t bc1); split; [exact (VUnbor _ _ _ _ _ _ _ _ _ Hb0 Hx Hb1) | apply VcBor; exact Hc1].
Qed.

Lemma vc_loan_r z l u : vc z (VShrLoan l u) -> exists u', z = VShrLoan l u' /\ vc u' u.
Proof.
  inversion 1 as [| x0 y0 HLx | | | | l' a a' Ha | ]; subst; [eexists; split; [reflexivity | constructor] | | eexists; split; [reflexivity | exact Ha]].
  exfalso; refine (quiet_passive _ [] _ (vc_leaf_quiet _ _ HLx) (DPNil _) _); left; eauto.
Qed.

Lemma vc_mutloan_r z l t : vc z (VMutLoan l t) -> z = VMutLoan l t.
Proof.
  inversion 1 as [| x0 y0 HLx | | | | | ]; subst; [reflexivity |].
  exfalso; refine (quiet_passive _ [] _ (vc_leaf_quiet _ _ HLx) (DPNil _) _); right; left; eauto.
Qed.

Lemma vc_bor_r z t bc : vc z (VBorrow t bc) -> exists bc0, z = VBorrow t bc0 /\ cc bc0 bc.
Proof.
  inversion 1 as [| x0 y0 HLx | | | | | t' bc0 bc' Hc]; subst; [eexists; split; [reflexivity | apply cc_refl] | | eexists; split; [reflexivity | exact Hc]].
  exfalso; refine (quiet_passive _ [] _ (vc_leaf_quiet _ _ HLx) (DPNil _) _); right; right; eauto.
Qed.

Lemma vc_leaf_l x y : L x y -> quiet x.
Proof. intro H; exact (proj1 (HL _ _ H)). Qed.

Lemma vc_loan_l z l u : vc (VShrLoan l u) z -> exists u', z = VShrLoan l u' /\ vc u u'.
Proof.
  inversion 1 as [| x0 y0 HLx | | | | l' a a' Ha | ]; subst; [eexists; split; [reflexivity | constructor] | | eexists; split; [reflexivity | exact Ha]].
  exfalso; refine (quiet_passive _ [] _ (vc_leaf_l _ _ HLx) (DPNil _) _); left; eauto.
Qed.

Lemma vc_mutloan_l z l t : vc (VMutLoan l t) z -> z = VMutLoan l t.
Proof.
  inversion 1 as [| x0 y0 HLx | | | | | ]; subst; [reflexivity |].
  exfalso; refine (quiet_passive _ [] _ (vc_leaf_l _ _ HLx) (DPNil _) _); right; left; eauto.
Qed.

Lemma vc_bor_l z t bc : vc (VBorrow t bc) z -> exists bc', z = VBorrow t bc' /\ cc bc bc'.
Proof.
  inversion 1 as [| x0 y0 HLx | | | | | t' bc0 bc' Hc]; subst; [eexists; split; [reflexivity | apply cc_refl] | | eexists; split; [reflexivity | exact Hc]].
  exfalso; refine (quiet_passive _ [] _ (vc_leaf_l _ _ HLx) (DPNil _) _); right; right; eauto.
Qed.

Lemma vc_write x a b d x' : dp_applies d x a -> L a b -> val_updates d x b x' -> vc x x'.
Proof.
  intros Hd HLab Hu; revert Hd; induction Hu as [v w0 Ht | v w0 v' t pi Hu IH | v w0 v' t pi Hu IH | v0 v1 w0 v0' pi Hu IH | v0 v1 w0 v1' pi Hu IH
                                                  | v w0 v' l pi Hu IH | t bc bc_new q pi l v_old w0 v_new He Hu IH Hb]; intro Hd;
    inversion Hd; subst.
  - apply VcLeaf; exact HLab.
  - apply VcLeft; eauto.
  - apply VcRight; eauto.
  - apply VcPair; [eauto | apply VcRefl].
  - apply VcPair; [apply VcRefl | eauto].
  - apply VcLoan; eauto.
  - match goal with H5 : vp_applies q bc (BMut ?l0 ?v0) |- _ =>
      pose proof (vp_applies_det _ _ _ _ He H5) as E; injection E as <- <- end.
    apply VcBor; inversion Hb; subst; inversion He; subst; constructor; try apply EcRefl; apply EcMut; eauto.
Qed.

End Congruence.

Definition flipr (L : val -> val -> Prop) : val -> val -> Prop := fun a b => L b a.

Lemma vc_flip L x y : vc L x y -> vc (flipr L) y x.
Proof.
  apply (vc_mut L (fun x y _ => vc (flipr L) y x) (fun b b' _ => ec (flipr L) b' b) (fun bc bc' _ => cc (flipr L) bc' bc));
    intros; first [apply VcRefl | apply EcRefl | apply VcPair; assumption | apply VcLeft; assumption | apply VcRight; assumption
                   | apply VcLoan; assumption | apply VcBor; assumption | apply EcMut; assumption | apply CcSingle; assumption
                   | apply CcDouble; assumption | apply VcLeaf; assumption].
Qed.

Lemma vc_unflip L x y : vc (flipr L) y x -> vc L x y.
Proof. intro H; exact (vc_flip (flipr L) y x H). Qed.

Section States.

Variable L : val -> val -> Prop.
Hypothesis HL : forall x y, L x y -> quiet x /\ quiet y /\ ty_of x = ty_of y.

Lemma HLf : forall x y, flipr L x y -> quiet x /\ quiet y /\ ty_of x = ty_of y.
Proof. intros x y H; destruct (HL _ _ H) as (A & B & C); split; [exact B | split; [exact A | symmetry; exact C]]. Qed.

Lemma vc_at_l x y d z' : vc L x y -> dp_applies d x z' -> active z' -> exists z, dp_applies d y z /\ vc L z' z.
Proof.
  intros H Hd Ha; destruct (vc_at (flipr L) HLf y x d z' (vc_flip _ _ _ H) Hd Ha) as (z & Hz & Hv).
  exists z; split; [exact Hz | exact (vc_unflip _ _ _ Hv)].
Qed.

Lemma vc_borrow_loan x y l : vc L x y -> is_borrow_loan l x -> is_borrow_loan l y.
Proof.
  intros H Hb; inversion Hb as [l' x' Hm | l' x' Hs | l' t | l' u]; subst.
  - inversion Hm as [? t bc q c Hv]; subst; destruct (vc_bor_l L HL _ _ _ H) as (bc' & -> & Hc).
    destruct (cc_vp_l _ _ _ _ _ Hc Hv) as (b' & Hv' & Heb); destruct (ec_mut_l _ _ _ _ Heb) as (c' & -> & _).
    apply IsMutEntry; econstructor; exact Hv'.
  - inversion Hs as [? t bc q u Hv]; subst; destruct (vc_bor_l L HL _ _ _ H) as (bc' & -> & Hc).
    destruct (cc_vp_l _ _ _ _ _ Hc Hv) as (b' & Hv' & Heb); rewrite <- (ec_other_l _ _ _ Heb) in Hv' by discriminate.
    apply IsShrEntry; econstructor; exact Hv'.
  - rewrite (vc_mutloan_l L HL _ _ _ H); apply IsMutLoan.
  - destruct (vc_loan_l L HL _ _ _ H) as (u' & -> & _); apply IsShrLoan.
Qed.

Lemma borrow_loan_active l x : is_borrow_loan l x -> active x.
Proof. destruct 1 as [l' x' Hm | l' x' Hs | | ]; [inversion Hm | inversion Hs | right; left | left]; subst; eauto; right; right; eauto. Qed.

Lemma vc_no_locs x y : vc L x y -> val_has_no_locs y -> val_has_no_locs x.
Proof.
  intros H Hn l Hc; inversion Hc as [? d ? sv Hd Hb]; subst.
  destruct (vc_at_l _ _ _ _ H Hd (borrow_loan_active _ _ Hb)) as (z & Hz & Hv).
  exact (Hn l (VCL _ _ _ _ Hz (vc_borrow_loan _ _ _ Hv Hb))).
Qed.

Lemma vc_no_loans x y : vc L x y -> no_loans y -> no_loans x.
Proof.
  intros H [Hm Hs]; split.
  - intros (d & l & t & Hd); destruct (vc_at_l _ _ _ _ H Hd ltac:(right; left; eauto)) as (z & Hz & Hv).
    rewrite (vc_mutloan_l L HL _ _ _ Hv) in Hz; apply Hm; exists d, l, t; exact Hz.
  - intros (d & l & u & Hd); destruct (vc_at_l _ _ _ _ H Hd ltac:(left; eauto)) as (z & Hz & Hv).
    destruct (vc_loan_l L HL _ _ _ Hv) as (u' & -> & _); apply Hs; exists d, l, u'; exact Hz.
Qed.

Definition fc (f f' : frame) : Prop := vc L (locv f) (locv f') /\ vc L (inv f) (inv f') /\ vc L (retv f) (retv f').

Definition sc (s m : state) : Prop :=
  Forall2 fc (frames s) (frames m) /\ Forall2 (vc L) (anons s) (anons m) /\ Forall2 (Forall2 (vc L)) (abs s) (abs m).

Lemma fc_get f f' x : fc f f' -> vc L (frame_get x f) (frame_get x f').
Proof. intros (A & B & C); destruct x; assumption. Qed.

Lemma fc_set f f' x w w' : fc f f' -> vc L w w' -> fc (frame_set x w f) (frame_set x w' f').
Proof. intros (A & B & C) Hw; destruct x; repeat split; simpl; assumption. Qed.

Lemma sc_get s m va y : sc s m -> state_get_va va m = Some y -> exists x, state_get_va va s = Some x /\ vc L x y.
Proof.
  intros (Hf & Ha & Hb) Hg; destruct va as [n x | n | r i]; simpl in *.
  - destruct (nth_error (frames m) n) as [f' |] eqn:E; [| discriminate]; injection Hg as <-.
    destruct (Forall2_nth_error_r _ _ _ _ _ Hf E) as (f & Ef & Hff); exists (frame_get x f); rewrite Ef; split; [reflexivity | exact (fc_get _ _ _ Hff)].
  - exact (Forall2_nth_error_r _ _ _ _ _ Ha Hg).
  - unfold get_abs in *; destruct (nth_error (abs m) r) as [A' |] eqn:E; [| discriminate].
    destruct (Forall2_nth_error_r _ _ _ _ _ Hb E) as (A & EA & HA).
    match goal with |- context [match ?t with _ => _ end] => replace t with (Some A) by (symmetry; exact EA) end.
    exact (Forall2_nth_error_r _ _ _ _ _ HA Hg).
Qed.

Lemma sc_get_l s m va x : sc s m -> state_get_va va s = Some x -> exists y, state_get_va va m = Some y /\ vc L x y.
Proof.
  intros (Hf & Ha & Hb) Hg; destruct va as [n x' | n | r i]; simpl in *.
  - destruct (nth_error (frames s) n) as [f |] eqn:E; [| discriminate]; injection Hg as <-.
    destruct (Forall2_nth_error_l _ _ _ _ _ Hf E) as (f' & Ef & Hff); exists (frame_get x' f'); rewrite Ef; split; [reflexivity | exact (fc_get _ _ _ Hff)].
  - exact (Forall2_nth_error_l _ _ _ _ _ Ha Hg).
  - unfold get_abs in *; destruct (nth_error (abs s) r) as [A |] eqn:E; [| discriminate].
    destruct (Forall2_nth_error_l _ _ _ _ _ Hb E) as (A' & EA & HA).
    match goal with |- context [match ?t with _ => _ end] => replace t with (Some A') by (symmetry; exact EA) end.
    exact (Forall2_nth_error_l _ _ _ _ _ HA Hg).
Qed.

Lemma sc_set s m va w w' : sc s m -> state_get_va va s <> None -> vc L w w' -> sc (state_set_fun va w s) (state_set_fun va w' m).
Proof.
  intros (Hf & Ha & Hb) Hg Hw; destruct va as [n x | n | r i]; simpl in *.
  - destruct (nth_error (frames s) n) as [f |] eqn:E; [| exfalso; exact (Hg eq_refl)].
    destruct (Forall2_nth_error_l _ _ _ _ _ Hf E) as (f' & Ef & Hff); rewrite Ef.
    repeat split; simpl; try assumption; apply Forall2_list_set; [exact Hf | exact (fc_set _ _ _ _ _ Hff Hw)].
  - repeat split; simpl; try assumption; apply Forall2_list_set; assumption.
  - unfold get_abs in Hg; destruct (nth_error (abs s) r) as [A |] eqn:E; [| exfalso; exact (Hg eq_refl)].
    destruct (Forall2_nth_error_l _ _ _ _ _ Hb E) as (A' & EA & HA).
    match goal with |- context [match ?t with _ => _ end] => replace t with (Some A') by (symmetry; exact EA) end.
    repeat split; simpl; try assumption; apply Forall2_list_set; [exact Hb | apply Forall2_list_set; assumption].
Qed.

Lemma sc_fp s m va d z : sc s m -> fp_applies (va, d) m z -> active z -> exists z', fp_applies (va, d) s z' /\ vc L z' z.
Proof.
  intros H (y & Hg & Hd) Ha; simpl in *; destruct (sc_get _ _ _ _ H Hg) as (x & Hx & Hv).
  destruct (vc_at L HL _ _ _ _ Hv Hd Ha) as (z' & Hz & Hv'); exists z'; split; [exists x; split; assumption | exact Hv'].
Qed.

Lemma sc_fp_l s m va d z' : sc s m -> fp_applies (va, d) s z' -> active z' -> exists z, fp_applies (va, d) m z /\ vc L z' z.
Proof.
  intros H (x & Hg & Hd) Ha; simpl in *; destruct (sc_get_l _ _ _ _ H Hg) as (y & Hy & Hv).
  destruct (vc_at_l _ _ _ _ Hv Hd Ha) as (z & Hz & Hv'); exists z; split; [exists y; split; assumption | exact Hv'].
Qed.

Lemma sc_updates s m va d z w w' m' :
  sc s m -> fp_applies (va, d) m z -> active z -> state_updates (va, d) m w' m' -> vc L w w' ->
  exists s', state_updates (va, d) s w s' /\ sc s' m'.
Proof.
  intros H (y0 & Hg0 & Hd) Ha (y & y' & Hg & Hu & Hs) Hw; simpl in *; rewrite Hg in Hg0; injection Hg0 as <-.
  destruct (sc_get _ _ _ _ H Hg) as (x & Hx & Hv); destruct (vc_updates L HL _ _ _ _ _ _ _ Hv Hd Ha Hu Hw) as (x' & Hu' & Hv').
  rewrite (state_set_va_fun _ _ _ _ Hs); exists (state_set_fun va x' s); split.
  - exists x, x'; simpl; split; [exact Hx | split; [exact Hu' | apply state_set_fun_va; rewrite Hx; discriminate]].
  - apply sc_set; [exact H | rewrite Hx; discriminate | exact Hv'].
Qed.

Lemma sc_updates_entry s m va d q b1 b1' m' :
  sc s m -> state_updates_entry (va, (d, q)) m b1' m' -> ec L b1 b1' -> exists s', state_updates_entry (va, (d, q)) s b1 s' /\ sc s' m'.
Proof.
  intros H (y & y' & Hg & (t & bc & bc' & Hd & Hb & Hu) & Hs) He; simpl in *.
  destruct (sc_get _ _ _ _ H Hg) as (x & Hx & Hv).
  destruct (vc_at L HL _ _ _ _ Hv Hd ltac:(right; right; eauto)) as (z & Hz & Hvz); destruct (vc_bor_r L HL _ _ _ Hvz) as (bc0 & -> & Hc).
  destruct (borrow_updates_old _ _ _ _ Hb) as (b0 & Hb0).
  destruct (cc_update L _ _ _ _ _ _ _ Hc Hb0 Hb He) as (bc1 & Hb1 & Hc1).
  destruct (vc_updates L HL _ _ _ _ (VBorrow t bc1) _ _ Hv Hd ltac:(right; right; eauto) Hu (VcBor _ _ _ _ Hc1)) as (x' & Hu' & Hv').
  rewrite (state_set_va_fun _ _ _ _ Hs); exists (state_set_fun va x' s); split.
  - exists x, x'; simpl; split; [exact Hx | split; [exists t, bc0, bc1; split; [exact Hz | split; assumption] | apply state_set_fun_va; rewrite Hx; discriminate]].
  - apply sc_set; [exact H | rewrite Hx; discriminate | exact Hv'].
Qed.

Lemma sc_fea s m va d q b' : sc s m -> fea_applies (va, (d, q)) m b' -> exists b, fea_applies (va, (d, q)) s b /\ ec L b b'.
Proof.
  intros H (y & Hg & (t & bc & Hd & Hv)); simpl in *.
  destruct (sc_get _ _ _ _ H Hg) as (x & Hx & Hvx).
  destruct (vc_at L HL _ _ _ _ Hvx Hd ltac:(right; right; eauto)) as (z & Hz & Hvz); destruct (vc_bor_r L HL _ _ _ Hvz) as (bc0 & -> & Hc).
  destruct (cc_vp L _ _ _ _ Hc Hv) as (b & Hb & Heb); exists b; split; [exists x; split; [exact Hx | exists t, bc0; split; assumption] | exact Heb].
Qed.

Lemma sc_give_back s m fp y z w w' m' :
  sc s m -> fp_applies fp s y -> active z -> give_back fp z m w' m' -> vc L w w' -> exists s', give_back fp y s w s' /\ sc s' m'.
Proof.
  intros H Hy Ha Hg Hw; destruct Hg as [[va d] z o v o' Hn Hf Hu | v e FR an ahd ahd' atl abtl Hnl].
  - destruct (sc_updates _ _ _ _ _ _ _ _ H Hf Ha Hu Hw) as (s' & Hu' & H'); exists s'; split; [apply GiveBackInPlace; assumption | exact H'].
  - destruct s as [fr0 an0 ab0]; destruct H as (Hf0 & Ha0 & Hb0); simpl in *.
    apply Forall2_app_inv_r in Hb0 as (l1 & l2 & H1 & H2 & ->).
    inversion H2 as [| A ? l2' ? HA Htl]; subst.
    apply Forall2_app_inv_r in HA as (k1 & k2 & K1 & K2 & ->); inversion K2 as [| e0 ? k2' ? He0 Ktl]; subst.
    pose proof (Forall2_length H1) as E1; pose proof (Forall2_length K1) as E2.
    exists {| frames := fr0; anons := an0; abs := l1 ++ [k1 ++ k2'] ++ l2' |}; split.
    + pose proof (GiveBackAbs w e0 fr0 an0 l1 k1 k2' l2' (vc_no_locs _ _ Hw Hnl)) as Hg0.
      rewrite <- E1, <- E2 in *; rewrite (fp_applies_det _ _ _ _ Hy (give_back_applies _ _ _ _ _ Hg0)); exact Hg0.
    + repeat split; simpl; try assumption; apply Forall2_app; [exact H1 | constructor; [apply Forall2_app; assumption | exact Htl]].
Qed.

Lemma sc_end a a' res' : Forall2 (vc L) a a' -> end_abstraction a' res' -> exists res, end_abstraction a res /\ Forall2 (vc L) res res'.
Proof.
  intros H He; revert a H; induction He as [| x' y' a' res' Hxy He IH]; intros a H; inversion H as [| x ? a0 ? Hx Ha]; subst.
  - exists []; split; constructor.
  - destruct (IH _ Ha) as (res & Hres & Hr); exists (y' :: res); split; [constructor; [| exact Hres] | constructor; [apply VcRefl | exact Hr]].
    destruct Hxy as [t b' b2 Hb]; destruct (vc_bor_r L HL _ _ _ Hx) as (bc0 & -> & Hc).
    inversion Hc as [q b ? Heb |]; subst.
    destruct Hb as [l v Hn | l t0].
    + destruct (ec_mut_r L _ _ _ Heb) as (c & -> & Hcv); rewrite <- (vc_ty L HL _ _ Hcv).
      constructor; constructor; exact (vc_no_locs _ _ Hcv Hn).
    + rewrite (ec_other L _ _ Heb) by discriminate; constructor; constructor.
Qed.

Lemma has_shr_entry_vc x y l : vc L x y -> has_shr_entry l x -> has_shr_entry l y.
Proof.
  intros H Hs; inversion Hs as [? t bc q u Hv]; subst; destruct (vc_bor_l L HL _ _ _ H) as (bc' & -> & Hc).
  destruct (cc_vp_l _ _ _ _ _ Hc Hv) as (b' & Hv' & Heb); rewrite <- (ec_other_l _ _ _ Heb) in Hv' by discriminate.
  econstructor; exact Hv'.
Qed.

Lemma sc_step s m m' : sc s m -> env_reorg m m' -> exists s', env_reorg s s' /\ sc s' m'.
Proof.
  intros H Hr; destruct Hr as [l v [va d] o o' Hnb Hg | o o' [va [d q]] l u Hnbv Hna Hb Hl Hu
                              | o o1 o2 [va [d q]] [ova od] l v t' Hnbv Hna Hb Hnl Hu Hg | o o' [va d] t bc Hf Had Hu
                              | a res hd tl an fr He].
  - pose proof (give_back_applies _ _ _ _ _ Hg) as Hf.
    destruct (sc_fp _ _ _ _ _ H Hf ltac:(left; eauto)) as (z & Hz & Hv); destruct (vc_loan_r L HL _ _ _ Hv) as (u' & -> & Hu').
    destruct (sc_give_back _ _ _ _ _ _ _ _ H Hz ltac:(left; eauto) Hg Hu') as (s' & Hg' & H'); exists s'; split; [| exact H'].
    apply (ReorgEndShrLoan l u' (va, d)); [| exact Hg'].
    intro Hc; apply Hnb; inversion Hc as [? ? [va' d'] sv Hf' Hs]; subst.
    destruct (sc_fp_l _ _ _ _ _ H Hf' ltac:(inversion Hs; right; right; eauto)) as (z' & Hz' & Hv'); exact (SCSB _ _ _ _ Hz' (has_shr_entry_vc _ _ _ Hv' Hs)).
  - destruct (sc_fea _ _ _ _ _ _ H Hb) as (b & Hb' & Heb); rewrite (ec_other L _ _ Heb) in Hb' by discriminate.
    destruct (sc_updates_entry _ _ _ _ _ _ _ _ H Hu (EcRefl _ _)) as (s' & Hu' & H'); exists s'; split; [| exact H'].
    apply (ReorgEndShrEntry _ _ (va, (d, q)) l u Hnbv Hna Hb'); [| exact Hu'].
    inversion Hl as [? ? [va' d'] sv Hf' Hs]; subst; inversion Hs; subst.
    destruct (sc_fp _ _ _ _ _ H Hf' ltac:(left; eauto)) as (z & Hz & Hv); destruct (vc_loan_r L HL _ _ _ Hv) as (w & -> & _).
    exact (SCSL _ _ _ _ Hz (IsShrLoan_ _ _)).
  - destruct (sc_fea _ _ _ _ _ _ H Hb) as (b & Hb' & Heb); destruct (ec_mut_r L _ _ _ Heb) as (c & -> & Hcv).
    destruct (sc_updates_entry _ _ _ _ _ _ _ _ H Hu (EcRefl _ _)) as (s1 & Hu' & H1).
    pose proof (give_back_applies _ _ _ _ _ Hg) as Ho.
    destruct (sc_fp _ _ _ _ _ H1 Ho ltac:(right; left; eauto)) as (z & Hz & Hv); rewrite (vc_mutloan_r L HL _ _ _ Hv) in Hz.
    destruct (sc_give_back _ _ _ _ _ _ _ _ H1 Hz ltac:(right; left; eauto) Hg Hcv) as (s2 & Hg' & H2); exists s2; split; [| exact H2].
    exact (ReorgEndMutEntry _ _ _ (va, (d, q)) (ova, od) l c t' Hnbv Hna Hb' (vc_no_loans _ _ Hcv Hnl) Hu' Hg').
  - destruct (sc_fp _ _ _ _ _ H Hf ltac:(right; right; eauto)) as (z & Hz & Hv); destruct (vc_bor_r L HL _ _ _ Hv) as (bc0 & -> & Hc).
    rewrite (cc_dead L _ _ Hc Had) in Hz.
    destruct (sc_updates _ _ _ _ _ _ _ _ H Hf ltac:(right; right; eauto) Hu (VcRefl _ _)) as (s' & Hu' & H'); exists s'; split; [| exact H'].
    exact (ReorgDropDead _ _ (va, d) t bc Hz Had Hu').
  - destruct s as [fr0 an0 ab0]; destruct H as (Hf0 & Ha0 & Hb0); simpl in *.
    apply Forall2_app_inv_r in Hb0 as (l1 & l2 & H1 & H2 & ->); inversion H2 as [| a0 ? l2' ? Ha Htl]; subst.
    destruct (sc_end _ _ _ Ha He) as (res0 & He0 & Hr).
    exists {| frames := fr0; abs := l1 ++ l2'; anons := res0 ++ an0 |}; split.
    + exact (ReorgEndAbstraction a0 res0 l1 l2' an0 fr0 He0).
    + repeat split; simpl; [exact Hf0 | apply Forall2_app; assumption | apply Forall2_app; assumption].
Qed.

Lemma sc_runs s m out : sc s m -> runs m out -> exists s', runs s s' /\ sc s' out.
Proof.
  intros H Hr; revert s H; induction Hr as [m m' Hm | m | m k out _ IH1 _ IH2]; intros s H.
  - destruct (sc_step _ _ _ H Hm) as (s' & Hs & H'); exists s'; split; [apply rt_step; exact Hs | exact H'].
  - exists s; split; [apply rt_refl | exact H].
  - destruct (IH1 _ H) as (s1 & R1 & H1); destruct (IH2 _ H1) as (s2 & R2 & H2); exists s2; split; [exact (rt_trans _ _ _ _ _ R1 R2) | exact H2].
Qed.

End States.
