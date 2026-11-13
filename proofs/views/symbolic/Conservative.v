Require Import Mechanization.semantics.views.symbolic.SymbolicSemantics.
Require Import Mechanization.proofs.views.symbolic.operations.ValueOperations.
Require Import Mechanization.proofs.views.spec.FromVanillaSym.
Require Import Mechanization.proofs.views.symbolic.Compatible.
Require Import Mechanization.proofs.views.symbolic.RefinementCompatible.
Require Import Mechanization.proofs.views.symbolic.RefinementConservative.
Require Import Mechanization.proofs.views.symbolic.SymbolicSemantics.
Require Import Mechanization.semantics.common.data.Base Mechanization.proofs.common.lib Mechanization.proofs.common.operations.CommonOperations.
Require Import Mechanization.proofs.common.syntax.Syntax Mechanization.proofs.common.operations.CommonOperations.
Require Mechanization.proofs.views.spec.FromVanilla.
From Stdlib Require Import List Relations Permutation Bool.
Import ListNotations.

(** * Values up to dead references *)

Lemma val_rel_to (w : SV.val) : val_rel w (val_to w).
Proof. induction w; simpl; constructor; assumption. Qed.

Lemma val_rel_ty (w : SV.val) (v : val) : val_rel w v -> ty_of v = ty_to (SP.ty_of w).
Proof.
  induction 1; simpl; try reflexivity;
    try (rewrite IHval_rel; reflexivity); rewrite IHval_rel1, IHval_rel2; reflexivity.
Qed.

Lemma val_rel_to_inv (w x : SV.val) : val_rel w (val_to x) -> w = x.
Proof.
  revert w; induction x; intros w H; simpl in H; inversion H; subst; f_equal; auto using ty_to_inj.
Qed.

Lemma val_rel_pair (w : SV.val) (a' b' : val) :
  val_rel w (VPair a' b') -> exists a b, w = SV.VPair a b /\ val_rel a a' /\ val_rel b b'.
Proof. intro H; inversion H; subst; eauto. Qed.

Lemma val_rel_left (w : SV.val) (v' : val) (t : ty) :
  val_rel w (VLeft v' t) -> exists w' t0, w = SV.VLeft w' t0 /\ val_rel w' v' /\ t = ty_to t0.
Proof. intro H; inversion H; subst; eauto. Qed.

Lemma val_rel_right (w : SV.val) (v' : val) (t : ty) :
  val_rel w (VRight t v') -> exists w' t0, w = SV.VRight t0 w' /\ val_rel w' v' /\ t = ty_to t0.
Proof. intro H; inversion H; subst; eauto. Qed.

Lemma val_rel_shr_loan (w : SV.val) (l : loc) (v' : val) :
  val_rel w (VShrLoan l v') -> exists w', w = SV.VShrLoan l w' /\ val_rel w' v'.
Proof. intro H; inversion H; subst; eauto. Qed.

Lemma val_rel_mut_loan (w : SV.val) (l : loc) (t : ty) :
  val_rel w (VMutLoan l t) -> exists t0, w = SV.VMutLoan l t0 /\ t = ty_to t0.
Proof. intro H; inversion H; subst; eauto. Qed.

Lemma val_rel_symbolic (w : SV.val) (t : ty) :
  val_rel w (VSymbolic t) -> exists t0, w = SV.VSymbolic t0 /\ t = ty_to t0.
Proof. intro H; inversion H; subst; eauto. Qed.

Lemma val_rel_borrow (w : SV.val) (t : ty) (bc : borrow_content) :
  val_rel w (VBorrow t bc) ->
  (exists l u u', w = SV.VMutBor l u /\ t = ty_to (SP.ty_of u) /\
     bc = SingleBorrow VPEpsilon (BMut l u') /\ val_rel u u') \/
  (exists l t0, w = SV.VShrBor l t0 /\ t = ty_to t0 /\
     bc = SingleBorrow VPEpsilon (BShared l (ty_to t0))) \/
  (exists k t0, w = SV.VBot (Base.TRef k t0) /\ t = ty_to t0 /\
     bc = SingleBorrow VPEpsilon (BDead k)).
Proof. intro H; inversion H; subst; eauto 10. Qed.

Lemma dp_applies_rel (w : SV.val) (v : val) (dp : direct_path) (sv : val) :
  val_rel w v -> dp_applies dp v sv ->
  exists dp0 u, dp = dp_to dp0 /\ val_rel u sv /\ SP.dp_applies dp0 w u.
Proof.
  intros Hr H; revert w Hr.
  induction H as [u | u0 u1 u d H IH | u0 u1 u d H IH | u0 u t d H IH | u0 u t d H IH
                  | u0 u l d H IH | t bc q l u0 u d He H IH]; intros w Hr.
  - exists [], w; split; [reflexivity | split; [exact Hr | constructor]].
  - destruct (val_rel_pair _ _ _ Hr) as [a [b [-> [Ha Hb]]]].
    destruct (IH _ Ha) as [d0 [x [-> [Hx Hd]]]].
    exists (VPathsData.PiProj 0 :: d0), x; split; [reflexivity | split; [exact Hx | constructor; exact Hd]].
  - destruct (val_rel_pair _ _ _ Hr) as [a [b [-> [Ha Hb]]]].
    destruct (IH _ Hb) as [d0 [x [-> [Hx Hd]]]].
    exists (VPathsData.PiProj 1 :: d0), x; split; [reflexivity | split; [exact Hx | constructor; exact Hd]].
  - destruct (val_rel_left _ _ _ Hr) as [w' [t0 [-> [Hw' ->]]]].
    destruct (IH _ Hw') as [d0 [x [-> [Hx Hd]]]].
    exists (VPathsData.PiProj 0 :: d0), x; split; [reflexivity | split; [exact Hx | constructor; exact Hd]].
  - destruct (val_rel_right _ _ _ Hr) as [w' [t0 [-> [Hw' ->]]]].
    destruct (IH _ Hw') as [d0 [x [-> [Hx Hd]]]].
    exists (VPathsData.PiProj 1 :: d0), x; split; [reflexivity | split; [exact Hx | constructor; exact Hd]].
  - destruct (val_rel_shr_loan _ _ _ Hr) as [w' [-> Hw']].
    destruct (IH _ Hw') as [d0 [x [-> [Hx Hd]]]].
    exists (VPathsData.PiUnloan :: d0), x; split; [reflexivity | split; [exact Hx | constructor; exact Hd]].
  - destruct (val_rel_borrow _ _ _ Hr)
      as [[l0 [x [x' [-> [-> [-> Hx]]]]]] | [[l0 [t0 [-> [-> ->]]]] | [k [t0 [-> [-> ->]]]]]];
      inversion He; subst; try discriminate.
    try match goal with E : BMut _ _ = BMut _ _ |- _ => injection E; intros; subst end.
    destruct (IH _ Hx) as [d0 [y [-> [Hy Hd]]]].
    exists (VPathsData.PiUnbor :: d0), y; split; [reflexivity | split; [exact Hy | constructor; exact Hd]].
Qed.

Lemma dp_applies_to_rel (w : SV.val) (vv : val) (dp0 : VPathsData.direct_path) (u : SV.val) :
  val_rel w vv -> SP.dp_applies dp0 w u ->
  exists sv, dp_applies (dp_to dp0) vv sv /\ val_rel u sv.
Proof.
  intros Hr H; revert vv Hr.
  induction H as [v | v0 v1 v dp H IH | v0 v1 v dp H IH | v0 v t dp H IH | v0 v t dp H IH
                  | v0 v l dp H IH | v0 v l dp H IH]; intros vv Hr.
  - exists vv; split; [constructor | exact Hr].
  - inversion Hr; subst; match goal with Ha : val_rel v0 _ |- _ => destruct (IH _ Ha) as [sv [Hs Hu]] end.
    exists sv; split; [constructor; exact Hs | exact Hu].
  - inversion Hr; subst; match goal with Ha : val_rel v1 _ |- _ => destruct (IH _ Ha) as [sv [Hs Hu]] end.
    exists sv; split; [constructor; exact Hs | exact Hu].
  - inversion Hr; subst; match goal with Ha : val_rel v0 _ |- _ => destruct (IH _ Ha) as [sv [Hs Hu]] end.
    exists sv; split; [constructor; exact Hs | exact Hu].
  - inversion Hr; subst; match goal with Ha : val_rel v0 _ |- _ => destruct (IH _ Ha) as [sv [Hs Hu]] end.
    exists sv; split; [constructor; exact Hs | exact Hu].
  - inversion Hr; subst; match goal with Ha : val_rel v0 _ |- _ => destruct (IH _ Ha) as [sv [Hs Hu]] end.
    exists sv; split; [constructor; exact Hs | exact Hu].
  - inversion Hr; subst; match goal with Ha : val_rel v0 _ |- _ => destruct (IH _ Ha) as [sv [Hs Hu]] end.
    exists sv; split; [econstructor; [apply EntrySingle | exact Hs] | exact Hu].
Qed.

Lemma is_borrow_loan_rel (l : loc) (w : SV.val) (v : val) :
  val_rel w v -> SP.is_borrow_loan l w -> is_borrow_loan l v.
Proof.
  intros Hr Hb; destruct Hb; inversion Hr; subst.
  - apply IsMutEntry; econstructor; apply EntrySingle.
  - apply IsShrEntry; econstructor; apply EntrySingle.
  - apply IsMutLoan.
  - apply IsShrLoan.
Qed.

Lemma val_contains_loc_to_rel (l : loc) (w : SV.val) (v : val) :
  val_rel w v -> SP.val_contains_loc l w -> val_contains_loc l v.
Proof.
  intros Hr Hc; inversion Hc as [? dp ? sv Hd Hb]; subst.
  destruct (dp_applies_to_rel _ _ _ _ Hr Hd) as [u [Hdu Hu]].
  exact (VCL _ _ _ _ Hdu (is_borrow_loan_rel _ _ _ Hu Hb)).
Qed.

Lemma no_locs_rel (w : SV.val) (v : val) : val_rel w v -> val_has_no_locs v -> SP.val_has_no_locs w.
Proof. intros Hr H l C; exact (H l (val_contains_loc_to_rel _ _ _ Hr C)). Qed.

Lemma no_bottoms_rel (w : SV.val) (v : val) : val_rel w v -> no_bottoms v -> SP.no_bottoms w.
Proof.
  intros Hr Hn [dp [t Hd]].
  destruct (dp_applies_to_rel _ _ _ _ Hr Hd) as [sv [Hsv Hrel]].
  inversion Hrel; subst; apply Hn.
  - left; eexists; eexists; exact Hsv.
  - right; eexists; eexists; eexists; split; [exact Hsv | eexists; eexists; apply EntrySingle].
Qed.

Lemma no_mut_loans_rel (w : SV.val) (v : val) : val_rel w v -> no_mut_loans v -> SP.no_mut_loans w.
Proof.
  intros Hr Hn [dp [l [t Hd]]].
  destruct (dp_applies_to_rel _ _ _ _ Hr Hd) as [sv [Hsv Hrel]].
  inversion Hrel; subst; apply Hn; eexists; eexists; eexists; exact Hsv.
Qed.

Lemma no_loans_rel (w : SV.val) (v : val) : val_rel w v -> no_loans v -> SP.no_loans w.
Proof.
  intros Hr [Hm Hs]; split; [exact (no_mut_loans_rel _ _ Hr Hm) |].
  intros [dp [l [u Hd]]].
  destruct (dp_applies_to_rel _ _ _ _ Hr Hd) as [sv [Hsv Hrel]].
  inversion Hrel; subst; apply Hs; eexists; eexists; eexists; exact Hsv.
Qed.

Lemma no_borrows_rel (w : SV.val) (v : val) : val_rel w v -> no_borrows v -> SP.no_borrows w.
Proof.
  intros Hr [Hm Hs]; split.
  - intros [dp [l [u Hd]]]; apply Hm.
    destruct (dp_applies_to_rel _ _ _ _ Hr Hd) as [sv [Hsv Hrel]].
    inversion Hrel; subst; eexists _, _, _; split; [exact Hsv | econstructor; apply EntrySingle].
  - intros [dp [l [t Hd]]]; apply Hs.
    destruct (dp_applies_to_rel _ _ _ _ Hr Hd) as [sv [Hsv Hrel]].
    inversion Hrel; subst; eexists _, _, _; split; [exact Hsv | econstructor; apply EntrySingle].
Qed.

Lemma has_outer_loan_rel (w : SV.val) (v : val) :
  val_rel w v -> has_outer_loan_b v = SP.has_outer_loan_b w.
Proof. induction 1; simpl; congruence. Qed.

(** * States up to dead references *)

Lemma state_rel_to (o : SS.state) : state_rel o (state_to o).
Proof.
  destruct o as [[lv iv rv] an ab]; split; [| split]; simpl.
  - repeat split; apply val_rel_to.
  - induction an as [| a an IH]; simpl; constructor; [apply val_rel_to | exact IH].
  - induction ab as [| a ab IH]; simpl; constructor; [| exact IH].
    induction a as [| x a IHa]; simpl; constructor; [apply val_rel_to | exact IHa].
Qed.

Lemma state_get_va_rel (o : SS.state) (ov : state) (a : SSemData.val_addr) (v : val) :
  state_rel o ov -> state_get_va (va_to a) ov = Some v ->
  exists w, SSem.state_get_va a o = Some w /\ val_rel w v.
Proof.
  intros [[H1 [H2 H3]] [Ha Hb]] Hg; destruct a as [x | n | r i]; simpl in *.
  - injection Hg as <-; exists (SSem.frame_get x (SS.vars o)); split; [reflexivity | destruct x; assumption].
  - destruct (Forall2_nth_error_r _ _ _ _ _ Ha Hg) as [w [Hw Hr]]; exists w; split; assumption.
  - unfold get_abs, SSem.get_abs in *.
    destruct (nth_error (abs ov) r) as [a'|] eqn:Ha'; [| discriminate].
    destruct (Forall2_nth_error_r (A := SS.region_abs) (B := region_abs) _ _ _ _ _ Hb Ha') as [a0 [Ha0 Hr0]]; rewrite Ha0.
    destruct (Forall2_nth_error_r _ _ _ _ _ Hr0 Hg) as [w [Hw Hr]]; exists w; split; assumption.
Qed.

Lemma state_get_va_to_rel (o : SS.state) (ov : state) (a : SSemData.val_addr) (w : SV.val) :
  state_rel o ov -> SSem.state_get_va a o = Some w ->
  exists v, state_get_va (va_to a) ov = Some v /\ val_rel w v.
Proof.
  intros [[H1 [H2 H3]] [Ha Hb]] Hg; destruct a as [x | n | r i]; simpl in *.
  - injection Hg as <-; exists (frame_get x (vars ov)); split; [reflexivity | destruct x; assumption].
  - destruct (Forall2_nth_error_l _ _ _ _ _ Ha Hg) as [v [Hv Hr]]; exists v; split; assumption.
  - unfold get_abs, SSem.get_abs in *.
    destruct (nth_error (SS.abs o) r) as [a0|] eqn:Ha0; [| discriminate].
    destruct (Forall2_nth_error_l (A := SS.region_abs) (B := region_abs) _ _ _ _ _ Hb Ha0) as [a' [Ha' Hr0]]; rewrite Ha'.
    destruct (Forall2_nth_error_l _ _ _ _ _ Hr0 Hg) as [v [Hv Hr]]; exists v; split; assumption.
Qed.

Lemma fp_applies_rel (o : SS.state) (ov : state) (pi : full_path) (v : val) :
  state_rel o ov -> fp_applies pi ov v ->
  exists pi0 w, pi = fp_to pi0 /\ val_rel w v /\ SSem.fp_applies pi0 o w.
Proof.
  intros Hs [bigv [Hget Hdp]]; destruct pi as [va dp]; simpl in *.
  destruct (va_of_to va) as [a ->].
  destruct (state_get_va_rel _ _ _ _ Hs Hget) as [b [Hb Hr]].
  destruct (dp_applies_rel _ _ _ _ Hr Hdp) as [dp0 [w [-> [Hw Hd]]]].
  exists (a, dp0), w; split; [reflexivity | split; [exact Hw |]]; exists b; split; assumption.
Qed.

Lemma fp_applies_to_rel (o : SS.state) (ov : state) (pi0 : SSemData.full_path) (w : SV.val) :
  state_rel o ov -> SSem.fp_applies pi0 o w ->
  exists v, fp_applies (fp_to pi0) ov v /\ val_rel w v.
Proof.
  intros Hs [b [Hb Hd]].
  destruct (state_get_va_to_rel _ _ _ _ Hs Hb) as [bigv [Hget Hr]].
  destruct (dp_applies_to_rel _ _ _ _ Hr Hd) as [sv [Hsv Hu]].
  exists sv; split; [exists bigv; split; [exact Hget | exact Hsv] | exact Hu].
Qed.

Lemma sset_rel (o : SS.state) (ov : state) (a : SSemData.val_addr) (b : SV.val) (b' : val) :
  state_rel o ov -> val_rel b b' -> state_rel (SymSem.sset a b o) (sset (va_to a) b' ov).
Proof.
  intros [[H1 [H2 H3]] [Ha Hb]] Hr; destruct o as [[lv iv rv] an ab], ov as [[lv' iv' rv'] an' ab'];
    simpl in *; destruct a as [x | n | r i]; simpl.
  - destruct x; (split; [| split; [exact Ha | exact Hb]]); simpl; repeat split; assumption.
  - split; [repeat split; assumption | split; [apply Forall2_list_set; assumption | exact Hb]].
  - destruct (nth_error ab r) as [a0|] eqn:Ha0.
    + destruct (Forall2_nth_error_l (A := SS.region_abs) (B := region_abs) _ _ _ _ _ Hb Ha0) as [a1 [Ha1 Hr0]]; rewrite Ha1.
      split; [repeat split; assumption | split; [exact Ha |]].
      apply Forall2_list_set; [exact Hb | apply Forall2_list_set; assumption].
    + destruct (nth_error ab' r) as [a1|] eqn:Ha1.
      * destruct (Forall2_nth_error_r (A := SS.region_abs) (B := region_abs) _ _ _ _ _ Hb Ha1) as [a0 [Ha0' _]]; congruence.
      * split; [repeat split; assumption | split; assumption].
Qed.

(** * Writes up to dead references *)

Lemma val_updates_rel (w : SV.val) (v : val) (x : SV.val) (y : val) (dp0 : VPathsData.direct_path) (v' : val) :
  val_rel w v -> val_rel x y -> val_updates (dp_to dp0) v y v' ->
  exists q, val_rel q v' /\ vanilla.symbolic.operations.ValueOperations.val_updates dp0 w x q.
Proof.
  intros Hr Hx H; remember (dp_to dp0) as d eqn:Ed; revert dp0 w Ed Hr.
  induction H as [u u' Hty | u u' u2 t pi H IH | u u' u2 t pi H IH
                  | u0 u1 u' u0' pi H IH | u0 u1 u' u1' pi H IH
                  | u u' u2 l pi H IH | t bc bc' q pi lb u u' u2 Hent H IH];
    intros dp0 w Ed Hr.
  - destruct dp0; [| discriminate].
    exists x; split; [exact Hx | constructor].
    rewrite (val_rel_ty _ _ Hx), (val_rel_ty _ _ Hr) in Hty; apply ty_to_inj; exact Hty.
  - destruct dp0 as [| [] dp0]; simpl in Ed; try discriminate; injection Ed; intros; subst.
    destruct (val_rel_left _ _ _ Hr) as [w' [t0 [-> [Hw' ->]]]].
    destruct (IH Hx _ _ eq_refl Hw') as [q [Hq Hup]].
    exists (SV.VLeft q t0); split; [constructor; exact Hq | constructor; exact Hup].
  - destruct dp0 as [| [] dp0]; simpl in Ed; try discriminate; injection Ed; intros; subst.
    destruct (val_rel_right _ _ _ Hr) as [w' [t0 [-> [Hw' ->]]]].
    destruct (IH Hx _ _ eq_refl Hw') as [q [Hq Hup]].
    exists (SV.VRight t0 q); split; [constructor; exact Hq | constructor; exact Hup].
  - destruct dp0 as [| [] dp0]; simpl in Ed; try discriminate; injection Ed; intros; subst.
    destruct (val_rel_pair _ _ _ Hr) as [a [b [-> [Ha Hb]]]].
    destruct (IH Hx _ _ eq_refl Ha) as [q [Hq Hup]].
    exists (SV.VPair q b); split; [constructor; assumption | constructor; exact Hup].
  - destruct dp0 as [| [] dp0]; simpl in Ed; try discriminate; injection Ed; intros; subst.
    destruct (val_rel_pair _ _ _ Hr) as [a [b [-> [Ha Hb]]]].
    destruct (IH Hx _ _ eq_refl Hb) as [q [Hq Hup]].
    exists (SV.VPair a q); split; [constructor; assumption | constructor; exact Hup].
  - destruct dp0 as [| [] dp0]; simpl in Ed; try discriminate; injection Ed; intros; subst.
    destruct (val_rel_shr_loan _ _ _ Hr) as [w' [-> Hw']].
    destruct (IH Hx _ _ eq_refl Hw') as [q [Hq Hup]].
    exists (SV.VShrLoan l q); split; [constructor; exact Hq | constructor; exact Hup].
  - destruct dp0 as [| [] dp0]; simpl in Ed; try discriminate; injection Ed; intros; subst.
    destruct (val_rel_borrow _ _ _ Hr)
      as [[l0 [x0 [x' [-> [-> [-> Hx0]]]]]] | [[l0 [t0 [-> [-> ->]]]] | [k [t0 [-> [-> ->]]]]]];
      inversion Hent; subst; try discriminate.
    try match goal with E : BMut _ _ = BMut _ _ |- _ => injection E; intros; subst end.
    match goal with Hb : borrow_updates _ _ _ _ |- _ => inversion Hb; subst end.
    destruct (IH Hx _ _ eq_refl Hx0) as [q [Hq Hup]].
    exists (SV.VMutBor lb q); split; [| constructor; exact Hup].
    rewrite <- (vanilla.symbolic.operations.ValueOperations.val_updates_ty _ _ _ _ Hup); constructor; exact Hq.
Qed.

Lemma state_updates_rel (o : SS.state) (ov ov' : state) (fp : SSemData.full_path) (x : SV.val) (y : val) :
  state_rel o ov -> val_rel x y -> state_updates (fp_to fp) ov y ov' ->
  exists o1, state_rel o1 ov' /\ SSem.state_updates fp o x o1.
Proof.
  intros Hs Hx [bigv [bigv' [Hget [Hvu Hset]]]]; destruct fp as [a dp]; unfold fp_to in *; simpl in *.
  destruct (state_get_va_rel _ _ _ _ Hs Hget) as [b [Hb Hr]].
  destruct (val_updates_rel _ _ _ _ _ _ Hr Hx Hvu) as [b' [Hb' Hvb]].
  destruct (SymSem.state_set_va_exists a b' o (ex_intro _ b Hb)) as [o1 Ho1].
  exists o1; split.
  - rewrite (state_set_va_sset _ _ _ _ Hset), (SymSem.state_set_va_sset _ _ _ _ Ho1).
    exact (sset_rel _ _ _ _ _ Hs Hb').
  - exists b, b'; split; [exact Hb | split; [exact Hvb | exact Ho1]].
Qed.

Lemma val_updates_self (dp : VPathsData.direct_path) (v w : SV.val) :
  SP.dp_applies dp v w -> vanilla.symbolic.operations.ValueOperations.val_updates dp v w v.
Proof. induction 1; constructor; try reflexivity; assumption. Qed.

Lemma state_updates_self (fp : SSemData.full_path) (o : SS.state) (w : SV.val) :
  SSem.fp_applies fp o w -> SSem.state_updates fp o w o.
Proof.
  intros [b [Hb Hd]]; exists b, b; split; [exact Hb | split; [exact (val_updates_self _ _ _ Hd) |]].
  pose proof (SymSem.sset_state_set_va (fst fp) b o (ex_intro _ b Hb)) as H.
  rewrite (SymSem.sset_self _ _ _ Hb) in H; exact H.
Qed.

Lemma give_back_rel (o : SS.state) (ov ov' : state) (fp : SSemData.full_path) (w : SV.val) (z : val) (x : SV.val) (y : val) :
  state_rel o ov -> val_rel x y -> SSem.fp_applies fp o w -> give_back (fp_to fp) z ov y ov' ->
  exists o1, state_rel o1 ov' /\ SSem.give_back fp w o x o1.
Proof.
  intros Hs Hx Hw H.
  remember (fp_to fp) as p eqn:Ep.
  destruct H as [p' z' so' vv' x' Hnabs _ Hup | vv' e FR an abs_hd a_hd a_tl abs_tl Hnl].
  - subst; destruct (state_updates_rel _ _ _ _ _ _ Hs Hx Hup) as [o1 [Hs1 Ho1]].
    exists o1; split; [exact Hs1 |].
    apply SSem.GiveBackInPlace; [intro C; exact (Hnabs (fp_inside_region_abs_to _ C)) | exact Hw | exact Ho1].
  - destruct fp as [va dp]; unfold fp_to in Ep; simpl in Ep; injection Ep as Eva Edp.
    destruct va; simpl in Eva; try discriminate; injection Eva as Er Ei.
    destruct dp; [| discriminate Edp].
    destruct o as [fr0 an0 ab0]; destruct Hs as [Hf [Ha Hb]]; simpl in *; subst.
    destruct (Forall2_app_inv_r _ _ Hb) as [h0 [r0 [Hh0 [Hr0 ->]]]].
    inversion Hr0 as [| a0 ? t0 ? Ha0 Ht0]; subst.
    destruct (Forall2_app_inv_r _ _ Ha0) as [ah [r1 [Hah [Hr1 ->]]]].
    inversion Hr1 as [| e0 ? at0 ? He0 Hat0]; subst.
    exists {| SS.vars := fr0; SS.anons := an0; SS.abs := h0 ++ [ah ++ at0] ++ t0 |}; split.
    + split; [exact Hf | split; [exact Ha |]]; simpl.
      apply Forall2_app; [exact Hh0 | constructor; [apply Forall2_app; assumption | exact Ht0]].
    + pose proof (SSem.GiveBackAbs x e0 fr0 an0 h0 ah at0 t0 (no_locs_rel _ _ Hx Hnl)) as Hg.
      rewrite <- (Forall2_length Hh0), <- (Forall2_length Hah) in *.
      rewrite (SymSem.fp_applies_det _ _ _ _ Hw (SymSem.give_back_applies _ _ _ _ _ Hg)); exact Hg.
Qed.

(** * Reads up to dead references *)

Lemma place_address_aux_rel (o : SS.state) (ov : state) (pi : full_path) (v : val)
  (pc : projection) (k : mode) (pi' : full_path) :
  state_rel o ov -> place_address_aux ov pi v pc k pi' ->
  forall (piB : SSemData.full_path) (vB : SV.val),
    pi = fp_to piB -> val_rel vB v ->
    exists pi1, pi' = fp_to pi1 /\ SSem.place_address_aux o piB vB pc k pi1.
Proof.
  intros Hs H; induction H; intros piB vB Hpi Hv; subst.
  - exists piB; split; [reflexivity | constructor].
  - destruct (val_rel_left _ _ _ Hv) as [w' [t0 [-> [Hw' _]]]].
    rewrite push_backf_proj in *.
    destruct (IHplace_address_aux Hs _ _ eq_refl Hw') as [q [-> Hq]].
    eexists; split; [reflexivity | constructor; exact Hq].
  - destruct (val_rel_right _ _ _ Hv) as [w' [t0 [-> [Hw' _]]]].
    rewrite push_backf_proj in *.
    destruct (IHplace_address_aux Hs _ _ eq_refl Hw') as [q [-> Hq]].
    eexists; split; [reflexivity | constructor; exact Hq].
  - destruct (val_rel_pair _ _ _ Hv) as [a [b [-> [Ha Hb]]]].
    rewrite push_backf_proj in *.
    destruct (IHplace_address_aux Hs _ _ eq_refl Ha) as [q [-> Hq]].
    eexists; split; [reflexivity | constructor; exact Hq].
  - destruct (val_rel_pair _ _ _ Hv) as [a [b [-> [Ha Hb]]]].
    rewrite push_backf_proj in *.
    destruct (IHplace_address_aux Hs _ _ eq_refl Hb) as [q [-> Hq]].
    eexists; split; [reflexivity | constructor; exact Hq].
  - destruct (val_rel_shr_loan _ _ _ Hv) as [w' [-> Hw']].
    rewrite push_backf_unloan in *.
    destruct (IHplace_address_aux Hs _ _ eq_refl Hw') as [q [-> Hq]].
    eexists; split; [reflexivity | econstructor; [assumption | exact Hq]].
  - destruct (val_rel_borrow _ _ _ Hv)
      as [[l0 [x [x' [-> [-> [-> Hx]]]]]] | [[l0 [t0 [-> [-> ->]]]] | [k0 [t0 [-> [-> ->]]]]]];
      match goal with He : vp_applies _ _ _ |- _ => inversion He; subst; try discriminate end.
    try match goal with E : BMut _ _ = BMut _ _ |- _ => injection E; intros; subst end.
    rewrite push_backf_unbor in *.
    destruct (IHplace_address_aux Hs _ _ eq_refl Hx) as [q [-> Hq]].
    eexists; split; [reflexivity | econstructor; [assumption | exact Hq]].
  - destruct (val_rel_borrow _ _ _ Hv)
      as [[l0 [x [x' [-> [-> [-> Hx]]]]]] | [[l0 [t0 [-> [-> ->]]]] | [k0 [t0 [-> [-> ->]]]]]];
      match goal with He : vp_applies _ _ _ |- _ => inversion He; subst; try discriminate end.
    try match goal with E : BShared _ _ = BShared _ _ |- _ => injection E; intros; subst end.
    match goal with Hf : fp_applies _ _ (VShrLoan _ _) |- _ =>
      destruct (fp_applies_rel _ _ _ _ Hs Hf) as [pi1 [w [-> [Hw Happ]]]] end.
    destruct (val_rel_shr_loan _ _ _ Hw) as [u [-> Hu]].
    destruct (IHplace_address_aux Hs pi1 (SV.VShrLoan l u) eq_refl (RelShrLoan _ _ _ Hu)) as [q [-> Hq]].
    eexists; split; [reflexivity | econstructor; [exact Happ | exact Hq]].
Qed.

Lemma place_address_rel (o : SS.state) (ov : state) (p : place) (k : mode) (pi : full_path) :
  state_rel o ov -> place_address ov p k pi ->
  exists pi0, pi = fp_to pi0 /\ SSem.place_address o p k pi0.
Proof.
  intros Hs [bigv [Hget Haux]].
  assert (Hr : val_rel (SSem.state_get (snd p) o) bigv)
    by (destruct Hs as [[H1 [H2 H3]] _]; subst; destruct (snd p); assumption).
  destruct (place_address_aux_rel _ _ _ _ _ _ _ Hs Haux (SSemData.Var (snd p), []) _ eq_refl Hr)
    as [pi0 [-> Hp]].
  exists pi0; split; [reflexivity | exists (SSem.state_get (snd p) o); split; [reflexivity | exact Hp]].
Qed.

Lemma dp_to_inj (a b : VPathsData.direct_path) : dp_to a = dp_to b -> a = b.
Proof.
  unfold dp_to, FromVanilla.dp_to; revert b; induction a as [| s a IH]; destruct b as [| s' b]; simpl;
    intro E; try discriminate; [reflexivity |].
  injection E as E1 E2; f_equal; [exact (seg_to_inj _ _ E1) | exact (IH _ E2)].
Qed.

Lemma read_at_rel (o : SS.state) (ov : state) (p : place) (k : mode) (pi : full_path) (v : val) :
  state_rel o ov -> read_at ov p k pi v ->
  exists pi0 w, pi = fp_to pi0 /\ val_rel w v /\ SSem.read_at o p k pi0 w.
Proof.
  intros Hs [Hpa Happ].
  destruct (place_address_rel _ _ _ _ _ Hs Hpa) as [pi0 [-> Hp]].
  destruct (fp_applies_rel _ _ _ _ Hs Happ) as [pi1 [w [Epi [Hw Hfp]]]].
  assert (pi1 = pi0) as ->.
  { destruct pi0 as [a0 d0], pi1 as [a1 d1]; unfold fp_to in Epi; simpl in Epi; injection Epi as Ea Ed.
    rewrite (va_to_inj _ _ Ea), (dp_to_inj _ _ Ed); reflexivity. }
  exists pi0, w; split; [reflexivity | split; [exact Hw | split; assumption]].
Qed.

Lemma read_rel (o : SS.state) (ov : state) (p : place) (v : val) :
  state_rel o ov -> read ov p MImm v ->
  exists w, val_rel w v /\ SSem.read o p MImm w.
Proof.
  intros Hs [pi Hr]; destruct (read_at_rel _ _ _ _ _ _ Hs Hr) as [pi0 [w [_ [Hw Hra]]]].
  exists w; split; [exact Hw | exists pi0; exact Hra].
Qed.

Lemma not_state_contains_loc_rel (l : loc) (o : SS.state) (ov : state) :
  state_rel o ov -> ~ state_contains_loc l ov -> ~ SSem.state_contains_loc l o.
Proof.
  intros Hs Hn Hc; apply Hn; inversion Hc as [? fp w ? Happ Hloc]; subst.
  destruct (fp_applies_to_rel _ _ _ _ Hs Happ) as [v [Hv Hr]].
  exact (SCL _ _ _ _ Hv (is_borrow_loan_rel _ _ _ Hr Hloc)).
Qed.

Lemma not_state_contains_shr_bor_rel (l : loc) (o : SS.state) (ov : state) :
  state_rel o ov -> ~ state_contains_shr_bor l ov -> ~ SSem.state_contains_shr_bor l o.
Proof.
  intros Hs Hn Hc; apply Hn; inversion Hc as [? ? fp v Happ Hb]; subst.
  destruct (fp_applies_to_rel _ _ _ _ Hs Happ) as [v' [Hv Hr]]; inversion Hb; subst; inversion Hr; subst.
  exact (SCSB _ _ _ _ Hv (HasShrEntry _ _ _ _ _ (EntrySingle _ _))).
Qed.

Lemma state_contains_shr_loan_rel (l : loc) (o : SS.state) (ov : state) :
  state_rel o ov -> state_contains_shr_loan l ov -> SSem.state_contains_shr_loan l o.
Proof.
  intros Hs Hc; inversion Hc as [? ? fp v Happ Hl]; subst; inversion Hl; subst.
  destruct (fp_applies_rel _ _ _ _ Hs Happ) as [pi0 [w [_ [Hw Hfp]]]].
  destruct (val_rel_shr_loan _ _ _ Hw) as [u [-> _]].
  exact (SSem.SCSL _ _ _ _ Hfp (SP.IsShrLoan_ _ _)).
Qed.

Lemma place_type_rel (o : SS.state) (ov : state) (p : place) :
  state_rel o ov -> place_type ov p = place_type (state_to o) p.
Proof.
  intros [[H1 [H2 H3]] _]; unfold place_type; rewrite state_get_to.
  assert (Hr : val_rel (SSem.state_get (snd p) o) (state_get (snd p) ov)) by (destruct (snd p); assumption).
  rewrite (val_rel_ty _ _ Hr), ty_of_val_to; reflexivity.
Qed.

(** * Reorganisation *)

Lemma end_abstraction_rel (a : list SV.val) (a' res' : list val) :
  Forall2 val_rel a a' -> end_abstraction a' res' ->
  exists res, Forall2 val_rel res res' /\ SSem.end_abstraction a res.
Proof.
  intros Hr He; revert a Hr; induction He as [| x x' a' res' Hx _ IH]; intros a Hr;
    inversion Hr as [| y ? a0 ? Hy Ha0]; subst.
  - exists []; split; constructor.
  - destruct (IH _ Ha0) as [res [Hres Hend]].
    inversion Hx as [t b b' Hb]; subst.
    destruct (val_rel_borrow _ _ _ Hy)
      as [[l0 [u [u' [-> [-> [E Hu]]]]]] | [[l0 [t0 [-> [-> E]]]] | [k [t0 [-> [-> E]]]]]];
      injection E as ->; inversion Hb; subst.
    + exists (SV.VMutBor l0 (SP.sym_of (SP.ty_of u)) :: res); split; [| constructor; [constructor; exact (no_locs_rel _ _ Hu ltac:(assumption)) | exact Hend]].
      constructor; [| exact Hres].
      rewrite (val_rel_ty _ _ Hu), <- sym_of_to.
      replace (ty_to (SP.ty_of u)) with (ty_to (SP.ty_of (SP.sym_of (SP.ty_of u)))) at 1 by (rewrite SVP.ty_of_sym_of; reflexivity).
      constructor; apply val_rel_to.
    + exists (SV.VShrBor l0 t0 :: res); split; [constructor; [constructor | exact Hres] | constructor; [constructor | exact Hend]].
Qed.

Lemma typed_mut_loan_bor (Γ : loc -> Base.ty) (o : SS.state) (fpl fpb : SSemData.full_path) (l : loc) (t : Base.ty) (u : SV.val) :
  VTyping.labels_typed Γ o -> SSem.fp_applies fpl o (SV.VMutLoan l t) -> SSem.fp_applies fpb o (SV.VMutBor l u) ->
  SP.ty_of u = t.
Proof.
  intros Ht Hl Hb.
  pose proof (Ht _ (ex_intro _ fpl Hl)) as E1; pose proof (Ht _ (ex_intro _ fpb Hb)) as E2; simpl in E1, E2.
  congruence.
Qed.

Lemma env_reorg_rel (Γ : loc -> Base.ty) (o : SS.state) (ov ov' : state) :
  VTyping.labels_typed Γ o -> state_rel o ov -> env_reorg ov ov' ->
  exists o1, state_rel o1 ov' /\ clos_refl_trans _ SSem.env_reorg o o1.
Proof.
  intros Ht Hs H; inversion H; subst.
  - (* ReorgEndShrLoan *)
    match goal with Hg : give_back _ _ _ _ _ |- _ => pose proof (give_back_applies _ _ _ _ _ Hg) end.
    match goal with Hf : fp_applies _ ov (VShrLoan _ _) |- _ =>
      destruct (fp_applies_rel _ _ _ _ Hs Hf) as [pi0 [w [-> [Hw Happ]]]] end.
    destruct (val_rel_shr_loan _ _ _ Hw) as [u [-> Hu]].
    match goal with Hg : give_back _ _ _ _ _ |- _ =>
      destruct (give_back_rel _ _ _ _ _ _ _ _ Hs Hu Happ Hg) as [o1 [Hs1 Hgb]] end.
    exists o1; split; [exact Hs1 | apply rt_step].
    apply (SSem.ReorgEndShrLoan l u pi0 o o1).
    + match goal with Hn : ~ state_contains_shr_bor _ _ |- _ => exact (not_state_contains_shr_bor_rel _ _ _ Hs Hn) end.
    + exact Hgb.
  - (* ReorgEndShrEntry *)
    match goal with Ha : fea_applies _ _ _, Hx : state_updates_entry _ _ _ _ |- _ =>
      destruct (fea_applies_inv _ _ _ Ha) as (tx & bcx & Hfx & Hex); clear Ha;
      destruct (state_updates_entry_inv _ _ _ _ Hx) as (tx2 & bcx2 & bcx' & Hfx2 & Hrx & Hux); clear Hx end.
    pose proof (fp_applies_det _ _ _ _ Hfx Hfx2) as Ex; injection Ex as <- <-; clear Hfx2.
    set (pi := fea_path fea) in *; set (q := fea_vp fea) in *; clearbody pi q.
    match goal with Hf : fp_applies _ ov (VBorrow _ _) |- _ =>
      destruct (fp_applies_rel _ _ _ _ Hs Hf) as [pi0 [w [-> [Hw Happ]]]] end.
    destruct (val_rel_borrow _ _ _ Hw)
      as [[l0 [wu [wu' [-> [-> [-> Hu]]]]]] | [[l0 [t0 [-> [-> ->]]]] | [k [t0 [-> [-> ->]]]]]];
      match goal with He : vp_applies _ _ _ |- _ => inversion He; subst; try discriminate end.
    try match goal with E : BShared _ _ = BShared _ _ |- _ => injection E; intros; subst end.
    match goal with Hr : borrow_updates _ _ _ _ |- _ => inversion Hr; subst end.
    match goal with Hu' : state_updates (fp_to pi0) _ (VBorrow _ _) _ |- _ =>
      destruct (state_updates_rel _ _ _ _ (SV.VBot (Base.TRef TShr t0)) _ Hs
                  (RelDead TShr t0) Hu') as [oB [HsB HsbB]] end.
    exists oB; split; [exact HsB | apply rt_step].
    apply (SSem.ReorgEndShrBor o oB pi0 l t0).
    + intro C; match goal with Hn : ~ fp_inside_borrowed_val _ |- _ => exact (Hn (fp_inside_borrowed_val_to _ C)) end.
    + intro C; match goal with Hn : ~ fp_inside_region_abs _ |- _ => exact (Hn (fp_inside_region_abs_to _ C)) end.
    + exact Happ.
    + match goal with Hc : state_contains_shr_loan _ _ |- _ => exact (state_contains_shr_loan_rel _ _ _ Hs Hc) end.
    + exact HsbB.
  - (* ReorgEndMutEntry *)
    match goal with Hg : give_back _ _ _ _ _ |- _ => pose proof (give_back_applies _ _ _ _ _ Hg) as Ho1 end.
    match goal with Ha : fea_applies _ _ _, Hx : state_updates_entry _ _ _ _ |- _ =>
      destruct (fea_applies_inv _ _ _ Ha) as (tx & bcx & Hfx & Hex); clear Ha;
      destruct (state_updates_entry_inv _ _ _ _ Hx) as (tx2 & bcx2 & bcx' & Hfx2 & Hrx & Hux); clear Hx end.
    pose proof (fp_applies_det _ _ _ _ Hfx Hfx2) as Ex; injection Ex as <- <-; clear Hfx2.
    set (pi := fea_path fea) in *; set (q := fea_vp fea) in *; clearbody pi q.
    match goal with Hf : fp_applies _ ov (VBorrow _ _) |- _ =>
      destruct (fp_applies_rel _ _ _ _ Hs Hf) as [pi0 [w [-> [Hw Happ]]]] end.
    destruct (val_rel_borrow _ _ _ Hw)
      as [[l0 [wu [wu' [-> [-> [-> Hu]]]]]] | [[l0 [t0 [-> [-> ->]]]] | [k [t0 [-> [-> ->]]]]]];
      match goal with He : vp_applies _ _ _ |- _ => inversion He; subst; try discriminate end.
    try match goal with E : BMut _ _ = BMut _ _ |- _ => injection E; intros; subst end.
    match goal with Hr : borrow_updates _ _ _ _ |- _ => inversion Hr; subst end.
    pose proof (dead_single_disjoint _ _ _ _ _ _ _ _ (state_updates_applies _ _ _ _ Hux) Ho1) as Hd.
    pose proof (state_updates_disjoint_back _ _ _ _ _ _ (fp_disjoint_sym _ _ Hd) Hux Ho1) as Ho.
    destruct (fp_applies_rel _ _ _ _ Hs Ho) as [own0 [wl [-> [Hwl Hown]]]].
    destruct (val_rel_mut_loan _ _ _ Hwl) as [tl [-> ->]].
    match goal with Hu' : state_updates (fp_to pi0) _ (VBorrow _ _) _ |- _ =>
      destruct (state_updates_rel _ _ _ _ (SV.VBot (Base.TRef TMut (SP.ty_of wu))) _ Hs
                  (RelDead TMut (SP.ty_of wu)) Hu') as [oA [HsA HsbA]] end.
    match goal with Hn : no_loans _ |- _ => pose proof (no_loans_rel _ _ Hu Hn) as Hnl0 end.
    pose proof (SymSem.state_updates_disjoint _ _ _ _ _ _
                  (SymSem.fp_disjoint_sym _ _ (SymSem.mut_bor_loan_disjoint _ _ _ _ _ _ Happ Hown Hnl0)) HsbA Hown) as HownA.
    match goal with Hg : give_back (fp_to own0) _ _ _ _ |- _ =>
      destruct (give_back_rel _ _ _ _ _ _ _ _ HsA Hu HownA Hg) as [oB [HsB HgB]] end.
    exists oB; split; [exact HsB | apply rt_step].
    apply (SSem.ReorgEndMutBor o oA oB pi0 own0 l wu tl).
    + intro C; match goal with Hn : ~ fp_inside_borrowed_val _ |- _ => exact (Hn (fp_inside_borrowed_val_to _ C)) end.
    + intro C; match goal with Hn : ~ fp_inside_region_abs _ |- _ => exact (Hn (fp_inside_region_abs_to _ C)) end.
    + exact Happ.
    + exact Hnl0.
    + exact HsbA.
    + exact HgB.
    + exact (typed_mut_loan_bor _ _ _ _ _ _ _ Ht Hown Happ).
  - (* ReorgDropDead: vanilla already holds the bottom *)
    match goal with Hf : fp_applies _ ov (VBorrow _ _) |- _ =>
      destruct (fp_applies_rel _ _ _ _ Hs Hf) as [pi0 [w [-> [Hw Happ]]]] end.
    destruct (val_rel_borrow _ _ _ Hw)
      as [[l0 [u [u' [-> [-> [-> Hu]]]]]] | [[l0 [t0 [-> [-> ->]]]] | [k [t0 [-> [-> ->]]]]]];
      match goal with Hd : all_dead _ = true |- _ => simpl in Hd; try discriminate end.
    match goal with Hu' : state_updates (fp_to pi0) ov _ _ |- _ =>
      destruct (state_updates_rel _ _ _ _ (SV.VBot (Base.TRef k t0)) _ Hs (RelBot (Base.TRef k t0)) Hu')
        as [o1 [Hs1 Hsb]] end.
    rewrite (SymSem.state_updates_det _ _ _ _ _ Hsb (state_updates_self _ _ _ Happ)) in Hs1.
    exists o; split; [exact Hs1 | apply rt_refl].
  - (* ReorgEndAbstraction *)
    destruct o as [fr0 an0 ab0]; destruct Hs as [Hf [Ha Hb]]; simpl in *.
    destruct (Forall2_app_inv_r _ _ Hb) as [h0 [r0 [Hh0 [Hr0 ->]]]].
    inversion Hr0 as [| a0 ? t0 ? Ha0 Ht0]; subst.
    match goal with He : end_abstraction _ _ |- _ =>
      destruct (end_abstraction_rel _ _ _ Ha0 He) as [res [Hres Hend]] end.
    exists {| SS.vars := fr0; SS.anons := res ++ an0; SS.abs := h0 ++ t0 |}; split.
    + split; [exact Hf | split; simpl; apply Forall2_app; assumption].
    + apply rt_step; exact (SSem.ReorgEndAbstraction a0 res h0 t0 an0 fr0 Hend).
Qed.

(** * Operands, borrows and assignments *)

Lemma push_anon_rel (w : SV.val) (v : val) (o : SS.state) (ov : state) :
  state_rel o ov -> val_rel w v -> state_rel (SSem.push_anon w o) (push_anon v ov).
Proof. intros [Hf [Ha Hb]] Hr; split; [exact Hf | split; [constructor; assumption | exact Hb]]. Qed.

Lemma push_abs_rel (a : list SV.val) (a' : list val) (o : SS.state) (ov : state) :
  state_rel o ov -> Forall2 val_rel a a' -> state_rel (SSem.push_abs a o) (push_abs a' ov).
Proof. intros [Hf [Ha Hb]] Hr; split; [exact Hf | split; [exact Ha | constructor; assumption]]. Qed.

Lemma Forall2_val_rel_to (a : list SV.val) : Forall2 val_rel a (map val_to a).
Proof. induction a; simpl; constructor; [apply val_rel_to | assumption]. Qed.

Lemma assign_val_evals_rel (o : SS.state) (ov ov' : state) (p : place) (w : SV.val) (v : val) :
  state_rel o ov -> val_rel w v -> assign_val_evals ov p v ov' ->
  exists o1, state_rel o1 ov' /\ SSem.assign_val_evals o p w o1.
Proof.
  intros Hs Hr H; inversion H; subst.
  match goal with Hrw : read_write _ _ MMut ?vp _ ?ob |- _ => destruct Hrw as [pi [Hra Hup]] end.
  destruct (read_at_rel _ _ _ _ _ _ Hs Hra) as [pi0 [vp0 [-> [Hvp Hra0]]]].
  destruct (state_updates_rel _ _ _ _ _ _ Hs Hr Hup) as [ob [Hsb Hupb]].
  exists (SSem.push_anon vp0 ob); split; [apply push_anon_rel; assumption |].
  constructor; [exists pi0; split; assumption |].
  match goal with Hn : ~ has_outer_loan _ |- _ =>
    intro C; apply Hn; unfold has_outer_loan; rewrite (has_outer_loan_rel _ _ Hvp); exact C end.
Qed.

Lemma op_evals_rel (o : SS.state) (ov : state) (op : Base.op) (v : val) (ov' : state) :
  state_rel o ov -> op_evals ov (op_to op) v ov' ->
  exists w o1, val_rel w v /\ state_rel o1 ov' /\ SSem.op_evals o op w o1.
Proof.
  intros Hs H; remember (op_to op) as opv eqn:Eop; revert o op Hs Eop.
  induction H as [ov ov' p u Hrw Hnb Hnl | o0 o1 o2 op0 op1 v0 v1 H0 IH0 H1 IH1
                  | ov ov' op0 u t H IH | ov ov' op0 u t H IH | ov];
    intros ob opb Hs Eop; destruct opb; simpl in Eop; try discriminate; try (injection Eop; intros; subst).
  - destruct Hrw as [pi [Hra Hup]].
    destruct (read_at_rel _ _ _ _ _ _ Hs Hra) as [pi0 [w [-> [Hw Hra0]]]].
    rewrite (val_rel_ty _ _ Hw), bot_of_ty_to in Hup.
    destruct (state_updates_rel _ _ _ _ _ _ Hs (val_rel_to _) Hup) as [o1 [Hs1 Hsb]].
    exists w, o1; split; [exact Hw | split; [exact Hs1 |]].
    constructor; [exists pi0; split; assumption
                 | exact (no_bottoms_rel _ _ Hw Hnb) | exact (no_loans_rel _ _ Hw Hnl)].
  - destruct (IH0 _ _ Hs eq_refl) as [w0 [oa [Hw0 [Hsa H0']]]].
    destruct (IH1 _ _ Hsa eq_refl) as [w1 [oc [Hw1 [Hsc H1']]]].
    exists (SV.VPair w0 w1), oc; split; [constructor; assumption | split; [exact Hsc | econstructor; eassumption]].
  - destruct (IH _ _ Hs eq_refl) as [w [oa [Hw [Hsa H']]]].
    exists (SV.VLeft w t0), oa; split; [constructor; exact Hw | split; [exact Hsa | constructor; exact H']].
  - destruct (IH _ _ Hs eq_refl) as [w [oa [Hw [Hsa H']]]].
    exists (SV.VRight t0 w), oa; split; [constructor; exact Hw | split; [exact Hsa | constructor; exact H']].
  - exists SV.VUnit, ob; split; [constructor | split; [exact Hs | constructor]].
Qed.

Lemma shr_borrow_at_rel (o : SS.state) (ov ov' : state) (pi0 : SSemData.full_path) (w : SV.val) (v : val) (l : loc) :
  state_rel o ov -> val_rel w v -> shr_borrow_at (fp_to pi0) v ov l ov' ->
  exists o1, state_rel o1 ov' /\ SSem.shr_borrow_at pi0 w o l o1.
Proof.
  intros Hs Hr H; remember (fp_to pi0) as pi eqn:Epi.
  destruct H as [pi l0 v0 ov | pi v l ov ov' Hna Hns Hfresh Hup | pi v l ov r i dp2 lk vk Hri Hns Hfresh Hsnd Happ].
  - destruct (val_rel_shr_loan _ _ _ Hr) as [w' [-> _]].
    exists o; split; [exact Hs | apply SSem.ShrBorrowReuse].
  - subst pi; destruct (state_updates_rel _ _ _ _ (SV.VShrLoan l w) _ Hs (RelShrLoan _ _ _ Hr) Hup) as [o1 [Hs1 Ho1]].
    exists o1; split; [exact Hs1 |]; apply SSem.ShrBorrowWrap.
    + intros r i E; destruct pi0 as [va dp]; simpl in E; subst va; exact (Hna r i eq_refl).
    + intros l0 v0 ->; inversion Hr; subst; exact (Hns _ _ eq_refl).
    + exact (not_state_contains_loc_rel _ _ _ Hs Hfresh).
    + exact Ho1.
  - destruct pi0 as [va dp]; unfold fp_to in Epi; simpl in Epi; subst pi; simpl in Hri, Hsnd, Happ.
    destruct va; simpl in Hri; try discriminate; injection Hri as -> ->.
    unfold dp_to, FromVanilla.dp_to in Hsnd.
    destruct dp as [| s d2]; [discriminate |]; simpl in Hsnd; injection Hsnd as Es <-.
    destruct s; simpl in Es; try discriminate.
    destruct (fp_applies_rel _ _ _ _ Hs Happ) as [pk [wk [Epk [Hwk Hk]]]].
    destruct pk as [vak dk]; unfold fp_to in Epk; simpl in Epk; injection Epk as Eva Edk.
    change (InAbs r i) with (va_to (SSemData.InAbs r i)) in Eva.
    change (@nil dp_segment) with (dp_to []) in Edk.
    rewrite <- (va_to_inj _ _ Eva), <- (dp_to_inj _ _ Edk) in Hk.
    destruct (val_rel_shr_loan _ _ _ Hwk) as [uk [-> Huk]].
    exists (SSem.push_abs [SV.VShrBor lk (SP.ty_of uk); SV.VShrLoan l (SP.sym_of (SP.ty_of w))] o); split.
    + apply push_abs_rel; [exact Hs |].
      rewrite (val_rel_ty _ _ Huk), (val_rel_ty _ _ Hr), <- sym_of_to.
      constructor; [constructor | constructor; [constructor; apply val_rel_to | constructor]].
    + apply (SSem.ShrBorrowAbs (SSemData.InAbs r i, VPathsData.PiUnloan :: d2) w l o r i d2 lk uk);
        [reflexivity | | exact (not_state_contains_loc_rel _ _ _ Hs Hfresh) | reflexivity | exact Hk].
      intros l0 v0 ->; inversion Hr; subst; exact (Hns _ _ eq_refl).
Qed.

Lemma rv_evals_rel (Γ : loc -> Base.ty) (o : SS.state) (ov : state) (r : Base.rv) (v : val) (ov' : state) :
  VTyping.labels_typed Γ o -> state_rel o ov ->
  rv_evals ov (rv_to r) v ov' ->
  exists w o1, val_rel w v /\ state_rel o1 ov' /\ SSem.rv_evals o r w o1.
Proof.
  intros Ht Hs H; destruct r as [op | p | p]; simpl in H;
    inversion H as [? ? ? ? Hop | ? ? ? ? ? ? Hpt Hva Hbe]; subst.
  - destruct (op_evals_rel _ _ _ _ _ Hs Hop) as [w [o1 [Hw [Hs1 Hop']]]].
    exists w, o1; split; [exact Hw | split; [exact Hs1 | constructor; exact Hop']].
  - inversion Hbe as [? ? ? ? ? ? Hba | ]; subst.
    simpl in Hba; rewrite projection_compose_nil, <- surjective_pairing in Hba.
    inversion Hba as [? ? ? u l Hrw Hnb Hnl Hfresh | ]; subst.
    destruct Hrw as [pi [Hra Hup]].
    destruct (read_at_rel _ _ _ _ _ _ Hs Hra) as [pi0 [w [-> [Hw Hra0]]]].
    rewrite (val_rel_ty _ _ Hw) in Hup.
    destruct (state_updates_rel _ _ _ _ (SV.VMutLoan l (SP.ty_of w)) _ Hs (RelMutLoan _ _) Hup)
      as [o1 [Hs1 Hsb]].
    rewrite (place_type_rel _ _ _ Hs), (place_type_to _ _ _ _ _ _ Ht Hra0) in Hpt; injection Hpt as <-.
    exists (SV.VMutBor l w), o1; split; [constructor; exact Hw | split; [exact Hs1 |]].
    apply SSem.EMutBorrow.
    + exists pi0; split; assumption.
    + exact (no_bottoms_rel _ _ Hw Hnb).
    + exact (no_loans_rel _ _ Hw Hnl).
    + exact (not_state_contains_loc_rel _ _ _ Hs Hfresh).
  - inversion Hbe as [? ? ? ? ? ? Hba | ]; subst.
    simpl in Hba; rewrite projection_compose_nil, <- surjective_pairing in Hba.
    inversion Hba as [| ? ? ? pi u l Hra Hnb Hnl Hsb]; subst.
    destruct (read_at_rel _ _ _ _ _ _ Hs Hra) as [pi0 [w [-> [Hw Hra0]]]].
    destruct (shr_borrow_at_rel _ _ _ _ _ _ _ Hs Hw Hsb) as [o1 [Hs1 Hsb1]].
    rewrite (place_type_rel _ _ _ Hs), (place_type_to _ _ _ _ _ _ Ht Hra0) in Hpt; injection Hpt as <-.
    exists (SV.VShrBor l (SP.ty_of w)), o1; split; [| split; [exact Hs1 |]].
    + rewrite (val_rel_ty _ _ Hw); constructor.
    + apply (SSem.EShrBorrow _ _ _ pi0); [exact Hra0 | exact (no_bottoms_rel _ _ Hw Hnb)
        | exact (no_mut_loans_rel _ _ Hw Hnl) | exact Hsb1].
Qed.

Lemma assign_evals_rel (Γ : loc -> Base.ty) (o : SS.state) (ov ov' : state) (p : place) (r : Base.rv) :
  VTyping.labels_typed Γ o -> state_rel o ov ->
  assign_evals ov p (rv_to r) ov' ->
  exists o1, state_rel o1 ov' /\ SSem.assign_evals o p r o1.
Proof.
  intros Ht Hs H; inversion H; subst.
  match goal with Hr : rv_evals _ _ _ _ |- _ =>
    destruct (rv_evals_rel _ _ _ _ _ _ Ht Hs Hr) as [w [om [Hwv [Hsm Hrv]]]] end.
  match goal with Ha : assign_val_evals _ _ _ _ |- _ =>
    destruct (assign_val_evals_rel _ _ _ _ _ _ Hsm Hwv Ha) as [o1 [Hs1 Hav]] end.
  exists o1; split; [exact Hs1 | econstructor; eassumption].
Qed.

(** * Calls *)

Lemma ty_to_ref (t : Base.ty) (V : view) (u : ty) :
  TRef V u = ty_to t -> exists k t', t = Base.TRef k t' /\ V = SingleView VPEpsilon k /\ u = ty_to t'.
Proof. destruct t; simpl; intro E; try discriminate; injection E as -> ->; eauto. Qed.

Lemma ty_to_sum (t : Base.ty) (a b : ty) :
  ty_to t = TSum a b -> exists a0 b0, t = Base.TSum a0 b0 /\ a = ty_to a0 /\ b = ty_to b0.
Proof. destruct t; simpl; intro E; try discriminate; injection E as <- <-; eauto. Qed.

Lemma ty_to_pair (t : Base.ty) (a b : ty) :
  TPair a b = ty_to t -> exists a0 b0, t = Base.TPair a0 b0 /\ a = ty_to a0 /\ b = ty_to b0.
Proof. destruct t; simpl; intro E; try discriminate; injection E as -> ->; eauto. Qed.

Lemma proj_input_rel (w : SV.val) (v : val) (a' : list val) :
  proj_input v a' -> val_rel w v ->
  exists a, a' = map val_to a /\ SSem.proj_input w a.
Proof.
  intro H; revert w; induction H as [v Hn | v0 v1 a0 a1 Hc H0 IH0 H1 IH1 | T bc a Hc]; intros w Hr.
  - exists []; split; [reflexivity |]; apply SSem.ProjInputIgnore.
    rewrite (val_rel_ty _ _ Hr), contains_ref_to in Hn; exact Hn.
  - pose proof (val_rel_ty _ _ Hr) as Ety.
    destruct (val_rel_pair _ _ _ Hr) as [w0 [w1 [-> [Hw0 Hw1]]]].
    destruct (IH0 _ Hw0) as [b0 [-> Hb0]].
    destruct (IH1 _ Hw1) as [b1 [-> Hb1]].
    exists (b0 ++ b1); split; [rewrite map_app; reflexivity |].
    apply SSem.ProjInputPair; [rewrite Ety, contains_ref_to in Hc; exact Hc | exact Hb0 | exact Hb1].
  - destruct (val_rel_borrow _ _ _ Hr)
      as [[l0 [u [u' [-> [E1 [-> Hu]]]]]] | [[l0 [t0 [-> [E1 ->]]]] | [k0 [t0 [-> [E1 ->]]]]]];
      inversion Hc as [q b e He | ]; subst; inversion He; subst.
    + exists [SV.VMutBor l0 (SV.VIgnored (SP.ty_of u))]; split.
      * simpl; rewrite (val_rel_ty _ _ Hu); reflexivity.
      * apply SSem.ProjInputMutBor; rewrite <- contains_ref_to.
        match goal with H2 : contains_ref (ty_of _) = false |- _ => rewrite (val_rel_ty _ _ Hu) in H2 end; exact H2.
    + exists [SV.VShrBor l0 t0]; split; [reflexivity |].
      apply SSem.ProjInputShrBor; rewrite <- contains_ref_to; assumption.
Qed.

Lemma val_contains_loc_to (l : loc) (v : SV.val) : SP.val_contains_loc l v -> val_contains_loc l (val_to v).
Proof. apply val_contains_loc_to_rel, val_rel_to. Qed.

Lemma out_contains_loc_to (l : loc) (v : SV.val) (a : list SV.val) :
  SP.val_contains_loc l v \/ SSem.abs_contains_loc l a -> val_contains_loc l (val_to v) \/ abs_contains_loc l (map val_to a).
Proof.
  intros [H | [e [He H]]]; [left; exact (val_contains_loc_to _ _ H) | right].
  exists (val_to e); split; [exact (in_map val_to _ _ He) | exact (val_contains_loc_to _ _ H)].
Qed.

Lemma proj_output_of_to (t : Base.ty) (x : val) (a' : list val) :
  proj_output (ty_to t) x a' -> exists v a, x = val_to v /\ a' = map val_to a /\ SSem.proj_output t v a.
Proof.
  intro H; remember (ty_to t) as T eqn:ET; revert t ET.
  induction H as [T Hn | t0 t1 v0 v1 a0 a1 Hc H0 IH0 H1 IH1 Hd | T V bc a Hc]; intros t ET.
  - subst; exists (SP.sym_of t), []; split; [rewrite sym_of_to; reflexivity | split; [reflexivity |]].
    apply SSem.ProjOutputSymbolic; rewrite <- contains_ref_to; congruence.
  - destruct (ty_to_pair _ _ _ ET) as [s0 [s1 [-> [-> ->]]]].
    destruct (IH0 _ eq_refl) as [w0 [b0 [-> [-> Hb0]]]].
    destruct (IH1 _ eq_refl) as [w1 [b1 [-> [-> Hb1]]]].
    exists (SV.VPair w0 w1), (b0 ++ b1); split; [reflexivity | split; [rewrite map_app; reflexivity |]].
    apply SSem.ProjOutputPair; [rewrite <- (contains_ref_to (Base.TPair s0 s1)); exact Hc | exact Hb0 | exact Hb1 |].
    intros l C0 C1; exact (Hd l (out_contains_loc_to _ _ _ C0) (out_contains_loc_to _ _ _ C1)).
  - destruct (ty_to_ref _ _ _ ET) as [k [t' [-> [-> ->]]]].
    inversion Hc as [? q k' u b loan Hvt Hent | ]; subst; simpl in Hvt; injection Hvt as <-.
    inversion Hent; subst.
    + exists (SV.VMutBor l (SP.sym_of t')), [SV.VMutLoan l t']; split; [| split; [reflexivity |]].
      * simpl; rewrite SVP.ty_of_sym_of, sym_of_to; reflexivity.
      * apply SSem.ProjOutputMut; rewrite <- contains_ref_to; congruence.
    + exists (SV.VShrBor l t'), [SV.VShrLoan l (SP.sym_of t')]; split; [reflexivity | split; [simpl; rewrite sym_of_to; reflexivity |]].
      apply SSem.ProjOutputShared; rewrite <- contains_ref_to; congruence.
Qed.

Lemma program_to_in (pr : Base.program) (f : fn) (fd' : fndecl) :
  In (f, fd') (program_to pr) -> exists fd, In (f, fd) pr /\ fd' = FromVanilla.fndecl_to fd.
Proof.
  unfold program_to, FromVanilla.program_to; intro H; apply in_map_iff in H as [[f0 fd] [E Hin]].
  injection E as <- <-; exists fd; auto.
Qed.

Lemma val_rel_no_dead_op (w : SV.val) (v : val) :
  val_rel w v -> no_bottoms v -> v = val_to w.
Proof.
  induction 1; intro Hn; simpl; try reflexivity.
  - f_equal; [apply IHval_rel1 | apply IHval_rel2]; intros [[dp [t Hd]] | [dp [t [bc [Hd Hdead]]]]]; apply Hn;
      [left; exists (PiProj 0 :: dp), t; constructor; exact Hd
      | right; exists (PiProj 0 :: dp), t, bc; split; [constructor; exact Hd | exact Hdead]
      | left; exists (PiProj 1 :: dp), t; constructor; exact Hd
      | right; exists (PiProj 1 :: dp), t, bc; split; [constructor; exact Hd | exact Hdead]].
  - exfalso; apply Hn; right; exists [], (ty_to t), (SingleBorrow VPEpsilon (BDead k)); split; [constructor | eexists; eexists; apply EntrySingle].
  - f_equal; apply IHval_rel; intros [[dp [t Hd]] | [dp [t [bc [Hd Hdead]]]]]; apply Hn;
      [left; exists (PiUnloan :: dp), t; constructor; exact Hd
      | right; exists (PiUnloan :: dp), t, bc; split; [constructor; exact Hd | exact Hdead]].
  - f_equal; apply IHval_rel; intros [[dp [t' Hd]] | [dp [t' [bc [Hd Hdead]]]]]; apply Hn;
      [left; exists (PiProj 0 :: dp), t'; constructor; exact Hd
      | right; exists (PiProj 0 :: dp), t', bc; split; [constructor; exact Hd | exact Hdead]].
  - f_equal; apply IHval_rel; intros [[dp [t' Hd]] | [dp [t' [bc [Hd Hdead]]]]]; apply Hn;
      [left; exists (PiProj 1 :: dp), t'; constructor; exact Hd
      | right; exists (PiProj 1 :: dp), t', bc; split; [constructor; exact Hd | exact Hdead]].
  - assert (E : w' = val_to w).
    { apply IHval_rel; intros [[dp [t Hd]] | [dp [t [bc [Hd Hdead]]]]]; apply Hn;
        [left; exists (PiUnbor VPEpsilon :: dp), t; econstructor; [apply EntrySingle | exact Hd]
        | right; exists (PiUnbor VPEpsilon :: dp), t, bc; split; [econstructor; [apply EntrySingle | exact Hd] | exact Hdead]]. }
    rewrite E; reflexivity.
Qed.

Lemma op_evals_no_bottoms (o : state) (op : op) (v : val) (o' : state) :
  op_evals o op v o' -> no_bottoms v.
Proof.
  induction 1 as [o o' p v _ Hnb _ | o0 o1 o2 op0 op1 v0 v1 _ IH0 _ IH1 | o o' op v t _ IH | o o' op v t _ IH | o].
  - exact Hnb.
  - intros [[dp [t Hd]] | [dp [t [bc [Hd Hdead]]]]]; inversion Hd; subst;
      [apply IH0; left | apply IH1; left | apply IH0; right | apply IH1; right]; eauto 6.
  - intros [[dp [t' Hd]] | [dp [t' [bc [Hd Hdead]]]]]; inversion Hd; subst;
      [apply IH; left | apply IH; right]; eauto 6.
  - intros [[dp [t' Hd]] | [dp [t' [bc [Hd Hdead]]]]]; inversion Hd; subst;
      [apply IH; left | apply IH; right]; eauto 6.
  - intros [[dp [t Hd]] | [dp [t [bc [Hd Hdead]]]]]; inversion Hd.
Qed.

Lemma call_evals_rel (pr : Base.program) (o : SS.state) (ov ov' : state) (p : place) (f : fn) (op : Base.op) :
  state_rel o ov -> call_evals (program_to pr) ov p f (op_to op) ov' ->
  exists o1, state_rel o1 ov' /\ SSem.call_evals pr o p f op o1.
Proof.
  intros Hs [t [ys [t_ret [body [Hin [op_v [oA [Hop [Hty [a_sigs [v_out [Hsig Hav]]]]]]]]]]]].
  destruct (program_to_in _ _ _ Hin) as [fd [Hfd Efd]].
  destruct fd as [nm ta tl tr bd]; unfold FromVanilla.fndecl_to in Efd; simpl in Efd; injection Efd as -> -> -> -> ->.
  destruct (op_evals_rel _ _ _ _ _ Hs Hop) as [w [oA' [Hw [HsA Hop']]]].
  pose proof (val_rel_no_dead_op _ _ Hw (op_evals_no_bottoms _ _ _ _ Hop)) as Ew; subst op_v.
  unfold val_ty in Hty; rewrite ty_of_val_to in Hty; apply ty_to_inj in Hty.
  inversion Hsig as [? ? ? a_in v_out' a_outs Hpi Hpo Hfresh]; subst.
  destruct (proj_input_rel _ _ _ Hpi (val_rel_to w)) as [a0 [-> Ha0]].
  destruct (proj_output_of_to _ _ _ Hpo) as [v0 [a1 [-> [-> Ha1]]]].
  rewrite <- map_app in Hav.
  destruct (assign_val_evals_rel _ _ _ _ _ _ (push_abs_rel _ _ _ _ HsA (Forall2_val_rel_to _)) (val_rel_to v0) Hav)
    as [o1 [Hs1 Hav1]].
  exists o1; split; [exact Hs1 |].
  exists (SP.ty_of w), tl, tr, bd; split.
  - exact Hfd.
  - exists w, oA'; split; [exact Hop' | split; [reflexivity |]].
    exists (a0 ++ a1), v0; split; [| exact Hav1].
    apply SSem.InstSig; [exact Ha0 | exact Ha1 |].
    intros l Hl; exact (not_state_contains_loc_rel _ _ _ Hs (Hfresh l (out_contains_loc_to _ _ _ Hl))).
Qed.

(** * The run *)

Scheme vstmt_evals_mut := Induction for stmt_evals Sort Prop
with vstmt_evals_lifted_mut := Induction for stmt_evals_lifted Sort Prop.

Lemma unit_states_rel (r : list (res * SS.state)) (r' : list (res * state)) :
  Forall2 res_rel r r' -> Forall2 state_rel (SSem.unit_states r) (unit_states r').
Proof.
  induction 1 as [| [x o] [x' o'] r r' [E Hs] _ IH]; simpl in *; [constructor | subst x'].
  destruct x; simpl; first [exact IH | constructor; assumption].
Qed.

Lemma non_unit_rel (r : list (res * SS.state)) (r' : list (res * state)) :
  Forall2 res_rel r r' -> Forall2 res_rel (SSem.non_unit r) (non_unit r').
Proof.
  induction 1 as [| [x o] [x' o'] r r' [E Hs] _ IH]; simpl in *; [constructor | subst x'].
  destruct x; simpl; first [exact IH | constructor; [split; [reflexivity | exact Hs] | exact IH]].
Qed.

Lemma reorgs_eval_sym (pr : Base.program) (o o1 : SS.state) (s : Base.stmt) (res : list (res * SS.state)) :
  clos_refl_trans _ SSem.env_reorg o o1 -> SSem.stmt_evals pr o1 s res -> SSem.stmt_evals pr o s res.
Proof.
  intro H; revert res; induction H as [x y Hxy | x | x y z _ IH1 _ IH2]; intros res Hev.
  - exact (SSem.EReorg _ _ _ _ _ Hxy Hev).
  - exact Hev.
  - exact (IH1 _ (IH2 _ Hev)).
Qed.

Lemma well_typed_reorgs (o o1 : SS.state) :
  VTyping.well_typed o -> clos_refl_trans _ SSem.env_reorg o o1 -> VTyping.well_typed o1.
Proof.
  intros Hw Hr; revert Hw; induction Hr as [x y Hxy | x | x y z _ IH1 _ IH2]; intro Hw.
  - exact (VT.env_reorg_typed _ _ Hw Hxy).
  - exact Hw.
  - exact (IH2 (IH1 Hw)).
Qed.

Lemma conservative_rel (pr : Base.program) (ov : state) (s' : stmt) (res' : list (res * state)) :
  stmt_evals (program_to pr) ov s' res' ->
  forall o s, VTyping.well_typed o -> state_rel o ov -> s' = stmt_to s ->
  exists res, Forall2 res_rel res res' /\ SSem.stmt_evals pr o s res.
Proof.
  intro H.
  apply (vstmt_evals_mut
    (fun pr' ov s' res' _ => pr' = program_to pr ->
       forall o s, VTyping.well_typed o -> state_rel o ov -> s' = stmt_to s ->
       exists res, Forall2 res_rel res res' /\ SSem.stmt_evals pr o s res)
    (fun pr' ovs s' rss _ => pr' = program_to pr ->
       forall os s, Forall VTyping.well_typed os -> Forall2 state_rel os ovs -> s' = stmt_to s ->
       exists rs, Forall2 (Forall2 res_rel) rs rss /\ SSem.stmt_evals_lifted pr os s rs))
    with (p := program_to pr); [ .. | exact H | reflexivity].
  (* EReturn *)
  - intros ov0 pr' _ o s Hw Hs Es; destruct s; simpl in Es; try discriminate.
    exists [(RRet, o)]; split; [constructor; [split; [reflexivity | exact Hs] | constructor] | apply SSem.EReturn].
  (* EPanic *)
  - intros ov0 pr' _ o s Hw Hs Es; destruct s; simpl in Es; try discriminate.
    exists [(RPanic, o)]; split; [constructor; [split; [reflexivity | exact Hs] | constructor] | apply SSem.EPanic].
  (* ESeq *)
  - intros pr' ov0 s0 s1 s0_res sis H0 IH0 Hl IHl Epr o s Hw Hs Es; destruct s; simpl in Es; try discriminate.
    injection Es as -> ->.
    destruct (IH0 Epr o _ Hw Hs eq_refl) as [r0 [Hr0 Hev0]].
    pose proof (forall_unit_states _ _ (VT.stmt_evals_typed _ _ _ _ Hw Hev0)) as Hall.
    destruct (IHl Epr (SSem.unit_states r0) _ Hall (unit_states_rel _ _ Hr0) eq_refl) as [rs [Hrs Hevl]].
    exists (concat rs ++ SSem.non_unit r0); split.
    + apply Forall2_app; [exact (Forall2_concat _ _ _ Hrs) | exact (non_unit_rel _ _ Hr0)].
    + exact (SSem.ESeq _ _ _ _ _ _ Hev0 Hevl).
  (* EAssign *)
  - intros ov0 p rv ov1 pr' Ha _ o s Hw Hs Es; destruct s; simpl in Es; try discriminate.
    injection Es as -> ->; destruct Hw as [Γ Ht].
    destruct (assign_evals_rel _ _ _ _ _ _ Ht Hs Ha) as [o1 [Hs1 Ha1]].
    exists [(RUnit, o1)]; split; [constructor; [split; [reflexivity | exact Hs1] | constructor] | apply SSem.EAssign; exact Ha1].
  (* EMatchSymbolic *)
  - intros ov0 ov1 ov2 p pi pi' v pr' l stm0 stm1 t0 t1 s0r s1r Hra Hv Hu0 Hu1 H0 IH0 H1 IH1 Epr o s Hw Hs Es.
    destruct s; simpl in Es; try discriminate; injection Es as -> -> ->.
    destruct (read_at_rel _ _ _ _ _ _ Hs Hra) as [pi0 [w [-> [Hrw Hra0]]]].
    assert (Hc : exists a b pi1, SP.ty_of (SV.VSymbolic (Base.TSum a b)) = Base.TSum a b /\
              t0 = ty_to a /\ t1 = ty_to b /\ pi' = fp_to pi1 /\
              (w = SV.VSymbolic (Base.TSum a b) /\ pi1 = pi0 \/
               w = SV.VShrLoan l (SV.VSymbolic (Base.TSum a b)) /\ pi1 = SSem.push_backf VPathsData.PiUnloan pi0)).
    { destruct Hv as [[-> ->] | [-> ->]].
      - destruct (val_rel_symbolic _ _ Hrw) as [T [-> ET]].
        destruct (ty_to_sum T _ _ (eq_sym ET)) as [a [b [-> [-> ->]]]].
        exists a, b, pi0; repeat split; left; split; reflexivity.
      - destruct (val_rel_shr_loan _ _ _ Hrw) as [w' [-> Hw']].
        destruct (val_rel_symbolic _ _ Hw') as [T [-> ET]].
        destruct (ty_to_sum T _ _ (eq_sym ET)) as [a [b [-> [-> ->]]]].
        exists a, b, (SSem.push_backf VPathsData.PiUnloan pi0); repeat split; [rewrite push_backf_unloan; reflexivity |].
        right; split; reflexivity. }
    destruct Hc as [a [b [pi1 [_ [-> [-> [-> Hsel]]]]]]].
    assert (HL : val_rel (SV.VLeft (SP.sym_of a) b) (VLeft (sym_of (ty_to a)) (ty_to b)))
      by (rewrite <- sym_of_to; constructor; apply val_rel_to).
    assert (HR : val_rel (SV.VRight a (SP.sym_of b)) (VRight (ty_to a) (sym_of (ty_to b))))
      by (rewrite <- sym_of_to; constructor; apply val_rel_to).
    destruct (state_updates_rel _ _ _ _ _ _ Hs HL Hu0) as [o0 [Hs0 Ho0]].
    destruct (state_updates_rel _ _ _ _ _ _ Hs HR Hu1) as [o1 [Hs1 Ho1]].
    pose proof (SVP.no_locs_left_of _ b (SVP.sym_of_no_locs a)) as Hn0.
    pose proof (SVP.no_locs_right_of _ a (SVP.sym_of_no_locs b)) as Hn1.
    destruct (IH0 Epr o0 _ (VT.state_updates_no_locs_typed _ _ _ _ Hw Hn0 Ho0) Hs0 eq_refl) as [r0 [Hr0 Hev0]].
    destruct (IH1 Epr o1 _ (VT.state_updates_no_locs_typed _ _ _ _ Hw Hn1 Ho1) Hs1 eq_refl) as [r1 [Hr1 Hev1]].
    exists (r0 ++ r1); split; [apply Forall2_app; assumption |].
    apply (SSem.EMatchSymbolic o o0 o1 _ pi0 pi1 w pr l _ _ a b r0 r1); assumption.
  (* EMatchLeft *)
  - intros ov0 p pr' l v v' s1 s2 res t Hr Hv H1 IH Epr o s Hw Hs Es.
    destruct s; simpl in Es; try discriminate; injection Es as -> -> ->.
    destruct (read_rel _ _ _ _ Hs Hr) as [w [Hwv Hread]].
    destruct (IH Epr o _ Hw Hs eq_refl) as [r [Er Hev]].
    exists r; split; [exact Er |].
    destruct Hv as [E | E]; subst v.
    + destruct (val_rel_left _ _ _ Hwv) as [w' [t0 [-> _]]].
      eapply SSem.EMatchLeft with (l := 0); [exact Hread | left; reflexivity | exact Hev].
    + destruct (val_rel_shr_loan _ _ _ Hwv) as [w2 [-> Hw2]].
      destruct (val_rel_left _ _ _ Hw2) as [w' [t0 [-> _]]].
      eapply SSem.EMatchLeft; [exact Hread | right; reflexivity | exact Hev].
  (* EMatchRight *)
  - intros ov0 pr' p l v v' s1 s2 res t Hr Hv H1 IH Epr o s Hw Hs Es.
    destruct s; simpl in Es; try discriminate; injection Es as -> -> ->.
    destruct (read_rel _ _ _ _ Hs Hr) as [w [Hwv Hread]].
    destruct (IH Epr o _ Hw Hs eq_refl) as [r [Er Hev]].
    exists r; split; [exact Er |].
    destruct Hv as [E | E]; subst v.
    + destruct (val_rel_right _ _ _ Hwv) as [w' [t0 [-> _]]].
      eapply SSem.EMatchRight with (l := 0); [exact Hread | left; reflexivity | exact Hev].
    + destruct (val_rel_shr_loan _ _ _ Hwv) as [w2 [-> Hw2]].
      destruct (val_rel_right _ _ _ Hw2) as [w' [t0 [-> _]]].
      eapply SSem.EMatchRight; [exact Hread | right; reflexivity | exact Hev].
  (* EReorg *)
  - intros pr' ov0 ov1 sv res Hre H1 IH Epr o s Hw Hs Es.
    destruct Hw as [Γ Ht].
    destruct (env_reorg_rel _ _ _ _ Ht Hs Hre) as [o1 [Hs1 Hr]].
    destruct (IH Epr o1 s (well_typed_reorgs _ _ (ex_intro _ Γ Ht) Hr) Hs1 Es) as [res0 [Er Hev]].
    exists res0; split; [exact Er | exact (reorgs_eval_sym _ _ _ _ _ Hr Hev)].
  (* ECall *)
  - intros ov0 pr' p f op ov1 Hc Epr o s Hw Hs Es; subst pr'.
    destruct s; simpl in Es; try discriminate; injection Es as -> -> ->.
    destruct (call_evals_rel _ _ _ _ _ _ _ Hs Hc) as [o1 [Hs1 Hc1]].
    exists [(RUnit, o1)]; split; [constructor; [split; [reflexivity | exact Hs1] | constructor] | apply SSem.ECall; exact Hc1].
  (* ENil *)
  - intros ov0 pr' _ o s Hw Hs Es; destruct s; simpl in Es; try discriminate.
    exists [(RUnit, o)]; split; [constructor; [split; [reflexivity | exact Hs] | constructor] | apply SSem.ENil].
  (* ELiftedNil *)
  - intros pr' sv _ os s Hw Hs Es; inversion Hs; subst.
    exists []; split; [constructor | apply SSem.ELiftedNil].
  (* ELiftedCons *)
  - intros pr' ov0 ovs sv r0' rs' Hl IHl H0 IH0 Epr os s Hw Hs Es.
    inversion Hs as [| o0 ov0' os' ovs' Hs0 Hss]; subst.
    inversion Hw as [| ? ? Hw0 Hws]; subst.
    destruct (IHl eq_refl os' s Hws Hss eq_refl) as [rs [Hrs Hevl]].
    destruct (IH0 eq_refl o0 s Hw0 Hs0 eq_refl) as [r0 [Hr0 Hev0]].
    exists (r0 :: rs); split; [constructor; assumption | exact (SSem.ELiftedCons _ _ _ _ _ _ Hevl Hev0)].
Qed.

