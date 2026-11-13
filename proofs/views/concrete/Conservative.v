From Stdlib Require Import List Relations.
Require Import Mechanization.semantics.views.concrete.ConcreteSemantics.
Require Import Mechanization.proofs.views.concrete.ConcreteSemantics.
Require Import Mechanization.proofs.views.concrete.operations.ValueOperations.
Require Import Mechanization.proofs.views.spec.FromVanilla.
Require Import Mechanization.semantics.common.data.Base Mechanization.proofs.common.lib Mechanization.proofs.common.operations.CommonOperations.
Require Mechanization.proofs.vanilla.stability.Stability.
Require Mechanization.proofs.vanilla.invariants.ConcreteTyping.
Require Mechanization.proofs.vanilla.concrete.BCSemantics Mechanization.proofs.vanilla.concrete.operations.ValueOperations.
Module BCLemmas := Mechanization.proofs.vanilla.concrete.BCSemantics.
Require Mechanization.proofs.vanilla.concrete.BCSemantics.
Module BCStateLemmas := Mechanization.proofs.vanilla.concrete.BCSemantics.
Require Import Mechanization.proofs.common.syntax.Syntax Mechanization.proofs.common.operations.CommonOperations.
Module VT := Mechanization.proofs.vanilla.invariants.ConcreteTyping.
Require Mechanization.proofs.vanilla.spec.ConcreteTyping.
Module VTyping := Mechanization.proofs.vanilla.spec.ConcreteTyping.
Import ListNotations.

Lemma ty_to_inj (a b : Base.ty) : ty_to a = ty_to b -> a = b.
Proof.
  revert b; induction a; destruct b; simpl; intro E; try discriminate; try reflexivity.
  all: injection E as E1 E2; f_equal; auto.
Qed.

Lemma ty_of_val_to (v : BC.val) : ty_of (val_to v) = ty_to (BCOps.ty_of v).
Proof. induction v; simpl; repeat match goal with H : _ = _ |- _ => rewrite H; clear H end; reflexivity. Qed.

Lemma bot_of_ty_to (t : Base.ty) : bot_of (ty_to t) = val_to (BCOps.bot_of t).
Proof. induction t; simpl; try reflexivity; rewrite IHt1, IHt2; reflexivity. Qed.

Lemma program_to_in (pr : Base.program) (f : fn) (fd' : fndecl) :
  In (f, fd') (program_to pr) -> exists fd, In (f, fd) pr /\ fd' = fndecl_to fd.
Proof.
  unfold program_to; intro H; apply in_map_iff in H as [[f0 fd] [E Hin]].
  injection E as <- <-; exists fd; auto.
Qed.

(** * Values and direct paths *)

Lemma dp_applies_to (dp : VPathsData.direct_path) (v w : BC.val) :
  BCOps.dp_applies dp v w -> dp_applies (dp_to dp) (val_to v) (val_to w).
Proof.
  induction 1; simpl; try (constructor; assumption).
  econstructor; [apply EntrySingle | exact IHdp_applies].
Qed.

Lemma dp_applies_of_to (dp : direct_path) (v : BC.val) (sv : val) :
  dp_applies dp (val_to v) sv ->
  exists dp0 w, dp = dp_to dp0 /\ sv = val_to w /\ BCOps.dp_applies dp0 v w.
Proof.
  remember (val_to v) as vv eqn:Ev; intro H; revert v Ev.
  induction H as [u | u0 u1 u d H IH | u0 u1 u d H IH | u0 u t d H IH | u0 u t d H IH
                  | u0 u l d H IH | t bc q l u0 u d He H IH]; intros v Ev.
  - exists [], v; repeat split; [exact Ev | constructor].
  - destruct v; simpl in Ev; try discriminate; injection Ev; intros; subst.
    destruct (IH _ eq_refl) as [d0 [w [-> [-> Hd]]]].
    exists (VPathsData.PiProj 0 :: d0), w; repeat split; constructor; exact Hd.
  - destruct v; simpl in Ev; try discriminate; injection Ev; intros; subst.
    destruct (IH _ eq_refl) as [d0 [w [-> [-> Hd]]]].
    exists (VPathsData.PiProj 1 :: d0), w; repeat split; constructor; exact Hd.
  - destruct v; simpl in Ev; try discriminate; injection Ev; intros; subst.
    destruct (IH _ eq_refl) as [d0 [w [-> [-> Hd]]]].
    exists (VPathsData.PiProj 0 :: d0), w; repeat split; constructor; exact Hd.
  - destruct v; simpl in Ev; try discriminate; injection Ev; intros; subst.
    destruct (IH _ eq_refl) as [d0 [w [-> [-> Hd]]]].
    exists (VPathsData.PiProj 1 :: d0), w; repeat split; constructor; exact Hd.
  - destruct v; simpl in Ev; try discriminate; injection Ev; intros; subst.
    destruct (IH _ eq_refl) as [d0 [w [-> [-> Hd]]]].
    exists (VPathsData.PiUnloan :: d0), w; repeat split; constructor; exact Hd.
  - destruct v; simpl in Ev; try discriminate; injection Ev; intros; subst;
      inversion He; subst; try discriminate.
    try match goal with E : BMut _ _ = BMut _ _ |- _ => injection E; intros; subst end.
    destruct (IH _ eq_refl) as [d0 [w [-> [-> Hd]]]].
    exists (VPathsData.PiUnbor :: d0), w; repeat split; constructor; exact Hd.
Qed.

(** * States and full paths *)

Lemma state_get_va_to (a : BCSemData.val_addr) (o : BCState.state) :
  state_get_va (va_to a) (state_to o) = option_map val_to (BCSem.state_get_va a o).
Proof.
  destruct a as [n x | n]; unfold state_to; simpl.
  - rewrite nth_error_map; destruct (nth_error (BCState.frames o) n) as [f|]; simpl;
      [destruct x; reflexivity | reflexivity].
  - rewrite nth_error_map; reflexivity.
Qed.

Lemma va_of_to (va : val_addr) : exists a, va = va_to a.
Proof. destruct va as [n x | n]; [exists (BCSemData.Inframes n x) | exists (BCSemData.Inanons n)]; reflexivity. Qed.

Lemma fp_applies_to (fp : BCSemData.full_path) (o : BCState.state) (v : BC.val) :
  BCSem.fp_applies fp o v -> fp_applies (fp_to fp) (state_to o) (val_to v).
Proof.
  intros [bigv [Hget Hdp]]; exists (val_to bigv); split.
  - unfold fp_to; simpl; rewrite state_get_va_to, Hget; reflexivity.
  - exact (dp_applies_to _ _ _ Hdp).
Qed.

Lemma fp_applies_of_to (pi : full_path) (o : BCState.state) (v : val) :
  fp_applies pi (state_to o) v ->
  exists pi0 w, pi = fp_to pi0 /\ v = val_to w /\ BCSem.fp_applies pi0 o w.
Proof.
  intros [bigv [Hget Hdp]].
  destruct pi as [va dp]; simpl in Hget, Hdp.
  destruct (va_of_to va) as [a ->].
  rewrite state_get_va_to in Hget.
  destruct (BCSem.state_get_va a o) as [b|] eqn:Hb; simpl in Hget; [| discriminate].
  injection Hget as <-.
  destruct (dp_applies_of_to _ _ _ Hdp) as [dp0 [w [-> [-> Hd]]]].
  exists (a, dp0), w; split; [reflexivity | split; [reflexivity |]].
  exists b; split; assumption.
Qed.

Lemma frame_set_to (x : var) (b : BC.val) (f : BCState.frame) :
  frame_set x (val_to b) (frame_to f) = frame_to (BCSem.frame_set x b f).
Proof. destruct x, f; reflexivity. Qed.

Lemma push_backf_to (s : VPathsData.dp_segment) (fp : BCSemData.full_path) :
  push_backf (seg_to s) (fp_to fp) = fp_to (BCSem.push_backf s fp).
Proof.
  unfold push_backf, BCSem.push_backf, push_back, VPaths.push_back, fp_to, dp_to; simpl.
  rewrite map_app; reflexivity.
Qed.

Lemma push_backf_proj (n : nat) (fp : BCSemData.full_path) :
  push_backf (PiProj n) (fp_to fp) = fp_to (BCSem.push_backf (VPathsData.PiProj n) fp).
Proof. exact (push_backf_to (VPathsData.PiProj n) fp). Qed.

Lemma push_backf_unloan (fp : BCSemData.full_path) :
  push_backf PiUnloan (fp_to fp) = fp_to (BCSem.push_backf VPathsData.PiUnloan fp).
Proof. exact (push_backf_to VPathsData.PiUnloan fp). Qed.

Lemma push_backf_unbor (fp : BCSemData.full_path) :
  push_backf (PiUnbor VPEpsilon) (fp_to fp) = fp_to (BCSem.push_backf VPathsData.PiUnbor fp).
Proof. exact (push_backf_to VPathsData.PiUnbor fp). Qed.

Lemma state_get_to (x : var) (o : BCState.state) :
  state_get x (state_to o) = option_map val_to (BCSem.state_get x o).
Proof.
  unfold state_get, BCSem.state_get, state_to; simpl.
  destruct (BCState.frames o) as [| f fr]; [reflexivity |].
  simpl; destruct x; reflexivity.
Qed.

Lemma seg_to_inj (a b : VPathsData.dp_segment) : seg_to a = seg_to b -> a = b.
Proof. destruct a, b; simpl; intro E; try discriminate; try reflexivity; injection E as ->; reflexivity. Qed.

Lemma dp_to_inj (a b : VPathsData.direct_path) : dp_to a = dp_to b -> a = b.
Proof.
  revert b; induction a as [| s a IH]; intros [| s' b] E; simpl in E; try discriminate; try reflexivity.
  injection E as Es Ed; f_equal; [exact (seg_to_inj _ _ Es) | exact (IH _ Ed)].
Qed.

Lemma fp_to_inj (a b : BCSemData.full_path) : fp_to a = fp_to b -> a = b.
Proof.
  destruct a as [a0 d0], b as [a1 d1]; unfold fp_to; simpl; intro E; injection E as Ea Ed.
  f_equal; [destruct a0, a1; simpl in Ea; try discriminate; injection Ea; intros; subst; reflexivity
           | exact (dp_to_inj _ _ Ed)].
Qed.

(** * Value predicates *)

Lemma has_outer_loan_b_to (v : BC.val) : has_outer_loan_b (val_to v) = BCOps.has_outer_loan_b v.
Proof. induction v; simpl; congruence. Qed.

(** * The one-statement relations, read back from a translated state *)

Lemma not_fp_inside_borrowed_val_conservative (fp : BCSemData.full_path) :
  ~ fp_inside_borrowed_val (fp_to fp) -> ~ BCSem.fp_inside_borrowed_val fp.
Proof.
  intros Hn [Hu | Hb]; apply Hn; unfold fp_inside_borrowed_val, fp_to, dp_to; simpl.
  - left; exact (in_map seg_to _ _ Hu).
  - right; exists VPEpsilon; exact (in_map seg_to _ _ Hb).
Qed.

(** * The borrow rules: [place_type] on a typed state *)

Lemma fp_applies_push (pi : BCSemData.full_path) (o : BCState.state) (big u : BC.val)
  (s : VPathsData.dp_segment) :
  BCSem.fp_applies pi o big -> BCOps.dp_applies [s] big u ->
  BCSem.fp_applies (BCSem.push_backf s pi) o u.
Proof.
  intros Hb Hd; destruct pi as [va dp]; unfold BCSem.push_backf, VPaths.push_back; simpl.
  apply BCStateLemmas.fp_applies_app; exists big; split; assumption.
Qed.

Lemma place_address_aux_type (Γ : loc -> Base.ty) (o : BCState.state) (pi : BCSemData.full_path)
  (big : BC.val) (p : projection) (k : mode) (pi' : BCSemData.full_path) (v : BC.val) :
  VTyping.labels_typed Γ o ->
  BCSem.place_address_aux o pi big p k pi' ->
  BCSem.fp_applies pi o big -> BCSem.fp_applies pi' o v ->
  projected_type (ty_to (BCOps.ty_of big)) p = Some (ty_to (BCOps.ty_of v)).
Proof.
  intros Ht H; revert v;
    induction H as [o pi big k | o pi u t p k pi' H IH | o pi u t p k pi' H IH
                    | o pi v0 v1 p k pi' H IH | o pi v0 v1 p k pi' H IH | o pi u p l pi' Hne H IH
                    | o pi u p k l pi' Hk H IH | o pi pi' u t p l pi'' Happ H IH];
    intros v Hbig Hv; cbn [projected_type BCOps.ty_of ty_to].
  - rewrite (BCStateLemmas.fp_applies_det _ _ _ _ Hbig Hv); reflexivity.
  - apply (IH Ht); [apply (fp_applies_push _ _ _ _ _ Hbig); constructor; constructor | exact Hv].
  - apply (IH Ht); [apply (fp_applies_push _ _ _ _ _ Hbig); constructor; constructor | exact Hv].
  - apply (IH Ht); [apply (fp_applies_push _ _ _ _ _ Hbig); constructor; constructor | exact Hv].
  - apply (IH Ht); [apply (fp_applies_push _ _ _ _ _ Hbig); constructor; constructor | exact Hv].
  - apply (IH Ht); [apply (fp_applies_push _ _ _ _ _ Hbig); constructor; constructor | exact Hv].
  - apply (IH Ht); [apply (fp_applies_push _ _ _ _ _ Hbig); constructor; constructor | exact Hv].
  - assert (E : t = BCOps.ty_of u).
    { pose proof (Ht _ (ex_intro _ pi Hbig)) as H1; pose proof (Ht _ (ex_intro _ pi' Happ)) as H2.
      simpl in H1, H2; congruence. }
    rewrite E; exact (IH Ht v Happ Hv).
Qed.

Lemma place_type_to (Γ : loc -> Base.ty) (o : BCState.state) (p : place) (k : mode)
  (pi : BCSemData.full_path) (v : BC.val) :
  VTyping.labels_typed Γ o -> BCSem.read_at o p k pi v ->
  place_type (state_to o) p = Some (ty_to (BCOps.ty_of v)).
Proof.
  intros Ht [[big [Hget Haux]] Hv]; unfold place_type; rewrite state_get_to, Hget; simpl.
  rewrite ty_of_val_to.
  apply (place_address_aux_type Γ o _ big _ k pi v Ht Haux); [| exact Hv].
  exists big; split; [| constructor].
  unfold BCSem.state_get, BCSem.frames_get in Hget; simpl.
  destruct (BCState.frames o); [discriminate | exact Hget].
Qed.

Lemma shr_pair_to (w : BC.val) (l : loc) :
  match val_to w with
  | VShrLoan l_old v' => (l_old, VShrLoan l_old v')
  | _ => (l, VShrLoan l (val_to w))
  end =
  (fst (match w with
        | BC.VShrLoan l_old w' => (l_old, BC.VShrLoan l_old w')
        | _ => (l, BC.VShrLoan l w)
        end),
   val_to (snd (match w with
                | BC.VShrLoan l_old w' => (l_old, BC.VShrLoan l_old w')
                | _ => (l, BC.VShrLoan l w)
                end))).
Proof. destruct w; reflexivity. Qed.

(** * The translation up to dead references *)

Lemma val_rel_to (w : BC.val) : val_rel w (val_to w).
Proof.
  induction w; simpl; try (constructor; assumption).
  rewrite ty_of_val_to; constructor; assumption.
Qed.

Lemma val_rel_ty (w : BC.val) (v : val) : val_rel w v -> ty_of v = ty_to (BCOps.ty_of w).
Proof.
  induction 1; simpl; try reflexivity;
    try (rewrite IHval_rel; reflexivity); rewrite IHval_rel1, IHval_rel2; reflexivity.
Qed.

Lemma val_rel_pair (w : BC.val) (a' b' : val) :
  val_rel w (VPair a' b') -> exists a b, w = BC.VPair a b /\ val_rel a a' /\ val_rel b b'.
Proof. intro H; inversion H; subst; eauto. Qed.

Lemma val_rel_left (w : BC.val) (v' : val) (t : ty) :
  val_rel w (VLeft v' t) -> exists w' t0, w = BC.VLeft w' t0 /\ val_rel w' v' /\ t = ty_to t0.
Proof. intro H; inversion H; subst; eauto. Qed.

Lemma val_rel_right (w : BC.val) (v' : val) (t : ty) :
  val_rel w (VRight t v') -> exists w' t0, w = BC.VRight t0 w' /\ val_rel w' v' /\ t = ty_to t0.
Proof. intro H; inversion H; subst; eauto. Qed.

Lemma val_rel_shr_loan (w : BC.val) (l : loc) (v' : val) :
  val_rel w (VShrLoan l v') -> exists w', w = BC.VShrLoan l w' /\ val_rel w' v'.
Proof. intro H; inversion H; subst; eauto. Qed.

Lemma val_rel_mut_loan (w : BC.val) (l : loc) (t : ty) :
  val_rel w (VMutLoan l t) -> exists t0, w = BC.VMutLoan l t0 /\ t = ty_to t0.
Proof. intro H; inversion H; subst; eauto. Qed.

Lemma val_rel_borrow (w : BC.val) (t : ty) (bc : borrow_content) :
  val_rel w (VBorrow t bc) ->
  (exists l u u', w = BC.VMutBor l u /\ t = ty_to (BCOps.ty_of u) /\
     bc = SingleBorrow VPEpsilon (BMut l u') /\ val_rel u u') \/
  (exists l t0, w = BC.VShrBor l t0 /\ t = ty_to t0 /\
     bc = SingleBorrow VPEpsilon (BShared l (ty_to t0))) \/
  (exists k t0, w = BC.VBot (Base.TRef k t0) /\ t = ty_to t0 /\
     bc = SingleBorrow VPEpsilon (BDead k)).
Proof. intro H; inversion H; subst; eauto 10. Qed.

Lemma dp_applies_rel (w : BC.val) (v : val) (dp : direct_path) (sv : val) :
  val_rel w v -> dp_applies dp v sv ->
  exists dp0 u, dp = dp_to dp0 /\ val_rel u sv /\ BCOps.dp_applies dp0 w u.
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

Lemma dp_applies_to_rel (w : BC.val) (vv : val) (dp0 : VPathsData.direct_path) (u : BC.val) :
  val_rel w vv -> BCOps.dp_applies dp0 w u ->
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

Lemma is_borrow_loan_rel (l : loc) (w : BC.val) (vv : val) :
  val_rel w vv -> BCOps.is_borrow_loan l w -> is_borrow_loan l vv.
Proof.
  intros Hr Hb; destruct Hb; inversion Hr; subst.
  - apply IsMutEntry; eapply HasMutEntry; apply EntrySingle.
  - apply IsShrEntry; eapply HasShrEntry; apply EntrySingle.
  - apply IsMutLoan.
  - apply IsShrLoan.
Qed.

Lemma no_bottoms_rel (w : BC.val) (v : val) : val_rel w v -> no_bottoms v -> BCOps.no_bottoms w.
Proof.
  intros Hr Hn [dp [t Hd]].
  destruct (dp_applies_to_rel _ _ _ _ Hr Hd) as [sv [Hsv Hrel]].
  inversion Hrel; subst; apply Hn.
  - left; eexists; eexists; exact Hsv.
  - right; eexists; eexists; eexists; split; [exact Hsv | eexists; eexists; apply EntrySingle].
Qed.

Lemma no_mut_loans_rel (w : BC.val) (v : val) : val_rel w v -> no_mut_loans v -> BCOps.no_mut_loans w.
Proof.
  intros Hr Hn [dp [l [t Hd]]].
  destruct (dp_applies_to_rel _ _ _ _ Hr Hd) as [sv [Hsv Hrel]].
  inversion Hrel; subst; apply Hn; eexists; eexists; eexists; exact Hsv.
Qed.

Lemma no_loans_rel (w : BC.val) (v : val) : val_rel w v -> no_loans v -> BCOps.no_loans w.
Proof.
  intros Hr [Hm Hs]; split; [exact (no_mut_loans_rel _ _ Hr Hm) |].
  intros [dp [l [u Hd]]].
  destruct (dp_applies_to_rel _ _ _ _ Hr Hd) as [sv [Hsv Hrel]].
  inversion Hrel; subst; apply Hs; eexists; eexists; eexists; exact Hsv.
Qed.

Lemma has_outer_loan_rel (w : BC.val) (v : val) :
  val_rel w v -> has_outer_loan_b v = BCOps.has_outer_loan_b w.
Proof. induction 1; simpl; congruence. Qed.

Lemma val_rel_no_dead (w : BC.val) (v : val) : val_rel w v -> val_no_dead v -> v = val_to w.
Proof.
  induction 1; intro Hn; simpl; try reflexivity.
  - f_equal; [apply IHval_rel1 | apply IHval_rel2]; intros dp t bc Hd;
      [apply (Hn (PiProj 0 :: dp) t bc) | apply (Hn (PiProj 1 :: dp) t bc)]; constructor; exact Hd.
  - exfalso; apply (Hn [] _ _ (DPNil _)); eexists; eexists; apply EntrySingle.
  - f_equal; apply IHval_rel; intros dp t bc Hd; apply (Hn (PiUnloan :: dp) t bc); constructor; exact Hd.
  - f_equal; apply IHval_rel; intros dp t' bc Hd; apply (Hn (PiProj 0 :: dp) t' bc); constructor; exact Hd.
  - f_equal; apply IHval_rel; intros dp t' bc Hd; apply (Hn (PiProj 1 :: dp) t' bc); constructor; exact Hd.
  - assert (E : w' = val_to w).
    { apply IHval_rel; intros dp t bc Hd; apply (Hn (PiUnbor VPEpsilon :: dp) t bc).
      econstructor; [apply EntrySingle | exact Hd]. }
    rewrite E, ty_of_val_to; reflexivity.
Qed.

(** * States up to dead references *)

Lemma state_rel_to (o : BCState.state) : state_rel o (state_to o).
Proof.
  destruct o as [fr an]; split; simpl.
  - induction fr as [| f fr IH]; simpl; constructor; [repeat split; apply val_rel_to | exact IH].
  - induction an as [| a an IH]; simpl; constructor; [apply val_rel_to | exact IH].
Qed.

Lemma state_get_va_rel (o : BCState.state) (ov : state) (a : BCSemData.val_addr) (v : val) :
  state_rel o ov -> state_get_va (va_to a) ov = Some v ->
  exists w, BCSem.state_get_va a o = Some w /\ val_rel w v.
Proof.
  intros [Hf Ha] Hg; destruct a as [n x | n]; simpl in *.
  - destruct (nth_error (frames ov) n) as [f'|] eqn:Hf'; simpl in Hg; [| discriminate]; injection Hg as <-.
    destruct (Forall2_nth_error_r _ _ _ _ _ Hf Hf') as [f [Hfn [H1 [H2 H3]]]].
    rewrite Hfn; simpl; exists (BCSem.frame_get x f); split; [reflexivity | destruct x; assumption].
  - destruct (Forall2_nth_error_r _ _ _ _ _ Ha Hg) as [w [Hw Hr]]; exists w; split; assumption.
Qed.

Lemma state_get_va_to_rel (o : BCState.state) (ov : state) (a : BCSemData.val_addr) (w : BC.val) :
  state_rel o ov -> BCSem.state_get_va a o = Some w ->
  exists v, state_get_va (va_to a) ov = Some v /\ val_rel w v.
Proof.
  intros [Hf Ha] Hg; destruct a as [n x | n]; simpl in *.
  - destruct (nth_error (BCState.frames o) n) as [f|] eqn:Hfn; simpl in Hg; [| discriminate]; injection Hg as <-.
    destruct (Forall2_nth_error_l _ _ _ _ _ Hf Hfn) as [f' [Hf' [H1 [H2 H3]]]].
    rewrite Hf'; simpl; exists (frame_get x f'); split; [reflexivity | destruct x; assumption].
  - destruct (Forall2_nth_error_l _ _ _ _ _ Ha Hg) as [v [Hv Hr]]; exists v; split; assumption.
Qed.

Lemma fp_applies_rel (o : BCState.state) (ov : state) (pi : full_path) (v : val) :
  state_rel o ov -> fp_applies pi ov v ->
  exists pi0 w, pi = fp_to pi0 /\ val_rel w v /\ BCSem.fp_applies pi0 o w.
Proof.
  intros Hs [bigv [Hget Hdp]]; destruct pi as [va dp]; simpl in *.
  destruct (va_of_to va) as [a ->].
  destruct (state_get_va_rel _ _ _ _ Hs Hget) as [b [Hb Hr]].
  destruct (dp_applies_rel _ _ _ _ Hr Hdp) as [dp0 [w [-> [Hw Hd]]]].
  exists (a, dp0), w; split; [reflexivity | split; [exact Hw |]]; exists b; split; assumption.
Qed.

Lemma fp_applies_to_rel (o : BCState.state) (ov : state) (pi0 : BCSemData.full_path) (w : BC.val) :
  state_rel o ov -> BCSem.fp_applies pi0 o w ->
  exists v, fp_applies (fp_to pi0) ov v /\ val_rel w v.
Proof.
  intros Hs [b [Hb Hd]].
  destruct (state_get_va_to_rel _ _ _ _ Hs Hb) as [bigv [Hget Hr]].
  destruct (dp_applies_to_rel _ _ _ _ Hr Hd) as [sv [Hsv Hu]].
  exists sv; split; [exists bigv; split; [exact Hget | exact Hsv] | exact Hu].
Qed.

Lemma frame_set_rel (x : var) (b : BC.val) (b' : val) (f : BCState.frame) (f' : frame) :
  frame_rel f f' -> val_rel b b' -> frame_rel (BCSem.frame_set x b f) (frame_set x b' f').
Proof. intros [H1 [H2 H3]] Hr; destruct x; (split; [| split]); simpl; assumption. Qed.

Lemma state_set_va_rel (o : BCState.state) (ov ov' : state) (a : BCSemData.val_addr) (b : BC.val) (b' : val) :
  state_rel o ov -> val_rel b b' -> state_set_va (va_to a) b' ov ov' ->
  exists o1, state_rel o1 ov' /\ BCSem.state_set_va a b o o1.
Proof.
  intros [Hf Ha] Hr H; destruct o as [fr an]; simpl in *.
  destruct a as [n x | n]; simpl in H; inversion H; subst; simpl in *.
  - match goal with Hn : nth_error _ n = Some _ |- _ =>
      destruct (Forall2_nth_error_r _ _ _ _ _ Hf Hn) as [f [Hfn Hff]] end.
    match goal with Hu : list_update _ (frame_set x b' _) _ _ |- _ =>
      destruct (list_update_rel frame_rel _ _ _ _ _ _ Hf Hu (frame_set_rel x _ _ _ _ Hff Hr)) as [fr1 [Hu1 Hf1]] end.
    exists {| BCState.frames := fr1; BCState.anons := an |}; split;
      [split; assumption | econstructor; eassumption].
  - match goal with Hu : CommonOperations.list_update _ _ _ _ |- _ =>
      destruct (list_update_rel val_rel _ _ _ _ b _ Ha Hu Hr) as [an1 [Hu1 Ha1]] end.
    exists {| BCState.frames := fr; BCState.anons := an1 |}; split;
      [split; assumption | constructor; exact Hu1].
Qed.

Lemma val_updates_rel (w : BC.val) (v : val) (x : BC.val) (y : val) (dp0 : VPathsData.direct_path) (v' : val) :
  val_rel w v -> val_rel x y -> val_updates (dp_to dp0) v y v' ->
  exists q, val_rel q v' /\ BCOps.val_updates dp0 w x q.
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
    exists (BC.VLeft q t0); split; [constructor; exact Hq | constructor; exact Hup].
  - destruct dp0 as [| [] dp0]; simpl in Ed; try discriminate; injection Ed; intros; subst.
    destruct (val_rel_right _ _ _ Hr) as [w' [t0 [-> [Hw' ->]]]].
    destruct (IH Hx _ _ eq_refl Hw') as [q [Hq Hup]].
    exists (BC.VRight t0 q); split; [constructor; exact Hq | constructor; exact Hup].
  - destruct dp0 as [| [] dp0]; simpl in Ed; try discriminate; injection Ed; intros; subst.
    destruct (val_rel_pair _ _ _ Hr) as [a [b [-> [Ha Hb]]]].
    destruct (IH Hx _ _ eq_refl Ha) as [q [Hq Hup]].
    exists (BC.VPair q b); split; [constructor; assumption | constructor; exact Hup].
  - destruct dp0 as [| [] dp0]; simpl in Ed; try discriminate; injection Ed; intros; subst.
    destruct (val_rel_pair _ _ _ Hr) as [a [b [-> [Ha Hb]]]].
    destruct (IH Hx _ _ eq_refl Hb) as [q [Hq Hup]].
    exists (BC.VPair a q); split; [constructor; assumption | constructor; exact Hup].
  - destruct dp0 as [| [] dp0]; simpl in Ed; try discriminate; injection Ed; intros; subst.
    destruct (val_rel_shr_loan _ _ _ Hr) as [w' [-> Hw']].
    destruct (IH Hx _ _ eq_refl Hw') as [q [Hq Hup]].
    exists (BC.VShrLoan l q); split; [constructor; exact Hq | constructor; exact Hup].
  - destruct dp0 as [| [] dp0]; simpl in Ed; try discriminate; injection Ed; intros; subst.
    destruct (val_rel_borrow _ _ _ Hr)
      as [[l0 [x0 [x' [-> [-> [-> Hx0]]]]]] | [[l0 [t0 [-> [-> ->]]]] | [k [t0 [-> [-> ->]]]]]];
      inversion Hent; subst; try discriminate.
    try match goal with E : BMut _ _ = BMut _ _ |- _ => injection E; intros; subst end.
    match goal with Hb : borrow_updates _ _ _ _ |- _ => inversion Hb; subst end.
    destruct (IH Hx _ _ eq_refl Hx0) as [q [Hq Hup]].
    exists (BC.VMutBor lb q); split; [| constructor; exact Hup].
    rewrite <- (Mechanization.proofs.vanilla.concrete.operations.ValueOperations.val_updates_ty _ _ _ _ Hup); constructor; exact Hq.
Qed.

Lemma state_updates_rel (o : BCState.state) (ov ov' : state) (fp : BCSemData.full_path) (x : BC.val) (y : val) :
  state_rel o ov -> val_rel x y -> state_updates (fp_to fp) ov y ov' ->
  exists o1, state_rel o1 ov' /\ BCSem.state_updates fp o x o1.
Proof.
  intros Hs Hx [bigv [bigv' [Hget [Hvu Hset]]]]; unfold fp_to in *; simpl in *.
  destruct (state_get_va_rel _ _ _ _ Hs Hget) as [b [Hb Hr]].
  destruct (val_updates_rel _ _ _ _ _ _ Hr Hx Hvu) as [b' [Hb' Hvb]].
  destruct (state_set_va_rel _ _ _ _ _ _ Hs Hb' Hset) as [o1 [Hs1 Hsb]].
  exists o1; split; [exact Hs1 | exists b, b'; auto].
Qed.

Lemma place_address_aux_rel (o : BCState.state) (ov : state) (pi : full_path) (v : val)
  (pc : projection) (k : mode) (pi' : full_path) :
  state_rel o ov -> place_address_aux ov pi v pc k pi' ->
  forall (piB : BCSemData.full_path) (vB : BC.val),
    pi = fp_to piB -> val_rel vB v ->
    exists pi1, pi' = fp_to pi1 /\ BCSem.place_address_aux o piB vB pc k pi1.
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
    destruct (IHplace_address_aux Hs pi1 (BC.VShrLoan l u) eq_refl (RelShrLoan _ _ _ Hu)) as [q [-> Hq]].
    eexists; split; [reflexivity | econstructor; [exact Happ | exact Hq]].
Qed.

Lemma state_get_rel (o : BCState.state) (ov : state) (x : var) (v : val) :
  state_rel o ov -> state_get x ov = Some v ->
  exists w, BCSem.state_get x o = Some w /\ val_rel w v.
Proof.
  intros [Hf _] Hg; destruct o as [fr an]; unfold state_get, BCSem.state_get in *; simpl in *.
  destruct (frames ov) as [| f' fr']; [discriminate |]; injection Hg as <-.
  inversion Hf as [| f fr0 ? ? [H1 [H2 H3]] _]; subst.
  simpl; exists (BCSem.frame_get x f); split; [reflexivity | destruct x; assumption].
Qed.

Lemma place_address_rel (o : BCState.state) (ov : state) (p : place) (k : mode) (pi : full_path) :
  state_rel o ov -> place_address ov p k pi ->
  exists pi0, pi = fp_to pi0 /\ BCSem.place_address o p k pi0.
Proof.
  intros Hs [bigv [Hget Haux]].
  destruct (state_get_rel _ _ _ _ Hs Hget) as [b [Hb Hr]].
  destruct (place_address_aux_rel _ _ _ _ _ _ _ Hs Haux (BCSemData.Inframes 0 (snd p), []) b eq_refl Hr)
    as [pi0 [-> Hp]].
  exists pi0; split; [reflexivity | exists b; split; assumption].
Qed.

Lemma read_at_rel (o : BCState.state) (ov : state) (p : place) (k : mode) (pi : full_path) (v : val) :
  state_rel o ov -> read_at ov p k pi v ->
  exists pi0 w, pi = fp_to pi0 /\ val_rel w v /\ BCSem.read_at o p k pi0 w.
Proof.
  intros Hs [Hpa Happ].
  destruct (place_address_rel _ _ _ _ _ Hs Hpa) as [pi0 [-> Hp]].
  destruct (fp_applies_rel _ _ _ _ Hs Happ) as [pi1 [w [Epi [Hw Hfp]]]].
  assert (pi1 = pi0) as -> by (symmetry; exact (fp_to_inj _ _ Epi)).
  exists pi0, w; split; [reflexivity | split; [exact Hw | split; assumption]].
Qed.

Lemma read_rel (o : BCState.state) (ov : state) (p : place) (v : val) :
  state_rel o ov -> read ov p MImm v ->
  exists w, val_rel w v /\ BCSem.read o p MImm w.
Proof.
  intros Hs [pi Hr]; destruct (read_at_rel _ _ _ _ _ _ Hs Hr) as [pi0 [w [_ [Hw Hra]]]].
  exists w; split; [exact Hw | exists pi0; exact Hra].
Qed.

Lemma not_state_contains_loc_rel (l : loc) (o : BCState.state) (ov : state) :
  state_rel o ov -> ~ state_contains_loc l ov -> ~ BCSem.state_contains_loc l o.
Proof.
  intros Hs Hn Hc; apply Hn; inversion Hc as [? fp w ? Happ Hloc]; subst.
  destruct (fp_applies_to_rel _ _ _ _ Hs Happ) as [v [Hf Hr]].
  exact (SCL _ _ _ _ Hf (is_borrow_loan_rel _ _ _ Hr Hloc)).
Qed.

Lemma not_state_contains_shr_bor_rel (l : loc) (o : BCState.state) (ov : state) :
  state_rel o ov -> ~ state_contains_shr_bor l ov -> ~ BCSem.state_contains_shr_bor l o.
Proof.
  intros Hs Hn Hc; apply Hn; inversion Hc as [? t ? fp Happ]; subst.
  destruct (fp_applies_to_rel _ _ _ _ Hs Happ) as [v [Hv Hr]]; inversion Hr; subst.
  exact (SCSB l _ _ _ Hv (HasShrEntry _ _ _ _ _ (EntrySingle _ _))).
Qed.

Lemma place_type_rel (o : BCState.state) (ov : state) (p : place) :
  state_rel o ov -> place_type ov p = place_type (state_to o) p.
Proof.
  intros Hs; unfold place_type; rewrite state_get_to.
  destruct (state_get (snd p) ov) as [v|] eqn:Hg.
  - destruct (state_get_rel _ _ _ _ Hs Hg) as [w [Hw Hr]]; rewrite Hw; simpl.
    rewrite (val_rel_ty _ _ Hr), ty_of_val_to; reflexivity.
  - destruct Hs as [Hf _]; destruct o as [fr an]; unfold state_get, BCSem.state_get in *; simpl in *.
    destruct (frames ov); [| discriminate]; inversion Hf; subst; reflexivity.
Qed.

(** * The one-statement relations, read back up to dead references *)

Lemma push_anon_rel (w : BC.val) (v : val) (o : BCState.state) (ov : state) :
  state_rel o ov -> val_rel w v -> state_rel (BCSem.push_anon w o) (push_anon v ov).
Proof. intros [Hf Ha] Hr; split; [exact Hf | constructor; assumption]. Qed.

Lemma assign_val_evals_rel (o : BCState.state) (ov ov' : state) (p : place) (w : BC.val) (v : val) :
  state_rel o ov -> val_rel w v -> assign_val_evals ov p v ov' ->
  exists o1, state_rel o1 ov' /\ BCSem.assign_val_evals o p w o1.
Proof.
  intros Hs Hr H; inversion H; subst.
  match goal with Hrw : read_write _ _ MMut ?vp _ ?ob |- _ => destruct Hrw as [pi [Hra Hup]] end.
  destruct (read_at_rel _ _ _ _ _ _ Hs Hra) as [pi0 [vp0 [-> [Hvp Hra0]]]].
  destruct (state_updates_rel _ _ _ _ _ _ Hs Hr Hup) as [ob [Hsb Hupb]].
  exists (BCSem.push_anon vp0 ob); split; [apply push_anon_rel; assumption |].
  constructor; [exists pi0; split; assumption |].
  match goal with Hn : ~ has_outer_loan _ |- _ =>
    intro C; apply Hn; unfold has_outer_loan; rewrite (has_outer_loan_rel _ _ Hvp); exact C end.
Qed.

Lemma pop_frame_rel (o : BCState.state) (ov ov' : state) (v : val) :
  state_rel o ov -> pop_frame ov v ov' ->
  exists w o1, val_rel w v /\ state_rel o1 ov' /\ BCSem.pop_frame o w o1.
Proof.
  intros Hs H; destruct H as [ov fr v vi vl Hfr Hli Hii Hnb Hnl].
  destruct o as [frs an]; destruct Hs as [Hf Ha]; simpl in *; rewrite Hfr in Hf.
  inversion Hf as [| fB fv fr2 frv [Elv [Eiv Erv]] Hfr2]; subst; simpl in *.
  exists (BCState.retv fB), {| BCState.frames := fr2; BCState.anons := BCState.inv fB :: BCState.locv fB :: an |}.
  split; [exact Erv | split; [split; [exact Hfr2 | simpl; constructor; [exact Eiv | constructor; [exact Elv | exact Ha]]] |]].
  refine (BCSem.PopFrame {| BCState.frames := fB :: fr2; BCState.anons := an |} fr2 (BCState.retv fB) (BCState.inv fB) (BCState.locv fB)
            ltac:(destruct fB; reflexivity) _ _ (no_bottoms_rel _ _ Erv Hnb) (no_loans_rel _ _ Erv Hnl)).
  - intro C; apply Hli; unfold has_outer_loan; rewrite (has_outer_loan_rel _ _ Elv); exact C.
  - intro C; apply Hii; unfold has_outer_loan; rewrite (has_outer_loan_rel _ _ Eiv); exact C.
Qed.

Lemma exit_fn_rel (p : place) (r : BCSemData.stmt_res) (rv : stmt_res) (r' : stmt_res) :
  res_rel r rv -> exit_fn p rv r' ->
  exists r2, res_rel r2 r' /\ BCSem.exit_fn p r r2.
Proof.
  intros Hr H; destruct r as [| x o], rv as [| x' ov]; simpl in Hr; try contradiction.
  - inversion H; subst; exists BCSemData.NoFuel; split; [exact I | constructor].
  - destruct Hr as [<- Hs]; inversion H; subst.
    + exists (BCSemData.Finished RPanic o); split; [split; [reflexivity | exact Hs] | constructor].
    + match goal with Hp : pop_frame _ _ _ |- _ =>
        destruct (pop_frame_rel _ _ _ _ Hs Hp) as [w [o1 [Hw [Hs1 Hpop]]]] end.
      match goal with Ha : assign_val_evals _ _ _ _ |- _ =>
        destruct (assign_val_evals_rel _ _ _ _ _ _ Hs1 Hw Ha) as [o2 [Hs2 Hav]] end.
      exists (BCSemData.Finished RUnit o2); split; [split; [reflexivity | exact Hs2] | econstructor; eassumption].
Qed.

Lemma env_reorg_rel (o : BCState.state) (ov ov' : state) :
  state_rel o ov -> env_reorg ov ov' ->
  exists o1, state_rel o1 ov' /\ clos_refl_trans _ BCSem.env_reorg o o1.
Proof.
  intros Hs H; inversion H; subst.
  - (* ReorgEndShrLoan *)
    match goal with Hf : fp_applies _ ov (VShrLoan _ _) |- _ =>
      destruct (fp_applies_rel _ _ _ _ Hs Hf) as [pi0 [w [-> [Hw Happ]]]] end.
    destruct (val_rel_shr_loan _ _ _ Hw) as [u [-> Hu]].
    match goal with Hu' : state_updates _ _ _ _ |- _ =>
      destruct (state_updates_rel _ _ _ _ _ _ Hs Hu Hu') as [o1 [Hs1 Hsb]] end.
    exists o1; split; [exact Hs1 | apply rt_step].
    eapply BCSem.ReorgEndShrLoan with (pi := pi0) (l := l) (v := u).
    + match goal with Hn : ~ state_contains_shr_bor _ _ |- _ => exact (not_state_contains_shr_bor_rel _ _ _ Hs Hn) end.
    + exact Happ.
    + exact Hsb.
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
      destruct (state_updates_rel _ _ _ _ (BC.VBot (Base.TRef TShr t0)) _ Hs
                  (RelDead TShr t0) Hu') as [oB [HsB HsbB]] end.
    exists oB; split; [exact HsB | apply rt_step].
    eapply BCSem.ReorgEndShrBor with (fp := pi0) (l := l) (t := t0).
    + apply not_fp_inside_borrowed_val_conservative; assumption.
    + exact Happ.
    + exact HsbB.
  - (* ReorgEndMutEntry *)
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
    match goal with Hu' : state_updates (fp_to pi0) _ (VBorrow _ _) _ |- _ =>
      destruct (state_updates_rel _ _ _ _ (BC.VBot (Base.TRef TMut (BCOps.ty_of wu))) _ Hs
                  (RelDead TMut (BCOps.ty_of wu)) Hu') as [oA [HsA HsbA]] end.
    match goal with Hf : fp_applies ?owner _ (VMutLoan _ _) |- _ =>
      destruct (fp_applies_rel _ _ _ _ HsA Hf) as [own0 [wl [-> [Hwl Hown]]]] end.
    destruct (val_rel_mut_loan _ _ _ Hwl) as [tl [-> ->]].
    match goal with Hu' : state_updates (fp_to own0) _ _ _ |- _ =>
      destruct (state_updates_rel _ _ _ _ _ _ HsA Hu Hu') as [oB [HsB HupB]] end.
    exists oB; split; [exact HsB | apply rt_step].
    eapply BCSem.ReorgEndMutBor with (fp := pi0) (owner := own0) (o1 := oA) (l := l) (v := wu) (t := tl).
    + apply not_fp_inside_borrowed_val_conservative; assumption.
    + exact Happ.
    + exact (no_loans_rel _ _ Hu ltac:(assumption)).
    + exact HsbA.
    + exact Hown.
    + exact HupB.
  - (* ReorgDropDead: vanilla already holds the bottom *)
    match goal with Hf : fp_applies _ ov (VBorrow _ _) |- _ =>
      destruct (fp_applies_rel _ _ _ _ Hs Hf) as [pi0 [w [-> [Hw Happ]]]] end.
    destruct (val_rel_borrow _ _ _ Hw)
      as [[l0 [u [u' [-> [-> [-> Hu]]]]]] | [[l0 [t0 [-> [-> ->]]]] | [k [t0 [-> [-> ->]]]]]];
      match goal with Hd : all_dead _ = true |- _ => simpl in Hd; try discriminate end.
    match goal with Hu' : state_updates (fp_to pi0) ov _ _ |- _ =>
      destruct (state_updates_rel _ _ _ _ (BC.VBot (Base.TRef k t0)) _ Hs (RelBot (Base.TRef k t0)) Hu')
        as [o1 [Hs1 Hsb]] end.
    rewrite (BCLemmas.state_updates_det _ _ _ _ _ Hsb (Mechanization.proofs.vanilla.stability.Stability.state_updates_self _ _ _ Happ)) in Hs1.
    exists o; split; [exact Hs1 | apply rt_refl].
Qed.

Lemma op_evals_rel (o : BCState.state) (ov : state) (op : Base.op) (v : val) (ov' : state) :
  state_rel o ov -> op_evals ov (op_to op) v ov' ->
  exists w o1, val_rel w v /\ state_rel o1 ov' /\ BCSem.op_evals o op w o1.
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
    exists (BC.VPair w0 w1), oc; split; [constructor; assumption | split; [exact Hsc | econstructor; eassumption]].
  - destruct (IH _ _ Hs eq_refl) as [w [oa [Hw [Hsa H']]]].
    exists (BC.VLeft w t0), oa; split; [constructor; exact Hw | split; [exact Hsa | constructor; exact H']].
  - destruct (IH _ _ Hs eq_refl) as [w [oa [Hw [Hsa H']]]].
    exists (BC.VRight t0 w), oa; split; [constructor; exact Hw | split; [exact Hsa | constructor; exact H']].
  - exists BC.VUnit, ob; split; [constructor | split; [exact Hs | constructor]].
Qed.

Lemma shr_pair_rel (w : BC.val) (u : val) (l : loc) :
  val_rel w u ->
  fst (match u with VShrLoan l_old u' => (l_old, VShrLoan l_old u') | _ => (l, VShrLoan l u) end) =
  fst (match w with BC.VShrLoan l_old w' => (l_old, BC.VShrLoan l_old w') | _ => (l, BC.VShrLoan l w) end) /\
  val_rel
    (snd (match w with BC.VShrLoan l_old w' => (l_old, BC.VShrLoan l_old w') | _ => (l, BC.VShrLoan l w) end))
    (snd (match u with VShrLoan l_old u' => (l_old, VShrLoan l_old u') | _ => (l, VShrLoan l u) end)).
Proof.
  intro H; inversion H; subst; simpl; split; try reflexivity; first [exact H | constructor; exact H].
Qed.

Lemma rv_evals_rel (o : BCState.state) (ov : state) (r : Base.rv) (v : val) (ov' : state) :
  VTyping.well_typed o -> state_rel o ov ->
  rv_evals ov (rv_to r) v ov' ->
  exists w o1, val_rel w v /\ state_rel o1 ov' /\ BCSem.rv_evals o r w o1.
Proof.
  intros [Γ Ht] Hs H; destruct r as [op | p | p]; simpl in H;
    inversion H as [? ? ? ? Hop | ? ? ? ? ? ? Hpt Hva Hbe]; subst.
  - destruct (op_evals_rel _ _ _ _ _ Hs Hop) as [w [o1 [Hw [Hs1 Hop']]]].
    exists w, o1; split; [exact Hw | split; [exact Hs1 | constructor; exact Hop']].
  - inversion Hbe as [? ? ? ? ? ? Hba | ]; subst.
    simpl in Hba; rewrite projection_compose_nil, <- surjective_pairing in Hba.
    inversion Hba as [? ? ? u l Hrw Hnb Hnl Hfresh | ]; subst.
    destruct Hrw as [pi [Hra Hup]].
    destruct (read_at_rel _ _ _ _ _ _ Hs Hra) as [pi0 [w [-> [Hw Hra0]]]].
    rewrite (val_rel_ty _ _ Hw) in Hup.
    destruct (state_updates_rel _ _ _ _ (BC.VMutLoan l (BCOps.ty_of w)) _ Hs (RelMutLoan _ _) Hup)
      as [o1 [Hs1 Hsb]].
    rewrite (place_type_rel _ _ _ Hs), (place_type_to _ _ _ _ _ _ Ht Hra0) in Hpt; injection Hpt as <-.
    exists (BC.VMutBor l w), o1; split; [constructor; exact Hw | split; [exact Hs1 |]].
    apply BCSem.EMutBorrow.
    + exists pi0; split; assumption.
    + exact (no_bottoms_rel _ _ Hw Hnb).
    + exact (no_loans_rel _ _ Hw Hnl).
    + exact (not_state_contains_loc_rel _ _ _ Hs Hfresh).
  - inversion Hbe as [? ? ? ? ? ? Hba | ]; subst.
    simpl in Hba; rewrite projection_compose_nil, <- surjective_pairing in Hba.
    inversion Hba as [| ? ? ? u l lv Hrw Hnb Hnl Hfresh]; subst.
    destruct Hrw as [pi [Hra Hup]].
    destruct (read_at_rel _ _ _ _ _ _ Hs Hra) as [pi0 [w [-> [Hw Hra0]]]].
    subst lv.
    destruct (shr_pair_rel w u l Hw) as [Efst Hsnd].
    destruct (state_updates_rel _ _ _ _ _ _ Hs Hsnd Hup) as [o1 [Hs1 Hsb]].
    rewrite (place_type_rel _ _ _ Hs), (place_type_to _ _ _ _ _ _ Ht Hra0) in Hpt; injection Hpt as <-.
    eexists (BC.VShrBor _ (BCOps.ty_of w)), o1; split; [| split; [exact Hs1 |]].
    + rewrite Efst, (val_rel_ty _ _ Hw); constructor.
    + apply BCSem.EShrBorrow.
      * exists pi0; split; assumption.
      * exact (no_bottoms_rel _ _ Hw Hnb).
      * exact (no_mut_loans_rel _ _ Hw Hnl).
      * exact (not_state_contains_loc_rel _ _ _ Hs Hfresh).
Qed.

Lemma assign_evals_rel (o : BCState.state) (ov ov' : state) (p : place) (r : Base.rv) :
  VTyping.well_typed o -> state_rel o ov ->
  assign_evals ov p (rv_to r) ov' ->
  exists o1, state_rel o1 ov' /\ BCSem.assign_evals o p r o1.
Proof.
  intros Hw Hs H; inversion H; subst.
  match goal with Hr : rv_evals _ _ _ _ |- _ =>
    destruct (rv_evals_rel _ _ _ _ _ Hw Hs Hr) as [w [om [Hwv [Hsm Hrv]]]] end.
  match goal with Ha : assign_val_evals _ _ _ _ |- _ =>
    destruct (assign_val_evals_rel _ _ _ _ _ _ Hsm Hwv Ha) as [o1 [Hs1 Hav]] end.
  exists o1; split; [exact Hs1 | econstructor; eassumption].
Qed.

Lemma well_typed_reorgs (o o1 : BCState.state) :
  VTyping.well_typed o -> clos_refl_trans _ BCSem.env_reorg o o1 -> VTyping.well_typed o1.
Proof.
  intros Hw Hr; revert Hw; induction Hr as [x y Hxy | x | x y z _ IH1 _ IH2]; intro Hw.
  - destruct Hw as [Γ Ht]; exists Γ; exact (VT.env_reorg_typed _ _ _ Ht Hxy).
  - exact Hw.
  - exact (IH2 (IH1 Hw)).
Qed.

Lemma conservative_rel (pr : Base.program) (o : BCState.state) (s : Base.stmt) (n : nat)
  (r' : stmt_res) (ov : state) :
  VTyping.well_typed o -> state_rel o ov ->
  stmt_evals (program_to pr) ov (stmt_to s) n r' ->
  exists r, res_rel r r' /\ BCSem.stmt_evals pr o s n r.
Proof.
  intros Hw Hs H.
  remember (program_to pr) as pr' eqn:Epr; remember (stmt_to s) as s' eqn:Es.
  revert pr o s Hw Hs Epr Es.
  induction H; intros prV oV sV Hw Hs Epr Es; subst.
  - (* EStepZero *)
    exists BCSemData.NoFuel; split; [exact I | apply BCSem.EStepZero].
  - (* EReturn *)
    destruct sV; simpl in Es; try discriminate.
    exists (BCSemData.Finished RRet oV); split; [split; [reflexivity | exact Hs] | apply BCSem.EReturn].
  - (* EPanic *)
    destruct sV; simpl in Es; try discriminate.
    exists (BCSemData.Finished RPanic oV); split; [split; [reflexivity | exact Hs] | apply BCSem.EPanic].
  - (* EReorg *)
    destruct (env_reorg_rel _ _ _ Hs H) as [o1' [Hs1 Hr]].
    destruct (IHstmt_evals prV o1' sV (well_typed_reorgs _ _ Hw Hr) Hs1 eq_refl eq_refl) as [r [Er Hev]].
    exists r; split; [exact Er | exact (Mechanization.proofs.vanilla.stability.Stability.bc_reorgs_eval _ _ _ _ _ _ Hr Hev)].
  - (* ESeqUnit *)
    destruct sV; simpl in Es; try discriminate; injection Es as -> ->.
    destruct (IHstmt_evals1 prV oV sV1 Hw Hs eq_refl eq_refl) as [r1 [Er1 Hev1]].
    destruct r1 as [| r1 o1']; simpl in Er1; [contradiction | destruct Er1 as [-> Hs1]].
    destruct (IHstmt_evals2 prV o1' sV2 (VT.stmt_evals_typed _ _ _ _ _ Hw Hev1) Hs1 eq_refl eq_refl)
      as [r2 [Er2 Hev2]].
    exists r2; split; [exact Er2 | eapply BCSem.ESeqUnit; eassumption].
  - (* ESeqPropagate *)
    destruct sV; simpl in Es; try discriminate; injection Es as -> ->.
    destruct (IHstmt_evals prV oV sV1 Hw Hs eq_refl eq_refl) as [r1 [Er1 Hev1]].
    exists r1; split; [exact Er1 |].
    apply BCSem.ESeqPropagate; [| exact Hev1].
    intros o1' E; subst r1; destruct res as [| x o2']; simpl in Er1; [contradiction |].
    destruct Er1 as [<- _]; exact (H _ eq_refl).
  - (* EMatchLeft *)
    destruct sV; simpl in Es; try discriminate; injection Es as -> -> ->.
    destruct (read_rel _ _ _ _ Hs H) as [w [Hwv Hread]].
    destruct (IHstmt_evals prV oV sV1 Hw Hs eq_refl eq_refl) as [r [Er Hev]].
    exists r; split; [exact Er |].
    destruct H0 as [E | E]; subst v.
    + destruct (val_rel_left _ _ _ Hwv) as [w' [t0 [-> _]]].
      eapply BCSem.EMatchLeft with (l := 0); [exact Hread | left; reflexivity | exact Hev].
    + destruct (val_rel_shr_loan _ _ _ Hwv) as [w2 [-> Hw2]].
      destruct (val_rel_left _ _ _ Hw2) as [w' [t0 [-> _]]].
      eapply BCSem.EMatchLeft; [exact Hread | right; reflexivity | exact Hev].
  - (* EMatchRight *)
    destruct sV; simpl in Es; try discriminate; injection Es as -> -> ->.
    destruct (read_rel _ _ _ _ Hs H) as [w [Hwv Hread]].
    destruct (IHstmt_evals prV oV sV2 Hw Hs eq_refl eq_refl) as [r [Er Hev]].
    exists r; split; [exact Er |].
    destruct H0 as [E | E]; subst v.
    + destruct (val_rel_right _ _ _ Hwv) as [w' [t0 [-> _]]].
      eapply BCSem.EMatchRight with (l := 0); [exact Hread | left; reflexivity | exact Hev].
    + destruct (val_rel_shr_loan _ _ _ Hwv) as [w2 [-> Hw2]].
      destruct (val_rel_right _ _ _ Hw2) as [w' [t0 [-> _]]].
      eapply BCSem.EMatchRight; [exact Hread | right; reflexivity | exact Hev].
  - (* EAssign *)
    destruct sV; simpl in Es; try discriminate; injection Es as -> ->.
    destruct (assign_evals_rel _ _ _ _ _ Hw Hs H) as [o1 [Hs1 Ha]].
    exists (BCSemData.Finished RUnit o1); split; [split; [reflexivity | exact Hs1] | apply BCSem.EAssign; exact Ha].
  - (* ECall *)
    destruct sV; simpl in Es; try discriminate; injection Es as -> -> ->.
    destruct (program_to_in _ _ _ H) as [fd [Hin ->]].
    destruct (op_evals_rel _ _ _ _ _ Hs H0) as [w [oA [Hwv [HsA Hop]]]].
    unfold o_begin in *; clear o_begin.
    cbn [fndecl_to local arg ret body] in *.
    assert (HsB : state_rel
      {| BCState.frames := {| BCState.inv := w; BCState.retv := BCOps.bot_of (Base.ret fd);
                              BCState.locv := BCOps.bot_of (Base.local fd) |} :: BCState.frames oA;
         BCState.anons := BCState.anons oA |}
      {| frames := {| inv := opv; retv := bot_of (ty_to (Base.ret fd)); locv := bot_of (ty_to (Base.local fd)) |}
                   :: frames o1;
         anons := anons o1 |}).
    { destruct HsA as [HfA HaA]; split; [| exact HaA].
      constructor; [| exact HfA].
      repeat split; simpl; [rewrite bot_of_ty_to; apply val_rel_to | exact Hwv | rewrite bot_of_ty_to; apply val_rel_to]. }
    assert (HwB : VTyping.well_typed
      {| BCState.frames := {| BCState.inv := w; BCState.retv := BCOps.bot_of (Base.ret fd);
                              BCState.locv := BCOps.bot_of (Base.local fd) |} :: BCState.frames oA;
         BCState.anons := BCState.anons oA |}).
    { destruct Hw as [Γ Ht]; destruct (VT.op_evals_typed _ _ _ _ _ Ht Hop) as [HtA Hv].
      exists Γ; destruct oA; apply VT.push_frame_typed; simpl;
        [exact HtA | exact Hv | apply VT.val_typed_bot | apply VT.val_typed_bot]. }
    destruct (IHstmt_evals prV _ (Base.body fd) HwB HsB eq_refl eq_refl) as [br [Ebr Hbody]].
    destruct (exit_fn_rel _ _ _ _ Ebr H2) as [fr [Efr Hexit]].
    exists fr; split; [exact Efr |].
    eapply BCSem.ECall; [exact Hin | exact Hop | exact Hbody | exact Hexit].
  - (* ENil *)
    destruct sV; simpl in Es; try discriminate.
    exists (BCSemData.Finished RUnit oV); split; [split; [reflexivity | exact Hs] | apply BCSem.ENil].
Qed.

Lemma state_rel_no_dead (o : BCState.state) (ov : state) :
  state_rel o ov -> state_no_dead ov -> ov = state_to o.
Proof.
  intros [Hf Ha] [Hnf Hna]; destruct o as [fr an], ov as [fr' an']; simpl in *; unfold state_to; simpl; f_equal.
  - clear Ha Hna; induction Hf as [| f f' fr fr' Hff _ IH]; [reflexivity |].
    inversion Hnf as [| ? ? Hn1 Hn2]; subst; simpl; f_equal; [| apply IH; exact Hn2].
    destruct f as [lv iv rv], f' as [lv' iv' rv']; destruct Hff as [E1 [E2 E3]];
      destruct Hn1 as [N1 [N2 N3]]; simpl in *.
    unfold frame_to; simpl; f_equal; apply val_rel_no_dead; assumption.
  - clear Hf Hnf; induction Ha as [| a a' an an' Haa _ IH]; [reflexivity |].
    inversion Hna as [| ? ? Hn1 Hn2]; subst; simpl; f_equal;
      [apply val_rel_no_dead; assumption | apply IH; exact Hn2].
Qed.

(** Conservativity: every views run of a translated program from a
    translated [well_typed] state whose result holds no dead entry is a
    vanilla run, its result the translation of a vanilla result reached with
    the same fuel.  Every views rule a translated state can take has a
    vanilla counterpart with the same premises, except that views ends a
    reference in two steps, [ReorgEndMutEntry] or [ReorgEndShrEntry] then [ReorgDropDead], and
    vanilla in one: between the two a dead reference stands where vanilla
    has a bottom ([val_rel]), which no step tells apart.  [EBorrow] types
    the new reference by [place_type], which on a [well_typed] state is the
    type vanilla reads (proofs/views/spec/ConcreteTyping.v). *)
Theorem conservative :
  forall pr o s n x o',
  VTyping.well_typed o ->
  stmt_evals (program_to pr) (state_to o) (stmt_to s) n (Finished x o') ->
  state_no_dead o' ->
  exists o1, o' = state_to o1 /\ BCSem.stmt_evals pr o s n (BCSemData.Finished x o1).
Proof.
  intros pr o s n x o' Hw H Hnd.
  destruct (conservative_rel _ _ _ _ _ _ Hw (state_rel_to o) H) as [r [Hr Hev]].
  destruct r as [| x' o1]; simpl in Hr; [contradiction | destruct Hr as [<- Hs]].
  exists o1; split; [exact (state_rel_no_dead _ _ Hs Hnd) | exact Hev].
Qed.
