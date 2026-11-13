Require Import Mechanization.semantics.views.symbolic.SymbolicSemantics.
Require Import Mechanization.proofs.views.spec.FromVanillaSym.
Require Import Mechanization.proofs.views.symbolic.Compatible.
Require Import Mechanization.proofs.views.symbolic.SymbolicSemantics.
Require Import Mechanization.proofs.views.symbolic.RefinementCompatible.
Require Import Mechanization.semantics.common.data.Base Mechanization.proofs.common.lib Mechanization.proofs.common.operations.CommonOperations.
Require Mechanization.proofs.views.spec.FromVanilla.
From Stdlib Require Import List Relations Permutation.
Import ListNotations.

(** * Injectivity *)

Lemma ty_to_inj (a b : Base.ty) : ty_to a = ty_to b -> a = b.
Proof.
  revert b; induction a; destruct b; simpl; intro E; try discriminate; try reflexivity.
  all: injection E as E1 E2; f_equal; auto.
Qed.

Lemma val_to_inj (v w : SV.val) : val_to v = val_to w -> v = w.
Proof.
  revert w; induction v; destruct w; simpl; intro E; try discriminate; try reflexivity;
    injection E; intros; subst; f_equal; auto using ty_to_inj.
Qed.

Lemma map_val_to_inj (a b : list SV.val) : map val_to a = map val_to b -> a = b.
Proof.
  revert b; induction a as [| x a IH]; destruct b as [| y b]; simpl; intro E; try discriminate; [reflexivity |].
  injection E as E1 E2; f_equal; [apply val_to_inj | apply IH]; assumption.
Qed.

Lemma map_map_val_to_inj (a b : list SS.region_abs) : map (map val_to) a = map (map val_to) b -> a = b.
Proof.
  revert b; induction a as [| x a IH]; destruct b as [| y b]; simpl; intro E; try discriminate; [reflexivity |].
  injection E as E1 E2; f_equal; [apply map_val_to_inj | apply IH]; assumption.
Qed.

Lemma state_to_inj (o1 o2 : SS.state) : state_to o1 = state_to o2 -> o1 = o2.
Proof.
  destruct o1 as [[l1 i1 r1] a1 b1], o2 as [[l2 i2 r2] a2 b2]; unfold state_to, frame_to; simpl.
  intro E; injection E as El Ei Er Ea Eb.
  rewrite (val_to_inj _ _ El), (val_to_inj _ _ Ei), (val_to_inj _ _ Er),
    (map_val_to_inj _ _ Ea), (map_map_val_to_inj _ _ Eb); reflexivity.
Qed.

Lemma map_val_to_cons (a : list SV.val) (x : val) (r : list val) :
  map val_to a = x :: r -> exists y a', a = y :: a' /\ x = val_to y /\ r = map val_to a'.
Proof. destruct a as [| y a']; simpl; intro E; [discriminate | injection E as <- <-; eauto]. Qed.

Lemma map_map_val_to_cons (a : list SS.region_abs) (x : region_abs) (r : list region_abs) :
  map (map val_to) a = x :: r -> exists y a', a = y :: a' /\ x = map val_to y /\ r = map (map val_to) a'.
Proof. destruct a as [| y a']; simpl; intro E; [discriminate | injection E as <- <-; eauto]. Qed.

Lemma in_map_val_to (a : list SV.val) (x : val) :
  In x (map val_to a) -> exists y, x = val_to y /\ In y a.
Proof. intro H; apply in_map_iff in H as [y [<- Hy]]; eauto. Qed.

(** * Value predicates, backwards *)

Lemma is_borrow_loan_to (l : loc) (w : SV.val) :
  SP.is_borrow_loan l w -> is_borrow_loan l (val_to w).
Proof.
  intro H; destruct H; simpl.
  - apply IsMutEntry; econstructor; apply EntrySingle.
  - apply IsShrEntry; econstructor; apply EntrySingle.
  - apply IsMutLoan.
  - apply IsShrLoan.
Qed.

Lemma no_locs_of_to (v : SV.val) : val_has_no_locs (val_to v) -> SP.val_has_no_locs v.
Proof.
  intros H l Hc; inversion Hc as [? dp ? sv Hd Hb]; subst; apply (H l).
  exact (VCL _ _ _ _ (dp_applies_to _ _ _ Hd) (is_borrow_loan_to _ _ Hb)).
Qed.

Lemma no_bottoms_of_to (v : SV.val) : no_bottoms (val_to v) -> SP.no_bottoms v.
Proof. intros H [dp [t Hd]]; apply H; left; exists (dp_to dp), (ty_to t); exact (dp_applies_to _ _ _ Hd). Qed.

Lemma no_ignored_of_to (v : SV.val) : no_ignored (val_to v) -> SP.no_ignored v.
Proof. intros H [dp [t Hd]]; apply H; exists (dp_to dp), (ty_to t); exact (dp_applies_to _ _ _ Hd). Qed.

Lemma no_mut_loans_of_to (v : SV.val) : no_mut_loans (val_to v) -> SP.no_mut_loans v.
Proof. intros H [dp [l [t Hd]]]; apply H; exists (dp_to dp), l, (ty_to t); exact (dp_applies_to _ _ _ Hd). Qed.

Lemma no_borrows_of_to (v : SV.val) : no_borrows (val_to v) -> SP.no_borrows v.
Proof.
  intros [Hm Hs]; split.
  - intros [dp [l [u Hd]]]; apply Hm.
    exists (dp_to dp), l, (val_to (SV.VMutBor l u)); split; [exact (dp_applies_to _ _ _ Hd) |].
    econstructor; apply EntrySingle.
  - intros [dp [l [t Hd]]]; apply Hs.
    exists (dp_to dp), l, (val_to (SV.VShrBor l t)); split; [exact (dp_applies_to _ _ _ Hd) |].
    econstructor; apply EntrySingle.
Qed.

Lemma has_outer_loan_of_to (v : SV.val) : ~ has_outer_loan (val_to v) -> ~ SP.has_outer_loan v.
Proof. unfold SP.has_outer_loan, has_outer_loan; rewrite has_outer_loan_b_to; exact (fun H => H). Qed.

Lemma ty_to_not_pair_of (t : Base.ty) :
  (forall a b, ty_to t <> TPair a b) -> forall a b, t <> Base.TPair a b.
Proof. intros H a b ->; exact (H _ _ eq_refl). Qed.

Lemma loan_inside_of_to (l : loc) (v : SV.val) : loan_inside l (val_to v) -> vanilla.symbolic.operations.ValueOperations.loan_inside l v.
Proof.
  intros [dp [u Hd]].
  destruct (dp_applies_of_to _ _ _ Hd) as [dp0 [w [_ [Ew Hw]]]].
  destruct (val_to_shr_loan _ _ _ (eq_sym Ew)) as [w' [-> _]]; exists dp0, w'; exact Hw.
Qed.

(** * Paths, backwards *)

Lemma state_contains_loc_to (l : loc) (o : SS.state) :
  SSem.state_contains_loc l o -> state_contains_loc l (state_to o).
Proof. intros [? fp v ? Happ Hb]; exact (SCL _ _ _ _ (fp_applies_to _ _ _ Happ) (is_borrow_loan_to _ _ Hb)). Qed.

Lemma not_state_contains_loc_of_to (l : loc) (o : SS.state) :
  ~ state_contains_loc l (state_to o) -> ~ SSem.state_contains_loc l o.
Proof. intros H C; exact (H (state_contains_loc_to _ _ C)). Qed.

Lemma fp_inside_region_abs_of_to (fp : SSemData.full_path) :
  fp_inside_region_abs (fp_to fp) -> SSem.fp_inside_region_abs fp.
Proof.
  intros [r [i E]]; exists r, i; destruct fp as [va dp]; destruct va; simpl in E; try discriminate.
  injection E as -> ->; reflexivity.
Qed.

Lemma fp_inside_shared_loan_of_to (fp : SSemData.full_path) :
  fp_inside_shared_loan (fp_to fp) -> SSem.fp_inside_shared_loan fp.
Proof.
  destruct fp as [va dp]; unfold SSem.fp_inside_shared_loan, vanilla.symbolic.operations.ValueOperations.dp_inside_shared_loan,
    fp_inside_shared_loan, dp_inside_shared_loan; simpl; unfold dp_to, FromVanilla.dp_to.
  intro H; apply in_map_iff in H as [s [Es Hs]]; destruct s; simpl in Es; try discriminate; exact Hs.
Qed.

Lemma fp_inside_borrowed_val_to (fp : SSemData.full_path) :
  SSem.fp_inside_borrowed_val fp -> fp_inside_borrowed_val (fp_to fp).
Proof.
  destruct fp as [va dp]; unfold SSem.fp_inside_borrowed_val, fp_inside_borrowed_val; simpl;
    unfold dp_to, FromVanilla.dp_to.
  intros [H | H]; [left; exact (in_map FromVanilla.seg_to _ _ H) | right; exists VPEpsilon; exact (in_map FromVanilla.seg_to _ _ H)].
Qed.

(** * Writes, backwards *)

Lemma val_updates_of_to (dp : VPathsData.direct_path) (big w : SV.val) (x : val) :
  val_updates (dp_to dp) (val_to big) (val_to w) x ->
  exists big', x = val_to big' /\ vanilla.symbolic.operations.ValueOperations.val_updates dp big w big'.
Proof.
  revert big x; induction dp as [| s dp IH]; intros big x H.
  - inversion H as [v w' Hty | | | | | |]; subst.
    exists w; split; [reflexivity |]; constructor.
    rewrite !ty_of_val_to in Hty; exact (ty_to_inj _ _ Hty).
  - unfold dp_to, FromVanilla.dp_to in H; simpl in H; fold (FromVanilla.dp_to dp) in H.
    destruct s as [| n |]; destruct big; simpl in H; inversion H; subst;
      try match goal with Hu : val_updates (FromVanilla.dp_to dp) (val_to ?b) (val_to w) ?y |- _ =>
            destruct (IH _ _ Hu) as [b' [-> Hb]] end.
    all: try solve
      [ eexists (SV.VShrLoan _ b'); split; [reflexivity | constructor; exact Hb]
      | eexists (SV.VPair b' _); split; [reflexivity | constructor; exact Hb]
      | eexists (SV.VPair _ b'); split; [reflexivity | constructor; exact Hb]
      | eexists (SV.VLeft b' _); split; [reflexivity | constructor; exact Hb]
      | eexists (SV.VRight _ b'); split; [reflexivity | constructor; exact Hb] ].
    all: match goal with Ha : vp_applies _ _ _, He : borrow_updates _ _ _ _ |- _ =>
           inversion Ha; subst; inversion He; subst end.
    match goal with Hu : val_updates (FromVanilla.dp_to dp) (val_to ?b) (val_to w) ?y |- _ =>
      destruct (IH _ _ Hu) as [b' [-> Hb]] end.
    eexists (SV.VMutBor _ b'); split; [simpl; rewrite (vanilla.symbolic.operations.ValueOperations.val_updates_ty _ _ _ _ Hb); reflexivity |].
    constructor; exact Hb.
Qed.

Lemma state_updates_of_to (fp : SSemData.full_path) (o : SS.state) (w : SV.val) (x : state) :
  state_updates (fp_to fp) (state_to o) (val_to w) x ->
  exists o', x = state_to o' /\ SSem.state_updates fp o w o'.
Proof.
  destruct fp as [a dp]; intros [big [big' [Hg [Hu Hs]]]]; simpl in Hg, Hu, Hs.
  rewrite state_get_va_to in Hg.
  destruct (SSem.state_get_va a o) as [b|] eqn:Hb; simpl in Hg; [| discriminate].
  injection Hg as <-.
  destruct (val_updates_of_to _ _ _ _ Hu) as [b' [-> Hb']].
  destruct (SymSem.state_set_va_exists a b' o (ex_intro _ b Hb)) as [o' Ho'].
  exists o'; split.
  - rewrite (state_set_va_sset _ _ _ _ Hs); symmetry; apply (state_set_va_sset _ _ _ _ (state_set_va_to _ _ _ _ Ho')).
  - exists b, b'; split; [exact Hb | split; [exact Hb' | exact Ho']].
Qed.

Lemma give_back_of_to (fp : SSemData.full_path) (w : SV.val) (o : SS.state) (v : SV.val) (x : state) :
  SSem.fp_applies fp o w ->
  give_back (fp_to fp) (val_to w) (state_to o) (val_to v) x ->
  exists o', x = state_to o' /\ SSem.give_back fp w o v o'.
Proof.
  intros Hw H.
  remember (fp_to fp) as p eqn:Ep; remember (state_to o) as so eqn:Eso; remember (val_to v) as vv eqn:Ev.
  destruct H as [p' ww so' vv' x' Hnabs _ Hup | vv' e FR an abs_hd a_hd a_tl abs_tl Hnl].
  - subst; destruct (state_updates_of_to _ _ _ _ Hup) as [o' [-> Ho']].
    exists o'; split; [reflexivity |].
    apply SSem.GiveBackInPlace; [intro C; exact (Hnabs (fp_inside_region_abs_to _ C)) | exact Hw | exact Ho'].
  - destruct fp as [va dp]; unfold fp_to in Ep; simpl in Ep; injection Ep as Eva Edp.
    destruct va; simpl in Eva; try discriminate; injection Eva as Er Ei.
    destruct dp; [| discriminate Edp].
    destruct o as [fr0 an0 ab0]; unfold state_to in Eso; simpl in Eso; injection Eso as Efr Ean Eab.
    subst; symmetry in Eab.
    destruct (map_eq_app _ _ _ _ Eab) as [h0 [r0 [-> [<- Er0]]]].
    destruct (map_map_val_to_cons _ _ _ Er0) as [ab [t0 [-> [Ea ->]]]].
    symmetry in Ea; destruct (map_eq_app _ _ _ _ Ea) as [ah [r1 [-> [<- Er1]]]].
    destruct (map_val_to_cons _ _ _ Er1) as [e0 [at0 [-> [_ ->]]]].
    exists {| SS.vars := fr0; SS.anons := an0; SS.abs := h0 ++ [ah ++ at0] ++ t0 |}; split.
    + unfold state_to; simpl; repeat (rewrite map_app; simpl); reflexivity.
    + pose proof (SSem.GiveBackAbs v e0 fr0 an0 h0 ah at0 t0 (no_locs_of_to _ Hnl)) as Hg.
      rewrite !length_map in Hw |- *.
      rewrite (SymSem.fp_applies_det _ _ _ _ Hw (SymSem.give_back_applies _ _ _ _ _ Hg)); exact Hg.
Qed.

(** * Abstractions, backwards *)

Lemma to_abs_of_to (v : SV.val) (A : list region_abs) :
  to_abs (val_to v) A -> exists a, A = map (map val_to) a /\ SSem.to_abs v a.
Proof.
  revert A; induction v; intros A H; simpl in H; inversion H; subst;
    try (match goal with Hn : val_has_no_locs _ |- _ =>
           exists []; split; [reflexivity | apply SSem.ToAbsEmpty, no_locs_of_to; exact Hn] end).
  all: try (match goal with Hor : _ \/ _ |- _ => destruct Hor as [E | E]; inversion E; subst end).
  (* VPair *)
  - destruct (IHv1 _ H2) as [a1 [-> Ha1]]; destruct (IHv2 _ H4) as [a2 [-> Ha2]].
    exists (a1 ++ a2); split; [rewrite map_app; reflexivity | apply SSem.ToAbsPair; assumption].
  (* VLeft *)
  - destruct (IHv _ H1) as [a [-> Ha]].
    exists a; split; [reflexivity | eapply SSem.ToAbsSum; [left; reflexivity | exact Ha]].
  (* VRight *)
  - destruct (IHv _ H1) as [a [-> Ha]].
    exists a; split; [reflexivity | eapply SSem.ToAbsSum; [right; reflexivity | exact Ha]].
  (* VMutLoan *)
  - exists [[SV.VMutLoan l t]]; split; [reflexivity | apply SSem.ToAbsMutLoan].
  (* VShrLoan *)
  - exists [[SV.VShrLoan l v]]; split; [reflexivity | apply SSem.ToAbsSharedLoan, no_locs_of_to; exact H3].
  (* VMutBor *)
  - inversion H3 as [q b a He | ]; subst; inversion He; subst.
    match goal with Ht : to_abs (val_to v) ?va |- _ => destruct (IHv _ Ht) as [a [-> Ha]] end.
    exists [SV.VMutBor l (SV.VIgnored (SP.ty_of v)) :: concat a]; split.
    + simpl; rewrite ty_of_val_to, concat_map; reflexivity.
    + apply SSem.ToAbsMutBorrow; [apply no_borrows_of_to | apply no_bottoms_of_to | exact Ha]; assumption.
  (* VShrBor *)
  - inversion H3 as [q b a He | ]; subst; inversion He; subst.
    exists [[SV.VShrBor l t]]; split; [reflexivity | apply SSem.ToAbsSharedBorrow].
Qed.

Lemma merge_abs_of_to (a0 a1 : SS.region_abs) (x : region_abs) :
  merge_abs (map val_to a0) (map val_to a1) x -> exists a, x = map val_to a /\ SSem.merge_abs a0 a1 a.
Proof.
  intro H; remember (map val_to a0) as b0 eqn:E0; remember (map val_to a1) as b1 eqn:E1.
  revert a0 a1 E0 E1.
  induction H as [b0 b1 | l t b0 b1 b Hm IH | l v t b0 b1 b Hin Hm IH]; intros a0 a1 E0 E1.
  - subst; exists (a0 ++ a1); split; [rewrite map_app; reflexivity | apply SSem.MergeAbsUnion].
  - symmetry in E0, E1.
    destruct (map_val_to_cons _ _ _ E0) as [y0 [a0' [-> [Ey0 ->]]]].
    destruct (map_val_to_cons _ _ _ E1) as [y1 [a1' [-> [Ey1 ->]]]].
    destruct (IH a0' a1' eq_refl eq_refl) as [a [-> Ha]].
    destruct y0; simpl in Ey0; try discriminate; injection Ey0 as <- Et0.
    destruct y1; simpl in Ey1; try discriminate; injection Ey1 as Et1 <- Ew.
    destruct y1; simpl in Ew; try discriminate; injection Ew as Et2.
    subst; rewrite (ty_to_inj _ _ Et2).
    exists a; split; [reflexivity | apply SSem.MergeAbsMut; exact Ha].
  - subst b0; symmetry in E1.
    destruct (map_val_to_cons _ _ _ E1) as [y1 [a1' [-> [Ey1 ->]]]].
    destruct (IH a0 a1' eq_refl eq_refl) as [a [-> Ha]].
    destruct y1; simpl in Ey1; try discriminate; injection Ey1 as Et <- _.
    destruct (in_map_val_to _ _ Hin) as [y [Ey Hy]].
    destruct (val_to_shr_loan _ _ _ (eq_sym Ey)) as [w [-> _]].
    exists a; split; [reflexivity | apply SSem.MergeAbsShared with (v := w); [exact Hy | exact Ha]].
Qed.

Lemma state_contains_shr_loan_of_to (l : loc) (v : val) (o : SS.state) :
  state_contains (VShrLoan l v) (state_to o) ->
  exists w, v = val_to w /\ SSem.state_contains (SV.VShrLoan l w) o.
Proof.
  intros [fp Hfp].
  destruct (fp_applies_of_to _ _ _ Hfp) as [fp0 [w [_ [Ew Hw]]]].
  destruct (val_to_shr_loan _ _ _ (eq_sym Ew)) as [w' [-> ->]].
  exists w'; split; [reflexivity | exists fp0; exact Hw].
Qed.

Lemma abs_covers_of_to (o : SS.state) (a : SS.region_abs) (l : loc) :
  abs_covers (state_to o) (map val_to a) l -> SSem.abs_covers o a l.
Proof.
  intros [l0 t v Hin Hc Hli].
  destruct (in_map_val_to _ _ Hin) as [y [Ey Hy]].
  destruct y; simpl in Ey; try discriminate; injection Ey as Et <- _.
  destruct (state_contains_shr_loan_of_to _ _ _ Hc) as [w [-> Hw]].
  exact (SSem.CoversUnder _ _ _ l0 t0 w Hy Hw (loan_inside_of_to _ _ Hli)).
Qed.

Lemma replace_entries_at_of_to (l0 l1 : loc) (t : Base.ty) (n : nat) (feas : list full_entry_addr)
  (o : SS.state) (x : state) :
  replace_entries_at feas (repeat (BShared l0 (ty_to t)) n) (repeat (BShared l1 (ty_to t)) n) (state_to o) x ->
  exists fps0 o', x = state_to o' /\
    SSem.replace_values_at fps0 (repeat (SV.VShrBor l0 t) n) (repeat (SV.VShrBor l1 t) n) o o'.
Proof.
  intros H; remember (state_to o) as so eqn:Eso;
    remember (repeat (BShared l0 (ty_to t)) n) as olds eqn:E0; remember (repeat (BShared l1 (ty_to t)) n) as news eqn:E1;
    revert n o Eso E0 E1.
  induction H as [so | feas bs bs' fea b b' so om x Hr IH Ha Hu]; intros n o Eso E0 E1.
  - destruct n; [| discriminate]; subst; exists [], o; split; [reflexivity | constructor].
  - destruct n; simpl in E0, E1; [discriminate |]; injection E0 as -> ->; injection E1 as -> ->.
    destruct (IH n o Eso eq_refl eq_refl) as [fps0 [om' [-> Hr0]]].
    destruct (fea_applies_inv _ _ _ Ha) as (t' & bc & Hf & He).
    destruct (state_updates_entry_inv _ _ _ _ Hu) as (t2 & bc2 & bc' & Hf2 & Hb & Hup).
    pose proof (fp_applies_det _ _ _ _ Hf2 Hf) as E; injection E as -> ->; clear Hf2.
    set (q := fea_vp fea) in *; clearbody q.
    destruct (fp_applies_of_to _ _ _ Hf) as [fp0 [w [Ep [Ew Hw]]]].
    destruct w; simpl in Ew; try discriminate; injection Ew as -> ->; inversion He; subst.
    inversion Hb; subst.
    match goal with E : ty_to _ = ty_to _ |- _ => apply ty_to_inj in E; subst end.
    rewrite Ep in Hup.
    change (VBorrow (ty_to t) (SingleBorrow VPEpsilon (BShared l1 (ty_to t)))) with (val_to (SV.VShrBor l1 t)) in Hup.
    destruct (state_updates_of_to _ _ _ _ Hup) as [o2 [-> Ho2]].
    exists (fp0 :: fps0), o2; split; [reflexivity |].
    simpl; econstructor; [exact Hr0 | exact Hw | exact Ho2].
Qed.

(** * The refinement *)

Lemma le1_of_to (o : SS.state) (x : state) :
  le1 (state_to o) x -> exists o', x = state_to o' /\ SSem.le1 o o'.
Proof.
  intro H; remember (state_to o) as so eqn:Eso.
  destruct H as
    [ frame v anons' abs' a Hto
    | fp v ov os Hfp Hup Hnl Hnb Hni Hnp
    | fp ov ob v Hfp Hup Hnol Hnin Hnp
    | frame anons' abs_tl a0 a1 a Hm
    | l0 l1 fea v ob0 ob1 Hfresh Hfa Hsu
    | ov ov' fp l v Hin Hgb Hno
    | n l0 l1 v ov ov' Hfresh Hnb Hnml Hnbor Hc Hrv
    | frame anons' abs1 abs2 Hp
    | frame anons' a a' abs_tl Hp
    | frame anons1 anons2 abs' Hp
    | frame anons' abs_tl a l t Hcov ].
  (* LeToAbs *)
  - destruct o as [fr0 an0 ab0]; unfold state_to in Eso; simpl in Eso; injection Eso as -> Ean ->.
    destruct (map_val_to_cons _ _ _ (eq_sym Ean)) as [y [an' [-> [-> ->]]]].
    destruct (to_abs_of_to _ _ Hto) as [a0 [-> Ha]].
    exists {| SS.vars := fr0; SS.anons := an'; SS.abs := a0 ++ ab0 |}; split.
    + unfold state_to; simpl; rewrite map_app; reflexivity.
    + exact (SSem.LeToAbs fr0 y an' ab0 a0 Ha).
  (* LeToSymbolic *)
  - subst ov.
    destruct (fp_applies_of_to _ _ _ Hfp) as [fp0 [w [-> [-> Hw]]]].
    rewrite ty_of_val_to in Hup.
    change (VSymbolic (ty_to (SP.ty_of w))) with (val_to (SV.VSymbolic (SP.ty_of w))) in Hup.
    destruct (state_updates_of_to _ _ _ _ Hup) as [o' [-> Ho']].
    exists o'; split; [reflexivity |].
    apply (SSem.LeToSymbolic fp0 w); [exact Hw | exact Ho' | apply no_locs_of_to, Hnl
      | apply no_bottoms_of_to, Hnb | apply no_ignored_of_to, Hni |].
    rewrite ty_of_val_to in Hnp; exact (ty_to_not_pair_of _ Hnp).
  (* LeMoveValue *)
  - subst ov.
    destruct (fp_applies_of_to _ _ _ Hfp) as [fp0 [w [-> [-> Hw]]]].
    rewrite ty_of_val_to in Hup.
    change (VBot (ty_to (SP.ty_of w))) with (val_to (SV.VBot (SP.ty_of w))) in Hup.
    destruct (state_updates_of_to _ _ _ _ Hup) as [o1 [-> Ho1]].
    exists (SSem.push_anon w o1); split; [reflexivity |].
    apply (SSem.LeMoveValue fp0 o o1 w); [exact Hw | exact Ho1 | exact (has_outer_loan_of_to _ Hnol) | |].
    + intros [Ha | Hb]; apply Hnin;
        [left; exact (fp_inside_region_abs_to _ Ha) | right; exact (fp_inside_borrowed_val_to _ Hb)].
    + rewrite ty_of_val_to in Hnp; exact (ty_to_not_pair_of _ Hnp).
  (* LeMergeAbs *)
  - destruct o as [fr0 an0 ab0]; unfold state_to in Eso; simpl in Eso; injection Eso as -> -> Eab.
    destruct (map_map_val_to_cons _ _ _ (eq_sym Eab)) as [b0 [r [-> [-> Er]]]].
    destruct (map_map_val_to_cons _ _ _ (eq_sym Er)) as [b1 [tl [-> [-> ->]]]].
    destruct (merge_abs_of_to _ _ _ Hm) as [c [-> Hc]].
    exists {| SS.vars := fr0; SS.anons := an0; SS.abs := c :: tl |}; split; [reflexivity |].
    exact (SSem.LeMergeAbs fr0 an0 tl b0 b1 c Hc).
  (* LeReborrowMutBorrow *)
  - subst ob0.
    destruct (fea_applies_inv _ _ _ Hfa) as (t & bc & Hfp & Hre).
    destruct (state_updates_entry_inv _ _ _ _ Hsu) as (t2 & bc2 & bc' & Hfp2 & Hbu & Hup).
    pose proof (fp_applies_det _ _ _ _ Hfp2 Hfp) as E; injection E as -> ->; clear Hfp2.
    set (fp := fea_path fea) in *; set (q := fea_vp fea) in *; clearbody fp q.
    destruct (fp_applies_of_to _ _ _ Hfp) as [fp0 [w [-> [Ew Hw]]]].
    destruct w; simpl in Ew; try discriminate; injection Ew as -> ->; inversion Hre; subst;
      inversion Hbu; subst.
    change (VBorrow (ty_to (SP.ty_of w)) (SingleBorrow VPEpsilon (BMut l1 (val_to w))))
      with (val_to (SV.VMutBor l1 w)) in Hup.
    destruct (state_updates_of_to _ _ _ _ Hup) as [o1 [-> Ho1]].
    exists (SSem.push_anon (SV.VMutBor l0 (SV.VMutLoan l1 (SP.ty_of w))) o1); split.
    + rewrite state_to_push_anon; simpl; rewrite ty_of_val_to; reflexivity.
    + exact (SSem.LeReborrowMutBorrow l0 l1 fp0 w o o1 (not_state_contains_loc_of_to _ _ Hfresh) Hw Ho1).
  (* LeEndSharedLoan *)
  - subst ov.
    destruct (fp_applies_of_to _ _ _ (give_back_applies _ _ _ _ _ Hgb)) as [fp0 [w [-> [Ew Hw]]]].
    destruct (val_to_shr_loan _ _ _ (eq_sym Ew)) as [w' [-> ->]].
    destruct (give_back_of_to _ _ _ _ _ Hw Hgb) as [o' [-> Ho']].
    exists o'; split; [reflexivity |].
    apply (SSem.LeEndSharedLoan o o' fp0 l w'); [| exact Ho' | exact (not_state_contains_loc_of_to _ _ Hno)].
    destruct Hin as [Ha | Hs];
      [left; exact (fp_inside_region_abs_of_to _ Ha) | right; exact (fp_inside_shared_loan_of_to _ Hs)].
  (* LeReborrowSharedBorrow *)
  - subst ov.
    destruct (state_contains_shr_loan_of_to _ _ _ Hc) as [w [-> Hw]].
    rewrite ty_of_val_to in Hrv; destruct Hrv as [feas Hrv].
    destruct (replace_entries_at_of_to _ _ _ _ _ _ _ Hrv) as [fps0 [o1 [-> Ho1]]].
    exists (SSem.push_abs [SV.VShrBor l0 (SP.ty_of w); SV.VShrLoan l1 (SP.strip_outer_loans w)] o1); split.
    + rewrite state_to_push_abs; simpl; rewrite strip_outer_loans_to, ty_of_val_to; reflexivity.
    + apply (SSem.LeReborrowSharedBorrow n l0 l1 w o o1).
      * exact (not_state_contains_loc_of_to _ _ Hfresh).
      * exact (no_bottoms_of_to _ Hnb).
      * exact (no_mut_loans_of_to _ Hnml).
      * exact (no_borrows_of_to _ Hnbor).
      * exact Hw.
      * exists fps0; exact Ho1.
  (* LePermAbs *)
  - destruct o as [fr0 an0 ab0]; unfold state_to in Eso; simpl in Eso; injection Eso as -> -> ->.
    destruct (Permutation_map_inv _ _ (Permutation_sym Hp)) as [ab' [-> Hp']].
    exists {| SS.vars := fr0; SS.anons := an0; SS.abs := ab' |}; split; [reflexivity |].
    apply SSem.LePermAbs; exact Hp'.
  (* LePermInAbs *)
  - destruct o as [fr0 an0 ab0]; unfold state_to in Eso; simpl in Eso; injection Eso as -> -> Eab.
    destruct (map_map_val_to_cons _ _ _ (eq_sym Eab)) as [b [tl [-> [-> ->]]]].
    destruct (Permutation_map_inv _ _ (Permutation_sym Hp)) as [b' [-> Hp']].
    exists {| SS.vars := fr0; SS.anons := an0; SS.abs := b' :: tl |}; split; [reflexivity |].
    apply SSem.LePermInAbs; exact Hp'.
  (* LePermAnons *)
  - destruct o as [fr0 an0 ab0]; unfold state_to in Eso; simpl in Eso; injection Eso as -> -> ->.
    destruct (Permutation_map_inv _ _ (Permutation_sym Hp)) as [an' [-> Hp']].
    exists {| SS.vars := fr0; SS.anons := an'; SS.abs := ab0 |}; split; [reflexivity |].
    apply SSem.LePermAnons; exact Hp'.
  (* LeAbsDropCoveredBorrow *)
  - destruct o as [fr0 an0 ab0]; unfold state_to in Eso; simpl in Eso; injection Eso as -> -> Eab.
    destruct (map_map_val_to_cons _ _ _ (eq_sym Eab)) as [b [tl [-> [Eb ->]]]].
    destruct (map_val_to_cons _ _ _ (eq_sym Eb)) as [y [b' [-> [Ey ->]]]].
    destruct y; simpl in Ey; try discriminate; injection Ey as -> -> _.
    exists {| SS.vars := fr0; SS.anons := an0; SS.abs := b' :: tl |}; split; [reflexivity |].
    apply SSem.LeAbsDropCoveredBorrow.
    exact (abs_covers_of_to {| SS.vars := fr0; SS.anons := an0; SS.abs := b' :: tl |} _ _ Hcov).
Qed.

(** The converse: a views refinement from a translated state reaches only
    translated states, and the vanilla refinement relates their sources. *)
Theorem refinement_conservative :
  forall o x, le_sharp (state_to o) x -> exists o', x = state_to o' /\ SSem.le_sharp o o'.
Proof.
  intros o x H; unfold le_sharp in H; remember (state_to o) as so eqn:Eso; revert o Eso.
  induction H as [so x Hs | so | so sm x H1 IH1 H2 IH2]; intros o Eso; subst.
  - destruct (le1_of_to _ _ Hs) as [o' [-> Ho']].
    exists o'; split; [reflexivity | apply rt_step; exact Ho'].
  - exists o; split; [reflexivity | apply rt_refl].
  - destruct (IH1 o eq_refl) as [o1 [-> Ho1]].
    destruct (IH2 o1 eq_refl) as [o2 [-> Ho2]].
    exists o2; split; [reflexivity | exact (rt_trans _ _ _ _ _ Ho1 Ho2)].
Qed.

