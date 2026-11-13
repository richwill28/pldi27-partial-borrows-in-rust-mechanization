Require Import Mechanization.semantics.views.symbolic.SymbolicSemantics.
Require Import Mechanization.proofs.views.spec.FromVanillaSym.
Require Import Mechanization.proofs.views.symbolic.Compatible.
Require Import Mechanization.proofs.views.symbolic.SymbolicSemantics.
Require Import Mechanization.proofs.views.symbolic.RefinementCompatible.
Require Import Mechanization.proofs.views.symbolic.RefinementConservative.
Require Import Mechanization.proofs.views.symbolic.Conservative.
Require Import Mechanization.proofs.views.symbolic.CheckCompatible.
Require Import Mechanization.semantics.common.data.Base Mechanization.proofs.common.lib Mechanization.proofs.common.operations.CommonOperations.
Require Mechanization.proofs.views.spec.FromVanilla.
From Stdlib Require Import List Relations Permutation.
Import ListNotations.

(** * Lists up to dead references *)

Lemma Forall2_val_rel_cons (a : list SV.val) (x : val) (r : list val) :
  Forall2 val_rel a (x :: r) -> exists y a', a = y :: a' /\ val_rel y x /\ Forall2 val_rel a' r.
Proof. intro H; inversion H; subst; eauto. Qed.

Lemma Forall2_abs_cons (a : list SS.region_abs) (x : region_abs) (r : list region_abs) :
  Forall2 (Forall2 val_rel) a (x :: r) -> exists y a', a = y :: a' /\ Forall2 val_rel y x /\ Forall2 (Forall2 val_rel) a' r.
Proof. intro H; inversion H; subst; eauto. Qed.

Lemma val_rel_ignored (w : SV.val) (t : ty) : val_rel w (VIgnored t) -> exists t0, w = SV.VIgnored t0 /\ t = ty_to t0.
Proof. intro H; inversion H; subst; eauto. Qed.

Lemma vbot_no_locs (t : Base.ty) : SP.val_has_no_locs (SV.VBot t).
Proof. intros l C; inversion C as [? dp ? sv Hd Hb]; subst; inversion Hd; subst; inversion Hb. Qed.

(** * Abstractions up to dead references *)

Lemma to_abs_rel (w : SV.val) (v : val) (A : list region_abs) :
  val_rel w v -> to_abs v A -> exists a, Forall2 (Forall2 val_rel) a A /\ SSem.to_abs w a.
Proof.
  intro Hr; revert A; induction Hr; intros A H; inversion H; subst;
    try (match goal with Hn : val_has_no_locs _ |- _ =>
           exists []; split; [constructor | apply SSem.ToAbsEmpty; eapply no_locs_rel; [| exact Hn]; constructor; assumption] end).
  all: try (match goal with Hor : _ \/ _ |- _ => destruct Hor as [E | E]; inversion E; subst end).
  (* VPair *)
  - match goal with H0 : to_abs a' ?al, H1 : to_abs b' ?ar |- _ =>
      destruct (IHHr1 _ H0) as [a1 [Ha1 Ht1]]; destruct (IHHr2 _ H1) as [a2 [Ha2 Ht2]] end.
    exists (a1 ++ a2); split; [apply Forall2_app; assumption | apply SSem.ToAbsPair; assumption].
  (* dead reference *)
  - match goal with Hc : content_to_abs _ _ |- _ => inversion Hc as [q b a He | ]; subst; inversion He; subst end.
    exists []; split; [constructor | apply SSem.ToAbsEmpty, vbot_no_locs].
  (* VMutLoan *)
  - exists [[SV.VMutLoan l t]]; split; [repeat constructor | apply SSem.ToAbsMutLoan].
  (* VShrLoan *)
  - exists [[SV.VShrLoan l w]]; split; [repeat constructor; assumption |].
    apply SSem.ToAbsSharedLoan; match goal with Hn : val_has_no_locs w' |- _ => exact (no_locs_rel _ _ Hr Hn) end.
  (* VLeft *)
  - match goal with IH : forall A0 : list region_abs, to_abs ?x A0 -> _, Ht : to_abs ?x A |- _ =>
      destruct (IH _ Ht) as [a [Ha Hta]] end.
    exists a; split; [exact Ha | eapply SSem.ToAbsSum; [left; reflexivity | exact Hta]].
  (* VRight *)
  - match goal with IH : forall A0 : list region_abs, to_abs ?x A0 -> _, Ht : to_abs ?x A |- _ =>
      destruct (IH _ Ht) as [a [Ha Hta]] end.
    exists a; split; [exact Ha | eapply SSem.ToAbsSum; [right; reflexivity | exact Hta]].
  (* VMutBor *)
  - match goal with Hc : content_to_abs _ _ |- _ => inversion Hc as [q b a He | ]; subst; inversion He; subst end.
    match goal with IH : forall A0 : list region_abs, to_abs ?x A0 -> _, Ht : to_abs ?x ?va |- _ =>
      destruct (IH _ Ht) as [a [Ha Hta]] end.
    exists [SV.VMutBor l (SV.VIgnored (SP.ty_of w)) :: concat a]; split.
    + constructor; [| constructor]; constructor; [| exact (Forall2_concat _ _ _ Ha)].
      rewrite (val_rel_ty _ _ Hr).
      replace (ty_to (SP.ty_of w)) with (ty_to (SP.ty_of (SV.VIgnored (SP.ty_of w)))) at 1 by reflexivity.
      constructor; constructor.
    + apply SSem.ToAbsMutBorrow; [eapply no_borrows_rel | eapply no_bottoms_rel | exact Hta]; eassumption.
  (* VShrBor *)
  - match goal with Hc : content_to_abs _ _ |- _ => inversion Hc as [q b a He | ]; subst; inversion He; subst end.
    exists [[SV.VShrBor l t]]; split; [repeat constructor | apply SSem.ToAbsSharedBorrow].
Qed.

Lemma merge_abs_rel (a0 a1 : SS.region_abs) (b0 b1 x : region_abs) :
  merge_abs b0 b1 x -> Forall2 val_rel a0 b0 -> Forall2 val_rel a1 b1 ->
  exists a, Forall2 val_rel a x /\ SSem.merge_abs a0 a1 a.
Proof.
  intro H; revert a0 a1.
  induction H as [b0 b1 | l t b0 b1 b Hm IH | l v t b0 b1 b Hin Hm IH]; intros a0 a1 H0 H1.
  - exists (a0 ++ a1); split; [apply Forall2_app; assumption | apply SSem.MergeAbsUnion].
  - destruct (Forall2_val_rel_cons _ _ _ H0) as [y0 [a0' [-> [Hy0 H0']]]].
    destruct (Forall2_val_rel_cons _ _ _ H1) as [y1 [a1' [-> [Hy1 H1']]]].
    destruct (IH _ _ H0' H1') as [a [Ha Hm']].
    destruct (val_rel_mut_loan _ _ _ Hy0) as [t0 [-> ->]].
    destruct (val_rel_borrow _ _ _ Hy1)
      as [[l0 [u [u' [-> [Et [E Hu]]]]]] | [[l0 [t1 [-> [_ E]]]] | [k [t1 [-> [_ E]]]]]];
      injection E; intros; subst; try discriminate.
    destruct (val_rel_ignored _ _ Hu) as [t1 [-> Et1]]; simpl in Et.
    rewrite (ty_to_inj _ _ Et1) in *.
    exists a; split; [exact Ha | apply SSem.MergeAbsMut; exact Hm'].
  - destruct (Forall2_val_rel_cons _ _ _ H1) as [y1 [a1' [-> [Hy1 H1']]]].
    destruct (IH _ _ H0 H1') as [a [Ha Hm']].
    destruct (val_rel_borrow _ _ _ Hy1)
      as [[l0 [u [u' [-> [Et [E Hu]]]]]] | [[l0 [t1 [-> [_ E]]]] | [k [t1 [-> [_ E]]]]]];
      injection E; intros; subst; try discriminate.
    destruct (Forall2_In_r _ _ _ _ H0 Hin) as [y [Hy Hry]].
    destruct (val_rel_shr_loan _ _ _ Hry) as [wl [-> _]].
    exists a; split; [exact Ha | apply SSem.MergeAbsShared with (v := wl); assumption].
Qed.

Lemma abs_covers_rel (o : SS.state) (ov : state) (a : SS.region_abs) (b : region_abs) (l : loc) :
  state_rel o ov -> Forall2 val_rel a b -> abs_covers ov b l -> SSem.abs_covers o a l.
Proof.
  intros Hs Hab [l0 t v Hin Hc Hli].
  destruct (Forall2_In_r _ _ _ _ Hab Hin) as [y [Hy Hry]].
  destruct (val_rel_borrow _ _ _ Hry)
    as [[l1 [u [u' [-> [Et [E Hu]]]]]] | [[l1 [t1 [-> [Et E]]]] | [k [t1 [-> [_ E]]]]]];
    injection E; intros; subst; try discriminate.
  destruct Hc as [fp Hfp].
  destruct (fp_applies_rel _ _ _ _ Hs Hfp) as [pi0 [w [_ [Hw Hw0]]]].
  destruct (val_rel_shr_loan _ _ _ Hw) as [u [-> Hu]].
  destruct Hli as [dp [u1 Hd]].
  destruct (dp_applies_rel _ _ _ _ Hu Hd) as [dp0 [x [_ [Hx Hdx]]]].
  destruct (val_rel_shr_loan _ _ _ Hx) as [x' [-> _]].
  exact (SSem.CoversUnder _ _ _ _ t1 u Hy (ex_intro _ pi0 Hw0) (ex_intro _ dp0 (ex_intro _ x' Hdx))).
Qed.

Lemma replace_entries_at_rel (l0 l1 : loc) (t : Base.ty) (n : nat) (feas : list full_entry_addr) (ov x : state) :
  replace_entries_at feas (repeat (BShared l0 (ty_to t)) n) (repeat (BShared l1 (ty_to t)) n) ov x ->
  forall o, state_rel o ov ->
  exists fps0 o', state_rel o' x /\
    SSem.replace_values_at fps0 (repeat (SV.VShrBor l0 t) n) (repeat (SV.VShrBor l1 t) n) o o'.
Proof.
  intro H; remember (repeat (BShared l0 (ty_to t)) n) as olds eqn:E0;
    remember (repeat (BShared l1 (ty_to t)) n) as news eqn:E1; revert n E0 E1.
  induction H as [so | feas bs bs' fea b b' so om x Hr IH Ha Hsu]; intros n E0 E1 o Hs.
  - destruct n; [| discriminate]; exists [], o; split; [exact Hs | constructor].
  - destruct n; simpl in E0, E1; [discriminate |]; injection E0 as -> ->; injection E1 as -> ->.
    destruct (IH n eq_refl eq_refl o Hs) as [fps0 [om' [Hsm Hr0]]].
    destruct (fea_applies_inv _ _ _ Ha) as (t' & bc & Hf & He).
    destruct (state_updates_entry_inv _ _ _ _ Hsu) as (t2 & bc2 & bc' & Hf2 & Hb & Hup).
    pose proof (fp_applies_det _ _ _ _ Hf2 Hf) as E; injection E as -> ->; clear Hf2.
    set (q := fea_vp fea) in *; clearbody q.
    destruct (fp_applies_rel _ _ _ _ Hsm Hf) as [fp0 [w [Ep [Hw Hw0]]]].
    destruct (val_rel_borrow _ _ _ Hw)
      as [[l2 [u [u' [-> [Et [E Hu]]]]]] | [[l2 [t1 [-> [Et E]]]] | [k [t1 [-> [_ E]]]]]];
      subst; inversion He; subst; inversion Hb; subst.
    match goal with E : ty_to _ = ty_to _ |- _ => apply ty_to_inj in E; subst end.
    rewrite Ep in Hup.
    destruct (state_updates_rel _ _ _ _ (SV.VShrBor l1 _) _ Hsm (RelShrBor _ _) Hup) as [o2 [Hs2 Ho2]].
    exists (fp0 :: fps0), o2; split; [exact Hs2 |].
    simpl; econstructor; [exact Hr0 | exact Hw0 | exact Ho2].
Qed.

(** * The refinement up to dead references *)

Lemma le1_rel (ov x : state) :
  le1 ov x -> forall o, state_rel o ov -> exists o', state_rel o' x /\ SSem.le1 o o'.
Proof.
  intros H o Hs.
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
  - destruct o as [fr0 an0 ab0]; destruct Hs as [Hf [Ha Hb]]; simpl in *.
    destruct (Forall2_val_rel_cons _ _ _ Ha) as [y [an' [-> [Hy Ha']]]].
    destruct (to_abs_rel _ _ _ Hy Hto) as [a0 [Ha0 Hto0]].
    exists {| SS.vars := fr0; SS.anons := an'; SS.abs := a0 ++ ab0 |}; split.
    + split; [exact Hf | split; [exact Ha' | simpl; apply Forall2_app; assumption]].
    + exact (SSem.LeToAbs fr0 y an' ab0 a0 Hto0).
  (* LeToSymbolic *)
  - destruct (fp_applies_rel _ _ _ _ Hs Hfp) as [fp0 [w [-> [Hw Hw0]]]].
    pose proof (val_rel_no_dead_op _ _ Hw Hnb) as ->.
    rewrite ty_of_val_to in Hup.
    destruct (state_updates_rel _ _ _ _ (SV.VSymbolic (SP.ty_of w)) _ Hs (RelSymbolic _) Hup) as [o' [Hs' Ho']].
    exists o'; split; [exact Hs' |].
    apply (SSem.LeToSymbolic fp0 w); [exact Hw0 | exact Ho' | apply no_locs_of_to, Hnl
      | apply no_bottoms_of_to, Hnb | apply no_ignored_of_to, Hni |].
    rewrite ty_of_val_to in Hnp; exact (ty_to_not_pair_of _ Hnp).
  (* LeMoveValue *)
  - destruct (fp_applies_rel _ _ _ _ Hs Hfp) as [fp0 [w [-> [Hw Hw0]]]].
    rewrite (val_rel_ty _ _ Hw) in Hup, Hnp.
    destruct (state_updates_rel _ _ _ _ (SV.VBot (SP.ty_of w)) _ Hs (RelBot _) Hup) as [o1 [Hs1 Ho1]].
    exists (SSem.push_anon w o1); split; [exact (push_anon_rel _ _ _ _ Hs1 Hw) |].
    apply (SSem.LeMoveValue fp0 o o1 w); [exact Hw0 | exact Ho1 | | |].
    + intro C; apply Hnol; unfold has_outer_loan; rewrite (has_outer_loan_rel _ _ Hw); exact C.
    + intros [Ha | Hb]; apply Hnin;
        [left; exact (fp_inside_region_abs_to _ Ha) | right; exact (fp_inside_borrowed_val_to _ Hb)].
    + exact (ty_to_not_pair_of _ Hnp).
  (* LeMergeAbs *)
  - destruct o as [fr0 an0 ab0]; destruct Hs as [Hf [Ha Hb]]; simpl in *.
    destruct (Forall2_abs_cons _ _ _ Hb) as [b0 [r [-> [Hb0 Hr]]]].
    destruct (Forall2_abs_cons _ _ _ Hr) as [b1 [tl [-> [Hb1 Htl]]]].
    destruct (merge_abs_rel _ _ _ _ _ Hm Hb0 Hb1) as [c [Hc Hm']].
    exists {| SS.vars := fr0; SS.anons := an0; SS.abs := c :: tl |}; split.
    + split; [exact Hf | split; [exact Ha | constructor; assumption]].
    + exact (SSem.LeMergeAbs fr0 an0 tl b0 b1 c Hm').
  (* LeReborrowMutBorrow *)
  - destruct (fea_applies_inv _ _ _ Hfa) as (t & bc & Hfp & Hre).
    destruct (state_updates_entry_inv _ _ _ _ Hsu) as (t2 & bc2 & bc' & Hfp2 & Hbu & Hup).
    pose proof (fp_applies_det _ _ _ _ Hfp2 Hfp) as E; injection E as -> ->; clear Hfp2.
    set (fp := fea_path fea) in *; set (q := fea_vp fea) in *; clearbody fp q.
    destruct (fp_applies_rel _ _ _ _ Hs Hfp) as [fp0 [w [-> [Hw Hw0]]]].
    destruct (val_rel_borrow _ _ _ Hw)
      as [[l2 [u [u' [-> [-> [-> Hu]]]]]] | [[l2 [t1 [-> [-> ->]]]] | [k [t1 [-> [-> ->]]]]]];
      inversion Hre; subst; inversion Hbu; subst.
    destruct (state_updates_rel _ _ _ _ (SV.VMutBor l1 u) _ Hs (RelMutBor _ _ _ Hu) Hup) as [o1 [Hs1 Ho1]].
    exists (SSem.push_anon (SV.VMutBor l0 (SV.VMutLoan l1 (SP.ty_of u))) o1); split.
    + apply push_anon_rel; [exact Hs1 |].
      rewrite (val_rel_ty _ _ Hu).
      replace (ty_to (SP.ty_of u)) with (ty_to (SP.ty_of (SV.VMutLoan l1 (SP.ty_of u)))) at 1 by reflexivity.
      constructor; constructor.
    + exact (SSem.LeReborrowMutBorrow l0 l1 fp0 u o o1 (not_state_contains_loc_rel _ _ _ Hs Hfresh) Hw0 Ho1).
  (* LeEndSharedLoan *)
  - destruct (fp_applies_rel _ _ _ _ Hs (give_back_applies _ _ _ _ _ Hgb)) as [fp0 [w [-> [Hw Hw0]]]].
    destruct (val_rel_shr_loan _ _ _ Hw) as [u [-> Hu]].
    destruct (give_back_rel _ _ _ _ _ _ _ _ Hs Hu Hw0 Hgb) as [o' [Hs' Ho']].
    exists o'; split; [exact Hs' |].
    apply (SSem.LeEndSharedLoan o o' fp0 l u); [| exact Ho' | exact (not_state_contains_loc_rel _ _ _ Hs' Hno)].
    destruct Hin as [Ha | Hsl];
      [left; exact (fp_inside_region_abs_of_to _ Ha) | right; exact (fp_inside_shared_loan_of_to _ Hsl)].
  (* LeReborrowSharedBorrow *)
  - destruct Hc as [fpc Hfpc].
    destruct (fp_applies_rel _ _ _ _ Hs Hfpc) as [pic [wl [_ [Hwl Hwl0]]]].
    destruct (val_rel_shr_loan _ _ _ Hwl) as [w [-> Hw]].
    pose proof (val_rel_no_dead_op _ _ Hw Hnb) as ->.
    rewrite ty_of_val_to in Hrv; destruct Hrv as [feas Hrv].
    destruct (replace_entries_at_rel _ _ _ _ _ _ _ Hrv o Hs) as [fps0 [o1 [Hs1 Ho1]]].
    exists (SSem.push_abs [SV.VShrBor l0 (SP.ty_of w); SV.VShrLoan l1 (SP.strip_outer_loans w)] o1); split.
    + apply push_abs_rel; [exact Hs1 |].
      rewrite ty_of_val_to, <- strip_outer_loans_to.
      constructor; [constructor | constructor; [constructor; apply val_rel_to | constructor]].
    + apply (SSem.LeReborrowSharedBorrow n l0 l1 w o o1).
      * exact (not_state_contains_loc_rel _ _ _ Hs Hfresh).
      * exact (no_bottoms_of_to _ Hnb).
      * exact (no_mut_loans_of_to _ Hnml).
      * exact (no_borrows_of_to _ Hnbor).
      * exists pic; exact Hwl0.
      * exists fps0; exact Ho1.
  (* LePermAbs *)
  - destruct o as [fr0 an0 ab0]; destruct Hs as [Hf [Ha Hb]]; simpl in *.
    destruct (Forall2_perm_r _ _ _ _ Hb Hp) as [ab' [Hp' Hb']].
    exists {| SS.vars := fr0; SS.anons := an0; SS.abs := ab' |}; split;
      [split; [exact Hf | split; assumption] | apply SSem.LePermAbs; exact Hp'].
  (* LePermInAbs *)
  - destruct o as [fr0 an0 ab0]; destruct Hs as [Hf [Ha Hb]]; simpl in *.
    destruct (Forall2_abs_cons _ _ _ Hb) as [b [tl [-> [Hb0 Htl]]]].
    destruct (Forall2_perm_r _ _ _ _ Hb0 Hp) as [b' [Hp' Hb']].
    exists {| SS.vars := fr0; SS.anons := an0; SS.abs := b' :: tl |}; split;
      [split; [exact Hf | split; [exact Ha | constructor; assumption]] | apply SSem.LePermInAbs; exact Hp'].
  (* LePermAnons *)
  - destruct o as [fr0 an0 ab0]; destruct Hs as [Hf [Ha Hb]]; simpl in *.
    destruct (Forall2_perm_r _ _ _ _ Ha Hp) as [an' [Hp' Ha']].
    exists {| SS.vars := fr0; SS.anons := an'; SS.abs := ab0 |}; split;
      [split; [exact Hf | split; assumption] | apply SSem.LePermAnons; exact Hp'].
  (* LeAbsDropCoveredBorrow *)
  - destruct o as [fr0 an0 ab0]; destruct Hs as [Hf [Ha Hb]]; simpl in *.
    destruct (Forall2_abs_cons _ _ _ Hb) as [b [tl [-> [Hb0 Htl]]]].
    destruct (Forall2_val_rel_cons _ _ _ Hb0) as [y [b' [-> [Hy Hb']]]].
    destruct (val_rel_borrow _ _ _ Hy)
      as [[l2 [u [u' [-> [_ [E _]]]]]] | [[l2 [t1 [-> [-> E]]]] | [k [t1 [-> [_ E]]]]]];
      injection E; intros; subst; try discriminate.
    exists {| SS.vars := fr0; SS.anons := an0; SS.abs := b' :: tl |}; split.
    + split; [exact Hf | split; [exact Ha | constructor; assumption]].
    + apply SSem.LeAbsDropCoveredBorrow.
      apply (abs_covers_rel _ {| vars := frame; anons := anons'; abs := a :: abs_tl |} _ a);
        [split; [exact Hf | split; [exact Ha | constructor; assumption]] | exact Hb' | exact Hcov].
Qed.

Lemma refinement_conservative_rel (o : SS.state) (ov x : state) :
  state_rel o ov -> le_sharp ov x -> exists o', state_rel o' x /\ SSem.le_sharp o o'.
Proof.
  intros Hs H; unfold le_sharp in H; revert o Hs.
  induction H as [ov x Hst | ov | ov om x H1 IH1 H2 IH2]; intros o Hs.
  - destruct (le1_rel _ _ Hst o Hs) as [o' [Hs' Ho']].
    exists o'; split; [exact Hs' | apply rt_step; exact Ho'].
  - exists o; split; [exact Hs | apply rt_refl].
  - destruct (IH1 o Hs) as [o1 [Hs1 Ho1]].
    destruct (IH2 o1 Hs1) as [o2 [Hs2 Ho2]].
    exists o2; split; [exact Hs2 | exact (rt_trans _ _ _ _ _ Ho1 Ho2)].
Qed.

(** * The signature, backwards *)

Lemma abs_contains_loc_to (l : loc) (a : list SV.val) :
  SSem.abs_contains_loc l a -> abs_contains_loc l (map val_to a).
Proof.
  intros [e [He H]]; exists (val_to e); split; [exact (in_map val_to _ _ He) | exact (val_contains_loc_to _ _ H)].
Qed.

Lemma init_extern_of_to (t : Base.ty) (ext : list val) :
  init_extern (ty_to t) ext -> exists a, ext = map val_to a /\ SSem.init_extern t a.
Proof.
  intro H; remember (ty_to t) as T eqn:ET; revert t ET.
  induction H as [T Hn | t0 t1 a0 a1 Hc H0 IH0 H1 IH1 Hd | T V a Hc]; intros t ET.
  - exists []; split; [reflexivity |]; apply SSem.InitExternSymbolic.
    subst; rewrite <- contains_ref_to; congruence.
  - destruct (ty_to_pair _ _ _ ET) as [s0 [s1 [-> [-> ->]]]].
    destruct (IH0 _ eq_refl) as [b0 [-> Hb0]]; destruct (IH1 _ eq_refl) as [b1 [-> Hb1]].
    exists (b0 ++ b1); split; [rewrite map_app; reflexivity |].
    apply SSem.InitExternPair; [rewrite <- (contains_ref_to (Base.TPair s0 s1)); exact Hc | exact Hb0 | exact Hb1 |].
    intros l C0 C1; exact (Hd l (abs_contains_loc_to _ _ C0) (abs_contains_loc_to _ _ C1)).
  - destruct (ty_to_ref _ _ _ ET) as [k [t' [-> [-> ->]]]].
    inversion Hc as [? q k' u b Hvt Hent | ]; subst; simpl in Hvt; injection Hvt as <-.
    inversion Hent; subst.
    + exists [SV.VMutBor l (SV.VIgnored t')]; split; [reflexivity |].
      apply SSem.InitExternMut; rewrite <- contains_ref_to; congruence.
    + exists [SV.VShrBor l t']; split; [reflexivity |].
      apply SSem.InitExternShared; rewrite <- contains_ref_to; congruence.
Qed.

Lemma inst_arg_of_to (t : Base.ty) (a_ext : list SV.val) (vin : val) (ain : list val) :
  inst_arg (ty_to t) (map val_to a_ext) vin ain ->
  exists v a_in, vin = val_to v /\ ain = map val_to a_in /\ SSem.inst_arg t a_ext v a_in.
Proof.
  intros [a_out [Hout [Hfresh ->]]].
  destruct (proj_output_of_to _ _ _ Hout) as [v [a0 [-> [-> Ha0]]]].
  exists v, (a_ext ++ a0); split; [reflexivity | split; [rewrite map_app; reflexivity |]].
  exists a0; split; [exact Ha0 | split; [| reflexivity]].
  intros l Hl C; exact (Hfresh l (abs_contains_loc_to _ _ Hl) (out_contains_loc_to _ _ _ C)).
Qed.

Lemma Forall2_val_rel_to_inv (a b : list SV.val) : Forall2 val_rel a (map val_to b) -> a = b.
Proof.
  revert a; induction b as [| x b IH]; intros a H; inversion H; subst; [reflexivity |].
  f_equal; [apply val_rel_to_inv; assumption | apply IH; assumption].
Qed.

Lemma state_rel_to_inv (o o1 : SS.state) : state_rel o (state_to o1) -> o = o1.
Proof.
  destruct o as [[lv iv rv] an ab], o1 as [[lv1 iv1 rv1] an1 ab1].
  intros [[H1 [H2 H3]] [Ha Hb]]; simpl in *.
  apply val_rel_to_inv in H1, H2, H3; apply Forall2_val_rel_to_inv in Ha; subst.
  f_equal; clear - Hb; revert ab Hb; induction ab1 as [| x ab1 IH]; intros ab Hb; inversion Hb; subst; [reflexivity |].
  f_equal; [apply Forall2_val_rel_to_inv; assumption | apply IH; assumption].
Qed.

(** * The check *)

(** A translated function that passes the views borrow check passes the
    vanilla one. *)
Theorem borrow_checks_conservative :
  forall pr f, borrow_checks (program_to pr) (FromVanilla.fndecl_to f) -> SSem.borrow_checks pr f.
Proof.
  intros pr f [o0 [o1 [s [Hfi [Hev Href]]]]].
  inversion Hfi as [fd ext vin ain vout aout Hext Hin Hout E1 E2 E3]; subst; clear Hfi.
  cbn [FromVanilla.fndecl_to arg local ret body] in *.
  destruct (init_extern_of_to _ _ Hext) as [a_ext [-> Hext0]].
  destruct (inst_arg_of_to _ _ _ _ Hin) as [v [a_in [-> [-> Hin0]]]].
  destruct (inst_arg_of_to _ _ _ _ Hout) as [v_out [a_sig [-> [-> Hout0]]]].
  set (O0 := {| SS.vars := {| SS.inv := v; SS.locv := SP.bot_of (Base.local f); SS.retv := SP.bot_of (Base.ret f) |};
                SS.anons := []; SS.abs := [a_in] |}).
  set (O1 := {| SS.vars := {| SS.inv := SP.bot_of (Base.arg f); SS.locv := SP.bot_of (Base.local f); SS.retv := v_out |};
                SS.anons := []; SS.abs := [a_sig] |}).
  rewrite !bot_of_ty_to in Hev, Href.
  change {| vars := {| inv := val_to v; locv := val_to (SP.bot_of (Base.local f)); retv := val_to (SP.bot_of (Base.ret f)) |};
            anons := []; abs := [map val_to a_in] |} with (state_to O0) in Hev.
  change {| vars := {| inv := val_to (SP.bot_of (Base.arg f)); locv := val_to (SP.bot_of (Base.local f)); retv := val_to v_out |};
            anons := []; abs := [map val_to a_sig] |} with (state_to O1) in Href.
  destruct (conservative_rel _ _ _ _ Hev O0 (Base.body f) (VT.entry_well_typed _ _ _ _ _ _ Hext0 Hin0)
              (state_rel_to O0) eq_refl) as [res [Hres Hev0]].
  exists O0, O1, res; split; [exact (SSem.FnInitEndStates f a_ext v a_in v_out a_sig Hext0 Hin0 Hout0) |].
  split; [exact Hev0 |].
  intros [r o] Hro.
  destruct (Forall2_In_l _ _ _ _ Hres Hro) as [[r' ov] [Hro' [Er Hso]]]; simpl in Er, Hso; subst r'.
  destruct (Href (r, ov) Hro') as [-> | [-> Hle]]; [left; reflexivity | right; split; [reflexivity |]].
  destruct (refinement_conservative_rel _ _ _ Hso Hle) as [o' [Hs' Ho']].
  rewrite (state_rel_to_inv _ _ Hs') in Ho'; exact Ho'.
Qed.

(** The vanilla and views borrow checks accept the same vanilla functions. *)
Corollary borrow_checks_agree :
  forall pr f, SSem.borrow_checks pr f <-> borrow_checks (program_to pr) (FromVanilla.fndecl_to f).
Proof.
  intros pr f; split; [apply borrow_checks_backward_compatible | apply borrow_checks_conservative].
Qed.
