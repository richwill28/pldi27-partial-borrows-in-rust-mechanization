Require Import Mechanization.semantics.views.symbolic.SymbolicSemantics.
Require Import Mechanization.proofs.views.spec.FromVanillaSym.
Require Import Mechanization.proofs.views.symbolic.Compatible.
Require Import Mechanization.proofs.views.symbolic.SymbolicSemantics.
Require Import Mechanization.semantics.common.data.Base Mechanization.proofs.common.lib Mechanization.proofs.common.operations.CommonOperations.
Require Mechanization.proofs.views.spec.FromVanilla.
From Stdlib Require Import List Relations Permutation.
Import ListNotations.

(** * Values *)

Lemma strip_outer_loans_to (v : SV.val) : val_to (SP.strip_outer_loans v) = strip_outer_loans (val_to v).
Proof. induction v; simpl; rewrite ?IHv, ?IHv1, ?IHv2, ?sym_of_to, ?ty_of_val_to; reflexivity. Qed.

Lemma ty_to_not_pair (t : Base.ty) :
  (forall a b, t <> Base.TPair a b) -> forall a b, ty_to t <> TPair a b.
Proof. intros H a b; destruct t; simpl; try discriminate; exfalso; exact (H _ _ eq_refl). Qed.

Lemma no_ignored_to (v : SV.val) : SP.no_ignored v -> no_ignored (val_to v).
Proof.
  intros H [dp [t Hd]]; apply H.
  destruct (dp_applies_of_to _ _ _ Hd) as [dp0 [w [_ [Ew Hw]]]].
  destruct w; simpl in Ew; try discriminate.
  exists dp0, t0; exact Hw.
Qed.

Lemma no_borrows_to (v : SV.val) : SP.no_borrows v -> no_borrows (val_to v).
Proof.
  intros [Hm Hs]; split.
  - intros [dp [l [u [Hd He]]]]; apply Hm.
    destruct (dp_applies_of_to _ _ _ Hd) as [dp0 [w [_ [-> Hw]]]].
    inversion He as [? t bc q u' Ha]; subst.
    match goal with E : VBorrow _ _ = val_to w |- _ =>
      destruct w; simpl in E; try discriminate; injection E; intros; subst; inversion Ha; subst end.
    eexists _, _, _; exact Hw.
  - intros [dp [l [u [Hd He]]]]; apply Hs.
    destruct (dp_applies_of_to _ _ _ Hd) as [dp0 [w [_ [-> Hw]]]].
    inversion He as [? t bc q u' Ha]; subst.
    match goal with E : VBorrow _ _ = val_to w |- _ =>
      destruct w; simpl in E; try discriminate; injection E; intros; subst; inversion Ha; subst end.
    eexists _, _, _; exact Hw.
Qed.

Lemma has_outer_loan_to (v : SV.val) : ~ SP.has_outer_loan v -> ~ has_outer_loan (val_to v).
Proof. unfold SP.has_outer_loan, has_outer_loan; rewrite has_outer_loan_b_to; exact (fun H => H). Qed.

Lemma loan_inside_to (l : loc) (v : SV.val) : vanilla.symbolic.operations.ValueOperations.loan_inside l v -> loan_inside l (val_to v).
Proof. intros [dp [u H]]; exists (dp_to dp), (val_to u); exact (dp_applies_to _ _ _ H). Qed.

(** * States *)

Lemma state_to_push_anon (v : SV.val) (o : SS.state) :
  state_to (SSem.push_anon v o) = push_anon (val_to v) (state_to o).
Proof. reflexivity. Qed.

Lemma state_to_push_abs (a : SS.region_abs) (o : SS.state) :
  state_to (SSem.push_abs a o) = push_abs (map val_to a) (state_to o).
Proof. reflexivity. Qed.

Lemma state_contains_to (v : SV.val) (o : SS.state) :
  SSem.state_contains v o -> state_contains (val_to v) (state_to o).
Proof. intros [fp H]; exists (fp_to fp); exact (fp_applies_to _ _ _ H). Qed.

Lemma fp_inside_region_abs_to (fp : SSemData.full_path) :
  SSem.fp_inside_region_abs fp -> fp_inside_region_abs (fp_to fp).
Proof. intros [r [i E]]; exists r, i; destruct fp as [va dp]; simpl in *; subst; reflexivity. Qed.

Lemma fp_inside_shared_loan_to (fp : SSemData.full_path) :
  SSem.fp_inside_shared_loan fp -> fp_inside_shared_loan (fp_to fp).
Proof.
  destruct fp as [va dp]; unfold SSem.fp_inside_shared_loan, vanilla.symbolic.operations.ValueOperations.dp_inside_shared_loan,
    fp_inside_shared_loan, dp_inside_shared_loan; simpl.
  exact (in_map FromVanilla.seg_to dp VPathsData.PiUnloan).
Qed.

Lemma replace_entries_at_to (l0 l1 : loc) (t : Base.ty) (n : nat) (fps : list SSemData.full_path) (o o' : SS.state) :
  SSem.replace_values_at fps (repeat (SV.VShrBor l0 t) n) (repeat (SV.VShrBor l1 t) n) o o' ->
  replace_entries_at (map (fun fp => fea_of (fp_to fp) VPEpsilon) fps)
    (repeat (BShared l0 (ty_to t)) n) (repeat (BShared l1 (ty_to t)) n) (state_to o) (state_to o').
Proof.
  remember (repeat (SV.VShrBor l0 t) n) as olds eqn:E0; remember (repeat (SV.VShrBor l1 t) n) as news eqn:E1.
  intro H; revert n E0 E1.
  induction H as [o | fps vals vals' fp val val' o o' o'' Hr IH Happ Hup]; intros n E0 E1.
  - destruct n; [constructor | discriminate].
  - destruct n; simpl in E0, E1; [discriminate |]; injection E0 as -> ->; injection E1 as -> ->; simpl.
    pose proof (fp_applies_to _ _ _ Happ) as Hf; simpl in Hf.
    econstructor; [exact (IH n eq_refl eq_refl) | exact (fea_applies_at _ _ _ _ _ _ Hf (EntrySingle _ _)) |].
    exact (state_updates_entry_at _ _ _ _ _ _ _ _ Hf (BorrowUpdSingle _ _ _) (state_updates_to _ _ _ _ Hup)).
Qed.

(** * Abstractions *)

Lemma to_abs_to (v : SV.val) (a : list SS.region_abs) :
  SSem.to_abs v a -> to_abs (val_to v) (map (map val_to) a).
Proof.
  induction 1 as [v Hnl | v v' t a Hor Hto IH | l t | l v Hnl | vl al vr ar Hl IHl Hr IHr | l t
                 | l v va Hnb Hnbot Hto IH]; simpl.
  - apply ToAbsEmpty, no_locs_to, Hnl.
  - destruct Hor as [-> | ->]; simpl; eapply ToAbsSum; [left; reflexivity | exact IH | right; reflexivity | exact IH].
  - apply ToAbsMutLoan.
  - apply ToAbsSharedLoan, no_locs_to, Hnl.
  - rewrite map_app; apply ToAbsPair; assumption.
  - apply ToAbsBorrow, ContentToAbsSingle, EntryToAbsShared.
  - rewrite concat_map, <- ty_of_val_to.
    apply ToAbsBorrow, ContentToAbsSingle, EntryToAbsMut;
      [apply no_borrows_to, Hnb | apply no_bottoms_to, Hnbot | exact IH].
Qed.

Lemma merge_abs_to (a0 a1 a : SS.region_abs) :
  SSem.merge_abs a0 a1 a -> merge_abs (map val_to a0) (map val_to a1) (map val_to a).
Proof.
  induction 1 as [a0 a1 | l t a0 a1 a Hm IH | l v t a0 a1 a Hin Hm IH]; simpl.
  - rewrite map_app; apply MergeAbsUnion.
  - apply MergeAbsMut; exact IH.
  - apply MergeAbsShared with (v := val_to v); [exact (in_map val_to _ _ Hin) | exact IH].
Qed.

Lemma abs_covers_to (o : SS.state) (a : SS.region_abs) (l : loc) :
  SSem.abs_covers o a l -> abs_covers (state_to o) (map val_to a) l.
Proof.
  intros [l0 t v Hin Hc Hli].
  apply (CoversUnder _ _ _ l0 (ty_to t) (val_to v));
    [exact (in_map val_to _ _ Hin) | exact (state_contains_to _ _ Hc) | exact (loan_inside_to _ _ Hli)].
Qed.

(** * The refinement *)

Lemma le1_backward_compatible :
  forall o o', SSem.le1 o o' -> le1 (state_to o) (state_to o').
Proof.
  intros o o' H; destruct H as
    [ frame v anons' abs' a Hto
    | fp v ov os Hfp Hup Hnl Hnb Hni Hnp
    | fp ov ob v Hfp Hup Hnol Hnin Hnp
    | frame anons' abs_tl a0 a1 a Hm
    | l0 l1 fp v ob0 ob1 Hfresh Hfp Hup
    | o o' fp l v Hin Hgb Hno
    | n l0 l1 v o o' Hfresh Hnb Hnml Hnbor Hc Hrv
    | frame anons' abs1 abs2 Hp
    | frame anons' a a' abs_tl Hp
    | frame anons1 anons2 abs' Hp
    | frame anons' abs_tl a l t Hcov ].
  (* LeToAbs *)
  - unfold state_to; simpl; rewrite map_app.
    apply LeToAbs, to_abs_to, Hto.
  (* LeToSymbolic *)
  - apply (LeToSymbolic (fp_to fp) (val_to v)).
    + exact (fp_applies_to _ _ _ Hfp).
    + rewrite ty_of_val_to; exact (state_updates_to _ _ _ _ Hup).
    + exact (no_locs_to _ Hnl).
    + exact (no_bottoms_to _ Hnb).
    + exact (no_ignored_to _ Hni).
    + rewrite ty_of_val_to; exact (ty_to_not_pair _ Hnp).
  (* LeMoveValue *)
  - rewrite state_to_push_anon; apply (LeMoveValue (fp_to fp)).
    + exact (fp_applies_to _ _ _ Hfp).
    + rewrite ty_of_val_to; exact (state_updates_to _ _ _ _ Hup).
    + exact (has_outer_loan_to _ Hnol).
    + intros [Ha | Hb];
        [exact (not_fp_inside_region_abs_to _ (fun x => Hnin (or_introl x)) Ha)
        | exact (not_fp_inside_borrowed_val_to _ (fun x => Hnin (or_intror x)) Hb)].
    + rewrite ty_of_val_to; exact (ty_to_not_pair _ Hnp).
  (* LeMergeAbs *)
  - apply LeMergeAbs, merge_abs_to, Hm.
  (* LeReborrowMutBorrow *)
  - rewrite state_to_push_anon; simpl; rewrite <- ty_of_val_to.
    pose proof (fp_applies_to _ _ _ Hfp) as Hf; simpl in Hf; rewrite <- ty_of_val_to in Hf.
    pose proof (state_updates_to _ _ _ _ Hup) as Hu; simpl in Hu; rewrite <- ty_of_val_to in Hu.
    apply (LeReborrowMutBorrow l0 l1 (fea_of (fp_to fp) VPEpsilon) (val_to v)).
    + exact (not_state_contains_loc_to _ _ Hfresh).
    + exact (fea_applies_at _ _ _ _ _ _ Hf (EntrySingle _ _)).
    + exact (state_updates_entry_at _ _ _ _ _ _ _ _ Hf (BorrowUpdSingle _ _ _) Hu).
  (* LeEndSharedLoan *)
  - apply (LeEndSharedLoan _ _ (fp_to fp) l (val_to v)).
    + destruct Hin as [Ha | Hs]; [left; exact (fp_inside_region_abs_to _ Ha) | right; exact (fp_inside_shared_loan_to _ Hs)].
    + exact (give_back_to _ _ _ _ _ Hgb).
    + exact (not_state_contains_loc_to _ _ Hno).
  (* LeReborrowSharedBorrow *)
  - rewrite state_to_push_abs; simpl; rewrite strip_outer_loans_to, <- ty_of_val_to.
    destruct Hrv as [fps Hrv].
    apply (LeReborrowSharedBorrow n l0 l1 (val_to v)).
    + exact (not_state_contains_loc_to _ _ Hfresh).
    + exact (no_bottoms_to _ Hnb).
    + exact (no_mut_loans_to _ Hnml).
    + exact (no_borrows_to _ Hnbor).
    + exact (state_contains_to _ _ Hc).
    + rewrite ty_of_val_to; exists (map (fun fp => fea_of (fp_to fp) VPEpsilon) fps).
      exact (replace_entries_at_to _ _ _ _ _ _ _ Hrv).
  (* LePermAbs *)
  - apply LePermAbs, Permutation_map, Hp.
  (* LePermInAbs *)
  - apply LePermInAbs, Permutation_map, Hp.
  (* LePermAnons *)
  - apply LePermAnons, Permutation_map, Hp.
  (* LeAbsDropCoveredBorrow *)
  - apply LeAbsDropCoveredBorrow.
    exact (abs_covers_to _ _ _ Hcov).
Qed.

(** Backward compatibility of the refinement: a vanilla symbolic refinement
    between two states is a views refinement between their translations. *)
Theorem refinement_backward_compatible :
  forall o o', SSem.le_sharp o o' -> le_sharp (state_to o) (state_to o').
Proof.
  induction 1; [apply rt_step, le1_backward_compatible; assumption | apply rt_refl | eapply rt_trans; eassumption].
Qed.
