(*! Swapping two labels everywhere ([relabel_state], the substitution
    [LeRename] applies): it commutes with reads and writes, and maps runs
    to runs and refinements to refinements. *)

From Stdlib Require Import Relations.Relation_Operators.
Require Import Mechanization.proofs.vanilla.combined.PlusSemantics.
Require Import Mechanization.semantics.vanilla.combined.data.State Mechanization.semantics.vanilla.combined.PlusSemantics.
Require Import Mechanization.semantics.vanilla.symbolic.data.Values.
Require Import Mechanization.semantics.vanilla.combined.PlusSemantics.
Require Import Mechanization.proofs.vanilla.symbolic.operations.ValueOperations.
Require Import Mechanization.syntax.vanilla.Syntax Mechanization.semantics.common.operations.CommonOperations Mechanization.semantics.vanilla.common.operations.VanillaOperations.
Require Import Mechanization.semantics.common.data.Base Mechanization.proofs.common.lib Mechanization.proofs.common.operations.CommonOperations.
From Stdlib Require Import List Lia Permutation Bool FunctionalExtensionality Arith.PeanoNat.
Import ListNotations.
Require Import Mechanization.semantics.vanilla.common.operations.VanillaOperations.
Require Import Mechanization.proofs.vanilla.common.operations.VanillaOperations.
Require Import Mechanization.proofs.vanilla.spec.StateWF.
Require Import Mechanization.proofs.vanilla.combined.Framing.
Require Import Mechanization.proofs.vanilla.combined.FreshLabel.

Lemma relabel_val_invol (k k' : loc)(v : val) : relabel_val k k' (relabel_val k k' v) = v.
Proof. induction v; simpl; f_equal; auto using ren_ren. Qed.



(*@ congr relabel *)
Lemma relabel_sym (l l' : loc)(t : ty) : relabel_val l l' (sym_of t) = sym_of t.
Proof. induction t; simpl; try reflexivity; rewrite IHt1, IHt2; reflexivity. Qed.

(*@ congr relabel *)
Lemma relabel_bot (l l' : loc)(t : ty) : relabel_val l l' (bot_of t) = bot_of t.
Proof. induction t; simpl; try reflexivity; rewrite IHt1, IHt2; reflexivity. Qed.

Ltac dp_sub Hd :=
  first [ eapply DPPair0; exact Hd | eapply DPPair1; exact Hd | eapply DPLeft; exact Hd
        | eapply DPRight; exact Hd | eapply DPUnloan; exact Hd | eapply DPUnbor; exact Hd ].

Ltac absent_sub H0 H1 :=
  let Hc := fresh "Hc" in
  let dp := fresh "dp" in let sv := fresh "sv" in let Hd := fresh "Hd" in
  intro Hc;
  first [ apply H0; refine (sub_contains_loc _ _ _ _ Hc); intros dp sv Hd; eexists; dp_sub Hd
        | apply H1; refine (sub_contains_loc _ _ _ _ Hc); intros dp sv Hd; eexists; dp_sub Hd ].

Ltac vcl_here_tac :=
  first [ exact (VCL _ _ _ _ (DPNil _) (IsMutLoan _ _)) | exact (VCL _ _ _ _ (DPNil _) (IsShrLoan _ _))
        | exact (VCL _ _ _ _ (DPNil _) (IsMutBor _ _)) | exact (VCL _ _ _ _ (DPNil _) (IsShrBor _ _)) ].

Ltac absent_here H0 H1 :=
  let E := fresh "E" in
  intro E; subst;
  first [ apply H0; vcl_here_tac | apply H1; vcl_here_tac ].

Lemma relabel_val_absent l0 l1 v :
  ~ val_contains_loc l0 v -> ~ val_contains_loc l1 v -> relabel_val l0 l1 v = v.
Proof.
  induction v as [| t | a IHa b IHb | a IHa t | t a IHa | t | l t | l a IHa | l a IHa | l t | t]; intros H0 H1; simpl; try reflexivity.
  - rewrite IHa, IHb; [reflexivity | ..]; absent_sub H0 H1.
  - rewrite IHa; [reflexivity | ..]; absent_sub H0 H1.
  - rewrite IHa; [reflexivity | ..]; absent_sub H0 H1.
  - rewrite ren_absent; [reflexivity | ..]; absent_here H0 H1.
  - rewrite ren_absent, IHa; [reflexivity | ..]; first [absent_sub H0 H1 | absent_here H0 H1].
  - rewrite ren_absent, IHa; [reflexivity | ..]; first [absent_sub H0 H1 | absent_here H0 H1].
  - rewrite ren_absent; [reflexivity | ..]; absent_here H0 H1.
Qed.

Lemma relabel_val_no_locs (k k' : loc)(w : val) :
  val_has_no_locs w -> relabel_val k k' w = w.
Proof. intro H; apply relabel_val_absent; apply H. Qed.

Lemma relabel_vbot (k k' : loc)(t : ty) : relabel_val k k' (VBot t) = VBot t.
Proof. reflexivity. Qed.

(*@ struct *)
Lemma dp_applies_relabel_inv (l l' : loc)(dp : direct_path)(v sv' : val) :
  dp_applies dp (relabel_val l l' v) sv' ->
  exists sv, dp_applies dp v sv /\ sv' = relabel_val l l' sv.
Proof.
  intro H; apply (dp_relabel l l') in H; rewrite relabel_val_invol in H.
  exists (relabel_val l l' sv'); split; [exact H | symmetry; apply relabel_val_invol].
Qed.

(** * Relabelling commutes with reads and writes *)

(*@ struct *)
Lemma relabel_state_mk (k k' : loc)(fr : list frame)(an : list val)
  (ab : list region_abs) :
  relabel_state k k' {| frames := fr; anons := an; abs := ab |}
  = {| frames := map (map_frame (relabel_val k k')) fr;
       anons := map (relabel_val k k') an;
       abs := map (map (relabel_val k k')) ab |}.
Proof. reflexivity. Qed.

Lemma state_get_relabel l0 l1 x o : state_get x (relabel_state l0 l1 o) = option_map (relabel_val l0 l1) (state_get x o).
Proof. destruct o as [[| f fr] an ab]; [reflexivity |]; destruct x; reflexivity. Qed.


Lemma relabel_state_invol (k k' : loc)(o : state) : relabel_state k k' (relabel_state k k' o) = o.
Proof.
  unfold relabel_state, map_state; destruct o as [frs ans abss]; simpl; f_equal.
  - rewrite map_map; apply map_id_ext; intros [a b c] _; unfold map_frame; simpl; rewrite !relabel_val_invol; reflexivity.
  - rewrite map_map; apply map_id_ext; intros v _; apply relabel_val_invol.
  - rewrite map_map; apply map_id_ext; intros a _; rewrite map_map; apply map_id_ext; intros v _; apply relabel_val_invol.
Qed.

Lemma relabel_val_sym l0 l1 v : relabel_val l1 l0 v = relabel_val l0 l1 v.
Proof. induction v; simpl; rewrite ?(ren_sym l0 l1); congruence. Qed.

Lemma relabel_state_sym l0 l1 o : relabel_state l1 l0 o = relabel_state l0 l1 o.
Proof.
  destruct o as [fr an ab]; unfold relabel_state, map_state; simpl; f_equal.
  - apply map_ext; intros [a b c]; unfold map_frame; simpl; rewrite !(relabel_val_sym l0 l1); reflexivity.
  - apply map_ext; intro v; apply relabel_val_sym.
  - apply map_ext; intro a; apply map_ext; intro v; apply relabel_val_sym.
Qed.

Lemma relabel_state_absent (l l' : loc) (o : state) :
  ~ state_contains_loc l o -> ~ state_contains_loc l' o ->
  relabel_state l l' o = o.
Proof.
  intros H H'; unfold relabel_state; apply map_state_id.
  intros w Hw; apply relabel_val_absent; [exact (fresh_vals _ _ _ H Hw) | exact (fresh_vals _ _ _ H' Hw)].
Qed.

Lemma state_set_fun_relabel l0 l1 va r o :
  relabel_state l0 l1 (state_set_fun va r o) = state_set_fun va (relabel_val l0 l1 r) (relabel_state l0 l1 o).
Proof.
  destruct o as [fr an ab]; destruct va as [n x | n | p i]; unfold state_set_fun, relabel_state, map_state; cbn [frames anons abs].
  - rewrite nth_error_map; destruct (nth_error fr n) as [f|] eqn:Hf; cbn [option_map]; [| reflexivity].
    cbn [frames anons abs]; f_equal; rewrite <- list_set_map; f_equal; destruct x, f; reflexivity.
  - f_equal; symmetry; apply list_set_map.
  - cbv [region_abs] in *; rewrite nth_error_map; destruct (nth_error ab p) as [a|] eqn:Ha; cbn [option_map]; [| reflexivity].
    cbn [frames anons abs]; f_equal; rewrite list_set_map, list_set_map; reflexivity.
Qed.

Lemma val_set_relabel l0 l1 d v w :
  relabel_val l0 l1 (val_set d v w) = val_set d (relabel_val l0 l1 v) (relabel_val l0 l1 w).
Proof.
  unfold val_set; revert v; induction d as [| seg d IH]; intro v; [reflexivity |].
  destruct seg as [| [| [| n]] |], v; simpl; rewrite ?IH; reflexivity.
Qed.

Lemma state_write_relabel l0 l1 fp o w :
  relabel_state l0 l1 (state_write fp o w) = state_write fp (relabel_state l0 l1 o) (relabel_val l0 l1 w).
Proof.
  destruct fp as [va d]; unfold state_write, state_map; cbn [fst snd]; unfold relabel_state at 2; rewrite state_get_va_map.
  destruct (state_get_va va o) as [r|]; cbn [option_map]; [| reflexivity].
  rewrite state_set_fun_relabel; fold (val_set d r w); fold (val_set d (relabel_val l0 l1 r) (relabel_val l0 l1 w)).
  rewrite val_set_relabel; reflexivity.
Qed.

Lemma has_outer_loan_relabel (l l' : loc)(v : val) :
  has_outer_loan_b (relabel_val l l' v) = has_outer_loan_b v.
Proof. induction v; simpl; try congruence; reflexivity. Qed.

Definition relabel_res (l l' : loc)(r : stmt_res) : stmt_res :=
  match r with
  | NoFuel => NoFuel
  | Finished tag o => Finished tag (relabel_state l l' o)
  end.

(** * Labels under a swap *)

(*@ congr relabel *)
Lemma state_vals_relabel (k k' : loc)(o : state) :
  state_vals (relabel_state k k' o) = map (relabel_val k k') (state_vals o).
Proof.
  destruct o as [fr an ab]; unfold state_vals, relabel_state, map_state; simpl.
  rewrite !map_app, concat_map, !flat_map_concat_map, !map_map, concat_map, map_map.
  do 2 f_equal.
Qed.

(** * Labels under a swap *)

Lemma relabel_iff (C : loc -> state -> Prop) :
  (forall l0 l1 x o, C x o -> C (ren l0 l1 x) (relabel_state l0 l1 o)) ->
  forall l0 l1 x o, C x (relabel_state l0 l1 o) <-> C (ren l0 l1 x) o.
Proof.
  intros HC l0 l1 x o; split; intro H.
  - rewrite <- (relabel_state_invol l0 l1 o); exact (HC l0 l1 _ _ H).
  - rewrite <- (ren_ren l0 l1 x); exact (HC l0 l1 _ _ H).
Qed.

Lemma scl_relabel l0 l1 x o : state_contains_loc x (relabel_state l0 l1 o) <-> state_contains_loc (ren l0 l1 x) o.
Proof.
  revert l0 l1 x o; apply relabel_iff.
  intros l0 l1 x o [? fp v ? Hf Hb]; refine (SCL _ _ _ _ (fp_applies_relabel l0 l1 _ _ _ Hf) _); destruct Hb; constructor.
Qed.

Lemma shr_bor_relabel l0 l1 x o : state_contains_shr_bor x (relabel_state l0 l1 o) <-> state_contains_shr_bor (ren l0 l1 x) o.
Proof.
  revert l0 l1 x o; apply relabel_iff.
  intros l0 l1 x o [? ? fp v Hf Hb]; refine (SCSB _ _ _ _ (fp_applies_relabel l0 l1 _ _ _ Hf) _); destruct Hb; constructor.
Qed.

Lemma mut_bor_relabel l0 l1 x o : state_contains_mut_bor x o -> state_contains_mut_bor (ren l0 l1 x) (relabel_state l0 l1 o).
Proof. intros [? ? fp v Hf Hb]; refine (SCMB _ _ _ _ (fp_applies_relabel l0 l1 _ _ _ Hf) _); destruct Hb; constructor. Qed.

Lemma shr_loan_relabel l0 l1 x o : state_contains_shr_loan x o -> state_contains_shr_loan (ren l0 l1 x) (relabel_state l0 l1 o).
Proof. intros [? ? fp v Hf Hb]; refine (SCSL _ _ _ _ (fp_applies_relabel l0 l1 _ _ _ Hf) _); destruct Hb; constructor. Qed.

Lemma mut_loan_relabel l0 l1 x o : state_contains_mut_loan x o -> state_contains_mut_loan (ren l0 l1 x) (relabel_state l0 l1 o).
Proof. intros [? ? fp v Hf Hb]; refine (SCML _ _ _ _ (fp_applies_relabel l0 l1 _ _ _ Hf) _); destruct Hb; constructor. Qed.


Lemma vcl_relabel_fwd l0 l1 y v : val_contains_loc y v -> val_contains_loc (ren l0 l1 y) (relabel_val l0 l1 v).
Proof.
  intros [y' dp v' sv Hdp Hbl]; econstructor; [apply dp_relabel; exact Hdp |].
  inversion Hbl; subst; simpl; constructor.
Qed.

Lemma vcl_relabel l0 l1 x v : val_contains_loc x (relabel_val l0 l1 v) <-> val_contains_loc (ren l0 l1 x) v.
Proof.
  split; intro H.
  - apply (vcl_relabel_fwd l0 l1) in H; rewrite relabel_val_invol in H; exact H.
  - apply (vcl_relabel_fwd l0 l1) in H; rewrite ren_ren in H; exact H.
Qed.

(*@ congr relabel *)
Lemma contains_relabel (l l' : loc)(o : state)(v : val) :
  state_contains v o -> state_contains (relabel_val l l' v) (relabel_state l l' o).
Proof. intros [fp Hfp]; exists fp; apply fp_applies_relabel; assumption. Qed.

Lemma relabel_no_bottoms (l l' : loc)(v : val) : no_bottoms v -> no_bottoms (relabel_val l l' v).
Proof. intros Hn (dp & t & Hd); apply Hn; destruct (dp_applies_relabel_inv _ _ _ _ _ Hd) as (sv & Hd' & E); destruct sv; try discriminate E; exists dp, t0; exact Hd'. Qed.

Lemma relabel_no_ignored (l l' : loc)(v : val) : no_ignored v -> no_ignored (relabel_val l l' v).
Proof. intros Hn (dp & t & Hd); apply Hn; destruct (dp_applies_relabel_inv _ _ _ _ _ Hd) as (sv & Hd' & E); destruct sv; try discriminate E; exists dp, t0; exact Hd'. Qed.

Lemma relabel_no_mut_loans (l l' : loc)(v : val) : no_mut_loans v -> no_mut_loans (relabel_val l l' v).
Proof. intros Hn (dp & m & t & Hd); apply Hn; destruct (dp_applies_relabel_inv _ _ _ _ _ Hd) as (sv & Hd' & E); destruct sv; try discriminate E; eexists _, _, _; exact Hd'. Qed.

Lemma relabel_no_loans (l l' : loc)(v : val) : no_loans v -> no_loans (relabel_val l l' v).
Proof.
  intros [Hm Hs]; split; [exact (relabel_no_mut_loans _ _ _ Hm) |].
  intros (dp & m & w & Hd); apply Hs; destruct (dp_applies_relabel_inv _ _ _ _ _ Hd) as (sv & Hd' & E); destruct sv; try discriminate E;
    eexists _, _, _; exact Hd'.
Qed.

Lemma relabel_no_borrows (l l' : loc)(v : val) : no_borrows v -> no_borrows (relabel_val l l' v).
Proof.
  intros [Hm Hs]; split; intros (dp & m & w & Hd); [apply Hm | apply Hs]; destruct (dp_applies_relabel_inv _ _ _ _ _ Hd) as (sv & Hd' & E);
    destruct sv; try discriminate E; eexists _, _, _; exact Hd'.
Qed.

Lemma relabel_no_locs (k k' : loc)(v : val) :
  val_has_no_locs v -> val_has_no_locs (relabel_val k k' v).
Proof. intros Hn x Hx; apply vcl_relabel in Hx; exact (Hn _ Hx). Qed.

(*@ congr relabel *)
Lemma strip_outer_loans_relabel (l l' : loc)(v : val) :
  relabel_val l l' (strip_outer_loans v) = strip_outer_loans (relabel_val l l' v).
Proof.
  induction v; simpl; try reflexivity; try (rewrite relabel_val_ty; reflexivity);
    try apply relabel_sym; congruence.
Qed.


(** * Writes *)


Lemma state_updates_relabel (l l' : loc)(o o' : state)(fp : full_path)(w : val) :
  state_updates fp o w o' ->
  state_updates fp (relabel_state l l' o) (relabel_val l l' w) (relabel_state l l' o').
Proof.
  intros Hu; apply state_updates_write in Hu as [[u [Hu Ht]] ->]; apply state_updates_write.
  rewrite state_write_relabel; split; [| reflexivity].
  exists (relabel_val l l' u); split; [exact (fp_applies_relabel _ _ _ _ _ Hu) | rewrite !relabel_val_ty; exact Ht].
Qed.

(*@ congr relabel *)
Lemma push_anon_relabel (l l' : loc)(o : state)(v : val) :
  relabel_state l l' (push_anon v o) = push_anon (relabel_val l l' v) (relabel_state l l' o).
Proof. unfold relabel_state, map_state, push_anon; simpl; reflexivity. Qed.

(*@ congr relabel *)
Lemma push_abs_relabel (k k' : loc)(a : region_abs)(o : state) :
  relabel_state k k' (push_abs a o)
  = push_abs (map (relabel_val k k') a) (relabel_state k k' o).
Proof. unfold relabel_state, map_state, push_abs; reflexivity. Qed.

(*@ congr relabel *)
Lemma give_back_relabel (k k' : loc)(fp : full_path)(w : val)(o : state)(v : val)(o' : state) :
  give_back fp w o v o' ->
  give_back fp (relabel_val k k' w) (relabel_state k k' o) (relabel_val k k' v) (relabel_state k k' o').
Proof.
  intro H; inversion H; subst.
  1: apply GiveBackInPlace; [assumption | apply fp_applies_relabel; assumption | apply state_updates_relabel; assumption].
  rewrite (relabel_val_no_locs k k' v) by assumption.
  unfold relabel_state, map_state; simpl; rewrite !map_app; simpl; rewrite !map_app.
  rewrite <- (length_map (map (relabel_val k k')) abs_hd), <- (length_map (relabel_val k k') a_hd).
  apply GiveBackAbs; assumption.
Qed.

(*@ congr relabel *)
Lemma replace_values_at_relabel (k k' : loc)(fps : list full_path)
  (vs vs' : list val)(o o' : state) :
  replace_values_at fps vs vs' o o' ->
  replace_values_at fps (map (relabel_val k k') vs) (map (relabel_val k k') vs')
    (relabel_state k k' o) (relabel_state k k' o').
Proof.
  induction 1; simpl; econstructor;
    eauto using fp_applies_relabel, state_updates_relabel.
Qed.

(*@ congr relabel *)
Lemma replace_values_relabel (k k' : loc)(vs vs' : list val)(o o' : state) :
  replace_values vs vs' o o' ->
  replace_values (map (relabel_val k k') vs) (map (relabel_val k k') vs')
    (relabel_state k k' o) (relabel_state k k' o').
Proof. intros [fps H]; exists fps; apply replace_values_at_relabel; assumption. Qed.


(** * Reorganisations and refinement *)

(*@ congr relabel *)
Lemma to_abs_relabel (k k' : loc)(v : val)(a : list region_abs) :
  SymbolicSemantics.to_abs v a ->
  SymbolicSemantics.to_abs (relabel_val k k' v) (map (map (relabel_val k k')) a).
Proof.
  induction 1.
  - (* ToAbsEmpty *)
    simpl; apply SymbolicSemantics.ToAbsEmpty;
      apply relabel_no_locs; assumption.
  - (* ToAbsSum *)
    destruct H as [->| ->]; simpl;
      eapply SymbolicSemantics.ToAbsSum;
      [ left; reflexivity | eassumption | right; reflexivity | eassumption ].
  - (* ToAbsMutLoan *) simpl; apply SymbolicSemantics.ToAbsMutLoan.
  - (* ToAbsSharedLoan *) simpl; apply SymbolicSemantics.ToAbsSharedLoan; apply relabel_no_locs; assumption.
  - (* ToAbsPair *)
    simpl; rewrite map_app; apply SymbolicSemantics.ToAbsPair; assumption.
  - (* ToAbsSharedBorrow *) simpl; apply SymbolicSemantics.ToAbsSharedBorrow.
  - (* ToAbsMutBorrow *)
    simpl; rewrite concat_map, <- (relabel_val_ty k k' v).
    apply SymbolicSemantics.ToAbsMutBorrow;
      [apply relabel_no_borrows | apply relabel_no_bottoms | ]; assumption.
Qed.

(*@ congr relabel *)
Lemma merge_abs_relabel (k k' : loc)(a0 a1 a : region_abs) :
  SymbolicSemantics.merge_abs a0 a1 a ->
  SymbolicSemantics.merge_abs (map (relabel_val k k') a0) (map (relabel_val k k') a1)
            (map (relabel_val k k') a).
Proof.
  induction 1.
  - (* MergeAbsUnion *) rewrite map_app; apply SymbolicSemantics.MergeAbsUnion.
  - (* MergeAbsMut *) simpl; apply SymbolicSemantics.MergeAbsMut; assumption.
  - (* MergeAbsShared *)
    simpl; eapply SymbolicSemantics.MergeAbsShared; [| eassumption].
    exact (in_map (relabel_val k k') _ _ H).
Qed.

(*@ congr relabel *)
Lemma end_abstraction_relabel (k k' : loc)(a res : region_abs) :
  SymbolicSemantics.end_abstraction a res ->
  SymbolicSemantics.end_abstraction (map (relabel_val k k') a) (map (relabel_val k k') res).
Proof.
  unfold SymbolicSemantics.end_abstraction; induction 1 as [| x y a res Hxy _ IH]; simpl; constructor; [| exact IH].
  destruct Hxy as [l t | l v Hnl]; simpl; [constructor |].
  rewrite (relabel_val_no_locs k k' v Hnl), (relabel_val_no_locs k k' (sym_of _) (sym_of_no_locs _)).
  constructor; exact Hnl.
Qed.

(*@ congr relabel *)
Lemma env_reorg_relabel (k k' : loc)(o0 o1 : state)(re : env_reorg o0 o1) :
  env_reorg (relabel_state k k' o0) (relabel_state k k' o1).
Proof.
  destruct re.

  1:{ (* ReorgEndShrLoan *)
      eapply ReorgEndShrLoan with (l := ren k k' l)(v := relabel_val k k' v).
      1:{ intro Hc; apply (proj1 (shr_bor_relabel k k' _ o)) in Hc; rewrite ren_ren in Hc; contradiction. }
      apply (give_back_relabel k k') in H0; exact H0. }

  1:{ (* ReorgEndShrBor *)
      eapply ReorgEndShrBor with (l := ren k k' l)(t := t).
      1: exact H.
      1: exact H0.
      1:{ apply (fp_applies_relabel k k') in H1; exact H1. }
      1:{ apply shr_loan_relabel; exact H2. }
      apply (state_updates_relabel k k') in H3; rewrite relabel_vbot in H3; exact H3. }

  1:{ (* ReorgEndMutBor *)
      eapply ReorgEndMutBor with (l := ren k k' l)(v := relabel_val k k' v)(t := t).
      1: exact H.
      1: exact H0.
      1:{ apply (fp_applies_relabel k k') in H1; exact H1. }
      1: exact (relabel_no_loans k k' v H2).
      1:{ apply (state_updates_relabel k k') in H3; rewrite relabel_vbot in H3; rewrite relabel_val_ty; exact H3. }
      1:{ apply (give_back_relabel k k') in H4; exact H4. }
      unfold val_ty in *; rewrite relabel_val_ty; exact H5. }

  (* ReorgEndAbstraction *)
  unfold relabel_state, map_state; simpl.
  repeat rewrite map_app; simpl.
  eapply ReorgEndAbstraction.
  apply end_abstraction_relabel; assumption.

Qed.

(* a renaming conjugates a transposition *)
Lemma relabel_val_conj (k k' l0 l1 : loc)(v : val) :
  relabel_val k k' (relabel_val l0 l1 v) = relabel_val (ren k k' l0) (ren k k' l1) (relabel_val k k' v).
Proof. induction v; simpl; f_equal; auto using ren_ren_conj. Qed.

Lemma relabel_state_conj (k k' l0 l1 : loc)(o : state) :
  relabel_state k k' (relabel_state l0 l1 o) = relabel_state (ren k k' l0) (ren k k' l1) (relabel_state k k' o).
Proof.
  unfold relabel_state, map_state; destruct o as [frs ans abss]; simpl; f_equal.
  - rewrite !map_map; apply map_ext; intros [a b c]; unfold map_frame; simpl.
    rewrite (relabel_val_conj k k' l0 l1 a), (relabel_val_conj k k' l0 l1 b), (relabel_val_conj k k' l0 l1 c); reflexivity.
  - rewrite !map_map; apply map_ext; intro; apply relabel_val_conj.
  - rewrite !map_map; apply map_ext; intro a; rewrite !map_map; apply map_ext; intro; apply relabel_val_conj.
Qed.

Lemma le1_relabel (k k' : loc)(o o' : state) :
  le1 o o' -> le1 (relabel_state k k' o) (relabel_state k k' o').
Proof.
  destruct 1.

  1:{ (* LeToAbs *)
      rewrite !relabel_state_mk; simpl; rewrite map_app.
      apply LeToAbs; apply to_abs_relabel; eassumption. }

  1:{ (* LeToSymbolic *)
      eapply LeToSymbolic with (v := relabel_val k k' v).
      1: apply fp_applies_relabel; eassumption.
      1:{ rewrite relabel_val_ty.
          replace (VSymbolic (ty_of v)) with (relabel_val k k' (VSymbolic (ty_of v))) by reflexivity.
          apply state_updates_relabel; eassumption. }
      1: apply relabel_no_locs; eassumption.
      1: apply relabel_no_bottoms; eassumption.
      1: apply relabel_no_ignored; eassumption.
      intros ta tb; rewrite relabel_val_ty; apply H4. }

  1:{ (* LeMoveValue *)
      subst; rewrite push_anon_relabel.
      eapply LeMoveValue with (v := relabel_val k k' v).
      1: apply fp_applies_relabel; eassumption.
      1:{ rewrite relabel_val_ty, <- (relabel_vbot k k' (ty_of v)); apply state_updates_relabel; eassumption. }
      1:{ unfold has_outer_loan; rewrite has_outer_loan_relabel; eassumption. }
      1: eassumption.
      intros ta tb; rewrite relabel_val_ty;
        match goal with H : forall _ _ : ty, _ <> _ |- _ => apply H end.
      reflexivity. }

  1:{ (* LeEmptyAbs *)
      unfold relabel_state, map_state; simpl.
      apply LeEmptyAbs. }

  1:{ (* LeMergeAbs *)
      rewrite !relabel_state_mk; cbn [map].
      apply LeMergeAbs; apply merge_abs_relabel; eassumption. }

  1:{ (* LeReborrowMutBorrow *)
      rewrite push_anon_relabel.
      change (relabel_val k k' (VMutBor l0 (VMutLoan l1 (ty_of v))))
        with (VMutBor (ren k k' l0) (VMutLoan (ren k k' l1) (ty_of v))).
      rewrite <- (relabel_val_ty k k' v).
      eapply LeReborrowMutBorrow with (v := relabel_val k k' v).
      1: rewrite scl_relabel, ren_ren; eassumption.
      1:{ change (VMutBor (ren k k' l0) (relabel_val k k' v))
            with (relabel_val k k' (VMutBor l0 v)).
          apply fp_applies_relabel; eassumption. }
      change (VMutBor (ren k k' l1) (relabel_val k k' v))
        with (relabel_val k k' (VMutBor l1 v)).
      apply state_updates_relabel; eassumption. }

  1:{ (* LeFreshSharedBorrow *)
      subst; rewrite push_anon_relabel.
      rewrite <- (relabel_val_ty k k' v).
      eapply LeFreshSharedBorrow with (l := ren k k' l)(v := relabel_val k k' v).
      1:{ change (VShrLoan (ren k k' l) (relabel_val k k' v))
            with (relabel_val k k' (VShrLoan l v)).
          apply contains_relabel; eassumption. }
      reflexivity. }

  1:{ (* LeEndSharedLoan *)
      eapply LeEndSharedLoan with (fp := fp)(l := ren k k' l)(v := relabel_val k k' v).
      1: eassumption.
      1:{ change (VShrLoan (ren k k' l) (relabel_val k k' v)) with (relabel_val k k' (VShrLoan l v)).
          apply give_back_relabel; eassumption. }
      rewrite scl_relabel, ren_ren; eassumption. }

  1:{ (* LeReborrowSharedBorrow *)
      rewrite push_abs_relabel; simpl.
      rewrite <- (relabel_val_ty k k' v), strip_outer_loans_relabel.
      eapply LeReborrowSharedBorrow with (n := n)(v := relabel_val k k' v).
      1: rewrite scl_relabel, ren_ren; eassumption.
      1: apply relabel_no_bottoms; eassumption.
      1: apply relabel_no_mut_loans; eassumption.
      1: apply relabel_no_borrows; eassumption.
      1:{ change (VShrLoan (ren k k' l0) (relabel_val k k' v))
            with (relabel_val k k' (VShrLoan l0 v)).
          apply contains_relabel; eassumption. }
      rewrite relabel_val_ty; eapply replace_values_relabel in H4; simpl in H4.
      rewrite !map_repeat in H4; exact H4. }

  1:{ (* LePermAbs *)
      rewrite !relabel_state_mk.
      apply LePermAbs; apply Permutation_map; assumption. }

  1:{ (* LePermInAbs *)
      rewrite !relabel_state_mk; simpl.
      apply LePermInAbs; apply Permutation_map; assumption. }

  1:{ (* LePermAnons *)
      rewrite !relabel_state_mk; apply LePermAnons; apply Permutation_map; assumption. }

  1:{ (* LeAnonValue *)
      rewrite push_anon_relabel, relabel_bot; apply LeAnonValue. }

  1:{ (* LeAbsDropCoveredBorrow *)
  rewrite !relabel_state_mk; simpl.
  apply LeAbsDropCoveredBorrow.
  inversion H as [l0 t0 v Hin Hc Hli].
  apply (CoversUnder _ _ _ (ren k k' l0) t0 (relabel_val k k' v)).
    1: change (VShrBor (ren k k' l0) t0) with (relabel_val k k' (VShrBor l0 t0)); apply in_map; exact Hin.
    1:{ change (VShrLoan (ren k k' l0) (relabel_val k k' v)) with (relabel_val k k' (VShrLoan l0 v)).
        pose proof (contains_relabel k k' _ _ Hc) as Hc'.
        rewrite relabel_state_mk in Hc'; simpl in Hc'; exact Hc'. }
    destruct Hli as [dp [u Hd]]; exists dp, (relabel_val k k' u); exact (dp_relabel k k' _ _ _ Hd). }

  (* LeRename *)
  rewrite relabel_state_conj; apply LeRename.
  - destruct H as [Hsl | [Hml Hmb]]; [left | right; split].
    + apply shr_loan_relabel; exact Hsl.
    + apply mut_loan_relabel; exact Hml.
    + apply mut_bor_relabel; exact Hmb.
  - rewrite scl_relabel, ren_ren; exact H0.
Qed.

Lemma le_sharp_relabel (k k' : loc)(o o' : state) :
  le_sharp o o' -> le_sharp (relabel_state k k' o) (relabel_state k k' o').
Proof.
  induction 1; [apply rt_step, le1_relabel; assumption | apply rt_refl | eapply rt_trans; eassumption].
Qed.

(** * Statements *)

(*@ congr relabel *)
Lemma place_address_aux_relabel (lo lo' : loc)(o : state)(pi : full_path)(v : val)
  (pc : projection)(k : mode)(pi' : full_path) :
  place_address_aux o pi v pc k pi' ->
  place_address_aux (relabel_state lo lo' o) pi (relabel_val lo lo' v) pc k pi'.
Proof.
  induction 1; simpl in *.
  1: apply PABase.
  1: apply PAProjSumLeft; assumption.
  1: apply PAProjSumRight; assumption.
  1: apply PAProjPairLeft; assumption.
  1: apply PAProjPairRight; assumption.
  1: apply PASharedLoan; assumption.
  1: eapply PADerefMutBor; eassumption.
  apply (PADerefSharedBor (relabel_state lo lo' o) pi pi' (relabel_val lo lo' v) t
           p (ren lo lo' l) pi'');
    [apply (fp_applies_relabel lo lo') in H; exact H | assumption].
Qed.

(*@ congr relabel *)
Lemma place_address_relabel (l l' : loc)(o : state)(p : place)(k : mode)(pi : full_path) :
  place_address o p k pi -> place_address (relabel_state l l' o) p k pi.
Proof.
  intros [bigv [Hget Haux]]; exists (relabel_val l l' bigv); split.
  1:{ rewrite state_get_relabel, Hget; reflexivity. }
  apply place_address_aux_relabel; assumption.
Qed.

(*@ congr relabel *)
Lemma read_at_relabel (l l' : loc)(o : state)(p : place)(k : mode)(pi : full_path)(v : val) :
  read_at o p k pi v -> read_at (relabel_state l l' o) p k pi (relabel_val l l' v).
Proof.
  intros [Hpa Hfp]; split;
    [apply place_address_relabel | apply fp_applies_relabel]; assumption.
Qed.


(*@ congr relabel *)
Lemma read_relabel (l l' : loc)(o : state)(p : place)(k : mode)(v : val) :
  read o p k v -> read (relabel_state l l' o) p k (relabel_val l l' v).
Proof. intros [pi H]; exists pi; apply read_at_relabel; exact H. Qed.


(*@ congr relabel *)
Lemma read_write_relabel (lo lo' : loc)(o o' : state)(p : place)(k : mode)(v w : val) :
  read_write o p k v w o' ->
  read_write (relabel_state lo lo' o) p k (relabel_val lo lo' v)
    (relabel_val lo lo' w) (relabel_state lo lo' o').
Proof.
  intros [pi [[Hpa Hfp] Hu]]; exists pi; split; [split|].
  1: apply place_address_relabel; assumption.
  1: apply fp_applies_relabel; assumption.
  apply state_updates_relabel; assumption.
Qed.

(*@ congr relabel *)
Lemma op_evals_relabel (k k' : loc)(o o' : state)(op : op)(v : val) :
  op_evals o op v o' ->
  op_evals (relabel_state k k' o) op (relabel_val k k' v) (relabel_state k k' o').
Proof.
  induction 1; simpl.
  1:{ eapply EMove.
      1:{ rewrite relabel_val_ty; apply (read_write_relabel k k') in H; simpl in H;
          rewrite relabel_bot in H; exact H. }
      1: apply relabel_no_bottoms; assumption.
      apply relabel_no_loans; assumption. }
  1: eapply EPair; eassumption.
  1: apply ESumLeft; assumption.
  1: apply ESumRight; assumption.
  apply EUnit.
Qed.

(*@ congr relabel *)
Lemma shr_borrow_at_relabel (k k' : loc)(pi : full_path)(v : val)(o : state)(l : loc)(o' : state) :
  shr_borrow_at pi v o l o' ->
  shr_borrow_at pi (relabel_val k k' v) (relabel_state k k' o) (ren k k' l) (relabel_state k k' o').
Proof.
  destruct 1 as [pi l0 v0 o | pi v l o o' Habs Hnl Hf Hup | pi v l o r i dp2 lk vk Habs Hnl Hf Hsplit Hlk].
  - apply ShrBorrowReuse.
  - apply ShrBorrowWrap;
      [exact Habs | intros l2 w E; apply (Hnl (ren k k' l2) (relabel_val k k' w)); rewrite <- (relabel_val_invol k k' v), E; reflexivity | rewrite scl_relabel, ren_ren; exact Hf |].
    apply (state_updates_relabel k k') in Hup; simpl in Hup; exact Hup.
  - rewrite push_abs_relabel; simpl;
      rewrite relabel_sym, <- (relabel_val_ty k k' v), <- (relabel_val_ty k k' vk).
    apply ShrBorrowAbs with (r := r)(i := i)(dp2 := dp2);
      [exact Habs | intros l2 w E; apply (Hnl (ren k k' l2) (relabel_val k k' w)); rewrite <- (relabel_val_invol k k' v), E; reflexivity | rewrite scl_relabel, ren_ren; exact Hf
      | exact Hsplit |].
    apply (fp_applies_relabel k k') in Hlk; exact Hlk.
Qed.

(*@ congr relabel *)
Lemma assign_val_evals_relabel (k k' : loc)(o o' : state)(p : place)(v : val) :
  assign_val_evals o p v o' ->
  assign_val_evals (relabel_state k k' o) p (relabel_val k k' v) (relabel_state k k' o').
Proof.
  intro H; inversion H; subst.
  rewrite push_anon_relabel.
  eapply AssignValEvals.
  1: apply read_write_relabel; eassumption.
  1: unfold has_outer_loan; rewrite has_outer_loan_relabel; assumption.
  reflexivity.
Qed.

Lemma assign_evals_relabel (l l' : loc)(o o' : state)(p : place)(r : rv) :
  assign_evals o p r o' ->
  assign_evals (relabel_state l l' o) p r (relabel_state l l' o').
Proof.
  intro Hev.
  inversion Hev; subst.
  match goal with H : rv_evals _ _ _ _ |- _ => rename H into Hrv end.
  match goal with H : assign_val_evals _ _ _ _ |- _ => rename H into Hav end.
  inversion Hrv; subst.

  1:{ (* EOp: no allocation, nothing to re-choose *)
      match goal with H : op_evals _ _ _ _ |- _ => rename H into Hop end.
      econstructor; [apply EOp; apply op_evals_relabel; eassumption|].
      pose proof (assign_val_evals_relabel l l' _ _ _ _ Hav) as Hx; simpl in Hx; exact Hx. }

  1:{ (* EMutBorrow *)
      match goal with H : read_write _ _ _ _ _ _ |- _ => rename H into Hrw end.
      econstructor.
      1:{ simpl; eapply EMutBorrow.
          1:{ rewrite relabel_val_ty; apply (read_write_relabel l l') in Hrw; simpl in Hrw; exact Hrw. }
          1:{ pose proof (relabel_no_bottoms l l' _ H0) as Hb; simpl in Hb; exact Hb. }
          1:{ pose proof (relabel_no_loans l l' _ H1) as Hb; simpl in Hb; exact Hb. }
          rewrite scl_relabel, ren_ren; assumption. }
      pose proof (assign_val_evals_relabel l l' _ _ _ _ Hav) as Hx; simpl in Hx; exact Hx. }

  (* EShrBorrow: the allocated location is renamed along with everything else *)
  rewrite <- (relabel_val_ty l l' v0) in Hav.
  econstructor.
  1:{ eapply EShrBorrow with (l := ren l l' l0) (v := relabel_val l l' v0).
      1: apply (read_at_relabel l l'); eassumption.
      1: apply relabel_no_bottoms; eassumption.
      1: apply relabel_no_mut_loans; eassumption.
      apply shr_borrow_at_relabel; eassumption. }
  pose proof (assign_val_evals_relabel l l' _ _ _ _ Hav) as Hx; simpl in Hx; exact Hx.
Qed.

(*@ congr relabel *)
Lemma pop_frame_relabel (k k' : loc)(o o_end : state)(v : val) :
  pop_frame o v o_end ->
  pop_frame (relabel_state k k' o) (relabel_val k k' v) (relabel_state k k' o_end).
Proof.
  intro H; destruct H as [o fr v vi vl Hfr Hli Hii Hb Hl].
  refine (PopFrame (relabel_state k k' o) (map (map_frame (relabel_val k k')) fr) _
            (relabel_val k k' vi) (relabel_val k k' vl) _ _ _ _ _).
  1:{ unfold relabel_state, map_state; simpl; rewrite Hfr; reflexivity. }
  1,2: unfold has_outer_loan; rewrite has_outer_loan_relabel; assumption.
  1: apply relabel_no_bottoms; assumption.
  apply relabel_no_loans; assumption.
Qed.

(*@ congr relabel *)
Lemma exit_fn_relabel (k k' : loc)(pth : place)(r fr : stmt_res) :
  exit_fn pth r fr ->
  exit_fn pth (relabel_res k k' r) (relabel_res k k' fr).
Proof.
  intro H; inversion H; subst; simpl.
  1: econstructor.
  1: econstructor.
  eapply ExitRet with (v := relabel_val k k' v)(o' := relabel_state k k' o').
  1: apply pop_frame_relabel; assumption.
  apply assign_val_evals_relabel; assumption.
Qed.


(*@ congr relabel *)
Lemma unit_states_relabel (l l' : loc)(R : list stmt_res) :
  unit_states (map (relabel_res l l') R) = map (relabel_state l l') (unit_states R).
Proof.
  induction R as [|r R IH]; simpl; [reflexivity|].
  destruct r as [|tg o]; [|destruct tg]; simpl; rewrite IH; reflexivity.
Qed.

(*@ congr relabel *)
Lemma non_unit_relabel (l l' : loc)(R : list stmt_res) :
  non_unit (map (relabel_res l l') R) = map (relabel_res l l') (non_unit R).
Proof.
  induction R as [|r R IH]; simpl; [reflexivity|].
  destruct r as [|tg o]; [|destruct tg]; simpl; rewrite IH; reflexivity.
Qed.


Lemma stmt_evals_relabel (l l' : loc)(p : program)(o : state)(s : stmt)(n : nat)(R : list stmt_res) :
  stmt_evals p o s n R -> stmt_evals p (relabel_state l l' o) s n (map (relabel_res l l') R).
Proof.
intro evals.
eapply (stmt_evals_easy_induction
  (fun o s n R =>
     stmt_evals p (relabel_state l l' o) s n (map (relabel_res l l') R))
).
12: eassumption.
all: clear - l l'; intros.
11:{ cbn; apply ENil. }

1:{ (* f  StepZero *) econstructor. }

1:{ (* f0 Return *) econstructor. }

1:{ (* f1 Panic *) econstructor. }

1:{ (* f2 Reorg *) eapply EReorg; [apply env_reorg_relabel; eassumption | eassumption]. }

2:{ (* f4 Assign *) econstructor; apply assign_evals_relabel; assumption. }

2:{ (* f8 MatchSymbolic *)
  rewrite map_app.
  pose proof (read_at_relabel l l' o p0 MImm pi v H) as rat.
  pose proof (state_updates_relabel l l' o o0 pi' (VLeft (sym_of t0) t1) H1) as su0.
  pose proof (state_updates_relabel l l' o o1 pi' (VRight t0 (sym_of t1)) H2) as su1.
  change (relabel_val l l' (VLeft (sym_of t0) t1)) with (VLeft (relabel_val l l' (sym_of t0)) t1) in su0.
  change (relabel_val l l' (VRight t0 (sym_of t1))) with (VRight t0 (relabel_val l l' (sym_of t1))) in su1.
  rewrite relabel_sym in su0, su1.
  destruct H0 as [[Hv Hpi]|[Hv Hpi]]; subst; simpl in *.
  1:{ eapply EMatchSymbolic with (v := VSymbolic (TSum t0 t1))(l := 0)(pi := pi)(pi' := pi);
        [exact rat | left; split; reflexivity
         | eassumption | eassumption | eassumption | eassumption]. }
  eapply EMatchSymbolic with (v := VShrLoan (ren l l' l0) (VSymbolic (TSum t0 t1)))
                             (l := ren l l' l0)(pi := pi)
                             (pi' := push_backf PiUnloan pi);
    [exact rat | right; split; reflexivity
     | eassumption | eassumption | eassumption | eassumption].
}

2:{ (* f9 MatchLeft *)
  pose proof (read_relabel l l' o p0 MImm v r) as Hr; destruct o0 as [-> | ->].
  - exact (EMatchLeft _ _ _ 0 _ _ _ _ _ _ _ Hr (or_introl eq_refl) H).
  - exact (EMatchLeft _ _ _ (ren l l' l0) _ _ _ _ _ _ _ Hr (or_intror eq_refl) H). }

2:{ (* f10 MatchRight *)
  pose proof (read_relabel l l' o p0 MImm v r) as Hr; destruct o0 as [-> | ->].
  - exact (EMatchRight _ _ 0 _ _ _ _ _ _ _ _ Hr (or_introl eq_refl) H).
  - exact (EMatchRight _ _ (ren l l' l0) _ _ _ _ _ _ _ _ Hr (or_intror eq_refl) H). }

1:{ 
  rewrite map_app, concat_map, <- non_unit_relabel.
  eapply ESeq with (s0_res := map (relabel_res l l') s0_res); [exact H|].
  rewrite unit_states_relabel.
  clear - H0; induction H0; simpl; constructor; assumption.
}

1:{ (* f11 Call *)
  eapply ECall with (opv := relabel_val l l' opv)(o1 := relabel_state l l' om)
                    (body_res := map (relabel_res l l') body_res).
  1: eassumption.
  1: apply op_evals_relabel; assumption.
  1: unfold val_ty; rewrite relabel_val_ty; assumption.
  1:{ unfold o_begin in H; unfold relabel_state, map_state in H; simpl in H.
      unfold map_frame in H; simpl in H; rewrite !relabel_bot in H; exact H. }
  clear - e; induction e; constructor; [apply exit_fn_relabel; assumption | assumption].
}
Qed.
