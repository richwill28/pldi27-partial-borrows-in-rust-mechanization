(*! Reorganisation is kept by refinement: every reorganisation run of the
    right side of [le_sharp] is answered by one of the left, up to
    refinement.  One lemma per refinement rule answers a whole right run,
    composed over the refinement chain. *)

From Stdlib Require Import List Relations.Relation_Operators Permutation.
Require Import Mechanization.semantics.vanilla.combined.PlusSemantics.
Require Import Mechanization.semantics.vanilla.combined.data.State Mechanization.semantics.vanilla.combined.PlusSemantics.
Require Import Mechanization.semantics.vanilla.symbolic.data.Values.
Require Import Mechanization.syntax.vanilla.Syntax Mechanization.semantics.common.operations.CommonOperations Mechanization.semantics.vanilla.common.operations.VanillaOperations.
Require Import Mechanization.semantics.common.data.Base Mechanization.proofs.common.lib Mechanization.proofs.common.operations.CommonOperations.
Require Import Mechanization.proofs.vanilla.spec.StateWF.
Require Import Mechanization.proofs.vanilla.invariants.StateWFPreservation.
Require Import Mechanization.proofs.vanilla.combined.PlusSemantics.
Require Import Mechanization.proofs.vanilla.combined.Relabel.
Require Import Mechanization.proofs.vanilla.symbolic.operations.ValueOperations.
Require Import Mechanization.proofs.vanilla.invariants.Endpoints.
Require Import Mechanization.proofs.vanilla.invariants.BorrowLoans.
Require Import Mechanization.proofs.vanilla.simulation.reorg.ReorgReorder.
Require Import Mechanization.proofs.vanilla.simulation.reorg.ReorgSymbolize.
Require Import Mechanization.proofs.vanilla.simulation.reorg.ReorgMove.
Require Import Mechanization.proofs.vanilla.simulation.reorg.ReorgReborrowMut.
Require Import Mechanization.proofs.vanilla.simulation.reorg.ReorgReborrowShared.
Require Import Mechanization.proofs.vanilla.simulation.reorg.ReorgToAbs.
Require Import Mechanization.proofs.vanilla.simulation.reorg.ReorgMerge.
Require Import Mechanization.proofs.vanilla.simulation.reorg.ReorgCovered.
Import ListNotations.

(** * One lemma per refinement rule *)

Lemma end_shared_loan_reorg o o' fp l v :
  give_back fp (VShrLoan l v) o v o' -> ~ state_contains_loc l o' -> env_reorg o o'.
Proof.
  intros Hg Hn; apply (ReorgEndShrLoan l v fp o o'); [| exact Hg].
  intro Hb; inversion Hb as [? ? fp' sv Hf' He]; subst; inversion He as [? t]; subst.
  pose proof (at_state_eps _ _ _ (EBorrow TShr l t) Hf' eq_refl) as Hin.
  pose proof (give_back_eps _ _ _ _ _ Hg) as Hp; simpl in Hp.
  assert (Hin' : In (EBorrow TShr l t) (state_eps o')) by cnt_solve (EBorrow TShr l t) l t.
  destruct (state_eps_at _ _ Hin') as (fp'' & sv' & Hf'' & Ha); exact (Hn (SCL _ _ _ _ Hf'' (ep_at_loc _ _ Ha))).
Qed.

Lemma end_shared_loan_answers o o' fp l v :
  give_back fp (VShrLoan l v) o v o' -> ~ state_contains_loc l o' -> answers o o'.
Proof.
  intros Hgb Hnc out Hr; exists out; split; [exact (rt_trans _ _ _ _ _ (rt_step _ _ _ _ (end_shared_loan_reorg _ _ _ _ _ Hgb Hnc)) Hr) |].
  apply rt_refl.
Qed.

Lemma perm_abs_answers frame anons' abs1 abs2 :
  Permutation abs1 abs2 ->
  answers {| frames := frame; anons := anons'; abs := abs1 |} {| frames := frame; anons := anons'; abs := abs2 |}.
Proof. intros Hp out; apply padded_runs; eexists; split; [apply pad_refl | apply reorder_abs; exact Hp]. Qed.

Lemma perm_in_abs_answers frame anons' a a' abs_tl :
  Permutation a a' ->
  answers {| frames := frame; anons := anons'; abs := a :: abs_tl |} {| frames := frame; anons := anons'; abs := a' :: abs_tl |}.
Proof. intros Hp out; apply padded_runs; eexists; split; [apply pad_refl | apply reorder_in_abs; exact Hp]. Qed.

Lemma perm_anons_answers frame anons1 anons2 abs' :
  Permutation anons1 anons2 ->
  answers {| frames := frame; anons := anons1; abs := abs' |} {| frames := frame; anons := anons2; abs := abs' |}.
Proof. intros Hp out; apply padded_runs; eexists; split; [apply pad_refl | apply reorder_anons; exact Hp]. Qed.

Lemma empty_abs_answers frame anons' abs' :
  answers {| frames := frame; anons := anons'; abs := abs' |} {| frames := frame; anons := anons'; abs := [] :: abs' |}.
Proof.
  intro out; apply padded_runs; exists {| frames := frame; anons := anons'; abs := abs' ++ [[]] |}; split.
  - exists []; split; [repeat split; [constructor | symmetry; apply app_nil_r | exists [[]]; split; [repeat constructor | reflexivity]] | intros l t []].
  - apply reorder_abs, Permutation_sym, Permutation_cons_append.
Qed.

Lemma push_inert_answers v o : inert v -> answers o (push_anon v o).
Proof.
  intros Hi out; apply padded_runs; destruct o as [fr an ab]; exists {| frames := fr; anons := an ++ [v]; abs := ab |}; split.
  - exists [v]; split; [repeat split; [constructor; [left; exact Hi | constructor] | exists []; split; [constructor | symmetry; apply app_nil_r]] |].
    intros l t [E | []]; subst v; exact (False_ind _ (shr_ref_not_inert _ _ Hi)).
  - apply reorder_anons, Permutation_sym, Permutation_cons_append.
Qed.

Lemma anon_value_answers t o : answers o (push_anon (bot_of t) o).
Proof. apply push_inert_answers; exists t; reflexivity. Qed.

Lemma fresh_shared_borrow_answers o l v :
  state_contains (VShrLoan l v) o -> answers o (push_anon (VShrBor l (ty_of v)) o).
Proof.
  intros Hc out; apply padded_runs; destruct o as [fr an ab].
  exists {| frames := fr; anons := an ++ [shr_ref l (ty_of v)]; abs := ab |}; split.
  - exists [shr_ref l (ty_of v)]; split; [repeat split; [constructor; [right; eauto | constructor] | exists []; split; [constructor | symmetry; apply app_nil_r]] |].
    intros l' t [E | []]; unfold shr_ref in E; injection E as E1 E2; subst l' t.
    exact (contains_loan_eps _ _ _ (contains_more_anons _ _ _ _ [shr_ref l (ty_of v)] Hc)).
  - apply reorder_anons, Permutation_sym, Permutation_cons_append.
Qed.

(** [m] is absent, or present with what [LeRename] asks of it. *)
Definition renamable (m : loc) (es : list endpoint) : Prop :=
  fresh_in m es \/ (exists t, In (ELoan TShr m t) es) \/ ((exists t, In (ELoan TMut m t) es) /\ exists t, In (EBorrow TMut m t) es).

Lemma renamable_drop m es es' X :
  own es -> renamable m es -> Permutation (es' ++ X) es ->
  (X = [] \/ (exists l t, X = [ELoan TShr l t] /\ forall t', ~ In (EBorrow TShr l t') es) \/ (exists l t, X = [EBorrow TShr l t]) \/
   exists l t, X = [ELoan TMut l t; EBorrow TMut l t]) ->
  renamable m es'.
Proof.
  intros Ho Hr Hp HX.
  assert (Hsub : forall e, In e es' -> In e es) by (intros e He; exact (Permutation_in _ Hp (in_or_app _ _ _ (or_introl He)))).
  assert (Hgone : forall e, In e es -> ~ In e es' -> In e X).
  { intros e He Hn; apply (Permutation_in _ (Permutation_sym Hp)), in_app_or in He as [He | He]; [contradiction | exact He]. }
  assert (Hlabs : forall k k' l t t', In (ELoan k l t) es' -> In (ELoan k' l t') X -> False).
  { intros k k' l t t' He He'.
    pose proof (own_loans _ (own_perm _ _ (Permutation_sym Hp) Ho)) as Hn; unfold loan_labs in Hn; rewrite flat_map_app in Hn.
    apply (NoDup_app_disjoint _ _ Hn l); apply in_flat_map; [exists (ELoan k l t) | exists (ELoan k' l t')];
      (split; [assumption | simpl; left; reflexivity]). }
  destruct Hr as [Hf | [(ts & Hs) | [(tl & Hl) (tb & He)]]].
  - left; intros e Hin; exact (Hf e (Hsub e Hin)).
  - destruct (in_dec ep_eq_dec (ELoan TShr m ts) es') as [Hin | Hn]; [right; left; exists ts; exact Hin |].
    pose proof (Hgone _ Hs Hn) as HinX.
    destruct HX as [-> | [(l & t & -> & Hne) | [(l & t & ->) | (l & t & ->)]]]; simpl in HinX;
      [contradiction | destruct HinX as [E | []]; injection E as -> -> | destruct HinX as [E | []]; discriminate E
      | destruct HinX as [E | [E | []]]; discriminate E].
    left; intros e Hin E.
    pose proof (own_kinds _ Ho e _ (Hsub _ Hin) Hs E) as Ek; simpl in Ek.
    destruct e as [k l' t' | k l' t']; simpl in E, Ek; subst; [eapply Hlabs; [exact Hin | left; reflexivity] | exact (Hne _ (Hsub _ Hin))].
  - destruct (in_dec ep_eq_dec (ELoan TMut m tl) es') as [Hl' | Hl']; [destruct (in_dec ep_eq_dec (EBorrow TMut m tb) es') as [He' | He'] |].
    + right; right; split; [exists tl | exists tb]; assumption.
    + pose proof (Hgone _ He He') as HinX.
      destruct HX as [-> | [(l & t & -> & _) | [(l & t & ->) | (l & t & ->)]]]; simpl in HinX;
        [contradiction | destruct HinX as [E | []]; discriminate E | destruct HinX as [E | []]; discriminate E
        | destruct HinX as [E | [E | []]]; [discriminate E | injection E as -> ->]].
      exfalso; eapply Hlabs; [exact Hl' | left; reflexivity].
    + pose proof (Hgone _ Hl Hl') as HinX.
      destruct HX as [-> | [(l & t & -> & _) | [(l & t & ->) | (l & t & ->)]]]; simpl in HinX;
        [contradiction | destruct HinX as [E | []]; discriminate E | destruct HinX as [E | []]; discriminate E
        | destruct HinX as [E | [E | []]]; [injection E as -> -> | discriminate E]].
      left; intros e Hin E.
      pose proof (own_kinds _ Ho e _ (Hsub _ Hin) Hl E) as Ek; simpl in Ek.
      destruct e as [k l' t' | k l' t']; simpl in E, Ek; subst; [eapply Hlabs; [exact Hin | left; reflexivity] |].
      pose proof (own_muts _ (own_perm _ _ (Permutation_sym Hp) Ho)) as Hn; unfold mut_labs in Hn; rewrite flat_map_app in Hn.
      apply (NoDup_app_disjoint _ _ Hn m); apply in_flat_map; [exists (EBorrow TMut m t') | exists (EBorrow TMut m tl)];
        (split; [| simpl; left; reflexivity]); [exact Hin | right; left; reflexivity].
Qed.

Lemma runs_relabel l0 l1 x y : runs x y -> runs (relabel_state l0 l1 x) (relabel_state l0 l1 y).
Proof.
  induction 1 as [x y H | x | x m y _ IH1 _ IH2];
    [apply rt_step, env_reorg_relabel, H | apply rt_refl | exact (rt_trans _ _ _ _ _ IH1 IH2)].
Qed.

Lemma fresh_absent l o : fresh_in l (state_eps o) -> ~ state_contains_loc l o.
Proof. intros Hf Hc; apply scl_eps, in_map_iff in Hc as (e & E & He); exact (Hf e He E). Qed.

Lemma rename_answers l0 l1 o :
  state_wf o ->
  state_contains_shr_loan l0 o \/ (state_contains_mut_loan l0 o /\ state_contains_mut_bor l0 o) ->
  ~ state_contains_loc l1 o -> answers o (relabel_state l0 l1 o).
Proof.
  intros Hw Hpre Hf out Hr.
  exists (relabel_state l0 l1 out); split; [rewrite <- (relabel_state_invol l0 l1 o) at 1; apply runs_relabel; exact Hr |].
  assert (I : forall x y, runs x y -> own (state_eps x) -> fresh_in l0 (state_eps x) -> renamable l1 (state_eps x) ->
                own (state_eps y) /\ fresh_in l0 (state_eps y) /\ renamable l1 (state_eps y)).
  { induction 1 as [x y H | x | x m y _ IH1 _ IH2]; intros Ho Hf0 Hrn; [| auto |].
    - destruct (reorg_eps_cases _ _ H) as (X & Hp & HX); split; [exact (own_drop _ _ _ Hp Ho) |].
      split; [intros e He; apply Hf0; exact (Permutation_in _ Hp (in_or_app _ _ _ (or_introl He))) | exact (renamable_drop _ _ _ _ Ho Hrn Hp HX)].
    - destruct (IH1 Ho Hf0 Hrn) as (A & B & C); exact (IH2 A B C). }
  destruct (I _ _ Hr) as (_ & Hf0' & Hrn'); rewrite ?relabel_state_eps.
  - apply own_relabel, own_of_wf, Hw.
  - intros e He; apply in_map_iff in He as (e' & <- & He'); pose proof (state_eps_fresh _ _ Hf e' He') as Hn.
    intro E; apply Hn; destruct e'; simpl in E |- *; exact (ren_to_source _ _ _ E).
  - destruct Hpre as [Hs | [Hm Hb]]; [right; left | right; right; split].
    + apply eps_shr_loan in Hs as (t & Ht); exists t; apply in_map_iff; exists (ELoan TShr l0 t); split; [simpl; rewrite ren_source; reflexivity | exact Ht].
    + apply eps_mut_loan in Hm as (t & Ht); exists t; apply in_map_iff; exists (ELoan TMut l0 t); split; [simpl; rewrite ren_source; reflexivity | exact Ht].
    + apply eps_mut_bor in Hb as (t & Ht); exists t; apply in_map_iff; exists (EBorrow TMut l0 t); split; [simpl; rewrite ren_source; reflexivity | exact Ht].
  - destruct Hrn' as [Hfr | Hprem].
    + rewrite relabel_state_absent by (apply fresh_absent; assumption); apply rt_refl.
    + apply rt_step; rewrite <- (relabel_state_invol l0 l1 out) at 2; apply LeRename.
      * destruct Hprem as [(t & Hs) | [(t & Hm) (t' & Hb)]]; [left | right; split].
        -- apply eps_shr_loan; exists t; rewrite relabel_state_eps; apply in_map_iff; exists (ELoan TShr l1 t); split; [simpl; rewrite ren_target; reflexivity | exact Hs].
        -- apply eps_mut_loan; exists t; rewrite relabel_state_eps; apply in_map_iff; exists (ELoan TMut l1 t); split; [simpl; rewrite ren_target; reflexivity | exact Hm].
        -- apply eps_mut_bor; exists t'; rewrite relabel_state_eps; apply in_map_iff; exists (EBorrow TMut l1 t'); split; [simpl; rewrite ren_target; reflexivity | exact Hb].
      * apply fresh_absent; rewrite relabel_state_eps; intros e He E; apply in_map_iff in He as (e' & <- & He').
        apply (Hf0' e' He'); destruct e'; simpl in E |- *; exact (ren_to_target _ _ _ E).
Qed.

(** * Composition *)

Lemma le1_answers s t : state_wf s -> le1 s t -> answers s t.
Proof.
  intros Hw H; destruct H as [frame v anons' abs' a Hta | fp v ov os Hfp Hup Hnl Hnb Hni Hnp | fp ov ob v o' Hfp Hup Hol Hin Hnp Eo
                | frame anons' abs' | frame anons' abs_tl a0 a1 a Hm | l0 l1 fp v ob0 ob1 Hf Hb Hup | o l v o' Hc Eo
                | o o' fp l v Hin Hgb Hnc | n l0 l1 v o o' Hf Hnb Hnm Hnbor Hc Hrep | frame anons' abs1 abs2 Hp
                | frame anons' a a' abs_tl Hp | frame anons1 anons2 abs' Hp | t o | frame anons' abs_tl a l t Hcov | l0 l1 o Hpre Hf].
  (* LeToAbs *)
  - exact (to_abs_answers _ _ _ _ _ Hw Hta).
  (* LeToSymbolic *)
  - exact (symbolize_answers _ _ _ _ Hfp Hup Hnl Hnb Hni Hnp).
  (* LeMoveValue *)
  - subst o'; exact (move_answers _ _ _ _ Hfp Hup Hol Hin Hnp).
  (* LeEmptyAbs *)
  - exact (empty_abs_answers _ _ _).
  (* LeMergeAbs *)
  - exact (merge_answers _ _ _ _ _ _ Hw Hm).
  (* LeReborrowMutBorrow *)
  - exact (reborrow_mut_answers _ _ _ _ _ _ Hw Hf Hb Hup).
  (* LeFreshSharedBorrow *)
  - subst o'; exact (fresh_shared_borrow_answers _ _ _ Hc).
  (* LeEndSharedLoan *)
  - exact (end_shared_loan_answers _ _ _ _ _ Hgb Hnc).
  (* LeReborrowSharedBorrow *)
  - exact (reborrow_shared_answers _ _ _ _ _ _ Hw Hf Hnb Hnm Hnbor Hc Hrep).
  (* LePermAbs *)
  - exact (perm_abs_answers _ _ _ _ Hp).
  (* LePermInAbs *)
  - exact (perm_in_abs_answers _ _ _ _ _ Hp).
  (* LePermAnons *)
  - exact (perm_anons_answers _ _ _ _ Hp).
  (* LeAnonValue *)
  - exact (anon_value_answers t o).
  (* LeAbsDropCoveredBorrow *)
  - exact (covered_drop_answers _ _ _ _ _ _ Hw Hcov).
  (* LeRename *)
  - exact (rename_answers _ _ _ Hw Hpre Hf).
Qed.

Theorem le_sharp_answers s t : state_wf s -> le_sharp s t -> answers s t.
Proof.
  intros Hw Hle; revert Hw; induction Hle as [s t H | s | s m t H1 IH1 H2 IH2]; intro Hw.
  - exact (le1_answers _ _ Hw H).
  - apply answers_refl.
  - exact (answers_trans _ _ _ (IH1 Hw) (IH2 (le_sharp_state_wf _ _ H1 Hw))).
Qed.
