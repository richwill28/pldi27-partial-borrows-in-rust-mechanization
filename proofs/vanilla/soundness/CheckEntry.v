(*! The entry state of a callee's check, in LLBC+, is [state_wf]: the
    external abstraction and the argument's output projection use distinct
    labels, and every shared loan of the state holds a symbolic tree. *)

From Stdlib Require Import List Permutation.
Require Import Mechanization.semantics.vanilla.combined.data.State Mechanization.semantics.vanilla.combined.PlusSemantics.
Require Import Mechanization.semantics.vanilla.symbolic.data.Values.
Require Import Mechanization.semantics.common.data.Base Mechanization.semantics.common.operations.CommonOperations.
Require Import Mechanization.syntax.vanilla.Syntax Mechanization.semantics.common.operations.CommonOperations Mechanization.semantics.vanilla.common.operations.VanillaOperations.
Require Import Mechanization.proofs.vanilla.spec.StateWF.
Require Import Mechanization.proofs.vanilla.spec.Translation.
Require Import Mechanization.proofs.vanilla.symbolic.operations.ValueOperations.
Require Import Mechanization.proofs.vanilla.invariants.Endpoints.
Require Import Mechanization.proofs.vanilla.invariants.VanillaWF.
Require Mechanization.proofs.vanilla.syntax.Syntax Mechanization.semantics.common.operations.CommonOperations Mechanization.semantics.vanilla.common.operations.VanillaOperations.
Require Mechanization.proofs.vanilla.spec.SymbolicStateContents.
Require Mechanization.semantics.vanilla.symbolic.data.State.
Require Mechanization.semantics.vanilla.symbolic.SymbolicSemantics.
Module SymState := Mechanization.semantics.vanilla.symbolic.data.State.
Module SS := Mechanization.semantics.vanilla.symbolic.SymbolicSemantics.
Import ListNotations.

(** * Values without pair-typed symbolic leaves *)

(*@ struct *)
Lemma sym_of_no_sym_pair (t : ty) : no_sym_pair (sym_of t).
Proof.
  intros [dq [ta [tb Hd]]]; destruct (sym_of_sub _ _ _ Hd) as [t' E].
  destruct t'; simpl in E; try discriminate E; injection E as E; discriminate E.
Qed.

Lemma no_sym_pair_leaf (v : val) :
  match v with
  | VUnit | VBot _ | VMutLoan _ _ | VShrBor _ _ | VIgnored _ => True
  | VSymbolic t => forall ta tb, t <> TPair ta tb
  | _ => False
  end -> no_sym_pair v.
Proof.
  intros Hv [dq [ta [tb Hd]]]; destruct v; simpl in Hv; try contradiction; inversion Hd; subst; exact (Hv _ _ eq_refl).
Qed.

Lemma no_sym_pair_pair (a b : val) : no_sym_pair a -> no_sym_pair b -> no_sym_pair (VPair a b).
Proof. intros Ha Hb [dq [ta [tb Hd]]]; inversion Hd; subst; [apply Ha | apply Hb]; eexists _, _, _; eassumption. Qed.

Lemma no_sym_pair_shrloan (l : loc)(a : val) : no_sym_pair a -> no_sym_pair (VShrLoan l a).
Proof. intros Ha [dq [ta [tb Hd]]]; inversion Hd; subst; apply Ha; eexists _, _, _; eassumption. Qed.

Lemma no_sym_pair_mutbor (l : loc)(a : val) : no_sym_pair a -> no_sym_pair (VMutBor l a).
Proof. intros Ha [dq [ta [tb Hd]]]; inversion Hd; subst; apply Ha; eexists _, _, _; eassumption. Qed.

Lemma bot_of_no_sym_pair (t : ty) : no_sym_pair (bot_of t).
Proof. intros [dq [ta [tb Hd]]]; destruct (bot_of_sub _ _ _ Hd) as [t' E]; destruct t'; discriminate E. Qed.

Lemma own_app es es' :
  own es -> own es' -> (forall e e', In e es -> In e' es' -> ep_label e <> ep_label e') -> own (es ++ es').
Proof.
  intros [Hl Hk Hm] [Hl' Hk' Hm'] Hd; constructor.
  - unfold loan_labs in *; rewrite flat_map_app; apply NoDup_app; [exact Hl | exact Hl' |].
    intros l H H'.
    destruct (loan_labs_in _ _ H) as (e & He & E & _); destruct (loan_labs_in _ _ H') as (e' & He' & E' & _).
    exact (Hd _ _ He He' (eq_trans E (eq_sym E'))).
  - intros e e' He He' E; apply in_app_or in He as [He | He]; apply in_app_or in He' as [He' | He'].
    + exact (Hk _ _ He He' E).
    + exfalso; exact (Hd _ _ He He' E).
    + exfalso; exact (Hd _ _ He' He (eq_sym E)).
    + exact (Hk' _ _ He He' E).
  - unfold mut_labs in *; rewrite flat_map_app; apply NoDup_app; [exact Hm | exact Hm' |].
    intros l H H'.
    destruct (mut_labs_in _ _ H) as [t Ht]; destruct (mut_labs_in _ _ H') as [t' Ht'].
    exact (Hd _ _ Ht Ht' eq_refl).
Qed.

Lemma abs_ep_location a e : In e (flat_map val_eps a) -> SS.abs_contains_loc (ep_label e) a.
Proof.
  intro H; apply in_flat_map in H as [v [Hv He]].
  destruct (eps_at _ _ He) as (dp & sv & Hd & Ha).
  exists v; split; [exact Hv | exact (VCL _ _ _ _ Hd (ep_at_loc _ _ Ha))].
Qed.

Lemma out_ep_location v a e : In e (val_eps v ++ flat_map val_eps a) -> val_contains_loc (ep_label e) v \/ SS.abs_contains_loc (ep_label e) a.
Proof.
  intro H; apply in_app_or in H as [H | H]; [left | right; exact (abs_ep_location _ _ H)].
  destruct (eps_at _ _ H) as (dp & sv & Hd & Ha); exact (VCL _ _ _ _ Hd (ep_at_loc _ _ Ha)).
Qed.

Lemma init_extern_own t a : SS.init_extern t a -> own (flat_map val_eps a).
Proof.
  induction 1 as [t _ | t0 a0 t1 a1 _ _ IH0 _ IH1 Hd | l t _ | l t _].
  - exact own_nil.
  - rewrite flat_map_app; apply own_app; [exact IH0 | exact IH1 |].
    intros e e' He He' E; apply (Hd (ep_label e)).
    + exact (abs_ep_location _ _ He).
    + rewrite E; exact (abs_ep_location _ _ He').
  - simpl; constructor; [constructor | intros e e' [<- | []] [<- | []] _; reflexivity | constructor; [tauto | constructor]].
  - simpl; constructor; [constructor | intros e e' [<- | []] [<- | []] _; reflexivity | constructor].
Qed.

Lemma proj_output_own t v a : SS.proj_output t v a -> own (val_eps v ++ flat_map val_eps a).
Proof.
  induction 1 as [t _ | t0 t1 v0 v1 a0 a1 _ _ IH0 _ IH1 Hd | t l _ | t l _].
  - rewrite sym_of_eps; exact own_nil.
  - apply (own_perm ((val_eps v0 ++ flat_map val_eps a0) ++ (val_eps v1 ++ flat_map val_eps a1))).
    + simpl; rewrite flat_map_app, <- !app_assoc; apply Permutation_app_head.
      rewrite !app_assoc; apply Permutation_app_tail, Permutation_app_comm.
    + apply own_app; [exact IH0 | exact IH1 |].
      intros e e' He He' E; apply (Hd (ep_label e)).
      * exact (out_ep_location _ _ _ He).
      * rewrite E; exact (out_ep_location _ _ _ He').
  - simpl; rewrite sym_of_eps; simpl; constructor.
    + constructor; [tauto | constructor].
    + intros e e' [<- | [<- | []]] [<- | [<- | []]] _; reflexivity.
    + constructor.
  - simpl; rewrite sym_of_eps; simpl; constructor.
    + constructor; [tauto | constructor].
    + intros e e' [<- | [<- | []]] [<- | [<- | []]] _; reflexivity.
    + constructor; [tauto | constructor].
Qed.

Lemma check_state_own t local ret_t a_ext v a_in :
  SS.init_extern t a_ext -> SS.inst_arg t a_ext v a_in ->
  own (state_eps (sharp_to_combined
    {| SymState.vars := {| SymState.inv := v; SymState.locv := bot_of local; SymState.retv := bot_of ret_t |};
       SymState.anons := []; SymState.abs := [a_in] |})).
Proof.
  intros Hie [a_out [Hpo [Hfresh ->]]].
  apply (own_perm (flat_map val_eps a_ext ++ (val_eps v ++ flat_map val_eps a_out))).
  - unfold state_eps, state_vals, sharp_to_combined; simpl.
    rewrite !bot_of_eps, !app_nil_r, flat_map_app; simpl.
    apply Permutation_app_swap_app.
  - apply own_app; [exact (init_extern_own _ _ Hie) | exact (proj_output_own _ _ _ Hpo) |].
    intros e e' He He' E; apply (Hfresh (ep_label e)).
    + exact (abs_ep_location _ _ He).
    + rewrite E; exact (out_ep_location _ _ _ He').
Qed.

Lemma sharp_to_combined_vals (o : SymState.state) :
  state_vals (sharp_to_combined o) = Mechanization.proofs.vanilla.spec.SymbolicStateContents.state_vals o.
Proof. destruct o as [[a b c] an ab]; reflexivity. Qed.

(** * Shared loans and borrows *)

Lemma init_extern_entries t a :
  SS.init_extern t a ->
  forall x, In x a -> (exists le t0, x = VMutBor le (VIgnored t0)) \/ (exists le t0, x = VShrBor le t0).
Proof.
  induction 1; intros x Hx; [destruct Hx | | destruct Hx as [<-|[]]; left; eauto | destruct Hx as [<-|[]]; right; eauto].
  apply in_app_or in Hx as [Hx|Hx]; auto.
Qed.

Lemma init_extern_no_shr_loans t a :
  SS.init_extern t a -> forall x, In x a -> forall dq l u, ~ dp_applies dq x (VShrLoan l u).
Proof.
  intros H x Hx dq l u Hd; destruct (init_extern_entries _ _ H x Hx) as [[le [t0 ->]] | [le [t0 ->]]];
    inversion Hd; subst; match goal with Hx : dp_applies _ (VIgnored _) _ |- _ => inversion Hx end.
Qed.

Lemma proj_output_no_shr_loans t v a :
  SS.proj_output t v a -> forall dq l u, ~ dp_applies dq v (VShrLoan l u).
Proof.
  induction 1 as [t _ | t0 t1 v0 v1 a0 a1 _ _ IH0 _ IH1 _ | t l _ | t l _]; intros dq l' u Hd.
  1: exact (sym_of_no_shr_loans _ _ _ _ Hd).
  all: inversion Hd; subst;
    try solve [eapply IH0; eassumption | eapply IH1; eassumption].
  match goal with Hx : dp_applies _ (sym_of _) _ |- _ => exact (sym_of_no_shr_loans _ _ _ _ Hx) end.
Qed.

Lemma proj_output_abs_shr_loans t v a :
  SS.proj_output t v a -> forall x, In x a -> forall dq l u, dp_applies dq x (VShrLoan l u) -> exists t', u = sym_of t'.
Proof.
  induction 1 as [t _ | t0 t1 v0 v1 a0 a1 _ _ IH0 _ IH1 _ | t l _ | t l _]; intros x Hx dq l' u Hd.
  1: destruct Hx.
  1: apply in_app_or in Hx as [Hx|Hx]; [eapply IH0 | eapply IH1]; eassumption.
  1:{ destruct Hx as [<-|[]]; inversion Hd; subst; [exists t; reflexivity |].
      match goal with Hx : dp_applies _ (sym_of _) _ |- _ => exact (False_ind _ (sym_of_no_shr_loans _ _ _ _ Hx)) end. }
  destruct Hx as [<-|[]]; inversion Hd.
Qed.

Lemma proj_output_bors t v a :
  SS.proj_output t v a -> forall dq l t', dp_applies dq v (VShrBor l t') -> In (VShrLoan l (sym_of t')) a.
Proof.
  induction 1 as [t _ | t0 t1 v0 v1 a0 a1 _ _ IH0 _ IH1 _ | t l _ | t l _]; intros dq l' t' Hd.
  1: exfalso; exact (sym_of_not_sbor _ _ _ _ Hd).
  1:{ inversion Hd; subst.
      1: apply in_or_app; left; eapply IH0; eassumption.
      apply in_or_app; right; eapply IH1; eassumption. }
  1: inversion Hd; subst; left; reflexivity.
  inversion Hd; subst.
  match goal with Hx : dp_applies _ (sym_of _) _ |- _ => exact (False_ind _ (sym_of_not_sbor _ _ _ _ Hx)) end.
Qed.

Lemma check_state_loan_contents t local ret_t a_ext v a_in :
  SS.init_extern t a_ext -> SS.inst_arg t a_ext v a_in ->
  forall w dq l u,
    In w (state_vals (sharp_to_combined
      {| SymState.vars := {| SymState.inv := v; SymState.locv := bot_of local; SymState.retv := bot_of ret_t |};
         SymState.anons := []; SymState.abs := [a_in] |})) ->
    dp_applies dq w (VShrLoan l u) -> exists t', u = sym_of t'.
Proof.
  intros Hie [a_out [Hpo [_ ->]]] w dq l u Hw Hd.
  unfold state_vals in Hw; cbn in Hw; rewrite app_nil_r in Hw.
  destruct Hw as [<- | [<- | [<- | Hw]]].
  1,3: exfalso; exact (bot_of_no_shr_loans _ _ _ _ Hd).
  1: exfalso; exact (proj_output_no_shr_loans _ _ _ Hpo _ _ _ Hd).
  apply in_app_or in Hw as [Hw|Hw].
  1: exfalso; exact (init_extern_no_shr_loans _ _ Hie _ Hw _ _ _ Hd).
  exact (proj_output_abs_shr_loans _ _ _ Hpo _ Hw _ _ _ Hd).
Qed.

Lemma check_state_loans_wf t local ret_t a_ext v a_in :
  SS.init_extern t a_ext -> SS.inst_arg t a_ext v a_in ->
  loans_wf (sharp_to_combined
    {| SymState.vars := {| SymState.inv := v; SymState.locv := bot_of local; SymState.retv := bot_of ret_t |};
       SymState.anons := []; SymState.abs := [a_in] |}).
Proof.
  intros Hie Hia; split; intros w dp l u Hw Hd;
    destruct (check_state_loan_contents _ _ _ _ _ _ Hie Hia w dp l u Hw Hd) as [t' ->].
  - apply sym_of_no_mut_loans.
  - intros l2 u' E; destruct t'; discriminate E.
Qed.

(** * [VIgnored] *)

Lemma init_extern_elems_ok t a :
  SS.init_extern t a -> forall y, In y a -> no_ignored y \/ ignored_home y.
Proof.
  induction 1 as [t _ | t0 a0s t1 a1s _ _ IH0 _ IH1 _ | l t _ | l t _]; intros y Hy.
  - destruct Hy.
  - apply in_app_or in Hy as [Hy | Hy]; [exact (IH0 y Hy) | exact (IH1 y Hy)].
  - destruct Hy as [<- | []]; right; eexists _, _; reflexivity.
  - destruct Hy as [<- | []]; left; apply no_ignored_leaf; exact I.
Qed.

Lemma proj_output_no_ignored t v a :
  SS.proj_output t v a -> no_ignored v /\ forall y, In y a -> no_ignored y.
Proof.
  induction 1 as [t _ | t0 t1 v0 v1 a0 a1 _ _ [IH0v IH0a] _ [IH1v IH1a] _ | t l _ | t l _].
  - split; [apply sym_of_no_ignored | intros y []].
  - split; [exact (no_ignored_pair _ _ IH0v IH1v) |].
    intros y Hy; apply in_app_or in Hy as [Hy | Hy]; [exact (IH0a y Hy) | exact (IH1a y Hy)].
  - split; [apply no_ignored_leaf; exact I | intros y [<- | []]; apply no_ignored_shrloan, sym_of_no_ignored].
  - split; [apply no_ignored_mutbor, sym_of_no_ignored | intros y [<- | []]; apply no_ignored_leaf; exact I].
Qed.

Lemma check_state_ignored_wf t local ret_t a_ext v a_in :
  SS.init_extern t a_ext -> SS.inst_arg t a_ext v a_in ->
  ignored_wf (sharp_to_combined
    {| SymState.vars := {| SymState.inv := v; SymState.locv := bot_of local; SymState.retv := bot_of ret_t |};
       SymState.anons := []; SymState.abs := [a_in] |}).
Proof.
  intros Hie [a_out [Hpo [_ ->]]]; destruct (proj_output_no_ignored _ _ _ Hpo) as [Hv Ha].
  split.
  - intros y Hy; cbn in Hy; destruct Hy as [<- | [<- | [<- | []]]]; [apply bot_of_no_ignored | exact Hv | apply bot_of_no_ignored].
  - intros a y Hab Hy; cbn in Hab; destruct Hab as [<- | []]; apply in_app_or in Hy as [Hy | Hy];
      [exact (init_extern_elems_ok _ _ Hie y Hy) | left; exact (Ha y Hy)].
Qed.

(** * Pair-typed symbolic leaves *)

Lemma init_extern_no_sym_pair t a :
  SS.init_extern t a -> forall y, In y a -> no_sym_pair y.
Proof.
  induction 1 as [t _ | t0 a0s t1 a1s _ _ IH0 _ IH1 _ | l t _ | l t _]; intros y Hy.
  - destruct Hy.
  - apply in_app_or in Hy as [Hy | Hy]; [exact (IH0 y Hy) | exact (IH1 y Hy)].
  - destruct Hy as [<- | []]; apply no_sym_pair_mutbor, no_sym_pair_leaf; exact I.
  - destruct Hy as [<- | []]; apply no_sym_pair_leaf; exact I.
Qed.

Lemma proj_output_no_sym_pair t v a :
  SS.proj_output t v a -> no_sym_pair v /\ forall y, In y a -> no_sym_pair y.
Proof.
  induction 1 as [t _ | t0 t1 v0 v1 a0 a1 _ _ [IH0v IH0a] _ [IH1v IH1a] _ | t l _ | t l _].
  - split; [apply sym_of_no_sym_pair | intros y []].
  - split; [exact (no_sym_pair_pair _ _ IH0v IH1v) |].
    intros y Hy; apply in_app_or in Hy as [Hy | Hy]; [exact (IH0a y Hy) | exact (IH1a y Hy)].
  - split; [apply no_sym_pair_leaf; exact I | intros y [<- | []]; apply no_sym_pair_shrloan, sym_of_no_sym_pair].
  - split; [apply no_sym_pair_mutbor, sym_of_no_sym_pair | intros y [<- | []]; apply no_sym_pair_leaf; exact I].
Qed.

Lemma check_state_sym_pair_free t local ret_t a_ext v a_in :
  SS.init_extern t a_ext -> SS.inst_arg t a_ext v a_in ->
  sym_pair_free (sharp_to_combined
    {| SymState.vars := {| SymState.inv := v; SymState.locv := bot_of local; SymState.retv := bot_of ret_t |};
       SymState.anons := []; SymState.abs := [a_in] |}).
Proof.
  intros Hie [a_out [Hpo [_ ->]]] y Hy; rewrite sharp_to_combined_vals in Hy.
  unfold Mechanization.proofs.vanilla.spec.SymbolicStateContents.state_vals in Hy; simpl in Hy; repeat rewrite app_nil_r in Hy.
  destruct (proj_output_no_sym_pair _ _ _ Hpo) as [Hv Hao].
  destruct Hy as [<- | [<- | [<- | Hy]]]; [apply bot_of_no_sym_pair | exact Hv | apply bot_of_no_sym_pair |].
  apply in_app_or in Hy as [Hy | Hy]; [exact (init_extern_no_sym_pair _ _ Hie y Hy) | exact (Hao y Hy)].
Qed.

(** * Abstraction elements *)

Lemma proj_output_elems_top t v a :
  SS.proj_output t v a -> forall y, In y a -> elem_shape y.
Proof.
  induction 1 as [t _ | t0 t1 v0 v1 a1s a2s _ _ IH0 _ IH1 _ | t l _ | t l _]; intros y Hy.
  - destruct Hy.
  - apply in_app_or in Hy as [Hy | Hy]; [exact (IH0 y Hy) | exact (IH1 y Hy)].
  - destruct Hy as [<- | []]; apply ElemShrLoan, sym_of_no_locs.
  - destruct Hy as [<- | []]; apply ElemMutLoan.
Qed.

Lemma init_extern_elems_top t a :
  SS.init_extern t a -> forall y, In y a -> elem_shape y.
Proof.
  induction 1 as [t _ | t0 a0s t1 a1s _ _ IH0 _ IH1 _ | l t _ | l t _]; intros y Hy.
  - destruct Hy.
  - apply in_app_or in Hy as [Hy | Hy]; [exact (IH0 y Hy) | exact (IH1 y Hy)].
  - destruct Hy as [<- | []]; apply ElemMutBor, ignored_has_no_locs.
  - destruct Hy as [<- | []]; apply ElemShrBor.
Qed.

Lemma check_state_abs_locs_wf t local ret_t a_ext v a_in :
  SS.init_extern t a_ext -> SS.inst_arg t a_ext v a_in ->
  abs_locs_wf (sharp_to_combined
    {| SymState.vars := {| SymState.inv := v; SymState.locv := bot_of local; SymState.retv := bot_of ret_t |};
       SymState.anons := []; SymState.abs := [a_in] |}).
Proof.
  intros Hie [a_out [Hpo [_ ->]]] a e Ha He; cbn in Ha; destruct Ha as [<- | []].
  apply in_app_or in He as [He | He]; [exact (init_extern_elems_top _ _ Hie e He) | exact (proj_output_elems_top _ _ _ Hpo e He)].
Qed.

(** * Bottoms *)

Lemma init_extern_plain t a :
  SS.init_extern t a -> forall y, In y a -> bot_plain y.
Proof.
  induction 1 as [t _ | t0 a0s t1 a1s _ _ IH0 _ IH1 _ | l t _ | l t _]; intros y Hy.
  - destruct Hy.
  - apply in_app_or in Hy as [Hy | Hy]; [exact (IH0 y Hy) | exact (IH1 y Hy)].
  - destruct Hy as [<- | []]; apply bot_plain_mutbor, leaf_no_bottoms; exact I.
  - destruct Hy as [<- | []]; apply bot_plain_leaf; exact I.
Qed.

Lemma proj_output_plain t v a :
  SS.proj_output t v a -> bot_plain v /\ forall y, In y a -> bot_plain y.
Proof.
  induction 1 as [t _ | t0 t1 v0 v1 a0 a1 _ _ [IH0v IH0a] _ [IH1v IH1a] _ | t l _ | t l _].
  - split; [apply no_bottoms_bot_plain, sym_of_no_bottoms | intros y []].
  - split; [exact (bot_plain_pair _ _ IH0v IH1v) |].
    intros y Hy; apply in_app_or in Hy as [Hy | Hy]; [exact (IH0a y Hy) | exact (IH1a y Hy)].
  - split; [apply bot_plain_leaf; exact I | intros y [<- | []]; apply bot_plain_shrloan, sym_of_no_bottoms].
  - split; [apply bot_plain_mutbor, sym_of_no_bottoms | intros y [<- | []]; apply bot_plain_leaf; exact I].
Qed.

Lemma check_state_bots_plain t local ret_t a_ext v a_in :
  SS.init_extern t a_ext -> SS.inst_arg t a_ext v a_in ->
  bots_plain (sharp_to_combined
    {| SymState.vars := {| SymState.inv := v; SymState.locv := bot_of local; SymState.retv := bot_of ret_t |};
       SymState.anons := []; SymState.abs := [a_in] |}).
Proof.
  intros Hie [a_out [Hpo [_ ->]]] y Hy; rewrite sharp_to_combined_vals in Hy.
  unfold Mechanization.proofs.vanilla.spec.SymbolicStateContents.state_vals in Hy; simpl in Hy; repeat rewrite app_nil_r in Hy.
  destruct (proj_output_plain _ _ _ Hpo) as [Hv Hao].
  destruct Hy as [<- | [<- | [<- | Hy]]]; [apply bot_of_plain | exact Hv | apply bot_of_plain |].
  apply in_app_or in Hy as [Hy | Hy]; [exact (init_extern_plain _ _ Hie y Hy) | exact (Hao y Hy)].
Qed.

(** * Shared borrows *)

Lemma val_eq_dec (a b : val) : {a = b} + {a <> b}.
Proof.
  decide equality; first [apply Mechanization.proofs.vanilla.syntax.Syntax.ty_eq_dec | apply PeanoNat.Nat.eq_dec].
Defined.

Lemma check_state_shr_bors t local ret_t a_ext v a_in :
  SS.init_extern t a_ext -> SS.inst_arg t a_ext v a_in ->
  shr_bors_have_loans (sharp_to_combined
    {| SymState.vars := {| SymState.inv := v; SymState.locv := bot_of local; SymState.retv := bot_of ret_t |};
       SymState.anons := []; SymState.abs := [a_in] |}).
Proof.
  intros Hie Hia.
  pose proof (check_state_abs_locs_wf _ local ret_t _ _ _ Hie Hia) as Ha.
  destruct Hia as [a_out [Hpo [_ ->]]].
  intros w dp l t0 Hw Hd.
  destruct (In_dec val_eq_dec w [bot_of local; v; bot_of ret_t]) as [Hf | Hf].
  - left; destruct Hf as [<- | [<- | [<- | []]]]; try (exfalso; exact (bot_of_not_sbor _ _ _ _ Hd)).
    destruct (In_nth_error _ _ (in_or_app a_ext a_out _ (or_intror (proj_output_bors _ _ _ Hpo _ _ _ Hd)))) as [i Hi].
    exists (sym_of t0); split; [| apply ty_of_sym_of].
    exists (InAbs 0 i, []), (VShrLoan l (sym_of t0)); split; [cbn; unfold get_abs; cbn; exact Hi | constructor].
  - right; split; [exact Hf |].
    unfold state_vals in Hw; cbn in Hw; rewrite app_nil_r in Hw.
    destruct Hw as [<- | [<- | [<- | Hw]]]; try (exfalso; apply Hf; cbn; tauto).
    destruct dp as [| s dq]; [reflexivity | exfalso].
    destruct (In_nth_error _ _ Hw) as [i Hi].
    refine (abs_locs_wf_sub _ 0 i (s :: dq) (VShrBor l t0) Ha ltac:(discriminate) _ l (vcl_here _ _ (IsShrBor _ _))).
    exists w; split; [cbn; unfold get_abs; cbn; exact Hi | exact Hd].
Qed.

Lemma check_state_state_wf t local ret_t a_ext v a_in :
  SS.init_extern t a_ext -> SS.inst_arg t a_ext v a_in ->
  state_wf (sharp_to_combined
    {| SymState.vars := {| SymState.inv := v; SymState.locv := bot_of local; SymState.retv := bot_of ret_t |};
       SymState.anons := []; SymState.abs := [a_in] |}).
Proof.
  intros Hie Hia; pose proof (check_state_own _ local ret_t _ _ _ Hie Hia) as Ho; constructor.
  - eapply check_state_loans_wf; eassumption.
  - eapply check_state_ignored_wf; eassumption.
  - eapply check_state_abs_locs_wf; eassumption.
  - eapply check_state_bots_plain; eassumption.
  - eapply check_state_sym_pair_free; eassumption.
  - exact (unique_loans_own _ Ho).
  - exact (kinds_dont_mix_own _ Ho).
  - exact (unique_mut_borrows_own _ Ho).
  - eapply check_state_shr_bors; eassumption.
Qed.

Lemma acl_app x a0 a1 : SS.abs_contains_loc x (a0 ++ a1) <-> SS.abs_contains_loc x a0 \/ SS.abs_contains_loc x a1.
Proof.
  split.
  - intros [e [He Hc]]; apply in_app_or in He as [He | He]; [left | right]; exists e; split; assumption.
  - intros [[e [He Hc]] | [e [He Hc]]]; exists e; split; try assumption; apply in_or_app; auto.
Qed.

Lemma acl_cons x e a : SS.abs_contains_loc x (e :: a) <-> val_contains_loc x e \/ SS.abs_contains_loc x a.
Proof.
  split.
  - intros [e' [[<- | He] Hc]]; [left; exact Hc | right; exists e'; split; assumption].
  - intros [Hc | [e' [He Hc]]]; [exists e; split; [left; reflexivity | exact Hc] | exists e'; split; [right; exact He | exact Hc]].
Qed.
