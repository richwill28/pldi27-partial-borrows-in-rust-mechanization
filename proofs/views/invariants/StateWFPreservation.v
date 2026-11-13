(*! [state_wf] along views LLBC+ runs: the typing invariants from
    [TypingEval.v], the three label invariants from [Endpoints.v], the loans
    of the shared entries from [EntryLoans.v], the other five from
    [VanillaWF.v]. *)

From Stdlib Require Import List Relations.Relation_Operators.
Require Import Mechanization.semantics.views.combined.PlusSemantics.
Require Import Mechanization.semantics.common.data.Base Mechanization.proofs.common.lib Mechanization.proofs.common.operations.CommonOperations.
Require Import Mechanization.proofs.views.spec.StateWF.
Require Import Mechanization.proofs.views.invariants.RefsFit.
Require Import Mechanization.proofs.views.invariants.LabelsTyped.
Require Import Mechanization.proofs.views.invariants.TypingEval.
Require Import Mechanization.proofs.views.invariants.VanillaWF.
Require Import Mechanization.proofs.views.invariants.Endpoints.
Require Import Mechanization.proofs.views.invariants.EntryLoans.
Require Import Mechanization.proofs.views.combined.PlusSemantics.
Import ListNotations.

Lemma own_labels o : own (state_eps o) -> unique_loans o /\ kinds_dont_mix o /\ unique_mut_borrows o.
Proof. intro H; exact (conj (unique_loans_own _ H) (conj (kinds_dont_mix_own _ H) (unique_mut_borrows_own _ H))). Qed.

Definition vanilla_wf (o : state) : Prop :=
  loans_wf o /\ ignored_wf o /\ abs_locs_wf o /\ bots_plain o /\ sym_pair_free o /\
  unique_loans o /\ kinds_dont_mix o /\ unique_mut_borrows o.

Lemma state_wf_parts o : state_wf o <-> vanilla_wf o /\ covered o /\ typing_wf o.
Proof.
  split.
  - intros [? ? ? ? ? ? ? ? Hs ? ?]; unfold vanilla_wf, typing_wf; rewrite covered_iff; tauto.
  - intros [(? & ? & ? & ? & ? & ? & ? & ?) [Hc [? ?]]]; constructor; try assumption; apply covered_iff; exact Hc.
Qed.

Lemma state_wf_covered o : state_wf o -> covered o.
Proof. intro H; apply covered_iff; exact (wf_shr_entries_loaned _ H). Qed.

(** * The typing part *)

Lemma state_wf_typing o : state_wf o -> typing_wf o.
Proof. intro H; apply state_wf_parts in H; tauto. Qed.

Lemma env_reorg_typing o o' : env_reorg o o' -> typing_wf o -> typing_wf o'.
Proof.
  intros H [Hf [Γ Ht]]; split; [exact (env_reorg_refs_fit _ _ H Hf) | exists Γ; exact (env_reorg_typed _ _ _ H Ht)].
Qed.

Lemma match_write_typing o o' pi' w t0 t1 :
  (w = VLeft (sym_of t0) t1 \/ w = VRight t0 (sym_of t1)) ->
  state_updates pi' o w o' -> typing_wf o -> typing_wf o'.
Proof.
  intros Hw Hu [Hf [Γ Ht]].
  assert (Fw : val_fit w) by (destruct Hw as [-> | ->]; apply sym_of_fit).
  assert (Tw : val_typed Γ w) by (destruct Hw as [-> | ->]; apply sym_of_typed).
  split; [exact (state_updates_fit _ _ _ _ Hu Hf Fw) | exists Γ; exact (state_updates_typed _ _ _ _ _ Hu Ht Tw)].
Qed.

Lemma call_entry_typing o o1 op v tloc tret :
  op_evals o op v o1 -> typing_wf o ->
  typing_wf {| frames := {| locv := bot_of tloc; inv := v; retv := bot_of tret |} :: frames o1;
               anons := anons o1; abs := abs o1 |}.
Proof.
  intros Hop [Hf [Γ Ht]].
  destruct (op_evals_typed _ _ _ _ _ Hop Hf Ht) as (Hf1 & Ht1 & Fv & Tv).
  split; [| exists Γ]; intros x Hx; unfold state_vals in Hx; simpl in Hx;
    destruct Hx as [<- | [<- | [<- | Hx]]].
  - apply bot_of_fit.
  - exact Fv.
  - apply bot_of_fit.
  - apply Hf1; exact Hx.
  - apply bot_of_typed.
  - exact Tv.
  - apply bot_of_typed.
  - apply Ht1; exact Hx.
Qed.

(** * Vanilla's eight *)

Lemma env_reorg_vanilla_wf o o' : env_reorg o o' -> state_wf o -> vanilla_wf o'.
Proof.
  intros H Hw; destruct (own_labels _ (env_reorg_own _ _ H (own_of_wf _ Hw))) as (Hu & Hk & Hm);
  refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj Hu (conj Hk Hm)))))));
    eauto using env_reorg_loans_wf, env_reorg_ignored_wf, env_reorg_abs_locs_wf, env_reorg_bots_plain,
      env_reorg_sym_pair_free, wf_loans, wf_ignored, wf_abs, wf_bots, wf_sym.
Qed.

Lemma le1_vanilla_wf o o' : le1 o o' -> state_wf o -> vanilla_wf o'.
Proof.
  intros H Hw; destruct (own_labels _ (le1_own _ _ H (own_of_wf _ Hw))) as (Hu & Hk & Hm);
  refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj Hu (conj Hk Hm)))))));
    eauto using le1_loans_wf, le1_ignored_wf, le1_abs_locs_wf, le1_bots_plain,
      le1_sym_pair_free, wf_loans, wf_ignored, wf_abs, wf_bots, wf_sym.
Qed.

Lemma assign_vanilla_wf o p r o' : assign_evals o p r o' -> state_wf o -> vanilla_wf o'.
Proof.
  intros H Hw; destruct (own_labels _ (assign_own _ _ _ _ H (own_of_wf _ Hw))) as (Hu & Hk & Hm);
  refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj Hu (conj Hk Hm)))))));
    eauto using assign_loans_wf, assign_ignored_wf, assign_abs_locs_wf, assign_bots_plain,
      assign_sym_pair_free, wf_loans, wf_ignored, wf_abs, wf_bots, wf_sym.
Qed.

Lemma exit_vanilla_wf p o o' :
  exit_fn p (Finished RRet o) (Finished RUnit o') -> state_wf o -> vanilla_wf o'.
Proof.
  intros H Hw; destruct (own_labels _ (exit_own _ _ _ H (own_of_wf _ Hw))) as (Hu & Hk & Hm);
  refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj Hu (conj Hk Hm)))))));
    eauto using exit_loans_wf, exit_ignored_wf, exit_abs_locs_wf, exit_bots_plain,
      exit_sym_pair_free, wf_loans, wf_ignored, wf_abs, wf_bots, wf_sym.
Qed.

Lemma call_entry_vanilla_wf o o1 op v tloc tret :
  op_evals o op v o1 -> state_wf o ->
  vanilla_wf {| frames := {| locv := bot_of tloc; inv := v; retv := bot_of tret |} :: frames o1;
                anons := anons o1; abs := abs o1 |}.
Proof.
  intros H Hw; destruct (own_labels _ (call_entry_own _ _ _ _ tloc tret H (own_of_wf _ Hw))) as (Hu & Hk & Hm);
  refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj Hu (conj Hk Hm)))))));
    eauto using call_entry_loans_wf, call_entry_ignored_wf, call_entry_abs_locs_wf, call_entry_bots_plain,
      call_entry_sym_pair_free, wf_loans, wf_ignored, wf_abs, wf_bots, wf_sym.
Qed.

Lemma match_write_vanilla_wf o o' p pi pi' v w l t0 t1 :
  read_at o p MImm pi v ->
  (v = VSymbolic (TSum t0 t1) /\ pi' = pi \/
   v = VShrLoan l (VSymbolic (TSum t0 t1)) /\ pi' = push_backf PiUnloan pi) ->
  (w = VLeft (sym_of t0) t1 \/ w = VRight t0 (sym_of t1)) ->
  state_updates pi' o w o' -> state_wf o -> vanilla_wf o'.
Proof.
  intros Hr Hv Hw' H Hw; destruct (own_labels _ (match_write_own _ _ _ _ _ _ Hw' H (own_of_wf _ Hw))) as (Hu & Hk & Hm);
  refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj Hu (conj Hk Hm)))))));
    eauto using match_write_loans_wf, match_write_ignored_wf, match_write_abs_locs_wf, match_write_bots_plain,
      match_write_sym_pair_free, wf_loans, wf_ignored, wf_abs, wf_bots, wf_sym.
Qed.

(** * [state_wf] *)

Lemma env_reorg_state_wf o o' : env_reorg o o' -> state_wf o -> state_wf o'.
Proof.
  intros H Hw; apply state_wf_parts; split; [exact (env_reorg_vanilla_wf _ _ H Hw) |].
  split; [exact (env_reorg_covered _ _ H (state_wf_covered _ Hw)) | exact (env_reorg_typing _ _ H (state_wf_typing _ Hw))].
Qed.

Lemma reorg_star_state_wf o o' : clos_refl_trans state env_reorg o o' -> state_wf o -> state_wf o'.
Proof. induction 1; eauto using env_reorg_state_wf. Qed.

Lemma le1_state_wf o o' : le1 o o' -> state_wf o -> state_wf o'.
Proof.
  intros H Hw; apply state_wf_parts; split; [exact (le1_vanilla_wf _ _ H Hw) |].
  split; [exact (le1_covered _ _ H (state_wf_covered _ Hw)) |].
  destruct (state_wf_typing _ Hw) as [Hf [Γ Ht]].
  split; [exact (le1_refs_fit _ _ H Hf) | exact (le1_typed _ _ _ H Ht)].
Qed.

Lemma le_sharp_state_wf o o' : le_sharp o o' -> state_wf o -> state_wf o'.
Proof. induction 1; eauto using le1_state_wf. Qed.

Lemma assign_state_wf o p r o' : assign_evals o p r o' -> state_wf o -> state_wf o'.
Proof.
  intros H Hw; apply state_wf_parts; split; [exact (assign_vanilla_wf _ _ _ _ H Hw) |].
  split; [exact (assign_covered _ _ _ _ H (state_wf_covered _ Hw)) | exact (assign_typed _ _ _ _ H (state_wf_typing _ Hw))].
Qed.

Lemma exit_state_wf p r r' :
  exit_fn p r r' -> (forall r0 o, r = Finished r0 o -> state_wf o) ->
  forall r0 o, r' = Finished r0 o -> state_wf o.
Proof.
  intros H Hr r0 o E.
  pose proof (exit_fn_typed _ _ _ H (fun r1 o1 E1 => state_wf_typing _ (Hr r1 o1 E1)) _ _ E) as Ht.
  destruct H as [p | p o0 | p v o0 o1 o2 Hpop Ha]; try discriminate; injection E as <- <-.
  - exact (Hr _ _ eq_refl).
  - pose proof (Hr _ _ eq_refl) as Hw; apply state_wf_parts.
    split; [exact (exit_vanilla_wf _ _ _ (ExitRet _ _ _ _ _ Hpop Ha) Hw) |].
    split; [exact (exit_covered _ _ _ (ExitRet _ _ _ _ _ Hpop Ha) (state_wf_covered _ Hw)) | exact Ht].
Qed.

Lemma match_write_state_wf o o' p pi pi' v w l t0 t1 :
  read_at o p MImm pi v ->
  (v = VSymbolic (TSum t0 t1) /\ pi' = pi \/
   v = VShrLoan l (VSymbolic (TSum t0 t1)) /\ pi' = push_backf PiUnloan pi) ->
  (w = VLeft (sym_of t0) t1 \/ w = VRight t0 (sym_of t1)) ->
  state_updates pi' o w o' -> state_wf o -> state_wf o'.
Proof.
  intros Hr Hv Hw Hu Hs; apply state_wf_parts; split; [exact (match_write_vanilla_wf _ _ _ _ _ _ _ _ _ _ Hr Hv Hw Hu Hs) |].
  split; [exact (match_write_covered _ _ _ _ _ _ _ _ _ _ Hr Hv Hw Hu (state_wf_covered _ Hs)) |].
  exact (match_write_typing _ _ _ _ _ _ Hw Hu (state_wf_typing _ Hs)).
Qed.

Lemma call_entry_state_wf o o1 op v tloc tret :
  op_evals o op v o1 -> state_wf o ->
  state_wf {| frames := {| locv := bot_of tloc; inv := v; retv := bot_of tret |} :: frames o1;
              anons := anons o1; abs := abs o1 |}.
Proof.
  intros Hop Hw; apply state_wf_parts; split; [exact (call_entry_vanilla_wf _ _ _ _ _ _ Hop Hw) |].
  split; [exact (call_entry_covered _ _ _ _ tloc tret Hop (state_wf_covered _ Hw)) |].
  exact (call_entry_typing _ _ _ _ _ _ Hop (state_wf_typing _ Hw)).
Qed.

Theorem stmt_evals_state_wf pr o s n R :
  stmt_evals pr o s n R -> state_wf o -> forall r o', In (Finished r o') R -> state_wf o'.
Proof.
  intro H.
  refine (stmt_evals_easy_induction (fun o s n R => state_wf o -> forall r o', In (Finished r o') R -> state_wf o') pr
            _ _ _ _ _ _ _ _ _ _ _ o s n R H).
  (* EStepZero *)
  - intros o0 s0 Hw r o' [E | []]; discriminate.
  (* EReturn *)
  - intros o0 n0 Hw r o' [E | []]; injection E as _ <-; exact Hw.
  (* EPanic *)
  - intros o0 n0 Hw r o' [E | []]; injection E as _ <-; exact Hw.
  (* EReorg *)
  - intros o0 o1 s0 res n0 He _ IH Hw; exact (IH (env_reorg_state_wf _ _ He Hw)).
  (* ESeq *)
  - intros o0 s0 s1 n0 s0r ss _ IH0 _ IHs Hw r o' Hin.
    apply in_app_or in Hin as [Hin | Hin].
    + apply in_concat in Hin as [R1 [HR Hin]].
      destruct (Forall2_In_r _ _ _ _ IHs HR) as [oi [Hoi Pi]].
      exact (Pi (IH0 Hw RUnit oi (unit_states_in _ _ Hoi)) r o' Hin).
    + exact (IH0 Hw r o' (proj1 (proj1 (filter_In _ _ _) Hin))).
  (* EAssign *)
  - intros o0 p r o' n0 Ha Hw r0 o1 [E | []]; injection E as _ <-; exact (assign_state_wf _ _ _ _ Ha Hw).
  (* EMatchSymbolic *)
  - intros o0 o1 o2 p pi pi' v pr0 l stm0 stm1 t0 t1 R0 R1 n0 Hr Hv Hu0 Hu1 _ IH0 _ IH1 Hw r o' Hin.
    apply in_app_or in Hin as [Hin | Hin]; [refine (IH0 _ r o' Hin) | refine (IH1 _ r o' Hin)].
    + exact (match_write_state_wf _ _ _ _ _ _ _ _ _ _ Hr Hv (or_introl eq_refl) Hu0 Hw).
    + exact (match_write_state_wf _ _ _ _ _ _ _ _ _ _ Hr Hv (or_intror eq_refl) Hu1 Hw).
  (* EMatchLeft *)
  - intros o0 p l v v' t s1 s2 n0 res Hr Hv He IH; exact IH.
  (* EMatchRight *)
  - intros o0 p l v v' t s1 s2 res n0 Hr Hv He IH; exact IH.
  (* ECall *)
  - intros fn0 fndec op opv o0 om p n0 bres fres Hfn Hop Hty ob Hbody IH He Hw r o' Hin.
    pose proof (call_entry_state_wf _ _ _ _ (local fndec) (ret fndec) Hop Hw) as Hwb.
    destruct (Forall2_In_r _ _ _ _ He Hin) as [br [Hbr Hex]].
    refine (exit_state_wf _ _ _ Hex _ _ _ eq_refl).
    intros r0 o0' ->; exact (IH Hwb r0 o0' Hbr).
  (* ENil *)
  - intros o0 n0 Hw r o' [E | []]; injection E as _ <-; exact Hw.
Qed.

