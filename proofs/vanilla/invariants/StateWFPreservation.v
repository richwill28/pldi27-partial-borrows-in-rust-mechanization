(*! [state_wf] along LLBC+ runs: the three label invariants from
    [Endpoints.v], the loans of the shared borrows from [BorrowLoans.v], the
    other five from [VanillaWF.v]. *)

From Stdlib Require Import List Relations.Relation_Operators.
Require Import Mechanization.semantics.vanilla.combined.PlusSemantics.
Require Import Mechanization.semantics.vanilla.combined.data.State Mechanization.semantics.vanilla.combined.PlusSemantics.
Require Import Mechanization.semantics.vanilla.symbolic.data.Values.
Require Import Mechanization.semantics.vanilla.symbolic.operations.ValueOperations.
Require Import Mechanization.syntax.vanilla.Syntax Mechanization.semantics.common.operations.CommonOperations Mechanization.semantics.vanilla.common.operations.VanillaOperations.
Require Import Mechanization.semantics.vanilla.common.operations.VanillaOperations.
Require Import Mechanization.proofs.vanilla.spec.StateWF.
Require Import Mechanization.proofs.vanilla.invariants.VanillaWF.
Require Import Mechanization.proofs.vanilla.invariants.Endpoints.
Require Import Mechanization.proofs.vanilla.invariants.BorrowLoans.
Require Import Mechanization.proofs.vanilla.combined.PlusSemantics.
Require Import Mechanization.semantics.common.data.Base Mechanization.proofs.common.lib Mechanization.proofs.common.operations.CommonOperations.
Import ListNotations.

Lemma own_labels o : own (state_eps o) -> unique_loans o /\ kinds_dont_mix o /\ unique_mut_borrows o.
Proof. intro H; exact (conj (unique_loans_own _ H) (conj (kinds_dont_mix_own _ H) (unique_mut_borrows_own _ H))). Qed.

Lemma state_wf_covered o : state_wf o -> covered o.
Proof. intro H; apply covered_iff; exact (wf_shr_bors_loaned _ H). Qed.

Lemma covered_shr_bors o : covered o -> shr_bors_have_loans o.
Proof. apply covered_iff. Qed.

(** * [state_wf] *)

Lemma env_reorg_state_wf o o' : env_reorg o o' -> state_wf o -> state_wf o'.
Proof.
  intros H Hw; destruct (own_labels _ (env_reorg_own _ _ H (own_of_wf _ Hw))) as (Hu & Hk & Hm);
  constructor; eauto using env_reorg_loans_wf, env_reorg_ignored_wf, env_reorg_abs_locs_wf, env_reorg_bots_plain,
    env_reorg_sym_pair_free, env_reorg_covered, covered_shr_bors, state_wf_covered,
    wf_loans, wf_ignored, wf_abs, wf_bots, wf_sym.
Qed.

Lemma reorg_star_state_wf o o' : clos_refl_trans state env_reorg o o' -> state_wf o -> state_wf o'.
Proof. induction 1; eauto using env_reorg_state_wf. Qed.

Lemma le_sharp_state_wf o o' : le_sharp o o' -> state_wf o -> state_wf o'.
Proof.
  intros H Hw; destruct (own_labels _ (le_sharp_own _ _ H (own_of_wf _ Hw))) as (Hu & Hk & Hm);
  constructor; eauto using le_sharp_loans_wf, le_sharp_ignored_wf, le_sharp_abs_locs_wf, le_sharp_bots_plain,
    le_sharp_sym_pair_free, le_sharp_covered, covered_shr_bors, state_wf_covered,
    wf_loans, wf_ignored, wf_abs, wf_bots, wf_sym.
Qed.

Lemma assign_state_wf o p r o' : assign_evals o p r o' -> state_wf o -> state_wf o'.
Proof.
  intros H Hw; destruct (own_labels _ (assign_own _ _ _ _ H (own_of_wf _ Hw))) as (Hu & Hk & Hm);
  constructor; eauto using assign_loans_wf, assign_ignored_wf, assign_abs_locs_wf, assign_bots_plain,
    assign_sym_pair_free, assign_covered, covered_shr_bors, state_wf_covered,
    wf_loans, wf_ignored, wf_abs, wf_bots, wf_sym.
Qed.

Lemma exit_state_wf p r r' :
  exit_fn p r r' -> (forall r0 o, r = Finished r0 o -> state_wf o) ->
  forall r0 o, r' = Finished r0 o -> state_wf o.
Proof.
  intros H Hr r0 o E.
  destruct H as [p | p o0 | p v o0 o1 o2 Hpop Ha]; try discriminate; injection E as <- <-.
  - exact (Hr _ _ eq_refl).
  - pose proof (ExitRet _ _ _ _ _ Hpop Ha) as H; pose proof (Hr _ _ eq_refl) as Hw.
    destruct (own_labels _ (exit_own _ _ _ H (own_of_wf _ Hw))) as (Hu & Hk & Hm);
    constructor; eauto using exit_loans_wf, exit_ignored_wf, exit_abs_locs_wf, exit_bots_plain,
      exit_sym_pair_free, exit_covered, covered_shr_bors, state_wf_covered,
    wf_loans, wf_ignored, wf_abs, wf_bots, wf_sym.
Qed.

Lemma match_write_state_wf o o' p pi pi' v w l t0 t1 :
  read_at o p MImm pi v ->
  (v = VSymbolic (TSum t0 t1) /\ pi' = pi \/
   v = VShrLoan l (VSymbolic (TSum t0 t1)) /\ pi' = push_backf PiUnloan pi) ->
  (w = VLeft (sym_of t0) t1 \/ w = VRight t0 (sym_of t1)) ->
  state_updates pi' o w o' -> state_wf o -> state_wf o'.
Proof.
  intros Hr Hv Hw' H Hw; destruct (own_labels _ (match_write_own _ _ _ _ _ _ Hw' H (own_of_wf _ Hw))) as (Hu & Hk & Hm);
  constructor; eauto using match_write_loans_wf, match_write_ignored_wf, match_write_abs_locs_wf, match_write_bots_plain,
    match_write_sym_pair_free, match_write_covered, covered_shr_bors, state_wf_covered,
    wf_loans, wf_ignored, wf_abs, wf_bots, wf_sym.
Qed.

Lemma call_entry_state_wf o o1 op v tloc tret :
  op_evals o op v o1 -> state_wf o ->
  state_wf {| frames := {| locv := bot_of tloc; inv := v; retv := bot_of tret |} :: frames o1;
              anons := anons o1; abs := abs o1 |}.
Proof.
  intros H Hw; destruct (own_labels _ (call_entry_own _ _ _ _ tloc tret H (own_of_wf _ Hw))) as (Hu & Hk & Hm);
  constructor; eauto using call_entry_loans_wf, call_entry_ignored_wf, call_entry_abs_locs_wf, call_entry_bots_plain,
    call_entry_sym_pair_free, call_entry_covered, covered_shr_bors, state_wf_covered,
    wf_loans, wf_ignored, wf_abs, wf_bots, wf_sym.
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
