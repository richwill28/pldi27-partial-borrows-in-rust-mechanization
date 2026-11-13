(*! A location-free value among the left side's anonymous values answers
    every run: no reorganisation step reads it, and [LeToAbs] drops it at the
    end. *)

From Stdlib Require Import List Relations.Relation_Operators Permutation.
Require Import Mechanization.semantics.vanilla.combined.PlusSemantics.
Require Import Mechanization.semantics.vanilla.combined.data.State Mechanization.semantics.vanilla.combined.PlusSemantics.
Require Import Mechanization.semantics.vanilla.symbolic.data.Values.
Require Import Mechanization.semantics.common.data.Base Mechanization.proofs.common.lib Mechanization.proofs.common.operations.CommonOperations.
Require Import Mechanization.proofs.vanilla.combined.PlusSemantics.
Require Import Mechanization.proofs.vanilla.symbolic.operations.ValueOperations.
Require Import Mechanization.proofs.vanilla.simulation.reorg.ReorgReorder.
Require Import Mechanization.proofs.vanilla.simulation.reorg.ReorgMove.
Require Import Mechanization.proofs.vanilla.simulation.reorg.ReorgReborrowMut.
Require Import Mechanization.proofs.vanilla.simulation.reorg.ReorgToAbs.
Import ListNotations.

Lemma al_nolocs_bor x m l : val_has_no_locs x -> state_contains_shr_bor l (add_last x m) -> state_contains_shr_bor l m.
Proof.
  intros Hn H; inversion H as [? ? fp v Hf Hs]; subst; destruct (al_fp_inv _ _ _ _ Hf) as [[_ Hd] | [_ Hf']].
  - exfalso; inversion Hs; subst; exact (Hn l (VCL _ _ _ _ Hd (IsShrBor _ _))).
  - exact (SCSB _ _ _ _ Hf' Hs).
Qed.

Lemma al_shr_loan x m l : state_contains_shr_loan l m -> state_contains_shr_loan l (add_last x m).
Proof. intro H; inversion H as [? ? fp v Hf Hs]; subst; exact (SCSL _ _ _ _ (al_fp _ _ _ _ Hf) Hs). Qed.

Lemma al_lift x m m' : val_has_no_locs x -> env_reorg m m' -> env_reorg (add_last x m) (add_last x m').
Proof.
  intros Hn Hr; destruct Hr as [l w pi o o' Hnb Hg | o o' fp l t Hnbv Hna Hf Hl Hu
                 | o o1 o2 fp owner l w t Hnbv Hna Hf Hnl Hu Hg Hty
                 | a res hd tl an fr He].
  - exact (ReorgEndShrLoan l w pi _ _ (fun Hc => Hnb (al_nolocs_bor _ _ _ Hn Hc)) (al_up_give_back _ _ _ _ _ _ Hg)).
  - exact (ReorgEndShrBor _ _ fp l t Hnbv Hna (al_fp _ _ _ _ Hf) (al_shr_loan _ _ _ Hl) (al_up_updates _ _ _ _ _ Hu)).
  - exact (ReorgEndMutBor _ _ _ fp owner l w t Hnbv Hna (al_fp _ _ _ _ Hf) Hnl (al_up_updates _ _ _ _ _ Hu) (al_up_give_back _ _ _ _ _ _ Hg) Hty).
  - unfold add_last; cbn [frames anons abs]; rewrite <- app_assoc; exact (ReorgEndAbstraction _ _ _ _ _ _ He).
Qed.

Lemma al_lift_runs x m out : val_has_no_locs x -> runs m out -> runs (add_last x m) (add_last x out).
Proof.
  intros Hn; induction 1 as [m m' H | m | m k out _ IH1 _ IH2]; [apply rt_step, al_lift; assumption | apply rt_refl | exact (rt_trans _ _ _ _ _ IH1 IH2)].
Qed.

Lemma al_junk_le x m : val_has_no_locs x -> le_sharp (add_last x m) m.
Proof.
  intro Hn; destruct m as [fr an ab]; unfold add_last; cbn [frames anons abs].
  eapply rt_trans; [apply rt_step, LePermAnons, Permutation_sym, Permutation_cons_append |].
  apply rt_step; exact (LeToAbs fr x an ab [] (SymbolicSemantics.ToAbsEmpty _ Hn)).
Qed.

Lemma left_junk_answers x m : val_has_no_locs x -> answers (add_last x m) m.
Proof. intros Hn out Hr; exists (add_last x out); split; [exact (al_lift_runs _ _ _ Hn Hr) | exact (al_junk_le _ _ Hn)]. Qed.
