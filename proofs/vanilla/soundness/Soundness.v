From Stdlib Require Import Relations.Relation_Operators.
Require Import Mechanization.semantics.vanilla.combined.data.State Mechanization.semantics.vanilla.combined.PlusSemantics.
Require Import Mechanization.semantics.vanilla.symbolic.data.Values.
Require Import Mechanization.semantics.vanilla.symbolic.operations.ValueOperations.
Require Import Mechanization.semantics.vanilla.combined.PlusSemantics.
Require Import Mechanization.proofs.vanilla.spec.Translation.
Require Import Mechanization.proofs.vanilla.invariants.VanillaWF.
Require Mechanization.proofs.vanilla.soundness.SoundnessPlus.
Require Import Mechanization.proofs.vanilla.spec.StateWF.
Require Import Mechanization.proofs.vanilla.invariants.Endpoints.
Require Import Mechanization.proofs.vanilla.invariants.StateWFPreservation.
Require Import Mechanization.proofs.vanilla.simulation.ResultRefinement.
Require Mechanization.proofs.vanilla.simulation.SimulationPlus.
Require Mechanization.proofs.vanilla.stability.Stability.
Require Mechanization.semantics.vanilla.concrete.BCSemantics Mechanization.semantics.vanilla.concrete.operations.ValueOperations.
Require Mechanization.semantics.vanilla.concrete.data.Values Mechanization.semantics.vanilla.concrete.operations.ValueOperations.
Require Mechanization.semantics.vanilla.symbolic.data.Values.
Require Mechanization.semantics.vanilla.symbolic.data.State.
Module SymState := Mechanization.semantics.vanilla.symbolic.data.State.
Module BCState := Mechanization.semantics.vanilla.concrete.data.State.
Module BCData := Mechanization.semantics.vanilla.concrete.data.SemanticsData.
Require Mechanization.semantics.vanilla.symbolic.SymbolicSemantics.
Require Import Mechanization.syntax.vanilla.Syntax Mechanization.semantics.common.operations.CommonOperations Mechanization.semantics.vanilla.common.operations.VanillaOperations.
Require Import Mechanization.semantics.common.data.Base Mechanization.proofs.common.lib Mechanization.proofs.common.operations.CommonOperations.


From Stdlib Require Import List.
From Stdlib Require Import Basics.
Require Import Stdlib.Strings.String.
Import ListNotations.
From Stdlib Require Import Lia.
From Stdlib Require Import Arith.
From Stdlib Require Import FunctionalExtensionality.
Require Import Mechanization.proofs.vanilla.combined.PlusSemantics.
Require Mechanization.proofs.vanilla.invariants.ToCombined.
Require Import Mechanization.proofs.vanilla.spec.Soundness.
Import Mechanization.proofs.vanilla.invariants.ToCombined.

(* Analogue of Theorem 7 from thesis *)
Theorem borrow_check_soundness
  (p : program)
  (o : BCState.state)
  (n : nat)
  (osharp : SymState.state)
  (le : le_sharp (to_combined o) (sharp_to_combined osharp))
  (wf : StateWF.state_wf (to_combined o))
  (s : stmt)(ssharp : list (res * SymState.state))
  (borrow_checks :
    forall f fdecl, In (f, fdecl) p -> SymbolicSemantics.borrow_checks p fdecl)
  (s_evals_sharp : SymbolicSemantics.stmt_evals p osharp s ssharp):
  exists (r : BCData.stmt_res),
    BCSemantics.stmt_evals p o s n r /\ (
      r = BCData.NoFuel \/ (* Either statement loops *)
      (exists o1,
        r = BCData.Finished RPanic o1) \/ (* Or panics *)
      (exists rt o1 o1sharp,  (* or it terminates and refines some symbolic state *)
        r = BCData.Finished rt o1 /\
        (rt = RUnit \/ rt = RRet) /\
        le_sharp (to_combined o1) (sharp_to_combined o1sharp) /\
        In (rt, o1sharp) ssharp
      )).
Proof.
  destruct (SoundnessPlus.borrow_check_soundness_plus p _ n _ le wf s _ borrow_checks s_evals_sharp) as [rplus [Hplus Href]].
  destruct (Stability.llbc_stability _ _ _ _ _ Hplus) as [r [-> Hr]].
  destruct Hr as [[-> Hbc] | (rt & o'plus & -> & o' & <- & Hbc)].
  - exists BCData.NoFuel; split; [exact Hbc | left; reflexivity].
  - exists (BCData.Finished rt o'); split; [exact Hbc | right].
    destruct (Href _ (or_introl eq_refl)) as [E | [[o1 E] | (r & o1 & o1sharp & E & Hr & Hle1 & Hin)]];
      [discriminate | injection E as -> _; left; eexists; reflexivity |].
    injection E as -> <-; right; exists r, o', o1sharp; tauto.
Qed.

Require Mechanization.proofs.vanilla.symbolic.operations.ValueOperations.
Module VP := Mechanization.proofs.vanilla.symbolic.operations.ValueOperations.

Local Open Scope string.

(** A program whose functions all pass the borrow check does not get stuck
    from [main_init]. *)
Theorem main_runs (p : program)(localty : ty)(body : stmt)(n : nat)
  (main_in : In ("main",
                 {| name := "main"; arg := TUnit; local := localty;
                    ret := TUnit; body := body |}) p)
  (all_check : forall f fdecl, In (f, fdecl) p -> SymbolicSemantics.borrow_checks p fdecl) :
  exists r,
    BCSemantics.stmt_evals p (main_init localty) body n r /\
    (r = BCData.NoFuel \/
     exists res o1, (res = RPanic \/ res = RRet) /\ r = BCData.Finished res o1).
Proof.
  specialize (all_check _ _ main_in) as main_checks.
  destruct main_checks as (o0 & o1 & s_sharp & Hinit & evals & refines).
  inversion Hinit as [fd a_ext v a_in v_out a_sig Hie Hia Hia_out E0 E1]; subst; simpl in *.
  assert (Hext : a_ext = []) by (inversion Hie; reflexivity).
  destruct Hia as [a_out [Hpo [_ Hain]]].
  assert (Hv : v = VSymbolic TUnit /\ a_out = []).
  1:{ inversion Hpo; subst; split; reflexivity. }
  destruct Hv; subst.
  assert (le : le_sharp (to_combined (main_init localty))
                        (sharp_to_combined {| SymState.vars := {| SymState.inv := VSymbolic TUnit;
                                                                  SymState.locv := bot_of localty;
                                                                  SymState.retv := bot_of TUnit |};
                                              SymState.anons := []; SymState.abs := [[]] |})).
  1:{ unfold to_combined, main_init, to_combined_frame; cbn [map BCState.frames BCState.anons BCState.locv BCState.inv BCState.retv]; rewrite Mechanization.proofs.vanilla.stability.Stability.to_combined_bot_of.
      eapply rt_trans.
      1:{ eapply rt_step; eapply LeToSymbolic with (fp := (Inframes 0 InVar, []))(v := VUnit).
          - exists VUnit; split; [reflexivity | constructor].
          - exists VUnit, (VSymbolic TUnit); split; [reflexivity|]; split; [constructor; reflexivity|].
            eapply StateSetFrames with (n := 0); [reflexivity|].
            eapply LUpd with (l_hd := []); reflexivity.
          - intros l Q; inversion Q; subst. inversion H; subst. inversion H0.
          - intros [dp [t Q]]; inversion Q.
          - intros [dp [t Q]]; inversion Q.
          - intros ? ? E; discriminate E. }
      cbn. apply rt_step; apply LeEmptyAbs. }
  assert (o_wf : StateWF.loans_wf (to_combined (main_init localty))).
  1:{ unfold to_combined, main_init, to_combined_frame; cbn [map BCState.frames BCState.anons BCState.locv BCState.inv BCState.retv]; rewrite Mechanization.proofs.vanilla.stability.Stability.to_combined_bot_of; split.
      - intros w dp l u Hw Hd; unfold state_vals in Hw; simpl in Hw; destruct Hw as [<- | [<- | [<- | []]]];
          first [exfalso; exact (VP.bot_of_no_shr_loans _ _ _ _ Hd) | inversion Hd].
      - intros w dp l u Hw Hd; unfold state_vals in Hw; simpl in Hw; destruct Hw as [<- | [<- | [<- | []]]];
          first [exfalso; exact (VP.bot_of_no_shr_loans _ _ _ _ Hd) | inversion Hd]. }
  assert (o_bpw : bots_plain (to_combined (main_init localty))).
  1:{ unfold to_combined, main_init, to_combined_frame; cbn [map BCState.frames BCState.anons BCState.locv BCState.inv BCState.retv]; rewrite Mechanization.proofs.vanilla.stability.Stability.to_combined_bot_of.
      intros w Hw; unfold state_vals in Hw; simpl in Hw; destruct Hw as [<- | [<- | [<- | []]]];
        [apply bot_of_plain | apply bot_plain_leaf; exact I | apply bot_plain_leaf; exact I]. }
  assert (o_own : own (state_eps (to_combined (main_init localty)))).
  1:{ unfold state_eps, state_vals, to_combined, main_init, to_combined_frame; simpl.
      rewrite Mechanization.proofs.vanilla.stability.Stability.to_combined_bot_of, bot_of_eps; simpl; apply own_nil. }
  destruct (own_labels _ o_own) as [o_ul [o_kd o_mb]].
  assert (o_sb : shr_bors_have_loans (to_combined (main_init localty))).
  1:{ unfold to_combined, main_init, to_combined_frame; cbn [map BCState.frames BCState.anons BCState.locv BCState.inv BCState.retv]; rewrite Mechanization.proofs.vanilla.stability.Stability.to_combined_bot_of.
      intros w dp l t Hw Hd; unfold state_vals in Hw; simpl in Hw; destruct Hw as [<- | [<- | [<- | []]]];
        first [exfalso; exact (VP.bot_of_not_sbor _ _ _ _ Hd) | inversion Hd]. }
  assert (wf : StateWF.state_wf (to_combined (main_init localty)))
    by (constructor; first [assumption | apply to_combined_ignored_wf | apply to_combined_sym_pair_free
                            | apply to_combined_abs_locs_wf]).
  destruct (borrow_check_soundness p _ n _ le wf body s_sharp all_check evals)
    as [r [bc_evals outcome]].
  exists r; split; [exact bc_evals|].
  destruct outcome as [-> | [[o1 ->] | [rt [o1 [o1sharp [-> [_ [_ Hin]]]]]]]].
  - left; reflexivity.
  - right; exists RPanic, o1; split; [left|]; reflexivity.
  - right; exists rt, o1; split; [|reflexivity].
    specialize (refines (rt, o1sharp) Hin); simpl in refines.
    destruct refines as [-> | [-> _]]; [left | right]; reflexivity.
Qed.

Close Scope string.
