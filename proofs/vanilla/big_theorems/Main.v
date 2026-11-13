Require Import Mechanization.semantics.vanilla.combined.data.State Mechanization.semantics.vanilla.combined.PlusSemantics.
Require Import Mechanization.semantics.vanilla.combined.PlusSemantics.
Require Import Mechanization.proofs.vanilla.spec.Translation.
Require Mechanization.proofs.vanilla.spec.StateWF.
Module StateWF := Mechanization.proofs.vanilla.spec.StateWF.
Require Import Mechanization.proofs.vanilla.spec.Soundness.
Require Mechanization.proofs.vanilla.soundness.Soundness.
Require Mechanization.semantics.vanilla.concrete.BCSemantics Mechanization.semantics.vanilla.concrete.operations.ValueOperations.
Require Mechanization.semantics.vanilla.symbolic.data.State.
Require Mechanization.semantics.vanilla.symbolic.SymbolicSemantics.
Module SymState := Mechanization.semantics.vanilla.symbolic.data.State.
Module BCState := Mechanization.semantics.vanilla.concrete.data.State.
Module BCData := Mechanization.semantics.vanilla.concrete.data.SemanticsData.
Require Import Mechanization.syntax.vanilla.Syntax Mechanization.semantics.common.operations.CommonOperations Mechanization.semantics.vanilla.common.operations.VanillaOperations.
Require Import Mechanization.semantics.common.data.Base Mechanization.proofs.common.lib Mechanization.proofs.common.operations.CommonOperations.
From Stdlib Require Import List String.
Import ListNotations.

(** The results about the vanilla semantics.  The steps they rest on are
    proved in their own folders: [eval_preserves_leq] in
    [simulation/SimulationPlus.v], [llbc_stability] in
    [stability/Stability.v], [borrow_check_soundness_plus] in
    [soundness/SoundnessPlus.v]. *)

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
Proof. exact (Mechanization.proofs.vanilla.soundness.Soundness.borrow_check_soundness p o n osharp le wf s ssharp borrow_checks s_evals_sharp). Qed.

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
Proof. exact (Mechanization.proofs.vanilla.soundness.Soundness.main_runs p localty body n main_in all_check). Qed.

Close Scope string.
