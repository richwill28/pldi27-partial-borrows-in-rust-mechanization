(*! Aeneas tests/src/no_nested_borrows.rs, commit 88e5db37:
    test_shared_borrow_bool2, with reads through the borrow, a reborrow and
    a write added; statements not in the source are marked [added] in the
    body.

    Types, Rust -> LLBC:
    - [bool] -> [tbool = TSum TUnit TUnit]: [false] is [Left], [true] is
      [Right];
    - [&bool] -> [tshr_b = TRef TShr tbool];
    - the result [u32] -> [tbool].
*)

Require Import Mechanization.semantics.vanilla.symbolic.data.State.
Require Import Mechanization.semantics.vanilla.symbolic.data.Values.
Require Import Mechanization.proofs.vanilla.symbolic.operations.ValueOperations.
Require Import Mechanization.semantics.vanilla.symbolic.SymbolicSemantics.
Require Import Mechanization.examples.vanilla.kit.CheckKit.
Require Import Mechanization.examples.vanilla.kit.ExitSolver.
Require Import Mechanization.examples.vanilla.kit.Signatures.
Require Import Mechanization.examples.vanilla.kit.BodyKit.
Require Import Mechanization.examples.vanilla.Prelude.
Require Import Mechanization.syntax.vanilla.Syntax Mechanization.semantics.common.operations.CommonOperations Mechanization.semantics.vanilla.common.operations.VanillaOperations.
Require Import Mechanization.semantics.common.data.Base Mechanization.proofs.common.lib Mechanization.proofs.common.operations.CommonOperations.

From Stdlib Require Import List String.
Import ListNotations.
Open Scope string_scope.

Definition tshr_b : ty := TRef TShr tbool.

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/no_nested_borrows.rs#L423-L432

     pub fn test_shared_borrow_bool2() -> u32 {
         let b = true;
         // Create a shared borrow of b
         let _pb = &b;
         // Match on b
         if b {
             0
         } else {
             1
         }
     }

   Variables, Rust -> LLBC: [b] is [RetVar], and the function returns it in
   place of [0] or [1]; [_pb] is projection 0 of [LocVar]; the added [s]
   is projection 1 of [LocVar].  The branches of [if b] are dropped. *)
Definition test_shared_borrow_bool2 : fndecl := {|
  name := "test_shared_borrow_bool2";
  arg := TUnit; local := TPair tshr_b tshr_b; ret := tbool;
  body := block [
    (* let b = true; *)
    $( retv ) ::= RvOp op_true;
    (* let _pb = &b; *)
    $( locv . 0 ) ::= RvRefShr $( retv );
    (* added: assert!( *_pb); *)
    read $( *[locv . 0] );
    (* if b *)
    IF $( retv ) THEN SNil ELSE SNil;
    (* added: let s = &*_pb; *)
    $( locv . 1 ) ::= RvRefShr $( *[locv . 0] );
    (* added: assert!( *s); *)
    read $( *[locv . 1] );
    (* added: b = false; *)
    $( retv ) ::= RvOp op_false;
    SRet]
|}.

Lemma test_shared_borrow_bool2_checks (pr : program) : borrow_checks pr test_shared_borrow_bool2.
Proof.
  borrow_check.
Qed.
