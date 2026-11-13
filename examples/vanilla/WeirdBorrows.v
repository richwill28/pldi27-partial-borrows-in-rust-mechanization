(*! Aeneas tests/src/no_nested_borrows.rs, commit 88e5db37:
    test_weird_borrows1, followed by two added statements.

    Types, Rust -> LLBC:
    - [i32] -> [tbool]: [false] is [0], [true] is [1];
    - [&mut i32] -> [tref_b = TRef TMut tbool].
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

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/no_nested_borrows.rs#L393-L401

     pub fn test_weird_borrows1() {
         let mut x = 0;
         let mut px = &mut x;
         // Context:
         // x -> [l0]
         // px -> &mut l0 (0:i32)

         px = &mut ( *px);
     }

   Variables, Rust -> LLBC: [x] is [RetVar], and the function returns it
   (Rust returns [()]); [px] is [LocVar].  Added after line 400:
   [ *px = 1; assert!(x == 1);]. *)
Definition test_weird_borrows1 : fndecl := {|
  name := "test_weird_borrows1";
  arg := TUnit; local := tref_b; ret := tbool;
  body := block [
    (* let mut x = 0; *)
    $( retv ) ::= RvOp op_false;
    (* let mut px = &mut x; *)
    $( locv ) ::= RvRefMut $( retv );
    (* px = &mut ( *px); *)
    $( locv ) ::= RvRefMut $( *locv );
    (* added: *px = 1; *)
    $( *locv ) ::= RvOp op_true;
    (* added: assert!(x == 1); *)
    read $( retv );
    SRet]
|}.

Lemma test_weird_borrows1_checks (pr : program) : borrow_checks pr test_weird_borrows1.
Proof.
  borrow_check.
Qed.
