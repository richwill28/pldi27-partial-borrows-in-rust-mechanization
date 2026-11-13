(*! Aeneas tests/src/no_nested_borrows.rs, commit 88e5db37:
    test_shared_borrow_bool1, copy_int and test_copy_int.

    Types, Rust -> LLBC:
    - [bool] -> [tbool = TSum TUnit TUnit]: [false] is [Left], [true] is
      [Right];
    - [u32], [i32] -> [tbool]: [false] is [0], [true] is [1];
    - [&bool], [&i32] -> [tshr_b = TRef TShr tbool].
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

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/no_nested_borrows.rs#L410-L419

     pub fn test_shared_borrow_bool1(b: bool) -> u32 {
         // Create a shared borrow of b
         let _pb = &b;
         // Match on b
         if b {
             0
         } else {
             1
         }
     }

   Variables, Rust -> LLBC: [b] is [InVar]; [_pb] is [LocVar]; the result
   is [RetVar]. *)
Definition test_shared_borrow_bool1 : fndecl := {|
  name := "test_shared_borrow_bool1";
  arg := tbool; local := tshr_b; ret := tbool;
  body := block [
    (* let _pb = &b; *)
    $( locv ) ::= RvRefShr $( inv );
    (* if b { 0 } else { 1 } *)
    IF $( inv ) THEN ($( retv ) ::= RvOp op_false)
    ELSE ($( retv ) ::= RvOp op_true);
    SRet]
|}.

Lemma test_shared_borrow_bool1_checks (pr : program) :
  borrow_checks pr test_shared_borrow_bool1.
Proof.
  borrow_check.
Qed.

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/no_nested_borrows.rs#L128-L130

     pub fn copy_int(x: i32) -> i32 {
         x
     }

   Variables, Rust -> LLBC: [x] is [InVar]; the result is [RetVar].  [x] is
   at its last use, so it is moved. *)
Definition copy_int : fndecl := {|
  name := "copy_int";
  arg := tbool; local := TUnit; ret := tbool;
  body := block [
    (* x *)
    $( retv ) ::= RvOp (OpMove $( inv ));
    SRet]
|}.

Lemma copy_int_checks (pr : program) : borrow_checks pr copy_int.
Proof.
  borrow_check.
Qed.

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/no_nested_borrows.rs#L156-L164

     pub fn test_copy_int() {
         let x = 0;
         let px = &x;
         let y = copy_int(x);
         assert!( *px == y);
         // drop(z)
         assert!(x == 1);
         assert!(y == 0);
     }

   Variables, Rust -> LLBC: [x] is projection 0 of [LocVar]; [px] is
   projection 0 of projection 0 of projection 1; the temporary [&x] is
   projection 1 of projection 0 of projection 1; the copy of [x] passed to
   [copy_int] is projection 0 of projection 1 of projection 1, [y]
   projection 0 of projection 1 of it, the [bool] of each comparison
   projection 1 of projection 1 of it; the result [()] is [RetVar].  [x]
   is used again, so the argument [x] is [Prelude.copy_b(&x)].  [a == b]
   is a read of each non-constant operand, then a write of [true];
   [assert!] is a read of that [bool]. *)
Definition test_copy_int : fndecl := {|
  name := "test_copy_int";
  arg := TUnit; local := TPair tbool (TPair (TPair tshr_b tshr_b) (TPair tbool (TPair tbool tbool)));
  ret := TUnit;
  body := block [
    (* let x = 0; *)
    $( locv . 0 ) ::= RvOp op_false;
    (* let px = &x; *)
    $( locv . 1 . 0 . 0 ) ::= RvRefShr $( locv . 0 );
    (* let y = copy_int(x); *)
    $( locv . 1 . 0 . 1 ) ::= RvRefShr $( locv . 0 );
    SCall $( locv . 1 . 1 . 0 ) "copy_b" (OpMove $( locv . 1 . 0 . 1 ));
    SCall $( locv . 1 . 1 . 1 . 0 ) "copy_int" (OpMove $( locv . 1 . 1 . 0 ));
    (* assert!( *px == y); *)
    read $( *[locv . 1 . 0 . 0] );
    read $( locv . 1 . 1 . 1 . 0 );
    $( locv . 1 . 1 . 1 . 1 ) ::= RvOp op_true;
    read $( locv . 1 . 1 . 1 . 1 );
    (* assert!(x == 1); *)
    read $( locv . 0 );
    $( locv . 1 . 1 . 1 . 1 ) ::= RvOp op_true;
    read $( locv . 1 . 1 . 1 . 1 );
    (* assert!(y == 0); *)
    read $( locv . 1 . 1 . 1 . 0 );
    $( locv . 1 . 1 . 1 . 1 ) ::= RvOp op_true;
    read $( locv . 1 . 1 . 1 . 1 );
    $( retv ) ::= RvOp OpUnit;
    SRet]
|}.

Lemma test_copy_int_checks (pr : program)(Hc : In ("copy_b", copy_b) pr)
    (Hi : In ("copy_int", copy_int) pr) :
  borrow_checks pr test_copy_int.
Proof.
  borrow_check.
Qed.
