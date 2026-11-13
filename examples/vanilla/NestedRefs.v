(*! Aeneas tests/src/no_nested_borrows.rs, commit 88e5db37: refs_test1 and
    refs_test2.

    Types, Rust -> LLBC:
    - the integer type of [x] and [y] -> [tbool]: [0] is [false], [1] and [2]
      are [true];
    - [&mut T] -> [TRef TMut T].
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

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/no_nested_borrows.rs#L97-L106

     pub fn refs_test1() {
         let mut x = 0;
         let mut px = &mut x;
         let ppx = &mut px;
         **ppx = 1;
         // The interesting thing happening here is that the borrow of x is inside
         // the borrow of px: ending the borrow of x requires ending the borrow of
         // px first.
         assert!(x == 1);
     }

   Variables, Rust -> LLBC: [x] is [RetVar]; [px] is projection 0 of
   [LocVar], [ppx] is projection 1 of [LocVar].  The function returns [x]
   (Rust returns [()]).  [assert!(x == 1)] is a read of [x]. *)
Definition refs_test1 : fndecl := {|
  name := "refs_test1";
  arg := TUnit; local := TPair tref_b (TRef TMut tref_b); ret := tbool;
  body := block [
    (* let mut x = 0; *)
    $( retv ) ::= RvOp op_false;
    (* let mut px = &mut x; *)
    $( locv . 0 ) ::= RvRefMut $( retv );
    (* let ppx = &mut px; *)
    $( locv . 1 ) ::= RvRefMut $( locv . 0 );
    (* **ppx = 1; *)
    $( *[*[locv . 1]] ) ::= RvOp op_true;
    (* assert!(x == 1); *)
    read $( retv );
    SRet]
|}.

Lemma refs_test1_checks (pr : program) : borrow_checks pr refs_test1.
Proof.
  borrow_check.
Qed.

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/no_nested_borrows.rs#L108-L115, https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/no_nested_borrows.rs#L117, https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/no_nested_borrows.rs#L119-L120

     pub fn refs_test2() {
         let mut x = 0;
         let mut y = 1;
         let mut px = &mut x;
         let py = &mut y;
         let ppx = &mut px;
         *ppx = py;
         **ppx = 2;
         ...
         assert!(x == 0);
         ...
         assert!(y == 2);
     }

   Variables, Rust -> LLBC: [x] is projection 0 of [RetVar], [y] is
   projection 1 of [RetVar]; [px] is projection 0 of projection 0 of
   [LocVar], [py] is projection 1 of projection 0 of [LocVar], [ppx] is
   projection 1 of [LocVar].  The function returns [(x, y)] (Rust returns
   [()]).  Lines 116 and 118, [assert!( *px == 2)] and [assert!( *py == 2)],
   are dropped; each other [assert!] is a read of the compared place. *)
Definition refs_test2 : fndecl := {|
  name := "refs_test2";
  arg := TUnit; local := TPair (TPair tref_b tref_b) (TRef TMut tref_b); ret := TPair tbool tbool;
  body := block [
    (* let mut x = 0; let mut y = 1; *)
    $( retv ) ::= RvOp (OpPair op_false op_true);
    (* let mut px = &mut x; *)
    $( locv . 0 . 0 ) ::= RvRefMut $( retv . 0 );
    (* let py = &mut y; *)
    $( locv . 0 . 1 ) ::= RvRefMut $( retv . 1 );
    (* let ppx = &mut px; *)
    $( locv . 1 ) ::= RvRefMut $( locv . 0 . 0 );
    (* *ppx = py; *)
    $( *[locv . 1] ) ::= RvOp (OpMove $( locv . 0 . 1 ));
    (* **ppx = 2; *)
    $( *[*[locv . 1]] ) ::= RvOp op_true;
    (* assert!(x == 0); *)
    read $( retv . 0 );
    (* assert!(y == 2); *)
    read $( retv . 1 );
    SRet]
|}.

Lemma refs_test2_checks (pr : program) : borrow_checks pr refs_test2.
Proof.
  borrow_check.
Qed.
