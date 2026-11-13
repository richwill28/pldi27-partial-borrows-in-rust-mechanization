(*! Aeneas tests/src/no_nested_borrows.rs, commit 88e5db37: choose_test, and
    the callee choose ([Prelude.choose]).

    https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/no_nested_borrows.rs#L191-L197

    pub fn choose<'a, T>(b: bool, x: &'a mut T, y: &'a mut T) -> &'a mut T {
        if b {
            x
        } else {
            y
        }
    }

    Types, Rust -> LLBC:
    - [i32] -> [tbool]: [false] is [0]; a value written by [+= 1] is [true];
    - [&mut i32] -> [tref_b = TRef TMut tbool];
    - [choose]'s three arguments are one pair [(b, (x, y))], [T] is [i32].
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

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/no_nested_borrows.rs#L199-L208

     pub fn choose_test() {
         let mut x = 0;
         let mut y = 0;
         let z = choose(true, &mut x, &mut y);
         *z += 1;
         assert!( *z == 1);
         // drop(z)
         assert!(x == 1);
         assert!(y == 0);
     }

   Variables, Rust -> LLBC: [x] is projection 0 of projection 0 of
   [LocVar], [y] projection 0 of projection 1; the temporaries [&mut x] and
   [&mut y] are projections 1 of those; [z] is projection 1 of projection 1
   of [LocVar]; [RetVar] holds the [()] result.  [ *z += 1] is a read of
   [ *z], then a write of [true]. *)
Definition choose_test : fndecl := {|
  name := "choose_test";
  arg := TUnit; local := TPair (TPair tbool tbool) (TPair (TPair tref_b tref_b) tref_b);
  ret := TUnit;
  body := block [
    (* let mut x = 0; *)
    $( locv . 0 . 0 ) ::= RvOp op_false;
    (* let mut y = 0; *)
    $( locv . 0 . 1 ) ::= RvOp op_false;
    (* let z = choose(true, &mut x, &mut y); *)
    $( locv . 1 . 0 . 0 ) ::= RvRefMut $( locv . 0 . 0 );
    $( locv . 1 . 0 . 1 ) ::= RvRefMut $( locv . 0 . 1 );
    SCall $( locv . 1 . 1 ) "choose"
      (OpPair op_true (OpPair (OpMove $( locv . 1 . 0 . 0 ))
                              (OpMove $( locv . 1 . 0 . 1 ))));
    (* *z += 1; *)
    read $( *[locv . 1 . 1] );
    $( *[locv . 1 . 1] ) ::= RvOp op_true;
    (* assert!( *z == 1); *)
    read $( *[locv . 1 . 1] );
    (* assert!(x == 1); *)
    read $( locv . 0 . 0 );
    (* assert!(y == 0); *)
    read $( locv . 0 . 1 );
    $( retv ) ::= RvOp OpUnit;
    SRet]
|}.

Lemma choose_test_checks (pr : program)(Hchoose : In ("choose", choose) pr) :
  borrow_checks pr choose_test.
Proof.
  borrow_check.
Qed.
