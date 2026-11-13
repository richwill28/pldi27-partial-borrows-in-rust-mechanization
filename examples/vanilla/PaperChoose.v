(*! Aeneas tests/src/paper.rs, commit 88e5db37: test_choose (section 2.2),
    and the callee choose ([Prelude.choose]).

    https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/paper.rs#L18-L24

    pub fn choose<'a, T>(b: bool, x: &'a mut T, y: &'a mut T) -> &'a mut T {
        if b {
            return x;
        } else {
            return y;
        }
    }

    [Prelude.choose] encodes no_nested_borrows.rs's [choose], whose
    branches are the tail expressions [x] and [y]; [return x] and [return y]
    encode the same way, so the body is the same.

    Types, Rust -> LLBC:
    - [i32] -> [tbool]: [false] is [0], [true] is [1];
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

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/paper.rs#L26-L34

     pub fn test_choose() {
         let mut x = 0;
         let mut y = 0;
         let z = choose(true, &mut x, &mut y);
         *z = *z + 1;
         assert!( *z == 1);
         assert!(x == 1);
         assert!(y == 0);
     }

   Variables, Rust -> LLBC: [x] is projection 0 of projection 0 of
   [LocVar], [y] projection 1 of projection 0; the temporaries [&mut x] and
   [&mut y] are projections 0 and 1 of projection 0 of projection 1; [z] is
   projection 0 of projection 1 of projection 1, the constant [1] of
   [ *z + 1] projection 0 of projection 1 of it, the [bool] of each
   comparison projection 1 of projection 1 of it; the result [()] is
   [RetVar].  [ *z = *z + 1] is [checked_add] on [ *z] and the constant.
   [a == n] is a read of [a], then a write of [true]; [assert!] is a read
   of that [bool]. *)
Definition test_choose : fndecl := {|
  name := "test_choose";
  arg := TUnit; local := TPair (TPair tbool tbool) (TPair (TPair tref_b tref_b) (TPair tref_b (TPair tbool tbool)));
  ret := TUnit;
  body := block [
    (* let mut x = 0; *)
    $( locv . 0 . 0 ) ::= RvOp op_false;
    (* let mut y = 0; *)
    $( locv . 0 . 1 ) ::= RvOp op_false;
    (* let z = choose(true, &mut x, &mut y); *)
    $( locv . 1 . 0 . 0 ) ::= RvRefMut $( locv . 0 . 0 );
    $( locv . 1 . 0 . 1 ) ::= RvRefMut $( locv . 0 . 1 );
    SCall $( locv . 1 . 1 . 0 ) "choose"
      (OpPair op_true (OpPair (OpMove $( locv . 1 . 0 . 0 ))
                              (OpMove $( locv . 1 . 0 . 1 ))));
    (* *z = *z + 1; *)
    $( locv . 1 . 1 . 1 . 0 ) ::= RvOp op_true;
    checked_add $( *[locv . 1 . 1 . 0] ) $( *[locv . 1 . 1 . 0] ) $( locv . 1 . 1 . 1 . 0 );
    (* assert!( *z == 1); *)
    read $( *[locv . 1 . 1 . 0] );
    $( locv . 1 . 1 . 1 . 1 ) ::= RvOp op_true;
    read $( locv . 1 . 1 . 1 . 1 );
    (* assert!(x == 1); *)
    read $( locv . 0 . 0 );
    $( locv . 1 . 1 . 1 . 1 ) ::= RvOp op_true;
    read $( locv . 1 . 1 . 1 . 1 );
    (* assert!(y == 0); *)
    read $( locv . 0 . 1 );
    $( locv . 1 . 1 . 1 . 1 ) ::= RvOp op_true;
    read $( locv . 1 . 1 . 1 . 1 );
    $( retv ) ::= RvOp OpUnit;
    SRet]
|}.

Lemma test_choose_checks (pr : program)(Hchoose : In ("choose", choose) pr) :
  borrow_checks pr test_choose.
Proof.
  borrow_check.
  (* [k_match] leaves the shared-loan label [l] of [EMatchRight] unset on
     the two matches of [checked_add] on the constant. *)
Qed.
