(*! Aeneas tests/src/rename_attribute.rs, commit 88e5db37: factorial;
    tests/src/tutorial/src/lib.rs: even, odd and max.

    Types, Rust -> LLBC:
    - [u64], [u32], [usize] -> [tbool]: an integer is its lowest bit, [0]
      is [false], [1] is [true];
    - [bool] -> [tbool = TSum TUnit TUnit]: [false] is [Left], [true] is
      [Right];
    - two arguments [(x, y)] are one pair: [x] is projection 0, [y]
      projection 1 of [InVar].
    A comparison reads its operands, then writes its [bool] by a match on
    its first operand, so that both branches of the [if] that tests it are
    reached: [n <= 1] and [i == 0] are [true] when the operand is [0] and
    [false] when it is [1]; [x > y] is [true] when [x] is [1].  [+], [-]
    and [*] are [Prelude]'s [checked_add], [checked_sub] and
    [checked_mul_u], the constant operand [1] computed into a temporary
    first.  The recursive calls stay calls, through the callee's signature.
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

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/rename_attribute.rs#L57-L63

     fn factorial(n: u64) -> u64 {
         if n <= 1 {
             1
         } else {
             return n * factorial(n - 1);
         }
     }

   Variables, Rust -> LLBC: [n] is [InVar]; the [bool] [n <= 1] is
   projection 0 of [LocVar], the constant [1] of [n - 1] projection 0 of
   projection 1, [n - 1] projection 0 of projection 1 of projection 1, the
   result of [factorial(n - 1)] projection 1 of projection 1 of projection
   1; the result is [RetVar]. *)
Definition factorial : fndecl := {|
  name := "factorial";
  arg := tbool; local := TPair tbool (TPair tbool (TPair tbool tbool)); ret := tbool;
  body := block [
    (* if n <= 1 { *)
    read $( inv );
    SMatch $( inv ) ($( locv . 0 ) ::= RvOp op_true) ($( locv . 0 ) ::= RvOp op_false);
    IF $( locv . 0 )
    THEN
      (* 1 *)
      ($( retv ) ::= RvOp op_true)
    ELSE
      (* return n * factorial(n - 1); *)
      (block [
        $( locv . 1 . 0 ) ::= RvOp op_true;
        checked_sub $( locv . 1 . 1 . 0 ) $( inv ) $( locv . 1 . 0 );
        SCall $( locv . 1 . 1 . 1 ) "factorial" (OpMove $( locv . 1 . 1 . 0 ));
        checked_mul_u $( retv ) $( inv ) $( locv . 1 . 1 . 1 );
        SRet]);
    SRet]
|}.

Lemma factorial_checks (pr : program)(Hf : In ("factorial", factorial) pr) :
  borrow_checks pr factorial.
Proof.
  borrow_check.
Qed.

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/tutorial/src/lib.rs#L85-L92

     pub fn even(i : u32) -> bool {
         if i == 0 {
             true
         }
         else {
             odd(i - 1)
         }
     }

   Variables, Rust -> LLBC: [i] is [InVar]; the [bool] [i == 0] is
   projection 0 of [LocVar], the constant [1] of [i - 1] projection 0 of
   projection 1, [i - 1] projection 1 of projection 1; the result is
   [RetVar]. *)
Definition even : fndecl := {|
  name := "even";
  arg := tbool; local := TPair tbool (TPair tbool tbool); ret := tbool;
  body := block [
    (* if i == 0 { *)
    read $( inv );
    SMatch $( inv ) ($( locv . 0 ) ::= RvOp op_true) ($( locv . 0 ) ::= RvOp op_false);
    IF $( locv . 0 )
    THEN
      (* true *)
      ($( retv ) ::= RvOp op_true)
    ELSE
      (* odd(i - 1) *)
      (block [
        $( locv . 1 . 0 ) ::= RvOp op_true;
        checked_sub $( locv . 1 . 1 ) $( inv ) $( locv . 1 . 0 );
        SCall $( retv ) "odd" (OpMove $( locv . 1 . 1 ))]);
    SRet]
|}.

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/tutorial/src/lib.rs#L94-L101

     pub fn odd(i : u32) -> bool {
         if i == 0 {
             false
         }
         else {
             even(i - 1)
         }
     }

   Variables as in [even]. *)
Definition odd : fndecl := {|
  name := "odd";
  arg := tbool; local := TPair tbool (TPair tbool tbool); ret := tbool;
  body := block [
    (* if i == 0 { *)
    read $( inv );
    SMatch $( inv ) ($( locv . 0 ) ::= RvOp op_true) ($( locv . 0 ) ::= RvOp op_false);
    IF $( locv . 0 )
    THEN
      (* false *)
      ($( retv ) ::= RvOp op_false)
    ELSE
      (* even(i - 1) *)
      (block [
        $( locv . 1 . 0 ) ::= RvOp op_true;
        checked_sub $( locv . 1 . 1 ) $( inv ) $( locv . 1 . 0 );
        SCall $( retv ) "even" (OpMove $( locv . 1 . 1 ))]);
    SRet]
|}.

Lemma even_checks (pr : program)(Ho : In ("odd", odd) pr) :
  borrow_checks pr even.
Proof.
  borrow_check.
Qed.

Lemma odd_checks (pr : program)(He : In ("even", even) pr) :
  borrow_checks pr odd.
Proof.
  borrow_check.
Qed.

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/tutorial/src/lib.rs#L201-L203

     fn max(x : usize, y : usize) -> usize {
         if x > y { x } else { y }
     }

   Variables, Rust -> LLBC: [x] is projection 0, [y] projection 1 of
   [InVar]; the [bool] [x > y] is [LocVar]; the result is [RetVar].  [x]
   and [y] are moved at their last use. *)
Definition max : fndecl := {|
  name := "max";
  arg := TPair tbool tbool; local := tbool; ret := tbool;
  body := block [
    (* if x > y { x } else { y } *)
    read $( inv . 0 );
    read $( inv . 1 );
    SMatch $( inv . 0 ) ($( locv ) ::= RvOp op_false) ($( locv ) ::= RvOp op_true);
    IF $( locv )
    THEN ($( retv ) ::= RvOp (OpMove $( inv . 0 )))
    ELSE ($( retv ) ::= RvOp (OpMove $( inv . 1 )));
    SRet]
|}.

Lemma max_checks (pr : program) : borrow_checks pr max.
Proof.
  borrow_check.
Qed.
