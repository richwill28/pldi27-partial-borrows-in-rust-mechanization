(*! Aeneas tests/src/demo.rs, commit 88e5db37: mul2_add1, use_mul2_add1,
    i32_id and mod_add, with the callees [Prelude.u32_wrapping_sub] and
    [Prelude.u32_wrapping_add].

    Types, Rust -> LLBC:
    - [u32], [i32] -> [tbool], the one-bit integers ([Prelude.checked_add]):
      [u32] is [{0, 1}], [i32] is [{0, -1}], [false] is the bit [0] and [true]
      the bit [1]; an integer literal is its lowest bit: [0] and [16] are
      [false], [1] and [3329] are [true].

    Operations on one-bit integers:
    - [x == 0] and [x < 3329] (that is, [x < 1]) are a match on [x] that
      writes the one-bit result;
    - [x >> 16] is a read of [x], then a write of [0];
    - [3329 & x] is a match on [x] that writes the same bit.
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

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/demo.rs#L16-L18

     pub fn mul2_add1(x: u32) -> u32 {
         (x + x) + 1
     }

   Variables, Rust -> LLBC: [x] is [InVar]; the temporary [x + x] is
   projection 0 of [LocVar], the constant [1] projection 1; the result is
   [RetVar]. *)
Definition mul2_add1 : fndecl := {|
  name := "mul2_add1";
  arg := tbool; local := TPair tbool tbool; ret := tbool;
  body := block [
    (* (x + x) + 1 *)
    checked_add $( locv . 0 ) $( inv ) $( inv );
    $( locv . 1 ) ::= RvOp op_true;
    checked_add $( retv ) $( locv . 0 ) $( locv . 1 );
    SRet]
|}.

Lemma mul2_add1_checks (pr : program) : borrow_checks pr mul2_add1.
Proof.
  borrow_check.
Qed.

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/demo.rs#L20-L22

     pub fn use_mul2_add1(x: u32, y: u32) -> u32 {
         mul2_add1(x) + y
     }

   Variables, Rust -> LLBC: the arguments are one pair, [x] projection 0 of
   [InVar], [y] projection 1; the temporary [mul2_add1(x)] is [LocVar]; the
   result is [RetVar]. *)
Definition use_mul2_add1 : fndecl := {|
  name := "use_mul2_add1";
  arg := TPair tbool tbool; local := tbool; ret := tbool;
  body := block [
    (* mul2_add1(x) + y *)
    SCall $( locv ) "mul2_add1" (OpMove $( inv . 0 ));
    checked_add $( retv ) $( locv ) $( inv . 1 );
    SRet]
|}.

Lemma use_mul2_add1_checks (pr : program)(Hm : In ("mul2_add1", mul2_add1) pr) :
  borrow_checks pr use_mul2_add1.
Proof.
  borrow_check.
Qed.

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/demo.rs#L83-L89

     pub fn i32_id(i: i32) -> i32 {
         if i == 0 {
             0
         } else {
             i32_id(i - 1) + 1
         }
     }

   Variables, Rust -> LLBC: [i] is [InVar]; the temporary [i == 0] is
   projection 0 of [LocVar], the constant [1] of [i - 1] projection 0 of
   projection 1, [i - 1] projection 0 of projection 1 of projection 1,
   [i32_id(i - 1)] projection 0 of projection 1 of projection 1 of
   projection 1, the constant [1] of [... + 1] projection 1 of projection 1
   of projection 1 of projection 1; the result is [RetVar]. *)
Definition i32_id : fndecl := {|
  name := "i32_id";
  arg := tbool; local := TPair tbool (TPair tbool (TPair tbool (TPair tbool tbool)));
  ret := tbool;
  body := block [
    (* if i == 0 { *)
    IF $( inv ) THEN ($( locv . 0 ) ::= RvOp op_false) ELSE ($( locv . 0 ) ::= RvOp op_true);
    IF $( locv . 0 )
    (* 0 *)
    THEN ($( retv ) ::= RvOp op_false)
    (* } else { *)
    (*     i32_id(i - 1) + 1 *)
    ELSE (block [
      $( locv . 1 . 0 ) ::= RvOp op_true;
      checked_sub $( locv . 1 . 1 . 0 ) $( inv ) $( locv . 1 . 0 );
      SCall $( locv . 1 . 1 . 1 . 0 ) "i32_id" (OpMove $( locv . 1 . 1 . 0 ));
      $( locv . 1 . 1 . 1 . 1 ) ::= RvOp op_true;
      checked_add $( retv ) $( locv . 1 . 1 . 1 . 0 ) $( locv . 1 . 1 . 1 . 1 )]);
    (* } *)
    SRet]
|}.

Lemma i32_id_checks (pr : program)(Hi : In ("i32_id", i32_id) pr) :
  borrow_checks pr i32_id.
Proof.
  borrow_check.
Qed.

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/demo.rs#L117-L125

     fn mod_add(a: u32, b: u32) -> u32 {
         assert!(a < 3329);
         assert!(b < 3329);
         let sum = a + b; // 0 <= a + b <= 2 * 3329
         let res = sum.wrapping_sub(3329);
         let mask = res >> 16; // mask = 0xffff if a + b < 3329, mask = 0 otherwise
         let q = 3329 & mask; // q = 3329 if a + b < 3329, q = 0 otherwise
         res.wrapping_add(q)
     }

   Variables, Rust -> LLBC: the arguments are one pair, [a] projection 0 of
   [InVar], [b] projection 1; the temporary [a < 3329] is projection 0 of
   [LocVar], [b < 3329] projection 0 of projection 1, [sum] projection 0 of
   projection 1 of projection 1, [res] projection 0 of projection 1 of
   projection 1 of projection 1, [mask] projection 0 of projection 1 of
   projection 1 of projection 1 of projection 1, [q] projection 1 of
   projection 1 of projection 1 of projection 1 of projection 1; the result
   is [RetVar].  A method's receiver and argument are one pair. *)
Definition mod_add : fndecl := {|
  name := "mod_add";
  arg := TPair tbool tbool;
  local := TPair tbool (TPair tbool (TPair tbool (TPair tbool (TPair tbool tbool))));
  ret := tbool;
  body := block [
    (* assert!(a < 3329); *)
    IF $( inv . 0 ) THEN ($( locv . 0 ) ::= RvOp op_false) ELSE ($( locv . 0 ) ::= RvOp op_true);
    read $( locv . 0 );
    (* assert!(b < 3329); *)
    IF $( inv . 1 ) THEN ($( locv . 1 . 0 ) ::= RvOp op_false)
    ELSE ($( locv . 1 . 0 ) ::= RvOp op_true);
    read $( locv . 1 . 0 );
    (* let sum = a + b; *)
    checked_add $( locv . 1 . 1 . 0 ) $( inv . 0 ) $( inv . 1 );
    (* let res = sum.wrapping_sub(3329); *)
    SCall $( locv . 1 . 1 . 1 . 0 ) "u32_wrapping_sub"
      (OpPair (OpMove $( locv . 1 . 1 . 0 )) op_true);
    (* let mask = res >> 16; *)
    read $( locv . 1 . 1 . 1 . 0 );
    $( locv . 1 . 1 . 1 . 1 . 0 ) ::= RvOp op_false;
    (* let q = 3329 & mask; *)
    IF $( locv . 1 . 1 . 1 . 1 . 0 ) THEN ($( locv . 1 . 1 . 1 . 1 . 1 ) ::= RvOp op_true)
    ELSE ($( locv . 1 . 1 . 1 . 1 . 1 ) ::= RvOp op_false);
    (* res.wrapping_add(q) *)
    SCall $( retv ) "u32_wrapping_add"
      (OpPair (OpMove $( locv . 1 . 1 . 1 . 0 )) (OpMove $( locv . 1 . 1 . 1 . 1 . 1 )));
    SRet]
|}.

Lemma mod_add_checks (pr : program)
    (Hs : In ("u32_wrapping_sub", u32_wrapping_sub) pr)
    (Ha : In ("u32_wrapping_add", u32_wrapping_add) pr) :
  borrow_checks pr mod_add.
Proof.
  borrow_check.
Qed.
