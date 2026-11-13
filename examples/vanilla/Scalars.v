(*! Aeneas tests/src/no_nested_borrows.rs, commit 88e5db37: cast_u32_to_i32,
    cast_bool_to_i32, cast_bool_to_bool, get_max, test3, test_neg1, not_bool,
    not_u32 and not_i32.

    Types, Rust -> LLBC:
    - [u32], [i32] -> [tbool], the one-bit integers ([Prelude.checked_add]):
      [u32] is [{0, 1}], [i32] is [{0, -1}], [false] is the bit [0] and [true]
      the bit [1]; an integer literal is its lowest bit;
    - [bool] -> [tbool = TSum TUnit TUnit]: [false] is [Left], [true] is
      [Right].

    Operations on one-bit integers:
    - [as] keeps the bit: [x as i32], [x as bool] are a match on [x] that
      writes the same bit;
    - [!x] is a match on [x] that writes the other bit;
    - [x >= y], [z == c] are matches on their place operands that write the
      one-bit result.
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

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/no_nested_borrows.rs#L49-L51

     pub fn cast_u32_to_i32(x: u32) -> i32 {
         x as i32
     }

   Variables, Rust -> LLBC: [x] is [InVar]; the result is [RetVar]. *)
Definition cast_u32_to_i32 : fndecl := {|
  name := "cast_u32_to_i32";
  arg := tbool; local := TUnit; ret := tbool;
  body := block [
    (* x as i32 *)
    IF $( inv ) THEN ($( retv ) ::= RvOp op_true) ELSE ($( retv ) ::= RvOp op_false);
    SRet]
|}.

Lemma cast_u32_to_i32_checks (pr : program) : borrow_checks pr cast_u32_to_i32.
Proof.
  borrow_check.
Qed.

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/no_nested_borrows.rs#L53-L55

     pub fn cast_bool_to_i32(x: bool) -> i32 {
         x as i32
     }

   Variables, Rust -> LLBC: [x] is [InVar]; the result is [RetVar]. *)
Definition cast_bool_to_i32 : fndecl := {|
  name := "cast_bool_to_i32";
  arg := tbool; local := TUnit; ret := tbool;
  body := block [
    (* x as i32 *)
    IF $( inv ) THEN ($( retv ) ::= RvOp op_true) ELSE ($( retv ) ::= RvOp op_false);
    SRet]
|}.

Lemma cast_bool_to_i32_checks (pr : program) : borrow_checks pr cast_bool_to_i32.
Proof.
  borrow_check.
Qed.

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/no_nested_borrows.rs#L57-L60

     #[allow(clippy::unnecessary_cast)]
     pub fn cast_bool_to_bool(x: bool) -> bool {
         x as bool
     }

   Variables, Rust -> LLBC: [x] is [InVar]; the result is [RetVar]. *)
Definition cast_bool_to_bool : fndecl := {|
  name := "cast_bool_to_bool";
  arg := tbool; local := TUnit; ret := tbool;
  body := block [
    (* x as bool *)
    IF $( inv ) THEN ($( retv ) ::= RvOp op_true) ELSE ($( retv ) ::= RvOp op_false);
    SRet]
|}.

Lemma cast_bool_to_bool_checks (pr : program) : borrow_checks pr cast_bool_to_bool.
Proof.
  borrow_check.
Qed.

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/no_nested_borrows.rs#L75-L81

     pub fn get_max(x: u32, y: u32) -> u32 {
         if x >= y {
             x
         } else {
             y
         }
     }

   Variables, Rust -> LLBC: the arguments are one pair, [x] projection 0 of
   [InVar], [y] projection 1; the temporary [x >= y] is [LocVar]; the result
   is [RetVar].  [x >= y] is false only for [x = 0], [y = 1]. *)
Definition get_max : fndecl := {|
  name := "get_max";
  arg := TPair tbool tbool; local := tbool; ret := tbool;
  body := block [
    (* if x >= y { *)
    IF $( inv . 0 ) THEN ($( locv ) ::= RvOp op_true)
    ELSE (IF $( inv . 1 ) THEN ($( locv ) ::= RvOp op_false)
          ELSE ($( locv ) ::= RvOp op_true));
    IF $( locv )
    (* x *)
    THEN ($( retv ) ::= RvOp (OpMove $( inv . 0 )))
    (* } else { y } *)
    ELSE ($( retv ) ::= RvOp (OpMove $( inv . 1 )));
    SRet]
|}.

Lemma get_max_checks (pr : program) : borrow_checks pr get_max.
Proof.
  borrow_check.
Qed.

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/no_nested_borrows.rs#L83-L88

     pub fn test3() {
         let x = get_max(4, 3);
         let y = get_max(10, 11);
         let z = x + y;
         assert!(z == 15);
     }

   Variables, Rust -> LLBC: [x] is projection 0 of [LocVar], [y]
   projection 0 of projection 1, [z] projection 0 of projection 1 of
   projection 1, the temporary [z == 15] projection 1 of projection 1 of
   projection 1; the result [()] is [RetVar].  [4] and [10] are [false],
   [3], [11] and [15] are [true]; [get_max]'s two arguments are one
   pair. *)
Definition test3 : fndecl := {|
  name := "test3";
  arg := TUnit; local := TPair tbool (TPair tbool (TPair tbool tbool)); ret := TUnit;
  body := block [
    (* let x = get_max(4, 3); *)
    SCall $( locv . 0 ) "get_max" (OpPair op_false op_true);
    (* let y = get_max(10, 11); *)
    SCall $( locv . 1 . 0 ) "get_max" (OpPair op_false op_true);
    (* let z = x + y; *)
    checked_add $( locv . 1 . 1 . 0 ) $( locv . 0 ) $( locv . 1 . 0 );
    (* assert!(z == 15); *)
    IF $( locv . 1 . 1 . 0 ) THEN ($( locv . 1 . 1 . 1 ) ::= RvOp op_true)
    ELSE ($( locv . 1 . 1 . 1 ) ::= RvOp op_false);
    read $( locv . 1 . 1 . 1 );
    $( retv ) ::= RvOp OpUnit;
    SRet]
|}.

Lemma test3_checks (pr : program)(Hg : In ("get_max", get_max) pr) :
  borrow_checks pr test3.
Proof.
  borrow_check.
Qed.

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/no_nested_borrows.rs#L90-L94

     pub fn test_neg1() {
         let x: i32 = 3;
         let y = -x;
         assert!(y == -3);
     }

   Variables, Rust -> LLBC: [x] is projection 0 of [LocVar], [y]
   projection 0 of projection 1, the temporary [y == -3] projection 1 of
   projection 1; the result [()] is [RetVar].  [3] and the literal [-3] are
   [true], the one-bit [-1]; [-x] is [Prelude.checked_neg], which panics on
   [-1]: every run of this body panics. *)
Definition test_neg1 : fndecl := {|
  name := "test_neg1";
  arg := TUnit; local := TPair tbool (TPair tbool tbool); ret := TUnit;
  body := block [
    (* let x: i32 = 3; *)
    $( locv . 0 ) ::= RvOp op_true;
    (* let y = -x; *)
    checked_neg $( locv . 1 . 0 ) $( locv . 0 );
    (* assert!(y == -3); *)
    IF $( locv . 1 . 0 ) THEN ($( locv . 1 . 1 ) ::= RvOp op_true)
    ELSE ($( locv . 1 . 1 ) ::= RvOp op_false);
    read $( locv . 1 . 1 );
    $( retv ) ::= RvOp OpUnit;
    SRet]
|}.

Lemma test_neg1_checks (pr : program) : borrow_checks pr test_neg1.
Proof.
  borrow_check.
Qed.

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/no_nested_borrows.rs#L509-L511

     pub fn not_bool(x: bool) -> bool {
         !x
     }

   Variables, Rust -> LLBC: [x] is [InVar]; the result is [RetVar]. *)
Definition not_bool : fndecl := {|
  name := "not_bool";
  arg := tbool; local := TUnit; ret := tbool;
  body := block [
    (* !x *)
    IF $( inv ) THEN ($( retv ) ::= RvOp op_false) ELSE ($( retv ) ::= RvOp op_true);
    SRet]
|}.

Lemma not_bool_checks (pr : program) : borrow_checks pr not_bool.
Proof.
  borrow_check.
Qed.

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/no_nested_borrows.rs#L513-L515

     pub fn not_u32(x: u32) -> u32 {
         !x
     }

   Variables, Rust -> LLBC: [x] is [InVar]; the result is [RetVar]. *)
Definition not_u32 : fndecl := {|
  name := "not_u32";
  arg := tbool; local := TUnit; ret := tbool;
  body := block [
    (* !x *)
    IF $( inv ) THEN ($( retv ) ::= RvOp op_false) ELSE ($( retv ) ::= RvOp op_true);
    SRet]
|}.

Lemma not_u32_checks (pr : program) : borrow_checks pr not_u32.
Proof.
  borrow_check.
Qed.

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/no_nested_borrows.rs#L517-L519

     pub fn not_i32(x: i32) -> i32 {
         !x
     }

   Variables, Rust -> LLBC: [x] is [InVar]; the result is [RetVar]. *)
Definition not_i32 : fndecl := {|
  name := "not_i32";
  arg := tbool; local := TUnit; ret := tbool;
  body := block [
    (* !x *)
    IF $( inv ) THEN ($( retv ) ::= RvOp op_false) ELSE ($( retv ) ::= RvOp op_true);
    SRet]
|}.

Lemma not_i32_checks (pr : program) : borrow_checks pr not_i32.
Proof.
  borrow_check.
Qed.
