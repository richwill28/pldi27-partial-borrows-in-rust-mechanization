(*! Aeneas tests/src/no_nested_borrows.rs, commit 88e5db37: new_tuple1,
    new_tuple2, new_tuple3, new_pair1, test_constants and
    create_tuple_struct.

    https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/no_nested_borrows.rs#L7-L10

    pub struct Pair<T1, T2> {
        pub x: T1,
        pub y: T2,
    }

    https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/no_nested_borrows.rs#L355-L357

    pub struct StructWithTuple<T1, T2> {
        p: (T1, T2),
    }

    https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/no_nested_borrows.rs#L372-L374

    pub struct StructWithPair<T1, T2> {
        p: Pair<T1, T2>,
    }

    https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/no_nested_borrows.rs#L476

    pub struct Tuple<T1, T2>(T1, T2);

    Types, Rust -> LLBC:
    - [u32], [u64], [i16], [i64] -> [tbool], the one-bit integers
      ([Prelude.checked_add]); an integer literal is its lowest bit: [1] is
      [true], [2] is [false];
    - [(T1, T2)], [Pair<T1, T2>], [Tuple<T1, T2>] -> [TPair]: field [.0] or
      [x] is projection 0, [.1] or [y] projection 1;
    - [StructWithTuple<T1, T2>], [StructWithPair<T1, T2>] -> their one
      field [p].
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

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/no_nested_borrows.rs#L359-L361

     pub fn new_tuple1() -> StructWithTuple<u32, u32> {
         StructWithTuple { p: (1, 2) }
     }

   Variables, Rust -> LLBC: the result is [RetVar]. *)
Definition new_tuple1 : fndecl := {|
  name := "new_tuple1";
  arg := TUnit; local := TUnit; ret := tpair_b;
  body := block [
    (* StructWithTuple { p: (1, 2) } *)
    $( retv ) ::= RvOp (OpPair op_true op_false);
    SRet]
|}.

Lemma new_tuple1_checks (pr : program) : borrow_checks pr new_tuple1.
Proof.
  borrow_check.
Qed.

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/no_nested_borrows.rs#L363-L365

     pub fn new_tuple2() -> StructWithTuple<i16, i16> {
         StructWithTuple { p: (1, 2) }
     }

   Variables, Rust -> LLBC: the result is [RetVar]. *)
Definition new_tuple2 : fndecl := {|
  name := "new_tuple2";
  arg := TUnit; local := TUnit; ret := tpair_b;
  body := block [
    (* StructWithTuple { p: (1, 2) } *)
    $( retv ) ::= RvOp (OpPair op_true op_false);
    SRet]
|}.

Lemma new_tuple2_checks (pr : program) : borrow_checks pr new_tuple2.
Proof.
  borrow_check.
Qed.

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/no_nested_borrows.rs#L367-L369

     pub fn new_tuple3() -> StructWithTuple<u64, i64> {
         StructWithTuple { p: (1, 2) }
     }

   Variables, Rust -> LLBC: the result is [RetVar]. *)
Definition new_tuple3 : fndecl := {|
  name := "new_tuple3";
  arg := TUnit; local := TUnit; ret := tpair_b;
  body := block [
    (* StructWithTuple { p: (1, 2) } *)
    $( retv ) ::= RvOp (OpPair op_true op_false);
    SRet]
|}.

Lemma new_tuple3_checks (pr : program) : borrow_checks pr new_tuple3.
Proof.
  borrow_check.
Qed.

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/no_nested_borrows.rs#L376-L382

     pub fn new_pair1() -> StructWithPair<u32, u32> {
         // This actually doesn't make rustc generate a constant...
         // I guess it only happens for tuples.
         StructWithPair {
             p: Pair { x: 1, y: 2 },
         }
     }

   Variables, Rust -> LLBC: the result is [RetVar]. *)
Definition new_pair1 : fndecl := {|
  name := "new_pair1";
  arg := TUnit; local := TUnit; ret := tpair_b;
  body := block [
    (* StructWithPair { *)
    (*     p: Pair { x: 1, y: 2 }, *)
    (* } *)
    $( retv ) ::= RvOp (OpPair op_true op_false);
    SRet]
|}.

Lemma new_pair1_checks (pr : program) : borrow_checks pr new_pair1.
Proof.
  borrow_check.
Qed.

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/no_nested_borrows.rs#L384-L389

     pub fn test_constants() {
         assert!(new_tuple1().p.0 == 1);
         assert!(new_tuple2().p.0 == 1);
         assert!(new_tuple3().p.0 == 1);
         assert!(new_pair1().p.x == 1);
     }

   Variables, Rust -> LLBC: the four call results are projection 0 of
   projections 0, 1, 2 and 3 of [LocVar], the temporaries [... == 1] the
   projections 1 of those (projection [n] of [LocVar] is projection 0 of
   [n] times projection 1, the last one projection 1 of 3 times projection
   1); the result [()] is [RetVar].  [e == 1] is a match on [e] that writes
   the same bit. *)
Definition test_constants : fndecl := {|
  name := "test_constants";
  arg := TUnit;
  local := TPair (TPair tpair_b tbool) (TPair (TPair tpair_b tbool)
             (TPair (TPair tpair_b tbool) (TPair tpair_b tbool)));
  ret := TUnit;
  body := block [
    (* assert!(new_tuple1().p.0 == 1); *)
    SCall $( locv . 0 . 0 ) "new_tuple1" OpUnit;
    IF $( locv . 0 . 0 . 0 ) THEN ($( locv . 0 . 1 ) ::= RvOp op_true)
    ELSE ($( locv . 0 . 1 ) ::= RvOp op_false);
    read $( locv . 0 . 1 );
    (* assert!(new_tuple2().p.0 == 1); *)
    SCall $( locv . 1 . 0 . 0 ) "new_tuple2" OpUnit;
    IF $( locv . 1 . 0 . 0 . 0 ) THEN ($( locv . 1 . 0 . 1 ) ::= RvOp op_true)
    ELSE ($( locv . 1 . 0 . 1 ) ::= RvOp op_false);
    read $( locv . 1 . 0 . 1 );
    (* assert!(new_tuple3().p.0 == 1); *)
    SCall $( locv . 1 . 1 . 0 . 0 ) "new_tuple3" OpUnit;
    IF $( locv . 1 . 1 . 0 . 0 . 0 ) THEN ($( locv . 1 . 1 . 0 . 1 ) ::= RvOp op_true)
    ELSE ($( locv . 1 . 1 . 0 . 1 ) ::= RvOp op_false);
    read $( locv . 1 . 1 . 0 . 1 );
    (* assert!(new_pair1().p.x == 1); *)
    SCall $( locv . 1 . 1 . 1 . 0 ) "new_pair1" OpUnit;
    IF $( locv . 1 . 1 . 1 . 0 . 0 ) THEN ($( locv . 1 . 1 . 1 . 1 ) ::= RvOp op_true)
    ELSE ($( locv . 1 . 1 . 1 . 1 ) ::= RvOp op_false);
    read $( locv . 1 . 1 . 1 . 1 );
    $( retv ) ::= RvOp OpUnit;
    SRet]
|}.

Lemma test_constants_checks (pr : program)
    (H1 : In ("new_tuple1", new_tuple1) pr) (H2 : In ("new_tuple2", new_tuple2) pr)
    (H3 : In ("new_tuple3", new_tuple3) pr) (H4 : In ("new_pair1", new_pair1) pr) :
  borrow_checks pr test_constants.
Proof.
  borrow_check.
Qed.

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/no_nested_borrows.rs#L494-L496

     pub fn create_tuple_struct(x: u32, y: u64) -> Tuple<u32, u64> {
         Tuple(x, y)
     }

   Variables, Rust -> LLBC: the arguments are one pair, [x] projection 0 of
   [InVar], [y] projection 1; the result is [RetVar]. *)
Definition create_tuple_struct : fndecl := {|
  name := "create_tuple_struct";
  arg := tpair_b; local := TUnit; ret := tpair_b;
  body := block [
    (* Tuple(x, y) *)
    $( retv ) ::= RvOp (OpPair (OpMove $( inv . 0 )) (OpMove $( inv . 1 )));
    SRet]
|}.

Lemma create_tuple_struct_checks (pr : program) : borrow_checks pr create_tuple_struct.
Proof.
  borrow_check.
Qed.
