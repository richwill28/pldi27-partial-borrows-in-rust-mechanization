(*! Aeneas tests/src/no_nested_borrows.rs, commit 88e5db37: read_tuple_struct,
    update_tuple_struct and borrow_mut_tuple.

    Types, Rust -> LLBC:
    - [Tuple<u32, u32>] -> [tpair_b = TPair tbool tbool]: field [0] is
      projection 0, field [1] is projection 1;
    - [(T, U)] in [borrow_mut_tuple] -> [tpair_b], with [T] and [U] both
      [bool];
    - [u32] -> [tbool]: [false] is [0], [true] is [1];
    - [bool] -> [tbool = TSum TUnit TUnit]: [false] is [Left], [true] is
      [Right].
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

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/no_nested_borrows.rs#L486-L488

     pub fn read_tuple_struct(x: &Tuple<u32, u32>) -> u32 {
         x.0
     }

   Variables, Rust -> LLBC: [x] is [InVar]; the result is [RetVar].  The
   copy of [x.0] is a match on it that writes each value into [RetVar]. *)
Definition read_tuple_struct : fndecl := {|
  name := "read_tuple_struct";
  arg := TRef TShr tpair_b; local := TUnit; ret := tbool;
  body := block [
    (* x.0 *)
    SMatch $( [*inv] . 0 )
      ($( retv ) ::= RvOp op_false)
      ($( retv ) ::= RvOp op_true);
    SRet]
|}.

Lemma read_tuple_struct_checks (pr : program) : borrow_checks pr read_tuple_struct.
Proof.
  borrow_check.
Qed.

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/no_nested_borrows.rs#L490-L492

     pub fn update_tuple_struct(x: &mut Tuple<u32, u32>) {
         x.0 = 1;
     }

   Variables, Rust -> LLBC: [x] is [InVar]; the result [()] is [RetVar].
   [1] is [true]. *)
Definition update_tuple_struct : fndecl := {|
  name := "update_tuple_struct";
  arg := TRef TMut tpair_b; local := TUnit; ret := TUnit;
  body := block [
    (* x.0 = 1; *)
    $( [*inv] . 0 ) ::= RvOp op_true;
    $( retv ) ::= RvOp OpUnit;
    SRet]
|}.

Lemma update_tuple_struct_checks (pr : program) : borrow_checks pr update_tuple_struct.
Proof.
  borrow_check.
Qed.

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/no_nested_borrows.rs#L521-L523

     fn borrow_mut_tuple<T, U>(x: &mut (T, U)) -> &mut (T, U) {
         x
     }

   [T] and [U] are [bool].  Variables, Rust -> LLBC: [x] is [InVar]; the
   result is [RetVar]. *)
Definition borrow_mut_tuple : fndecl := {|
  name := "borrow_mut_tuple";
  arg := TRef TMut tpair_b; local := TUnit; ret := TRef TMut tpair_b;
  body := block [
    (* x *)
    $( retv ) ::= RvOp (OpMove $( inv ));
    SRet]
|}.

Lemma borrow_mut_tuple_checks (pr : program) : borrow_checks pr borrow_mut_tuple.
Proof.
  borrow_check.
Qed.
