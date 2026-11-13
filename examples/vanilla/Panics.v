(*! Aeneas tests/src/no_nested_borrows.rs, commit 88e5db37: test_unreachable,
    test_panic, test_panic_msg and panic_mut_borrow.

    Types, Rust -> LLBC:
    - [bool] -> [tbool = TSum TUnit TUnit]: [false] is [Left], [true] is
      [Right];
    - [u32] -> [tbool];
    - [&mut u32] -> [tref_b = TRef TMut tbool].
    [unreachable!()], [panic!()] and [panic!("Panicked!")] are [SPanic].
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

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/no_nested_borrows.rs#L134-L138

     pub fn test_unreachable(b: bool) {
         if b {
             unreachable!();
         }
     }

   Variables, Rust -> LLBC: [b] is [InVar]; the result [()] is [RetVar]. *)
Definition test_unreachable : fndecl := {|
  name := "test_unreachable";
  arg := tbool; local := TUnit; ret := TUnit;
  body := block [
    (* if b { unreachable!(); } *)
    IF $( inv ) THEN SPanic ELSE SNil;
    $( retv ) ::= RvOp OpUnit;
    SRet]
|}.

Lemma test_unreachable_checks (pr : program) : borrow_checks pr test_unreachable.
Proof.
  borrow_check.
Qed.

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/no_nested_borrows.rs#L141-L145

     pub fn test_panic(b: bool) {
         if b {
             panic!();
         }
     }

   Variables, Rust -> LLBC: [b] is [InVar]; the result [()] is [RetVar]. *)
Definition test_panic : fndecl := {|
  name := "test_panic";
  arg := tbool; local := TUnit; ret := TUnit;
  body := block [
    (* if b { panic!(); } *)
    IF $( inv ) THEN SPanic ELSE SNil;
    $( retv ) ::= RvOp OpUnit;
    SRet]
|}.

Lemma test_panic_checks (pr : program) : borrow_checks pr test_panic.
Proof.
  borrow_check.
Qed.

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/no_nested_borrows.rs#L149-L153

     pub fn test_panic_msg(b: bool) {
         if b {
             panic!("Panicked!");
         }
     }

   Variables, Rust -> LLBC: [b] is [InVar]; the result [()] is [RetVar]. *)
Definition test_panic_msg : fndecl := {|
  name := "test_panic_msg";
  arg := tbool; local := TUnit; ret := TUnit;
  body := block [
    (* if b { panic!("Panicked!"); } *)
    IF $( inv ) THEN SPanic ELSE SNil;
    $( retv ) ::= RvOp OpUnit;
    SRet]
|}.

Lemma test_panic_msg_checks (pr : program) : borrow_checks pr test_panic_msg.
Proof.
  borrow_check.
Qed.

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/no_nested_borrows.rs#L216-L218

     pub fn panic_mut_borrow(_: &mut u32) {
         panic!()
     }

   Variables, Rust -> LLBC: [_] is [InVar]. *)
Definition panic_mut_borrow : fndecl := {|
  name := "panic_mut_borrow";
  arg := tref_b; local := TUnit; ret := TUnit;
  body :=
    (* panic!() *)
    SPanic
|}.

Lemma panic_mut_borrow_checks (pr : program) : borrow_checks pr panic_mut_borrow.
Proof.
  borrow_check.
Qed.
