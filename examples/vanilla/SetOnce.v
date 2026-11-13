(*! Aeneas tests/src/no_nested_borrows.rs, commit 88e5db37:
    panic_mut_borrow, with a test of the borrowed value before the panic
    and a write through the borrow after it.

    Types, Rust -> LLBC:
    - the argument's [&mut u32] is changed to [&mut bool];
    - [bool] -> [tbool = TSum TUnit TUnit]: [false] is [Left], [true] is
      [Right];
    - [&mut bool] -> [tref_b = TRef TMut tbool].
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

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/no_nested_borrows.rs#L215-L218

     /// This triggered a bug at some point
     pub fn panic_mut_borrow(_: &mut u32) {
         panic!()
     }

   The function encoded, which names the argument, changes its type and
   adds the test and the write:

     fn set_once(x : &mut bool) {
         if *x { panic!() }
         *x = true;
     }

   Variables, Rust -> LLBC: [x] is [InVar]; the result [()] is [RetVar];
   [LocVar] is unused. *)
Definition set_once : fndecl := {|
  name := "set_once";
  arg := tref_b; local := TUnit; ret := TUnit;
  body := block [
    (* if *x { panic!() } *)
    IF $( *inv ) THEN SPanic ELSE SNil;
    (* *x = true; *)
    $( *inv ) ::= RvOp op_true;
    $( retv ) ::= RvOp OpUnit;
    SRet]
|}.

Lemma set_once_checks (pr : program) : borrow_checks pr set_once.
Proof.
  borrow_check.
Qed.
