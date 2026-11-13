(*! Aeneas tests/src/arrays.rs, commit 88e5db37: f2;
    tests/src/infinite-loop.rs: bar; tests/src/traits.rs: test_where1.
    Functions with an empty body.

    Types, Rust -> LLBC:
    - [u32] -> [tbool];
    - [T] in [test_where1] -> [TUnit]: [T] is instantiated at [()], so
      [&'a T] is [TRef TShr TUnit].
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

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/arrays.rs#L303

     pub fn f2(_: u32) {}

   Variables, Rust -> LLBC: the argument [_] is [InVar]; the result [()]
   is [RetVar]. *)
Definition f2 : fndecl := {|
  name := "f2";
  arg := tbool; local := TUnit; ret := TUnit;
  body := block [
    $( retv ) ::= RvOp OpUnit;
    SRet]
|}.

Lemma f2_checks (pr : program) : borrow_checks pr f2.
Proof.
  borrow_check.
Qed.

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/infinite-loop.rs#L4

     fn bar() {}

   The result [()] is [RetVar]. *)
Definition bar : fndecl := {|
  name := "bar";
  arg := TUnit; local := TUnit; ret := TUnit;
  body := block [
    $( retv ) ::= RvOp OpUnit;
    SRet]
|}.

Lemma bar_checks (pr : program) : borrow_checks pr bar.
Proof.
  borrow_check.
Qed.

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/traits.rs#L195

     pub fn test_where1<'a, T: 'a>(_x: &'a T) {}

   [T: 'a] is an outlives bound; [T] is [()].  Variables, Rust -> LLBC:
   [_x] is [InVar]; the result [()] is [RetVar]. *)
Definition test_where1 : fndecl := {|
  name := "test_where1";
  arg := TRef TShr TUnit; local := TUnit; ret := TUnit;
  body := block [
    $( retv ) ::= RvOp OpUnit;
    SRet]
|}.

Lemma test_where1_checks (pr : program) : borrow_checks pr test_where1.
Proof.
  borrow_check.
Qed.
