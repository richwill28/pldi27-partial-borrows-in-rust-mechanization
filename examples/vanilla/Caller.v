(*! Not taken from an Aeneas test.

    Types, Rust -> LLBC:
    - [()] -> [TUnit];
    - [&mut ()] -> [TRef TMut TUnit].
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
Require Import Mechanization.examples.vanilla.WriteThroughRef.
Require Import Mechanization.syntax.vanilla.Syntax Mechanization.semantics.common.operations.CommonOperations Mechanization.semantics.vanilla.common.operations.VanillaOperations.
Require Import Mechanization.semantics.common.data.Base Mechanization.proofs.common.lib Mechanization.proofs.common.operations.CommonOperations.

From Stdlib Require Import List String.
Import ListNotations.
Open Scope string_scope.

(*   fn caller(x : &mut ()) {
         f(x);
     }

   [f] is [WriteThroughRef.f].

   Variables, Rust -> LLBC: [x] is [InVar]; the result of [f(x)] is
   [LocVar]; the result [()] is [RetVar]. *)
Definition caller : fndecl := {|
  name := "caller";
  arg := TRef TMut TUnit; local := TUnit; ret := TUnit;
  body := block [
    (* f(x); *)
    SCall $( locv ) "f" (OpMove $( inv ));
    $( retv ) ::= RvOp OpUnit;
    SRet]
|}.

Lemma caller_checks (pr : program) (Hf : In ("f", f) pr) : borrow_checks pr caller.
Proof.
  borrow_check.
Qed.
