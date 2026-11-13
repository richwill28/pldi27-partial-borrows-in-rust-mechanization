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
Require Import Mechanization.syntax.vanilla.Syntax Mechanization.semantics.common.operations.CommonOperations Mechanization.semantics.vanilla.common.operations.VanillaOperations.
Require Import Mechanization.semantics.common.data.Base Mechanization.proofs.common.lib Mechanization.proofs.common.operations.CommonOperations.

From Stdlib Require Import List String.
Import ListNotations.
Open Scope string_scope.

(*   fn f(x : &mut ()) {
         *x = ();
     }

   Variables, Rust -> LLBC: [x] is [InVar]; the result [()] is [RetVar];
   [LocVar] is unused. *)
Definition f : fndecl := {|
  name := "f";
  arg := TRef TMut TUnit; local := TUnit; ret := TUnit;
  body := block [
    (* *x = (); *)
    $( *inv ) ::= RvOp OpUnit;
    $( retv ) ::= RvOp OpUnit;
    SRet]
|}.

Lemma f_checks (pr : program) : borrow_checks pr f.
Proof.
  borrow_check.
Qed.
