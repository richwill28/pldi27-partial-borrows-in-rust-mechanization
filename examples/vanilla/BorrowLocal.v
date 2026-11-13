(*! Not taken from an Aeneas test.

    Types, Rust -> LLBC:
    - [()] -> [TUnit];
    - [&()] -> [TRef TShr TUnit].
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

(*   fn borrow_local(x : ()) {
         let y = &x;
     }

   Variables, Rust -> LLBC: [x] is [InVar], [y] is [LocVar]; the result
   [()] is [RetVar]. *)
Definition borrow_local : fndecl := {|
  name := "borrow_local";
  arg := TUnit; local := TRef TShr TUnit; ret := TUnit;
  body := block [
    (* let y = &x; *)
    $( locv ) ::= RvRefShr $( inv );
    $( retv ) ::= RvOp OpUnit;
    SRet]
|}.

Lemma borrow_local_checks (pr : program) : borrow_checks pr borrow_local.
Proof.
  borrow_check.
Qed.
