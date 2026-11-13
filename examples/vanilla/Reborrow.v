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

(*   fn reborrow(x : &mut ()) -> &mut () {
         let y = &mut *x;
         y
     }

   Variables, Rust -> LLBC: [x] is [InVar], [y] is [LocVar]; the result is
   [RetVar]. *)
Definition reborrow : fndecl := {|
  name := "reborrow";
  arg := TRef TMut TUnit; local := TRef TMut TUnit; ret := TRef TMut TUnit;
  body := block [
    (* let y = &mut *x; *)
    $( locv ) ::= RvRefMut $( *inv );
    (* y *)
    $( retv ) ::= RvOp (OpMove $( locv ));
    SRet]
|}.

Lemma reborrow_checks (pr : program) : borrow_checks pr reborrow.
Proof.
  borrow_check.
Qed.
