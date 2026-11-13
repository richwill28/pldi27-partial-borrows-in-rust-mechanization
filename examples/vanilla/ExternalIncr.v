(*! Aeneas tests/src/external.rs, commit 88e5db37: incr.  Statements that
    are not in the source are marked [added] in the body.

    Types, Rust -> LLBC:
    - [u32] -> [tbool]: [+= 1] is a read, then a write of [true];
    - [Cell<u32>] -> [tbool], its one field;
    - [&mut Cell<u32>] and [&mut u32] -> [tref_b = TRef TMut tbool].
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

(* Rust core library, [std::cell::Cell::get_mut] at [T = u32]:

     pub fn get_mut(&mut self) -> &mut T *)
Definition cell_get_mut : fndecl := stub "cell_get_mut" tref_b tref_b.

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/external.rs#L14-L16

     pub fn incr(rc: &mut Cell<u32>) {
         *rc.get_mut() += 1;
     }

   Variables, Rust -> LLBC: [rc] is [InVar]; the reborrow [&mut *rc] that
   the method call passes to [get_mut] is projection 0 of [LocVar]; the
   result of [rc.get_mut()] is projection 1 of [LocVar]. *)
Definition ext_incr : fndecl := {|
  name := "incr";
  arg := tref_b; local := TPair tref_b tref_b; ret := TUnit;
  body := block [
    (* *rc.get_mut() += 1; *)
    $( locv . 0 ) ::= RvRefMut $( *inv );
    SCall $( locv . 1 ) "cell_get_mut" (OpMove $( locv . 0 ));
    read $( *[locv . 1] );
    $( *[locv . 1] ) ::= RvOp op_true;
    (* added: the unit result *)
    $( retv ) ::= RvOp OpUnit;
    SRet]
|}.

Lemma ext_incr_checks (pr : program)(Hget : In ("cell_get_mut", cell_get_mut) pr) :
  borrow_checks pr ext_incr.
Proof.
  borrow_check.
Qed.
