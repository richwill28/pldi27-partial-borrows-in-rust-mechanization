(*! Aeneas tests/src/no_nested_borrows.rs, commit 88e5db37: read_then_incr
    and call_incr, with the callee incr ([Prelude.incr]); and
    tests/src/paper.rs: ref_incr and test_incr.

    https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/no_nested_borrows.rs#L461-L463

    pub fn incr(x: &mut u32) {
        *x += 1;
    }

    Types, Rust -> LLBC:
    - [u32], [i32] -> [tbool]: [false] is [0], [true] is [1];
    - [&mut u32], [&mut i32] -> [tref_b = TRef TMut tbool].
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

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/no_nested_borrows.rs#L470-L474

     pub fn read_then_incr(x: &mut u32) -> u32 {
         let r = *x;
         *x += 1;
         r
     }

   Variables, Rust -> LLBC: [x] is [InVar]; the temporary [&*x] is
   [LocVar]; [r] is [RetVar].  The copy [let r = *x] is
   [Prelude.copy_b(&*x)]; [+= 1] is a read, then a write of [true]. *)
Definition read_then_incr : fndecl := {|
  name := "read_then_incr";
  arg := tref_b; local := TRef TShr tbool; ret := tbool;
  body := block [
    (* let r = *x; *)
    $( locv ) ::= RvRefShr $( *inv );
    SCall $( retv ) "copy_b" (OpMove $( locv ));
    (* *x += 1; *)
    read $( *inv );
    $( *inv ) ::= RvOp op_true;
    (* r *)
    SRet]
|}.

Lemma read_then_incr_checks (pr : program)(Hc : In ("copy_b", copy_b) pr) :
  borrow_checks pr read_then_incr.
Proof.
  borrow_check.
Qed.

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/no_nested_borrows.rs#L465-L468

     pub fn call_incr(mut x: u32) -> u32 {
         incr(&mut x);
         x
     }

   Variables, Rust -> LLBC: [x] is [InVar]; the temporary [&mut x] is
   projection 0 of [LocVar], the call's unit result projection 1; the
   result is [RetVar]. *)
Definition call_incr : fndecl := {|
  name := "call_incr";
  arg := tbool; local := TPair tref_b TUnit; ret := tbool;
  body := block [
    (* incr(&mut x); *)
    $( locv . 0 ) ::= RvRefMut $( inv );
    SCall $( locv . 1 ) "incr" (OpMove $( locv . 0 ));
    (* x *)
    $( retv ) ::= RvOp (OpMove $( inv ));
    SRet]
|}.

Lemma call_incr_checks (pr : program)(Hi : In ("incr", incr) pr) :
  borrow_checks pr call_incr.
Proof.
  borrow_check.
Qed.

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/paper.rs#L7-L9

     pub fn ref_incr(x: &mut i32) {
         *x = *x + 1;
     }

   Variables, Rust -> LLBC: [x] is [InVar]; the result is [RetVar].
   [*x = *x + 1] is a read of [*x], then a write of [true]. *)
Definition ref_incr : fndecl := {|
  name := "ref_incr";
  arg := tref_b; local := TUnit; ret := TUnit;
  body := block [
    (* *x = *x + 1; *)
    read $( *inv );
    $( *inv ) ::= RvOp op_true;
    $( retv ) ::= RvOp OpUnit;
    SRet]
|}.

Lemma ref_incr_checks (pr : program) : borrow_checks pr ref_incr.
Proof.
  borrow_check.
Qed.

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/paper.rs#L11-L15

     pub fn test_incr() {
         let mut x = 0i32;
         ref_incr(&mut x);
         assert!(x == 1);
     }

   Variables, Rust -> LLBC: [x] is projection 0 of [LocVar]; the temporary
   [&mut x] is projection 0 of projection 1, the call's unit result
   projection 1 of projection 1; the result is [RetVar].  [assert!(x == 1)]
   is a read of [x]. *)
Definition test_incr : fndecl := {|
  name := "test_incr";
  arg := TUnit; local := TPair tbool (TPair tref_b TUnit); ret := TUnit;
  body := block [
    (* let mut x = 0i32; *)
    $( locv . 0 ) ::= RvOp op_false;
    (* ref_incr(&mut x); *)
    $( locv . 1 . 0 ) ::= RvRefMut $( locv . 0 );
    SCall $( locv . 1 . 1 ) "ref_incr" (OpMove $( locv . 1 . 0 ));
    (* assert!(x == 1); *)
    read $( locv . 0 );
    $( retv ) ::= RvOp OpUnit;
    SRet]
|}.

Lemma test_incr_checks (pr : program)(Hr : In ("ref_incr", ref_incr) pr) :
  borrow_checks pr test_incr.
Proof.
  borrow_check.
Qed.
