(*! Aeneas tests/src/demo.rs, commit 88e5db37: use_incr, and the callee
    incr ([Prelude.incr]).

    https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/demo.rs#L24-L26

    pub fn incr<'a>(x: &'a mut u32) {
        *x += 1;
    }

    Types, Rust -> LLBC:
    - [u32] -> [tbool]: [false] is [0]; a value written by [+= 1] is [true];
    - [&mut u32] -> [tref_b = TRef TMut tbool].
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

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/demo.rs#L28-L33

     pub fn use_incr() {
         let mut x = 0;
         incr(&mut x);
         incr(&mut x);
         incr(&mut x);
     }

   Variables, Rust -> LLBC: [x] is [RetVar], and the function returns it
   (Rust returns [()]); each temporary [&mut x] is [LocVar]; each call's
   [()] result is [InVar]. *)
Definition use_incr : fndecl := {|
  name := "use_incr";
  arg := TUnit; local := tref_b; ret := tbool;
  body := block [
    (* let mut x = 0; *)
    $( retv ) ::= RvOp op_false;
    (* incr(&mut x); *)
    $( locv ) ::= RvRefMut $( retv );
    SCall $( inv ) "incr" (OpMove $( locv ));
    (* incr(&mut x); *)
    $( locv ) ::= RvRefMut $( retv );
    SCall $( inv ) "incr" (OpMove $( locv ));
    (* incr(&mut x); *)
    $( locv ) ::= RvRefMut $( retv );
    SCall $( inv ) "incr" (OpMove $( locv ));
    SRet]
|}.

Lemma use_incr_checks (pr : program)(Hincr : In ("incr", incr) pr) : borrow_checks pr use_incr.
Proof.
  borrow_check.
Qed.
