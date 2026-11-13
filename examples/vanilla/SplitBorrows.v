(*! Aeneas tests/src/slices.rs, commit 88e5db37: split_at, split_at_mut
    and swap.

    Types, Rust -> LLBC:
    - [T] -> [tbool];
    - [[T]] -> [tpair_b = TPair tbool tbool]: element 0 is projection 0,
      element 1 is projection 1; a one-element subslice is a [tbool];
    - [&[T]] -> [TRef TShr tpair_b], [&mut [T]] -> [tref_pair = TRef TMut
      tpair_b]; [usize] index arguments are dropped.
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

From Stdlib Require Import List String Permutation.
Import ListNotations.
Open Scope string_scope.

Definition tref_pair : ty := TRef TMut tpair_b.

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/slices.rs#L15-L17

     pub fn split_at_mut<T>(x: &mut [T], n: usize) -> (&mut [T], &mut [T]) {
         x.split_at_mut(n)
     }

   Variables, Rust -> LLBC: [x] is [InVar]; [n] is dropped; the result is
   [RetVar], its two components projections 0 and 1.  The library call
   [<[T]>::split_at_mut(n)] is inlined with the split at [1]: one mutable
   borrow of each element. *)
Definition split_at_mut : fndecl := {|
  name := "split_at_mut";
  arg := tref_pair; local := TUnit; ret := tpair_ref_b;
  body := block [
    (* x.split_at_mut(n) *)
    $( retv . 0 ) ::= RvRefMut $( [*inv] . 0 );
    $( retv . 1 ) ::= RvRefMut $( [*inv] . 1 );
    SRet]
|}.

Lemma split_at_mut_checks (pr : program) : borrow_checks pr split_at_mut.
Proof.
  borrow_check.
Qed.

(* A caller of split_at_mut, not taken from an Aeneas test.

     fn use_split_at_mut() -> (bool, bool) {
         let mut x = (false, false);
         let (a, b) = split_at_mut(&mut x);
         *a = true;
         *b = true;
         assert!(x.0);
         assert!(x.1);
         x
     }

   Variables, Rust -> LLBC: [x] is [RetVar]; the temporary [&mut x] is
   projection 0 of [LocVar]; [a] is projection 0 of projection 1 of
   [LocVar], [b] is projection 1 of projection 1 of [LocVar].  [assert!(p)]
   is a read of [p]. *)
Definition use_split_at_mut : fndecl := {|
  name := "use_split_at_mut";
  arg := TUnit; local := TPair tref_pair tpair_ref_b; ret := tpair_b;
  body := block [
    (* let mut x = (false, false); *)
    $( retv ) ::= RvOp (OpPair op_false op_false);
    (* let (a, b) = split_at_mut(&mut x); *)
    $( locv . 0 ) ::= RvRefMut $( retv );
    SCall $( locv . 1 ) "split_at_mut" (OpMove $( locv . 0 ));
    (* *a = true; *)
    $( *[locv . 1 . 0] ) ::= RvOp op_true;
    (* *b = true; *)
    $( *[locv . 1 . 1] ) ::= RvOp op_true;
    (* assert!(x.0); *)
    read $( retv . 0 );
    (* assert!(x.1); *)
    read $( retv . 1 );
    SRet]
|}.

Lemma use_split_at_mut_checks (pr : program)(Hf : In ("split_at_mut", split_at_mut) pr) :
  borrow_checks pr use_split_at_mut.
Proof.
  borrow_check.
Qed.

Definition tshr_b : ty := TRef TShr tbool.

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/slices.rs#L11-L13

     pub fn split_at<T>(x: &[T], n: usize) -> (&[T], &[T]) {
         x.split_at(n)
     }

   Variables, Rust -> LLBC: [x] is [InVar]; [n] is dropped; the result is
   [RetVar], its two components projections 0 and 1.  The library call
   [<[T]>::split_at(n)] is inlined with the split at [1]: one shared borrow
   of each element. *)
Definition split_at : fndecl := {|
  name := "split_at";
  arg := TRef TShr tpair_b; local := TUnit; ret := TPair tshr_b tshr_b;
  body := block [
    (* x.split_at(n) *)
    $( retv . 0 ) ::= RvRefShr $( [*inv] . 0 );
    $( retv . 1 ) ::= RvRefShr $( [*inv] . 1 );
    SRet]
|}.

Lemma split_at_checks (pr : program) : borrow_checks pr split_at.
Proof.
  check_intro.
  1:{ k_run. }
  exits.
  all: exit_solve.
Qed.

(* The library method, by its signature:

     pub fn swap(&mut self, a: usize, b: usize)

   on [[T]]; [a] and [b] are dropped. *)
Definition slice_swap : fndecl := stub "slice_swap" tref_pair TUnit.

Lemma slice_swap_checks (pr : program) : borrow_checks pr slice_swap.
Proof. stub_intro. Qed.

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/slices.rs#L19-L21

     pub fn swap<T>(x: &mut [T], n: usize, m: usize) {
         x.swap(n, m)
     }

   Variables, Rust -> LLBC: [x] is [InVar]; [n] and [m] are dropped; the
   method call's implicit reborrow [&mut *x] is [LocVar]; the call's unit
   result is [RetVar]. *)
Definition swap : fndecl := {|
  name := "swap";
  arg := tref_pair; local := tref_pair; ret := TUnit;
  body := block [
    (* x.swap(n, m) *)
    $( locv ) ::= RvRefMut $( *inv );
    SCall $( retv ) "slice_swap" (OpMove $( locv ));
    SRet]
|}.

Lemma swap_checks (pr : program)(Hf : In ("slice_swap", slice_swap) pr) :
  borrow_checks pr swap.
Proof.
  borrow_check.
Qed.
