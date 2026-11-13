(*! Aeneas tests/src/no_nested_borrows.rs, commit 88e5db37: test_mem_replace
    and list_rev.

    Types, Rust -> LLBC:
    - [u32] -> [tbool];
    - [List<bool>] -> [SplitList.tlist] (see SplitList.v);
    - [&mut u32] -> [tref_b = TRef TMut tbool], [&mut List<bool>] ->
      [tref_list = TRef TMut tlist];
    - [bool] -> [tbool = TSum TUnit TUnit]: [false] is [Left], [true] is
      [Right].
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
Require Import Mechanization.examples.vanilla.SplitList.
Require Import Mechanization.syntax.vanilla.Syntax Mechanization.semantics.common.operations.CommonOperations Mechanization.semantics.vanilla.common.operations.VanillaOperations.
Require Import Mechanization.semantics.common.data.Base Mechanization.proofs.common.lib Mechanization.proofs.common.operations.CommonOperations.

From Stdlib Require Import List String.
Import ListNotations.
Open Scope string_scope.

(* Rust core library, [std::mem::replace] at [T = u32]:

     pub fn replace<T>(dest: &mut T, src: T) -> T

   The two arguments are one pair. *)
Definition mem_replace : fndecl := stub "mem_replace" (TPair tref_b tbool) tbool.

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/no_nested_borrows.rs#L403-L407

     pub fn test_mem_replace(px: &mut u32) {
         let y = std::mem::replace(px, 1);
         assert!(y == 0);
         *px = 2;
     }

   Variables, Rust -> LLBC: [px] is [InVar]; the reborrow [&mut *px] passed
   to [replace] is projection 0 of [LocVar]; [y] is projection 1 of
   [LocVar].  [1] is [true], [2] is [false]; [assert!(y == 0)] is a read of
   [y]. *)
Definition test_mem_replace : fndecl := {|
  name := "test_mem_replace";
  arg := tref_b; local := TPair tref_b tbool; ret := TUnit;
  body := block [
    (* let y = std::mem::replace(px, 1); *)
    $( locv . 0 ) ::= RvRefMut $( *inv );
    SCall $( locv . 1 ) "mem_replace" (OpPair (OpMove $( locv . 0 )) op_true);
    (* assert!(y == 0); *)
    read $( locv . 1 );
    (* *px = 2; *)
    $( *inv ) ::= RvOp op_false;
    $( retv ) ::= RvOp OpUnit;
    SRet]
|}.

Lemma test_mem_replace_checks (pr : program)(Hrep : In ("mem_replace", mem_replace) pr) :
  borrow_checks pr test_mem_replace.
Proof.
  borrow_check.
Qed.

Definition tref_list : ty := TRef TMut tlist.

(* [std::mem::replace] at [T = List<bool>]. *)
Definition mem_replace_list : fndecl := stub "mem_replace_list" (TPair tref_list tlist) tlist.

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/no_nested_borrows.rs#L301

     pub fn list_rev_aux<T>(li: List<T>, mut lo: List<T>) -> List<T>

   The two arguments are one pair. *)
Definition list_rev_aux : fndecl := stub "list_rev_aux" (TPair tlist tlist) tlist.

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/no_nested_borrows.rs#L315-L318

     pub fn list_rev<'a, T>(l: &'a mut List<T>) {
         let li = std::mem::replace(l, List::Nil);
         *l = list_rev_aux(li, List::Nil);
     }

   Variables, Rust -> LLBC: [l] is [InVar]; the reborrow [&mut *l] passed
   to [replace] is projection 0 of [LocVar]; [li] is projection 1 of
   [LocVar]. *)
Definition list_rev : fndecl := {|
  name := "list_rev";
  arg := tref_list; local := TPair tref_list tlist; ret := TUnit;
  body := block [
    (* let li = std::mem::replace(l, List::Nil); *)
    $( locv . 0 ) ::= RvRefMut $( *inv );
    SCall $( locv . 1 ) "mem_replace_list" (OpPair (OpMove $( locv . 0 )) (OpRight tcons OpUnit));
    (* *l = list_rev_aux(li, List::Nil); *)
    SCall $( *inv ) "list_rev_aux" (OpPair (OpMove $( locv . 1 )) (OpRight tcons OpUnit));
    $( retv ) ::= RvOp OpUnit;
    SRet]
|}.

Lemma list_rev_checks (pr : program)
  (Hrep : In ("mem_replace_list", mem_replace_list) pr)
  (Haux : In ("list_rev_aux", list_rev_aux) pr) :
  borrow_checks pr list_rev.
Proof.
  borrow_check.
Qed.
