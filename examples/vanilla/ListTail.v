(*! Aeneas tests/src/demo.rs, commit 88e5db37: list_tail.

    https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/demo.rs#L37-L40

    pub enum CList<T> {
        CCons(T, Box<CList<T>>),
        CNil,
    }

    Types, Rust -> LLBC:
    - [T] -> [tbool];
    - [CList<bool>] -> [SplitList.tlist] (see SplitList.v): [CCons] is
      [Left], [CNil] is [Right]; the tail is [SplitList.tlist0].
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

(* The recursive call [list_tail(tl)]: its argument has the tail type, its
   result the type of the whole list, so the caller returns a borrow that
   flows from the tail. *)
Definition list_tail_tl : fndecl := stub "list_tail_tl" (TRef TMut tlist0) (TRef TMut tlist).

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/demo.rs#L91-L96

     pub fn list_tail<'a, T>(l: &'a mut CList<T>) -> &'a mut CList<T> {
         match l {
             CList::CCons(_, tl) => list_tail(tl),
             CList::CNil => l,
         }
     }

   Variables, Rust -> LLBC: [l] is [InVar]; [tl] is [LocVar]; the result
   is [RetVar].  The recursive call is [list_tail_tl]. *)
Definition list_tail : fndecl := {|
  name := "list_tail";
  arg := TRef TMut tlist; local := TRef TMut tlist0; ret := TRef TMut tlist;
  body :=
    (* match l *)
    SMatch $( *inv )
      (* CList::CCons(_, tl) => list_tail(tl), *)
      (block [
         $( locv ) ::= RvRefMut $( [*inv] . 0 . 1 );
         SCall $( retv ) "list_tail_tl" (OpMove $( locv ));
         SRet])
      (* CList::CNil => l, *)
      (block [$( retv ) ::= RvOp (OpMove $( inv )); SRet])
|}.

Lemma list_tail_checks (pr : program)(Htl : In ("list_tail_tl", list_tail_tl) pr) :
  borrow_checks pr list_tail.
(* In the branch that returns the recursive call's result, the step before
   [SRet] is [k_step] and the return is [EReturn] alone: [k_step] at [SRet]
   would first end the loans of the argument, [tl]'s among them, whose borrow
   the call's abstraction holds, and so end the returned borrow too. *)
Proof.
  check_intro.
  - (* match l *) k_step.
    + (* CCons(_, tl) => list_tail(tl) *) k_step. k_step. apply EReturn.
    + (* CNil => l *) k_run_all.
  - exits_solve.
Qed.
