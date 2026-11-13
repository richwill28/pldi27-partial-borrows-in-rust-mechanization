(*! Aeneas tests/src/polonius_list.rs, commit 88e5db37: get_list_at_x.  The
    test runs with [--polonius]: NLL rejects it, since [ls] is returned in
    one branch while the other returns a borrow of its tail.

    https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/polonius_list.rs#L6-L9

    pub enum List<T> {
        Cons(T, Box<List<T>>),
        Nil,
    }

    Types, Rust -> LLBC:
    - [u32] -> [tbool];
    - [List<u32>] -> [SplitList.tlist] (see SplitList.v): [Cons] is [Left],
      [Nil] is [Right]; the tail is [SplitList.tlist0].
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

(* The recursive call [get_list_at_x(tl, x)]: its first argument has the
   tail type, its result the type of the whole list, so the caller returns
   a borrow that flows from the tail. *)
Definition get_list_at_x_tl : fndecl :=
  stub "get_list_at_x_tl" (TPair (TRef TMut tlist0) tbool) (TRef TMut tlist).

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/polonius_list.rs#L16-L30

     pub fn get_list_at_x<'a>(ls: &'a mut List<u32>, x: u32) -> &'a mut List<u32> {
         match ls {
             List::Nil => {
                 // We reached the end: just return it
                 ls
             }
             List::Cons(hd, tl) => {
                 if *hd == x {
                     ls // Doing this requires NLL
                 } else {
                     get_list_at_x(tl, x)
                 }
             }
         }
     }

   The two arguments are one pair.  Variables, Rust -> LLBC: [ls] is
   projection 0 of [InVar], [x] is projection 1 of it; [hd] is projection 0
   of [LocVar], [tl] is projection 1 of it; the result is [RetVar].  The
   comparison [*hd == x] is a read of [*hd], then a match on [x].  The
   recursive call is [get_list_at_x_tl]. *)
Definition get_list_at_x : fndecl := {|
  name := "get_list_at_x";
  arg := TPair (TRef TMut tlist) tbool;
  local := TPair tref_b (TRef TMut tlist0);
  ret := TRef TMut tlist;
  body :=
    (* match ls *)
    SMatch $( *[inv . 0] )
      (* List::Cons(hd, tl) => *)
      (block [
         $( locv . 0 ) ::= RvRefMut $( [*[inv . 0]] . 0 . 0 );
         $( locv . 1 ) ::= RvRefMut $( [*[inv . 0]] . 0 . 1 );
         (* if *hd == x *)
         read $( *[locv . 0] );
         IF $( inv . 1 )
         (* ls *)
         THEN (block [$( retv ) ::= RvOp (OpMove $( inv . 0 )); SRet])
         (* get_list_at_x(tl, x) *)
         ELSE (block [
           SCall $( retv ) "get_list_at_x_tl" (OpPair (OpMove $( locv . 1 )) (OpMove $( inv . 1 )));
           SRet])])
      (* List::Nil => ls *)
      (block [$( retv ) ::= RvOp (OpMove $( inv . 0 )); SRet])
|}.

Lemma get_list_at_x_checks (pr : program)
  (Htl : In ("get_list_at_x_tl", get_list_at_x_tl) pr) :
  borrow_checks pr get_list_at_x.
(* In the branch that returns the recursive call's result, the step before
   [SRet] is [k_step] and the return is [EReturn] alone: [k_step] at [SRet]
   would first end the loans of the argument, [tl]'s among them, whose borrow
   the call's abstraction holds, and so end the returned borrow too. *)
Proof.
  check_intro.
  - (* match ls *) k_step.
    + (* Cons(hd, tl) *) k_step. k_step.
      (* *hd == x: the read of *hd splits on its value *) k_step.
      (* if, in each of the two states *) all: k_step.
      all: lazymatch goal with
           | |- stmt_evals _ _ ?S _ =>
               let S' := eval hnf in S in
               lazymatch S' with
               | SSeq (SCall _ _ _) SRet => (* get_list_at_x(tl, x) *) k_step; apply EReturn
               | _ => (* ls *) k_run_all
               end
           end.
    + (* Nil => ls *) k_run_all.
  - exits_solve.
Qed.
