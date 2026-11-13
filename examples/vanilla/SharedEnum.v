(*! Aeneas tests/src/no_nested_borrows.rs, commit 88e5db37:
    test_shared_borrow_enum1, with the match through the borrow and the
    payload read; statements that differ from the source are marked
    [changed] in the body.

    https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/no_nested_borrows.rs#L12-L15

    pub enum List<T> {
        Cons(T, Box<List<T>>),
        Nil,
    }

    Types, Rust -> LLBC:
    - [List<u32>] -> [tlist = TSum tbool TUnit]: [Cons] is [Left], its
      payload the field [0] (the head), the field [1] (the tail) dropped;
      [Nil] is [Right];
    - [u32] -> [tbool];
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
Require Import Mechanization.syntax.vanilla.Syntax Mechanization.semantics.common.operations.CommonOperations Mechanization.semantics.vanilla.common.operations.VanillaOperations.
Require Import Mechanization.semantics.common.data.Base Mechanization.proofs.common.lib Mechanization.proofs.common.operations.CommonOperations.

From Stdlib Require Import List String.
Import ListNotations.
Open Scope string_scope.

Definition tlist : ty := TSum tbool TUnit.

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/no_nested_borrows.rs#L438-L446

     pub fn test_shared_borrow_enum1(l: List<u32>) -> u32 {
         // Create a shared borrow of l
         let _pl = &l;
         // Match on l - must ignore the shared loan
         match l {
             List::Nil => 0,
             List::Cons(_, _) => 1,
         }
     }

   Variables, Rust -> LLBC: [l] is [InVar]; [_pl] is [LocVar]; the result
   is [RetVar].  [0] is [false]. *)
Definition test_shared_borrow_enum1 : fndecl := {|
  name := "test_shared_borrow_enum1";
  arg := tlist; local := TRef TShr tlist; ret := tbool;
  body := block [
    (* let _pl = &l; *)
    $( locv ) ::= RvRefShr $( inv );
    (* changed: match *_pl *)
    SMatch $( *locv )
      (* changed: List::Cons(hd, _) => hd *)
      (SMatch $( [*locv] . 0 )
         (block [$( retv ) ::= RvOp op_false; SRet])
         (block [$( retv ) ::= RvOp op_true; SRet]))
      (* List::Nil => 0 *)
      (block [$( retv ) ::= RvOp op_false; SRet])]
|}.

Lemma test_shared_borrow_enum1_checks (pr : program) : borrow_checks pr test_shared_borrow_enum1.
Proof.
  borrow_check.
Qed.
