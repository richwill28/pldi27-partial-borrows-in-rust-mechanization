(*! Aeneas tests/src/no_nested_borrows.rs and tests/src/demo.rs, commit
    88e5db37: list_nth_shared, list_nth_mut and test_list_functions.

    https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/no_nested_borrows.rs#L12-L15

    pub enum List<T> {
        Cons(T, Box<List<T>>),
        Nil,
    }

    https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/demo.rs#L37-L40

    pub enum CList<T> {
        CCons(T, Box<CList<T>>),
        CNil,
    }

    Types, Rust -> LLBC:
    - [T], [u32] -> [tbool]; an even number is [false], an odd one [true];
    - [List<u32>], [CList<u32>] -> [tlist = TSum tcons TUnit],
      [tcons = TPair tbool tlist1]: [Cons] is [Left], [Nil] is [Right]; the
      [Cons] fields are projections 0 and 1 of the [Left] payload; [Box] is
      dropped;
    - the list is cut at depth 3: the tail is
      [tlist1 = TSum (TPair tbool tlist0) TUnit], its tail
      [tlist0 = TSum (TPair tbool TUnit) TUnit], whose own tail is [TUnit];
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

Definition tcons0 : ty := TPair tbool TUnit.
Definition tlist0 : ty := TSum tcons0 TUnit.
Definition tcons1 : ty := TPair tbool tlist0.
Definition tlist1 : ty := TSum tcons1 TUnit.
Definition tcons : ty := TPair tbool tlist1.
Definition tlist : ty := TSum tcons TUnit.

(* The recursive call [list_nth_shared(tl, i - 1)], on the tail type. *)
Definition list_nth_shared_tl : fndecl :=
  stub "list_nth_shared_tl" (TPair (TRef TShr tlist1) tbool) (TRef TShr tbool).

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/no_nested_borrows.rs#L269-L282

     pub fn list_nth_shared<'a, T>(l: &'a List<T>, i: u32) -> &'a T {
         match l {
             List::Nil => {
                 panic!()
             }
             List::Cons(x, tl) => {
                 if i == 0 {
                     x
                 } else {
                     list_nth_shared(tl, i - 1)
                 }
             }
         }
     }

   The two arguments are one pair.  Variables, Rust -> LLBC: [l] is
   projection 0 of [InVar], [i] is projection 1 of it; [x] is projection 0
   of [LocVar], [tl] is projection 1 of it; the result is [RetVar].  The
   comparison [i == 0] is a match on [i]; [i - 1] is [i], moved.  The
   recursive call is [list_nth_shared_tl]. *)
Definition list_nth_shared : fndecl := {|
  name := "list_nth_shared";
  arg := TPair (TRef TShr tlist) tbool;
  local := TPair (TRef TShr tbool) (TRef TShr tlist1);
  ret := TRef TShr tbool;
  body :=
    (* match l *)
    SMatch $( *[inv . 0] )
      (* List::Cons(x, tl) => *)
      (block [
         $( locv . 0 ) ::= RvRefShr $( [*[inv . 0]] . 0 . 0 );
         $( locv . 1 ) ::= RvRefShr $( [*[inv . 0]] . 0 . 1 );
         (* if i == 0 *)
         IF $( inv . 1 )
         (* x *)
         THEN (block [$( retv ) ::= RvOp (OpMove $( locv . 0 )); SRet])
         (* list_nth_shared(tl, i - 1) *)
         ELSE (block [
           SCall $( retv ) "list_nth_shared_tl" (OpPair (OpMove $( locv . 1 )) (OpMove $( inv . 1 )));
           SRet])])
      (* List::Nil => panic!() *)
      SPanic
|}.

Lemma list_nth_shared_checks (pr : program)
  (Htl : In ("list_nth_shared_tl", list_nth_shared_tl) pr) :
  borrow_checks pr list_nth_shared.
(* The body as [list_nth_mut]'s.  Each exit by an explicit plan
   ([ExitSolver.exit_by_run]): a shared borrow cancels only against a loan
   of the abstraction merged in front of it ([MergeAbsShared]), so each
   loan's abstraction goes to the front before the borrow's is merged in,
   and the loan, left without a borrow, is dropped.  At the recursive call's
   exit the returned borrow is renamed to the signature's label. *)
Proof.
  check_intro.
  - (* match l *) k_step.
    + (* Cons(x, tl) *) k_step. k_step. (* if i == 0 *) k_step.
      * (* list_nth_shared(tl, i - 1) *) k_step. apply EReturn.
      * (* x *) k_run_all.
    + (* Nil *) apply EPanic.
  - cbn [app]; exits.
    + (* list_nth_shared(tl, i - 1) *)
      apply (exit_by_run [SMove InVar [PiProj 0]; SMove LocVar [PiProj 0]; SAnons;
                          SFront 4; SMerge 1; SDrop 1; SFront 3; SMerge 2; SDrop 1;
                          SFront 3; SMerge 0; SMerge 0; SMerge 0; SDrop 1; SRenameShr 1 2]);
        vm_compute; reflexivity.
    + (* x *)
      apply (exit_by_run [SMove InVar [PiProj 0]; SMove InVar [PiProj 1]; SMove LocVar [PiProj 1]; SAnons;
                          SFront 2; SMerge 1; SDrop 1; SFront 3; SMerge 0; SMerge 0; SMerge 0; SDrop 1]);
        vm_compute; reflexivity.
    + (* panic!() *) exit_solve.
Qed.

(* The recursive call [list_nth_mut(tl, i - 1)], on the tail type. *)
Definition list_nth_mut_tl : fndecl :=
  stub "list_nth_mut_tl" (TPair (TRef TMut tlist1) tbool) tref_b.

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/demo.rs#L68-L81

     pub fn list_nth_mut<'a, T>(mut l: &'a mut CList<T>, mut i: u32) -> &'a mut T {
         match l {
             CList::CCons(x, tl) => {
                 if i == 0 {
                     x
                 } else {
                     list_nth_mut(tl, i - 1)
                 }
             }
             CList::CNil => {
                 panic!()
             }
         }
     }

   The two arguments are one pair.  Variables, Rust -> LLBC: [l] is
   projection 0 of [InVar], [i] is projection 1 of it; [x] is projection 0
   of [LocVar], [tl] is projection 1 of it; the result is [RetVar].  The
   comparison [i == 0] is a match on [i]; [i - 1] is [i], moved.  The
   recursive call is [list_nth_mut_tl]. *)
Definition list_nth_mut : fndecl := {|
  name := "list_nth_mut";
  arg := TPair (TRef TMut tlist) tbool;
  local := TPair tref_b (TRef TMut tlist1);
  ret := tref_b;
  body :=
    (* match l *)
    SMatch $( *[inv . 0] )
      (* CList::CCons(x, tl) => *)
      (block [
         $( locv . 0 ) ::= RvRefMut $( [*[inv . 0]] . 0 . 0 );
         $( locv . 1 ) ::= RvRefMut $( [*[inv . 0]] . 0 . 1 );
         (* if i == 0 *)
         IF $( inv . 1 )
         (* x *)
         THEN (block [$( retv ) ::= RvOp (OpMove $( locv . 0 )); SRet])
         (* list_nth_mut(tl, i - 1) *)
         ELSE (block [
           SCall $( retv ) "list_nth_mut_tl" (OpPair (OpMove $( locv . 1 )) (OpMove $( inv . 1 )));
           SRet])])
      (* CList::CNil => panic!() *)
      SPanic
|}.

Lemma list_nth_mut_checks (pr : program)
  (Htl : In ("list_nth_mut_tl", list_nth_mut_tl) pr) :
  borrow_checks pr list_nth_mut.
(* In the branch that returns the recursive call's result, the step before
   [SRet] is [k_step] and the return is [EReturn] alone: [k_step] at [SRet]
   would first end the loans of the argument, [tl]'s among them, whose borrow
   the call's abstraction holds, and so end the returned borrow too. *)
Proof.
  check_intro.
  - (* match l *) k_step.
    + (* CCons(x, tl) *) k_step. k_step. (* if i == 0 *) k_step.
      * (* list_nth_mut(tl, i - 1) *) k_step. apply EReturn.
      * (* x *) k_run_all.
    + (* CNil *) apply EPanic.
  - exits_solve.
Qed.

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/no_nested_borrows.rs#L261

     pub fn list_length<'a, T>(l: &'a List<T>) -> u32 *)
Definition list_length : fndecl := stub "list_length" (TRef TShr tlist) tbool.

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/no_nested_borrows.rs#L320-L334

     pub fn test_list_functions() {
         let mut ls = List::Cons(
             0,
             Box::new(List::Cons(1, Box::new(List::Cons(2, Box::new(List::Nil))))),
         );
         assert!(list_length(&ls) == 3);
         assert!( *list_nth_shared(&ls, 0) == 0);
         assert!( *list_nth_shared(&ls, 1) == 1);
         assert!( *list_nth_shared(&ls, 2) == 2);
         let x = list_nth_mut(&mut ls, 1);
         *x = 3;
         assert!( *list_nth_shared(&ls, 0) == 0);
         assert!( *list_nth_shared(&ls, 1) == 3); // Updated
         assert!( *list_nth_shared(&ls, 2) == 2);
     }

   The callee [list_nth_mut] is no_nested_borrows.rs#L285-L297, which is
   demo.rs's [list_nth_mut] above with the match branches swapped; the check
   uses only its signature.

   Variables, Rust -> LLBC: [ls] is projection 0 of [LocVar]; the
   temporary [&ls] is [locv . 1 . 0 . 0], the temporary [&mut ls] is
   [locv . 1 . 0 . 1]; the result of [list_length] is [locv . 1 . 1 . 0],
   the result of each [list_nth_shared] is [locv . 1 . 1 . 1 . 0]; [x] is
   [locv . 1 . 1 . 1 . 1].  Each [assert!(... == n)] is a read of its
   left-hand side; the [Nil] at the end of [ls] is the [TUnit] tail of
   [tlist0]. *)
Definition test_list_functions : fndecl := {|
  name := "test_list_functions";
  arg := TUnit;
  local := TPair tlist
             (TPair (TPair (TRef TShr tlist) (TRef TMut tlist))
                    (TPair tbool (TPair (TRef TShr tbool) tref_b)));
  ret := TUnit;
  body := block [
    (* let mut ls = List::Cons(0, Box::new(List::Cons(1, Box::new(List::Cons(2, Box::new(List::Nil)))))); *)
    $( locv . 0 ) ::=
      RvOp (OpLeft (OpPair op_false
                     (OpLeft (OpPair op_true
                               (OpLeft (OpPair op_false OpUnit) TUnit)) TUnit)) TUnit);
    (* assert!(list_length(&ls) == 3); *)
    $( locv . 1 . 0 . 0 ) ::= RvRefShr $( locv . 0 );
    SCall $( locv . 1 . 1 . 0 ) "list_length" (OpMove $( locv . 1 . 0 . 0 ));
    read $( locv . 1 . 1 . 0 );
    (* assert!( *list_nth_shared(&ls, 0) == 0); *)
    $( locv . 1 . 0 . 0 ) ::= RvRefShr $( locv . 0 );
    SCall $( locv . 1 . 1 . 1 . 0 ) "list_nth_shared" (OpPair (OpMove $( locv . 1 . 0 . 0 )) op_false);
    read $( *[locv . 1 . 1 . 1 . 0] );
    (* assert!( *list_nth_shared(&ls, 1) == 1); *)
    $( locv . 1 . 0 . 0 ) ::= RvRefShr $( locv . 0 );
    SCall $( locv . 1 . 1 . 1 . 0 ) "list_nth_shared" (OpPair (OpMove $( locv . 1 . 0 . 0 )) op_true);
    read $( *[locv . 1 . 1 . 1 . 0] );
    (* assert!( *list_nth_shared(&ls, 2) == 2); *)
    $( locv . 1 . 0 . 0 ) ::= RvRefShr $( locv . 0 );
    SCall $( locv . 1 . 1 . 1 . 0 ) "list_nth_shared" (OpPair (OpMove $( locv . 1 . 0 . 0 )) op_false);
    read $( *[locv . 1 . 1 . 1 . 0] );
    (* let x = list_nth_mut(&mut ls, 1); *)
    $( locv . 1 . 0 . 1 ) ::= RvRefMut $( locv . 0 );
    SCall $( locv . 1 . 1 . 1 . 1 ) "list_nth_mut" (OpPair (OpMove $( locv . 1 . 0 . 1 )) op_true);
    (* *x = 3; *)
    $( *[locv . 1 . 1 . 1 . 1] ) ::= RvOp op_true;
    (* assert!( *list_nth_shared(&ls, 0) == 0); *)
    $( locv . 1 . 0 . 0 ) ::= RvRefShr $( locv . 0 );
    SCall $( locv . 1 . 1 . 1 . 0 ) "list_nth_shared" (OpPair (OpMove $( locv . 1 . 0 . 0 )) op_false);
    read $( *[locv . 1 . 1 . 1 . 0] );
    (* assert!( *list_nth_shared(&ls, 1) == 3); // Updated *)
    $( locv . 1 . 0 . 0 ) ::= RvRefShr $( locv . 0 );
    SCall $( locv . 1 . 1 . 1 . 0 ) "list_nth_shared" (OpPair (OpMove $( locv . 1 . 0 . 0 )) op_true);
    read $( *[locv . 1 . 1 . 1 . 0] );
    (* assert!( *list_nth_shared(&ls, 2) == 2); *)
    $( locv . 1 . 0 . 0 ) ::= RvRefShr $( locv . 0 );
    SCall $( locv . 1 . 1 . 1 . 0 ) "list_nth_shared" (OpPair (OpMove $( locv . 1 . 0 . 0 )) op_false);
    read $( *[locv . 1 . 1 . 1 . 0] );
    $( retv ) ::= RvOp OpUnit;
    SRet]
|}.

Lemma test_list_functions_checks (pr : program)
  (Hlen : In ("list_length", list_length) pr)
  (Hshr : In ("list_nth_shared", list_nth_shared) pr)
  (Hmut : In ("list_nth_mut", list_nth_mut) pr) :
  borrow_checks pr test_list_functions.
Proof.
  borrow_check.
Qed.
