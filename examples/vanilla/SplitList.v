(*! Aeneas tests/src/no_nested_borrows.rs, commit 88e5db37: split_list and
    test_split_list.

    https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/no_nested_borrows.rs#L12-L15

    pub enum List<T> {
        Cons(T, Box<List<T>>),
        Nil,
    }

    Types, Rust -> LLBC:
    - [T], [i32] -> [tbool];
    - [List<bool>] -> [tlist = TSum tcons TUnit], [tcons = TPair tbool tlist0]:
      [Cons] is [Left], [Nil] is [Right]; the [Cons] fields are projections
      0 and 1 of the [Left] payload; [Box] is dropped;
    - the tail [List<bool>] is cut one level down to
      [tlist0 = TSum tcons0 TUnit], [tcons0 = TPair tbool TUnit]: its own
      tail is [TUnit];
    - [(T, List<T>)] -> [TPair tbool tlist0];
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
Definition tcons : ty := TPair tbool tlist0.
Definition tlist : ty := TSum tcons TUnit.

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/no_nested_borrows.rs#L176-L181

     pub fn split_list<T>(l: List<T>) -> (T, List<T>) {
         match l {
             List::Cons(hd, tl) => (hd, *tl),
             _ => panic!(),
         }
     }

   Variables, Rust -> LLBC: [l] is [InVar]; [hd] is projection 0 of the
   [Left] payload of [InVar], [tl] is projection 1 of it; the result is
   [RetVar]. *)
Definition split_list : fndecl := {|
  name := "split_list";
  arg := tlist; local := TUnit; ret := TPair tbool tlist0;
  body :=
    (* match l *)
    SMatch $( inv )
      (* List::Cons(hd, tl) => (hd, *tl) *)
      (block [
         $( retv ) ::=
           RvOp (OpPair (OpMove $( inv . 0 . 0 ))
                         (OpMove $( inv . 0 . 1 )));
         SRet])
      (* _ => panic!() *)
      SPanic
|}.

Lemma split_list_checks (pr : program) : borrow_checks pr split_list.
Proof.
  borrow_check.
Qed.

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/no_nested_borrows.rs#L184-L189

     pub fn test_split_list() {
         let l: List<i32> = List::Cons(0, Box::new(List::Nil));

         let (hd, tl) = split_list(l);
         assert!(hd == 0);
     }

   Variables, Rust -> LLBC: [l] is projection 0 of [LocVar]; [hd] is
   projection 0 of projection 1 of [LocVar], [tl] is projection 1 of
   projection 1 of [LocVar].  [0] is [false]; [assert!(hd == 0)] is a read
   of [hd]. *)
Definition test_split_list : fndecl := {|
  name := "test_split_list";
  arg := TUnit; local := TPair tlist (TPair tbool tlist0); ret := TUnit;
  body := block [
    (* let l: List<i32> = List::Cons(0, Box::new(List::Nil)); *)
    $( locv . 0 ) ::= RvOp (OpLeft (OpPair op_false (OpRight tcons0 OpUnit)) TUnit);
    (* let (hd, tl) = split_list(l); *)
    SCall $( locv . 1 ) "split_list" (OpMove $( locv . 0 ));
    (* assert!(hd == 0); *)
    read $( locv . 1 . 0 );
    $( retv ) ::= RvOp OpUnit;
    SRet]
|}.

Lemma test_split_list_checks (pr : program)(Hsplit : In ("split_list", split_list) pr) :
  borrow_checks pr test_split_list.
Proof.
  borrow_check.
Qed.
