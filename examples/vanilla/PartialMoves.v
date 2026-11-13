(*! Aeneas tests/src/issue-194-recursive-struct-projector.rs, get_val and
    get_left, and tests/src/options.rs, test_unwrap_or, commit 88e5db37.

    https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/issue-194-recursive-struct-projector.rs#L2-L8

    struct AVLNode<T> {
        value: T,
        left: AVLTree<T>,
        right: AVLTree<T>,
    }

    type AVLTree<T> = Option<Box<AVLNode<T>>>;

    Types, Rust -> LLBC:
    - [T] -> [tbool];
    - [AVLNode<bool>] -> [tnode = TPair tbool (TPair topt topt)]: field
      [value] is projection 0, field [left] is projection 0 of projection 1,
      field [right] is projection 1 of projection 1;
    - [AVLTree<bool>] -> [topt = TSum TUnit tbool]: [None] is [Left], [Some]
      is [Right]; the payload [Box<AVLNode<bool>>] is cut to the [tbool] of
      the child's field [value];
    - [Option<bool>] -> [topt];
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

Definition topt : ty := TSum TUnit tbool.
Definition tnode : ty := TPair tbool (TPair topt topt).

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/issue-194-recursive-struct-projector.rs#L10-L12

     fn get_val<T>(x: AVLNode<T>) -> T {
         x.value
     }

   Variables, Rust -> LLBC: [x] is [InVar]; the result is [RetVar]. *)
Definition get_val : fndecl := {|
  name := "get_val";
  arg := tnode; local := TUnit; ret := tbool;
  body := block [
    (* x.value *)
    $( retv ) ::= RvOp (OpMove $( inv . 0 ));
    SRet]
|}.

Lemma get_val_checks (pr : program) : borrow_checks pr get_val.
Proof.
  borrow_check.
Qed.

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/issue-194-recursive-struct-projector.rs#L14-L16

     fn get_left<T>(x: AVLNode<T>) -> AVLTree<T> {
         x.left
     }

   Variables, Rust -> LLBC: [x] is [InVar]; the result is [RetVar]. *)
Definition get_left : fndecl := {|
  name := "get_left";
  arg := tnode; local := TUnit; ret := topt;
  body := block [
    (* x.left *)
    $( retv ) ::= RvOp (OpMove $( inv . 1 . 0 ));
    SRet]
|}.

Lemma get_left_checks (pr : program) : borrow_checks pr get_left.
Proof.
  borrow_check.
Qed.

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/options.rs#L3-L5

     fn test_unwrap_or<T>(x: Option<T>, default: T) -> T {
         x.unwrap_or(default)
     }

   with the call [x.unwrap_or(default)] replaced by the body of
   [Option::unwrap_or] (Rust core library):

     match self {
         Some(x) => x,
         None => default,
     }

   Variables, Rust -> LLBC: [x] is projection 0 of [InVar], [default] is
   projection 1 of [InVar]; the result is [RetVar]. *)
Definition test_unwrap_or : fndecl := {|
  name := "test_unwrap_or";
  arg := TPair topt tbool; local := TUnit; ret := tbool;
  body :=
    (* match x *)
    SMatch $( inv . 0 )
      (* None => default *)
      (block [$( retv ) ::= RvOp (OpMove $( inv . 1 )); SRet])
      (* Some(x) => x *)
      (block [$( retv ) ::= RvOp (OpMove $( inv . 0 . 1 )); SRet])
|}.

Lemma test_unwrap_or_checks (pr : program) : borrow_checks pr test_unwrap_or.
Proof.
  borrow_check.
Qed.
