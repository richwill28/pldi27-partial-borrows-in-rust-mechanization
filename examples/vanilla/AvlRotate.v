(*! Aeneas tests/src/avl/src/avl.rs, commit 88e5db37: fragments of
    Node::rotate_left and Node::insert_in_left.

    https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/avl/src/avl.rs#L29-L34

    struct Node<T> {
        value: T,
        left: Option<Box<Node<T>>>,
        right: Option<Box<Node<T>>>,
        balance_factor: i8,
    }

    Types, Rust -> LLBC:
    - [Node<T>] -> [tnode = TPair topt tbool]: field [left] is projection 0,
      field [balance_factor] is projection 1; fields [value] and [right] are
      dropped;
    - [Option<Box<Node<T>>>] -> [topt = TSum TUnit tbool]: [None] is [Left],
      [Some] is [Right]; the payload [Box<Node<T>>] is the [tbool] of the
      child's field [balance_factor];
    - [balance_factor : i8] -> [tbool], [true] iff [balance_factor == 0].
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
Definition tnode : ty := TPair topt tbool.

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/avl/src/avl.rs#L41, https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/avl/src/avl.rs#L77-L90

     fn rotate_left(root: &mut Box<Node<T>>, mut z : Box<Node<T>>) {
         ...
         if let Some(x) = &mut root.left {
             if root.balance_factor == 0 {
                 x.balance_factor = 1;
                 root.balance_factor = -1;
             }
             else {
                 x.balance_factor = 0;
                 root.balance_factor = 0;
             }
         }
         else {
             panic!()
         }
     }

   Variables, Rust -> LLBC: [root] is [InVar], [x] is [LocVar]; [z] is
   dropped.  Lines 42-76 are dropped. *)
Definition rotate_left : fndecl := {|
  name := "rotate_left";
  arg := TRef TMut tnode; local := tref_b; ret := TUnit;
  body := block [
    (* if let Some(x) = &mut root.left *)
    SMatch $( [*inv] . 0 )
      (* else { panic!() } *)
      SPanic
      (block [
         $( locv ) ::= RvRefMut $( [*inv] . 0 . 1 );
         (* if root.balance_factor == 0 *)
         IF $( [*inv] . 1 )
         (* { x.balance_factor = 1; root.balance_factor = -1; } *)
         THEN (block [
           $( *locv ) ::= RvOp op_false;
           $( [*inv] . 1 ) ::= RvOp op_false])
         (* else { x.balance_factor = 0; root.balance_factor = 0; } *)
         ELSE (block [
           $( *locv ) ::= RvOp op_true;
           $( [*inv] . 1 ) ::= RvOp op_true])]);
    (* } *)
    $( retv ) ::= RvOp OpUnit;
    SRet]
|}.

Lemma rotate_left_checks (pr : program) : borrow_checks pr rotate_left.
Proof.
  borrow_check.
Qed.

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/avl/src/avl.rs#L356

     fn insert_in_opt_node(node: &mut Option<Box<Node<T>>>, value: T) -> bool

   The argument [value] is dropped. *)
Definition insert_in_opt_node : fndecl := stub "insert_in_opt_node" (TRef TMut topt) tbool.

Lemma insert_in_opt_node_checks (pr : program) : borrow_checks pr insert_in_opt_node.
Proof. stub_intro. Qed.

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/avl/src/avl.rs#L240-L243, https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/avl/src/avl.rs#L271-L275

     fn insert_in_left(node: &mut Box<Node<T>>, value: T) -> bool {
         if Tree::insert_in_opt_node(&mut node.left, value) {
             // We increased the height of the left node
             node.balance_factor -= 1;
             ...
         }
         else {
             // The height did not change
             false
         }
     }

   Variables, Rust -> LLBC: [node] is [InVar]; the temporary [&mut node.left]
   is [LocVar]; the call's result is [RetVar]; [value] is dropped.  Lines
   244-270 are dropped, and the then-branch returns the call's result.
   [-= 1] is a read, then a write of [false]. *)
Definition insert_in_left : fndecl := {|
  name := "insert_in_left";
  arg := TRef TMut tnode; local := TRef TMut topt; ret := tbool;
  body := block [
    (* if Tree::insert_in_opt_node(&mut node.left, value) *)
    $( locv ) ::= RvRefMut $( [*inv] . 0 );
    SCall $( retv ) "insert_in_opt_node" (OpMove $( locv ));
    IF $( retv )
    (* { node.balance_factor -= 1; ... } *)
    THEN (block [
      read $( [*inv] . 1 );
      $( [*inv] . 1 ) ::= RvOp op_false;
      SRet])
    (* else { false } *)
    ELSE SRet]
|}.

Lemma insert_in_left_checks (pr : program)(Hf : In ("insert_in_opt_node", insert_in_opt_node) pr) :
  borrow_checks pr insert_in_left.
Proof.
  borrow_check.
Qed.
