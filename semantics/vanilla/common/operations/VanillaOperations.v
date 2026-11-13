From Stdlib Require Import List.
Require Import Mechanization.syntax.vanilla.Syntax.
Require Export Mechanization.semantics.vanilla.common.data.OperationsData.
Import ListNotations.

Fixpoint contains_ref (t : ty) : bool :=
  match t with
  | TUnit => false
  | TPair a b | TSum a b => contains_ref a || contains_ref b
  | TRef _ _ => true
  end.

Definition push_back(seg : dp_segment)(dp : direct_path) : direct_path :=
  dp ++ [seg].

(* as per page 170 of Son's thesis, fp cannot go through mutable borrow or shared loan.
Basically it means the given value is not borrowed
 *)
Definition dp_inside_borrowed_val(dp : direct_path) : Prop :=
  In PiUnloan dp \/ In PiUnbor dp.
