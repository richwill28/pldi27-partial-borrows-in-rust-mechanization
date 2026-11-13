Require Import Mechanization.syntax.vanilla.Syntax Mechanization.semantics.common.operations.CommonOperations Mechanization.semantics.vanilla.common.operations.VanillaOperations.
Require Import Mechanization.semantics.common.data.Base Mechanization.semantics.common.operations.CommonOperations.
Require Import Mechanization.semantics.vanilla.symbolic.data.Values.
Require Import Mechanization.semantics.vanilla.symbolic.operations.ValueOperations.
Require Import Mechanization.semantics.vanilla.symbolic.data.State.
Require Import Mechanization.semantics.vanilla.symbolic.SymbolicSemantics.

(** As [ConcreteTyping.v], on symbolic states: all loans and borrows with
    the same label carry the same type, abstraction elements included. *)
Definition label_typed (Γ : loc -> ty) (v : val) : Prop :=
  match v with
  | VMutLoan l t => Γ l = t
  | VMutBor l w => Γ l = ty_of w
  | VShrLoan l w => Γ l = ty_of w
  | VShrBor l t => Γ l = t
  | _ => True
  end.

Definition labels_typed (Γ : loc -> ty) (o : state) : Prop :=
  forall v, state_contains v o -> label_typed Γ v.

Definition well_typed (o : state) : Prop :=
  exists Γ, labels_typed Γ o.
