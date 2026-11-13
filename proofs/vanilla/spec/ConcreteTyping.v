Require Import Mechanization.syntax.vanilla.Syntax Mechanization.semantics.common.operations.CommonOperations Mechanization.semantics.vanilla.common.operations.VanillaOperations.
Require Import Mechanization.semantics.common.data.Base Mechanization.semantics.common.operations.CommonOperations.
Require Import Mechanization.semantics.vanilla.concrete.data.Values Mechanization.semantics.vanilla.concrete.operations.ValueOperations.
Require Import Mechanization.semantics.vanilla.concrete.data.State Mechanization.semantics.vanilla.concrete.BCSemantics.
Require Import Mechanization.semantics.vanilla.concrete.BCSemantics Mechanization.semantics.vanilla.concrete.operations.ValueOperations.

Definition state_contains (v : val) (o : state) : Prop :=
  exists fp, fp_applies fp o v.

(** All loans and borrows with the same label [l] carry the same type.  The
    loan of [l] holds a value of some type; [VMutLoan l t] and [VShrBor l t]
    store that type as [t], [VMutBor l w] and [VShrLoan l w] as [ty_of w],
    and the four equations say they all equal one type, [Γ l].  [Γ] only
    names that type per label: a label absent from [o] leaves [Γ l] free. *)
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
