From Stdlib Require Import List.
Require Export Mechanization.syntax.views.Syntax.
Require Export Mechanization.semantics.common.data.Base.
Require Export Mechanization.semantics.common.operations.CommonOperations.
Require Export Mechanization.semantics.views.common.data.OperationsData.
Import ListNotations.

(** The path selecting part [q] of a value: empty, [.0] or [.1].  A reference
    whose entry covers part [q] is entered by [*r] followed by this path, so
    a [VP0] reference reaches its field as [( *r).0] and has no [*r]; the
    place of part [q] of [p] is [projection_compose (fst p) (vp_to_projection q)]. *)
Definition vp_to_projection (q : viewpoint) : projection :=
  match q with
  | VPEpsilon => PNil
  | VP0 => PProj 0 PNil
  | VP1 => PProj 1 PNil
  end.

(** The type of part [q] of [t]; [None] when [t] has no such field. *)
Definition viewpoint_type (t : ty) (q : viewpoint) : option ty :=
  match q, t with
  | VPEpsilon, _ => Some t
  | VP0, TPair a _ => Some a
  | VP1, TPair _ b => Some b
  | _, _ => None
  end.

(** [V] borrows only parts [t] has. *)
Definition view_applicable (t : ty) (V : view) : Prop :=
  match V with
  | SingleView q _ => exists u, viewpoint_type t q = Some u
  | DoubleView _ _ => exists a b, t = TPair a b
  end.

(** The type of the place [p] in a value of type [t], walking [p] over types:
    a dereference enters the reference's annotation, the whole referent. *)
Fixpoint projected_type (t : ty) (p : projection) {struct p} : option ty :=
  match p with
  | PNil =>
      Some t
  | PDeref tail =>
      match t with
      | TRef _ u => projected_type u tail
      | _ => None
      end
  | PProj i tail =>
      match t, i with
      | TPair a _, 0 | TSum a _, 0 => projected_type a tail
      | TPair _ b, 1 | TSum _ b, 1 => projected_type b tail
      | _, _ => None
      end
  end.

Fixpoint contains_ref (t : ty) : bool :=
  match t with
  | TUnit => false
  | TPair a b | TSum a b => contains_ref a || contains_ref b
  | TRef _ _ => true
  end.

Definition push_back (seg : dp_segment) (dp : direct_path) :=
  dp ++ [seg].

Definition dp_inside_borrowed_val (dp : direct_path) :=
  In PiUnloan dp \/ exists q, In (PiUnbor q) dp.
