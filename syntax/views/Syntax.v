From Stdlib Require Import List String Bool.
Require Export Mechanization.syntax.common.Syntax.

Import ListNotations.

(** The part of a referent one entry of a reference covers: all of it
    ([VPEpsilon]), or field 0 or field 1 of a pair.  Views go one field
    deep. *)
Inductive viewpoint := VPEpsilon | VP0 | VP1.

(** The view of a reference type [TRef V t]: which parts of [t] it borrows,
    and how.  [SingleView q k] borrows part [q] with mode [k];
    [DoubleView k0 k1] borrows field 0 with [k0] and field 1 with [k1]. *)
Inductive view :=
  | SingleView : viewpoint -> tyref_mode -> view
  | DoubleView : tyref_mode -> tyref_mode -> view.

Inductive ty :=
  | TUnit
  | TPair : ty -> ty -> ty
  | TSum : ty -> ty -> ty
  (* [t] is the whole referent, fields the view omits included. *)
  | TRef : view -> ty -> ty.

Inductive op :=
  | OpMove : place -> op
  | OpUnit
  | OpPair : op -> op -> op
  | OpLeft : op -> ty -> op
  | OpRight : ty -> op -> op.

Inductive rv :=
  | RvOp : op -> rv
  | RvBorrow : view -> place -> rv.

Inductive stmt :=
  | SNil
  | SAssign : place -> rv -> stmt
  | SSeq : stmt -> stmt -> stmt
  | SMatch : place -> stmt -> stmt -> stmt
  | SRet
  | SPanic
  | SCall : place -> string -> op -> stmt.

Record fndecl := {
  name : fn;
  arg : ty;
  local : ty;
  ret : ty;
  body : stmt
}.

Definition program :=
  list (fn * fndecl).
