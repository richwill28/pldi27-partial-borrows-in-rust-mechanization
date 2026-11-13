Require Import Stdlib.Strings.String.
Require Import Stdlib.Lists.List.
Require Export Mechanization.syntax.common.Syntax.
Import ListNotations.

Inductive ty : Type :=
  | TRef : tyref_mode -> ty -> ty
  | TUnit : ty
  | TPair : ty -> ty -> ty
  | TSum : ty -> ty -> ty.

Inductive op : Type :=
  | OpMove : place -> op
  | OpUnit : op
  | OpPair : op -> op -> op
  (* The type argument is the branch the injection does not occupy, in sum
     order: [OpLeft op t1 : TSum t0 t1], [OpRight t0 op : TSum t0 t1].  See
     the note on [val] in semantics/vanilla/symbolic/data/Values.v. *)
  | OpLeft : op -> ty -> op
  | OpRight: ty -> op -> op.

(** Variables *)

(** Rvalues *)

Inductive rv : Type :=
  | RvOp : op -> rv
  | RvRefMut : place -> rv
  | RvRefShr : place -> rv.

(** Statements *)

Inductive stmt : Type :=
  | SNil : stmt
  | SSeq : stmt -> stmt -> stmt
  | SAssign : place -> rv -> stmt
  | SMatch : place -> stmt -> stmt -> stmt
  | SRet : stmt
  | SPanic : stmt
  | SCall : place -> fn -> op -> stmt.

(** Function Declarations *)

Record fndecl : Type := {
  name : fn;
  arg : ty;
  local: ty;
  ret : ty;
  body : stmt
}.

Definition program : Type := list (fn * fndecl).
