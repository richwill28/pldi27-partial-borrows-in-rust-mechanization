Require Import Stdlib.Lists.List.
Require Import Mechanization.syntax.common.Syntax.
Require Import Mechanization.semantics.common.data.Base.
Require Export Mechanization.semantics.common.data.OperationsData.
Import ListNotations.

(** [outer] followed by [inner]. *)
Fixpoint projection_compose(outer : projection)(inner : projection) : projection :=
  match outer with
  | PDeref tl => PDeref (projection_compose tl inner)
  | PProj n tl => PProj n (projection_compose tl inner)
  | PNil => inner
  end.

Inductive list_update {A : Type} : nat -> A -> list A -> list A -> Prop :=
| LUpd :
  forall (i : nat)(v : A)(l l' : list A) l_hd vp l_tl,
    l = l_hd ++ vp :: l_tl ->
    l' = l_hd ++ v :: l_tl ->
    List.length l_hd = i ->
    list_update i v l l'.

(** Label renaming, the substitution [LeRename] applies. *)
Definition ren (l0 l1 l : loc) : loc :=
  if Nat.eqb l l0 then l1 else if Nat.eqb l l1 then l0 else l.
