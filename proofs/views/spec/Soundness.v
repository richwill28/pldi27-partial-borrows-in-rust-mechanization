Require Import Mechanization.semantics.views.concrete.ConcreteSemantics.
From Stdlib Require Import List.
Import ListNotations.

(** The state [main] starts from. *)
Definition main_init (localty : ty) : state :=
  {| frames := [{| locv := bot_of localty; inv := VUnit; retv := VBot TUnit |}];
     anons := [] |}.
