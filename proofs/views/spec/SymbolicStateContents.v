From Stdlib Require Import List.
Require Import Mechanization.semantics.views.symbolic.data.State Mechanization.semantics.views.symbolic.SymbolicSemantics.
Import ListNotations.

(** Every top-level value of [o]: the frame slots, the anons, the
    abstraction elements. *)
Definition state_vals (o : state) : list val :=
  [locv (vars o); inv (vars o); retv (vars o)] ++ anons o ++ concat (abs o).
