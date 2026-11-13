Require Import Mechanization.syntax.vanilla.Syntax Mechanization.semantics.common.operations.CommonOperations Mechanization.semantics.vanilla.common.operations.VanillaOperations.
Require Mechanization.semantics.vanilla.concrete.data.State Mechanization.semantics.vanilla.concrete.BCSemantics.
Require Mechanization.semantics.vanilla.concrete.data.Values Mechanization.semantics.vanilla.concrete.operations.ValueOperations.
From Stdlib Require Import List.
Import ListNotations.

Module BCState := Mechanization.semantics.vanilla.concrete.data.State.
Module BCValues := Mechanization.semantics.vanilla.concrete.data.Values.

(** The state [main] starts from. *)
Definition main_init (localty : ty) : BCState.state :=
  {| BCState.frames :=
       [{| BCState.locv := Mechanization.semantics.vanilla.concrete.operations.ValueOperations.bot_of localty;
           BCState.inv := BCValues.VUnit;
           BCState.retv := BCValues.VBot TUnit |}];
     BCState.anons := [] |}.

