Require Import Mechanization.syntax.common.Syntax.
Require Import Mechanization.semantics.views.common.data.OperationsData.

Inductive val_addr : Type :=
  | Var : var -> val_addr
  | Anon : nat -> val_addr
  | InAbs : nat -> nat -> val_addr.

Definition full_path : Type :=
  val_addr * direct_path.

Definition full_entry_addr : Type :=
  val_addr * direct_entry_addr.
