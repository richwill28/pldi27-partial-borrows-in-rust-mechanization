Require Import Mechanization.syntax.common.Syntax.
Require Import Mechanization.semantics.common.data.OperationsData.
Require Import Mechanization.semantics.views.common.data.OperationsData.
Require Import Mechanization.semantics.views.concrete.data.State.

Inductive val_addr : Type :=
  | Inframes : nat -> var -> val_addr
  | Inanons : nat -> val_addr.

Definition full_path : Type :=
  val_addr * direct_path.

Definition full_entry_addr : Type :=
  val_addr * direct_entry_addr.

Inductive stmt_res : Type :=
  | NoFuel : stmt_res
  | Finished : res -> state -> stmt_res.
