Require Import Mechanization.syntax.common.Syntax.
Require Import Mechanization.semantics.common.data.OperationsData.
Require Import Mechanization.semantics.vanilla.common.data.OperationsData.
Require Import Mechanization.semantics.vanilla.combined.data.State.

(* Value address. Value can be either in a variable in some state frame or in an abstraction *)
Inductive val_addr : Type :=
| Inframes : nat -> var -> val_addr
| Inanons : nat -> val_addr
(* index of region abstraction, and value index within the region abstraction *)
| InAbs : nat -> nat -> val_addr.

Definition full_path : Type := val_addr * direct_path.

Inductive stmt_res : Type :=
| NoFuel : stmt_res
| Finished : res -> state -> stmt_res.
