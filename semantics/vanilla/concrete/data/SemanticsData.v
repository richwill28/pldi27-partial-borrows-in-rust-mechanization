Require Import Mechanization.syntax.common.Syntax.
Require Import Mechanization.semantics.common.data.OperationsData.
Require Import Mechanization.semantics.vanilla.common.data.OperationsData.
Require Import Mechanization.semantics.vanilla.concrete.data.State.

(*
Precise location of the variable. Used in Environment reorganizations, etc.
 *)
Inductive val_addr : Type :=
| Inframes : nat -> var -> val_addr
| Inanons : nat -> val_addr.

Definition full_path : Type := val_addr * direct_path.

Inductive stmt_res : Type :=
| NoFuel : stmt_res
| Finished : res -> state -> stmt_res.
