Require Import Mechanization.syntax.common.Syntax.
Require Import Mechanization.semantics.vanilla.common.data.OperationsData.

(* Value address. Value can be either in a variable or in an abstraction *)
Inductive val_addr : Type :=
| Var : var -> val_addr
| Anon : nat -> val_addr
(* index of region abstraction, and value index within the region abstraction *)
| InAbs : nat -> nat -> val_addr.

Definition full_path : Type := val_addr * direct_path.
