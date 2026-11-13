Require Import Stdlib.Strings.String.

(** Reference modes, places and function names, the syntax both variants
    share. *)

Inductive tyref_mode : Type :=
  | TMut : tyref_mode
  | TShr : tyref_mode.

(* A path is read from the root outwards: [PDeref (PProj 0 PNil)] is ( *x).0. *)
Inductive projection : Type :=
  | PNil : projection
  | PDeref : projection -> projection
  | PProj : nat -> projection -> projection.

Definition fn : Type := string.

(* LLBC has three variables. *)
Inductive var : Type :=
  | LocVar  (* a local variable *)
  | InVar   (* the function's argument *)
  | RetVar. (* the function's return value *)

Definition place : Type := projection * var.
