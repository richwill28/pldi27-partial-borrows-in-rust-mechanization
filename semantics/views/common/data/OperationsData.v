Require Import Mechanization.syntax.views.Syntax.

Inductive dp_segment :=
  | PiUnloan
  | PiProj : nat -> dp_segment
  (* into the value of the mutable entry covering part [q] *)
  | PiUnbor : viewpoint -> dp_segment.

Definition direct_path :=
  list dp_segment.

(** The entry covering part [snd dea] of the reference at [fst dea].  A
    shared or dead entry holds no value, so no direct path reaches it. *)
Definition direct_entry_addr : Type :=
  direct_path * viewpoint.
