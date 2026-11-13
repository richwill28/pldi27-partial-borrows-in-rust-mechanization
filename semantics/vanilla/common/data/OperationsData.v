Inductive dp_segment : Type :=
  | PiUnloan : dp_segment
  | PiProj : nat -> dp_segment
  | PiUnbor : dp_segment.

Definition direct_path : Type := list dp_segment.
