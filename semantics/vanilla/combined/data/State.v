Require Import Mechanization.semantics.vanilla.symbolic.data.Values.

Record frame : Type := {
  locv : val;
  inv : val;
  retv : val;
}.

(* Region abstraction *)
Definition region_abs : Type := list val.

Record state : Type := {
  frames : list frame;
  anons : list val;
  abs: list region_abs;
}.
