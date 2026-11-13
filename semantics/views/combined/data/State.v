(*! The LLBC+ state of the views calculus: the concrete frame stack, the
    anonymous values and the region abstractions of the symbolic side. *)

Require Import Mechanization.semantics.views.symbolic.data.Values.

Definition region_abs : Type :=
  list val.

Record frame : Type := {
  locv : val;
  inv : val;
  retv : val;
}.

Record state : Type := {
  frames : list frame;
  anons : list val;
  abs : list region_abs;
}.
