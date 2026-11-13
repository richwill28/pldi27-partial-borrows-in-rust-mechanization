Require Import Mechanization.semantics.views.symbolic.data.Values.

Definition region_abs : Type :=
  list val.

Record frame : Type := {
  locv : val;
  inv : val;
  retv : val;
}.

Record state : Type := {
  vars : frame;
  anons : list val;
  abs : list region_abs;
}.
