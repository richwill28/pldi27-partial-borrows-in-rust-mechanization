Require Import Mechanization.semantics.views.concrete.data.Values.

Record frame : Type := {
  locv : val;
  inv : val;
  retv : val;
}.

Record state : Type := {
  frames : list frame;
  anons : list val;
}.
