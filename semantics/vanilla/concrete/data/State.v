Require Import Mechanization.semantics.vanilla.concrete.data.Values.

Record frame : Type := {
  locv : val;
  inv : val;
  retv : val;
}.

Record state : Type := {
  frames : list frame;
  anons : list val;
}.
