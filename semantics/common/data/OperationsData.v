Inductive mode : Type :=
  | MImm
  | MMut
  | MMove.

Inductive res : Type :=
  | RRet
  | RPanic
  | RUnit.
