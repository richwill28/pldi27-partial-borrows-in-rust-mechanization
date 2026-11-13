Require Import Mechanization.syntax.vanilla.Syntax.
Require Import Mechanization.semantics.common.data.Base.

(* Typed loans, shared borrows and sums as in [val] of symbolic/data/Values.v. *)
Inductive val : Type :=
  | VUnit : val
  | VPair : val -> val -> val
  | VBot : ty -> val
  | VMutLoan : loc -> ty -> val
  | VShrLoan : loc -> val -> val
  | VLeft : val -> ty -> val
  | VRight : ty -> val -> val
  | VMutBor : loc -> val -> val
  | VShrBor : loc -> ty -> val.
