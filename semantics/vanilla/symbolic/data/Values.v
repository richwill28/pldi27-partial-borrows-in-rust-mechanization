Require Import Mechanization.syntax.vanilla.Syntax.
Require Import Mechanization.semantics.common.data.Base.

(* The thesis leaves loans, shared borrows and sum injections untyped, so a
   value may have several types: a loan has every type, [borrow^s l] has
   [&'a T] for every [T], and [Left v] has [T + U] for every [U].  Here those
   three constructors carry the missing type, so every value has exactly one
   type, [ValueOperations.ty_of], and [val_ty v t] is [ty_of v = t]; in particular
   [E-Move] leaves a bottom of the moved value's type.  Sum arguments follow
   the sum's order: [VLeft v t1 : TSum t0 t1], [VRight t0 v : TSum t0 t1];
   [VShrBor l t : TRef TShr t]; [VMutLoan l t : t]. *)
Inductive val : Type :=
  | VUnit : val
  | VSymbolic : ty -> val
  | VPair : val -> val -> val
  | VLeft : val -> ty -> val
  | VRight : ty -> val -> val
  | VBot : ty -> val
  | VMutLoan : loc -> ty -> val
  | VShrLoan : loc -> val -> val
  | VMutBor : loc -> val -> val
  | VShrBor : loc -> ty -> val
  | VIgnored : ty -> val.  (* used in region abstractions *)
