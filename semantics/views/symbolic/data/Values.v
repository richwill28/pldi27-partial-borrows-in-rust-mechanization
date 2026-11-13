Require Import Mechanization.syntax.views.Syntax.
Require Import Mechanization.semantics.common.data.Base.

Inductive val :=
  | VUnit
  | VPair : val -> val -> val
  | VLeft : val -> ty -> val
  | VRight : ty -> val -> val
  | VBot : ty -> val
  | VMutLoan : loc -> ty -> val
  | VShrLoan : loc -> val -> val
(*            type of the referent. We need it because borrow may be partial and may not contain the full type *)
  | VBorrow : ty -> borrow_content -> val
  | VSymbolic : ty -> val
  | VIgnored : ty -> val

(* [BDead k] is an entry of mode [k] that has been ended: its part is back
   with the owner, and no path enters it.  It keeps the mode so the
   reference keeps its type. *)
with borrow_entry :=
  | BMut : loc -> val -> borrow_entry
  | BShared : loc -> ty -> borrow_entry
  | BDead : tyref_mode -> borrow_entry

with borrow_content :=
  | SingleBorrow : viewpoint -> borrow_entry -> borrow_content
  | DoubleBorrow : borrow_entry -> borrow_entry -> borrow_content.

Scheme val_ind_mut := Induction for val Sort Prop
with borrow_entry_ind_mut := Induction for borrow_entry Sort Prop
with borrow_content_ind_mut := Induction for borrow_content Sort Prop.
