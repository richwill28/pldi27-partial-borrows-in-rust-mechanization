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
  (* [VBorrow t bc]: a reference to a referent of type [t] (the whole type,
     also for a partial view) whose borrowed parts are the entries of [bc] *)
  | VBorrow : ty -> borrow_content -> val

(* One borrowed part.  [BMut l v] holds the part's value [v]; the owner
   keeps [VMutLoan l _] in its place.  [BShared l u] reads the shared loan
   [l], whose value has type [u].  [BDead k] is an entry of mode [k] that
   has been ended: its part is back with the owner, and no path enters it.
   It keeps the mode so the reference keeps its type.  Entries end one at a
   time (ReorgEndMutEntry, ReorgEndShrEntry), so a reference can be dead in
   some parts and live in others. *)
with borrow_entry :=
  | BMut : loc -> val -> borrow_entry
  | BShared : loc -> ty -> borrow_entry
  | BDead : tyref_mode -> borrow_entry

(* [SingleBorrow q b]: [b] covers part [q] of the referent.
   [DoubleBorrow b0 b1]: [b0] covers field 0 and [b1] field 1. *)
with borrow_content :=
  | SingleBorrow : viewpoint -> borrow_entry -> borrow_content
  | DoubleBorrow : borrow_entry -> borrow_entry -> borrow_content.

Scheme val_ind_mut := Induction for val Sort Prop
with borrow_entry_ind_mut := Induction for borrow_entry Sort Prop
with borrow_content_ind_mut := Induction for borrow_content Sort Prop.
