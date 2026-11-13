Require Import Mechanization.semantics.views.concrete.ConcreteSemantics.

(** [EBorrow] types a new reference with [place_type], a walk over types
    that reads each annotation on the way; the omitted field of a partial
    view has no value to read it from.  So a views step depends on the
    annotations, and a theorem about views runs needs them to agree with the
    values at the start and after every step.  This file defines that
    agreement.  Vanilla types every reference from the value it reads, so
    its theorems hold on every state; [backward_compatible] assumes the
    agreement on the vanilla start state.
    Where they disagree the two runs part: from [x ↦ shr_bor⁰ : &()] and
    [y ↦ shr_loan⁰ ((), ())], vanilla's [&( *x).0] reads field 0 of the loan
    and mints a borrow, while views walks [x]'s annotation to [()], which has
    no field 0, and is stuck.  The agreement is one type per label, carried
    by each of its loans and borrows ([labels_typed]), and each reference's
    entries fitting its annotation ([refs_well_typed]).  Vanilla runs keep it
    (proofs/vanilla/invariants/ConcreteTyping.v), and the views LLBC+
    invariant carries it as [refs_fit] and [labels_typed]
    (proofs/views/spec/StateWF.v). *)

(** Part [q] of the annotation [t] has the type of the entry covering it. *)
Definition entry_fits (t : ty) (q : viewpoint) (b : borrow_entry) : Prop :=
  match b with
  | BMut _ v => viewpoint_type t q = Some (ty_of v)
  | BShared _ u => viewpoint_type t q = Some u
  | BDead _ => True
  end.

(** The annotation [t] agrees with the entries: each covered part of [t] has
    its entry's type.  For a single partial view the type of the other field
    comes from the annotation alone. *)
Definition entries_well_typed (t : ty) (bc : borrow_content) : Prop :=
  match bc with
  | SingleBorrow q b => entry_fits t q b
  | DoubleBorrow b0 b1 =>
      (exists a b, t = TPair a b) /\ entry_fits t VP0 b0 /\ entry_fits t VP1 b1
  end.

Fixpoint type_wf (t : ty) : Prop :=
  match t with
  | TUnit => True
  | TPair a b | TSum a b => type_wf a /\ type_wf b
  | TRef V u => type_wf u /\ view_applicable u V
  end.

Definition state_contains (v : val) (o : state) : Prop :=
  exists fp, fp_applies fp o v.

Definition entry_label_typed (Γ : loc -> ty) (b : borrow_entry) : Prop :=
  match b with
  | BMut l v => Γ l = ty_of v
  | BShared l u => Γ l = u
  | BDead _ => True
  end.

(** As [proofs/vanilla/spec/ConcreteTyping.v]: all loans and entries with the
    same label carry the same type, [Γ l].  This relates the two ends of a
    label: the loan on the owner's side and the entries that borrow it.
    [place_type] walks types, and at a dereference it reads the reference's
    annotation.  On such a state its result is the type of the value at the
    place. *)
Definition labels_typed (Γ : loc -> ty) (o : state) : Prop :=
  forall v, state_contains v o ->
    match v with
    | VMutLoan l t => Γ l = t
    | VShrLoan l w => Γ l = ty_of w
    | VBorrow _ bc => forall q b, vp_applies q bc b -> entry_label_typed Γ b
    | _ => True
    end.

(** Each value on its own: its type is well formed, and a reference's
    annotation [t] agrees with the entries it holds ([entries_well_typed]).  This
    is the per-value half of [well_typed]; the loans are [labels_typed]'s. *)
Definition refs_well_typed (o : state) : Prop :=
  forall v, state_contains v o ->
    type_wf (ty_of v) /\
    match v with
    | VBorrow t bc => entries_well_typed t bc
    | _ => True
    end.

(** [labels_typed] is across values: the two ends of each label agree.
    [refs_well_typed] is within one value: a reference's entries fit its own
    annotation. *)
Definition well_typed (o : state) : Prop :=
  (exists Γ, labels_typed Γ o) /\ refs_well_typed o.
