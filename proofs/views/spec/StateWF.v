(*! The invariants of views LLBC+ states that the soundness proof carries:
    vanilla's [state_wf] (proofs/vanilla/spec/StateWF.v) with entries in
    place of borrows, a dead entry counted as a bottom, and [refs_fit]. *)

From Stdlib Require Import List.
Require Import Mechanization.semantics.views.combined.PlusSemantics.
Import ListNotations.

(** Every top-level value of [o]: each frame's slots, the anons, the
    abstraction elements. *)
Definition state_vals (o : state) : list val :=
  flat_map (fun f => [locv f; inv f; retv f]) (frames o)
  ++ anons o ++ concat (abs o).

Definition frame_vals (o : state) : list val :=
  flat_map (fun f => [locv f; inv f; retv f]) (frames o).

(** * Shared loans *)

Definition shr_loans_no_mut_loans (o : state) : Prop :=
  forall w dp l u, In w (state_vals o) -> dp_applies dp w (VShrLoan l u) -> no_mut_loans u.

Definition shr_loans_not_nested (o : state) : Prop :=
  forall w dp l u, In w (state_vals o) -> dp_applies dp w (VShrLoan l u) ->
    forall l2 u', u <> VShrLoan l2 u'.

Definition loans_wf (o : state) : Prop :=
  shr_loans_no_mut_loans o /\ shr_loans_not_nested o.

(** * Ignored values *)

(** [VIgnored] stands only as the content of a full-view mutable reference
    that is a whole abstraction element ([EntryToAbsMut], [proj_input],
    [init_extern]). *)
Definition ignored_home (e : val) : Prop :=
  exists l t u, e = VBorrow t (SingleBorrow VPEpsilon (BMut l (VIgnored u))).

(** Needed as vanilla's [ignored_wf] (proofs/vanilla/spec/StateWF.v). *)
Definition ignored_wf (o : state) : Prop :=
  (forall y, In y (frame_vals o ++ anons o) -> no_ignored y) /\
  (forall a y, In a (abs o) -> In y a -> no_ignored y \/ ignored_home y).

(** * Abstraction elements *)

(** A loan, or a full-view reference with one live entry, holding no
    location below its root.  [end_abstract_entry] has no case for a dead
    entry, so an element with one would keep its abstraction alive. *)
Inductive elem_shape : val -> Prop :=
  | ElemMutLoan : forall l t, elem_shape (VMutLoan l t)
  | ElemShrLoan : forall l c, val_has_no_locs c -> elem_shape (VShrLoan l c)
  | ElemShrBor : forall l t u, elem_shape (VBorrow t (SingleBorrow VPEpsilon (BShared l u)))
  | ElemMutBor : forall l t c, val_has_no_locs c -> elem_shape (VBorrow t (SingleBorrow VPEpsilon (BMut l c))).

Definition abs_locs_wf (o : state) : Prop :=
  forall a e, In a (abs o) -> In e a -> elem_shape e.

(** * Bottoms *)

(** A bottom, or a reference with a dead entry, sits under no mutable entry
    and no shared loan. *)
Definition bot_plain (x : val) : Prop :=
  (forall dp t, dp_applies dp x (VBot t) -> ~ dp_inside_borrowed_val dp) /\
  (forall dp t bc, dp_applies dp x (VBorrow t bc) -> has_dead_entry bc -> ~ dp_inside_borrowed_val dp).

Definition bots_plain (o : state) : Prop :=
  forall x, In x (state_vals o) -> bot_plain x.

(** * Symbolic values *)

Definition no_sym_pair (w : val) : Prop :=
  ~ exists dq ta tb, dp_applies dq w (VSymbolic (TPair ta tb)).

(** Needed as vanilla's [sym_pair_free]. *)
Definition sym_pair_free (o : state) : Prop :=
  forall y, In y (state_vals o) -> no_sym_pair y.

(** * Labels *)

Fixpoint val_loan_labels (v : val) : list loc :=
  match v with
  | VPair a b => val_loan_labels a ++ val_loan_labels b
  | VLeft a _ | VRight _ a => val_loan_labels a
  | VMutLoan l _ => [l]
  | VShrLoan l a => l :: val_loan_labels a
  | VBorrow _ (SingleBorrow _ (BMut _ a)) => val_loan_labels a
  | VBorrow _ (DoubleBorrow b0 b1) =>
      match b0 with BMut _ a => val_loan_labels a | _ => [] end ++
      match b1 with BMut _ a => val_loan_labels a | _ => [] end
  | _ => []
  end.

Fixpoint val_mut_entry_labels (v : val) : list loc :=
  match v with
  | VPair a b => val_mut_entry_labels a ++ val_mut_entry_labels b
  | VLeft a _ | VRight _ a => val_mut_entry_labels a
  | VShrLoan _ a => val_mut_entry_labels a
  | VBorrow _ (SingleBorrow _ (BMut l a)) => l :: val_mut_entry_labels a
  | VBorrow _ (DoubleBorrow b0 b1) =>
      match b0 with BMut l a => l :: val_mut_entry_labels a | _ => [] end ++
      match b1 with BMut l a => l :: val_mut_entry_labels a | _ => [] end
  | _ => []
  end.

(** No label has two loans; needed as vanilla's [unique_loans]. *)
Definition unique_loans (o : state) : Prop :=
  NoDup (flat_map val_loan_labels (state_vals o)).

(** A label used by a shared loan or entry is used by no mutable one. *)
Definition kinds_dont_mix (o : state) : Prop :=
  forall l, state_contains_shr_loan l o \/ state_contains_shr_bor l o ->
    ~ state_contains_mut_loan l o /\ ~ state_contains_mut_bor l o.

(** No label has two mutable entries. *)
Definition unique_mut_borrows (o : state) : Prop :=
  NoDup (flat_map val_mut_entry_labels (state_vals o)).

(** * Shared entries *)

(** A shared entry has a loan of its label somewhere in the state, unless it
    is the one entry of a full-view reference that is a whole anonymous value
    or abstraction element: the callee's external references ([init_extern])
    live there, as elements and, once [ReorgEndAbstraction] releases them, as
    anonymous values. *)
Definition shr_entries_have_loans (o : state) : Prop :=
  forall w dp t bc l,
    In w (state_vals o) -> dp_applies dp w (VBorrow t bc) -> has_shr_entry l (VBorrow t bc) ->
    state_contains_shr_loan l o \/
    (~ In w (frame_vals o) /\ dp = [] /\ exists u, bc = SingleBorrow VPEpsilon (BShared l u)).

(** * Typing *)

(** Part [q] of the annotation [t] has the type of the entry covering it. *)
Definition entry_fits (t : ty) (q : viewpoint) (b : borrow_entry) : Prop :=
  match b with
  | BMut _ v => viewpoint_type t q = Some (ty_of v)
  | BShared _ u => viewpoint_type t q = Some u
  | BDead _ => True
  end.

Fixpoint val_fit (v : val) : Prop :=
  match v with
  | VPair a b => val_fit a /\ val_fit b
  | VLeft a _ | VRight _ a | VShrLoan _ a => val_fit a
  | VBorrow t bc => content_fit t bc
  | _ => True
  end
with content_fit (t : ty) (bc : borrow_content) : Prop :=
  match bc with
  | SingleBorrow q b => entry_fits t q b /\ entry_fit b
  | DoubleBorrow b0 b1 => entry_fits t VP0 b0 /\ entry_fits t VP1 b1 /\ entry_fit b0 /\ entry_fit b1
  end
with entry_fit (b : borrow_entry) : Prop :=
  match b with
  | BMut _ a => val_fit a
  | _ => True
  end.

(** Every live entry of [o], nested ones included, has the type of the part
    of its reference's annotation that it covers ([entry_fits]).  The call
    case of the simulation needs it: the callee's signature gives each loan
    the type [viewpoint_type t q], and [MergeAbsMut] cancels that loan against
    the caller's entry only when the two types are equal. *)
Definition refs_fit (o : state) : Prop :=
  forall w, In w (state_vals o) -> val_fit w.

(** Every loan and live entry of a label carries the type [Γ l], as the
    concrete side's [labels_typed] (proofs/views/spec/ConcreteTyping.v).
    [place_type] walks a dereference of a shared entry through the entry's
    annotation, and the read goes to the loan; on such a state the two
    agree. *)
Fixpoint val_typed (Γ : loc -> ty) (v : val) : Prop :=
  match v with
  | VPair a b => val_typed Γ a /\ val_typed Γ b
  | VLeft a _ | VRight _ a => val_typed Γ a
  | VMutLoan l t => Γ l = t
  | VShrLoan l a => Γ l = ty_of a /\ val_typed Γ a
  | VBorrow _ bc => content_typed Γ bc
  | _ => True
  end
with content_typed (Γ : loc -> ty) (bc : borrow_content) : Prop :=
  match bc with
  | SingleBorrow _ b => entry_typed Γ b
  | DoubleBorrow b0 b1 => entry_typed Γ b0 /\ entry_typed Γ b1
  end
with entry_typed (Γ : loc -> ty) (b : borrow_entry) : Prop :=
  match b with
  | BMut l a => Γ l = ty_of a /\ val_typed Γ a
  | BShared l u => Γ l = u
  | BDead _ => True
  end.

Definition labels_typed (Γ : loc -> ty) (o : state) : Prop :=
  forall w, In w (state_vals o) -> val_typed Γ w.

Record state_wf (o : state) : Prop := {
  wf_loans : loans_wf o;
  wf_ignored : ignored_wf o;
  wf_abs : abs_locs_wf o;
  wf_bots : bots_plain o;
  wf_sym : sym_pair_free o;
  wf_loans_unique : unique_loans o;
  wf_kinds_separate : kinds_dont_mix o;
  wf_mut_borrows_unique : unique_mut_borrows o;
  wf_shr_entries_loaned : shr_entries_have_loans o;
  wf_refs_fit : refs_fit o;
  wf_labels_typed : exists Γ, labels_typed Γ o;
}.
