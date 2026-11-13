(*! The invariants of LLBC+ states that the soundness proof carries. *)

From Stdlib Require Import List.
Require Import Mechanization.semantics.vanilla.combined.PlusSemantics.
Require Import Mechanization.semantics.vanilla.combined.data.State Mechanization.semantics.vanilla.combined.PlusSemantics.
Require Import Mechanization.semantics.vanilla.symbolic.data.Values.
Require Import Mechanization.semantics.vanilla.symbolic.operations.ValueOperations.
Require Import Mechanization.syntax.vanilla.Syntax Mechanization.semantics.common.operations.CommonOperations Mechanization.semantics.vanilla.common.operations.VanillaOperations.
Require Import Mechanization.semantics.common.data.Base Mechanization.semantics.common.operations.CommonOperations.
Require Import Mechanization.semantics.vanilla.common.operations.VanillaOperations.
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

(** The content of a shared loan is not itself a shared loan.  [ShrBorrowReuse]
    borrows an existing loan under its own label and never wraps a second one
    around it. *)
Definition shr_loans_not_nested (o : state) : Prop :=
  forall w dp l u, In w (state_vals o) -> dp_applies dp w (VShrLoan l u) ->
    forall l2 u', u <> VShrLoan l2 u'.

(** [ReorgEndMutBor] puts the borrowed value where the mutable loan was, so
    without the first conjunct it could nest a shared loan under another. *)
Definition loans_wf (o : state) : Prop :=
  shr_loans_no_mut_loans o /\ shr_loans_not_nested o.

(** * Ignored values *)

(** [VIgnored] stands only as the content of a mutable borrow that is a whole
    abstraction element: [proj_input], [init_extern] and [ToAbsMutBorrow] put
    it there and nothing else creates one.  A read reaches an abstraction only
    under a shared loan, so it never sees a [VIgnored]. *)
Definition ignored_home (e : val) : Prop := exists l t, e = VMutBor l (VIgnored t).

(** The simulation needs it: when the right ends an abstraction, its
    [VMutBor l (VIgnored t)] comes back as [VMutBor l σ], and a left anon
    holding the same borrow over [VIgnored] has no rule that turns the leaf
    into a symbolic. *)
Definition ignored_wf (o : state) : Prop :=
  (forall y, In y (frame_vals o ++ anons o) -> no_ignored y) /\
  (forall a y, In a (abs o) -> In y a -> no_ignored y \/ ignored_home y).

(** * Abstraction elements *)

(** A loan or a borrow, holding no location below its root.  The element
    builders emit this shape, [ToAbsSharedLoan] asks it of the loan content it
    moves in, and a loan held by an abstraction is dropped with its content
    when it ends ([give_back]). *)
Inductive elem_shape : val -> Prop :=
  | ElemMutLoan : forall l t, elem_shape (VMutLoan l t)
  | ElemShrLoan : forall l c, val_has_no_locs c -> elem_shape (VShrLoan l c)
  | ElemShrBor : forall l t, elem_shape (VShrBor l t)
  | ElemMutBor : forall l c, val_has_no_locs c -> elem_shape (VMutBor l c).

Definition abs_locs_wf (o : state) : Prop :=
  forall a e, In a (abs o) -> In e a -> elem_shape e.

(** * Bottoms *)

(** A bottom sits under no mutable borrow and no shared loan.  Moves never
    pass a borrow, the end-borrow rules write a bottom only at the
    borrow, and every other write is bottom-free.  [ToAbsMutBorrow] and
    [LeToSymbolic] ask [no_bottoms] of a borrowed value, which this gives. *)
Definition bot_plain (x : val) : Prop :=
  forall dp t, dp_applies dp x (VBot t) -> ~ dp_inside_borrowed_val dp.

Definition bots_plain (o : state) : Prop :=
  forall x, In x (state_vals o) -> bot_plain x.

(** * Symbolic values *)

(** A pair-typed symbolic leaf has no tree for [LeToSymbolic] to split into
    leaves ([symbolize_tree], proofs/vanilla/simulation/SymExpansion.v). *)
Definition no_sym_pair (w : val) : Prop :=
  ~ exists dq ta tb, dp_applies dq w (VSymbolic (TPair ta tb)).

(** The simulation needs it too: when the right ends an abstraction, a
    mutable borrow comes back over [sym_of t], a pair of leaves, and a left
    value holding one pair-typed leaf there has no rule that splits it. *)
Definition sym_pair_free (o : state) : Prop :=
  forall y, In y (state_vals o) -> no_sym_pair y.

(** * Labels *)

(** [ReorgEndShrLoan] only asks that no shared borrow of the loan is left;
    [LeEndSharedLoan] asks that the label is gone.  The three invariants below
    close that gap, which is what lifting a shared-loan ending through
    refinement needs (counterexamples/SharedLoanMonotonicityDuplicateOwner.v
    on the experiment/reorg-counterexamples branch). *)

Fixpoint val_loan_labels (v : val) : list loc :=
  match v with
  | VPair a b => val_loan_labels a ++ val_loan_labels b
  | VLeft a _ | VRight _ a => val_loan_labels a
  | VMutLoan l _ => [l]
  | VShrLoan l a => l :: val_loan_labels a
  | VMutBor _ a => val_loan_labels a
  | _ => []
  end.

Fixpoint val_mut_borrow_labels (v : val) : list loc :=
  match v with
  | VPair a b => val_mut_borrow_labels a ++ val_mut_borrow_labels b
  | VLeft a _ | VRight _ a => val_mut_borrow_labels a
  | VShrLoan _ a => val_mut_borrow_labels a
  | VMutBor l a => l :: val_mut_borrow_labels a
  | _ => []
  end.

(** No label has two loans.  [LeRename] renames a mutable label only while
    its borrow is present.  With a second loan of the label, the right can
    rename it and end the borrow into one loan; the left, ending the borrow
    into either loan, keeps the other under the old label with no borrow,
    and no rule renames it. *)
Definition unique_loans (o : state) : Prop :=
  NoDup (flat_map val_loan_labels (state_vals o)).

(** A label used by a shared loan or borrow is used by no mutable one. *)
Definition kinds_dont_mix (o : state) : Prop :=
  forall l, state_contains_shr_loan l o \/ state_contains_shr_bor l o ->
    ~ state_contains_mut_loan l o /\ ~ state_contains_mut_bor l o.

(** No label has two mutable borrows.  The [LeRename] cases of the
    simulation read the renamed borrow's single position from it. *)
Definition unique_mut_borrows (o : state) : Prop :=
  NoDup (flat_map val_mut_borrow_labels (state_vals o)).

(** * Shared borrows *)

(** A shared borrow has a loan of its label and type somewhere in the
    state, unless it is a whole anonymous value or abstraction element: the
    callee's external borrows ([init_extern]) live there, as elements and,
    once [ReorgEndAbstraction] releases them, as anonymous values. *)
Definition shr_bors_have_loans (o : state) : Prop :=
  forall w dp l t,
    In w (state_vals o) -> dp_applies dp w (VShrBor l t) ->
    (exists u, state_contains (VShrLoan l u) o /\ ty_of u = t) \/
    (~ In w (frame_vals o) /\ dp = []).

Record state_wf (o : state) : Prop := {
  wf_loans : loans_wf o;
  wf_ignored : ignored_wf o;
  wf_abs : abs_locs_wf o;
  wf_bots : bots_plain o;
  wf_sym : sym_pair_free o;
  wf_loans_unique : unique_loans o;
  wf_kinds_separate : kinds_dont_mix o;
  wf_mut_borrows_unique : unique_mut_borrows o;
  wf_shr_bors_loaned : shr_bors_have_loans o;
}.
