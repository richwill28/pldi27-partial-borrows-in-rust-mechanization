Require Import Mechanization.syntax.vanilla.Syntax Mechanization.semantics.common.operations.CommonOperations Mechanization.semantics.vanilla.common.operations.VanillaOperations.
Require Import Stdlib.Strings.String.
Require Import Mechanization.semantics.common.data.Base Mechanization.semantics.common.operations.CommonOperations.

Require Import Mechanization.semantics.vanilla.symbolic.data.Values.

Require Import Stdlib.Lists.List.
Import ListNotations.
From Stdlib Require Import Bool.
From Stdlib Require Import Arith.PeanoNat.
Require Import Mechanization.semantics.vanilla.common.operations.VanillaOperations.

(** A bottom or symbolic value of pair type is the pair of its components'
    values: the leaves only ever carry non-pair types, so a write below such
    a value finds its components in place and no rule has to expand it.
    ([VIgnored] stays a leaf: it is never read below.)  Every rule that mints
    a bottom or a symbolic value mints these trees.  The thesis keeps one
    leaf at any type and expands a symbolic pair on demand
    (Reorg-SymbolicPair, Fig. 10.2 p. 179); a leaf of pair type carries
    nothing beyond its type, so the tree is that expansion done when the
    value is minted.  [LeMoveValue] and [LeToSymbolic] act on non-pair values
    only, so what one side of the simulation moves into anons leaf by leaf,
    the other moves on the same paths. *)
Fixpoint bot_of (t : ty) : val :=
  match t with
  | TPair ta tb => VPair (bot_of ta) (bot_of tb)
  | _ => VBot t
  end.

Fixpoint sym_of (t : ty) : val :=
  match t with
  | TPair ta tb => VPair (sym_of ta) (sym_of tb)
  | _ => VSymbolic t
  end.

Inductive dp_applies : direct_path -> val -> val -> Prop :=
  | DPNil : forall (v : val), dp_applies [] v v
  | DPPair0 :
    forall (v0 v1 v: val)(dp : direct_path),
      dp_applies dp v0 v ->
      dp_applies ((PiProj 0) :: dp) (VPair v0 v1) v
  | DPPair1 :
    forall (v0 v1 v : val)(dp : direct_path),
      dp_applies dp v1 v ->
      dp_applies ((PiProj 1) :: dp) (VPair v0 v1) v
  | DPLeft :
    forall (v0 v : val)(t : ty)(dp : direct_path),
      dp_applies dp v0 v ->
      dp_applies ((PiProj 0) :: dp) (VLeft v0 t) v
  | DPRight :
    forall (v0 v : val)(t : ty)(dp : direct_path),
      dp_applies dp v0 v ->
      dp_applies ((PiProj 1) :: dp) (VRight t v0) v
  | DPUnloan :
    forall (v0 v : val)(l : loc)(dp : direct_path),
      dp_applies dp v0 v ->
      dp_applies (PiUnloan :: dp) (VShrLoan l v0) v
  | DPUnbor :
    forall (v0 v : val)(l : loc)(dp : direct_path),
      dp_applies dp v0 v ->
      dp_applies ((PiUnbor) :: dp) (VMutBor l v0) v.

Definition has_bottom(v : val) : Prop :=
  exists dp t, dp_applies dp v (VBot t).
Definition no_bottoms(v : val) : Prop := not (has_bottom v).
Definition has_ignored(v : val) : Prop :=
  exists dp t, dp_applies dp v (VIgnored t).
Definition no_ignored(v : val) : Prop := not (has_ignored v).
Definition has_mut_loan(v : val) : Prop :=
  exists dp l t, dp_applies dp v (VMutLoan l t).
Definition no_mut_loans (v : val) : Prop := not (has_mut_loan v).
Definition has_shr_loan (v : val) : Prop :=
  exists dp l v', dp_applies dp v (VShrLoan l v').
Definition no_loans (v : val) : Prop := not (has_mut_loan v) /\ not (has_shr_loan v).

Definition has_mut_bor(v : val) : Prop :=
  exists dp l v', dp_applies dp v (VMutBor l v').
Definition has_shr_bor(v : val) : Prop :=
  exists dp l t, dp_applies dp v (VShrBor l t).

Definition no_borrows(v : val) : Prop := not (has_mut_bor v) /\ not (has_shr_bor v).

Fixpoint ty_of (v : val) : ty :=
  match v with
  | VUnit => TUnit
  | VSymbolic t | VBot t | VIgnored t => t
  | VPair v0 v1 => TPair (ty_of v0) (ty_of v1)
  | VLeft v0 t1 => TSum (ty_of v0) t1
  | VRight t0 v1 => TSum t0 (ty_of v1)
  | VMutLoan _ t => t
  | VShrLoan _ v => ty_of v
  | VMutBor _ v => TRef TMut (ty_of v)
  | VShrBor _ t => TRef TShr t
  end.

Definition val_ty (v : val) (t : ty) : Prop := ty_of v = t.

Fixpoint has_outer_loan_b (v : val) : bool :=
  match v with
  | VMutLoan _ _ => true
  | VShrLoan _ _ => true
  | VPair v1 v2 => has_outer_loan_b v1 || has_outer_loan_b v2
  | VLeft v _ => has_outer_loan_b v
  | VRight _ v => has_outer_loan_b v
  | VMutBor _ _ | VShrBor _ _ => false
  | VSymbolic _ => false
  | VBot _ => false
  | VIgnored _ => false
  | VUnit => false
  end.

Definition has_outer_loan(v : val) : Prop := has_outer_loan_b v = true.

Inductive is_mut_bor : loc -> val -> Prop :=
| IsMutBor_ :
  forall l v, is_mut_bor l (VMutBor l v).

Inductive is_shr_bor : loc -> val -> Prop :=
| IsShrBor_ :
  forall l t, is_shr_bor l (VShrBor l t).

Inductive is_mut_loan : loc -> val -> Prop :=
| IsMutLoan_ :
  forall l t, is_mut_loan l (VMutLoan l t).

Inductive is_shr_loan : loc -> val -> Prop :=
| IsShrLoan_ :
  forall l v, is_shr_loan l (VShrLoan l v).

Inductive is_borrow_loan : loc -> val -> Prop :=
| IsMutBor :
  forall l v, is_borrow_loan l (VMutBor l v)
| IsShrBor :
  forall l t, is_borrow_loan l (VShrBor l t)
| IsMutLoan :
  forall l t, is_borrow_loan l (VMutLoan l t)
| IsShrLoan :
  forall l v, is_borrow_loan l (VShrLoan l v).

Inductive val_contains_loc : loc -> val -> Prop :=
| VCL :
  forall l dp v sv,
    dp_applies dp v sv ->
    is_borrow_loan l sv ->
    val_contains_loc l v.

Definition val_has_no_locs(v : val) : Prop :=
  forall l, ~ (val_contains_loc l v).

Fixpoint relabel_val (l l' : loc) (v : val) : val :=
  match v with
  | VMutLoan k t  => VMutLoan (ren l l' k) t
  | VShrLoan k v' => VShrLoan (ren l l' k) (relabel_val l l' v')
  | VMutBor  k v' => VMutBor  (ren l l' k) (relabel_val l l' v')
  | VShrBor  k t  => VShrBor  (ren l l' k) t
  | VPair v1 v2   => VPair (relabel_val l l' v1) (relabel_val l l' v2)
  | VLeft  v' t   => VLeft  (relabel_val l l' v') t
  | VRight t v'   => VRight t (relabel_val l l' v')
  | VUnit | VSymbolic _ | VBot _ | VIgnored _ => v
  end.

(** The value with its outer shared loans dropped (those not under a borrow)
    and their content kept: what a reader sees through it.  [LeReborrowSharedBorrow] puts it into the loan
    it mints inside the abstraction, so that the copy refines exactly as the
    original does and a bare symbolic is one [LeToSymbolic] away. *)
Fixpoint strip_outer_loans (v : val) : val :=
  match v with
  | VPair a b => VPair (strip_outer_loans a) (strip_outer_loans b)
  | VLeft a t => VLeft (strip_outer_loans a) t
  | VRight t a => VRight t (strip_outer_loans a)
  | VShrLoan _ u => strip_outer_loans u
  | VMutLoan _ _ | VMutBor _ _ | VShrBor _ _ | VUnit | VSymbolic _ | VBot _ | VIgnored _ => v
  end.

(* Writing through a path keeps the type of the value at the end of the path,
   which is what makes [ty_of] of every frame variable an invariant of a run. *)
Inductive val_updates : direct_path -> val -> val -> val -> Prop :=
| VBase :
  forall (v w : val),
    ty_of w = ty_of v ->
    val_updates [] v w w
| VSumLeft :
  forall (v w v' : val)(t : ty)(pi : direct_path),
    val_updates pi v w v' ->
    val_updates ((PiProj 0) :: pi) (VLeft v t) w (VLeft v' t)
| VSumRight :
  forall (v w v' : val)(t : ty)(pi : direct_path),
    val_updates pi v w v' ->
    val_updates ((PiProj 1) :: pi) (VRight t v) w (VRight t v')
| VPairLeft :
  forall (v0 v1 w v0' : val)(pi : direct_path),
    val_updates pi v0 w v0' ->
    val_updates ((PiProj 0) :: pi) (VPair v0 v1) w (VPair v0' v1)
| VPairRight :
  forall (v0 v1 w v1' : val)(pi : direct_path),
    val_updates pi v1 w v1' ->
    val_updates ((PiProj 1) :: pi) (VPair v0 v1) w (VPair v0 v1')
| VShrUnloan :
  forall (v w v' : val)(l : loc)(pi : direct_path),
    val_updates pi v w v' ->
    val_updates (PiUnloan :: pi) (VShrLoan l v) w (VShrLoan l v')
| VUnbor :
  forall (v w v' : val)(l : loc)(pi : direct_path),
    val_updates pi v w v' ->
    val_updates (PiUnbor :: pi) (VMutBor l v) w (VMutBor l v').

(** [ReorgEndAbstraction] reads the abstraction element by element.  Every
    element is a loan or a borrow ([abs_locs_wf], proofs/vanilla/spec/StateWF.v); a loan
    has no case, so an abstraction ends only once every loan it held is
    gone.  A mutable borrow hands out a fresh symbolic value of its content's
    type. *)
Inductive end_elem : val -> val -> Prop :=
| EndElemShr :
  forall l t,
    end_elem (VShrBor l t) (VShrBor l t)
| EndElemMut :
  forall l v,
    val_has_no_locs v ->
    end_elem (VMutBor l v) (VMutBor l (sym_of (ty_of v))).

Definition dp_inside_shared_loan(dp : direct_path) : Prop :=
  In PiUnloan dp.

(* [l] occurs as a shared loan somewhere inside [v] *)
Definition loan_inside (l : loc)(v : val) : Prop :=
  exists dp u, dp_applies dp v (VShrLoan l u).
