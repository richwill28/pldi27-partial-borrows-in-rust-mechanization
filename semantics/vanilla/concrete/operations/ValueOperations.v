Require Import Mechanization.syntax.vanilla.Syntax.
Require Import Mechanization.semantics.common.data.Base.
Require Import Mechanization.semantics.vanilla.common.operations.VanillaOperations.
Require Import Mechanization.semantics.vanilla.concrete.data.Values.

From Stdlib Require Import List.
Import ListNotations.

(** A tree down to non-pair leaves, as the symbolic [bot_of]
    (semantics/vanilla/symbolic/operations/ValueOperations.v). *)
Fixpoint bot_of (t : ty) : val :=
  match t with
  | TPair ta tb => VPair (bot_of ta) (bot_of tb)
  | _ => VBot t
  end.

Fixpoint ty_of (v : val) : ty :=
  match v with
  | VUnit => TUnit
  | VBot t => t
  | VPair v0 v1 => TPair (ty_of v0) (ty_of v1)
  | VLeft v0 t1 => TSum (ty_of v0) t1
  | VRight t0 v1 => TSum t0 (ty_of v1)
  | VMutLoan _ t => t
  | VShrLoan _ v => ty_of v
  | VMutBor _ v => TRef TMut (ty_of v)
  | VShrBor _ t => TRef TShr t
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

Inductive is_borrow_loan : loc -> val -> Prop :=
| IsMutBor :
  forall l v, is_borrow_loan l (VMutBor l v)
| IsShrBor :
  forall l t, is_borrow_loan l (VShrBor l t)
| IsMutLoan :
  forall l t, is_borrow_loan l (VMutLoan l t)
| IsShrLoan :
  forall l v, is_borrow_loan l (VShrLoan l v).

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

Definition has_bottom(v : val) : Prop :=
  exists dp t, dp_applies dp v (VBot t).

Definition no_bottoms(v : val) : Prop := not (has_bottom v).

Definition has_mut_loan(v : val) : Prop :=
  exists dp l t, dp_applies dp v (VMutLoan l t).

Definition no_mut_loans (v : val) : Prop := not (has_mut_loan v).

Definition has_shr_loan (v : val) : Prop :=
  exists dp l v', dp_applies dp v (VShrLoan l v').

Definition no_loans (v : val) : Prop := not (has_mut_loan v) /\ not (has_shr_loan v).

Fixpoint has_outer_loan_b (v : val) : bool :=
  match v with
  | VMutLoan _ _ => true
  | VShrLoan _ _ => true
  | VPair v1 v2 => has_outer_loan_b v1 || has_outer_loan_b v2
  | VLeft v _ => has_outer_loan_b v
  | VRight _ v => has_outer_loan_b v
  | VMutBor _ _ | VShrBor _ _ => false
  | VBot _ => false
  | VUnit => false
  end.

Definition has_outer_loan(v : val) : Prop := has_outer_loan_b v = true.
