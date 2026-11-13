From Stdlib Require Import List Bool.
Require Export Mechanization.semantics.views.common.operations.ViewsOperations.
Require Export Mechanization.semantics.views.symbolic.data.Values.

Import ListNotations.

Definition entry_mode (b : borrow_entry) : tyref_mode :=
  match b with
  | BMut _ _ => TMut
  | BShared _ _ => TShr
  | BDead k => k
  end.

(** The value a mutable entry holds; a shared or dead entry holds none. *)
Definition entry_content (b : borrow_entry) : val :=
  match b with
  | BMut _ v => v
  | _ => VUnit
  end.

Definition view_of (bc : borrow_content) : view :=
  match bc with
  | SingleBorrow q b => SingleView q (entry_mode b)
  | DoubleBorrow b0 b1 => DoubleView (entry_mode b0) (entry_mode b1)
  end.

Fixpoint ty_of (v : val) : ty :=
  match v with
  | VUnit => TUnit
  | VPair a b => TPair (ty_of a) (ty_of b)
  | VLeft v t => TSum (ty_of v) t
  | VRight t v => TSum t (ty_of v)
  | VBot t | VMutLoan _ t | VSymbolic t | VIgnored t => t
  | VShrLoan _ v => ty_of v
  | VBorrow t bc => TRef (view_of bc) t
  end.

Definition entry_dead (b : borrow_entry) : bool :=
  match b with
  | BDead _ => true
  | _ => false
  end.

Definition all_dead (bc : borrow_content) : bool :=
  match bc with
  | SingleBorrow _ b => entry_dead b
  | DoubleBorrow b0 b1 => entry_dead b0 && entry_dead b1
  end.

Fixpoint bot_of (t : ty) : val :=
  match t with
  | TPair a b => VPair (bot_of a) (bot_of b)
  | _ => VBot t
  end.

Fixpoint sym_of (t : ty) : val :=
  match t with
  | TPair a b => VPair (sym_of a) (sym_of b)
  | _ => VSymbolic t
  end.

(** The value with its outer shared loans dropped (those not under a borrow)
    and their content kept: what a reader sees through it. *)
Fixpoint strip_outer_loans (v : val) : val :=
  match v with
  | VPair a b => VPair (strip_outer_loans a) (strip_outer_loans b)
  | VLeft a t => VLeft (strip_outer_loans a) t
  | VRight t a => VRight t (strip_outer_loans a)
  | VShrLoan _ u => strip_outer_loans u
  | VMutLoan _ _ | VBorrow _ _ | VUnit | VSymbolic _ | VBot _ | VIgnored _ => v
  end.

Inductive vp_applies : viewpoint -> borrow_content -> borrow_entry -> Prop :=
  | EntrySingle :
    forall q b,
      vp_applies q (SingleBorrow q b) b

  | EntryDouble0 :
    forall b0 b1,
      vp_applies VP0 (DoubleBorrow b0 b1) b0

  | EntryDouble1 :
    forall b0 b1,
      vp_applies VP1 (DoubleBorrow b0 b1) b1.

Inductive dp_applies : direct_path -> val -> val -> Prop :=
  | DPNil :
    forall v,
      dp_applies [] v v

  | DPPair0 :
    forall v0 v1 v dp,
      dp_applies dp v0 v ->
      dp_applies (PiProj 0 :: dp) (VPair v0 v1) v

  | DPPair1 :
    forall v0 v1 v dp,
      dp_applies dp v1 v ->
      dp_applies (PiProj 1 :: dp) (VPair v0 v1) v

  | DPLeft :
    forall v0 v t dp,
      dp_applies dp v0 v ->
      dp_applies (PiProj 0 :: dp) (VLeft v0 t) v

  | DPRight :
    forall v0 v t dp,
      dp_applies dp v0 v ->
      dp_applies (PiProj 1 :: dp) (VRight t v0) v

  | DPUnloan :
    forall v0 v l dp,
      dp_applies dp v0 v ->
      dp_applies (PiUnloan :: dp) (VShrLoan l v0) v

  | DPUnbor :
    forall t bc q l v0 v dp,
      vp_applies q bc (BMut l v0) ->
      dp_applies dp v0 v ->
      dp_applies (PiUnbor q :: dp) (VBorrow t bc) v.

Definition dea_applies (dea : direct_entry_addr) (v : val) (b : borrow_entry) : Prop :=
  exists t bc,
    dp_applies (fst dea) v (VBorrow t bc) /\
    vp_applies (snd dea) bc b.

Definition has_dead_entry (bc : borrow_content) :=
  exists q k,
    vp_applies q bc (BDead k).

(** A dead entry counts as a bottom: a reference with one cannot be moved,
    borrowed, symbolised or returned. *)
Definition has_bottom (v : val) :=
  (exists dp t, dp_applies dp v (VBot t)) \/
  (exists dp t bc, dp_applies dp v (VBorrow t bc) /\ has_dead_entry bc).

Definition no_bottoms (v : val) :=
  ~ has_bottom v.

Definition has_ignored (v : val) :=
  exists dp t,
    dp_applies dp v (VIgnored t).

Definition no_ignored (v : val) :=
  ~ has_ignored v.

Definition has_mut_loan (v : val) :=
  exists dp l t,
    dp_applies dp v (VMutLoan l t).

Definition no_mut_loans (v : val) :=
  ~ has_mut_loan v.

Definition has_shr_loan (v : val) :=
  exists dp l w,
    dp_applies dp v (VShrLoan l w).

Definition no_loans (v : val) :=
  ~ has_mut_loan v /\ ~ has_shr_loan v.

Inductive has_mut_entry : loc -> val -> Prop :=
  | HasMutEntry :
    forall l t bc q v,
      vp_applies q bc (BMut l v) ->
      has_mut_entry l (VBorrow t bc).

Inductive has_shr_entry : loc -> val -> Prop :=
  | HasShrEntry :
    forall l t bc q u,
      vp_applies q bc (BShared l u) ->
      has_shr_entry l (VBorrow t bc).

Inductive is_shr_loan : loc -> val -> Prop :=
  | IsShrLoan_ :
    forall l v,
      is_shr_loan l (VShrLoan l v).

Inductive is_borrow_loan : loc -> val -> Prop :=
  | IsMutEntry :
    forall l v,
      has_mut_entry l v ->
      is_borrow_loan l v

  | IsShrEntry :
    forall l v,
      has_shr_entry l v ->
      is_borrow_loan l v

  | IsMutLoan :
    forall l t,
      is_borrow_loan l (VMutLoan l t)

  | IsShrLoan :
    forall l v,
      is_borrow_loan l (VShrLoan l v).

Definition has_mut_bor (v : val) :=
  exists dp l w,
    dp_applies dp v w /\ has_mut_entry l w.

Definition has_shr_bor (v : val) :=
  exists dp l w,
    dp_applies dp v w /\ has_shr_entry l w.

Definition no_borrows (v : val) :=
  ~ has_mut_bor v /\ ~ has_shr_bor v.

Inductive val_contains_loc : loc -> val -> Prop :=
  | VCL :
    forall l dp v sv,
      dp_applies dp v sv ->
      is_borrow_loan l sv ->
      val_contains_loc l v.

Definition val_has_no_locs (v : val) :=
  forall l, ~ val_contains_loc l v.

Definition val_ty (v : val) (t : ty) :=
  ty_of v = t.

Fixpoint has_outer_loan_b (v : val) : bool :=
  match v with
  | VMutLoan _ _ | VShrLoan _ _ => true
  | VPair a b => has_outer_loan_b a || has_outer_loan_b b
  | VLeft v _ | VRight _ v => has_outer_loan_b v
  | _ => false
  end.

Definition has_outer_loan (v : val) :=
  has_outer_loan_b v = true.

(** [bc'] is [bc] with the entry covering part [q] replaced by [b']. *)
Inductive borrow_updates :
  viewpoint -> borrow_content -> borrow_entry -> borrow_content -> Prop :=
  | BorrowUpdSingle :
    forall q b b',
      borrow_updates q (SingleBorrow q b) b' (SingleBorrow q b')

  | BorrowUpdDouble0 :
    forall b0 b0' b1,
      borrow_updates VP0 (DoubleBorrow b0 b1) b0' (DoubleBorrow b0' b1)

  | BorrowUpdDouble1 :
    forall b0 b1 b1',
      borrow_updates VP1 (DoubleBorrow b0 b1) b1' (DoubleBorrow b0 b1').

Inductive val_updates : direct_path -> val -> val -> val -> Prop :=
  | VBase :
    forall (v w : val),
      ty_of w = ty_of v ->
      val_updates [] v w w

  | VSumLeft :
    forall (v w v' : val) (t : ty) (pi : direct_path),
      val_updates pi v w v' ->
      val_updates ((PiProj 0) :: pi) (VLeft v t) w (VLeft v' t)

  | VSumRight :
    forall (v w v' : val) (t : ty) (pi : direct_path),
      val_updates pi v w v' ->
      val_updates ((PiProj 1) :: pi) (VRight t v) w (VRight t v')

  | VPairLeft :
    forall (v0 v1 w v0' : val) (pi : direct_path),
      val_updates pi v0 w v0' ->
      val_updates ((PiProj 0) :: pi) (VPair v0 v1) w (VPair v0' v1)

  | VPairRight :
    forall (v0 v1 w v1' : val) (pi : direct_path),
      val_updates pi v1 w v1' ->
      val_updates ((PiProj 1) :: pi) (VPair v0 v1) w (VPair v0 v1')

  | VShrUnloan :
    forall (v w v' : val) (l : loc) (pi : direct_path),
      val_updates pi v w v' ->
      val_updates (PiUnloan :: pi) (VShrLoan l v) w (VShrLoan l v')

  (* a write inside a reference goes through the mutable entry covering
     part [q]: [v_old] is where it starts, [v_new] what it produces *)
  | VUnbor :
    forall t bc bc_new q pi l v_old w v_new,
      vp_applies q bc (BMut l v_old) ->
      val_updates pi v_old w v_new ->
      borrow_updates q bc (BMut l v_new) bc_new ->
      val_updates (PiUnbor q :: pi) (VBorrow t bc) w (VBorrow t bc_new).

(** The entry at [dea] becomes [b']; the rest of the reference is unchanged. *)
Definition val_updates_entry
  (dea : direct_entry_addr) (v : val) (b' : borrow_entry) (v' : val) : Prop :=
  exists t bc bc',
    dp_applies (fst dea) v (VBorrow t bc) /\
    borrow_updates (snd dea) bc b' bc' /\
    val_updates (fst dea) v (VBorrow t bc') v'.

Inductive end_abstract_entry : borrow_entry -> borrow_entry -> Prop :=
  | EndElemMut :
    forall l v,
      val_has_no_locs v ->
      end_abstract_entry (BMut l v) (BMut l (sym_of (ty_of v)))

  | EndElemShr :
    forall l t,
      end_abstract_entry (BShared l t) (BShared l t).

(* An abstraction element is a loan or a full-view reference to one part
   ([proj_input], [init_extern], [to_abs] split a reference on entry); a
   loan has no case, so an abstraction ends only once every loan it held is
   gone. *)
Inductive end_elem : val -> val -> Prop :=
  | EndElemBorrow :
    forall t b b',
      end_abstract_entry b b' ->
      end_elem (VBorrow t (SingleBorrow VPEpsilon b)) (VBorrow t (SingleBorrow VPEpsilon b')).

Definition dp_inside_shared_loan (dp : direct_path) : Prop :=
  In PiUnloan dp.

(* [l] occurs as a shared loan somewhere inside [v] *)
Definition loan_inside (l : loc) (v : val) : Prop :=
  exists dp u, dp_applies dp v (VShrLoan l u).
