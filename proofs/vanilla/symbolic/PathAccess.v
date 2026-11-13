(*! Functional reads and writes along a direct path, and a boolean type
    equality; [dp_get] and [dp_set] agree with [dp_applies] and [val_updates]
    and compute under [vm_compute]. *)

Require Import Mechanization.syntax.vanilla.Syntax Mechanization.semantics.common.operations.CommonOperations Mechanization.semantics.vanilla.common.operations.VanillaOperations.
Require Import Mechanization.semantics.common.data.Base Mechanization.proofs.common.lib Mechanization.proofs.common.operations.CommonOperations.
Require Import Mechanization.semantics.vanilla.symbolic.data.Values.
Require Import Mechanization.proofs.vanilla.symbolic.operations.ValueOperations.
Require Mechanization.semantics.vanilla.symbolic.SymbolicSemantics.
Require Mechanization.proofs.vanilla.symbolic.SymbolicSemantics.
Require Import Mechanization.proofs.vanilla.syntax.Syntax Mechanization.semantics.common.operations.CommonOperations Mechanization.semantics.vanilla.common.operations.VanillaOperations.

From Stdlib Require Import List.
Require Import Mechanization.semantics.vanilla.common.operations.VanillaOperations.
Import ListNotations.

Definition ty_eqb (a b : ty) : bool := if ty_eq_dec a b then true else false.

Lemma ty_eqb_spec (a b : ty) : ty_eqb a b = true -> a = b.
Proof. unfold ty_eqb; destruct (ty_eq_dec a b); [auto | discriminate]. Qed.

(** * Functional reads and writes along paths *)

Fixpoint dp_get (dp : direct_path)(v : val) : option val :=
  match dp with
  | [] => Some v
  | PiProj 0 :: dp =>
    match v with VPair v0 _ => dp_get dp v0 | VLeft v0 _ => dp_get dp v0 | _ => None end
  | PiProj 1 :: dp =>
    match v with VPair _ v1 => dp_get dp v1 | VRight _ v1 => dp_get dp v1 | _ => None end
  | PiProj _ :: _ => None
  | PiUnloan :: dp => match v with VShrLoan _ v0 => dp_get dp v0 | _ => None end
  | PiUnbor :: dp => match v with VMutBor _ v0 => dp_get dp v0 | _ => None end
  end.

(*@ access *)
Lemma dp_get_applies (dp : direct_path)(v sv : val) :
  dp_applies dp v sv <-> dp_get dp v = Some sv.
Proof.
  split.
  1: intro H; induction H; simpl; assumption || reflexivity.
  revert v; induction dp as [|[|[|[|n]]|] dp IH]; intros v H; simpl in H.
  1: injection H as <-; constructor.
  all: destruct v; try discriminate; constructor; apply IH; exact H.
Qed.

Fixpoint dp_set (dp : direct_path)(v w : val) : option val :=
  match dp with
  | [] => match ty_eq_dec (ty_of w) (ty_of v) with left _ => Some w | right _ => None end
  | PiProj 0 :: dp =>
    match v with
    | VPair v0 v1 => option_map (fun v0' => VPair v0' v1) (dp_set dp v0 w)
    | VLeft v0 t => option_map (fun v0' => VLeft v0' t) (dp_set dp v0 w)
    | _ => None
    end
  | PiProj 1 :: dp =>
    match v with
    | VPair v0 v1 => option_map (fun v1' => VPair v0 v1') (dp_set dp v1 w)
    | VRight t v1 => option_map (fun v1' => VRight t v1') (dp_set dp v1 w)
    | _ => None
    end
  | PiProj _ :: _ => None
  | PiUnloan :: dp =>
    match v with VShrLoan l v0 => option_map (fun v0' => VShrLoan l v0') (dp_set dp v0 w) | _ => None end
  | PiUnbor :: dp =>
    match v with VMutBor l v0 => option_map (fun v0' => VMutBor l v0') (dp_set dp v0 w) | _ => None end
  end.

(*@ access *)
Lemma dp_set_updates (dp : direct_path)(v w v' : val) :
  vanilla.symbolic.operations.ValueOperations.val_updates dp v w v' <-> dp_set dp v w = Some v'.
Proof.
  split.
  1:{ intro H; induction H; simpl.
      1: destruct (ty_eq_dec (ty_of w) (ty_of v)); [reflexivity | contradiction].
      all: rewrite IHval_updates; reflexivity. }
  revert v v'; induction dp as [|[|[|[|n]]|] dp IH]; intros v v' H; simpl in H.
  1:{ destruct (ty_eq_dec (ty_of w) (ty_of v)); [|discriminate].
      injection H as <-; constructor; assumption. }
  all: destruct v; try discriminate;
    destruct (dp_set dp _ w) eqn:E; try discriminate; injection H as <-;
    constructor; apply IH; exact E.
Qed.
