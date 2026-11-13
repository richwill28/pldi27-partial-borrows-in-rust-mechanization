(*! A label above every label of a state: how a proof picks a fresh
    label. *)

From Stdlib Require Import List PeanoNat Lia.
Require Import Mechanization.semantics.vanilla.symbolic.data.Values.
Require Import Mechanization.semantics.vanilla.combined.data.State Mechanization.semantics.vanilla.combined.PlusSemantics.
Require Import Mechanization.semantics.common.data.Base Mechanization.proofs.common.lib Mechanization.proofs.common.operations.CommonOperations.
Require Import Mechanization.proofs.vanilla.symbolic.operations.ValueOperations.
Require Import Mechanization.proofs.vanilla.combined.PlusSemantics.
Require Import Mechanization.proofs.vanilla.spec.StateWF.
Import ListNotations.

Lemma vals_contains_loc x o : state_contains_loc x o -> exists w, In w (state_vals o) /\ val_contains_loc x w.
Proof.
  intros [? [va dp] sv ? [w [Hg Hd]] Hb]; exists w.
  split; [exact (state_vals_complete _ _ _ Hg) | exact (VCL _ _ _ _ Hd Hb)].
Qed.

Lemma contains_loc_vals x o w : In w (state_vals o) -> val_contains_loc x w -> state_contains_loc x o.
Proof.
  intros Hw Hc; destruct (state_vals_addr _ _ Hw) as [va Hva].
  inversion Hc as [? dp ? sv Hd Hb]; subst.
  apply (SCL x (va, dp) sv); [exists w; split; [exact Hva | exact Hd] | exact Hb].
Qed.

Lemma fresh_vals l o w : ~ state_contains_loc l o -> In w (state_vals o) -> ~ val_contains_loc l w.
Proof. intros Hn Hw Hc; exact (Hn (contains_loc_vals _ _ _ Hw Hc)). Qed.

(** * A label above every label *)

Fixpoint vmax (v : val) : nat :=
  match v with
  | VPair a b => Nat.max (vmax a) (vmax b)
  | VLeft a _ | VRight _ a => vmax a
  | VMutLoan l _ => l
  | VShrLoan l a => Nat.max l (vmax a)
  | VMutBor l a => Nat.max l (vmax a)
  | VShrBor l _ => l
  | _ => 0
  end.

Lemma dp_max dp v u : dp_applies dp v u -> vmax u <= vmax v.
Proof. induction 1; simpl; lia. Qed.

Lemma ibl_max l v : is_borrow_loan l v -> l <= vmax v.
Proof. destruct 1; simpl; lia. Qed.

Lemma vcl_max l v : val_contains_loc l v -> l <= vmax v.
Proof. intros [? dp ? sv Hd Hb]; pose proof (dp_max _ _ _ Hd); pose proof (ibl_max _ _ Hb); lia. Qed.

Definition state_max_loc (o : state) : nat := fold_right Nat.max 0 (map vmax (state_vals o)).

Lemma state_contains_loc_le l o : state_contains_loc l o -> l <= state_max_loc o.
Proof.
  intro H; destruct (vals_contains_loc _ _ H) as [w [Hw Hc]].
  pose proof (vcl_max _ _ Hc); pose proof (fold_max_in (vmax w) (map vmax (state_vals o)) (in_map _ _ _ Hw)).
  unfold state_max_loc; lia.
Qed.

Lemma fresh_above l o : state_max_loc o < l -> ~ state_contains_loc l o.
Proof. intros Hl Hc; pose proof (state_contains_loc_le _ _ Hc); lia. Qed.

(** A label fresh in every state of a list, and above a bound. *)
Lemma fresh_label (os : list state) (b : nat) :
  exists l, b < l /\ forall o, In o os -> ~ state_contains_loc l o.
Proof.
  exists (S (Nat.max b (fold_right Nat.max 0 (map state_max_loc os)))); split; [lia |].
  intros o Ho; apply fresh_above.
  pose proof (fold_max_in (state_max_loc o) (map state_max_loc os) (in_map _ _ _ Ho)); lia.
Qed.
