(*! The values of a state as a list, and a label above every label of a
    state: how a proof picks a fresh label. *)

From Stdlib Require Import List PeanoNat Lia.
Require Import Mechanization.semantics.views.combined.PlusSemantics.
Require Import Mechanization.semantics.common.data.Base Mechanization.proofs.common.lib Mechanization.proofs.common.operations.CommonOperations.
Require Import Mechanization.proofs.views.spec.StateWF.
Import ListNotations.

Lemma state_vals_in_frames f fr x :
  In f fr -> In x [locv f; inv f; retv f] -> In x (flat_map (fun f => [locv f; inv f; retv f]) fr).
Proof. intros Hf Hx; apply in_flat_map; exists f; split; assumption. Qed.

Lemma state_get_va_in va o v : state_get_va va o = Some v -> In v (state_vals o).
Proof.
  unfold state_vals; destruct va as [n x | n | r i]; simpl; intro H.
  - destruct (nth_error (frames o) n) as [f |] eqn:E; [| discriminate]; simpl in H; injection H as <-.
    apply in_or_app; left; apply (state_vals_in_frames f); [exact (nth_error_In _ _ E) |].
    destruct x; simpl; auto.
  - apply in_or_app; right; apply in_or_app; left; exact (nth_error_In _ _ H).
  - unfold get_abs in H; destruct (nth_error (abs o) r) as [a |] eqn:E; [| discriminate].
    apply in_or_app; right; apply in_or_app; right; apply in_concat; exists a;
      split; [exact (nth_error_In _ _ E) | exact (nth_error_In _ _ H)].
Qed.

Lemma state_vals_va o w : In w (state_vals o) -> exists va, state_get_va va o = Some w.
Proof.
  unfold state_vals; intro Hin; apply in_app_or in Hin as [Hin | Hin].
  - apply in_flat_map in Hin as [f [Hf Hx]]; apply In_nth_error in Hf as [n Hn].
    destruct Hx as [<- | [<- | [<- | []]]];
      [exists (Inframes n LocVar) | exists (Inframes n InVar) | exists (Inframes n RetVar)];
      simpl; rewrite Hn; reflexivity.
  - apply in_app_or in Hin as [Hin | Hin].
    + apply In_nth_error in Hin as [n Hn]; exists (Anon n); exact Hn.
    + apply in_concat in Hin as [a [Ha Hw]].
      apply In_nth_error in Ha as [r Hr]; apply In_nth_error in Hw as [i Hi].
      exists (InAbs r i); unfold state_get_va, get_abs;
        match goal with |- match ?m with _ => _ end = _ => replace m with (Some a) by (symmetry; exact Hr) end; exact Hi.
Qed.

Lemma vals_contains_loc x o : state_contains_loc x o -> exists w, In w (state_vals o) /\ val_contains_loc x w.
Proof.
  intros [? [va dp] sv ? [w [Hg Hd]] Hb]; exists w.
  split; [exact (state_get_va_in _ _ _ Hg) | exact (VCL _ _ _ _ Hd Hb)].
Qed.

Lemma fresh_vals l o w : ~ state_contains_loc l o -> In w (state_vals o) -> ~ val_contains_loc l w.
Proof.
  intros Hn Hw Hc; destruct (state_vals_va _ _ Hw) as [va Hva].
  inversion Hc as [? dp ? sv Hd Hb]; subst.
  apply Hn; apply (SCL l (va, dp) sv); [exists w; split; [exact Hva | exact Hd] | exact Hb].
Qed.

(** * A label above every label *)

Fixpoint vmax (v : val) : nat :=
  match v with
  | VPair a b => Nat.max (vmax a) (vmax b)
  | VLeft a _ | VRight _ a => vmax a
  | VMutLoan l _ => l
  | VShrLoan l a => Nat.max l (vmax a)
  | VBorrow _ bc => cmax bc
  | _ => 0
  end
with emax (b : borrow_entry) : nat :=
  match b with
  | BMut l a => Nat.max l (vmax a)
  | BShared l _ => l
  | BDead _ => 0
  end
with cmax (bc : borrow_content) : nat :=
  match bc with
  | SingleBorrow _ b => emax b
  | DoubleBorrow b0 b1 => Nat.max (emax b0) (emax b1)
  end.

Lemma vp_max q bc b : vp_applies q bc b -> emax b <= cmax bc.
Proof. destruct 1; simpl; lia. Qed.

Lemma dp_max dp v u : dp_applies dp v u -> vmax u <= vmax v.
Proof.
  induction 1; simpl; try lia.
  pose proof (vp_max _ _ _ H); simpl in H1; lia.
Qed.

Lemma ibl_max l v : is_borrow_loan l v -> l <= vmax v.
Proof.
  destruct 1 as [l v Hm | l v Hs | l t | l v]; simpl; try lia.
  - destruct Hm as [l t bc q v He]; pose proof (vp_max _ _ _ He); simpl in *; lia.
  - destruct Hs as [l t bc q u He]; pose proof (vp_max _ _ _ He); simpl in *; lia.
Qed.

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

Lemma contains_loc_vals x o w : In w (state_vals o) -> val_contains_loc x w -> state_contains_loc x o.
Proof.
  intros Hw Hc; destruct (state_vals_va _ _ Hw) as [va Hva].
  inversion Hc as [? dp ? sv Hd Hb]; subst.
  exact (SCL x (va, dp) sv o (ex_intro _ w (conj Hva Hd)) Hb).
Qed.
