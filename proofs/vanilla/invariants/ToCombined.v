Require Import Mechanization.semantics.vanilla.combined.data.State Mechanization.semantics.vanilla.combined.PlusSemantics.
Require Import Mechanization.semantics.vanilla.symbolic.data.Values.
Require Import Mechanization.proofs.vanilla.spec.Translation.
Require Mechanization.proofs.vanilla.spec.StateWF.
Module SymPairFree := Mechanization.proofs.vanilla.spec.StateWF.
Require Mechanization.semantics.vanilla.concrete.data.Values Mechanization.semantics.vanilla.concrete.operations.ValueOperations.
Require Mechanization.semantics.vanilla.concrete.data.State Mechanization.semantics.vanilla.concrete.BCSemantics.
Module BCState := Mechanization.semantics.vanilla.concrete.data.State.
Module BCValues := Mechanization.semantics.vanilla.concrete.data.Values.
Require Import Mechanization.proofs.vanilla.symbolic.operations.ValueOperations.
Module ValuePredicates := Mechanization.proofs.vanilla.symbolic.operations.ValueOperations.
Require Import Mechanization.proofs.vanilla.spec.StateWF.
From Stdlib Require Import List.
Import ListNotations.

Require Import Mechanization.proofs.vanilla.invariants.VanillaWF.

Lemma to_combined_v_no_ignored (v : BCValues.val) : vanilla.symbolic.operations.ValueOperations.no_ignored (to_combined_v v).
Proof.
  induction v; simpl;
    first [ apply no_ignored_leaf; exact I
          | apply no_ignored_pair; assumption
          | apply no_ignored_left; assumption
          | apply no_ignored_right; assumption
          | apply no_ignored_shrloan; assumption
          | apply no_ignored_mutbor; assumption ].
Qed.

(** An LLBC state has no [VIgnored] and no abstraction. *)
Lemma to_combined_ignored_wf (o : BCState.state) : ignored_wf (to_combined o).
Proof.
  split; [| intros a y Ha; destruct Ha].
  intros y Hy; unfold frame_vals in Hy; rewrite in_app_iff, in_flat_map in Hy; destruct Hy as [[f [Hf Hy]] | Hy].
  - cbn [frames to_combined] in Hf; apply in_map_iff in Hf as [f0 [<- _]]; unfold to_combined_frame in Hy; cbn in Hy.
    destruct Hy as [<- | [<- | [<- | []]]]; apply to_combined_v_no_ignored.
  - cbn [anons to_combined] in Hy; apply in_map_iff in Hy as [y0 [<- _]]; apply to_combined_v_no_ignored.
Qed.

Lemma to_combined_v_no_sym_pair (v : BCValues.val) : SymPairFree.no_sym_pair (to_combined_v v).
Proof.
  intros [dq [ta [tb Hd]]]; revert dq Hd; induction v; intros dq Hd; simpl in Hd; inversion Hd; subst; eauto.
Qed.

(** An LLBC state has no symbolic value at all. *)
Lemma to_combined_sym_pair_free (o : BCState.state) : SymPairFree.sym_pair_free (to_combined o).
Proof.
  intros y Hy; unfold to_combined, state_vals in Hy; simpl in Hy.
  rewrite app_nil_r, in_app_iff, in_flat_map in Hy.
  destruct Hy as [[f [Hf Hy]] | Hy].
  - apply in_map_iff in Hf as [f0 [<- _]]; unfold to_combined_frame in Hy; simpl in Hy.
    destruct Hy as [<- | [<- | [<- | []]]]; apply to_combined_v_no_sym_pair.
  - apply in_map_iff in Hy as [x [<- _]]; apply to_combined_v_no_sym_pair.
Qed.

(** An LLBC state has no abstraction. *)
Lemma to_combined_abs_locs_wf (o : BCState.state) : abs_locs_wf (to_combined o).
Proof. intros a e Ha; destruct Ha. Qed.

