Require Import Mechanization.syntax.vanilla.Syntax Mechanization.semantics.common.operations.CommonOperations Mechanization.semantics.vanilla.common.operations.VanillaOperations.
Require Import Mechanization.semantics.common.data.Base Mechanization.semantics.common.operations.CommonOperations.
Require Import Mechanization.semantics.vanilla.common.operations.VanillaOperations.
Require Import Mechanization.semantics.vanilla.concrete.data.Values Mechanization.semantics.vanilla.concrete.operations.ValueOperations.
Require Import Mechanization.semantics.vanilla.concrete.data.State Mechanization.semantics.vanilla.concrete.BCSemantics.
Require Import Mechanization.semantics.vanilla.concrete.BCSemantics Mechanization.semantics.vanilla.concrete.operations.ValueOperations.
Require Import Mechanization.proofs.vanilla.concrete.operations.ValueOperations.
Require Import Mechanization.proofs.vanilla.common.operations.VanillaOperations.
From Stdlib Require Import List.
Require Import Mechanization.semantics.common.data.Base Mechanization.proofs.common.lib Mechanization.proofs.common.operations.CommonOperations.
From Stdlib Require Import List Arith.
Import ListNotations.

Definition fp_is_prefix(pref pi : full_path) : Prop :=
  fst pref = fst pi /\ dp_is_prefix (snd pref) (snd pi).

Definition fp_nested(pi1 pi2 : full_path) : Prop :=
  fp_is_prefix pi1 pi2 \/ fp_is_prefix pi2 pi1.

Definition fp_disjoint(pi1 pi2 : full_path) : Prop := ~ (fp_nested pi1 pi2).
Import ListNotations.

Lemma val_addr_eq_dec (a b : val_addr) : {a = b} + {a <> b}.
Proof. decide equality; try apply Nat.eq_dec; decide equality. Qed.

Lemma state_get_va_after_set (va : val_addr) (v : val) (o o' : state) :
  state_set_va va v o o' -> state_get_va va o' = Some v.
Proof.
  intro H; destruct H as [n v fr an an' Hlu | n x v fr fr' f an Hn Hlu]; simpl.
  - exact (list_update_at _ _ _ _ Hlu).
  - rewrite (list_update_at _ _ _ _ Hlu); destruct x; reflexivity.
Qed.

Lemma state_set_va_other (va va' : val_addr) (v : val) (o o' : state) :
  state_set_va va v o o' -> va' <> va -> state_get_va va' o' = state_get_va va' o.
Proof.
  intros H Hne; destruct H as [n v fr an an' Hlu | n x v fr fr' f an Hn Hlu];
    destruct va' as [n' x' | n']; simpl; try reflexivity.
  - destruct (Nat.eq_dec n' n) as [->|Hn']; [exfalso; apply Hne; reflexivity|].
    exact (list_update_other _ _ _ _ _ Hlu Hn').
  - destruct (Nat.eq_dec n' n) as [->|Hn'].
    2: rewrite (list_update_other _ _ _ _ _ Hlu Hn'); reflexivity.
    rewrite (list_update_at _ _ _ _ Hlu), Hn; simpl.
    destruct x, x'; try (exfalso; apply Hne; reflexivity); reflexivity.
Qed.

Lemma fp_applies_app (va : val_addr) (dp1 dp2 : direct_path) (o : state) (u : val) :
  fp_applies (va, dp1 ++ dp2) o u <->
  exists w, fp_applies (va, dp1) o w /\ dp_applies dp2 w u.
Proof.
  split.
  - intros [big [Hg Hd]]; simpl in *.
    destruct (dp_applies_app_inv _ _ _ _ Hd) as [w [H1 H2]].
    exists w; split; [exists big; split; assumption | exact H2].
  - intros [w [[big [Hg H1]] H2]]; exists big; split; [exact Hg | apply dp_applies_app with w; assumption].
Qed.

Lemma fp_applies_det (fp : full_path) (o : state) (u u' : val) :
  fp_applies fp o u -> fp_applies fp o u' -> u = u'.
Proof.
  intros [b [Hg Hd]] [b' [Hg' Hd']]; rewrite Hg in Hg'; injection Hg' as <-.
  apply dp_applies_det with (snd fp) b; assumption.
Qed.

(** The functional form of [state_set_va]. *)
Definition sset (va : val_addr) (u : val) (o : state) : state :=
  match va with
  | Inanons n => {| frames := frames o; anons := list_set n u (anons o) |}
  | Inframes n x =>
      match nth_error (frames o) n with
      | Some f => {| frames := list_set n (frame_set x u f) (frames o); anons := anons o |}
      | None => o
      end
  end.

Lemma state_set_va_sset (va : val_addr) (u : val) (o o' : state) :
  state_set_va va u o o' -> o' = sset va u o.
Proof.
  intro H; destruct H as [n w fr an an' Hu | n x w fr fr' f an Hn Hu]; simpl.
  - rewrite (list_update_list_set _ _ _ _ Hu); reflexivity.
  - rewrite Hn, (list_update_list_set _ _ _ _ Hu); reflexivity.
Qed.

Lemma state_updates_applies (fp : full_path) (o : state) (w : val) (o' : state) :
  state_updates fp o w o' -> fp_applies fp o' w.
Proof.
  intros [big [big' [Hg [Hup Hs]]]]; exists big'; split.
  - exact (state_get_va_after_set _ _ _ _ Hs).
  - exact (val_updates_applies _ _ _ _ Hup).
Qed.

(** * The update algebra *)

Lemma state_updates_det (fp : full_path) (o : state) (w : val) (o1 o2 : state) :
  state_updates fp o w o1 -> state_updates fp o w o2 -> o1 = o2.
Proof.
  intros [b [b1 [Hg [Hv1 Hs1]]]] [b' [b2 [Hg' [Hv2 Hs2]]]].
  rewrite Hg in Hg'; injection Hg' as <-.
  rewrite (val_updates_det _ _ _ _ _ Hv1 Hv2) in Hs1.
  rewrite (state_set_va_sset _ _ _ _ Hs1), (state_set_va_sset _ _ _ _ Hs2); reflexivity.
Qed.

