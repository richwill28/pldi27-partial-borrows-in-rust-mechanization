(*! Reorganisation ignores the order of the anonymous values, of the region
    abstractions and of the elements of each abstraction, and inert padding:
    bottoms and dead references among the anonymous values, empty
    abstractions.  A reordering is a chain of swaps of two neighbours
    ([swap_st]); each reorganisation step of the right side is one of the
    left with the same swap, or a neighbouring one, still between them. *)

From Stdlib Require Import List Arith Lia Permutation Relations.Relation_Operators Relations.Operators_Properties.
Require Import Mechanization.semantics.views.combined.PlusSemantics.
Require Import Mechanization.semantics.common.data.Base Mechanization.proofs.common.lib Mechanization.proofs.common.operations.CommonOperations.
Require Import Mechanization.proofs.views.combined.PlusSemantics.
Require Import Mechanization.proofs.views.symbolic.operations.ValueOperations.
Require Import Mechanization.proofs.views.spec.StateWF.
Require Import Mechanization.proofs.views.combined.FreshLabel.
Require Import Mechanization.proofs.views.invariants.LabelsTyped.
Require Import Mechanization.proofs.views.invariants.Endpoints.
Import ListNotations.

Definition runs : state -> state -> Prop := clos_refl_trans state env_reorg.

(** * One swap *)

Inductive shape := ShId | ShAnon (k : nat) | ShAbs (k : nat) | ShElem (r k : nat).

Definition swap_st (sh : shape) (o : state) : state :=
  match sh with
  | ShId => o
  | ShAnon k => {| frames := frames o; anons := lswap k (anons o); abs := abs o |}
  | ShAbs k => {| frames := frames o; anons := anons o; abs := lswap k (abs o) |}
  | ShElem r k =>
      match nth_error (abs o) r with
      | Some a => {| frames := frames o; anons := anons o; abs := list_set r (lswap k a) (abs o) |}
      | None => o
      end
  end.

Definition sw_ok (sh : shape) (o : state) : Prop :=
  match sh with
  | ShId => True
  | ShAnon k => S k < length (anons o)
  | ShAbs k => S k < length (abs o)
  | ShElem r k => exists a, nth_error (abs o) r = Some a /\ S k < length a
  end.

Definition sigma (sh : shape) (va : val_addr) : val_addr :=
  match sh, va with
  | ShAnon k, Anon n => Anon (sw_idx k n)
  | ShAbs k, InAbs r i => InAbs (sw_idx k r) i
  | ShElem r0 k, InAbs r i => if Nat.eqb r r0 then InAbs r (sw_idx k i) else InAbs r i
  | _, _ => va
  end.

Lemma sigma_invol sh va : sigma sh (sigma sh va) = va.
Proof.
  destruct sh as [| k | k | r0 k], va as [n x | n | r i]; simpl; rewrite ?sw_idx_invol; try reflexivity.
  destruct (Nat.eqb_spec r r0); simpl; [rewrite (proj2 (Nat.eqb_eq r r0) e), sw_idx_invol | rewrite (proj2 (Nat.eqb_neq r r0) n)];
    reflexivity.
Qed.

Lemma sigma_in_abs sh va d : fp_inside_region_abs (sigma sh va, d) <-> fp_inside_region_abs (va, d).
Proof.
  unfold fp_inside_region_abs; simpl.
  destruct sh as [| k | k | r0 k], va as [n x | n | r i]; simpl; try (destruct (Nat.eqb r r0));
    split; intros (r' & i' & E); try discriminate E; eauto.
Qed.

Lemma swap_get sh o va : sw_ok sh o -> state_get_va va (swap_st sh o) = state_get_va (sigma sh va) o.
Proof.
  destruct o as [fr an ab]; destruct sh as [| k | k | r0 k]; intro Hk; [reflexivity | | |].
  - destruct va as [n x | n | r i]; simpl in *; [reflexivity | apply nth_error_lswap; exact Hk | reflexivity].
  - destruct va as [n x | n | r i]; simpl in *; try reflexivity.
    unfold get_abs; simpl; rewrite nth_error_lswap by exact Hk; reflexivity.
  - destruct Hk as (A & HA & Hk); simpl in HA; simpl; rewrite HA.
    destruct va as [n x | n | r i]; simpl; try reflexivity.
    unfold get_abs; simpl; destruct (Nat.eqb_spec r r0) as [-> | Hne].
    + rewrite nth_error_list_set by (rewrite HA; discriminate); unfold state_get_va, get_abs; simpl; rewrite HA.
      apply nth_error_lswap; exact Hk.
    + rewrite nth_error_list_set_other by exact Hne; reflexivity.
Qed.

Lemma swap_set sh o va w :
  sw_ok sh o -> state_set_fun (sigma sh va) w (swap_st sh o) = swap_st sh (state_set_fun va w o).
Proof.
  destruct o as [fr an ab]; destruct sh as [| k | k | r0 k]; intro Hk; [reflexivity | | |].
  - destruct va as [n x | n | r i]; simpl in *.
    + destruct (nth_error fr n); reflexivity.
    + rewrite list_set_lswap by exact Hk; reflexivity.
    + destruct (nth_error ab r); reflexivity.
  - destruct va as [n x | n | r i]; simpl in *.
    + destruct (nth_error fr n); reflexivity.
    + reflexivity.
    + rewrite nth_error_lswap, sw_idx_invol by exact Hk.
      destruct (nth_error ab r) as [a |]; [rewrite list_set_lswap by exact Hk |]; reflexivity.
  - destruct Hk as (A & HA & Hk); simpl in HA.
    destruct va as [n x | n | r i]; simpl.
    + rewrite HA; destruct (nth_error fr n) eqn:Hn; simpl; rewrite ?HA, ?Hn; reflexivity.
    + rewrite HA; reflexivity.
    + destruct (Nat.eqb_spec r r0) as [-> | Hne].
      * rewrite HA; simpl; rewrite !nth_error_list_set by (rewrite HA; discriminate).
        rewrite !list_set_set_same, list_set_lswap by exact Hk; reflexivity.
      * rewrite HA; simpl; rewrite nth_error_list_set_other by exact Hne.
        destruct (nth_error ab r) as [B |]; simpl; [| rewrite HA; reflexivity].
        rewrite nth_error_list_set_other by congruence; rewrite HA, list_set_comm by congruence; reflexivity.
Qed.

Lemma swap_ok_set sh o va w : sw_ok sh o -> sw_ok sh (state_set_fun va w o).
Proof.
  destruct o as [fr an ab]; destruct sh as [| k | k | r0 k]; intro Hk; [exact I | | |];
    destruct va as [n x | n | r i]; simpl in *;
    try (destruct (nth_error fr n)); try (destruct (nth_error ab r) as [B |] eqn:HB); simpl;
    rewrite ?length_list_set; try exact Hk.
  destruct Hk as (A & HA & Hk); destruct (Nat.eq_dec r r0) as [-> | Hne].
  - exists (list_set i w B); rewrite nth_error_list_set by (rewrite HB; discriminate).
    rewrite HA in HB; injection HB as ->; rewrite length_list_set; split; [reflexivity | exact Hk].
  - exists A; rewrite nth_error_list_set_other by congruence; split; [exact HA | exact Hk].
Qed.

Lemma swap_fp sh o va d v : sw_ok sh o -> fp_applies (sigma sh va, d) (swap_st sh o) v <-> fp_applies (va, d) o v.
Proof.
  intro Hk; unfold fp_applies; simpl; rewrite swap_get, sigma_invol by exact Hk; reflexivity.
Qed.

Lemma swap_fea sh o va dea b : sw_ok sh o -> fea_applies (sigma sh va, dea) (swap_st sh o) b <-> fea_applies (va, dea) o b.
Proof.
  intro Hk; unfold fea_applies; simpl; rewrite swap_get, sigma_invol by exact Hk; reflexivity.
Qed.

Lemma swap_fp_any sh o fp v : sw_ok sh o -> fp_applies fp (swap_st sh o) v -> fp_applies (sigma sh (fst fp), snd fp) o v.
Proof.
  intros Hk H; destruct fp as [va d]; apply (swap_fp sh o (sigma sh va) d v Hk); rewrite sigma_invol; exact H.
Qed.

Lemma swap_shr_bor sh o l : sw_ok sh o -> state_contains_shr_bor l (swap_st sh o) <-> state_contains_shr_bor l o.
Proof.
  intro Hk; split; intro H; inversion H as [? ? fp v Hf He]; subst.
  - exact (SCSB _ _ _ _ (swap_fp_any _ _ _ _ Hk Hf) He).
  - destruct fp as [va d]; exact (SCSB _ _ _ _ (proj2 (swap_fp sh o va d v Hk) Hf) He).
Qed.

Lemma swap_shr_loan sh o l : sw_ok sh o -> state_contains_shr_loan l (swap_st sh o) <-> state_contains_shr_loan l o.
Proof.
  intro Hk; split; intro H; inversion H as [? ? fp v Hf He]; subst.
  - exact (SCSL _ _ _ _ (swap_fp_any _ _ _ _ Hk Hf) He).
  - destruct fp as [va d]; exact (SCSL _ _ _ _ (proj2 (swap_fp sh o va d v Hk) Hf) He).
Qed.

Lemma swap_updates sh o va d w o' :
  sw_ok sh o -> state_updates (va, d) o w o' -> state_updates (sigma sh va, d) (swap_st sh o) w (swap_st sh o') /\ sw_ok sh o'.
Proof.
  intros Hk (b & b' & Hg & Hv & Hs); simpl in *; rewrite (state_set_va_fun _ _ _ _ Hs).
  split; [| apply swap_ok_set; exact Hk].
  exists b, b'; simpl; rewrite swap_get, sigma_invol by exact Hk; split; [exact Hg | split; [exact Hv |]].
  rewrite <- swap_set by exact Hk; apply state_set_fun_va; rewrite swap_get, sigma_invol by exact Hk; rewrite Hg; discriminate.
Qed.

Lemma swap_updates_entry sh o va dea b o' :
  sw_ok sh o -> state_updates_entry (va, dea) o b o' ->
  state_updates_entry (sigma sh va, dea) (swap_st sh o) b (swap_st sh o') /\ sw_ok sh o'.
Proof.
  intros Hk (x & x' & Hg & Hv & Hs); simpl in *; rewrite (state_set_va_fun _ _ _ _ Hs).
  split; [| apply swap_ok_set; exact Hk].
  exists x, x'; simpl; rewrite swap_get, sigma_invol by exact Hk; split; [exact Hg | split; [exact Hv |]].
  rewrite <- swap_set by exact Hk; apply state_set_fun_va; rewrite swap_get, sigma_invol by exact Hk; rewrite Hg; discriminate.
Qed.

(** * Removing an element or an abstraction *)

Definition gb_st (r i : nat) (A : region_abs) (o : state) : state :=
  {| frames := frames o; anons := anons o; abs := list_set r (remove_nth i A) (abs o) |}.

Definition end_st (r : nat) (res : list val) (o : state) : state :=
  {| frames := frames o; anons := res ++ anons o; abs := remove_nth r (abs o) |}.

Lemma give_back_at o r i A e v :
  nth_error (abs o) r = Some A -> nth_error A i = Some e -> val_has_no_locs v -> give_back (InAbs r i, []) e o v (gb_st r i A o).
Proof.
  intros HA He Hn; destruct o as [fr an ab]; unfold gb_st; simpl in *.
  destruct (nth_error_split _ _ HA) as (hd & tl & -> & <-); destruct (nth_error_split _ _ He) as (ah & at' & -> & <-).
  rewrite remove_nth_mid, list_set_app; exact (GiveBackAbs v e fr an hd ah at' tl Hn).
Qed.

Lemma end_abs_at o r a res : nth_error (abs o) r = Some a -> end_abstraction a res -> env_reorg o (end_st r res o).
Proof.
  intros Ha He; destruct o as [fr an ab]; unfold end_st; simpl in *.
  destruct (nth_error_split _ _ Ha) as (hd & tl & -> & <-); rewrite remove_nth_mid.
  exact (ReorgEndAbstraction a res hd tl an fr He).
Qed.

Lemma swap_gb sh o r i A e :
  sw_ok sh o -> nth_error (abs o) r = Some A -> nth_error A i = Some e ->
  exists r' i' A' sh', sigma sh (InAbs r i) = InAbs r' i' /\ nth_error (abs (swap_st sh o)) r' = Some A' /\ nth_error A' i' = Some e /\
    gb_st r' i' A' (swap_st sh o) = swap_st sh' (gb_st r i A o) /\ sw_ok sh' (gb_st r i A o).
Proof.
  destruct o as [fr an ab]; intros Hk HA He; destruct sh as [| k | k | r0 k]; unfold gb_st; simpl in *.
  - exists r, i, A, ShId; repeat split; auto.
  - exists r, i, A, (ShAnon k); repeat split; auto.
  - exists (sw_idx k r), i, A, (ShAbs k); rewrite nth_error_lswap, sw_idx_invol by exact Hk.
    repeat split; auto; [rewrite list_set_lswap by exact Hk; reflexivity | simpl; rewrite length_list_set; exact Hk].
  - destruct Hk as (A0 & HA0 & Hk); rewrite HA0.
    destruct (Nat.eqb_spec r r0) as [-> | Hne].
    + rewrite HA in HA0; injection HA0 as <-.
      exists r0, (sw_idx k i), (lswap k A); cbn [abs frames anons].
      rewrite nth_error_list_set by (rewrite HA; discriminate); rewrite nth_error_lswap, sw_idx_invol by exact Hk.
      assert (Hi : i < length A) by (apply nth_error_Some; rewrite He; discriminate).
      destruct (remove_nth_lswap k A i Hk) as [E | (k' & Hk' & E)]; rewrite list_set_set_same, E.
      * exists ShId; repeat split; auto.
      * exists (ShElem r0 k'); simpl; rewrite nth_error_list_set by (rewrite HA; discriminate).
        rewrite list_set_set_same; repeat split; auto.
        exists (remove_nth i A); split; [first [reflexivity | apply nth_error_list_set; rewrite HA; discriminate] | exact Hk'].
    + exists r, i, A, (ShElem r0 k); cbn [abs frames anons]; rewrite nth_error_list_set_other by exact Hne.
      simpl; rewrite nth_error_list_set_other by congruence; rewrite HA0, list_set_comm by congruence.
      repeat split; auto; exists A0; split; [reflexivity | exact Hk].
Qed.

Lemma swap_end sh o r a res :
  sw_ok sh o -> nth_error (abs o) r = Some a -> end_abstraction a res ->
  exists r' a' res' sh', nth_error (abs (swap_st sh o)) r' = Some a' /\ end_abstraction a' res' /\
    end_st r' res' (swap_st sh o) = swap_st sh' (end_st r res o) /\ sw_ok sh' (end_st r res o).
Proof.
  destruct o as [fr an ab]; intros Hk Ha He; destruct sh as [| k | k | r0 k]; unfold end_st; simpl in *.
  - exists r, a, res, ShId; repeat split; auto.
  - exists r, a, res, (ShAnon (length res + k)); simpl; rewrite lswap_app_r, length_app; repeat split; auto; lia.
  - exists (sw_idx k r), a, res; rewrite nth_error_lswap, sw_idx_invol by exact Hk.
    destruct (remove_nth_lswap k ab r Hk) as [E | (k' & Hk' & E)]; rewrite E; [exists ShId | exists (ShAbs k')]; repeat split; auto.
  - destruct Hk as (A0 & HA0 & Hk); rewrite HA0.
    destruct (Nat.eqb_spec r r0) as [-> | Hne].
    + rewrite Ha in HA0; injection HA0 as <-.
      assert (Hl : length res = length a) by (symmetry; exact (Forall2_length He)).
      exists r0, (lswap k a), (lswap k res), (ShAnon k); simpl.
      rewrite nth_error_list_set by (rewrite Ha; discriminate); rewrite remove_nth_list_set_same, lswap_app_l by lia.
      repeat split; auto; [exact (Forall2_lswap _ _ _ _ He) | rewrite length_app; lia].
    + exists r, a, res, (ShElem (idx_after r r0) k); cbn [swap_st sw_ok abs frames anons].
      rewrite nth_error_list_set_other by exact Hne; rewrite nth_error_remove_nth_other, HA0, remove_nth_list_set_other by congruence.
      repeat split; auto; exists A0; split; [reflexivity | exact Hk].
Qed.

(** * One step *)

Lemma swap_give_back sh o fp w v o' :
  sw_ok sh o -> give_back fp w o v o' ->
  exists sh', give_back (sigma sh (fst fp), snd fp) w (swap_st sh o) v (swap_st sh' o') /\ sw_ok sh' o'.
Proof.
  intros Hk Hg; destruct Hg as [[va d] w o v o' Hn Hw Hu | v e FR an ahd ahd' atl abtl Hnl].
  - destruct (swap_updates _ _ _ _ _ _ Hk Hu) as [Hu' Hk']; exists sh; split; [| exact Hk'].
    apply GiveBackInPlace; [rewrite sigma_in_abs; exact Hn | apply swap_fp; assumption | exact Hu'].
  - set (o := {| frames := FR; anons := an; abs := ahd ++ [ahd' ++ [e] ++ atl] ++ abtl |}) in *.
    assert (HA : nth_error (abs o) (length ahd) = Some (ahd' ++ [e] ++ atl)) by apply nth_error_length.
    assert (He : nth_error (ahd' ++ [e] ++ atl) (length ahd') = Some e) by apply nth_error_length.
    replace {| frames := FR; anons := an; abs := ahd ++ [ahd' ++ atl] ++ abtl |} with (gb_st (length ahd) (length ahd') (ahd' ++ [e] ++ atl) o)
      by (unfold gb_st, o; simpl; rewrite remove_nth_mid, list_set_app; reflexivity).
    destruct (swap_gb _ _ _ _ _ _ Hk HA He) as (r' & i' & A' & sh' & Es & HA' & He' & Eg & Hk').
    exists sh'; cbn [fst snd]; rewrite Es, <- Eg; split; [exact (give_back_at _ _ _ _ _ _ HA' He' Hnl) | exact Hk'].
Qed.

Lemma swap_step sh t t' : sw_ok sh t -> env_reorg t t' -> exists sh', env_reorg (swap_st sh t) (swap_st sh' t') /\ sw_ok sh' t'.
Proof.
  intros Hk H; destruct H as [l v pi o o' Hnb Hg | o o' [va [d q]] l u Hnbv Hna Hb Hl Hu
                             | o o1 o2 [va [d q]] owner l v t' Hnbv Hna Hb Hnl Hu Hg | o o' [va d] t bc Hf Had Hu
                             | a res hd tl an fr He].
  - destruct pi as [va d]; destruct (swap_give_back _ _ _ _ _ _ Hk Hg) as (sh' & Hg' & Hk').
    exists sh'; split; [| exact Hk'].
    apply (ReorgEndShrLoan l v (sigma sh va, d)); [rewrite swap_shr_bor by exact Hk; exact Hnb | exact Hg'].
  - destruct (swap_updates_entry _ _ _ _ _ _ Hk Hu) as [Hu' Hk']; exists sh; split; [| exact Hk'].
    apply (ReorgEndShrEntry _ _ (sigma sh va, (d, q)) l u); unfold fea_path in *; simpl in *;
      [exact Hnbv | rewrite sigma_in_abs; exact Hna | apply swap_fea; assumption | rewrite swap_shr_loan by exact Hk; exact Hl | exact Hu'].
  - destruct (swap_updates_entry _ _ _ _ _ _ Hk Hu) as [Hu' Hk'].
    destruct (swap_give_back _ _ _ _ _ _ Hk' Hg) as (sh' & Hg' & Hk'').
    exists sh'; split; [| exact Hk''].
    destruct owner as [ova od].
    apply (ReorgEndMutEntry _ (swap_st sh o1) _ (sigma sh va, (d, q)) (sigma sh ova, od) l v t'); unfold fea_path, fea_content in *; simpl in *;
      [exact Hnbv | rewrite sigma_in_abs; exact Hna | apply swap_fea; assumption | exact Hnl
      | exact Hu' | exact Hg'].
  - destruct (swap_updates _ _ _ _ _ _ Hk Hu) as [Hu' Hk']; exists sh; split; [| exact Hk'].
    apply (ReorgDropDead _ _ (sigma sh va, d) t bc); [apply swap_fp; assumption | exact Had | exact Hu'].
  - set (o := {| frames := fr; abs := hd ++ [a] ++ tl; anons := an |}) in *.
    assert (Ha : nth_error (abs o) (length hd) = Some a) by apply nth_error_length.
    replace {| frames := fr; abs := hd ++ tl; anons := res ++ an |} with (end_st (length hd) res o)
      by (unfold end_st, o; simpl; rewrite remove_nth_mid; reflexivity).
    destruct (swap_end _ _ _ _ _ Hk Ha He) as (r' & a' & res' & sh' & Ha' & He' & Ee & Hk').
    exists sh'; rewrite <- Ee; split; [exact (end_abs_at _ _ _ _ Ha' He') | exact Hk'].
Qed.

Lemma swap_runs sh t out : sw_ok sh t -> runs t out -> exists sh', runs (swap_st sh t) (swap_st sh' out) /\ sw_ok sh' out.
Proof.
  intros Hk Hr; revert sh Hk; induction Hr as [t t' H | t | t m out _ IH1 _ IH2]; intros sh Hk.
  - destruct (swap_step _ _ _ Hk H) as (sh' & H' & Hk'); exists sh'; split; [apply rt_step; exact H' | exact Hk'].
  - exists sh; split; [apply rt_refl | exact Hk].
  - destruct (IH1 _ Hk) as (sh1 & R1 & Hk1); destruct (IH2 _ Hk1) as (sh2 & R2 & Hk2).
    exists sh2; split; [exact (rt_trans _ _ _ _ _ R1 R2) | exact Hk2].
Qed.

Lemma swap_le sh t : sw_ok sh t -> le_sharp (swap_st sh t) t.
Proof.
  destruct t as [fr an ab]; destruct sh as [| k | k | r k]; simpl; intro Hk; [apply rt_refl | | |].
  - apply rt_step; apply LePermAnons; apply Permutation_lswap.
  - apply rt_step; apply LePermAbs; apply Permutation_lswap.
  - destruct Hk as (A & HA & Hk); rewrite HA.
    destruct (nth_error_split _ _ HA) as (hd & tl & -> & <-); rewrite list_set_app.
    eapply rt_trans; [apply rt_step, LePermAbs, Permutation_sym, Permutation_middle |].
    eapply rt_trans; [apply rt_step, LePermInAbs, Permutation_lswap |].
    apply rt_step, LePermAbs, Permutation_middle.
Qed.

(** * Reorderings *)

Definition reorder : state -> state -> Prop :=
  clos_refl_trans state (fun s t => exists sh, sw_ok sh t /\ s = swap_st sh t).

Lemma reorder_runs s t out : reorder s t -> runs t out -> exists s', runs s s' /\ reorder s' out.
Proof.
  intro Hre; revert out; induction Hre as [s t (sh & Hk & ->) | t | s m t _ IH1 _ IH2]; intros out Hr.
  - destruct (swap_runs _ _ _ Hk Hr) as (sh' & R & Hk'); exists (swap_st sh' out); split; [exact R | apply rt_step; eauto].
  - exists out; split; [exact Hr | apply rt_refl].
  - destruct (IH2 _ Hr) as (m' & Rm & Hm); destruct (IH1 _ Rm) as (s' & Rs & Hs).
    exists s'; split; [exact Rs | exact (rt_trans _ _ _ _ _ Hs Hm)].
Qed.

Lemma reorder_le s t : reorder s t -> le_sharp s t.
Proof.
  induction 1 as [s t (sh & Hk & ->) | t | s m t _ IH1 _ IH2]; [exact (swap_le _ _ Hk) | apply rt_refl | exact (rt_trans _ _ _ _ _ IH1 IH2)].
Qed.

Lemma reorder_anons fr an an' ab : Permutation an an' -> reorder {| frames := fr; anons := an; abs := ab |} {| frames := fr; anons := an'; abs := ab |}.
Proof.
  intro H; apply perm_lswaps in H; induction H as [a b (k & Hk & ->) | a | a b c _ IH1 _ IH2];
    [apply rt_step; exists (ShAnon k); split; [exact Hk | reflexivity] | apply rt_refl | exact (rt_trans _ _ _ _ _ IH1 IH2)].
Qed.

Lemma reorder_abs fr an ab ab' : Permutation ab ab' -> reorder {| frames := fr; anons := an; abs := ab |} {| frames := fr; anons := an; abs := ab' |}.
Proof.
  intro H; apply perm_lswaps in H; induction H as [a b (k & Hk & ->) | a | a b c _ IH1 _ IH2];
    [apply rt_step; exists (ShAbs k); split; [exact Hk | reflexivity] | apply rt_refl | exact (rt_trans _ _ _ _ _ IH1 IH2)].
Qed.

Lemma reorder_in_abs fr an a a' tl :
  Permutation a a' -> reorder {| frames := fr; anons := an; abs := a :: tl |} {| frames := fr; anons := an; abs := a' :: tl |}.
Proof.
  intro H; apply perm_lswaps in H; induction H as [x y (k & Hk & ->) | x | x y z _ IH1 _ IH2];
    [apply rt_step; exists (ShElem 0 k); split; [exists y; split; [reflexivity | exact Hk] | reflexivity] | apply rt_refl
    | exact (rt_trans _ _ _ _ _ IH1 IH2)].
Qed.

(** * Padding *)

Definition inert (v : val) : Prop :=
  (exists t, v = bot_of t) \/ (exists t bc, all_dead bc = true /\ v = VBorrow t bc).

Definition shr_ref (l : loc) (t : ty) : val := VBorrow t (SingleBorrow VPEpsilon (BShared l t)).

Definition junk (v : val) : Prop := inert v \/ exists l t, v = shr_ref l t.

(** A shared reference among the padding [J] of [u] has its loan in [u]. *)
Definition refs_ok (u : state) (J : list val) : Prop :=
  forall l t, In (shr_ref l t) J -> (exists Γ, labels_typed Γ u) /\ In (ELoan TShr l) (state_eps u).

Definition pad0 (s u : state) (J : list val) : Prop :=
  frames u = frames s /\ Forall junk J /\ anons u = anons s ++ J /\
  exists E, Forall (fun a : region_abs => a = []) E /\ abs u = abs s ++ E.

(** [u] is [s] with padding after its own anonymous values and abstractions. *)
Definition pad (s u : state) : Prop := exists J, pad0 s u J /\ refs_ok u J.

Lemma junk_borrow v d t bc :
  junk v -> dp_applies d v (VBorrow t bc) ->
  d = [] /\ v = VBorrow t bc /\ (all_dead bc = true \/ exists l, bc = SingleBorrow VPEpsilon (BShared l t)).
Proof.
  intros [[(t0 & ->) | (t0 & bc0 & Ha & ->)] | (l & t0 & ->)] Hd.
  - destruct (bot_of_sub _ _ _ Hd) as [t' E]; destruct t'; discriminate E.
  - inversion Hd as [| | | | | | t1 bc1 q l v0 x dp He Hd']; subst; [repeat split; left; exact Ha |].
    pose proof (dead_entry _ _ _ Ha He); discriminate.
  - inversion Hd as [| | | | | | t1 bc1 q l' v0 x dp He Hd']; subst; [repeat split; right; exists l; reflexivity |].
    inversion He.
Qed.

Lemma junk_no_loan v d x : junk v -> dp_applies d v x -> (forall l u, x <> VShrLoan l u) /\ (forall l t, x <> VMutLoan l t).
Proof.
  intros [[(t0 & ->) | (t0 & bc0 & Ha & ->)] | (l0 & t0 & ->)] Hd.
  - destruct (bot_of_sub _ _ _ Hd) as [t' ->]; split; intros; destruct t'; discriminate.
  - inversion Hd as [| | | | | | t1 bc1 q l v0 x' dp He Hd']; subst; [split; intros; discriminate |].
    pose proof (dead_entry _ _ _ Ha He); discriminate.
  - inversion Hd as [| | | | | | t1 bc1 q l v0 x' dp He Hd']; subst; [split; intros; discriminate | inversion He].
Qed.

Lemma junk_no_mut v d t bc q l w : junk v -> dp_applies d v (VBorrow t bc) -> vp_applies q bc (BMut l w) -> False.
Proof.
  intros Hj Hd Hv; destruct (junk_borrow _ _ _ _ Hj Hd) as (_ & _ & [Ha | (l' & ->)]);
    [pose proof (dead_entry _ _ _ Ha Hv); discriminate | inversion Hv].
Qed.

Lemma in_state_vals_anon v o : In v (anons o) -> In v (state_vals o).
Proof. intro H; unfold state_vals; apply in_or_app; right; apply in_or_app; left; exact H. Qed.

Lemma pad_get_s s u J va v : pad0 s u J -> state_get_va va s = Some v -> state_get_va va u = Some v.
Proof.
  destruct s as [fr an ab], u as [fr' an' ab']; intros (Ef & _ & EJ & (E & _ & EE)) Hg; simpl in *; subst.
  destruct va as [n x | n | r i]; simpl in *; [exact Hg | |].
  - rewrite nth_error_app1 by (apply nth_error_Some; rewrite Hg; discriminate); exact Hg.
  - unfold get_abs in *; simpl in *; destruct (nth_error ab r) as [a |] eqn:Ha; [| discriminate].
    rewrite nth_error_app1, Ha by (apply nth_error_Some; rewrite Ha; discriminate); exact Hg.
Qed.

Lemma pad_get_u s u J va v :
  pad0 s u J -> state_get_va va u = Some v ->
  state_get_va va s = Some v \/ exists n, va = Anon n /\ length (anons s) <= n /\ nth_error J (n - length (anons s)) = Some v.
Proof.
  destruct s as [fr an ab], u as [fr' an' ab']; intros (Ef & HJ & EJ & (E & HE & EE)) Hg; simpl in *; subst.
  destruct va as [n x | n | r i]; simpl in *; [left; exact Hg | |].
  - destruct (Nat.lt_ge_cases n (length an)) as [Hn | Hn]; [left; rewrite nth_error_app1 in Hg by exact Hn; exact Hg |].
    right; exists n; split; [reflexivity | split; [exact Hn |]]; rewrite nth_error_app2 in Hg by exact Hn; exact Hg.
  - unfold get_abs in *; simpl in *.
    destruct (Nat.lt_ge_cases r (length ab)) as [Hr | Hr]; [left; rewrite nth_error_app1 in Hg by exact Hr; exact Hg |].
    rewrite nth_error_app2 in Hg by exact Hr; destruct (nth_error E (r - length ab)) as [a |] eqn:Ha; [| discriminate].
    rewrite Forall_forall in HE; rewrite (HE _ (nth_error_In _ _ Ha)) in Hg; destruct i; discriminate.
Qed.

Lemma pad_junk s u J n v : pad0 s u J -> nth_error J n = Some v -> junk v.
Proof. intros (_ & HJ & _) H; rewrite Forall_forall in HJ; exact (HJ _ (nth_error_In _ _ H)). Qed.

Lemma pad_set s u J va w : pad0 s u J -> state_get_va va s <> None -> pad0 (state_set_fun va w s) (state_set_fun va w u) J.
Proof.
  destruct s as [fr an ab], u as [fr' an' ab']; intros (Ef & HJ & EJ & (E & HE & EE)) Hg; simpl in *; subst.
  destruct va as [n x | n | r i]; simpl in *.
  - destruct (nth_error fr n); repeat split; eauto.
  - rewrite list_set_app_l by (apply nth_error_Some; exact Hg); repeat split; eauto.
  - unfold get_abs in Hg; simpl in Hg; destruct (nth_error ab r) as [a |] eqn:Ha; [| exfalso; exact (Hg eq_refl)].
    assert (Hr : r < length ab) by (apply nth_error_Some; rewrite Ha; discriminate).
    rewrite nth_error_app1 by exact Hr; rewrite Ha, list_set_app_l by exact Hr; repeat split; eauto.
Qed.

Lemma pad_set_junk s u J n w :
  pad0 s u J -> length (anons s) <= n -> junk w -> pad0 s (state_set_fun (Anon n) w u) (list_set (n - length (anons s)) w J).
Proof.
  destruct s as [fr an ab], u as [fr' an' ab']; intros (Ef & HJ & EJ & HE) Hn Hw; simpl in *; subst.
  rewrite list_set_app_ge by exact Hn; repeat split; [apply Forall_list_set; assumption | exact HE].
Qed.

Lemma pad_fp s u J va d x :
  pad0 s u J -> fp_applies (va, d) u x -> (forall v d', junk v -> dp_applies d' v x -> False) -> fp_applies (va, d) s x.
Proof.
  intros Hp (b & Hg & Hd) Hx; simpl in *.
  destruct (pad_get_u _ _ _ _ _ Hp Hg) as [Hs | (n & -> & _ & Hn)]; [exists b; split; assumption |].
  exfalso; exact (Hx _ _ (pad_junk _ _ _ _ _ Hp Hn) Hd).
Qed.

Lemma pad_updates s u J va d w u' :
  pad0 s u J -> state_updates (va, d) u w u' -> state_get_va va s <> None -> exists s', state_updates (va, d) s w s' /\ pad0 s' u' J.
Proof.
  intros Hp (b & b' & Hg & Hv & Hs) Hn; simpl in *.
  destruct (state_get_va va s) as [b0 |] eqn:Hg0; [| exfalso; exact (Hn eq_refl)].
  rewrite (pad_get_s _ _ _ _ _ Hp Hg0) in Hg; injection Hg as <-; rewrite (state_set_va_fun _ _ _ _ Hs).
  exists (state_set_fun va b' s); split; [| apply pad_set; [exact Hp | rewrite Hg0; discriminate]].
  exists b0, b'; simpl; split; [exact Hg0 | split; [exact Hv | apply state_set_fun_va; rewrite Hg0; discriminate]].
Qed.

Lemma pad_updates_entry s u J va dea b u' :
  pad0 s u J -> state_updates_entry (va, dea) u b u' -> state_get_va va s <> None ->
  exists s', state_updates_entry (va, dea) s b s' /\ pad0 s' u' J.
Proof.
  intros Hp (x & x' & Hg & Hv & Hs) Hn; simpl in *.
  destruct (state_get_va va s) as [x0 |] eqn:Hg0; [| exfalso; exact (Hn eq_refl)].
  rewrite (pad_get_s _ _ _ _ _ Hp Hg0) in Hg; injection Hg as <-; rewrite (state_set_va_fun _ _ _ _ Hs).
  exists (state_set_fun va x' s); split; [| apply pad_set; [exact Hp | rewrite Hg0; discriminate]].
  exists x0, x'; simpl; split; [exact Hg0 | split; [exact Hv | apply state_set_fun_va; rewrite Hg0; discriminate]].
Qed.

Lemma pad_fea s u J va dea l w : pad0 s u J -> fea_applies (va, dea) u (BMut l w) -> fea_applies (va, dea) s (BMut l w).
Proof.
  intros Hp (x & Hg & (t & bc & Hd & Hv)); simpl in *.
  destruct (pad_get_u _ _ _ _ _ Hp Hg) as [Hs | (n & -> & _ & Hn)]; [exists x; split; [exact Hs | exists t, bc; split; assumption] |].
  exfalso; exact (junk_no_mut _ _ _ _ _ _ _ (pad_junk _ _ _ _ _ Hp Hn) Hd Hv).
Qed.

Lemma pad_shr_bor s u J l : pad0 s u J -> state_contains_shr_bor l s -> state_contains_shr_bor l u.
Proof.
  intros Hp H; inversion H as [? ? [va d] v (b & Hg & Hd) He]; subst.
  exact (SCSB _ _ (va, d) _ (ex_intro _ b (conj (pad_get_s _ _ _ _ _ Hp Hg) Hd)) He).
Qed.

Lemma pad_shr_loan s u J l : pad0 s u J -> state_contains_shr_loan l u -> state_contains_shr_loan l s.
Proof.
  intros Hp H; inversion H as [? ? [va d] v Hf He]; subst; inversion He; subst.
  refine (SCSL _ _ (va, d) _ (pad_fp _ _ _ _ _ _ Hp Hf _) He).
  intros v' d' Hj Hd'; exact (proj1 (junk_no_loan _ _ _ Hj Hd') _ _ eq_refl).
Qed.

Lemma pad_give_back s u J fp w v u' :
  pad0 s u J -> give_back fp w u v u' -> fp_applies fp s w -> exists s', give_back fp w s v s' /\ pad0 s' u' J.
Proof.
  intros Hp Hg Hx; destruct Hg as [[va d] w o v o' Hn _ Hu | v e FR an ahd ahd' atl abtl Hnl].
  - pose proof Hx as (b & Hgs & _); simpl in Hgs.
    destruct (pad_updates _ _ _ _ _ _ _ Hp Hu ltac:(rewrite Hgs; discriminate)) as (s' & Hu' & Hp').
    exists s'; split; [apply GiveBackInPlace; assumption | exact Hp'].
  - set (o := {| frames := FR; anons := an; abs := ahd ++ [ahd' ++ [e] ++ atl] ++ abtl |}) in *.
    assert (HA : nth_error (abs o) (length ahd) = Some (ahd' ++ [e] ++ atl)) by apply nth_error_length.
    assert (He : nth_error (ahd' ++ [e] ++ atl) (length ahd') = Some e) by apply nth_error_length.
    replace {| frames := FR; anons := an; abs := ahd ++ [ahd' ++ atl] ++ abtl |} with (gb_st (length ahd) (length ahd') (ahd' ++ [e] ++ atl) o)
      by (unfold gb_st, o; simpl; rewrite remove_nth_mid, list_set_app; reflexivity).
    destruct Hx as (b & Hgs & _); simpl in Hgs; unfold get_abs in Hgs.
    destruct (nth_error (abs s) (length ahd)) as [A |] eqn:HAs; [| discriminate].
    assert (HAu : nth_error (abs o) (length ahd) = Some A).
    { destruct Hp as (_ & _ & _ & (E & _ & EE)); rewrite EE, nth_error_app1 by (apply nth_error_Some; rewrite HAs; discriminate); exact HAs. }
    rewrite HA in HAu; injection HAu as <-.
    exists (gb_st (length ahd) (length ahd') (ahd' ++ [e] ++ atl) s); split; [exact (give_back_at _ _ _ _ _ _ HAs He Hnl) |].
    assert (Hr : length ahd < length (abs s)) by (apply nth_error_Some; rewrite HAs; discriminate).
    destruct s as [fr0 an0 ab0]; destruct Hp as (Ef & HJ & EJ & (E & HE & EE)); unfold gb_st, o in *; simpl in *.
    rewrite EE, list_set_app_l by exact Hr; repeat split; eauto.
Qed.

Lemma junk_sub_set J i w : inert w -> forall x, In x (list_set i w J) -> In x J \/ inert x.
Proof. intros Hw x H; destruct (in_list_set_inv _ _ _ _ H) as [-> | H']; [right; exact Hw | left; exact H']. Qed.

Lemma pad_step0 s u J u' :
  pad0 s u J -> env_reorg u u' ->
  exists J', (forall x, In x J' -> In x J \/ inert x) /\ (pad0 s u' J' \/ exists s', env_reorg s s' /\ pad0 s' u' J').
Proof.
  intros Hp H; destruct H as [l v [va d] o o' Hnb Hg | o o' [va [d q]] l w Hnbv Hna Hb Hl Hu
                             | o o1 o2 [va [d q]] [ova od] l v t' Hnbv Hna Hb Hnl Hu Hg | o o' [va d] t bc Hf Had Hu
                             | a res hd tl an fr He].
  - exists J; split; [left; exact H |]; right.
    assert (Hf' : fp_applies (va, d) s (VShrLoan l v))
      by (apply (pad_fp _ _ _ _ _ _ Hp (give_back_applies _ _ _ _ _ Hg)); intros v' d' Hj Hd'; exact (proj1 (junk_no_loan _ _ _ Hj Hd') _ _ eq_refl)).
    destruct (pad_give_back _ _ _ _ _ _ _ Hp Hg Hf') as (s' & Hg' & Hp'); exists s'; split; [| exact Hp'].
    apply (ReorgEndShrLoan l v (va, d)); [intro Hc; exact (Hnb (pad_shr_bor _ _ _ _ Hp Hc)) | exact Hg'].
  - destruct Hb as (x & Hgx & (t & bc & Hdx & Hvx)); simpl in Hgx, Hdx.
    destruct (pad_get_u _ _ _ _ _ Hp Hgx) as [Hs | (n & -> & Hn & HJn)].
    + exists J; split; [left; exact H |]; right.
      destruct (pad_updates_entry _ _ _ _ _ _ _ Hp Hu ltac:(rewrite Hs; discriminate)) as (s' & Hu' & Hp').
      exists s'; split; [| exact Hp'].
      exact (ReorgEndShrEntry _ _ (va, (d, q)) l w Hnbv Hna (ex_intro _ x (conj Hs (ex_intro _ t (ex_intro _ bc (conj Hdx Hvx)))))
               (pad_shr_loan _ _ _ _ Hp Hl) Hu').
    + destruct (junk_borrow _ _ _ _ (pad_junk _ _ _ _ _ Hp HJn) Hdx) as (-> & -> & [Ha | (l' & ->)]);
        [pose proof (dead_entry _ _ _ Ha Hvx); discriminate |].
      inversion Hvx; subst.
      destruct Hu as (x0 & x' & Hg0 & (t0 & bc0 & bc' & Hd0 & Hbu & Hv0) & Hs); simpl in *.
      rewrite Hgx in Hg0; injection Hg0 as <-; inversion Hd0; subst; inversion Hbu; subst; inversion Hv0; subst.
      rewrite (state_set_va_fun _ _ _ _ Hs).
      match goal with |- context [state_set_fun (Anon n) ?w _] =>
        assert (Hi : inert w) by (right; match w with VBorrow ?t ?bc => exists t, bc; split; reflexivity end);
        exists (list_set (n - length (anons s)) w J) end.
      split; [exact (junk_sub_set _ _ _ Hi) | left; apply pad_set_junk; [exact Hp | exact Hn | left; exact Hi]].
  - exists J; split; [left; exact H |]; right.
    pose proof (pad_fea _ _ _ _ _ _ _ Hp Hb) as Hb'.
    assert (Hv : state_get_va va s <> None) by (destruct Hb' as (x & Hx & _); simpl in Hx; rewrite Hx; discriminate).
    destruct (pad_updates_entry _ _ _ _ _ _ _ Hp Hu Hv) as (s1 & Hu' & Hp1).
    assert (Ho' : fp_applies (ova, od) s1 (VMutLoan l t'))
      by (apply (pad_fp _ _ _ _ _ _ Hp1 (give_back_applies _ _ _ _ _ Hg)); intros v' d' Hj Hd'; exact (proj2 (junk_no_loan _ _ _ Hj Hd') _ _ eq_refl)).
    destruct (pad_give_back _ _ _ _ _ _ _ Hp1 Hg Ho') as (s2 & Hg' & Hp2).
    exists s2; split; [exact (ReorgEndMutEntry _ _ _ (va, (d, q)) (ova, od) l v t' Hnbv Hna Hb' Hnl Hu' Hg') | exact Hp2].
  - destruct Hf as (b & Hg & Hd); simpl in Hg, Hd.
    destruct (pad_get_u _ _ _ _ _ Hp Hg) as [Hs | (n & -> & Hn & HJn)].
    + exists J; split; [left; exact H |]; right.
      destruct (pad_updates _ _ _ _ _ _ _ Hp Hu ltac:(rewrite Hs; discriminate)) as (s' & Hu' & Hp').
      exists s'; split; [exact (ReorgDropDead _ _ (va, d) t bc (ex_intro _ b (conj Hs Hd)) Had Hu') | exact Hp'].
    + destruct (junk_borrow _ _ _ _ (pad_junk _ _ _ _ _ Hp HJn) Hd) as (-> & -> & [_ | (l' & ->)]); [| discriminate Had].
      destruct Hu as (b0 & b' & Hg0 & Hv & Hs); simpl in *; rewrite Hg in Hg0; injection Hg0 as <-.
      inversion Hv; subst; rewrite (state_set_va_fun _ _ _ _ Hs).
      assert (Hi : inert (bot_of (TRef (view_of bc) t))) by (left; exists (TRef (view_of bc) t); reflexivity).
      exists (list_set (n - length (anons s)) (bot_of (TRef (view_of bc) t)) J).
      split; [exact (junk_sub_set _ _ _ Hi) | left; apply pad_set_junk; [exact Hp | exact Hn | left; exact Hi]].
  - exists J; split; [intros x Hx; left; exact Hx |].
    assert (Ha : nth_error (hd ++ [a] ++ tl) (length hd) = Some a) by apply nth_error_length.
    destruct s as [fr0 an0 ab0]; destruct Hp as (Ef & HJ & EJ & (E & HE & EE)); simpl in Ef, EJ, EE, Ha |- *.
    rewrite EE in Ha; subst fr an.
    destruct (Nat.lt_ge_cases (length hd) (length ab0)) as [Hr | Hr].
    + right; rewrite nth_error_app1 in Ha by exact Hr.
      exists (end_st (length hd) res {| frames := fr0; anons := an0; abs := ab0 |}); split; [exact (end_abs_at {| frames := fr0; anons := an0; abs := ab0 |} _ _ _ Ha He) |].
      unfold end_st; simpl; repeat split; [exact HJ | apply app_assoc |].
      exists E; split; [exact HE |].
      transitivity (remove_nth (length hd) (hd ++ a :: tl)); [symmetry; apply remove_nth_mid |].
      rewrite EE; apply remove_nth_app_l; exact Hr.
    + left; rewrite nth_error_app2 in Ha by exact Hr; rewrite Forall_forall in HE.
      pose proof (HE _ (nth_error_In _ _ Ha)) as ->; inversion He; subst; simpl.
      repeat split; [exact HJ |].
      exists (remove_nth (length hd - length ab0) E); split; [apply Forall_remove_nth; rewrite Forall_forall; exact HE |].
      transitivity (remove_nth (length hd) (hd ++ [] :: tl)); [symmetry; apply remove_nth_mid |].
      rewrite EE; apply remove_nth_app_r; exact Hr.
Qed.

Lemma refs_step u u' J J' :
  env_reorg u u' -> refs_ok u J -> incl J (anons u) -> (forall x, In x J' -> In x J \/ inert x) -> refs_ok u' J'.
Proof.
  intros H Hr Hi Hs l t Hin.
  destruct (Hs _ Hin) as [HinJ | [(t0 & E) | (t0 & bc & Ha & E)]]; [| unfold shr_ref in E; destruct t0; discriminate E | unfold shr_ref in E; injection E as _ <-; simpl in Ha; discriminate Ha].
  destruct (Hr _ _ HinJ) as ((Γ & HΓ) & HL); split; [exists Γ; exact (env_reorg_typed _ _ _ H HΓ) |].
  destruct (reorg_eps_cases _ _ H) as (X & Hp & HX).
  destruct (in_dec ep_eq_dec (ELoan TShr l) (state_eps u')) as [Hin' | Hn]; [exact Hin' | exfalso].
  pose proof (Permutation_in _ (Permutation_sym Hp) HL) as HL'; clear HL; apply in_app_or in HL' as [HL | HL]; [exact (Hn HL) |].
  destruct (In_nth_error _ _ (Hi _ HinJ)) as [n Hn'].
  assert (He : In (EEntry TShr l) (state_eps u)).
  { apply (at_state_eps (Anon n, []) u (shr_ref l t)); [exists (shr_ref l t); split; [exact Hn' | constructor] | econstructor; constructor]. }
  destruct HX as [-> | [(l' & -> & Hne) | [(l' & ->) | (l' & ->)]]]; simpl in HL;
    [exact HL | destruct HL as [E | []]; injection E as ->; exact (Hne He) | destruct HL as [E | []]; discriminate E
    | destruct HL as [E | [E | []]]; discriminate E].
Qed.

Lemma pad_step s u u' : pad s u -> env_reorg u u' -> pad s u' \/ exists s', env_reorg s s' /\ pad s' u'.
Proof.
  intros (J & Hp & Hr) H; destruct (pad_step0 _ _ _ _ Hp H) as (J' & Hs & [Hp' | (s' & H' & Hp')]).
  - left; exists J'; split; [exact Hp' |].
    apply (refs_step _ _ _ _ H Hr); [destruct Hp as (_ & _ & EJ & _); rewrite EJ; intros x Hx; apply in_or_app; right; exact Hx | exact Hs].
  - right; exists s'; split; [exact H' | exists J'; split; [exact Hp' |]].
    apply (refs_step _ _ _ _ H Hr); [destruct Hp as (_ & _ & EJ & _); rewrite EJ; intros x Hx; apply in_or_app; right; exact Hx | exact Hs].
Qed.

Lemma pad_runs s u u' : pad s u -> runs u u' -> exists s', runs s s' /\ pad s' u'.
Proof.
  intros Hp Hr; revert s Hp; induction Hr as [u u' H | u | u m u' _ IH1 _ IH2]; intros s Hp.
  - destruct (pad_step _ _ _ Hp H) as [Hp' | (s' & H' & Hp')]; [exists s; split; [apply rt_refl | exact Hp'] |].
    exists s'; split; [apply rt_step; exact H' | exact Hp'].
  - exists s; split; [apply rt_refl | exact Hp].
  - destruct (IH1 _ Hp) as (s1 & R1 & Hp1); destruct (IH2 _ Hp1) as (s2 & R2 & Hp2).
    exists s2; split; [exact (rt_trans _ _ _ _ _ R1 R2) | exact Hp2].
Qed.

Lemma contains_more_anons v fr an ab X :
  state_contains v {| frames := fr; anons := an; abs := ab |} -> state_contains v {| frames := fr; anons := an ++ X; abs := ab |}.
Proof.
  intros ([va d] & b & Hg & Hd); exists (va, d), b; split; [| exact Hd]; simpl in *.
  destruct va as [n x | n | r i]; simpl in *; [exact Hg | | exact Hg].
  rewrite nth_error_app1 by (apply nth_error_Some; rewrite Hg; discriminate); exact Hg.
Qed.

Lemma pad_anons_le fr an ab J :
  Forall junk J -> (forall l t, In (shr_ref l t) J -> exists w, state_contains (VShrLoan l w) {| frames := fr; anons := an; abs := ab |} /\ ty_of w = t) ->
  le_sharp {| frames := fr; anons := an; abs := ab |} {| frames := fr; anons := an ++ J; abs := ab |}.
Proof.
  intros HJ; revert an; induction HJ as [| x J Hx _ IH]; intros an Hl; [rewrite app_nil_r; apply rt_refl |].
  eapply rt_trans; [| rewrite (app_assoc an [x] J) at 1; apply IH].
  - eapply rt_trans; [apply rt_step | apply rt_step, LePermAnons, Permutation_cons_append].
    destruct Hx as [[(t & ->) | (t & bc & Ha & ->)] | (l & t & ->)]; [exact (LeAnonValue t _) | exact (LeAnonDead t bc _ Ha) |].
    destruct (Hl l t (or_introl eq_refl)) as (w & Hc & <-); exact (LeFreshSharedBorrow _ _ _ Hc).
  - intros l t Hin; destruct (Hl l t (or_intror Hin)) as (w & Hc & Ht); exists w; split; [exact (contains_more_anons _ _ _ _ _ Hc) | exact Ht].
Qed.

Lemma pad_abs_le fr an ab E : Forall (fun a : region_abs => a = []) E -> le_sharp {| frames := fr; anons := an; abs := ab |} {| frames := fr; anons := an; abs := ab ++ E |}.
Proof.
  intro HE; revert ab; induction HE as [| x E -> _ IH]; intro ab; [rewrite app_nil_r; apply rt_refl |].
  eapply rt_trans; [| rewrite (app_assoc ab [[]] E) at 1; apply IH].
  eapply rt_trans; [apply rt_step, LeEmptyAbs | apply rt_step, LePermAbs, Permutation_cons_append].
Qed.

Lemma pad_le s u : pad s u -> le_sharp s u.
Proof.
  intros (J & Hp & Hr).
  assert (Hl : forall l t, In (shr_ref l t) J -> exists w, state_contains (VShrLoan l w) s /\ ty_of w = t).
  { intros l t Hin; destruct (Hr _ _ Hin) as ((Γ & HΓ) & HL).
    destruct (state_eps_at _ _ HL) as ([va d] & sv & Hf & Ha); simpl in Ha; inversion Ha as [l' w]; subst.
    exists w; split.
    - exists (va, d); apply (pad_fp _ _ _ _ _ _ Hp Hf); intros v' d' Hj Hd'; exact (proj1 (junk_no_loan _ _ _ Hj Hd') _ _ eq_refl).
    - destruct (fp_applies_typed _ _ _ _ Hf HΓ) as [E1 _].
      assert (Hv : In (shr_ref l t) (state_vals u)) by (apply in_state_vals_anon; destruct Hp as (_ & _ & EJ & _); rewrite EJ; apply in_or_app; right; exact Hin).
      pose proof (HΓ _ Hv) as E2; simpl in E2; congruence. }
  destruct s as [fr an ab], u as [fr' an' ab']; destruct Hp as (Ef & HJ & EJ & (E & HE & EE)); simpl in *; subst.
  exact (rt_trans _ _ _ _ _ (pad_anons_le fr an ab J HJ Hl) (pad_abs_le fr (an ++ J) ab E HE)).
Qed.

Lemma shr_ref_not_inert l t : ~ inert (shr_ref l t).
Proof. intros [(t0 & E) | (t0 & bc & Ha & E)]; unfold shr_ref in E; [destruct t0; discriminate E | injection E as _ <-; discriminate Ha]. Qed.

Lemma pad_refl s : pad s s.
Proof.
  exists []; split; [repeat split; [constructor | symmetry; apply app_nil_r | exists []; split; [constructor | symmetry; apply app_nil_r]] |].
  intros l t [].
Qed.

(** * Padding then reordering *)

Definition padded (s t : state) : Prop := exists u, pad s u /\ reorder u t.

Lemma padded_runs s t out : padded s t -> runs t out -> exists r, runs s r /\ le_sharp r out.
Proof.
  intros (u & Hp & Hre) Hr.
  destruct (reorder_runs _ _ _ Hre Hr) as (u' & Ru & Hre'); destruct (pad_runs _ _ _ Hp Ru) as (s' & Rs & Hp').
  exists s'; split; [exact Rs | exact (rt_trans _ _ _ _ _ (pad_le _ _ Hp') (reorder_le _ _ Hre'))].
Qed.

Lemma reorder_step u t t' : reorder u t -> env_reorg t t' -> exists u', env_reorg u u' /\ reorder u' t'.
Proof.
  intro Hre; revert t'; induction Hre as [u t (sh & Hk & ->) | t | u m t _ IH1 _ IH2]; intros t' H.
  - destruct (swap_step _ _ _ Hk H) as (sh' & H' & Hk'); exists (swap_st sh' t'); split; [exact H' | apply rt_step; eauto].
  - exists t'; split; [exact H | apply rt_refl].
  - destruct (IH2 _ H) as (m' & Hm & Rm); destruct (IH1 _ Hm) as (u' & Hu & Ru).
    exists u'; split; [exact Hu | exact (rt_trans _ _ _ _ _ Ru Rm)].
Qed.

Lemma padded_step s t t' : padded s t -> env_reorg t t' -> exists s', (s' = s \/ env_reorg s s') /\ padded s' t'.
Proof.
  intros (u & Hp & Hre) H; destruct (reorder_step _ _ _ Hre H) as (u' & Hu & Hre').
  destruct (pad_step _ _ _ Hp Hu) as [Hp' | (s' & Hs & Hp')]; [exists s | exists s']; split; eauto; exists u'; split; assumption.
Qed.

Definition padded_star : state -> state -> Prop := clos_refl_trans state padded.

Lemma padded_star_step s t t' : padded_star s t -> env_reorg t t' -> exists s', (s' = s \/ env_reorg s s') /\ padded_star s' t'.
Proof.
  intro Hp; revert t'; induction Hp as [s t Hp | t | s m t H1 IH1 _ IH2]; intros t' H.
  - destruct (padded_step _ _ _ Hp H) as (s' & Hs & Hp'); exists s'; split; [exact Hs | apply rt_step; exact Hp'].
  - exists t'; split; [right; exact H | apply rt_refl].
  - destruct (IH2 _ H) as (m' & [-> | Hm] & Rm).
    + exists s; split; [left; reflexivity | exact (rt_trans _ _ _ _ _ H1 Rm)].
    + destruct (IH1 _ Hm) as (s' & Hs & Rs); exists s'; split; [exact Hs | exact (rt_trans _ _ _ _ _ Rs Rm)].
Qed.

Lemma padded_star_le s t : padded_star s t -> le_sharp s t.
Proof.
  induction 1 as [s t (u & Hp & Hre) | t | s m t _ IH1 _ IH2];
    [exact (rt_trans _ _ _ _ _ (pad_le _ _ Hp) (reorder_le _ _ Hre)) | apply rt_refl | exact (rt_trans _ _ _ _ _ IH1 IH2)].
Qed.

(** * Answering whole runs *)

Definition answers (source target : state) : Prop :=
  forall out, runs target out -> exists response, runs source response /\ le_sharp response out.

Lemma answers_refl o : answers o o.
Proof. intros out Hr; exists out; split; [exact Hr | apply rt_refl]. Qed.

Lemma answers_trans s m t : answers s m -> answers m t -> answers s t.
Proof.
  intros H1 H2 out Hr; destruct (H2 _ Hr) as (r & Hr' & Hle); destruct (H1 _ Hr') as (r' & Hr'' & Hle').
  exists r'; split; [exact Hr'' | exact (rt_trans _ _ _ _ _ Hle' Hle)].
Qed.

Lemma padded_star_answers s t : padded_star s t -> answers s t.
Proof.
  induction 1 as [s t Hp | t | s m t _ IH1 _ IH2]; [intro out; exact (padded_runs _ _ _ Hp) | apply answers_refl | exact (answers_trans _ _ _ IH1 IH2)].
Qed.

(** A refinement relation answers whole runs when it answers one right step,
    up to itself followed by padding and reordering, or up to a pair of
    states already known to answer. *)
Lemma rule_answers (R : state -> state -> Prop) :
  (forall s m, R s m -> le_sharp s m) ->
  (forall s m m', R s m -> env_reorg m m' ->
     exists s', runs s s' /\ ((exists m'', R s' m'' /\ padded_star m'' m') \/ answers s' m')) ->
  forall s m, R s m -> answers s m.
Proof.
  intros Hle Hstep s m HR out Hr.
  assert (G : forall t out, clos_refl_trans_1n state env_reorg t out -> forall s m, R s m -> padded_star m t ->
                exists r, runs s r /\ le_sharp r out).
  { clear s m HR out Hr; induction 1 as [t | t t1 out H Htl IH]; intros s m HR Hp.
    - exists s; split; [apply rt_refl | exact (rt_trans _ _ _ _ _ (Hle _ _ HR) (padded_star_le _ _ Hp))].
    - destruct (padded_star_step _ _ _ Hp H) as (m1 & [-> | Hm] & Hp1); [exact (IH _ _ HR Hp1) |].
      destruct (Hstep _ _ _ HR Hm) as (s' & Rs & [(m'' & HR' & Hp'') | Ha]).
      + destruct (IH _ _ HR' (rt_trans _ _ _ _ _ Hp'' Hp1)) as (r & Rr & Hr); exists r; split; [exact (rt_trans _ _ _ _ _ Rs Rr) | exact Hr].
      + destruct (answers_trans _ _ _ Ha (padded_star_answers _ _ Hp1) out (clos_rt1n_rt _ _ _ _ Htl)) as (r & Rr & Hr).
        exists r; split; [exact (rt_trans _ _ _ _ _ Rs Rr) | exact Hr]. }
  exact (G _ _ (clos_rt_rt1n _ _ _ _ Hr) _ _ HR (rt_refl _ _ _)).
Qed.
