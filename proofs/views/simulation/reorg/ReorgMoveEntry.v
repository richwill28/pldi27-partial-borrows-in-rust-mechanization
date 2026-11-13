(*! [LeMoveEntry] answers every reorganisation run.  The right side is the
    left one with entry [q] of the reference at [(va, d)] dead, or with that
    reference dropped to a bottom once its other entries are dead, and with
    the moved entry as a full-view reference in its last anonymous value
    ([me_at]).  A right step inside the moved entry is the left's step below
    entry [q]; ending the moved entry is ending entry [q] on the left, after
    which the two sides differ by an inert dead reference. *)

From Stdlib Require Import List Arith Lia Relations.Relation_Operators Relations.Operators_Properties Permutation.
Require Import Mechanization.semantics.views.combined.PlusSemantics.
Require Import Mechanization.semantics.common.data.Base Mechanization.proofs.common.lib Mechanization.proofs.common.operations.CommonOperations.
Require Import Mechanization.proofs.views.common.operations.ViewsOperations.
Require Import Mechanization.proofs.views.combined.PlusSemantics.
Require Import Mechanization.proofs.views.symbolic.operations.ValueOperations.
Require Import Mechanization.proofs.views.invariants.RefsFit.
Require Import Mechanization.proofs.views.invariants.Endpoints.
Require Import Mechanization.proofs.views.simulation.reorg.ReorgReorder.
Require Import Mechanization.proofs.views.simulation.reorg.ReorgCongruence.
Require Import Mechanization.proofs.views.simulation.reorg.ReorgMove.
Import ListNotations.

Definition mref (l : loc) (w : val) : val := VBorrow (ty_of w) (SingleBorrow VPEpsilon (BMut l w)).

(** What becomes of the reference holding the moved entry. *)
Definition me_h (k : bool) (q : viewpoint) : val -> val :=
  if k then (fun u => VBot (ty_of u)) else kill_node q TMut.

Record me_at (s m : state) (va : val_addr) (d : direct_path) (q : viewpoint) (l : loc) (w : val) (k : bool) : Prop := {
  me_ref : exists t bc, fp_applies (va, d) s (VBorrow t bc) /\ vp_applies q bc (BMut l w) /\
             (k = true -> all_dead (content_upd q (fun _ => BDead TMut) bc) = true);
  me_abs : forall r i, va <> InAbs r i;
  me_out : ~ dp_inside_borrowed_val d;
  me_eq : m = add_last (mref l w) (state_map (va, d) (me_h k q) s)
}.

Lemma length_state_map fp o f : length (anons (state_map fp f o)) = length (anons o).
Proof.
  unfold state_map; destruct (state_get_va (fst fp) o); [| reflexivity].
  destruct fp as [[n x | n | r i] d]; simpl; [destruct (nth_error (frames o) n) | apply length_list_set | destruct (nth_error (abs o) r)]; reflexivity.
Qed.

Lemma kill_dead_path q k u e x : dp_applies (PiUnbor q :: e) (kill_node q k u) x -> False.
Proof.
  intro H; destruct u; simpl in H; inversion H as [| | | | | | t' bc' q' l' a ? ? He Hd]; subst.
  destruct (content_upd_same _ _ _ _ He) as (b0 & _ & E); discriminate E.
Qed.

Lemma seg_disjoint va d seg seg' e e' : seg <> seg' -> fp_disjoint (va, d ++ seg :: e) (va, d ++ seg' :: e').
Proof.
  intros Hne [[_ (s & P)] | [_ (s & P)]]; cbn [snd] in P; rewrite <- app_assoc in P; apply app_inv_head in P; injection P; congruence.
Qed.

Lemma map_gb_st va d r i A o f :
  (forall r' i', va <> InAbs r' i') -> state_map (va, d) f (gb_st r i A o) = gb_st r i A (state_map (va, d) f o).
Proof.
  intro Hn; unfold state_map, gb_st; cbn [fst snd].
  destruct va as [n x | n | r' i']; [| | exfalso; exact (Hn _ _ eq_refl)]; simpl.
  - destruct (nth_error (frames o) n) as [f0 |]; simpl; [| reflexivity]; destruct (nth_error (frames o) n); reflexivity.
  - destruct (nth_error (anons o) n); reflexivity.
Qed.

Lemma map_end_st va d r res o f :
  (forall r' i', va <> InAbs r' i') -> state_map (shift_va (length res) va, d) f (end_st r res o) = end_st r res (state_map (va, d) f o).
Proof.
  intro Hn; unfold state_map, end_st; cbn [fst snd].
  destruct va as [n x | n | r' i']; [| | exfalso; exact (Hn _ _ eq_refl)]; simpl.
  - destruct (nth_error (frames o) n) as [f0 |]; simpl; [| reflexivity]; destruct (nth_error (frames o) n); reflexivity.
  - rewrite nth_error_app2 by lia; replace (length res + n - length res) with n by lia.
    destruct (nth_error (anons o) n); simpl; [rewrite list_set_app_r |]; reflexivity.
Qed.

Lemma abs_state_map va d o f : (forall r i, va <> InAbs r i) -> abs (state_map (va, d) f o) = abs o.
Proof.
  intro Hn; unfold state_map; simpl; destruct (state_get_va va o); [| reflexivity].
  destruct va as [n x | n | r i]; simpl; [destruct (nth_error (frames o) n) | | exfalso; exact (Hn _ _ eq_refl)]; reflexivity.
Qed.

Lemma map_last v o f : state_map (Anon (length (anons o)), []) f (add_last v o) = add_last (f v) o.
Proof.
  unfold state_map; cbn [fst snd]; rewrite get_last; unfold add_last; simpl.
  rewrite <- (Nat.add_0_r (length (anons o))), list_set_app_r; reflexivity.
Qed.

Section MoveEntry.

Variables (s m : state) (va : val_addr) (d : direct_path) (q : viewpoint) (l : loc) (w : val) (k : bool).
Hypothesis H : me_at s m va d q l w k.

Let n0 := length (anons s).

Lemma me_len : length (anons (state_map (va, d) (me_h k q) s)) = n0.
Proof. apply length_state_map. Qed.

Lemma me_root : exists t bc r, state_get_va va s = Some r /\ dp_applies d r (VBorrow t bc) /\ vp_applies q bc (BMut l w) /\
  (k = true -> all_dead (content_upd q (fun _ => BDead TMut) bc) = true).
Proof. destruct (me_ref _ _ _ _ _ _ _ _ H) as (t & bc & (r & Hg & Hd) & Hv & Hk); exists t, bc, r; repeat split; assumption. Qed.

Lemma me_get_last : state_get_va (Anon n0) m = Some (mref l w).
Proof. rewrite (me_eq _ _ _ _ _ _ _ _ H); rewrite <- me_len; apply get_last. Qed.

Lemma me_in e x : fp_applies (Anon n0, PiUnbor VPEpsilon :: e) m x <-> fp_applies (va, d ++ PiUnbor q :: e) s x.
Proof.
  destruct (me_ref _ _ _ _ _ _ _ _ H) as (t & bc & Hf & Hv & _).
  split.
  - intros (y & Hg & He); cbn [fst snd] in Hg, He; rewrite me_get_last in Hg; injection Hg as <-.
    inversion He as [| | | | | | t' bc' q' l' a ? ? Hv' Hd']; subst; inversion Hv'; subst.
    exact (fp_applies_app (va, d) _ _ _ _ Hf (DPUnbor _ _ _ _ _ _ _ Hv Hd')).
  - intro Hx; exists (mref l w); split; [exact me_get_last |].
    pose proof (fp_applies_below _ _ _ _ _ _ Hf Hx) as Hb; inversion Hb as [| | | | | | t' bc' q' l' a ? ? Hv' Hd']; subst.
    pose proof (vp_applies_det _ _ _ _ Hv' Hv) as E; injection E as <- <-.
    exact (DPUnbor _ _ _ _ _ _ _ (EntrySingle _ _) Hd').
Qed.

Lemma me_get_m va' d' x :
  va' <> Anon n0 -> fp_applies (va', d') m x -> active x ->
  (k = false /\ va' = va /\ d' = d /\ exists t bc, fp_applies (va, d) s (VBorrow t bc) /\ x = kill_node q TMut (VBorrow t bc)) \/
  (fp_applies (va', d') s x /\ fp_disjoint (va', d') (va, d ++ [PiUnbor q]) /\
   (fp_disjoint (va', d') (va, d) \/ (k = false /\ va' = va /\ exists q2 e, d' = d ++ PiUnbor q2 :: e /\ q2 <> q)) /\
   forall w0, state_write (va', d') (state_map (va, d) (me_h k q) s) w0 = state_map (va, d) (me_h k q) (state_write (va', d') s w0)).
Proof.
  intros Hne (y & Hg & Hy) Ha; cbn [fst snd] in Hg, Hy; rewrite (me_eq _ _ _ _ _ _ _ _ H) in Hg.
  rewrite get_not_last in Hg by (rewrite me_len; exact Hne).
  destruct me_root as (t & bc & r & Hr & Hd & Hv & Hk).
  destruct (val_addr_eq_dec va' va) as [-> | Hva].
  - unfold state_map in Hg; cbn [fst snd] in Hg; rewrite Hr, state_set_fun_get in Hg by (rewrite Hr; discriminate); injection Hg as <-.
    assert (Hdm : dp_applies d (val_map d (me_h k q) r) (me_h k q (VBorrow t bc))) by exact (val_map_applies _ _ _ _ Hd).
    destruct (active_not_above _ _ _ _ _ Hdm (me_out _ _ _ _ _ _ _ _ H) Hy Ha) as [Hdis | (e & ->)].
    + assert (Hfd : fp_disjoint (va, d') (va, d)) by (intros [[_ P] | [_ P]]; apply Hdis; [left | right]; exact P).
      right; split; [| split; [exact (dp_disjoint_ext_r _ _ _ _ Hfd) | split; [left; exact Hfd |]]].
      * exists r; split; [exact Hr |].
        replace r with (val_map d (fun _ => VBorrow t bc) (val_map d (me_h k q) r))
          by (rewrite val_map_comp; exact (val_set_self _ _ _ Hd)).
        exact (val_map_disjoint_applies _ _ _ _ _ (dp_disjoint_sym _ _ Hdis) Hy).
      * intro w0; unfold state_write; apply state_map_comm; exact Hfd.
    + destruct (dp_applies_split _ _ _ _ Hy) as (z & Hz & He); rewrite (dp_applies_det _ _ _ _ Hz Hdm) in He.
      destruct k; cbn [me_h] in He.
      * exfalso; destruct (bot_below _ _ _ He) as [_ ->]; exact (bot_not_active _ Ha).
      * destruct e as [| seg e].
        -- inversion He; subst; left; split; [reflexivity | split; [reflexivity | split; [rewrite app_nil_r; reflexivity |]]].
           exists t, bc; split; [exists r; split; assumption | reflexivity].
        -- destruct (dp_segment_eq_dec seg (PiUnbor q)) as [-> | Hseg]; [exfalso; exact (kill_dead_path _ _ _ _ _ He) |].
           apply (kill_node_applies q TMut seg e (VBorrow t bc) x Hseg) in He.
           inversion He as [| | | | | | t' bc' q2 l2 a ? ? Hv2 Hd2]; subst.
           right; split; [exact (fp_applies_app (va, d) _ _ _ _ (ex_intro _ r (conj Hr Hd)) He) |].
           split; [exact (seg_disjoint _ _ _ _ _ _ Hseg) |].
           split; [right; split; [reflexivity | split; [reflexivity | exists q2, e; split; [reflexivity | congruence]]] |].
           intro w0; unfold state_write; rewrite !state_map_app, !state_map_comp; apply state_map_ext; intro u.
           apply kill_node_map.
  - right; unfold state_map in Hg; cbn [fst] in Hg.
    assert (Hfd : fp_disjoint (va', d') (va, d)) by (intros [[E _] | [E _]]; simpl in E; congruence).
    split; [| split; [exact (dp_disjoint_ext_r _ _ _ _ Hfd) | split; [left; exact Hfd | intro w0; unfold state_write; apply state_map_comm; exact Hfd]]].
    exists y; split; [| exact Hy].
    destruct (state_get_va va s) as [r' |] eqn:E; [rewrite (state_set_va_other _ _ _ _ _ (state_set_fun_va va _ s ltac:(rewrite E; discriminate)) Hva) in Hg |]; exact Hg.
Qed.

Lemma me_get_s va' d' x :
  fp_applies (va', d') s x -> active x ->
  (va' = va /\ d' = d) \/
  (va' = va /\ exists e, d' = d ++ PiUnbor q :: e /\ fp_applies (Anon n0, PiUnbor VPEpsilon :: e) m x) \/
  (va' <> Anon n0 /\ fp_applies (va', d') m x /\ fp_disjoint (va', d') (va, d ++ [PiUnbor q])).
Proof.
  intros (y & Hg & Hy) Ha; cbn [fst snd] in Hg, Hy; destruct me_root as (t & bc & r & Hr & Hd & Hv & Hk).
  assert (Hnl : va' <> Anon n0) by exact (valid_not_last _ _ _ Hg).
  assert (Hm : forall z, state_get_va va' (state_map (va, d) (me_h k q) s) = Some z -> dp_applies d' z x -> fp_applies (va', d') m x).
  { intros z Hz Hdz; exists z; split; [| exact Hdz]; cbn [fst]; rewrite (me_eq _ _ _ _ _ _ _ _ H), get_not_last by (rewrite me_len; exact Hnl); exact Hz. }
  destruct (val_addr_eq_dec va' va) as [-> | Hva].
  - rewrite Hr in Hg; injection Hg as <-.
    assert (Hz : state_get_va va (state_map (va, d) (me_h k q) s) = Some (val_map d (me_h k q) r))
      by (unfold state_map; cbn [fst snd]; rewrite Hr; apply state_set_fun_get; rewrite Hr; discriminate).
    destruct (active_not_above _ _ _ _ _ Hd (me_out _ _ _ _ _ _ _ _ H) Hy Ha) as [Hdis | ([| seg e] & ->)].
    + right; right; split; [exact Hnl | split].
      * exact (Hm _ Hz (val_map_disjoint_applies _ _ _ _ _ (dp_disjoint_sym _ _ Hdis) Hy)).
      * apply dp_disjoint_ext_r; intros [[_ P] | [_ P]]; apply Hdis; [left | right]; exact P.
    + left; split; [reflexivity | apply app_nil_r].
    + destruct (dp_applies_split _ _ _ _ Hy) as (z & Hz' & He); rewrite (dp_applies_det _ _ _ _ Hz' Hd) in He.
      inversion He as [| | | | | | t' bc' q2 l2 a ? ? Hv2 Hd2]; subst.
      destruct (viewpoint_eq_dec q2 q) as [-> | Hq].
      * right; left; split; [reflexivity | exists e; split; [reflexivity |]].
        apply me_in; exact (fp_applies_app (va, d) _ _ _ _ (ex_intro _ r (conj Hr Hd)) He).
      * destruct k eqn:Ek.
        -- exfalso; pose proof (dead_entry _ _ _ (Hk eq_refl) (content_upd_other _ _ _ _ _ Hq Hv2)); discriminate.
        -- right; right; split; [exact Hnl | split; [| exact (seg_disjoint va d (PiUnbor q2) (PiUnbor q) e [] ltac:(congruence))]].
           apply (Hm _ Hz); apply (dp_applies_app _ _ _ _ _ (val_map_applies _ _ _ _ Hd)); cbn [me_h].
           apply kill_node_applies; [congruence | exact He].
  - right; right; split; [exact Hnl | split; [| apply dp_disjoint_ext_r; intros [[E _] | [E _]]; simpl in E; congruence]].
    apply (Hm y); [unfold state_map; cbn [fst]; rewrite Hr; rewrite (state_set_va_other _ _ _ _ _ (state_set_fun_va va _ s ltac:(rewrite Hr; discriminate)) Hva); exact Hg | exact Hy].
Qed.

Lemma me_shr_bor l2 : state_contains_shr_bor l2 s -> state_contains_shr_bor l2 m.
Proof.
  intro Hc; inversion Hc as [? ? [va2 d2] z Hf Hs]; subst.
  assert (Ha : active z) by (inversion Hs; right; right; eauto).
  destruct (me_get_s _ _ _ Hf Ha) as [(-> & ->) | [(_ & e & _ & Hm) | (_ & Hm & _)]]; [| exact (SCSB _ _ _ _ Hm Hs) | exact (SCSB _ _ _ _ Hm Hs)].
  destruct me_root as (t & bc & r & Hr & Hd & Hv & Hk).
  assert (Ez : z = VBorrow t bc) by exact (fp_applies_det _ _ _ _ Hf (ex_intro _ r (conj Hr Hd))); subst z.
  inversion Hs as [? ? ? q2 u Hv2]; subst.
  assert (Hq : q2 <> q) by (intros ->; pose proof (vp_applies_det _ _ _ _ Hv Hv2); discriminate).
  assert (Ek : k = false)
    by (destruct k; [exfalso; pose proof (dead_entry _ _ _ (Hk eq_refl) (content_upd_other _ _ _ _ _ Hq Hv2)); discriminate | reflexivity]).
  apply (SCSB _ _ (va, d) (me_h k q (VBorrow t bc))); [| rewrite Ek; econstructor; exact (content_upd_other _ _ _ _ _ Hq Hv2)].
  exists (val_map d (me_h k q) r); split.
  - cbn [fst]; rewrite (me_eq _ _ _ _ _ _ _ _ H), get_not_last by (rewrite me_len; exact (valid_not_last _ _ _ Hr)).
    unfold state_map; cbn [fst snd]; rewrite Hr; apply state_set_fun_get; rewrite Hr; discriminate.
  - exact (val_map_applies _ _ _ _ Hd).
Qed.

Lemma me_shr_loan l2 : state_contains_shr_loan l2 m -> state_contains_shr_loan l2 s.
Proof.
  intro Hc; inversion Hc as [? ? [va2 d2] z Hf Hs]; subst; inversion Hs; subst.
  destruct (val_addr_eq_dec va2 (Anon n0)) as [-> | Hne].
  - destruct d2 as [| seg e].
    + destruct Hf as (y & Hg & Hy); cbn [fst snd] in Hg, Hy; rewrite me_get_last in Hg; injection Hg as <-; inversion Hy.
    + assert (Eseg : seg = PiUnbor VPEpsilon).
      { destruct Hf as (y & Hg & Hy); cbn [fst snd] in Hg, Hy; rewrite me_get_last in Hg; injection Hg as <-.
        inversion Hy as [| | | | | | t' bc' q2 l3 a ? ? Hv2 Hd2]; inversion Hv2; congruence. }
      subst seg; exact (SCSL _ _ _ _ (proj1 (me_in _ _) Hf) (IsShrLoan_ _ _)).
  - destruct (me_get_m _ _ _ Hne Hf ltac:(left; eauto)) as [(_ & _ & _ & t & bc & _ & E) | (Hs' & _)]; [discriminate E |].
    exact (SCSL _ _ _ _ Hs' (IsShrLoan_ _ _)).
Qed.

Lemma view_content_upd q0 bc b h : vp_applies q0 bc b -> entry_mode (h b) = entry_mode b -> view_of (content_upd q0 h bc) = view_of bc.
Proof. intros Hv Hm; inversion Hv; subst; simpl; rewrite ?vp_eqb_refl; simpl; rewrite Hm; reflexivity. Qed.

Lemma me_h_upd t bc h : vp_applies q bc (BMut l w) -> entry_mode (h (BMut l w)) = TMut ->
  me_h k q (VBorrow t (content_upd q h bc)) = me_h k q (VBorrow t bc).
Proof.
  intros Hv Hm; destruct k; simpl.
  - rewrite (view_content_upd _ _ _ _ Hv Hm); reflexivity.
  - rewrite content_upd_comp; reflexivity.
Qed.

Lemma map_write_same va0 d0 o f z : state_map (va0, d0) f (state_write (va0, d0) o z) = state_write (va0, d0) o (f z).
Proof. unfold state_write; rewrite state_map_comp; reflexivity. Qed.

Lemma me_write_in e w0 m' :
  state_updates (Anon n0, PiUnbor VPEpsilon :: e) m w0 m' ->
  exists s', state_updates (va, d ++ PiUnbor q :: e) s w0 s' /\ me_at s' m' va d q l (val_set e w w0) k.
Proof.
  intro Hu; apply state_updates_write in Hu as ((u & Hu & Ht) & ->).
  pose proof (proj1 (me_in e u) Hu) as Hs.
  destruct (me_ref _ _ _ _ _ _ _ _ H) as (t & bc & Hf & Hv & Hk).
  assert (Hwu : dp_applies e w u).
  { destruct Hu as (y & Hg & Hy); cbn [fst snd] in Hg, Hy; rewrite me_get_last in Hg; injection Hg as <-.
    inversion Hy as [| | | | | | t' bc' q' l' a ? ? Hv' Hd']; subst; inversion Hv'; subst; exact Hd'. }
  set (h := fun b : borrow_entry => BMut l (val_set e w w0)).
  assert (Ebc : content_map q (val_map e (fun _ => w0)) bc = content_upd q h bc)
    by (unfold content_map; apply (content_upd_ext_at _ _ _ _ _ Hv); reflexivity).
  exists (state_write (va, d ++ PiUnbor q :: e) s w0); split; [apply state_updates_write; split; [exists u; split; assumption | reflexivity] |].
  rewrite (state_write_nest _ _ _ _ _ _ Hf); cbn [val_set val_map]; rewrite Ebc.
  destruct H as [_ Hab Hout Em]; constructor; try assumption.
  - exists t, (content_upd q h bc); split; [exact (state_write_applies _ _ _ _ Hf) | split; [exact (content_upd_applies _ _ _ h Hv) |]].
    intro Ek; rewrite content_upd_comp; exact (Hk Ek).
  - rewrite map_write_same, me_h_upd by (exact Hv || reflexivity).
    rewrite <- (state_map_at _ _ _ _ Hf), Em at 1; rewrite <- me_len, write_last.
    unfold mref; cbn [val_set val_map content_map content_upd]; rewrite vp_eqb_refl; cbn [entry_map].
    rewrite (val_set_ty _ _ _ _ Hwu Ht); reflexivity.
Qed.

Lemma me_write_out va' d' x w0 m' :
  va' <> Anon n0 -> fp_applies (va', d') m x -> fp_applies (va', d') s x ->
  (fp_disjoint (va', d') (va, d) \/ (k = false /\ va' = va /\ exists q2 e, d' = d ++ PiUnbor q2 :: e /\ q2 <> q)) ->
  (forall w1, state_write (va', d') (state_map (va, d) (me_h k q) s) w1 = state_map (va, d) (me_h k q) (state_write (va', d') s w1)) ->
  state_updates (va', d') m w0 m' -> exists s', state_updates (va', d') s w0 s' /\ me_at s' m' va d q l w k.
Proof.
  intros Hne Hm Hs Hcls Hcomm Hu; apply state_updates_write in Hu as ((u & Hu & Ht) & ->); rewrite (fp_applies_det _ _ _ _ Hu Hm) in Ht.
  exists (state_write (va', d') s w0); split; [apply state_updates_write; split; [exists x; split; assumption | reflexivity] |].
  destruct (me_ref _ _ _ _ _ _ _ _ H) as (t & bc & Hf & Hv & Hk).
  destruct H as [_ Hab Hout Em]; constructor; try assumption.
  - destruct Hcls as [Hdis | (Ek & -> & q2 & e & -> & Hq)].
    + exists t, bc; split; [exact (state_map_disjoint_applies _ _ _ _ _ Hdis Hf) | split; assumption].
    + rewrite (state_write_nest _ _ _ _ _ _ Hf); cbn [val_set val_map].
      exists t, (content_map q2 (val_map e (fun _ => w0)) bc); split; [exact (state_write_applies _ _ _ _ Hf) |].
      split; [unfold content_map; exact (content_upd_other _ _ _ _ _ (not_eq_sym Hq) Hv) | intro E; congruence].
  - rewrite Em at 1; rewrite write_not_last; [rewrite Hcomm; reflexivity |].
    destruct Hm as (y & Hg & _); cbn [fst] in Hg; rewrite Em, get_not_last in Hg by (rewrite length_state_map; exact Hne); rewrite Hg; discriminate.
Qed.

Lemma me_abs_eq : abs m = abs s.
Proof. rewrite (me_eq _ _ _ _ _ _ _ _ H); exact (abs_state_map _ _ _ _ (me_abs _ _ _ _ _ _ _ _ H)). Qed.

Lemma me_give_back_out va2 d2 v2 m' x :
  va2 <> Anon n0 -> active x -> (forall t bc, x <> kill_node q TMut (VBorrow t bc)) ->
  give_back (va2, d2) x m v2 m' -> exists s', give_back (va2, d2) x s v2 s' /\ me_at s' m' va d q l w k.
Proof.
  intros Hne Ha Hnk Hg; destruct va2 as [n y | n | r i].
  1, 2: inversion Hg as [fp u o w0 o' Hn Hx Hu |]; subst;
        destruct (me_get_m _ _ _ Hne Hx Ha) as [(_ & _ & _ & t & bc & _ & E) | (Hs & _ & Hcls & Hcomm)]; [exfalso; exact (Hnk _ _ E) |];
        destruct (me_write_out _ _ _ _ _ Hne Hx Hs Hcls Hcomm Hu) as (s' & Hs' & H'); exists s'; split; [apply GiveBackInPlace; assumption | exact H'].
  assert (E : d2 = []) by (inversion Hg as [fp u o w0 o' Hn _ Hu |]; subst; [exfalso; apply Hn; exists r, i; reflexivity | reflexivity]); subst d2.
  destruct (give_back_abs_inv _ _ _ _ _ _ Hg) as (A & HA & He & -> & Hnl); rewrite me_abs_eq in HA.
  exists (gb_st r i A s); split; [exact (give_back_at s r i A x v2 HA He Hnl) |].
  destruct (me_ref _ _ _ _ _ _ _ _ H) as (t & bc & Hf & Hv & Hk).
  destruct H as [_ Hab Hout Em]; constructor; try assumption.
  - exists t, bc; split; [exact (fp_gb_st _ _ _ _ _ _ _ Hab Hf) | split; assumption].
  - subst m; rewrite gb_st_add_last, map_gb_st by exact Hab; reflexivity.
Qed.

(** Another entry [q1] of the reference holding the moved entry is written. *)
Lemma me_entry_ref q1 b0 b1 m' :
  k = false -> fea_applies (va, (d, q1)) m b0 -> (forall kk, b0 <> BDead kk) -> entry_mode b1 = entry_mode b0 ->
  state_updates_entry (va, (d, q1)) m b1 m' -> exists s', state_updates_entry (va, (d, q1)) s b1 s' /\ me_at s' m' va d q l w k.
Proof.
  intros Ek Hb0 Hlive Hmode Hu; destruct (state_updates_entry_inv _ _ _ _ Hu) as (t1 & bc1 & bc1' & Hp & Hbu & Hup); unfold fea_path, fea_vp in *; cbn [fst snd] in *.
  destruct (me_ref _ _ _ _ _ _ _ _ H) as (t & bc & Hf & Hv & Hk).
  assert (Hpm : fp_applies (va, d) m (kill_node q TMut (VBorrow t bc))).
  { destruct Hf as (r & Hr & Hd); cbn [fst snd] in Hr, Hd; exists (val_map d (kill_node q TMut) r); split; [| exact (val_map_applies _ _ _ _ Hd)].
    cbn [fst]; rewrite (me_eq _ _ _ _ _ _ _ _ H), get_not_last by (rewrite length_state_map; exact (valid_not_last _ _ _ Hr)).
    rewrite Ek; unfold state_map; cbn [fst snd]; rewrite Hr; apply state_set_fun_get; rewrite Hr; discriminate. }
  pose proof (fp_applies_det _ _ _ _ Hp Hpm) as E; cbn [kill_node] in E; injection E as -> ->.
  destruct (fea_applies_inv _ _ _ Hb0) as (t2 & bc2 & Hp2 & Hv2); unfold fea_path, fea_vp in *; cbn [fst snd] in *.
  pose proof (fp_applies_det _ _ _ _ Hp2 Hpm) as E; cbn [kill_node] in E; injection E as -> ->.
  assert (Hq : q1 <> q) by (intros ->; destruct (content_upd_same _ _ _ _ Hv2) as (b2 & _ & E); exact (Hlive _ E)).
  pose proof (content_upd_back _ _ _ _ _ (Hq) Hv2) as Hv0.
  set (bc3 := content_upd q1 (fun _ => b1) bc).
  rewrite (borrow_updates_upd _ _ _ _ _ Hv2 Hbu), content_upd_comm in Hup by exact Hq.
  exists (state_write (va, d) s (VBorrow t bc3)); split.
  - apply (state_updates_entry_at (va, d) q1 s t bc b1 bc3 _ Hf (borrow_updates_intro _ _ _ _ Hv0)).
    apply state_updates_write; split; [exists (VBorrow t bc); split; [exact Hf |] | reflexivity].
    simpl; unfold bc3; rewrite (view_content_upd _ _ _ _ Hv0 Hmode); reflexivity.
  - destruct H as [_ Hab Hout Em]; constructor; try assumption.
    + exists t, bc3; split; [exact (state_write_applies _ _ _ _ Hf) | split; [exact (content_upd_other _ _ _ _ _ (not_eq_sym Hq) Hv) | intro E; congruence]].
    + apply state_updates_write in Hup as [_ ->]; rewrite Em at 1.
      rewrite write_not_last by (destruct Hpm as (y & Hy & _); cbn [fst] in Hy; rewrite Em, get_not_last in Hy by (rewrite length_state_map; destruct Hf as (r & Hr & _); exact (valid_not_last _ _ _ Hr)); rewrite Hy; discriminate).
      rewrite Ek, map_write_same; unfold state_write; rewrite state_map_comp; reflexivity.
Qed.

Lemma me_drop_ref t0 bc0 m' :
  k = false -> fp_applies (va, d) m (VBorrow t0 bc0) -> all_dead bc0 = true ->
  state_updates (va, d) m (bot_of (TRef (view_of bc0) t0)) m' -> me_at s m' va d q l w true.
Proof.
  intros Ek Hp Had Hu; destruct (me_ref _ _ _ _ _ _ _ _ H) as (t & bc & Hf & Hv & Hk).
  assert (Hpm : fp_applies (va, d) m (kill_node q TMut (VBorrow t bc))).
  { destruct Hf as (r & Hr & Hd); cbn [fst snd] in Hr, Hd; exists (val_map d (kill_node q TMut) r); split; [| exact (val_map_applies _ _ _ _ Hd)].
    cbn [fst]; rewrite (me_eq _ _ _ _ _ _ _ _ H), get_not_last by (rewrite length_state_map; exact (valid_not_last _ _ _ Hr)).
    rewrite Ek; unfold state_map; cbn [fst snd]; rewrite Hr; apply state_set_fun_get; rewrite Hr; discriminate. }
  pose proof (fp_applies_det _ _ _ _ Hp Hpm) as E; cbn [kill_node] in E; injection E as -> ->.
  destruct H as [_ Hab Hout Em]; constructor; try assumption.
  - exists t, bc; split; [exact Hf | split; [exact Hv | intros _; exact Had]].
  - apply state_updates_write in Hu as [_ ->]; rewrite Em at 1.
    rewrite write_not_last by (destruct Hpm as (y & Hy & _); cbn [fst] in Hy; rewrite Em, get_not_last in Hy by (rewrite length_state_map; destruct Hf as (r & Hr & _); exact (valid_not_last _ _ _ Hr)); rewrite Hy; discriminate).
    rewrite Ek; unfold state_write at 1; rewrite state_map_comp, (state_map_at _ _ _ _ Hf), (state_map_at _ _ _ _ Hf); cbn [me_h ty_of].
    rewrite (view_content_upd q bc (BMut l w) (fun _ => BDead TMut) Hv eq_refl); reflexivity.
Qed.

Lemma me_map va1 d1 x :
  fp_applies (va1, d1) m x -> active x ->
  (va1 = Anon n0 /\ d1 = [] /\ x = mref l w) \/
  (va1 = Anon n0 /\ exists e, d1 = PiUnbor VPEpsilon :: e /\ fp_applies (va, d ++ PiUnbor q :: e) s x) \/
  (k = false /\ va1 = va /\ d1 = d /\ exists t bc, fp_applies (va, d) s (VBorrow t bc) /\ x = kill_node q TMut (VBorrow t bc)) \/
  (va1 <> Anon n0 /\ fp_applies (va1, d1) s x /\ fp_disjoint (va1, d1) (va, d ++ [PiUnbor q]) /\
   (fp_disjoint (va1, d1) (va, d) \/ (k = false /\ va1 = va /\ exists q2 e, d1 = d ++ PiUnbor q2 :: e /\ q2 <> q)) /\
   forall w1, state_write (va1, d1) (state_map (va, d) (me_h k q) s) w1 = state_map (va, d) (me_h k q) (state_write (va1, d1) s w1)).
Proof.
  intros Hx Ha; destruct (val_addr_eq_dec va1 (Anon n0)) as [-> | Hne].
  - destruct d1 as [| seg e].
    + left; split; [reflexivity | split; [reflexivity |]].
      destruct Hx as (y & Hg & Hy); cbn [fst snd] in Hg, Hy; rewrite me_get_last in Hg; injection Hg as <-; inversion Hy; reflexivity.
    + assert (Eseg : seg = PiUnbor VPEpsilon).
      { destruct Hx as (y & Hg & Hy); cbn [fst snd] in Hg, Hy; rewrite me_get_last in Hg; injection Hg as <-.
        inversion Hy as [| | | | | | t' bc' q2 l3 a ? ? Hv2 Hd2]; inversion Hv2; congruence. }
      subst seg; right; left; split; [reflexivity | exists e; split; [reflexivity | exact (proj1 (me_in _ _) Hx)]].
  - destruct (me_get_m _ _ _ Hne Hx Ha) as [A | (B1 & B2 & B3 & B4)]; [right; right; left; exact A | right; right; right; repeat split; assumption].
Qed.

Lemma me_fea_s q1 b : k = false -> q1 <> q -> fea_applies (va, (d, q1)) m b -> fea_applies (va, (d, q1)) s b.
Proof.
  intros Ek Hq Hb; destruct (fea_applies_inv _ _ _ Hb) as (t1 & bc1 & Hp & Hv1); unfold fea_path, fea_vp in *; cbn [fst snd] in *.
  destruct (me_ref _ _ _ _ _ _ _ _ H) as (t & bc & Hf & Hv & Hk).
  destruct (me_map _ _ _ Hp ltac:(right; right; eauto)) as [(E & _) | [(E & _) | [(_ & _ & _ & t0 & bc0 & Hf0 & E) | (Hne & _ & Hdis & _)]]].
  - destruct Hf as (r & Hr & _); exfalso; exact (valid_not_last _ _ _ Hr E).
  - destruct Hf as (r & Hr & _); exfalso; exact (valid_not_last _ _ _ Hr E).
  - pose proof (fp_applies_det _ _ _ _ Hf Hf0) as E'; injection E' as <- <-; cbn [kill_node] in E; injection E as -> ->.
    exact (fea_applies_at (va, d) q1 s t bc b Hf (content_upd_back _ _ _ _ _ Hq Hv1)).
  - exfalso; apply Hdis; left; split; [reflexivity | exists [PiUnbor q]; reflexivity].
Qed.

End MoveEntry.

Lemma to_abs_dead t bc : all_dead bc = true -> to_abs (VBorrow t bc) [].
Proof.
  intro Ha; apply ToAbsBorrow; destruct bc as [q [l c | l u | k] | [l0 c0 | l0 u0 | k0] [l1 c1 | l1 u1 | k1]]; simpl in Ha; try discriminate.
  - apply ContentToAbsSingle, EntryToAbsDead.
  - apply (ContentToAbsDouble _ _ [] []), EntryToAbsDead; apply EntryToAbsDead.
Qed.

Lemma me_le s m va d q l w k : me_at s m va d q l w k -> le_sharp s m.
Proof.
  intro H; destruct (me_ref _ _ _ _ _ _ _ _ H) as (t & bc & Hf & Hv & Hk).
  pose proof (fea_applies_at _ _ _ _ _ _ Hf Hv) as Hb; unfold fea_of in Hb; cbn [fst snd] in Hb.
  pose proof (proj2 (state_updates_entry_kill (va, (d, q)) s _ TMut _ Hb eq_refl) eq_refl) as Hu; unfold fea_path, fea_vp in Hu; cbn [fst snd] in Hu.
  assert (L1 : le_sharp s (add_last (mref l w) (state_map (va, d) (kill_node q TMut) s))).
  { eapply rt_trans; [apply rt_step; exact (LeMoveEntry (va, (d, q)) l w s _ (not_abs_path _ _ (me_abs _ _ _ _ _ _ _ _ H)) (me_out _ _ _ _ _ _ _ _ H) Hb Hu) |].
    apply rt_step, LePermAnons, Permutation_cons_append. }
  rewrite (me_eq _ _ _ _ _ _ _ _ H); destruct k; [cbn [me_h] | exact L1].
  eapply rt_trans; [exact L1 |].
  set (o' := state_map (va, d) (kill_node q TMut) s).
  assert (Hk' : fp_applies (va, d) (add_last (mref l w) o') (VBorrow t (content_upd q (fun _ => BDead TMut) bc))).
  { destruct Hf as (r & Hr & Hd); cbn [fst snd] in Hr, Hd; exists (val_map d (kill_node q TMut) r); split; [| exact (val_map_applies _ _ _ _ Hd)].
    cbn [fst]; rewrite get_not_last by (unfold o'; rewrite length_state_map; exact (valid_not_last _ _ _ Hr)).
    unfold o', state_map; cbn [fst snd]; rewrite Hr; apply state_set_fun_get; rewrite Hr; discriminate. }
  set (V := VBot (ty_of (VBorrow t (content_upd q (fun _ => BDead TMut) bc)))).
  set (ob := state_write (va, d) (add_last (mref l w) o') V).
  assert (Hval : state_get_va va o' <> None) by (destruct Hk' as (y & Hy & _); cbn [fst] in Hy; rewrite get_not_last in Hy
    by (unfold o'; rewrite length_state_map; destruct Hf as (r & Hr & _); exact (valid_not_last _ _ _ Hr)); rewrite Hy; discriminate).
  assert (Eob : ob = add_last (mref l w) (state_map (va, d) (fun u => VBot (ty_of u)) s)).
  { unfold ob; rewrite write_not_last by exact Hval; f_equal.
    unfold o', state_write; rewrite state_map_comp, (state_map_at _ _ _ _ Hf), (state_map_at _ _ _ _ Hf); unfold V; cbn [ty_of].
    rewrite (view_content_upd q bc (BMut l w) (fun _ => BDead TMut) Hv eq_refl); reflexivity. }
  eapply rt_trans; [apply rt_step; apply (LeMoveValue (va, d) (add_last (mref l w) o') ob _ Hk') |].
  - apply state_updates_write; split; [eexists; split; [exact Hk' | reflexivity] | reflexivity].
  - intro E; discriminate E.
  - intros [Ha | Hi]; [exact (not_abs_path _ _ (me_abs _ _ _ _ _ _ _ _ H) Ha) | exact (me_out _ _ _ _ _ _ _ _ H Hi)].
  - intros ta tb E; discriminate E.
  - rewrite <- Eob; apply rt_step; destruct ob as [fr an ab]; unfold push_anon; cbn [frames anons abs].
    exact (LeToAbs fr _ an ab [] (to_abs_dead _ _ (Hk eq_refl))).
Qed.


Lemma padded_add_inert x v : inert v -> padded x (add_last v x).
Proof.
  intro Hi; exists (add_last v x); split; [| apply rt_refl].
  exists [v]; split; [split; [reflexivity | split; [constructor; [left; exact Hi | constructor] | split; [reflexivity | exists []; split; [constructor | symmetry; apply app_nil_r]]]] |].
  intros l t [E | []]; subst; exact (False_ind _ (shr_ref_not_inert _ _ Hi)).
Qed.

Lemma dead_mref_inert l w : inert (kill_node VPEpsilon TMut (mref l w)).
Proof. right; eexists; eexists; split; [| reflexivity]; reflexivity. Qed.

Lemma me_step s m va d q l w k m' :
  me_at s m va d q l w k -> env_reorg m m' ->
  exists s', runs s s' /\ ((exists va' d' q' l' w' k', me_at s' m' va' d' q' l' w' k') \/ padded s' m').
Proof.
  intros H Hr.
  destruct (me_ref _ _ _ _ _ _ _ _ H) as (t & bc & Hf0 & Hv0 & Hk0).
  destruct Hr as [l2 v2 [va1 d1] o o' Hnb Hg | o o' [va1 [d1 q1]] l2 u Hnbv Hna Hb Hl Hu
                 | o o1 o2 [va1 [d1 q1]] [va2 d2] l2 v2 t2 Hnbv Hna Hb Hnl Hu Hg | o o' [va1 d1] t2 bc2 Hf Had Hu
                 | a res hd tl an fr He].
  (* ReorgEndShrLoan *)
  - pose proof (give_back_applies _ _ _ _ _ Hg) as Hf.
    assert (Hnb' : ~ state_contains_shr_bor l2 s) by (intro Hc; exact (Hnb (me_shr_bor _ _ _ _ _ _ _ _ H _ Hc))).
    destruct (me_map _ _ _ _ _ _ _ _ H _ _ _ Hf ltac:(left; eauto))
      as [(_ & _ & E) | [(-> & e & -> & Hs) | [(_ & _ & _ & t1 & bc1 & _ & E) | (Hne & Hs & _ & Hcls & Hcomm)]]].
    + discriminate E.
    + inversion Hg as [fp u0 o0 w0 o0' Hn _ Hu |]; subst.
      destruct (me_write_in _ _ _ _ _ _ _ _ H _ _ _ Hu) as (s' & Hs' & H').
      exists s'; split; [| left; do 6 eexists; exact H'].
      apply rt_step; apply (ReorgEndShrLoan l2 v2 (va, d ++ PiUnbor q :: e)); [exact Hnb' |].
      apply GiveBackInPlace; [apply not_abs_path, (me_abs _ _ _ _ _ _ _ _ H) | exact Hs | exact Hs'].
    + discriminate E.
    + destruct (me_give_back_out _ _ _ _ _ _ _ _ H _ _ _ _ _ Hne ltac:(left; eauto) ltac:(intros ? ? E; discriminate E) Hg) as (s' & Hg' & H').
      exists s'; split; [apply rt_step; exact (ReorgEndShrLoan l2 v2 (va1, d1) _ _ Hnb' Hg') | left; do 6 eexists; exact H'].
  (* ReorgEndShrEntry *)
  - pose proof (me_shr_loan _ _ _ _ _ _ _ _ H _ Hl) as Hl'.
    destruct (state_updates_entry_inv _ _ _ _ Hu) as (t1 & bc1 & bc1' & Hp & Hbu & Hup); unfold fea_path, fea_vp in *; cbn [fst snd] in *.
    destruct (fea_applies_inv _ _ _ Hb) as (t3 & bc3 & Hp3 & Hv3); unfold fea_path, fea_vp in *; cbn [fst snd] in *.
    pose proof (fp_applies_det _ _ _ _ Hp Hp3) as E; injection E as <- <-.
    destruct (me_map _ _ _ _ _ _ _ _ H _ _ _ Hp ltac:(right; right; eauto))
      as [(-> & -> & E) | [(-> & e & -> & Hs) | [(Ek & -> & -> & t4 & bc4 & Hf4 & E) | (Hne & Hs & _ & Hcls & Hcomm)]]].
    + unfold mref in E; injection E as -> ->; inversion Hv3.
    + exfalso; apply Hnbv; right; exists VPEpsilon; left; reflexivity.
    + cbn [kill_node] in E; injection E as -> ->.
      assert (Hq : q1 <> q) by (intros ->; destruct (content_upd_same _ _ _ _ Hv3) as (b2 & _ & E); discriminate E).
      destruct (me_entry_ref _ _ _ _ _ _ _ _ H q1 (BShared l2 u) (BDead TShr) _ Ek Hb ltac:(intros ? E; discriminate E) eq_refl Hu) as (s' & Hs' & H').
      exists s'; split; [| left; do 6 eexists; exact H'].
      apply rt_step; exact (ReorgEndShrEntry _ _ (va, (d, q1)) l2 u Hnbv Hna (me_fea_s _ _ _ _ _ _ _ _ H _ _ Ek Hq Hb) Hl' Hs').
    + destruct (me_write_out _ _ _ _ _ _ _ _ H _ _ _ _ _ Hne Hp Hs Hcls Hcomm Hup) as (s' & Hs' & H').
      exists s'; split; [| left; do 6 eexists; exact H'].
      apply rt_step; apply (ReorgEndShrEntry _ _ (va1, (d1, q1)) l2 u Hnbv Hna); [exact (fea_applies_at _ _ _ _ _ _ Hs Hv3) | exact Hl' |].
      exact (state_updates_entry_at _ _ _ _ _ _ _ _ Hs Hbu Hs').
  (* ReorgEndMutEntry *)
  - destruct (entry_give_back_comm _ _ _ _ _ _ _ _ _ _ Hb eq_refl Hna Hu Hg) as (o1' & Hg' & Hu').
    clear Hu Hg o1; rename o1' into o1, Hg' into Hg, Hu' into Hu.
    pose proof (give_back_applies _ _ _ _ _ Hg) as Ho.
    pose proof (mut_entry_loan_disjoint _ _ _ _ _ _ Hb Ho Hnl) as Hd.
    unfold fea_content, fea_path in Hd, Hnbv, Hna; cbn [fst snd] in Hd, Hnbv, Hna.
    destruct (fea_applies_inv _ _ _ Hb) as (tb & bcb & Hp & Hvb); unfold fea_path, fea_vp in Hp, Hvb; cbn [fst snd] in Hp, Hvb.
    assert (Hown : exists s1 w1 o2s, give_back o2s (VMutLoan l2 t2) s v2 s1 /\ me_at s1 o1 va d q l w1 k /\
        ((va2 = Anon (length (anons s)) /\ exists e2, d2 = PiUnbor VPEpsilon :: e2 /\ o2s = (va, d ++ PiUnbor q :: e2)) \/
         (va2 <> Anon (length (anons s)) /\ o2s = (va2, d2) /\ fp_disjoint (va2, d2) (va, d ++ [PiUnbor q])))).
    { destruct (me_map _ _ _ _ _ _ _ _ H _ _ _ Ho ltac:(right; left; eauto))
        as [(_ & _ & E) | [(-> & e2 & -> & Hs) | [(_ & _ & _ & t4 & bc4 & _ & E) | (Hne & Hs & Hdis & Hcls & Hcomm)]]];
        [discriminate E | | discriminate E |].
      - inversion Hg as [fp u0 o0 w0 o0' Hn _ Hu1 |]; subst.
        destruct (me_write_in _ _ _ _ _ _ _ _ H _ _ _ Hu1) as (s1 & Hs1 & H1).
        exists s1, (val_set e2 w v2), (va, d ++ PiUnbor q :: e2).
        split; [apply GiveBackInPlace; [apply not_abs_path, (me_abs _ _ _ _ _ _ _ _ H) | exact Hs | exact Hs1] |].
        split; [exact H1 | left; split; [reflexivity | exists e2; split; reflexivity]].
      - destruct (me_give_back_out _ _ _ _ _ _ _ _ H _ _ _ _ _ Hne ltac:(right; left; eauto) ltac:(intros ? ? E; discriminate E) Hg) as (s1 & Hg1 & H1).
        exists s1, w, (va2, d2); split; [exact Hg1 | split; [exact H1 | right; split; [exact Hne | split; [reflexivity | exact Hdis]]]]. }
    destruct Hown as (s1 & w1 & o2s & Hg1 & H1 & Hcase).
    pose proof (give_back_len _ _ _ _ _ Hg1) as Elen.
    pose proof (give_back_entry (va1, (d1, q1)) (va2, d2) o v2 o1 (BMut l2 v2) l2 t2 Hg Hd Hna Hb) as Hb1.
    destruct (me_map _ _ _ _ _ _ _ _ H _ _ _ Hp ltac:(right; right; eauto))
      as [(-> & -> & E) | [(-> & e & -> & _) | [(Ek & -> & -> & t4 & bc4 & Hf4 & E) | (Hne & Hs & Hdisf & Hcls & Hcomm)]]].
    + unfold mref in E; injection E as -> ->; inversion Hvb; subst.
      destruct Hcase as [(-> & e2 & -> & _) | (_ & -> & Hdis2)].
      { exfalso; apply Hd; left; split; [reflexivity | exists e2; reflexivity]. }
      assert (HbF : fea_applies (Anon (length (anons s)), ([], VPEpsilon)) o1 (BMut l2 w1)).
      { exists (mref l2 w1); split; [cbn [fst]; rewrite (me_eq _ _ _ _ _ _ _ _ H1), <- Elen, <- (length_state_map (va, d) s1 (me_h k q)); apply get_last |].
        exists (ty_of w1), (SingleBorrow VPEpsilon (BMut l2 w1)); split; [constructor | constructor]. }
      apply (state_updates_entry_kill _ _ _ _ _ HbF eq_refl) in Hu; unfold fea_path, fea_vp in Hu; cbn [fst snd] in Hu; subst o2.
      rewrite (me_eq _ _ _ _ _ _ _ _ H1), <- Elen, <- (length_state_map (va, d) s1 (me_h k q)), map_last.
      destruct (me_ref _ _ _ _ _ _ _ _ H1) as (t5 & bc5 & Hf5 & Hv5 & Hk5).
      pose proof (fea_applies_at _ _ _ _ _ _ Hf5 Hv5) as Hb5; unfold fea_of in Hb5; cbn [fst snd] in Hb5.
      pose proof (proj2 (state_updates_entry_kill (va, (d, q)) s1 _ TMut _ Hb5 eq_refl) eq_refl) as Hs2; unfold fea_path, fea_vp in Hs2; cbn [fst snd] in Hs2.
      assert (Step1 : env_reorg s (state_map (va, d) (kill_node q TMut) s1)).
      { apply (reorg_end_mut_entry_gb s s1 _ (va, (d, q)) (va2, d2) l2 v2 t2); unfold fea_path, fea_content; cbn [fst snd];
          [exact (me_out _ _ _ _ _ _ _ _ H) | apply not_abs_path, (me_abs _ _ _ _ _ _ _ _ H) | exact (fea_applies_at _ _ _ _ _ _ Hf0 Hv0)
          | exact Hnl | exact Hg1 | exact Hs2]. }
      destruct k.
      * pose proof (state_map_applies _ _ _ (kill_node q TMut) Hf5) as Hf5k; cbn [kill_node] in Hf5k.
        set (s3 := state_write (va, d) (state_map (va, d) (kill_node q TMut) s1) (bot_of (TRef (view_of (content_upd q (fun _ => BDead TMut) bc5)) t5))).
        exists s3; split.
        -- eapply rt_trans; [apply rt_step; exact Step1 |]; apply rt_step.
           apply (ReorgDropDead _ _ (va, d) t5 _ Hf5k (Hk5 eq_refl)); apply state_updates_write; split; [eexists; split; [exact Hf5k | reflexivity] | reflexivity].
        -- right; replace (state_map (va, d) (me_h true q) s1) with s3; [apply padded_add_inert, dead_mref_inert |].
           unfold s3, state_write; rewrite state_map_comp; cbn [me_h]; rewrite !(state_map_at _ _ _ _ Hf5); cbn [ty_of].
           rewrite (view_content_upd q bc5 (BMut l2 w1) (fun _ => BDead TMut) Hv5 eq_refl); reflexivity.
      * exists (state_map (va, d) (kill_node q TMut) s1); split; [apply rt_step; exact Step1 | right; apply padded_add_inert, dead_mref_inert].
    + exfalso; apply Hnbv; right; exists VPEpsilon; left; reflexivity.
    + cbn [kill_node] in E; injection E as -> ->.
      assert (Hq : q1 <> q) by (intros ->; destruct (content_upd_same _ _ _ _ Hvb) as (b2 & _ & E); discriminate E).
      destruct (me_entry_ref _ _ _ _ _ _ _ _ H1 q1 (BMut l2 v2) (BDead TMut) _ Ek Hb1 ltac:(intros ? E; discriminate E) eq_refl Hu) as (s2 & Hs2 & H2).
      exists s2; split; [apply rt_step | left; do 6 eexists; exact H2].
      apply (reorg_end_mut_entry_gb s s1 s2 (va, (d, q1)) o2s l2 v2 t2); unfold fea_path, fea_content; cbn [fst snd];
        [exact Hnbv | exact Hna | exact (me_fea_s _ _ _ _ _ _ _ _ H _ _ Ek Hq Hb) | exact Hnl | exact Hg1 | exact Hs2].
    + destruct (fea_applies_inv _ _ _ Hb1) as (tb1 & bcb1 & Hp1 & Hvb1); unfold fea_path, fea_vp in Hp1, Hvb1; cbn [fst snd] in Hp1, Hvb1.
      assert (Hne1 : va1 <> Anon (length (anons s1))) by (rewrite Elen; exact Hne).
      destruct (me_get_m _ _ _ _ _ _ _ _ H1 _ _ _ Hne1 Hp1 ltac:(right; right; eauto)) as [(_ & -> & -> & _) | (Hs1p & _ & Hcls1 & Hcomm1)].
      { exfalso; apply Hdisf; left; split; [reflexivity | exists [PiUnbor q]; reflexivity]. }
      destruct (state_updates_entry_inv _ _ _ _ Hu) as (t6 & bc6 & bc6' & Hp6 & Hbu6 & Hup6); unfold fea_path, fea_vp in *; cbn [fst snd] in *.
      pose proof (fp_applies_det _ _ _ _ Hp6 Hp1) as E6; injection E6 as -> ->.
      destruct (me_write_out _ _ _ _ _ _ _ _ H1 _ _ _ _ _ Hne1 Hp6 Hs1p Hcls1 Hcomm1 Hup6) as (s2 & Hs2 & H2).
      exists s2; split; [apply rt_step | left; do 6 eexists; exact H2].
      apply (reorg_end_mut_entry_gb s s1 s2 (va1, (d1, q1)) o2s l2 v2 t2); unfold fea_path, fea_content; cbn [fst snd];
        [exact Hnbv | exact Hna | exact (fea_applies_at _ _ _ _ _ _ Hs Hvb) | exact Hnl | exact Hg1
        | exact (state_updates_entry_at _ _ _ _ _ _ _ _ Hs1p Hbu6 Hs2)].
  (* ReorgDropDead *)
  - destruct (me_map _ _ _ _ _ _ _ _ H _ _ _ Hf ltac:(right; right; eauto))
      as [(_ & _ & E) | [(-> & e & -> & Hs) | [(Ek & -> & -> & t4 & bc4 & Hf4 & E) | (Hne & Hs & _ & Hcls & Hcomm)]]].
    + unfold mref in E; injection E as -> ->; discriminate Had.
    + destruct (me_write_in _ _ _ _ _ _ _ _ H _ _ _ Hu) as (s' & Hs' & H').
      exists s'; split; [apply rt_step; exact (ReorgDropDead _ _ (va, d ++ PiUnbor q :: e) t2 bc2 Hs Had Hs') | left; do 6 eexists; exact H'].
    + exists s; split; [apply rt_refl | left; do 6 eexists; exact (me_drop_ref _ _ _ _ _ _ _ _ H _ _ _ Ek Hf Had Hu)].
    + destruct (me_write_out _ _ _ _ _ _ _ _ H _ _ _ _ _ Hne Hf Hs Hcls Hcomm Hu) as (s' & Hs' & H').
      exists s'; split; [apply rt_step; exact (ReorgDropDead _ _ (va1, d1) t2 bc2 Hs Had Hs') | left; do 6 eexists; exact H'].
  (* ReorgEndAbstraction *)
  - set (o := {| frames := fr; abs := hd ++ [a] ++ tl; anons := an |}) in *.
    assert (Ha : nth_error (abs o) (length hd) = Some a) by apply nth_error_length.
    replace {| frames := fr; abs := hd ++ tl; anons := res ++ an |} with (end_st (length hd) res o)
      by (unfold end_st, o; simpl; rewrite remove_nth_mid; reflexivity).
    rewrite (me_abs_eq _ _ _ _ _ _ _ _ H) in Ha.
    exists (end_st (length hd) res s); split; [apply rt_step; exact (end_abs_at _ _ _ _ Ha He) |].
    left; exists (shift_va (length res) va), d, q, l, w, k.
    destruct H as [_ Hab Hout Em]; constructor; try assumption.
    + exists t, bc; split; [exact (fp_end_st _ _ _ _ _ _ Hab Hf0) | split; assumption].
    + intros r i E; destruct va as [? ? | ? | r' i']; simpl in E; [discriminate | discriminate | exact (Hab r' i' eq_refl)].
    + rewrite Em, end_st_add_last, map_end_st by exact Hab; reflexivity.
Qed.

Lemma move_entry_answers fea l v o o' :
  ~ fp_inside_region_abs (fea_path fea) -> ~ fp_inside_borrowed_val (fea_path fea) ->
  fea_applies fea o (BMut l v) -> state_updates_entry fea o (BDead TMut) o' ->
  answers o (push_anon (VBorrow (ty_of v) (SingleBorrow VPEpsilon (BMut l v))) o').
Proof.
  intros Hna Hnb Hb Hu; destruct fea as [va [d q]]; unfold fea_path in *; cbn [fst snd] in *.
  apply (state_updates_entry_kill _ _ _ _ _ Hb eq_refl) in Hu; unfold fea_path, fea_vp in Hu; cbn [fst snd entry_mode] in Hu; subst o'.
  assert (H : me_at o (add_last (mref l v) (state_map (va, d) (kill_node q TMut) o)) va d q l v false).
  { destruct (fea_applies_inv _ _ _ Hb) as (t & bc & Hp & Hv); unfold fea_path, fea_vp in *; cbn [fst snd] in *.
    constructor; [exists t, bc; split; [exact Hp | split; [exact Hv | intro E; discriminate E]]
                 | intros r i E; apply Hna; exists r, i; exact E | exact Hnb | reflexivity]. }
  apply (answers_trans _ (add_last (mref l v) (state_map (va, d) (kill_node q TMut) o))).
  - apply (rule_answers (fun s m => exists va d q l w k, me_at s m va d q l w k)); [intros s m (? & ? & ? & ? & ? & ? & Hm); exact (me_le _ _ _ _ _ _ _ _ Hm) | | do 6 eexists; exact H].
    intros s m m' (va0 & d0 & q0 & l0 & w0 & k0 & Hm) Hr.
    destruct (me_step _ _ _ _ _ _ _ _ _ Hm Hr) as (s' & Rs & [Hm' | Hp]); exists s'; split; try exact Rs.
    + left; exists m'; split; [exact Hm' | apply rt_refl].
    + right; intro out; exact (padded_runs _ _ _ Hp).
  - intro out; apply padded_runs; eexists; split; [apply pad_refl |].
    destruct (state_map (va, d) (kill_node q TMut) o) as [fr an ab]; apply reorder_anons, Permutation_sym, Permutation_cons_append.
Qed.
