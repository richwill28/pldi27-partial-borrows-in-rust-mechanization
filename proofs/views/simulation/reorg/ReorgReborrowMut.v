(*! [LeReborrowMutBorrow] answers every reorganisation run.  The right side
    is a state [p] with the reborrow [rbx l0 l1 T] as its last anonymous
    value; the left is [p] with its entry of label [l1] collapsed onto [l0]
    ([cs]).  A right step outside the reborrow is the same left step.  When
    the entry [l1] ends, its content goes back into the reborrow, and what
    remains is [LeMoveEntry]'s refinement. *)

From Stdlib Require Import List Arith Lia Relations.Relation_Operators Permutation.
Require Import Mechanization.semantics.views.combined.PlusSemantics.
Require Import Mechanization.semantics.common.data.Base Mechanization.proofs.common.lib Mechanization.proofs.common.operations.CommonOperations.
Require Import Mechanization.proofs.views.spec.StateWF.
Require Import Mechanization.proofs.views.combined.PlusSemantics.
Require Import Mechanization.proofs.views.symbolic.operations.ValueOperations.
Require Import Mechanization.proofs.views.invariants.StateWFPreservation.
Require Import Mechanization.proofs.views.invariants.Endpoints.
Require Import Mechanization.proofs.views.invariants.LabelsTyped.
Require Import Mechanization.proofs.views.invariants.EntryLoans.
Require Import Mechanization.proofs.views.simulation.reorg.ReorgReorder.
Require Import Mechanization.proofs.views.simulation.reorg.ReorgMove.
Require Import Mechanization.proofs.views.simulation.reorg.ReorgMoveEntry.
Require Import Mechanization.proofs.views.simulation.reorg.ReorgCollapse.
Import ListNotations.

(** * A last anonymous value the step leaves alone *)

Section AddLast.

Variables (X : val) (p : state).

Lemma al_fp_inv fp x : fp_applies fp (add_last X p) x ->
  (fst fp = Anon (length (anons p)) /\ dp_applies (snd fp) X x) \/ (fst fp <> Anon (length (anons p)) /\ fp_applies fp p x).
Proof.
  intros (y & Hg & Hd); destruct (val_addr_eq_dec (fst fp) (Anon (length (anons p)))) as [E | Hne].
  - left; split; [exact E |]; rewrite E, get_last in Hg; injection Hg as <-; exact Hd.
  - right; split; [exact Hne |]; exists y; split; [rewrite <- (get_not_last X p _ Hne); exact Hg | exact Hd].
Qed.

Lemma al_fp fp x : fp_applies fp p x -> fp_applies fp (add_last X p) x.
Proof. intros (y & Hg & Hd); exists y; split; [rewrite (get_not_last X p _ (valid_not_last _ _ _ Hg)); exact Hg | exact Hd]. Qed.

Lemma al_updates fp w m' : fst fp <> Anon (length (anons p)) -> state_updates fp (add_last X p) w m' ->
  exists p', state_updates fp p w p' /\ m' = add_last X p'.
Proof.
  intros Hne Hu; apply state_updates_write in Hu as [(u & Hu & Ht) ->].
  destruct (al_fp_inv _ _ Hu) as [[E _] | [_ Hu']]; [contradiction |].
  exists (state_write fp p w); split; [apply state_updates_write; split; [exists u; split; assumption | reflexivity] |].
  destruct fp as [va d]; apply write_not_last; destruct Hu' as (y & Hg & _); cbn [fst] in Hg; rewrite Hg; discriminate.
Qed.

Lemma al_give_back fp x w m' : fst fp <> Anon (length (anons p)) -> give_back fp x (add_last X p) w m' ->
  exists p', give_back fp x p w p' /\ m' = add_last X p'.
Proof.
  intros Hne Hg; destruct fp as [va d]; destruct va as [n y | n | r i].
  1, 2: inversion Hg as [fp u o w0 o' Hn Hx Hu |]; subst; destruct (al_updates _ _ _ Hne Hu) as (p' & Hp & ->);
        destruct (al_fp_inv _ _ Hx) as [[E _] | [_ Hx']]; [exfalso; exact (Hne E) |];
        exists p'; split; [apply GiveBackInPlace; assumption | reflexivity].
  assert (E : d = []) by (inversion Hg as [fp u o w0 o' Hn _ Hu |]; subst; [exfalso; apply Hn; exists r, i; reflexivity | reflexivity]); subst d.
  destruct (give_back_abs_inv _ _ _ _ _ _ Hg) as (A & HA & He & -> & Hnl).
  exists (gb_st r i A p); split; [exact (give_back_at p r i A x w HA He Hnl) | apply gb_st_add_last].
Qed.

Lemma al_updates_entry fea b m' : fst fea <> Anon (length (anons p)) -> state_updates_entry fea (add_last X p) b m' ->
  exists p', state_updates_entry fea p b p' /\ m' = add_last X p'.
Proof.
  intros Hne Hu; destruct fea as [va [d q]].
  destruct (state_updates_entry_inv _ _ _ _ Hu) as (t & bc & bc' & Hp & Hb & Hup); unfold fea_path, fea_vp in *; cbn [fst snd] in *.
  destruct (al_fp_inv _ _ Hp) as [[E _] | [_ Hp']]; [contradiction |].
  destruct (al_updates (va, d) _ _ Hne Hup) as (p' & Hu' & ->).
  exists p'; split; [exact (state_updates_entry_at (va, d) q _ _ _ _ _ _ Hp' Hb Hu') | reflexivity].
Qed.

Lemma al_fea_inv fea b : fea_applies fea (add_last X p) b ->
  (fst fea = Anon (length (anons p)) /\ exists t bc, dp_applies (fst (snd fea)) X (VBorrow t bc) /\ vp_applies (snd (snd fea)) bc b) \/
  (fst fea <> Anon (length (anons p)) /\ fea_applies fea p b).
Proof.
  intro Hb; destruct fea as [va [d q]]; destruct (fea_applies_inv _ _ _ Hb) as (t & bc & Hp & Hv); unfold fea_path, fea_vp in *; cbn [fst snd] in *.
  destruct (al_fp_inv _ _ Hp) as [[E Hd] | [Hne Hp']].
  - left; split; [exact E | exists t, bc; split; assumption].
  - right; split; [exact Hne | exact (fea_applies_at (va, d) q _ _ _ _ Hp' Hv)].
Qed.

Lemma al_fea fea b : fea_applies fea p b -> fea_applies fea (add_last X p) b.
Proof.
  intro Hb; destruct fea as [va [d q]]; destruct (fea_applies_inv _ _ _ Hb) as (t & bc & Hp & Hv).
  exact (fea_applies_at (va, d) q _ _ _ _ (al_fp _ _ Hp) Hv).
Qed.

Lemma al_shr_bor l : state_contains_shr_bor l p -> state_contains_shr_bor l (add_last X p).
Proof. intro H; inversion H as [? ? fp v Hf Hs]; subst; exact (SCSB _ _ _ _ (al_fp _ _ Hf) Hs). Qed.

Lemma al_shr_loan_inv l : state_contains_shr_loan l (add_last X p) ->
  state_contains_shr_loan l p \/ exists d u, dp_applies d X (VShrLoan l u).
Proof.
  intro H; inversion H as [? ? fp v Hf Hs]; subst; destruct (al_fp_inv _ _ Hf) as [[_ Hd] | [_ Hf']].
  - right; inversion Hs; subst; eexists _, _; exact Hd.
  - left; exact (SCSL _ _ _ _ Hf' Hs).
Qed.

Lemma al_eps : Permutation (state_eps (add_last X p)) (state_eps p ++ val_eps X).
Proof.
  destruct p as [fr an ab]; unfold add_last; cbn [frames anons abs]; rewrite !state_eps_parts, flat_map_app; cbn [flat_map].
  rewrite app_nil_r; perm_solve.
Qed.

End AddLast.

(** * Facts about entries *)

Lemma fea_entry_eps fea o l w : fea_applies fea o (BMut l w) -> In (EEntry TMut l) (state_eps o).
Proof. intro Hb; destruct (fea_applies_inv _ _ _ Hb) as (t & bc & Hp & Hv); exact (at_state_eps _ _ _ (EEntry TMut l) Hp (HasMutEntry _ _ _ _ _ Hv)). Qed.

Lemma fea_content_eps fea o l w e : fea_applies fea o (BMut l w) -> In e (val_eps w) -> In e (state_eps o).
Proof.
  intros Hb Hi; destruct (fea_applies_inv _ _ _ Hb) as (t & bc & Hp & Hv).
  exact (fp_eps _ _ _ _ (fp_applies_app _ [PiUnbor (fea_vp fea)] _ _ _ Hp (DPUnbor _ _ _ _ _ _ _ Hv (DPNil w))) Hi).
Qed.

Lemma relabel_same fp q o l b : fea_applies (fea_of fp q) o b -> set_label l b = b -> state_map fp (relabel_node q l) o = o.
Proof.
  intros Hb El; destruct (fea_applies_inv _ _ _ Hb) as (t & bc & Hp & Hv); rewrite fea_path_of in Hp; rewrite fea_vp_of in Hv.
  rewrite (state_map_at _ _ _ _ Hp); cbn [relabel_node].
  rewrite (content_upd_ext_at q bc b (set_label l) (fun b => b) Hv El).
  replace (content_upd q (fun b => b) bc) with bc by (destruct bc; simpl; [destruct (vp_eqb q v) | destruct q]; reflexivity).
  exact (state_write_self _ _ _ Hp).
Qed.

Lemma relabel_node_twice q l l' : forall x, relabel_node q l (relabel_node q l' x) = relabel_node q l x.
Proof.
  intros []; try reflexivity; cbn [relabel_node]; rewrite content_upd_comp; f_equal; apply content_upd_ext; intros []; reflexivity.
Qed.

Lemma cnt_mut_le es l : NoDup (mut_labs es) -> cnt (EEntry TMut l) es <= 1.
Proof.
  induction es as [| e es IH]; intro H; [simpl; lia |].
  rewrite cnt_cons; unfold mut_labs in H; simpl in H.
  destruct e as [k m | [|] m]; simpl in H.
  - unfold cnt at 1; cbn [count_occ]; destruct (ep_eq_dec (ELoan k m) (EEntry TMut l)); [discriminate | exact (IH H)].
  - inversion H as [| ? ? Hn Hd]; subst.
    unfold cnt at 1; cbn [count_occ]; destruct (ep_eq_dec (EEntry TMut m) (EEntry TMut l)) as [E | _]; [| exact (IH Hd)].
    injection E as ->; assert (cnt (EEntry TMut l) es = 0); [| lia].
    apply count_occ_not_In; intro Hi; apply Hn; apply in_flat_map; exists (EEntry TMut l); split; [exact Hi | left; reflexivity].
  - unfold cnt at 1; cbn [count_occ]; destruct (ep_eq_dec (EEntry TShr m) (EEntry TMut l)); [discriminate | exact (IH H)].
Qed.

(** * The relation *)

Definition rbx (l0 l1 : loc) (T : ty) : val := VBorrow T (SingleBorrow VPEpsilon (BMut l0 (VMutLoan l1 T))).

Lemma rbx_dp l0 l1 T d x : dp_applies d (rbx l0 l1 T) x -> (d = [] /\ x = rbx l0 l1 T) \/ (d = [PiUnbor VPEpsilon] /\ x = VMutLoan l1 T).
Proof.
  intro H; inversion H as [| | | | | | t bc q l v0 v dp He Hd]; subst; [left; split; reflexivity |].
  inversion He; subst; inversion Hd; subst; right; split; reflexivity.
Qed.

Record rb_facts (l0 l1 : loc) (es : list endpoint) : Prop := {
  rf_loan : forall k, ~ In (ELoan k l1) es;
  rf_shr : ~ In (EEntry TShr l1) es;
  rf_l0 : ~ In (EEntry TMut l0) es;
  rf_muts : NoDup (mut_labs es);
}.

Lemma rb_facts_wf l0 l1 T p : state_wf (add_last (rbx l0 l1 T) p) -> rb_facts l0 l1 (state_eps p).
Proof.
  intro Hw; pose proof (own_perm _ _ (al_eps _ _) (own_of_wf _ Hw)) as [Hl Hk Hm].
  change (val_eps (rbx l0 l1 T)) with [EEntry TMut l0; ELoan TMut l1] in Hl, Hk, Hm.
  unfold loan_labs, mut_labs in Hl, Hm; rewrite flat_map_app in Hl, Hm; simpl in Hl, Hm.
  constructor.
  - intros k Hi; apply (NoDup_remove_2 _ [] _ Hl); rewrite app_nil_r; apply in_flat_map; exists (ELoan k l1); split; [exact Hi | left; reflexivity].
  - intro Hi; assert (E := Hk _ (ELoan TMut l1) ltac:(apply in_or_app; left; exact Hi) ltac:(apply in_or_app; right; right; left; reflexivity) eq_refl).
    discriminate E.
  - intro Hi; apply (NoDup_remove_2 _ [] _ Hm); rewrite app_nil_r; apply in_flat_map; exists (EEntry TMut l0); split; [exact Hi | left; reflexivity].
  - exact (NoDup_app_remove_r _ _ Hm).
Qed.

Definition rb_rel (s m : state) : Prop :=
  exists p l0 l1 T, m = add_last (rbx l0 l1 T) p /\ s = cs TMut l1 l0 p /\ state_wf m /\ In (EEntry TMut l1) (state_eps p).

Lemma cl_same a b : cl a b a = b.
Proof. unfold cl; rewrite Nat.eqb_refl; reflexivity. Qed.

Lemma cl_other a b l : l <> a -> cl a b l = l.
Proof. intro H; unfold cl; destruct (Nat.eqb_spec l a); [contradiction | reflexivity]. Qed.

(** The entry [l1] of [p] collapsed onto [l0] is [p] with that entry
    relabelled to [l0]. *)
Lemma rb_collapse p l0 l1 fp q w :
  rb_facts l0 l1 (state_eps p) -> fea_applies (fea_of fp q) p (BMut l1 w) ->
  cs TMut l1 l0 p = state_map fp (relabel_node q l0) p /\ cv TMut l1 l0 w = w /\
  ~ In (EEntry TMut l1) (state_eps (state_map fp (relabel_node q l0) p)).
Proof.
  intros F Hb; set (p0 := state_map fp (relabel_node q l0) p).
  assert (Hne : l0 <> l1) by (intros ->; exact (rf_l0 _ _ _ F (fea_entry_eps _ _ _ _ Hb))).
  assert (H0 : state_updates_entry (fea_of fp q) p (BMut l0 w) p0).
  { apply (state_updates_entry_label _ _ (BMut l1 w) l0 _ Hb); rewrite fea_path_of, fea_vp_of; reflexivity. }
  pose proof (state_updates_entry_eps_at _ _ _ _ _ H0 Hb) as HP.
  pose proof (cnt_mut_le _ l1 (rf_muts _ _ _ F)) as C.
  pose proof (proj1 (perm_cnt _ _) HP (EEntry TMut l1)) as C'.
  cbn [entry_eps] in C'; rewrite !cnt_app, !(cnt_cons _ _ (val_eps w)) in C'.
  rewrite cnt_same, (cnt_other (EEntry TMut l1) (EEntry TMut l0)) in C' by congruence.
  assert (N0 : ~ In (EEntry TMut l1) (state_eps p0)) by (intro Hi; apply (count_occ_In ep_eq_dec) in Hi; unfold cnt in *; lia).
  assert (Hb0 : fea_applies (fea_of fp q) p0 (BMut l0 w)).
  { destruct (fea_applies_inv _ _ _ Hb) as (t & bc & Hp & Hv); rewrite fea_path_of in Hp; rewrite fea_vp_of in Hv.
    apply (fea_applies_at fp q _ t (content_upd q (set_label l0) bc)); [exact (state_map_applies _ _ _ _ Hp) | exact (content_upd_applies _ _ _ _ Hv)]. }
  assert (Ew : cv TMut l1 l0 w = w) by (apply cv_id; intro Hi; exact (N0 (fea_content_eps _ _ _ _ _ Hb0 Hi))).
  split; [| split; [exact Ew | exact N0]].
  pose proof (cs_updates_entry TMut l1 l0 _ _ _ _ H0) as Hc; cbn [ce clk] in Hc; rewrite cl_other, Ew, (cs_id _ _ _ _ N0) in Hc by exact Hne.
  pose proof (cs_fea TMut l1 l0 _ _ _ Hb) as Hc'; cbn [ce clk] in Hc'; rewrite cl_same, Ew in Hc'.
  apply (state_updates_entry_label _ _ (BMut l0 w) l0 _ Hc') in Hc; rewrite fea_path_of, fea_vp_of, (relabel_same _ _ _ _ _ Hc' eq_refl) in Hc.
  exact (eq_sym Hc).
Qed.

Lemma rb_le s m : rb_rel s m -> le_sharp s m.
Proof.
  intros (p & l0 & l1 & T & -> & -> & Hw & Hin); pose proof (rb_facts_wf _ _ _ _ Hw) as F.
  destruct (state_eps_at _ _ Hin) as ([va d] & sv & Hf & Ha); inversion Ha as [? t bc q w Hv]; subst.
  pose proof (fea_applies_at (va, d) q _ _ _ _ Hf Hv) as Hb.
  destruct (rb_collapse _ _ _ _ _ _ F Hb) as (Ec & Ew & N0); rewrite Ec.
  set (p0 := state_map (va, d) (relabel_node q l0) p) in *.
  assert (Hb0 : fea_applies (fea_of (va, d) q) p0 (BMut l0 w)).
  { apply (fea_applies_at (va, d) q _ t (content_upd q (set_label l0) bc)); [exact (state_map_applies _ _ _ _ Hf) | exact (content_upd_applies _ _ _ _ Hv)]. }
  assert (Hup : state_updates_entry (fea_of (va, d) q) p0 (BMut l1 w) p).
  { apply (state_updates_entry_label _ _ (BMut l0 w) l1 _ Hb0); unfold p0; cbn [fea_path fea_vp fea_of fst snd].
    rewrite state_map_comp, (state_map_ext _ _ (relabel_node q l1) _ (relabel_node_twice q l1 l0)), (relabel_same _ _ _ _ _ Hb eq_refl); reflexivity. }
  assert (HT : T = ty_of w).
  { destruct (wf_labels_typed _ Hw) as [G HG].
    assert (HX : In (rbx l0 l1 T) (state_vals (add_last (rbx l0 l1 T) p)))
      by (apply in_state_vals_anon; unfold add_last; cbn [anons]; apply in_or_app; right; left; reflexivity).
    pose proof (HG _ HX) as Hx; cbn in Hx.
    destruct (fea_typed G _ _ _ (al_fea _ _ _ _ Hb) HG) as [E _]; destruct Hx as [_ Hx]; congruence. }
  assert (Hfr : ~ state_contains_loc l1 p0).
  { intro Hc; apply scl_eps, in_map_iff in Hc as (e & El & He).
    assert (He' : In e (state_eps p)).
    { pose proof (Permutation_in _ (Permutation_sym (state_updates_entry_eps_at _ _ _ _ _ Hup Hb0)) (in_or_app _ _ _ (or_introl He))) as Hi.
      apply in_app_or in Hi as [Hi | Hi]; [exact Hi |]; cbn [entry_eps] in Hi; destruct Hi as [<- | Hi].
      - exfalso; cbn [ep_label] in El; subst l0; exact (rf_l0 _ _ _ F Hin).
      - exact (fea_content_eps _ _ _ _ _ Hb Hi). }
    destruct e as [k l | [|] l]; cbn [ep_label] in El; subst l.
    - exact (rf_loan _ _ _ F k He').
    - exact (N0 He).
    - exact (rf_shr _ _ _ F He'). }
  subst T; eapply rt_trans; [apply rt_step; exact (LeReborrowMutBorrow l0 l1 _ w p0 p Hfr Hb0 Hup) |].
  apply rt_step, LePermAnons, Permutation_cons_append.
Qed.

Lemma rb_lift p p' l0 l1 T m' :
  state_wf (add_last (rbx l0 l1 T) p) -> In (EEntry TMut l1) (state_eps p) ->
  env_reorg (add_last (rbx l0 l1 T) p) m' -> env_reorg p p' -> m' = add_last (rbx l0 l1 T) p' ->
  exists s', runs (cs TMut l1 l0 p) s' /\ ((exists m'', rb_rel s' m'' /\ padded_star m'' m') \/ answers s' m').
Proof.
  intros Hw Hin Hm Hp ->; pose proof (rb_facts_wf _ _ _ _ Hw) as F.
  exists (cs TMut l1 l0 p'); split; [apply rt_step; exact (cs_step _ _ _ _ Hp (rf_loan _ _ _ F TMut)) |].
  left; exists (add_last (rbx l0 l1 T) p'); split; [| apply rt_refl].
  exists p', l0, l1, T; split; [reflexivity | split; [reflexivity | split; [exact (env_reorg_state_wf _ _ Hm Hw) |]]].
  destruct (reorg_eps_cases _ _ Hp) as (D & HP & HD).
  apply (Permutation_in _ (Permutation_sym HP)) in Hin; apply in_app_or in Hin as [Hin | Hin]; [exact Hin |].
  exfalso; destruct HD as [-> | [(l & -> & _) | [(l & ->) | (l & ->)]]]; simpl in Hin; try (intuition discriminate).
  destruct Hin as [E | [E | []]]; [discriminate E | injection E as <-].
  apply (rf_loan _ _ _ F TMut); apply (Permutation_in _ HP); apply in_or_app; right; left; reflexivity.
Qed.

Lemma rb_step s m m' : rb_rel s m -> env_reorg m m' ->
  exists s', runs s s' /\ ((exists m'', rb_rel s' m'' /\ padded_star m'' m') \/ answers s' m').
Proof.
  intros (p & l0 & l1 & T & -> & -> & Hw & Hin) Hm; pose proof (rb_facts_wf _ _ _ _ Hw) as F.
  pose proof Hm as Hm0; remember (add_last (rbx l0 l1 T) p) as m eqn:Em.
  destruct Hm as [l w pi o o' Hnb Hg | o o' fea l u Hnbv Hna Hb Hl Hu
                 | o o1 o2 fea owner l w t' Hnbv Hna Hb Hnl Hu Hg | o o' pi t bc Hf Had Hu
                 | x res hd tl an fr He].
  (* ReorgEndShrLoan *)
  - subst o; destruct (al_fp_inv _ _ _ _ (give_back_applies _ _ _ _ _ Hg)) as [[_ Hd] | [Hne Hf']].
    + destruct (rbx_dp _ _ _ _ _ Hd) as [[_ E] | [_ E]]; discriminate E.
    + destruct (al_give_back _ _ _ _ _ _ Hne Hg) as (p' & Hg' & ->).
      apply (rb_lift p p' l0 l1 T _ Hw Hin Hm0); [| reflexivity].
      exact (ReorgEndShrLoan l w pi p p' (fun Hc => Hnb (al_shr_bor _ _ _ Hc)) Hg').
  (* ReorgEndShrEntry *)
  - subst o; destruct (al_fea_inv _ _ _ _ Hb) as [[_ (t & bc & Hd & Hv)] | [Hne Hb']].
    + destruct (rbx_dp _ _ _ _ _ Hd) as [[_ E] | [_ E]]; [| discriminate E].
      unfold rbx in E; injection E as -> ->; inversion Hv.
    + destruct (al_updates_entry _ _ _ _ _ Hne Hu) as (p' & Hu' & ->).
      destruct (al_shr_loan_inv _ _ _ Hl) as [Hl' | (d & u0 & Hd)]; [| destruct (rbx_dp _ _ _ _ _ Hd) as [[_ E] | [_ E]]; discriminate E].
      apply (rb_lift p p' l0 l1 T _ Hw Hin Hm0); [exact (ReorgEndShrEntry _ _ fea l u Hnbv Hna Hb' Hl' Hu') | reflexivity].
  (* ReorgEndMutEntry *)
  - subst o; destruct (al_fea_inv _ _ _ _ Hb) as [[_ (t & bc & Hd0 & Hv)] | [Hne Hb']].
    + destruct (rbx_dp _ _ _ _ _ Hd0) as [[_ E] | [_ E]]; [| discriminate E].
      unfold rbx in E; injection E as -> ->; inversion Hv; subst.
      exfalso; apply (proj1 Hnl); exists [], l1, T; constructor.
    + destruct (al_updates_entry _ _ _ _ _ Hne Hu) as (p2 & Hu' & ->).
      pose proof (give_back_applies _ _ _ _ _ Hg) as Ho.
      destruct (al_fp_inv _ _ _ _ Ho) as [[Eo Hdo] | [Hneo Ho']].
      * destruct (rbx_dp _ _ _ _ _ Hdo) as [[_ E] | [Ed E]]; [discriminate E | injection E as -> ->].
        destruct owner as [vo do]; cbn [fst snd] in Eo, Ed; subst vo do.
        inversion Hg as [fp0 u0 o0 w0 o0' Hn _ Hu1 |]; subst.
        apply state_updates_write in Hu1 as [(u & Hu0 & Ht) ->].
        rewrite (fp_applies_det _ _ _ _ Hu0 Ho) in Ht; cbn [ty_of] in Ht; subst T.
        rewrite write_last; cbn [val_set val_map rbx content_map content_upd vp_eqb entry_map].
        destruct fea as [va [d q]]; cbn [fst snd] in *.
        destruct (rb_collapse _ _ _ (va, d) q w F Hb') as (_ & Ew & _).
        pose proof (state_updates_entry_eps_at _ _ _ _ _ Hu' Hb') as HP.
        pose proof (proj1 (perm_cnt _ _) HP (EEntry TMut l1)) as C'; pose proof (cnt_mut_le _ l1 (rf_muts _ _ _ F)) as C.
        cbn [entry_eps] in C'; rewrite app_nil_r, cnt_app, cnt_cons, cnt_same in C'.
        assert (N : ~ In (EEntry TMut l1) (state_eps p2)) by (intro Hi; apply (count_occ_In ep_eq_dec) in Hi; unfold cnt in *; lia).
        pose proof (cs_fea TMut l1 l0 _ _ _ Hb') as Hbs; cbn [ce clk] in Hbs; rewrite cl_same, Ew in Hbs.
        pose proof (cs_updates_entry TMut l1 l0 _ _ _ _ Hu') as Hus; cbn [ce] in Hus; rewrite (cs_id _ _ _ _ N) in Hus.
        exists (cs TMut l1 l0 p); split; [apply rt_refl | right].
        apply (answers_trans _ _ _ (move_entry_answers _ _ _ _ _ Hna Hnbv Hbs Hus)).
        intro out; apply padded_runs; eexists; split; [apply pad_refl |].
        destruct p2 as [fr an ab]; apply reorder_anons, Permutation_cons_append.
      * destruct (al_give_back _ _ _ _ _ _ Hneo Hg) as (p1 & Hg' & ->).
        apply (rb_lift p p1 l0 l1 T _ Hw Hin Hm0); [| reflexivity].
        exact (ReorgEndMutEntry _ _ _ fea owner l w t' Hnbv Hna Hb' Hnl Hu' Hg').
  (* ReorgDropDead *)
  - subst o; destruct (al_fp_inv _ _ _ _ Hf) as [[_ Hd] | [Hne Hf']].
    + destruct (rbx_dp _ _ _ _ _ Hd) as [[_ E] | [_ E]]; [| discriminate E].
      unfold rbx in E; injection E as -> ->; cbn in Had; discriminate Had.
    + destruct (al_updates _ _ _ _ _ Hne Hu) as (p' & Hu' & ->).
      apply (rb_lift p p' l0 l1 T _ Hw Hin Hm0); [exact (ReorgDropDead _ _ pi t bc Hf' Had Hu') | reflexivity].
  (* ReorgEndAbstraction *)
  - destruct p as [pf pa pb]; unfold add_last in Em; cbn [frames anons abs] in Em; injection Em as E1 E2 E3; subst.
    apply (rb_lift {| frames := pf; anons := pa; abs := hd ++ x :: tl |} {| frames := pf; anons := res ++ pa; abs := hd ++ tl |} l0 l1 T _ Hw Hin Hm0).
    + exact (ReorgEndAbstraction _ _ _ _ _ _ He).
    + unfold add_last; cbn [frames anons abs]; rewrite app_assoc; reflexivity.
Qed.

Lemma reborrow_mut_answers l0 l1 fea v ob0 ob1 :
  state_wf ob0 -> ~ state_contains_loc l1 ob0 -> fea_applies fea ob0 (BMut l0 v) -> state_updates_entry fea ob0 (BMut l1 v) ob1 ->
  answers ob0 (push_anon (VBorrow (ty_of v) (SingleBorrow VPEpsilon (BMut l0 (VMutLoan l1 (ty_of v))))) ob1).
Proof.
  intros Hw Hf Hb Hu.
  assert (Hle : le_sharp ob0 (add_last (rbx l0 l1 (ty_of v)) ob1)).
  { eapply rt_trans; [apply rt_step; exact (LeReborrowMutBorrow l0 l1 fea v ob0 ob1 Hf Hb Hu) | apply rt_step, LePermAnons, Permutation_cons_append]. }
  pose proof (state_eps_fresh _ _ Hf) as Hfr.
  assert (Hv : ~ In (EEntry TMut l1) (val_eps v)) by (intro Hi; exact (Hfr _ (fea_content_eps _ _ _ _ _ Hb Hi) eq_refl)).
  assert (Hne : l0 <> l1) by (intros ->; exact (Hfr _ (fea_entry_eps _ _ _ _ Hb) eq_refl)).
  assert (HR : rb_rel ob0 (add_last (rbx l0 l1 (ty_of v)) ob1)).
  { exists ob1, l0, l1, (ty_of v); split; [reflexivity | split; [| split; [exact (le_sharp_state_wf _ _ Hle Hw) |]]].
    - destruct fea as [va [d q]].
      pose proof (cs_updates_entry TMut l1 l0 _ _ _ _ Hu) as Hc; cbn [ce clk] in Hc.
      rewrite cl_same, (cv_id _ _ _ _ Hv), (cs_id _ _ _ _ (fun Hi => Hfr _ Hi eq_refl)) in Hc.
      apply (state_updates_entry_label _ _ (BMut l0 v) l0 _ Hb) in Hc; change (fea_path (va, (d, q))) with (va, d) in Hc; change (fea_vp (va, (d, q))) with q in Hc.
      rewrite (relabel_same (va, d) q _ _ _ Hb eq_refl) in Hc; exact (eq_sym Hc).
    - assert (Hi : In (EEntry TMut l1) (state_eps ob0 ++ entry_eps val_eps (BMut l1 v))) by (apply in_or_app; right; left; reflexivity).
      apply (Permutation_in _ (Permutation_sym (state_updates_entry_eps_at _ _ _ _ _ Hu Hb))) in Hi.
      apply in_app_or in Hi as [Hi | Hi]; [exact Hi |]; cbn [entry_eps] in Hi.
      destruct Hi as [E | Hi]; [injection E as E; exfalso; exact (Hne E) | exfalso; exact (Hv Hi)]. }
  apply (answers_trans _ _ _ (rule_answers rb_rel rb_le rb_step _ _ HR)).
  intro out; apply padded_runs; eexists; split; [apply pad_refl |].
  destruct ob1 as [fr an ab]; apply reorder_anons, Permutation_sym, Permutation_cons_append.
Qed.
