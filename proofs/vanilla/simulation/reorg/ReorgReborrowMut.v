(*! [LeReborrowMutBorrow] answers every reorganisation run.  The right side
    is a state [p] with the reborrow [rbx l0 l1 T] as its last anonymous
    value; the left is [p] with its mutable borrow of label [l1] collapsed
    onto [l0] ([cs]).  A right step outside the reborrow is the same left
    step.  When the borrow [l1] ends, its content goes back into the
    reborrow, and what remains is [LeMoveValue]'s refinement ([mv_at]). *)

From Stdlib Require Import List Arith Lia Relations.Relation_Operators Permutation.
Require Import Mechanization.semantics.vanilla.combined.PlusSemantics.
Require Import Mechanization.semantics.vanilla.combined.data.State Mechanization.semantics.vanilla.combined.PlusSemantics.
Require Import Mechanization.semantics.vanilla.symbolic.data.Values.
Require Import Mechanization.syntax.vanilla.Syntax Mechanization.semantics.common.operations.CommonOperations Mechanization.semantics.vanilla.common.operations.VanillaOperations.
Require Import Mechanization.semantics.vanilla.common.operations.VanillaOperations.
Require Import Mechanization.semantics.common.data.Base Mechanization.proofs.common.lib Mechanization.proofs.common.operations.CommonOperations.
Require Import Mechanization.proofs.vanilla.spec.StateWF.
Require Import Mechanization.proofs.vanilla.combined.PlusSemantics.
Require Import Mechanization.proofs.vanilla.symbolic.operations.ValueOperations.
Require Import Mechanization.proofs.vanilla.invariants.StateWFPreservation.
Require Import Mechanization.proofs.vanilla.invariants.Endpoints.
Require Import Mechanization.proofs.vanilla.simulation.reorg.ReorgReorder.
Require Import Mechanization.proofs.vanilla.simulation.reorg.ReorgMove.
Require Import Mechanization.proofs.vanilla.simulation.reorg.ReorgCollapse.
Import ListNotations.

(** * A last anonymous value the step leaves alone *)

Section AddLast.

Variables (X : val) (p : state).

Lemma al_fp_inv fp x : fp_applies fp (add_last X p) x ->
  (fst fp = Inanons (length (anons p)) /\ dp_applies (snd fp) X x) \/ (fst fp <> Inanons (length (anons p)) /\ fp_applies fp p x).
Proof.
  intros (y & Hg & Hd); destruct (val_addr_eq_dec (fst fp) (Inanons (length (anons p)))) as [E | Hne].
  - left; split; [exact E |]; rewrite E, get_last in Hg; injection Hg as <-; exact Hd.
  - right; split; [exact Hne |]; exists y; split; [rewrite <- (get_not_last X p _ Hne); exact Hg | exact Hd].
Qed.

Lemma al_fp fp x : fp_applies fp p x -> fp_applies fp (add_last X p) x.
Proof. intros (y & Hg & Hd); exists y; split; [rewrite (get_not_last X p _ (valid_not_last _ _ _ Hg)); exact Hg | exact Hd]. Qed.

Lemma al_updates fp w m' : fst fp <> Inanons (length (anons p)) -> state_updates fp (add_last X p) w m' ->
  exists p', state_updates fp p w p' /\ m' = add_last X p'.
Proof.
  intros Hne Hu; apply state_updates_write in Hu as [(u & Hu & Ht) ->].
  destruct (al_fp_inv _ _ Hu) as [[E _] | [_ Hu']]; [contradiction |].
  exists (state_write fp p w); split; [apply state_updates_write; split; [exists u; split; assumption | reflexivity] |].
  destruct fp as [va d]; apply write_not_last; destruct Hu' as (y & Hg & _); cbn [fst] in Hg; rewrite Hg; discriminate.
Qed.

Lemma al_give_back fp x w m' : fst fp <> Inanons (length (anons p)) -> give_back fp x (add_last X p) w m' ->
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

(** * Facts about borrows *)

Lemma bor_content_eps fp o l w e : fp_applies fp o (VMutBor l w) -> In e (val_eps w) -> In e (state_eps o).
Proof. intros Hb Hi; exact (fp_eps _ _ _ _ (fp_applies_app _ [PiUnbor] _ _ _ Hb (DPUnbor _ _ _ _ (DPNil w))) Hi). Qed.

Lemma mut_label_member es l t : In (EBorrow TMut l t) es -> In l (mut_labs es).
Proof. intro H; apply in_flat_map; exists (EBorrow TMut l t); split; [exact H | left; reflexivity]. Qed.

Lemma relabel_gone fp p l0 l1 w : l0 <> l1 -> NoDup (mut_labs (state_eps p)) -> fp_applies fp p (VMutBor l1 w) ->
  forall t, ~ In (EBorrow TMut l1 t) (state_eps (state_write fp p (VMutBor l0 w))).
Proof.
  intros Hne Hn Hf t Hi.
  assert (Hu : state_updates fp p (VMutBor l0 w) (state_write fp p (VMutBor l0 w)))
    by (apply state_updates_write; split; [exists (VMutBor l1 w); split; [exact Hf | reflexivity] | reflexivity]).
  assert (HP : count_occ Nat.eq_dec (mut_labs (state_eps (state_write fp p (VMutBor l0 w)))) l1 + S (count_occ Nat.eq_dec (mut_labs (val_eps w)) l1) =
                count_occ Nat.eq_dec (mut_labs (state_eps p)) l1 + count_occ Nat.eq_dec (mut_labs (val_eps w)) l1).
  { pose proof (Permutation_flat_map (fun e => match e with EBorrow TMut l _ => [l] | _ => [] end) (state_updates_eps_at _ _ _ _ _ Hu Hf)) as HP.
    apply (Permutation_count_occ Nat.eq_dec) with (x := l1) in HP; cbn [val_eps] in HP; rewrite !flat_map_app, !count_occ_app in HP.
    cbn [flat_map app] in HP; rewrite count_occ_cons_eq, count_occ_cons_neq in HP by first [reflexivity | exact Hne]; exact HP. }
  pose proof (nodup_count _ l1 Hn (mut_label_member _ _ _ (at_state_eps _ _ _ _ Hf eq_refl))) as C.
  pose proof (mut_label_member _ _ _ Hi) as Hl; apply (count_occ_In Nat.eq_dec) in Hl; lia.
Qed.

(** * The relation *)

Definition rbx (l0 l1 : loc) (T : ty) : val := VMutBor l0 (VMutLoan l1 T).

Lemma rbx_dp l0 l1 T d x : dp_applies d (rbx l0 l1 T) x -> (d = [] /\ x = rbx l0 l1 T) \/ (d = [PiUnbor] /\ x = VMutLoan l1 T).
Proof.
  intro H; inversion H as [| | | | | | v0 v l dp Hd]; subst; [left; split; reflexivity |].
  inversion Hd; subst; right; split; reflexivity.
Qed.

Record rb_facts (l0 l1 : loc) (es : list endpoint) : Prop := {
  rf_loan : forall k t, ~ In (ELoan k l1 t) es;
  rf_shr : forall t, ~ In (EBorrow TShr l1 t) es;
  rf_l0 : forall t, ~ In (EBorrow TMut l0 t) es;
  rf_muts : NoDup (mut_labs es);
}.

Lemma rb_facts_wf l0 l1 T p : state_wf (add_last (rbx l0 l1 T) p) -> rb_facts l0 l1 (state_eps p).
Proof.
  intro Hw; pose proof (own_perm _ _ (al_eps _ _) (own_of_wf _ Hw)) as [Hl Hk Hm].
  change (val_eps (rbx l0 l1 T)) with [EBorrow TMut l0 T; ELoan TMut l1 T] in Hl, Hk, Hm.
  unfold loan_labs, mut_labs in Hl, Hm; rewrite flat_map_app in Hl, Hm; simpl in Hl, Hm.
  constructor.
  - intros k t Hi; apply (NoDup_remove_2 _ [] _ Hl); rewrite app_nil_r; apply in_flat_map; exists (ELoan k l1 t); split; [exact Hi | left; reflexivity].
  - intros t Hi; assert (E := Hk _ (ELoan TMut l1 T) ltac:(apply in_or_app; left; exact Hi) ltac:(apply in_or_app; right; right; left; reflexivity) eq_refl).
    discriminate E.
  - intros t Hi; apply (NoDup_remove_2 _ [] _ Hm); rewrite app_nil_r; apply in_flat_map; exists (EBorrow TMut l0 t); split; [exact Hi | left; reflexivity].
  - exact (NoDup_app_remove_r _ _ Hm).
Qed.

Definition rb_rel (s m : state) : Prop :=
  exists p l0 l1 T, m = add_last (rbx l0 l1 T) p /\ s = cs TMut l1 l0 p /\ state_wf m /\ In (EBorrow TMut l1 T) (state_eps p).

(** The borrow [l1] of [p] collapsed onto [l0] is [p] with that borrow
    relabelled to [l0]. *)
Lemma rb_collapse p l0 l1 fp w :
  rb_facts l0 l1 (state_eps p) -> fp_applies fp p (VMutBor l1 w) ->
  cs TMut l1 l0 p = state_write fp p (VMutBor l0 w) /\ cv TMut l1 l0 w = w /\
  forall t, ~ In (EBorrow TMut l1 t) (state_eps (state_write fp p (VMutBor l0 w))).
Proof.
  intros F Hb; set (p0 := state_write fp p (VMutBor l0 w)).
  assert (Hne : l0 <> l1) by (intros ->; exact (rf_l0 _ _ _ F _ (at_state_eps _ _ _ _ Hb eq_refl))).
  assert (H0 : state_updates fp p (VMutBor l0 w) p0)
    by (apply state_updates_write; split; [exists (VMutBor l1 w); split; [exact Hb | reflexivity] | reflexivity]).
  pose proof (relabel_gone _ _ _ _ _ Hne (rf_muts _ _ _ F) Hb) as N0; fold p0 in N0.
  assert (Hb0 : fp_applies fp p0 (VMutBor l0 w)) by exact (state_write_applies _ _ _ _ Hb).
  assert (Ew : cv TMut l1 l0 w = w) by (apply cv_id; intros t Hi; exact (N0 t (bor_content_eps _ _ _ _ _ Hb0 Hi))).
  split; [| split; [exact Ew | exact N0]].
  pose proof (cs_updates TMut l1 l0 _ _ _ _ H0) as Hc; cbn [cv] in Hc; rewrite clk_other, Ew, (cs_id _ _ _ _ N0) in Hc by exact Hne.
  pose proof (cs_fp TMut l1 l0 _ _ _ Hb) as Hc'; cbn [cv] in Hc'; rewrite clk_same, Ew in Hc'.
  apply state_updates_write in Hc as [_ ->]; exact (eq_sym (state_write_self _ _ _ Hc')).
Qed.

Lemma rb_le s m : rb_rel s m -> le_sharp s m.
Proof.
  intros (p & l0 & l1 & T & -> & -> & Hw & Hin); pose proof (rb_facts_wf _ _ _ _ Hw) as F.
  destruct (state_eps_at _ _ Hin) as (fp & sv & Hf & Ha); destruct sv as [| t | x y | x t | t x | t | l t | l x | l w | l t | t]; cbn in Ha; try discriminate Ha; try contradiction.
  injection Ha as E1 E2; subst l T.
  destruct (rb_collapse _ _ _ _ _ F Hf) as (Ec & Ew & N0); rewrite Ec.
  set (p0 := state_write fp p (VMutBor l0 w)) in *.
  assert (Hne : l0 <> l1) by (intros ->; exact (rf_l0 _ _ _ F _ (at_state_eps _ _ _ _ Hf eq_refl))).
  assert (Hb0 : fp_applies fp p0 (VMutBor l0 w)) by exact (state_write_applies _ _ _ _ Hf).
  assert (Hup : state_updates fp p0 (VMutBor l1 w) p).
  { apply state_updates_write; split; [exists (VMutBor l0 w); split; [exact Hb0 | reflexivity] |].
    unfold p0; rewrite state_write_write, (state_write_self _ _ _ Hf); reflexivity. }
  assert (Hfr : ~ state_contains_loc l1 p0).
  { intro Hc; apply scl_eps, in_map_iff in Hc as (e & El & He).
    assert (He' : In e (state_eps p) \/ e = EBorrow TMut l0 (ty_of w)).
    { assert (Hu0 : state_updates fp p (VMutBor l0 w) p0)
        by (apply state_updates_write; split; [exists (VMutBor l1 w); split; [exact Hf | reflexivity] | reflexivity]).
      pose proof (Permutation_in _ (state_updates_eps_at _ _ _ _ _ Hu0 Hf) (in_or_app _ _ _ (or_introl He))) as Hi.
      apply in_app_or in Hi as [Hi | Hi]; [left; exact Hi |]; cbn [val_eps] in Hi; destruct Hi as [<- | Hi]; [right; reflexivity |].
      left; exact (bor_content_eps _ _ _ _ _ Hf Hi). }
    destruct He' as [He' | ->]; [| cbn [ep_label] in El; exact (Hne El)].
    destruct e as [k l t | [|] l t]; cbn [ep_label] in El; subst l.
    - exact (rf_loan _ _ _ F k t He').
    - exact (N0 t He).
    - exact (rf_shr _ _ _ F t He'). }
  eapply rt_trans; [apply rt_step; exact (LeReborrowMutBorrow l0 l1 fp w p0 p Hfr Hb0 Hup) |].
  apply rt_step, LePermAnons, Permutation_cons_append.
Qed.

Lemma rb_lift p p' l0 l1 T m' :
  state_wf (add_last (rbx l0 l1 T) p) -> In (EBorrow TMut l1 T) (state_eps p) ->
  env_reorg (add_last (rbx l0 l1 T) p) m' -> env_reorg p p' -> m' = add_last (rbx l0 l1 T) p' ->
  exists s', runs (cs TMut l1 l0 p) s' /\ ((exists m'', rb_rel s' m'' /\ padded_star m'' m') \/ answers s' m').
Proof.
  intros Hw Hin Hm Hp ->; pose proof (rb_facts_wf _ _ _ _ Hw) as F.
  exists (cs TMut l1 l0 p'); split; [apply rt_step; exact (cs_step _ _ _ _ Hp (rf_loan _ _ _ F TMut)) |].
  left; exists (add_last (rbx l0 l1 T) p'); split; [| apply rt_refl].
  exists p', l0, l1, T; split; [reflexivity | split; [reflexivity | split; [exact (env_reorg_state_wf _ _ Hm Hw) |]]].
  destruct (reorg_eps_cases _ _ Hp) as (D & HP & HD).
  apply (Permutation_in _ (Permutation_sym HP)) in Hin; apply in_app_or in Hin as [Hin | Hin]; [exact Hin |].
  exfalso; destruct HD as [-> | [(l & t & -> & _) | [(l & t & ->) | (l & t & ->)]]]; simpl in Hin; try (intuition discriminate).
  destruct Hin as [E | [E | []]]; [discriminate E | injection E as E1 E2; subst l t].
  apply (rf_loan _ _ _ F TMut T); apply (Permutation_in _ HP); apply in_or_app; right; left; reflexivity.
Qed.

Lemma rb_step s m m' : rb_rel s m -> env_reorg m m' ->
  exists s', runs s s' /\ ((exists m'', rb_rel s' m'' /\ padded_star m'' m') \/ answers s' m').
Proof.
  intros (p & l0 & l1 & T & -> & -> & Hw & Hin) Hm; pose proof (rb_facts_wf _ _ _ _ Hw) as F.
  pose proof Hm as Hm0; remember (add_last (rbx l0 l1 T) p) as m eqn:Em.
  destruct Hm as [l w pi o o' Hnb Hg | o o' fp l t Hnbv Hna Hb Hl Hu
                 | o o1 o2 fp owner l w t' Hnbv Hna Hb Hnl Hu Hg Hty
                 | x res hd tl an fr He].
  (* ReorgEndShrLoan *)
  - subst o; destruct (al_fp_inv _ _ _ _ (give_back_applies _ _ _ _ _ Hg)) as [[_ Hd] | [Hne Hf']].
    + destruct (rbx_dp _ _ _ _ _ Hd) as [[_ E] | [_ E]]; discriminate E.
    + destruct (al_give_back _ _ _ _ _ _ Hne Hg) as (p' & Hg' & ->).
      apply (rb_lift p p' l0 l1 T _ Hw Hin Hm0); [| reflexivity].
      exact (ReorgEndShrLoan l w pi p p' (fun Hc => Hnb (al_shr_bor _ _ _ Hc)) Hg').
  (* ReorgEndShrBor *)
  - subst o; destruct (al_fp_inv _ _ _ _ Hb) as [[_ Hd] | [Hne Hb']].
    + destruct (rbx_dp _ _ _ _ _ Hd) as [[_ E] | [_ E]]; discriminate E.
    + destruct (al_updates _ _ _ _ _ Hne Hu) as (p' & Hu' & ->).
      destruct (al_shr_loan_inv _ _ _ Hl) as [Hl' | (d & u0 & Hd)]; [| destruct (rbx_dp _ _ _ _ _ Hd) as [[_ E] | [_ E]]; discriminate E].
      apply (rb_lift p p' l0 l1 T _ Hw Hin Hm0); [exact (ReorgEndShrBor _ _ fp l t Hnbv Hna Hb' Hl' Hu') | reflexivity].
  (* ReorgEndMutBor *)
  - subst o; destruct (al_fp_inv _ _ _ _ Hb) as [[_ Hd0] | [Hne Hb']].
    + destruct (rbx_dp _ _ _ _ _ Hd0) as [[_ E] | [_ E]]; [| discriminate E].
      unfold rbx in E; injection E as -> ->.
      exfalso; apply (proj1 Hnl); exists [], l1, T; constructor.
    + destruct (al_updates _ _ _ _ _ Hne Hu) as (p2 & Hu' & ->).
      pose proof (give_back_applies _ _ _ _ _ Hg) as Ho.
      destruct (al_fp_inv _ _ _ _ Ho) as [[Eo Hdo] | [Hneo Ho']].
      * destruct (rbx_dp _ _ _ _ _ Hdo) as [[_ E] | [Ed E]]; [discriminate E | injection E as -> ->].
        destruct owner as [vo do]; cbn [fst snd] in Eo, Ed; subst vo do.
        inversion Hg as [fp0 u0 o0 w0 o0' Hn _ Hu1 |]; subst.
        apply state_updates_write in Hu1 as [_ ->].
        rewrite write_last; cbn [val_set val_map rbx].
        destruct (rb_collapse _ _ _ _ _ F Hb') as (Ec & Ew & _).
        exists (cs TMut l1 l0 p); split; [apply rt_refl | right].
        apply (mv_answers _ _ (fst fp) (snd fp) (VMutBor l0 w)); rewrite Ec; destruct fp as [va d]; cbn [fst snd] in *.
        constructor; [exact (state_write_applies _ _ _ _ Hb') | discriminate | | | intros ta tb E; discriminate E |].
        -- intros r i E; apply Hna; exists r, i; exact E.
        -- intro Hi; apply Hnbv; exact Hi.
        -- apply state_updates_write in Hu' as [_ ->]; cbn [ty_of]; rewrite state_write_write; reflexivity.
      * destruct (al_give_back _ _ _ _ _ _ Hneo Hg) as (p1 & Hg' & ->).
        apply (rb_lift p p1 l0 l1 T _ Hw Hin Hm0); [| reflexivity].
        exact (ReorgEndMutBor _ _ _ fp owner l w t' Hnbv Hna Hb' Hnl Hu' Hg' Hty).
  (* ReorgEndAbstraction *)
  - destruct p as [pf pa pb]; unfold add_last in Em; cbn [frames anons abs] in Em; injection Em as E1 E2 E3; subst.
    apply (rb_lift {| frames := pf; anons := pa; abs := hd ++ x :: tl |} {| frames := pf; anons := res ++ pa; abs := hd ++ tl |} l0 l1 T _ Hw Hin Hm0).
    + exact (ReorgEndAbstraction _ _ _ _ _ _ He).
    + unfold add_last; cbn [frames anons abs]; rewrite app_assoc; reflexivity.
Qed.

Lemma reborrow_mut_answers l0 l1 fp v ob0 ob1 :
  state_wf ob0 -> ~ state_contains_loc l1 ob0 -> fp_applies fp ob0 (VMutBor l0 v) -> state_updates fp ob0 (VMutBor l1 v) ob1 ->
  answers ob0 (push_anon (VMutBor l0 (VMutLoan l1 (ty_of v))) ob1).
Proof.
  intros Hw Hf Hb Hu.
  assert (Hle : le_sharp ob0 (add_last (rbx l0 l1 (ty_of v)) ob1)).
  { eapply rt_trans; [apply rt_step; exact (LeReborrowMutBorrow l0 l1 fp v ob0 ob1 Hf Hb Hu) | apply rt_step, LePermAnons, Permutation_cons_append]. }
  pose proof (state_eps_fresh _ _ Hf) as Hfr.
  assert (Hv : forall t, ~ In (EBorrow TMut l1 t) (val_eps v)) by (intros t Hi; exact (Hfr _ (bor_content_eps _ _ _ _ _ Hb Hi) eq_refl)).
  assert (Hne : l0 <> l1) by (intros ->; exact (Hfr _ (at_state_eps _ _ _ _ Hb eq_refl) eq_refl)).
  assert (HR : rb_rel ob0 (add_last (rbx l0 l1 (ty_of v)) ob1)).
  { exists ob1, l0, l1, (ty_of v); split; [reflexivity | split; [| split; [exact (le_sharp_state_wf _ _ Hle Hw) |]]].
    - pose proof (cs_updates TMut l1 l0 _ _ _ _ Hu) as Hc; cbn [cv] in Hc.
      rewrite clk_same, (cv_id _ _ _ _ Hv), (cs_id _ _ _ _ (fun t Hi => Hfr _ Hi eq_refl)) in Hc.
      apply state_updates_write in Hc as [_ ->]; exact (eq_sym (state_write_self _ _ _ Hb)).
    - apply state_updates_write in Hu as [_ ->]; exact (at_state_eps _ _ _ _ (state_write_applies _ _ _ (VMutBor l1 v) Hb) eq_refl). }
  apply (answers_trans _ _ _ (rule_answers rb_rel rb_le rb_step _ _ HR)).
  intro out; apply padded_runs; eexists; split; [apply pad_refl |].
  destruct ob1 as [fr an ab]; apply reorder_anons, Permutation_sym, Permutation_cons_append.
Qed.
