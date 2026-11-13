(*! [LeAbsDropCoveredBorrow] answers every reorganisation run.  The left
    side is a state [p] with [shr_ref l t :: A] as its last abstraction; the
    right side has [A] there.  [A] holds a shared reference of a loan [l0]
    and loan [l] lies below loan [l0] ([under], ReorgErase.v), so loan [l]
    does not end on the left.  It may end on the right: then the right side
    is [p] with loan [l] erased ([ers]).  When [A] ends, the left releases
    and ends the reference of [l], ends loan [l] if it ended on the right,
    and keeps a dead reference as padding. *)

From Stdlib Require Import List Arith Lia Relations.Relation_Operators Permutation.
Require Import Mechanization.semantics.views.combined.PlusSemantics.
Require Import Mechanization.semantics.common.data.Base Mechanization.proofs.common.lib Mechanization.proofs.common.operations.CommonOperations.
Require Import Mechanization.proofs.views.spec.StateWF.
Require Import Mechanization.proofs.views.combined.PlusSemantics.
Require Import Mechanization.proofs.views.symbolic.operations.ValueOperations.
Require Import Mechanization.proofs.views.invariants.StateWFPreservation.
Require Import Mechanization.proofs.views.invariants.Endpoints.
Require Import Mechanization.proofs.views.invariants.EntryLoans.
Require Import Mechanization.proofs.views.invariants.VanillaWF.
Require Import Mechanization.proofs.views.simulation.reorg.ReorgReorder.
Require Import Mechanization.proofs.views.simulation.reorg.ReorgMove.
Require Import Mechanization.proofs.views.simulation.reorg.ReorgReborrowMut.
Require Import Mechanization.proofs.views.simulation.reorg.ReorgReborrowShared.
Require Import Mechanization.proofs.views.simulation.reorg.ReorgToAbs.
Require Import Mechanization.proofs.views.simulation.reorg.ReorgLeftJunk.
Require Import Mechanization.proofs.views.simulation.reorg.ReorgMerge.
Require Import Mechanization.proofs.views.simulation.reorg.ReorgErase.
Require Import Mechanization.proofs.views.combined.FreshLabel.
Require Import Mechanization.proofs.views.common.operations.ViewsOperations.
Import ListNotations.

(** * Erasing or not *)

Definition Eb (b : bool) (l : loc) (v : val) : val := if b then er l v else v.
Definition Esb (b : bool) (l : loc) (o : state) : state := if b then ers l o else o.

Lemma er_eps l : forall v e, In e (val_eps (er l v)) -> In e (val_eps v).
Proof.
  apply (val_ind_mut (fun v => forall e, In e (val_eps (er l v)) -> In e (val_eps v))
                     (fun b => forall e, In e (entry_eps val_eps (ee l b)) -> In e (entry_eps val_eps b))
                     (fun bc => forall e, In e (content_eps (ec l bc)) -> In e (content_eps bc))); cbn; intros; rewrite ?in_app_iff in *.
  all: try tauto.
  all: try (destruct H1 as [H1 | H1]; [left; exact (H _ H1) | right; exact (H0 _ H1)]).
  - exact (H _ H0).
  - exact (H _ H0).
  - destruct (Nat.eqb_spec l0 l); cbn in H0; [right; exact (H _ H0) | destruct H0 as [<- | H0]; [left; reflexivity | right; exact (H _ H0)]].
  - apply H; destruct b; exact H0.
  - destruct H0 as [<- | H0]; [left; reflexivity | right; exact (H _ H0)].
  - exact (H _ H0).
Qed.


Lemma ers_eps l o e : In e (state_eps (ers l o)) -> In e (state_eps o).
Proof.
  unfold state_eps, state_vals, ers; cbn [frames anons abs]; intro H; apply in_flat_map in H as (w & Hw & He); apply in_flat_map.
  rewrite !in_app_iff in Hw; destruct Hw as [Hw | [Hw | Hw]].
  - apply in_flat_map in Hw as (f & Hf & Hw); apply in_map_iff in Hf as (f0 & <- & Hf0).
    unfold erf in Hw; cbn in Hw; destruct Hw as [<- | [<- | [<- | []]]];
      [exists (locv f0) | exists (inv f0) | exists (retv f0)]; (split; [| exact (er_eps _ _ _ He)]); apply in_or_app; left; apply in_flat_map; exists f0; cbn; tauto.
  - apply in_map_iff in Hw as (w0 & <- & Hw0); exists w0; split; [apply in_or_app; right; apply in_or_app; left; exact Hw0 | exact (er_eps _ _ _ He)].
  - apply in_concat in Hw as (a & Ha & Hw); apply in_map_iff in Ha as (a0 & <- & Ha0); apply in_map_iff in Hw as (w0 & <- & Hw0).
    exists w0; split; [apply in_or_app; right; apply in_or_app; right; apply in_concat; exists a0; split; assumption | exact (er_eps _ _ _ He)].
Qed.

Lemma ers_add_abss l A p : (forall e, In e (concat A) -> ~ In (ELoan TShr l) (val_eps e)) -> ers l (add_abss A p) = add_abss A (ers l p).
Proof.
  intro H; unfold ers, add_abss; cbn [frames anons abs]; rewrite map_app; f_equal; f_equal.
  rewrite <- map_id; apply map_ext_in; intros a Ha; rewrite <- map_id; apply map_ext_in; intros e He; apply er_id, H.
  apply in_concat; exists a; split; assumption.
Qed.

Lemma ers_no_loan l o : ~ In (ELoan TShr l) (state_eps (ers l o)).
Proof.
  intro H; destruct (state_eps_at _ _ H) as ([va d] & sv & Hf & Ha); inversion Ha; subst.
  destruct (ers_fp_inv _ _ _ _ _ Hf) as (d' & x' & _ & E & Hn & _); destruct x'; try discriminate E.
  cbn in E; destruct (Nat.eqb_spec l0 l) as [-> | Hne]; [exact (Hn _ eq_refl) | injection E as E _; exact (Hne (eq_sym E))].
Qed.

(** * The relation *)

Definition cv_rel (s m : state) : Prop :=
  exists p A l l0 t t0 (b : bool),
    s = add_abss [shr_ref l t :: A] p /\ m = add_abss [A] (Esb b l p) /\
    In (shr_ref l0 t0) A /\ l <> l0 /\ sall (und l l0) p /\ In (ELoan TShr l) (state_eps p) /\
    (b = true -> ~ In (EEntry TShr l) (state_eps m)) /\ state_wf s.

Lemma cv_A l t A p : state_wf (add_abss [shr_ref l t :: A] p) -> In (ELoan TShr l) (state_eps p) ->
  forall e, In e (concat [A]) -> ~ In (ELoan TShr l) (val_eps e).
Proof.
  intros Hw Hl e He Hi; cbn [concat] in He; rewrite app_nil_r in He; destruct (own_perm _ _ (ab_eps _ _) (own_of_wf _ Hw)) as [Ol _ _]; rewrite loan_labs_app in Ol.
  apply (NoDup_app_disjoint _ _ Ol l); [apply loan_labs_flat_map; exists TShr; exact Hl |].
  apply loan_labs_flat_map; exists TShr; apply in_flat_map; exists e; split; [cbn; right; rewrite app_nil_r; exact He | exact Hi].
Qed.

Lemma cv_cnt l t A p : state_wf (add_abss [shr_ref l t :: A] p) -> In (ELoan TShr l) (state_eps p) ->
  cnt (ELoan TShr l) (state_eps (add_abss [A] p)) = 1.
Proof.
  intros Hw Hl; destruct (own_of_wf _ Hw) as [Ol _ _].
  assert (Hp : Permutation (state_eps (add_abss [shr_ref l t :: A] p)) (state_eps (add_abss [A] p) ++ [EEntry TShr l])).
  { pose proof (ab_eps [shr_ref l t :: A] p) as P1; pose proof (ab_eps [A] p) as P2; unfold shr_ref in *; cbn [concat flat_map val_eps entry_eps app] in P1, P2.
    rewrite !app_nil_r in P1; rewrite !app_nil_r in P2; perm_solve. }
  pose proof (cnt_loan_le _ TShr l Ol) as C; pose proof (proj1 (perm_cnt _ _) Hp (ELoan TShr l)) as C1.
  assert (Hi : In (ELoan TShr l) (state_eps (add_abss [A] p)))
    by (apply (Permutation_in _ (Permutation_sym (ab_eps _ _))); apply in_or_app; left; exact Hl).
  apply (count_occ_In ep_eq_dec) in Hi; rewrite cnt_app, cnt_other in C1 by discriminate; unfold cnt in *; lia.
Qed.

Lemma cv_loan l l0 t A p : state_wf (add_abss [shr_ref l t :: A] p) -> l <> l0 -> sall (und l l0) p -> In (ELoan TShr l) (state_eps p) ->
  exists va d w r, state_get_va va p = Some r /\ dp_applies d r (VShrLoan l w) /\ crosses l0 d r /\ forall r' i, va <> InAbs r' i.
Proof.
  intros Hw Hne Hu Hl; destruct (state_eps_at _ _ Hl) as ([va d] & sv & (r & Hg & Hd) & Ha); inversion Ha as [? w]; subst; cbn [fst snd] in *.
  pose proof (und_loan _ _ Hne _ _ _ (sall_get _ _ _ _ Hu Hg) Hd) as Hc.
  exists va, d, w, r; split; [exact Hg | split; [exact Hd | split; [exact Hc |]]].
  intros r' i ->; destruct Hc as (d1 & d2 & y & -> & _).
  cbn [state_get_va] in Hg; unfold get_abs in Hg; destruct (nth_error (abs p) r') as [a |] eqn:Ea; [| discriminate].
  assert (He : elem_shape r).
  { apply (wf_abs _ Hw a r); [unfold add_abss; cbn [abs]; apply in_or_app; left; exact (nth_error_In _ _ Ea) | exact (nth_error_In _ _ Hg)]. }
  destruct (elem_loan_at _ _ _ He Hd (or_introl (ex_intro _ l (ex_intro _ w eq_refl)))) as [E _]; destruct d1; discriminate E.
Qed.

Lemma cv_le s m : cv_rel s m -> le_sharp s m.
Proof.
  intros (p & A & l & l0 & t & t0 & b & -> & -> & HA & Hne & Hu & Hl & Hinv & Hw).
  destruct (cv_loan _ _ _ _ _ Hw Hne Hu Hl) as (va & d & w & r & Hg & Hd & Hc & Hva).
  pose proof Hc as (d1 & d2 & y & Ed & Hy).
  assert (Hy2 : dp_applies d2 y (VShrLoan l w)).
  { subst d; destruct (dp_applies_split _ _ _ _ Hd) as (z & Hz & Hz'); rewrite (dp_applies_det _ _ _ _ Hz Hy) in Hz'.
    inversion Hz'; subst; assumption. }
  assert (Hle0 : le_sharp (add_abss [shr_ref l t :: A] p) (add_abss [A] p)).
  { destruct p as [fr an ab]; unfold add_abss; cbn [frames anons abs] in *.
    eapply rt_trans; [apply reorder_le, reorder_abs, Permutation_app_comm |]; cbn [app].
    eapply rt_trans; [apply rt_step; apply LeAbsDropCoveredBorrow; apply (CoversUnder _ _ _ l0 t0 y HA) |].
    - exists (va, d1); exists r; split; [| exact Hy]; cbn [fst]; destruct va as [n x | n | r' i]; [exact Hg | exact Hg | exfalso; exact (Hva _ _ eq_refl)].
    - exists d2, w; exact Hy2.
    - apply reorder_le, reorder_abs; exact (Permutation_app_comm [A] ab). }
  destruct b; [| exact Hle0]; cbn [Esb].
  eapply rt_trans; [exact Hle0 |]; apply rt_step.
  assert (Hf0 : fp_applies (va, d) p (VShrLoan l w)) by (exists r; split; assumption).
  pose proof (ab_fp [A] p _ _ Hf0) as Hf.
  rewrite <- (ers_add_abss l [A] p (cv_A _ _ _ _ Hw Hl)), (ers_unique _ _ _ _ _ Hf (cv_cnt _ _ _ _ Hw Hl)).
  apply (LeEndSharedLoan _ _ (va, d) l w); [right; subst d; apply in_or_app; right; left; reflexivity | |].
  - apply GiveBackInPlace; [apply not_abs_path; exact Hva | exact Hf |].
    apply state_updates_write; split; [exists (VShrLoan l w); split; [exact Hf | reflexivity] | reflexivity].
  - rewrite <- (ers_unique _ _ _ _ _ Hf (cv_cnt _ _ _ _ Hw Hl)), (ers_add_abss l [A] p (cv_A _ _ _ _ Hw Hl)).
    intro Hcl; apply scl_eps, in_map_iff in Hcl as (e & El & He).
    assert (HeS : In e (state_eps (add_abss [shr_ref l t :: A] p))).
    { apply (Permutation_in _ (ab_eps [A] _)), in_app_or in He as [He | He]; apply (Permutation_in _ (Permutation_sym (ab_eps _ _))), in_or_app.
      - left; exact (ers_eps _ _ _ He).
      - right; cbn [concat] in *; rewrite app_nil_r in *; cbn [flat_map]; apply in_or_app; right; exact He. }
    destruct (own_of_wf _ Hw) as [_ Ok _].
    assert (HlS : In (ELoan TShr l) (state_eps (add_abss [shr_ref l t :: A] p)))
      by (apply (Permutation_in _ (Permutation_sym (ab_eps _ _))); apply in_or_app; left; exact Hl).
    destruct e as [[|] l2 | [|] l2]; cbn [ep_label] in El; subst l2.
    + discriminate (Ok _ _ HeS HlS eq_refl).
    + apply (Permutation_in _ (ab_eps [A] _)), in_app_or in He as [He | He]; [exact (ers_no_loan _ _ He) |].
      cbn [concat] in He; rewrite app_nil_r in He; apply in_flat_map in He as (e & He & Hi).
      exact (cv_A _ _ _ _ Hw Hl e ltac:(cbn; rewrite app_nil_r; exact He) Hi).
    + discriminate (Ok _ _ HeS HlS eq_refl).
    + exact (Hinv eq_refl He).
Qed.

(** * Reorganisations of the erased state *)

Lemma elem_er l l0 e : l <> l0 -> elem_shape e -> und l l0 e -> er l e = e.
Proof.
  intros Hne He Hu; destruct He as [l' t | l' c Hc | l' t u | l' t c Hc]; cbn [er]; [reflexivity | | reflexivity |].
  - rewrite (er_id l c) by (rewrite (no_locs_eps _ Hc); tauto); cbn in Hu.
    destruct (Nat.eqb_spec l' l) as [-> | _]; [| reflexivity].
    destruct (Nat.eqb_spec l l0); [contradiction | tauto].
  - rewrite (er_id l c) by (rewrite (no_locs_eps _ Hc); tauto); reflexivity.
Qed.

Definition abs_fixed (l : loc) (o : state) : Prop := Forall (Forall (fun e => er l e = e)) (abs o).

Lemma abs_fixed_of l l0 o : l <> l0 -> sall (und l l0) o -> abs_locs_wf o -> abs_fixed l o.
Proof.
  intros Hne Hu Hw; apply Forall_forall; intros a Ha; apply Forall_forall; intros e He.
  apply (elem_er _ l0 _ Hne (Hw a e Ha He)), Hu; unfold state_vals; apply in_or_app; right; apply in_or_app; right; apply in_concat; exists a; split; assumption.
Qed.

Lemma map_fixed l (X : list region_abs) : Forall (Forall (fun e => er l e = e)) X -> map (map (er l)) X = X.
Proof.
  induction 1 as [| a X Ha _ IH]; [reflexivity |]; cbn; rewrite IH; f_equal.
  induction Ha as [| e a He _ IH']; [reflexivity | cbn; rewrite He, IH'; reflexivity].
Qed.

Lemma map_fixed1 l (X : list val) : Forall (fun e => er l e = e) X -> map (er l) X = X.
Proof. induction 1 as [| e X He _ IH]; [reflexivity | cbn; rewrite He, IH; reflexivity]. Qed.

Lemma gb_inv fp u o v o' : give_back fp u o v o' ->
  (~ fp_inside_region_abs fp /\ state_updates fp o v o') \/
  exists r i A, fp = (InAbs r i, []) /\ nth_error (abs o) r = Some A /\ nth_error A i = Some u /\ val_has_no_locs v /\ o' = gb_st r i A o.
Proof.
  destruct 1 as [fp u o v o' Hn _ Hu | v e FR an hd ah at' tl Hn]; [left; split; assumption | right].
  exists (length hd), (length ah), (ah ++ [e] ++ at'); split; [reflexivity |]; cbn [abs app].
  split; [rewrite nth_error_app2, Nat.sub_diag by lia; reflexivity |].
  split; [rewrite nth_error_app2, Nat.sub_diag by lia; reflexivity |].
  split; [exact Hn |]; unfold gb_st; cbn [frames anons abs]; rewrite remove_nth_mid, list_set_app; reflexivity.
Qed.

Lemma ers_gb l o r i A : abs_fixed l o -> nth_error (abs o) r = Some A -> ers l (gb_st r i A o) = gb_st r i A (ers l o).
Proof.
  unfold abs_fixed; intros H HA; unfold ers, gb_st; cbn [frames anons abs]; f_equal.
  rewrite (map_fixed _ (abs o) H); apply map_fixed, Forall_list_set; [| exact H].
  apply Forall_remove_nth; exact (proj1 (Forall_forall _ _) H A (nth_error_In _ _ HA)).
Qed.

Lemma ers_end l o r res : abs_fixed l o -> Forall (fun e => er l e = e) res -> ers l (end_st r res o) = end_st r res (ers l o).
Proof.
  unfold abs_fixed; intros H Hr; unfold ers, end_st; cbn [frames anons abs].
  rewrite map_app, (map_fixed1 _ _ Hr), (map_fixed _ (abs o) H), map_fixed by (apply Forall_remove_nth; exact H); reflexivity.
Qed.

Lemma er_sym l t : er l (sym_of t) = sym_of t.
Proof. induction t; cbn; congruence. Qed.

Lemma er_bot l t : er l (bot_of t) = bot_of t.
Proof. induction t; cbn; congruence. Qed.

Lemma end_elem_er l e e' : end_elem e e' -> er l e' = e'.
Proof. destruct 1 as [t b b' Hb]; destruct Hb; cbn; [rewrite er_sym |]; reflexivity. Qed.

Lemma er_cnt l : forall v e, e <> ELoan TShr l -> cnt e (val_eps (er l v)) = cnt e (val_eps v).
Proof.
  apply (val_ind_mut (fun v => forall e, e <> ELoan TShr l -> cnt e (val_eps (er l v)) = cnt e (val_eps v))
                     (fun b => forall e, e <> ELoan TShr l -> cnt e (entry_eps val_eps (ee l b)) = cnt e (entry_eps val_eps b))
                     (fun bc => forall e, e <> ELoan TShr l -> cnt e (content_eps (ec l bc)) = cnt e (content_eps bc))); cbn [er val_eps entry_eps content_eps ee ec]; intros.
  all: try reflexivity.
  all: try (rewrite !cnt_app, H, H0 by assumption; reflexivity).
  all: try (apply H; assumption).
  - match goal with |- context [Nat.eqb ?x l] => destruct (Nat.eqb_spec x l) as [-> | _] end; cbv beta iota.
    + rewrite (cnt_cons _ _ (val_eps v)), cnt_other, H by (assumption || congruence); reflexivity.
    + cbn [val_eps]; rewrite (cnt_cons _ _ (val_eps (er l v))), (cnt_cons _ _ (val_eps v)), H by assumption; reflexivity.
  - rewrite (cnt_cons _ _ (val_eps (er l v))), (cnt_cons _ _ (val_eps v)), H by assumption; reflexivity.
Qed.

Lemma ers_cnt l o e : e <> ELoan TShr l -> cnt e (state_eps (ers l o)) = cnt e (state_eps o).
Proof.
  intro Hne; destruct o as [fr an ab]; unfold state_eps, state_vals, ers; cbn [frames anons abs].
  rewrite !flat_map_app, !cnt_app; f_equal; [| f_equal].
  - induction fr as [| f fr IH]; [reflexivity |]; cbn [map flat_map]; rewrite !flat_map_app, !cnt_app, IH; f_equal.
    unfold erf; cbn [flat_map locv inv retv]; rewrite !app_nil_r, !cnt_app, !er_cnt by exact Hne; reflexivity.
  - induction an as [| v an IH]; [reflexivity |]; cbn [map flat_map]; rewrite !cnt_app, IH, er_cnt by exact Hne; reflexivity.
  - induction ab as [| a ab IH]; [reflexivity |]; cbn [map concat]; rewrite !flat_map_app, !cnt_app, IH; f_equal.
    induction a as [| v a IH']; [reflexivity |]; cbn [map flat_map]; rewrite !cnt_app, IH', er_cnt by exact Hne; reflexivity.
Qed.

Lemma end_abs_fixed l a res : end_abstraction a res -> Forall (fun e => er l e = e) res.
Proof. induction 1 as [| e e' a res He _ IH]; constructor; [exact (end_elem_er _ _ _ He) | exact IH]. Qed.

Lemma ers_ref l l0 o va d t bc2 : l <> l0 -> sall (und l l0) o -> ~ In PiUnloan d -> fp_applies (va, d) (ers l o) (VBorrow t bc2) ->
  exists bc, fp_applies (va, d) o (VBorrow t bc) /\ bc2 = ec l bc /\
    forall w, ers l (state_write (va, d) o w) = state_write (va, d) (ers l o) (er l w).
Proof.
  intros Hne Hu Hn Hf; destruct (ers_fp_same l l0 Hne va d o _ Hu Hn Hf) as (x' & Hx & E & Hnl & Hw).
  destruct x'; try (cbn in E; discriminate E).
  - cbn [er] in E; match type of E with context [Nat.eqb ?x l] => destruct (Nat.eqb_spec x l) as [-> | _] end; [exfalso; exact (Hnl _ eq_refl) | discriminate E].
  - rewrite er_borrow in E; injection E as -> ->; exists b; split; [exact Hx | split; [reflexivity | exact Hw]].
Qed.

Lemma bu_ec l q bc b' bc2 : borrow_updates q (ec l bc) (ee l b') bc2 -> exists bc', borrow_updates q bc b' bc' /\ bc2 = ec l bc'.
Proof. destruct bc; cbn; inversion 1; subst; eexists; (split; [constructor | reflexivity]). Qed.

Lemma ers_fea l l0 o fea b2 : l <> l0 -> sall (und l l0) o -> ~ fp_inside_borrowed_val (fea_path fea) -> fea_applies fea (ers l o) b2 ->
  exists t bc b, fp_applies (fea_path fea) o (VBorrow t bc) /\ vp_applies (fea_vp fea) bc b /\ fea_applies fea o b /\ b2 = ee l b.
Proof.
  intros Hne Hu Hn Hb; destruct fea as [va [d q]]; destruct (fea_applies_inv _ _ _ Hb) as (t & bc2 & Hf & Hv); unfold fea_path, fea_vp in *; cbn [fst snd] in *.
  destruct (ers_ref _ _ _ _ _ _ _ Hne Hu (fun H => Hn (or_introl H)) Hf) as (bc & Hf' & -> & _); cbn [fst snd] in *.
  destruct (er_vp_inv l _ _ _ Hv) as (b & Hv' & ->).
  exists t, bc, b; split; [exact Hf' | split; [exact Hv' | split; [exact (fea_applies_at (va, d) q o t bc b Hf' Hv') | reflexivity]]].
Qed.

Lemma ers_upd_entry l l0 o fea b' m' : l <> l0 -> sall (und l l0) o -> ~ fp_inside_borrowed_val (fea_path fea) ->
  state_updates_entry fea (ers l o) (ee l b') m' -> exists o', state_updates_entry fea o b' o' /\ m' = ers l o'.
Proof.
  intros Hne Hu Hn Hs; destruct fea as [va [d q]]; destruct (state_updates_entry_inv _ _ _ _ Hs) as (t & bc2 & bc2' & Hf & Hb & Hup); unfold fea_path, fea_vp in *; cbn [fst snd] in *.
  destruct (ers_ref _ _ _ _ _ _ _ Hne Hu (fun H => Hn (or_introl H)) Hf) as (bc & Hf' & -> & Hw); cbn [fst snd] in *.
  destruct (bu_ec _ _ _ _ _ Hb) as (bc' & Hb' & ->).
  apply state_updates_write in Hup as [(u & Hu' & Ht) ->]; rewrite (fp_applies_det _ _ _ _ Hu' Hf) in Ht.
  exists (state_write (va, d) o (VBorrow t bc')); split.
  - apply (state_updates_entry_at (va, d) q o t bc b' bc' _ Hf' Hb').
    apply state_updates_write; split; [exists (VBorrow t bc); split; [exact Hf' |] | reflexivity].
    cbn [ty_of] in *; rewrite !ec_view in Ht; exact Ht.
  - rewrite Hw, er_borrow; reflexivity.
Qed.

Lemma ers_abs_get l o r : abs_fixed l o -> nth_error (abs (ers l o)) r = nth_error (abs o) r.
Proof. intro H; unfold ers; cbn [abs]; rewrite (map_fixed _ _ H); reflexivity. Qed.

Lemma ers_step l l0 o m' : l <> l0 -> sall (und l l0) o -> state_wf o -> env_reorg (ers l o) m' -> exists o', env_reorg o o' /\ m' = ers l o'.
Proof.
  intros Hne Hu Hw Hm.
  pose proof (abs_fixed_of _ _ _ Hne Hu (wf_abs _ Hw)) as Hfx.
  remember (ers l o) as m eqn:Em.
  destruct Hm as [l' w [va d] o0 o' Hnb Hg | o0 o' fea l' u Hnbv Hna Hb Hlo Hup
                 | o0 o1 o2 fea owner l' w t' Hnbv Hna Hb Hnl Hup Hg | o0 o' [va d] t bc2 Hf Had Hup
                 | a res hd tl an fr He]; try subst o0.
  (* ReorgEndShrLoan *)
  - pose proof (give_back_applies _ _ _ _ _ Hg) as Hf.
    assert (Hnb' : ~ state_contains_shr_bor l' o) by (intro H; apply Hnb, (proj2 (ers_shr_bor l l' o)), H).
    destruct (gb_inv _ _ _ _ _ Hg) as [[Hna Hup] | (r & i & A & E & HA & He & Hw0 & ->)].
    + destruct (ers_fp_inv l va d o _ Hf) as (d' & x' & Hf' & Ex & Hnl & Hwr).
      destruct x'; try (cbn in Ex; discriminate Ex).
      cbn [er] in Ex; match type of Ex with context [Nat.eqb ?x l] => destruct (Nat.eqb_spec x l) as [-> | _] end; [exfalso; exact (Hnl _ eq_refl) |].
      injection Ex as E1 E2; subst.
      apply state_updates_write in Hup as [(u & Hu' & Ht) ->]; rewrite (fp_applies_det _ _ _ _ Hu' Hf) in Ht.
      eexists; split; [| symmetry; apply Hwr].
      eapply (ReorgEndShrLoan _ _ (va, d') o _ Hnb'); apply GiveBackInPlace; [exact Hna | exact Hf' |].
      apply state_updates_write; split; [eexists; split; [exact Hf' |] | reflexivity].
      cbn [ty_of] in *; rewrite er_ty in Ht; exact Ht.
    + injection E as -> ->; rewrite ers_abs_get in HA by exact Hfx.
      exists (gb_st r i A o); split; [| symmetry; exact (ers_gb _ _ _ _ _ Hfx HA)].
      apply (ReorgEndShrLoan l' w (InAbs r i, []) o _ Hnb').
      exact (give_back_at _ _ _ _ _ w HA He Hw0).
  (* ReorgEndShrEntry *)
  - destruct (ers_fea _ _ _ _ _ Hne Hu Hnbv Hb) as (t & bc & b & _ & _ & Hb' & Eb).
    destruct b; cbn in Eb; try discriminate Eb; injection Eb as <- <-.
    destruct (ers_upd_entry _ _ _ _ (BDead TShr) _ Hne Hu Hnbv Hup) as (o3 & Hup' & ->).
    exists o3; split; [| reflexivity].
    exact (ReorgEndShrEntry _ _ fea _ _ Hnbv Hna Hb' (ers_shr_loan_inv _ _ _ Hlo) Hup').
  (* ReorgEndMutEntry *)
  - destruct (ers_fea _ _ _ _ _ Hne Hu Hnbv Hb) as (t & bc & b & Hfb & Hvb & Hb' & Eb).
    destruct (ee_mut l b l' w (eq_sym Eb)) as (c & -> & ->).
    assert (Huc : und l l0 c).
    { destruct fea as [va [d q]]; unfold fea_path, fea_vp in *; cbn [fst snd] in *; destruct Hfb as (r & Hg0 & Hd0); cbn [fst snd] in *.
      assert (Hr : und l l0 (VBorrow t bc)).
      { eapply und_sub; [exact (sall_get _ _ _ _ Hu Hg0) | exact Hd0 |]; apply nocross; intro H; apply Hnbv; left; exact H. }
      exact (und_vp _ _ _ _ _ _ Hr Hvb). }
    pose proof (noloans_er l l0 Hne c Huc Hnl) as Hnl'.
    destruct (ers_upd_entry _ _ _ _ (BDead TMut) _ Hne Hu Hnbv Hup) as (o3 & Hup' & ->).
    assert (Hfx3 : abs_fixed l o3).
    { destruct (state_updates_entry_inv _ _ _ _ Hup') as (? & ? & ? & _ & _ & Hs3); apply state_updates_write in Hs3 as [_ ->].
      unfold abs_fixed; destruct fea as [va [d q]]; unfold fea_path in *; cbn [fst snd] in *.
      rewrite abs_state_write; [exact Hfx | intros r i ->; apply Hna; exists r, i; reflexivity]. }
    pose proof (give_back_applies _ _ _ _ _ Hg) as Ho.
    destruct (gb_inv _ _ _ _ _ Hg) as [[Hnao Hg1] | (r & i & A & Eo & HA & He & Hw0 & ->)].
    + destruct owner as [vo dow]; destruct (ers_fp_inv l vo dow o3 _ Ho) as (dow' & x' & Ho' & Ex & Hnlx & Hwr).
      destruct x'; try (cbn in Ex; discriminate Ex).
      * cbn [er] in Ex; injection Ex as E1 E2; rewrite E1, E2 in *.
        apply state_updates_write in Hg1 as [(u & Hu' & Ht) ->]; rewrite (fp_applies_det _ _ _ _ Hu' Ho) in Ht.
        exists (state_write (vo, dow') o3 c); split; [| symmetry; apply Hwr].
        eapply (ReorgEndMutEntry o o3 _ fea (vo, dow') _ c _ Hnbv Hna Hb' Hnl' Hup').
        apply GiveBackInPlace; [exact Hnao | exact Ho' |].
        apply state_updates_write; split; [eexists; split; [exact Ho' | cbn [ty_of] in *; rewrite er_ty in Ht; exact Ht] | reflexivity].
      * cbn [er] in Ex; match type of Ex with context [Nat.eqb ?x l] => destruct (Nat.eqb_spec x l) as [-> | _] end; [exfalso; exact (Hnlx _ eq_refl) | discriminate Ex].
    + subst owner; rewrite ers_abs_get in HA by exact Hfx3.
      exists (gb_st r i A o3); split; [| symmetry; exact (ers_gb _ _ _ _ _ Hfx3 HA)].
      apply (ReorgEndMutEntry o o3 _ fea (InAbs r i, []) l' c t' Hnbv Hna Hb' Hnl' Hup').
      exact (give_back_at _ _ _ _ _ c HA He (nolocs_er l l0 Hne c Huc Hw0)).
  (* ReorgDropDead *)
  - destruct (ers_fp_inv l va d o _ Hf) as (d' & x' & Hf' & Ex & Hnlx & Hwr).
    destruct x'; try (cbn in Ex; discriminate Ex).
    + cbn [er] in Ex; match type of Ex with context [Nat.eqb ?x l] => destruct (Nat.eqb_spec x l) as [-> | _] end; [exfalso; exact (Hnlx _ eq_refl) | discriminate Ex].
    + rewrite er_borrow in Ex; injection Ex as -> ->.
      apply state_updates_write in Hup as [_ ->].
      exists (state_write (va, d') o (bot_of (TRef (view_of b) t0))); split.
      * apply (ReorgDropDead o _ (va, d') t0 b Hf'); [rewrite <- (ec_dead l); exact Had |].
        apply state_updates_write; split; [eexists; split; [exact Hf' | reflexivity] | reflexivity].
      * rewrite Hwr, er_bot, ec_view; reflexivity.
  (* ReorgEndAbstraction *)
  - assert (HA : nth_error (abs o) (length hd) = Some a).
    { rewrite <- (ers_abs_get l o _ Hfx), <- Em; cbn [abs]; rewrite nth_error_app2, Nat.sub_diag by lia; reflexivity. }
    exists (end_st (length hd) res o); split; [exact (end_abs_at _ _ _ _ HA He) |].
    rewrite (ers_end _ _ _ _ Hfx (end_abs_fixed _ _ _ He)); unfold end_st; rewrite <- Em; cbn [frames anons abs app].
    rewrite remove_nth_mid; reflexivity.
Qed.

(** * The step *)

Lemma und_noloan l l0 : forall v, ~ In (ELoan TShr l) (val_eps v) -> und l l0 v.
Proof.
  apply (val_ind_mut (fun v => ~ In (ELoan TShr l) (val_eps v) -> und l l0 v)
                     (fun b => ~ In (ELoan TShr l) (entry_eps val_eps b) -> match b with BMut _ c => und l l0 c | _ => True end)
                     (fun bc => ~ In (ELoan TShr l) (content_eps bc) ->
                                match bc with
                                | SingleBorrow _ b => match b with BMut _ c => und l l0 c | _ => True end
                                | DoubleBorrow b0 b1 => match b0 with BMut _ c => und l l0 c | _ => True end /\ match b1 with BMut _ c => und l l0 c | _ => True end
                                end)); cbn [und val_eps entry_eps content_eps]; intros; rewrite ?in_app_iff in *.
  all: try exact I.
  all: try tauto.
  - match goal with |- context [Nat.eqb ?x l0] => destruct (Nat.eqb_spec x l0) end; [exact I |].
    split; [intros ->; apply H0; left; reflexivity | apply H; intro Hc; apply H0; right; exact Hc].
  - apply H; intro Hc; apply H0; right; exact Hc.
Qed.

Lemma cv_s_eps l t A p : Permutation (state_eps (add_abss [shr_ref l t :: A] p)) (state_eps (add_abss [A] p) ++ [EEntry TShr l]).
Proof.
  pose proof (ab_eps [shr_ref l t :: A] p) as P1; pose proof (ab_eps [A] p) as P2; unfold shr_ref in *; cbn [concat flat_map val_eps entry_eps app] in P1, P2.
  rewrite !app_nil_r in P1; rewrite !app_nil_r in P2; perm_solve.
Qed.

Lemma eps_ers_iff l o e : e <> ELoan TShr l -> In e (state_eps (ers l o)) <-> In e (state_eps o).
Proof.
  intro Hne; pose proof (ers_cnt l o e Hne) as C; unfold cnt in C.
  split; intro H; apply (count_occ_In ep_eq_dec) in H; apply (count_occ_In ep_eq_dec); lia.
Qed.

Lemma ers_reorg l o va d w : fp_applies (va, d) o (VShrLoan l w) -> (forall r i, va <> InAbs r i) ->
  cnt (ELoan TShr l) (state_eps o) = 1 -> ~ state_contains_shr_bor l o -> env_reorg o (ers l o).
Proof.
  intros Hf Hva Hc Hnb; rewrite (ers_unique _ _ _ _ _ Hf Hc).
  apply (ReorgEndShrLoan l w (va, d) o _ Hnb), GiveBackInPlace; [apply not_abs_path; exact Hva | exact Hf |].
  apply state_updates_write; split; [exists (VShrLoan l w); split; [exact Hf | reflexivity] | reflexivity].
Qed.

Definition abs_ok (l l0 : loc) (o : state) : Prop := forall a e, In a (abs o) -> In e a -> elem_shape e /\ und l l0 e.

Lemma loan_va l l0 o va d w : l <> l0 -> abs_ok l l0 o -> fp_applies (va, d) o (VShrLoan l w) -> forall r i, va <> InAbs r i.
Proof.
  intros Hne Ho (y & Hg & Hd) r i ->; cbn [fst snd] in *; cbn in Hg; unfold get_abs in Hg.
  destruct (nth_error (abs o) r) as [a |] eqn:Ea; [| discriminate].
  destruct (Ho a y (nth_error_In _ _ Ea) (nth_error_In _ _ Hg)) as [He Hu].
  destruct (elem_loan_at _ _ _ He Hd (or_introl (ex_intro _ l (ex_intro _ w eq_refl)))) as [_ <-].
  cbn in Hu; destruct (Nat.eqb_spec l l0); [contradiction | tauto].
Qed.

Lemma head_junk fr x an ab : val_has_no_locs x ->
  answers {| frames := fr; anons := x :: an; abs := ab |} {| frames := fr; anons := an; abs := ab |}.
Proof.
  intro Hx; apply (ans_reorder _ {| frames := fr; anons := an ++ [x]; abs := ab |}); [apply reorder_anons, Permutation_cons_append |].
  exact (left_junk_answers x {| frames := fr; anons := an; abs := ab |} Hx).
Qed.

Lemma cv_escape pf pa pb A l l0 t b res : l <> l0 ->
  abs_ok l l0 {| frames := pf; anons := pa; abs := pb |} -> In (ELoan TShr l) (state_eps {| frames := pf; anons := pa; abs := pb |}) ->
  (b = true -> ~ In (EEntry TShr l) (state_eps (add_abss [A] {| frames := pf; anons := pa; abs := pb |}))) ->
  state_wf (add_abss [shr_ref l t :: A] {| frames := pf; anons := pa; abs := pb |}) -> end_abstraction A res ->
  exists s', runs (add_abss [shr_ref l t :: A] {| frames := pf; anons := pa; abs := pb |}) s' /\
    answers s' (Esb b l {| frames := pf; anons := res ++ pa; abs := pb |}).
Proof.
  set (p := {| frames := pf; anons := pa; abs := pb |}); intros Hne Hok Hl HnoE Hw He.
  set (L1 := {| frames := pf; anons := shr_ref l t :: res ++ pa; abs := pb |}).
  set (dead := VBorrow t (SingleBorrow VPEpsilon (BDead TShr))).
  set (L2 := {| frames := pf; anons := dead :: res ++ pa; abs := pb |}).
  assert (H1 : env_reorg (add_abss [shr_ref l t :: A] p) L1).
  { replace L1 with (end_st (length pb) (shr_ref l t :: res) (add_abss [shr_ref l t :: A] p))
      by (unfold end_st, L1, add_abss, p; cbn [frames anons abs app]; rewrite remove_nth_mid, app_nil_r; reflexivity).
    apply (end_abs_at _ _ (shr_ref l t :: A)); [unfold add_abss, p; cbn [abs]; rewrite nth_error_app2, Nat.sub_diag by lia; reflexivity |].
    constructor; [constructor; constructor | exact He]. }
  assert (PL2 : Permutation (state_eps L2) (state_eps (add_abss [A] p))).
  { unfold L2, add_abss, p; cbn [frames anons abs]; rewrite !state_eps_parts, concat_app, !flat_map_app; cbn [concat flat_map].
    rewrite !flat_map_app, (end_abstraction_eps _ _ He); unfold dead; cbn [val_eps entry_eps app]; rewrite !app_nil_r; perm_solve. }
  assert (PL1 : Permutation (state_eps L1) (state_eps L2 ++ [EEntry TShr l])).
  { unfold L1, L2; rewrite !state_eps_parts; unfold dead, shr_ref; cbn [flat_map val_eps entry_eps app]; perm_solve. }
  assert (HlA : In (ELoan TShr l) (state_eps (add_abss [A] p))) by (apply (Permutation_in _ (Permutation_sym (ab_eps _ _))), in_or_app; left; exact Hl).
  assert (H2 : env_reorg L1 L2).
  { apply (ReorgEndShrEntry L1 L2 (Anon 0, ([], VPEpsilon)) l t).
    - intros [H | (q & H)]; destruct H.
    - intros (r & i & E); discriminate E.
    - exists (shr_ref l t); split; [reflexivity | exists t, (SingleBorrow VPEpsilon (BShared l t)); split; constructor].
    - apply shr_loan_eps, (Permutation_in _ (Permutation_sym PL1)), in_or_app; left; exact (Permutation_in _ (Permutation_sym PL2) HlA).
    - apply (state_updates_entry_at (Anon 0, []) VPEpsilon L1 t (SingleBorrow VPEpsilon (BShared l t)) (BDead TShr) (SingleBorrow VPEpsilon (BDead TShr)) L2);
        [exists (shr_ref l t); split; [reflexivity | constructor] | constructor |].
      apply state_updates_write; split; [exists (shr_ref l t); split; [exists (shr_ref l t); split; [reflexivity | constructor] | reflexivity] | reflexivity]. }
  destruct b.
  - assert (Hc : cnt (ELoan TShr l) (state_eps L2) = 1) by (rewrite (proj1 (perm_cnt _ _) PL2); exact (cv_cnt _ _ _ _ Hw Hl)).
    assert (Hnb : ~ state_contains_shr_bor l L2) by (intro Hc'; apply (HnoE eq_refl), (Permutation_in _ PL2), eps_shr_bor, Hc').
    destruct (loan_of_eps l L2 (Permutation_in _ (Permutation_sym PL2) HlA)) as ([va d] & w & Hf).
    assert (Hok2 : abs_ok l l0 L2) by exact Hok.
    pose proof (ers_reorg _ _ _ _ _ Hf (loan_va _ _ _ _ _ _ Hne Hok2 Hf) Hc Hnb) as H3.
    exists (ers l L2); split; [exact (rt_trans _ _ _ _ _ (rt_step _ _ _ _ H1) (rt_trans _ _ _ _ _ (rt_step _ _ _ _ H2) (rt_step _ _ _ _ H3))) |].
    unfold ers, L2, dead; cbn [frames anons abs map Esb er].
    exact (head_junk _ _ _ _ (dead_no_locs t (SingleBorrow VPEpsilon (BDead TShr)) eq_refl)).
  - exists L2; split; [exact (rt_trans _ _ _ _ _ (rt_step _ _ _ _ H1) (rt_step _ _ _ _ H2)) |].
    exact (head_junk _ dead _ _ (dead_no_locs t (SingleBorrow VPEpsilon (BDead TShr)) eq_refl)).
Qed.

Lemma cv_step s m m' : cv_rel s m -> env_reorg m m' ->
  exists s', runs s s' /\ ((exists m'', cv_rel s' m'' /\ padded_star m'' m') \/ answers s' m').
Proof.
  intros (p & A & l & l0 & t & t0 & b & -> & -> & HA & Hne & Hu & Hl & Hinv & Hw) Hm.
  pose proof (cv_A _ _ _ _ Hw Hl) as HA0.
  assert (Hr0 : cv_rel (add_abss [shr_ref l t :: A] p) (add_abss [A] p)).
  { exists p, A, l, l0, t, t0, false; split; [reflexivity | split; [reflexivity |]].
    split; [exact HA | split; [exact Hne | split; [exact Hu | split; [exact Hl | split; [discriminate | exact Hw]]]]]. }
  pose proof (le_sharp_state_wf _ _ (cv_le _ _ Hr0) Hw) as HwM.
  assert (HuM : sall (und l l0) (add_abss [A] p)).
  { intros y Hy; apply ab_vals in Hy as [Hy | Hy]; [exact (Hu _ Hy) | apply und_noloan; exact (HA0 y Hy)]. }
  assert (EM : add_abss [A] (Esb b l p) = Esb b l (add_abss [A] p)) by (destruct b; [symmetry; exact (ers_add_abss l [A] p HA0) | reflexivity]).
  assert (Hstep : exists m0', env_reorg (add_abss [A] p) m0' /\ m' = Esb b l m0').
  { rewrite EM in Hm; destruct b; cbn [Esb] in Hm |- *; [exact (ers_step _ _ _ _ Hne HuM HwM Hm) | exists m'; split; [exact Hm | reflexivity]]. }
  clear Hm; destruct Hstep as (m0' & Hm0 & ->).
  assert (HnoE : b = true -> ~ In (EEntry TShr l) (state_eps (add_abss [A] p))).
  { intros Eb Hc; apply (Hinv Eb); subst b; cbn [Esb]; rewrite <- (ers_add_abss l [A] p HA0); apply eps_ers_iff; [discriminate | exact Hc]. }
  assert (Hl0M : state_contains_shr_bor l0 (add_abss [A] p)).
  { apply eps_shr_bor, (Permutation_in _ (Permutation_sym (ab_eps _ _))), in_or_app; right; apply in_flat_map.
    exists (shr_ref l0 t0); split; [cbn; rewrite app_nil_r; exact HA | cbn; left; reflexivity]. }
  assert (Hwp : forall a e, In a (abs p) -> In e a -> elem_shape e)
    by (intros a e Ha He; apply (wf_abs _ Hw a e); [unfold add_abss; cbn [abs]; apply in_or_app; left; exact Ha | exact He]).
  assert (Hokp : abs_ok l l0 p).
  { intros a e Ha He; split; [exact (Hwp a e Ha He) |]; apply Hu; unfold state_vals; rewrite !in_app_iff; right; right; apply in_concat; exists a; split; assumption. }
  assert (Hsb : forall l', state_contains_shr_bor l' (add_abss [shr_ref l t :: A] p) -> l' = l \/ state_contains_shr_bor l' (add_abss [A] p)).
  { intros l' Hc; apply eps_shr_bor, (Permutation_in _ (cv_s_eps l t A p)), in_app_or in Hc as [Hc | [E | []]];
      [right; apply eps_shr_bor; exact Hc | left; injection E as E; symmetry; exact E]. }
  assert (Hsl : forall l', state_contains_shr_loan l' (add_abss [A] p) -> state_contains_shr_loan l' (add_abss [shr_ref l t :: A] p))
    by (intros l' Hc; apply shr_loan_eps, (Permutation_in _ (Permutation_sym (cv_s_eps l t A p))), in_or_app; left; apply shr_loan_eps; exact Hc).
  assert (Hnext : forall A' p', (forall e, In e A' -> In e A) -> In (shr_ref l0 t0) A' ->
     env_reorg (add_abss [shr_ref l t :: A] p) (add_abss [shr_ref l t :: A'] p') -> env_reorg (add_abss [A] p) (add_abss [A'] p') ->
     exists s', runs (add_abss [shr_ref l t :: A] p) s' /\
       ((exists m'', cv_rel s' m'' /\ padded_star m'' (Esb b l (add_abss [A'] p'))) \/ answers s' (Esb b l (add_abss [A'] p')))).
  { intros A' p' Hsub HA' Hs Hm'; exists (add_abss [shr_ref l t :: A'] p'); split; [apply rt_step; exact Hs | left].
    pose proof (env_reorg_state_wf _ _ Hs Hw) as Hw'.
    assert (HA0' : forall e, In e (concat [A']) -> ~ In (ELoan TShr l) (val_eps e))
      by (intros e He; apply HA0; cbn [concat] in *; rewrite app_nil_r in *; exact (Hsub _ He)).
    assert (Hl' : In (ELoan TShr l) (state_eps p')).
    { assert (H1 : In (ELoan TShr l) (state_eps (add_abss [shr_ref l t :: A] p)))
        by (apply (Permutation_in _ (Permutation_sym (cv_s_eps _ _ _ _))), in_or_app; left; apply (Permutation_in _ (Permutation_sym (ab_eps _ _))), in_or_app; left; exact Hl).
      assert (H2 : In (EEntry TShr l) (state_eps (add_abss [shr_ref l t :: A] p)))
        by (apply (Permutation_in _ (Permutation_sym (cv_s_eps _ _ _ _))), in_or_app; right; left; reflexivity).
      pose proof (eps_keep_loan _ _ _ Hs H1 H2) as H3.
      apply (Permutation_in _ (cv_s_eps _ _ _ _)), in_app_or in H3 as [H3 | [E | []]]; [| discriminate E].
      apply (Permutation_in _ (ab_eps _ _)), in_app_or in H3 as [H3 | H3]; [exact H3 | exfalso].
      apply in_flat_map in H3 as (e & He & Hi); exact (HA0' e He Hi). }
    exists (add_abss [A'] (Esb b l p')); split.
    - exists p', A', l, l0, t, t0, b; split; [reflexivity | split; [reflexivity |]].
      split; [exact HA' | split; [exact Hne | split; [| split; [exact Hl' | split; [| exact Hw']]]]].
      + intros y Hy; apply (env_reorg_und l l0 _ _ Hm' HuM Hl0M); apply ab_vals; left; exact Hy.
      + intros -> Hc; cbn [Esb] in Hc; rewrite <- (ers_add_abss l [A'] p' HA0') in Hc; apply eps_ers_iff in Hc; [| discriminate].
        destruct (env_reorg_eps _ _ Hm') as (X & HP & _); apply (HnoE eq_refl), (Permutation_in _ HP), in_or_app; left; exact Hc.
    - destruct b; cbn [Esb]; [rewrite (ers_add_abss l [A'] p' HA0') |]; apply rt_refl. }
  pose proof Hm0 as Hm1; remember (add_abss [A] p) as m0 eqn:Em.
  destruct Hm0 as [l' w pi o o' Hnb Hg | o o' fea l' u Hnbv Hna Hb Hlo Hup
                 | o o1 o2 fea owner l' w t' Hnbv Hna Hb Hnl Hup Hg | o o' pi tb bc Hf Had Hup
                 | x res hd tl an fr He]; try subst o.
  (* ReorgEndShrLoan *)
  - pose proof (give_back_applies _ _ _ _ _ Hg) as Hf.
    destruct (ab_fp_inv _ _ _ _ Hf) as [(j & i & X & e & Epi & Hj & Hi & Hde) | [Hnt Hf']].
    + destruct j as [| j]; [| destruct j; discriminate Hj]; injection Hj as <-.
      destruct (elem_loan_at _ _ _ (wf_abs _ HwM A e ltac:(unfold add_abss; cbn [abs]; apply in_or_app; right; left; reflexivity) (nth_error_In _ _ Hi)) Hde
                  (or_introl (ex_intro _ l' (ex_intro _ w eq_refl)))) as [Ed <-].
      destruct pi as [va d]; cbn [fst snd] in Epi, Ed; subst va d; rewrite Nat.add_0_r in *.
      destruct (ab_give_back_tail [A] p 0 i (VShrLoan l' w) w o') as (X1 & Hj1 & Hi1 & Hw0 & ->); [rewrite Nat.add_0_r; exact Hg |].
      injection Hj1 as <-; cbn [list_set] in *.
      assert (Hne' : l' <> l) by (intros ->; apply (HA0 (VShrLoan l w)); [cbn; rewrite app_nil_r; exact (nth_error_In _ _ Hi) | left; reflexivity]).
      apply (Hnext (remove_nth i A) p); [intros y Hy; exact (in_remove_nth _ _ _ Hy) | apply (remove_nth_In _ _ _ _ Hi HA); discriminate | | exact Hm1].
      apply (ReorgEndShrLoan l' w (InAbs (length (abs p) + 0) (S i), []) _ _); [|].
      * intro Hc; destruct (Hsb _ Hc) as [E | Hc']; [exact (Hne' E) | exact (Hnb Hc')].
      * exact (ab_give_elem [shr_ref l t :: A] p 0 (shr_ref l t :: A) (S i) _ w eq_refl Hi Hw0).
    + destruct (ab_give_back _ _ _ _ _ _ Hnt Hg) as (p' & Hg' & ->).
      destruct (Nat.eq_dec l' l) as [-> | Hne'].
      * exists (add_abss [shr_ref l t :: A] p); split; [apply rt_refl | left].
        exists (add_abss [A] (ers l p)); split.
        -- exists p, A, l, l0, t, t0, true; split; [reflexivity | split; [reflexivity |]].
           split; [exact HA | split; [exact Hne | split; [exact Hu | split; [exact Hl | split; [| exact Hw]]]]].
           intros _ Hc; rewrite <- (ers_add_abss l [A] p HA0) in Hc; apply eps_ers_iff in Hc; [| discriminate].
           exact (Hnb (proj2 (eps_shr_bor _ _) Hc)).
        -- assert (Hcp : cnt (ELoan TShr l) (state_eps p) = 1).
           { pose proof (proj1 (perm_cnt _ _) (ab_eps [A] p) (ELoan TShr l)) as C; rewrite cnt_app, (cv_cnt _ _ _ _ Hw Hl) in C.
             assert (C0 : cnt (ELoan TShr l) (flat_map val_eps (concat [A])) = 0).
             { apply (count_occ_not_In ep_eq_dec); intro Hc; apply in_flat_map in Hc as (e & He & Hi); exact (HA0 e He Hi). }
             lia. }
           destruct pi as [va d].
           destruct (gb_inv _ _ _ _ _ Hg') as [[_ Hup'] | (r & i & A1 & E & _ & _ & _ & _)];
             [| injection E as -> ->; exfalso; exact (loan_va _ _ _ _ _ _ Hne Hokp Hf' r i eq_refl)].
           apply state_updates_write in Hup' as [_ ->].
           rewrite <- (ers_unique _ _ _ _ _ Hf' Hcp).
           destruct b; cbn [Esb]; [rewrite (ers_add_abss l [A] _ HA0), (ers_id l (ers l p) (ers_no_loan l p)) |]; apply rt_refl.
      * apply (Hnext A p'); [tauto | exact HA | | exact Hm1].
        apply (ReorgEndShrLoan l' w pi _ _); [| exact (ab_up_give_back _ _ _ _ _ _ Hg')].
        intro Hc; destruct (Hsb _ Hc) as [E | Hc']; [exact (Hne' E) | exact (Hnb Hc')].
  (* ReorgEndShrEntry *)
  - destruct (ab_fea_inv _ _ _ _ Hb) as [Htl | [Hnt Hb']]; [exfalso; exact (Hna (not_abs_tail _ _ _ Htl)) |].
    destruct (ab_updates_entry _ _ _ _ _ Hnt Hup) as (p' & Hup' & ->).
    apply (Hnext A p'); [tauto | exact HA | | exact Hm1].
    exact (ReorgEndShrEntry _ _ fea l' u Hnbv Hna (ab_fea _ _ _ _ Hb') (Hsl _ Hlo) (ab_up_updates_entry _ _ _ _ _ Hup')).
  (* ReorgEndMutEntry *)
  - destruct (ab_fea_inv _ _ _ _ Hb) as [Htl | [Hnt Hb']]; [exfalso; exact (Hna (not_abs_tail _ _ _ Htl)) |].
    destruct (ab_updates_entry _ _ _ _ _ Hnt Hup) as (p2 & Hup' & ->).
    destruct (ab_fp_inv _ _ _ _ (give_back_applies _ _ _ _ _ Hg)) as [(j & i & X & e & Eo & Hj & Hi & Hde) | [Hneo Ho']].
    + destruct j as [| j]; [| destruct j; discriminate Hj]; injection Hj as <-.
      destruct (elem_loan_at _ _ _ (wf_abs _ HwM A e ltac:(unfold add_abss; cbn [abs]; apply in_or_app; right; left; reflexivity) (nth_error_In _ _ Hi)) Hde
                  (or_intror (ex_intro _ l' (ex_intro _ t' eq_refl)))) as [Ed <-].
      destruct owner as [va d]; cbn [fst snd] in Eo, Ed; subst va d; rewrite Nat.add_0_r in *.
      destruct (ab_give_back_tail [A] p2 0 i (VMutLoan l' t') w o2) as (X1 & Hj1 & Hi1 & Hw0 & ->); [rewrite Nat.add_0_r; exact Hg |].
      injection Hj1 as <-; cbn [list_set] in *.
      apply (Hnext (remove_nth i A) p2); [intros y Hy; exact (in_remove_nth _ _ _ Hy) | apply (remove_nth_In _ _ _ _ Hi HA); discriminate | | exact Hm1].
      exact (ReorgEndMutEntry _ (add_abss [shr_ref l t :: A] p2) _ fea (InAbs (length (abs p2) + 0) (S i), []) l' w t' Hnbv Hna (ab_fea _ _ _ _ Hb') Hnl
               (ab_up_updates_entry _ _ _ _ _ Hup') (ab_give_elem [shr_ref l t :: A] p2 0 (shr_ref l t :: A) (S i) _ w eq_refl Hi Hw0)).
    + destruct (ab_give_back _ _ _ _ _ _ Hneo Hg) as (p3 & Hg' & ->).
      apply (Hnext A p3); [tauto | exact HA | | exact Hm1].
      exact (ReorgEndMutEntry _ _ _ fea owner l' w t' Hnbv Hna (ab_fea _ _ _ _ Hb') Hnl (ab_up_updates_entry _ _ _ _ _ Hup') (ab_up_give_back _ _ _ _ _ _ Hg')).
  (* ReorgDropDead *)
  - destruct (ab_fp_inv _ _ _ _ Hf) as [(j & i & X & e & Epi & Hj & Hi & Hde) | [Hnt Hf']].
    + exfalso; assert (HeA : In e (concat [A])) by (apply in_concat; exists X; split; [exact (nth_error_In _ _ Hj) | exact (nth_error_In _ _ Hi)]).
      apply (elem_no_dead e (snd pi) tb bc); [| | exact Hde | exact Had].
      * apply (wf_abs _ HwM X e); [unfold add_abss; cbn [abs]; apply in_or_app; right; exact (nth_error_In _ _ Hj) | exact (nth_error_In _ _ Hi)].
      * exact (wf_bots _ HwM _ (proj2 (ab_vals _ _ _) (or_intror HeA))).
    + destruct (ab_updates _ _ _ _ _ Hnt Hup) as (p' & Hup' & ->).
      apply (Hnext A p'); [tauto | exact HA | exact (ReorgDropDead _ _ pi tb bc (ab_fp _ _ _ _ Hf') Had (ab_up_updates _ _ _ _ _ Hup')) | exact Hm1].
  (* ReorgEndAbstraction *)
  - destruct p as [pf pa pb]; unfold add_abss in Em; cbn [frames anons abs] in Em; injection Em as E1 E2 E3; subst fr an.
    destruct (app_last_cases _ _ _ _ _ E3) as [(<- & -> & ->) | (tl' & -> & ->)].
    + destruct (cv_escape pf pa hd A l l0 t b res Hne Hokp Hl HnoE Hw He) as (s' & Hs & Ha).
      exists s'; split; [exact Hs | right; rewrite app_nil_r; exact Ha].
    + assert (Hm2 : env_reorg {| frames := pf; anons := pa; abs := hd ++ [x] ++ tl' ++ [A] |} (add_abss [A] {| frames := pf; anons := res ++ pa; abs := hd ++ tl' |}))
        by (unfold add_abss; cbn [frames anons abs]; rewrite <- !app_assoc; exact Hm1).
      assert (Hs : env_reorg (add_abss [shr_ref l t :: A] {| frames := pf; anons := pa; abs := hd ++ [x] ++ tl' |})
                             (add_abss [shr_ref l t :: A] {| frames := pf; anons := res ++ pa; abs := hd ++ tl' |}))
        by (unfold add_abss; cbn [frames anons abs]; rewrite <- !app_assoc; exact (ReorgEndAbstraction _ _ _ _ _ _ He)).
      pose proof (Hnext A _ ltac:(tauto) HA Hs Hm2) as Hn.
      match goal with |- context [Esb b l ?X] =>
        replace X with (add_abss [A] {| frames := pf; anons := res ++ pa; abs := hd ++ tl' |}) by (unfold add_abss; cbn [frames anons abs]; rewrite <- app_assoc; reflexivity) end.
      exact Hn.
Qed.

Lemma cv_answers s m : cv_rel s m -> answers s m.
Proof. exact (rule_answers cv_rel cv_le cv_step s m). Qed.

(** * From [abs_covers] *)

Lemma cnt_at o fp x e : fp_applies fp o x -> cnt e (val_eps x) <= cnt e (state_eps o).
Proof.
  intro Hf; destruct (state_updates_exists fp o x (VBot (ty_of x)) Hf eq_refl) as (o' & Hu).
  pose proof (proj1 (perm_cnt _ _) (state_updates_eps_at _ _ _ _ _ Hu Hf) e) as C; rewrite !cnt_app in C.
  change (cnt e (val_eps (VBot (ty_of x)))) with 0 in C; lia.
Qed.

Lemma loan_twice l s u1 u2 : dp_applies s (VShrLoan l u1) (VShrLoan l u2) -> s <> [] -> 2 <= cnt (ELoan TShr l) (val_eps (VShrLoan l u1)).
Proof.
  intros Hs Hn; destruct s as [| seg s]; [contradiction |]; inversion Hs as [| | | | | ? ? ? ? Hd |]; subst.
  destruct (dp_eps _ _ _ Hd) as (rest & P); pose proof (proj1 (perm_cnt _ _) P (ELoan TShr l)) as C; cbn [val_eps] in C |- *.
  rewrite cnt_app, cnt_cons, cnt_same in C; rewrite cnt_cons, cnt_same; lia.
Qed.

Lemma shr_pos o p1 p2 l u1 u2 : cnt (ELoan TShr l) (state_eps o) <= 1 ->
  fp_applies p1 o (VShrLoan l u1) -> fp_applies p2 o (VShrLoan l u2) -> p1 = p2.
Proof.
  intros Hc H1 H2.
  assert (Hnest : forall va d s x y, fp_applies (va, d) o (VShrLoan l x) -> fp_applies (va, d ++ s) o (VShrLoan l y) -> s = []).
  { intros va d s x y Hx (r' & Hg' & Hd'); pose proof Hx as (r & Hg & Hd); cbn [fst snd] in *; rewrite Hg in Hg'; injection Hg' as <-.
    destruct s as [| seg s]; [reflexivity | exfalso].
    destruct (dp_applies_split _ _ _ _ Hd') as (z & Hz & Hz'); rewrite (dp_applies_det _ _ _ _ Hz Hd) in Hz'.
    pose proof (loan_twice _ _ _ _ Hz' ltac:(discriminate)) as C2; pose proof (cnt_at _ _ _ (ELoan TShr l) Hx) as C3; lia. }
  destruct p1 as [va1 d1], p2 as [va2 d2].
  destruct (val_addr_eq_dec va1 va2) as [<- | Hva].
  - destruct (dp_cases d1 d2) as [(s & ->) | [(seg & s & ->) | Hdis]].
    + rewrite (Hnest _ _ _ _ _ H1 H2), app_nil_r; reflexivity.
    + pose proof (Hnest _ _ _ _ _ H2 H1) as E; discriminate E.
    + exfalso; destruct (state_updates_exists (va1, d2) o _ (VBot (ty_of (VShrLoan l u2))) H2 eq_refl) as (o' & Hu).
      pose proof (state_updates_disjoint (va1, d1) (va1, d2) _ _ _ _ (fp_disjoint_app va1 [] d1 d2 Hdis) Hu H1) as H1'.
      pose proof (proj1 (perm_cnt _ _) (state_updates_eps_at _ _ _ _ _ Hu H2) (ELoan TShr l)) as C; cbn [val_eps] in C.
      rewrite !cnt_app, cnt_cons, cnt_same in C; change (cnt (ELoan TShr l) []) with 0 in C.
      pose proof (cnt_at _ _ _ (ELoan TShr l) H1') as C1; cbn [val_eps] in C1; rewrite cnt_cons, cnt_same in C1; lia.
  - exfalso; destruct (state_updates_exists (va2, d2) o _ (VBot (ty_of (VShrLoan l u2))) H2 eq_refl) as (o' & Hu).
    assert (Hd : fp_disjoint (va1, d1) (va2, d2)) by (intros [[E _] | [E _]]; cbn in E; [exact (Hva E) | exact (Hva (eq_sym E))]).
    pose proof (state_updates_disjoint _ _ _ _ _ _ Hd Hu H1) as H1'.
    pose proof (proj1 (perm_cnt _ _) (state_updates_eps_at _ _ _ _ _ Hu H2) (ELoan TShr l)) as C; cbn [val_eps] in C.
    rewrite !cnt_app, cnt_cons, cnt_same in C; change (cnt (ELoan TShr l) []) with 0 in C.
    pose proof (cnt_at _ _ _ (ELoan TShr l) H1') as C1; cbn [val_eps] in C1; rewrite cnt_cons, cnt_same in C1; lia.
Qed.

Lemma und_of_paths l l0 : forall w, (forall d u, dp_applies d w (VShrLoan l u) -> crosses l0 d w) -> und l l0 w.
Proof.
  set (P := fun w => (forall d u, dp_applies d w (VShrLoan l u) -> crosses l0 d w) -> und l l0 w).
  apply (val_ind_mut P (fun b => match b with BMut _ c => P c | _ => True end)
                       (fun bc => forall q b, vp_applies q bc b -> match b with BMut _ c => P c | _ => True end)); unfold P; cbn [und].
  all: try (intros; exact I).
  - intros a IHa b IHb H; split; [apply IHa | apply IHb]; intros d u Hd;
      [refine (crosses_down _ _ _ _ _ (H _ _ (DPPair0 _ _ _ _ Hd)) (DPPair0 _ _ _ _ (DPNil _)) _)
      | refine (crosses_down _ _ _ _ _ (H _ _ (DPPair1 _ _ _ _ Hd)) (DPPair1 _ _ _ _ (DPNil _)) _)]; intros y E; discriminate E.
  - intros a IHa t H; apply IHa; intros d u Hd.
    refine (crosses_down _ _ _ _ _ (H _ _ (DPLeft _ _ _ _ Hd)) (DPLeft _ _ _ _ (DPNil _)) _); intros y E; discriminate E.
  - intros t a IHa H; apply IHa; intros d u Hd.
    refine (crosses_down _ _ _ _ _ (H _ _ (DPRight _ _ _ _ Hd)) (DPRight _ _ _ _ (DPNil _)) _); intros y E; discriminate E.
  - intros l' a IHa H; destruct (Nat.eqb_spec l' l0) as [-> | Hne]; [exact I |]; split.
    + intros ->; destruct (H [] a (DPNil _)) as (d1 & d2 & y & E & _); destruct d1; discriminate E.
    + apply IHa; intros d u Hd.
      refine (crosses_down _ _ _ _ _ (H _ _ (DPUnloan _ _ _ _ Hd)) (DPUnloan _ _ _ _ (DPNil _)) _); intros y E; injection E as E _; exact (Hne E).
  - intros t bc IH H.
    assert (Hb : forall q b, vp_applies q bc b -> match b with BMut _ c => und l l0 c | _ => True end).
    { intros q [l' c | l' u | k] Hv; try exact I; apply (IH _ _ Hv); intros d u Hd.
      refine (crosses_down _ _ _ _ _ (H _ _ (DPUnbor _ _ _ _ _ _ _ Hv Hd)) (DPUnbor _ _ _ _ _ _ _ Hv (DPNil _)) _); intros y E; discriminate E. }
    destruct bc as [q b | b0 b1]; [exact (Hb q b (EntrySingle _ _)) | split; [exact (Hb VP0 b0 (EntryDouble0 _ _)) | exact (Hb VP1 b1 (EntryDouble1 _ _))]].
  - intros l' c IHc; exact IHc.
  - intros q0 b IHb q b' Hv; inversion Hv; subst; exact IHb.
  - intros b0 IH0 b1 IH1 q b Hv; inversion Hv; subst; assumption.
Qed.

Lemma covered_drop_answers frame anons' abs_tl a l t :
  state_wf {| frames := frame; anons := anons'; abs := (VBorrow t (SingleBorrow VPEpsilon (BShared l t)) :: a) :: abs_tl |} ->
  abs_covers {| frames := frame; anons := anons'; abs := a :: abs_tl |} a l ->
  answers {| frames := frame; anons := anons'; abs := (VBorrow t (SingleBorrow VPEpsilon (BShared l t)) :: a) :: abs_tl |}
          {| frames := frame; anons := anons'; abs := a :: abs_tl |}.
Proof.
  intros Hw [l0 t0 v Ha ((va & d) & Hf) (dl & u & Hli)].
  set (p := {| frames := frame; anons := anons'; abs := abs_tl |}).
  assert (R1 : reorder {| frames := frame; anons := anons'; abs := (shr_ref l t :: a) :: abs_tl |} (add_abss [shr_ref l t :: a] p))
    by (apply reorder_abs, Permutation_cons_append).
  assert (R2 : reorder (add_abss [a] p) {| frames := frame; anons := anons'; abs := a :: abs_tl |})
    by (apply reorder_abs, Permutation_sym, Permutation_cons_append).
  pose proof (le_sharp_state_wf _ _ (reorder_le _ _ R1) Hw) as Hw'.
  apply (ans_reorder _ _ _ R1), (answers_trans _ (add_abss [a] p)); [| intro out; apply padded_runs; exists (add_abss [a] p); split; [apply pad_refl | exact R2]].
  assert (Hva : forall r i, va <> InAbs r i).
  { intros r i ->; destruct Hf as (y & Hg & Hd); cbn [fst snd] in *; cbn in Hg; unfold get_abs in Hg; cbn [abs] in Hg.
    match type of Hg with context [match ?x with _ => _ end] => destruct x as [X |] eqn:EX; [| discriminate] end.
    assert (He : elem_shape y).
    { apply (wf_abs _ Hw (match r with 0 => shr_ref l t :: a | _ => X end) y).
      - destruct r as [| r]; cbn in EX |- *; [left; reflexivity | right; exact (nth_error_In _ _ EX)].
      - destruct r as [| r]; cbn in EX; [injection EX as <-; right; exact (nth_error_In _ _ Hg) | exact (nth_error_In _ _ Hg)]. }
    destruct (elem_loan_at _ _ _ He Hd (or_introl (ex_intro _ l0 (ex_intro _ v eq_refl)))) as [_ <-].
    inversion He as [| ? ? Hc | |]; subst; exact (nolocs_loan _ _ _ Hc Hli (or_introl (ex_intro _ l (ex_intro _ u eq_refl)))). }
  assert (Hf0 : fp_applies (va, d) p (VShrLoan l0 v)).
  { destruct Hf as (y & Hg & Hd); exists y; split; [| exact Hd]; cbn [fst] in *.
    destruct va as [n x | n | r i]; [exact Hg | exact Hg | exfalso; exact (Hva _ _ eq_refl)]. }
  assert (Hfl : fp_applies (va, d ++ PiUnloan :: dl) p (VShrLoan l u))
    by (destruct Hf0 as (y & Hg & Hd); exists y; split; [exact Hg | exact (dp_applies_app _ _ _ _ _ Hd (DPUnloan _ _ _ _ Hli))]).
  assert (Hcnt : forall l', cnt (ELoan TShr l') (state_eps p) <= 1).
  { intro l'; pose proof (cnt_loan_le _ TShr l' (own_loans _ (own_of_wf _ Hw'))) as C.
    rewrite (proj1 (perm_cnt _ _) (ab_eps _ _)), cnt_app in C; lia. }
  apply cv_answers; exists p, a, l, l0, t, t0, false; split; [reflexivity | split; [reflexivity |]].
  split; [exact Ha |].
  assert (Hne : l <> l0).
  { intros ->; pose proof (shr_pos _ _ _ _ _ _ (Hcnt l0) Hf0 Hfl) as E; injection E as E.
    apply (f_equal (@length _)) in E; rewrite length_app in E; cbn in E; lia. }
  split; [exact Hne | split; [| split; [exact (at_state_eps _ _ _ (ELoan TShr l) Hfl (IsShrLoan_ _ _)) | split; [discriminate | exact Hw']]]].
  intros w Hwv; apply und_of_paths; intros d' u' Hd'.
  destruct (state_vals_va _ _ Hwv) as (va' & Hg').
  assert (Hf' : fp_applies (va', d') p (VShrLoan l u')) by (exists w; split; assumption).
  pose proof (shr_pos _ _ _ _ _ _ (Hcnt l) Hf' Hfl) as E; injection E as -> ->.
  destruct Hf0 as (y & Hg & Hd); cbn [fst snd] in *; rewrite Hg in Hg'; injection Hg' as <-.
  exists d, dl, v; split; [reflexivity | exact Hd].
Qed.
