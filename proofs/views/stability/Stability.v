(*! A views LLBC+ run from an embedded concrete state is a concrete views
    run, as vanilla's [llbc_stability] (proofs/vanilla/stability/Stability.v). *)

From Stdlib Require Import List Lia Relations.Relation_Operators.
Require Import Mechanization.semantics.views.combined.PlusSemantics.
Require Import Mechanization.semantics.common.data.Base Mechanization.proofs.common.lib Mechanization.proofs.common.operations.CommonOperations.
Require Import Mechanization.proofs.views.spec.Translation.
Require Import Mechanization.proofs.views.combined.PlusSemantics.
Require Mechanization.semantics.views.concrete.operations.ValueOperations.
Require Mechanization.semantics.views.concrete.ConcreteSemantics.
Require Import Mechanization.proofs.views.combined.FreshLabel.
Module CVP := Mechanization.semantics.views.concrete.operations.ValueOperations.
Module BCSem := Mechanization.semantics.views.concrete.ConcreteSemantics.
Module BCSemData := Mechanization.semantics.views.concrete.data.SemanticsData.
Import ListNotations.

(** * Values *)

Lemma to_combined_bot_of t : to_combined_v (CVP.bot_of t) = bot_of t.
Proof. induction t; simpl; try reflexivity; rewrite IHt1, IHt2; reflexivity. Qed.

Lemma entry_mode_to b : entry_mode (to_combined_e b) = CVP.entry_mode b.
Proof. destruct b; reflexivity. Qed.

Lemma view_of_to bc : view_of (to_combined_c bc) = CVP.view_of bc.
Proof. destruct bc; simpl; rewrite ?entry_mode_to; reflexivity. Qed.

Lemma ty_of_to v : ty_of (to_combined_v v) = CVP.ty_of v.
Proof. induction v; simpl; rewrite ?view_of_to; congruence. Qed.

Lemma entry_content_to b : entry_content (to_combined_e b) = to_combined_v (CVP.entry_content b).
Proof. destruct b; reflexivity. Qed.

Lemma all_dead_to bc : all_dead (to_combined_c bc) = CVP.all_dead bc.
Proof. destruct bc as [q b | b0 b1]; [destruct b | destruct b0, b1]; reflexivity. Qed.

Lemma has_outer_loan_b_to v : has_outer_loan_b (to_combined_v v) = CVP.has_outer_loan_b v.
Proof. induction v; simpl; congruence. Qed.

Lemma to_combined_v_inj v : forall v', to_combined_v v = to_combined_v v' -> v = v'.
Proof.
  induction v using BCV.val_ind_mut with
    (P0 := fun b => forall b', to_combined_e b = to_combined_e b' -> b = b')
    (P1 := fun c => forall c', to_combined_c c = to_combined_c c' -> c = c');
    intros [] E; simpl in E; try discriminate; try reflexivity; injection E; intros; subst; f_equal; auto.
Qed.

Lemma vp_applies_to q bc b : CVP.vp_applies q bc b -> vp_applies q (to_combined_c bc) (to_combined_e b).
Proof. destruct 1; constructor. Qed.

Lemma vp_applies_of q bc b :
  vp_applies q (to_combined_c bc) b -> exists b', b = to_combined_e b' /\ CVP.vp_applies q bc b'.
Proof. destruct bc; simpl; inversion 1; subst; eexists; (split; [reflexivity | constructor]). Qed.

Lemma dp_applies_to dp v u :
  CVP.dp_applies dp v u -> dp_applies dp (to_combined_v v) (to_combined_v u).
Proof.
  induction 1; simpl; try (econstructor; eassumption).
  eapply DPUnbor; [exact (vp_applies_to _ _ _ H) | exact IHdp_applies].
Qed.

Lemma dp_applies_of dp v u :
  dp_applies dp (to_combined_v v) u -> exists u', u = to_combined_v u' /\ CVP.dp_applies dp v u'.
Proof.
  remember (to_combined_v v) as w eqn:E; intro H; revert v E.
  induction H; intros v' E.
  1: subst; exists v'; split; [reflexivity | constructor].
  all: destruct v'; simpl in E; try discriminate; injection E; intros; subst.
  all: try (destruct (IHdp_applies _ eq_refl) as (u' & -> & Hu);
            eexists; split; [reflexivity | econstructor; exact Hu]).
  destruct (vp_applies_of _ _ _ H) as ([l' w | |] & Eb & Hq); simpl in Eb; try discriminate.
  injection Eb; intros; subst.
  destruct (IHdp_applies _ eq_refl) as (u' & -> & Hu).
  eexists; split; [reflexivity | econstructor; eassumption].
Qed.

Lemma dea_applies_of dea v b :
  dea_applies dea (to_combined_v v) b -> exists b', b = to_combined_e b' /\ CVP.dea_applies dea v b'.
Proof.
  intros (t & bc & Hd & Hq).
  destruct (dp_applies_of _ _ _ Hd) as (u & Eu & Hu).
  destruct u; simpl in Eu; try discriminate; injection Eu; intros; subst.
  destruct (vp_applies_of _ _ _ Hq) as (b' & -> & Hb).
  exists b'; split; [reflexivity | exists t0, b0; split; assumption].
Qed.

Lemma no_bottoms_of v : no_bottoms (to_combined_v v) -> CVP.no_bottoms v.
Proof.
  intros H [(dp & t & Hd) | (dp & t & bc & Hd & q & k & Hq)]; apply H; [left | right].
  - exists dp, t; exact (dp_applies_to _ _ _ Hd).
  - exists dp, t, (to_combined_c bc); split;
      [exact (dp_applies_to _ _ _ Hd) | exists q, k; exact (vp_applies_to _ _ _ Hq)].
Qed.

Lemma no_mut_loans_of v : no_mut_loans (to_combined_v v) -> CVP.no_mut_loans v.
Proof. intros H (dp & l & t & Hd); apply H; exists dp, l, t; exact (dp_applies_to _ _ _ Hd). Qed.

Lemma no_loans_of v : no_loans (to_combined_v v) -> CVP.no_loans v.
Proof.
  intros [Hm Hs]; split.
  - intros (dp & l & t & Hd); apply Hm; exists dp, l, t; exact (dp_applies_to _ _ _ Hd).
  - intros (dp & l & w & Hd); apply Hs; exists dp, l, (to_combined_v w); exact (dp_applies_to _ _ _ Hd).
Qed.

Lemma has_outer_loan_of v : ~ has_outer_loan (to_combined_v v) -> ~ CVP.has_outer_loan v.
Proof. unfold has_outer_loan, CVP.has_outer_loan; rewrite has_outer_loan_b_to; exact id. Qed.

Lemma has_shr_entry_to l v : CVP.has_shr_entry l v -> has_shr_entry l (to_combined_v v).
Proof. destruct 1; econstructor; exact (vp_applies_to _ _ _ H). Qed.

Lemma is_borrow_loan_to l v : CVP.is_borrow_loan l v -> is_borrow_loan l (to_combined_v v).
Proof.
  destruct 1 as [l v H | l v H | l t | l v].
  - apply IsMutEntry; destruct H; econstructor; exact (vp_applies_to _ _ _ H).
  - apply IsShrEntry, has_shr_entry_to; exact H.
  - apply IsMutLoan.
  - apply IsShrLoan.
Qed.

Lemma to_combined_v_not_sym v t : to_combined_v v <> VSymbolic t.
Proof. destruct v; discriminate. Qed.

Lemma to_combined_v_not_shr_sym v l t : to_combined_v v <> VShrLoan l (VSymbolic t).
Proof. destruct v; simpl; intro E; try discriminate; injection E; intros; exact (to_combined_v_not_sym _ _ H). Qed.

Lemma left_inv vb v t : to_combined_v vb = VLeft v t -> exists x, vb = BCV.VLeft x t.
Proof. destruct vb; simpl; intro E; try discriminate; injection E; intros; subst; eexists; reflexivity. Qed.

Lemma right_inv vb v t : to_combined_v vb = VRight t v -> exists x, vb = BCV.VRight t x.
Proof. destruct vb; simpl; intro E; try discriminate; injection E; intros; subst; eexists; reflexivity. Qed.

Lemma shr_loan_inv vb l v : to_combined_v vb = VShrLoan l v -> exists x, vb = BCV.VShrLoan l x /\ to_combined_v x = v.
Proof. destruct vb; simpl; intro E; try discriminate; injection E; intros; subst; eexists; split; reflexivity. Qed.

(** * A fresh label *)

Fixpoint vmax (v : BCV.val) : nat :=
  match v with
  | BCV.VPair a b => Nat.max (vmax a) (vmax b)
  | BCV.VLeft a _ | BCV.VRight _ a => vmax a
  | BCV.VMutLoan l _ => l
  | BCV.VShrLoan l a => Nat.max l (vmax a)
  | BCV.VBorrow _ bc => cmax bc
  | _ => 0
  end
with emax (b : BCV.borrow_entry) : nat :=
  match b with
  | BCV.BMut l v => Nat.max l (vmax v)
  | BCV.BShared l _ => l
  | BCV.BDead _ => 0
  end
with cmax (bc : BCV.borrow_content) : nat :=
  match bc with
  | BCV.SingleBorrow _ b => emax b
  | BCV.DoubleBorrow b0 b1 => Nat.max (emax b0) (emax b1)
  end.

Lemma vp_applies_max q bc b : CVP.vp_applies q bc b -> emax b <= cmax bc.
Proof. destruct 1; simpl; lia. Qed.

Lemma dp_applies_max dp v u : CVP.dp_applies dp v u -> vmax u <= vmax v.
Proof.
  induction 1; simpl; try lia.
  pose proof (vp_applies_max _ _ _ H) as Hm; simpl in Hm; lia.
Qed.

Lemma is_borrow_loan_max l v : CVP.is_borrow_loan l v -> l <= vmax v.
Proof.
  destruct 1 as [l v H | l v H | l t | l v].
  - destruct H as [l t bc q v H]; pose proof (vp_applies_max _ _ _ H) as Hm; simpl in *; lia.
  - destruct H as [l t bc q u H]; pose proof (vp_applies_max _ _ _ H) as Hm; simpl in *; lia.
  - simpl; lia.
  - simpl; lia.
Qed.

Definition state_vals_bc (o : BCState.state) : list BCV.val :=
  flat_map (fun f => [BCState.locv f; BCState.inv f; BCState.retv f]) (BCState.frames o) ++ BCState.anons o.

Lemma get_va_max va o v :
  BCSem.state_get_va va o = Some v -> vmax v <= list_max (map vmax (state_vals_bc o)).
Proof.
  intro H.
  assert (Hin : In v (state_vals_bc o)).
  { unfold state_vals_bc; destruct va as [n x | n]; simpl in H.
    - destruct (nth_error (BCState.frames o) n) as [f |] eqn:Ef; simpl in H; [| discriminate].
      injection H as <-; apply in_or_app; left; apply in_flat_map; exists f.
      split; [exact (nth_error_In _ _ Ef) | destruct x; simpl; auto].
    - apply in_or_app; right; exact (nth_error_In _ _ H). }
  pose proof (proj1 (list_max_le (map vmax (state_vals_bc o)) _) (le_n _)) as Hall.
  rewrite Forall_forall in Hall; exact (Hall _ (in_map vmax _ _ Hin)).
Qed.

Lemma fresh_loc_exists_bc o : exists l, ~ BCSem.state_contains_loc l o.
Proof.
  exists (S (list_max (map vmax (state_vals_bc o)))); intro H.
  inversion H as [l fp v o' (bv & Hg & Hd) Hb]; subst.
  pose proof (get_va_max _ _ _ Hg); pose proof (dp_applies_max _ _ _ Hd);
    pose proof (is_borrow_loan_max _ _ Hb); lia.
Qed.

(** * States *)

Definition to_va (va : BCSemData.val_addr) : val_addr :=
  match va with
  | BCSemData.Inframes n x => Inframes n x
  | BCSemData.Inanons n => Anon n
  end.

Definition to_fp (fp : BCSemData.full_path) : full_path := (to_va (fst fp), snd fp).

Definition to_fea (fea : BCSemData.full_entry_addr) : full_entry_addr := (to_va (fst fea), snd fea).

Lemma get_va_to va o :
  state_get_va (to_va va) (to_combined o) = option_map to_combined_v (BCSem.state_get_va va o).
Proof.
  destruct va as [n x | n]; unfold to_combined; simpl; rewrite nth_error_map; [| reflexivity].
  destruct (nth_error (BCState.frames o) n); [destruct x |]; reflexivity.
Qed.

Lemma state_get_to x o : state_get x (to_combined o) = option_map to_combined_v (BCSem.state_get x o).
Proof.
  unfold state_get, BCSem.state_get, to_combined; simpl.
  destruct (BCState.frames o); [reflexivity | destruct x; reflexivity].
Qed.

Lemma va_of va o v : state_get_va va (to_combined o) = Some v -> exists va', va = to_va va'.
Proof.
  destruct va as [n x | n | r i]; intro E.
  - exists (BCSemData.Inframes n x); reflexivity.
  - exists (BCSemData.Inanons n); reflexivity.
  - destruct r; simpl in E; discriminate.
Qed.

Lemma fp_applies_to fp o v :
  BCSem.fp_applies fp o v -> fp_applies (to_fp fp) (to_combined o) (to_combined_v v).
Proof.
  intros (b & Hg & Hd); exists (to_combined_v b); split; [| exact (dp_applies_to _ _ _ Hd)].
  cbn [to_fp fst]; rewrite get_va_to, Hg; reflexivity.
Qed.

Lemma fp_applies_at_of fp o v :
  fp_applies (to_fp fp) (to_combined o) v -> exists v', v = to_combined_v v' /\ BCSem.fp_applies fp o v'.
Proof.
  intros (bv & Hg & Hd); cbn [to_fp fst snd] in Hg, Hd.
  rewrite get_va_to in Hg; destruct (BCSem.state_get_va (fst fp) o) as [b |] eqn:Eb; simpl in Hg; [| discriminate].
  injection Hg as <-.
  destruct (dp_applies_of _ _ _ Hd) as (u & -> & Hu).
  exists u; split; [reflexivity | exists b; split; assumption].
Qed.

Lemma fp_applies_of fp o v :
  fp_applies fp (to_combined o) v ->
  exists fp' v', fp = to_fp fp' /\ v = to_combined_v v' /\ BCSem.fp_applies fp' o v'.
Proof.
  intro H; destruct fp as [va dp]; pose proof H as (bv & Hg & _); cbn [fst] in Hg.
  destruct (va_of _ _ _ Hg) as [va' ->].
  destruct (fp_applies_at_of (va', dp) o v H) as (v' & -> & Hv).
  exists (va', dp), v'; split; [reflexivity | split; [reflexivity | exact Hv]].
Qed.

Lemma fea_applies_of fea o b :
  fea_applies fea (to_combined o) b ->
  exists fea' b', fea = to_fea fea' /\ b = to_combined_e b' /\ BCSem.fea_applies fea' o b'.
Proof.
  intros (bv & Hg & Hd); destruct fea as [va dea]; cbn [fst snd] in Hg, Hd.
  destruct (va_of _ _ _ Hg) as [va' ->].
  rewrite get_va_to in Hg; destruct (BCSem.state_get_va va' o) as [w |] eqn:Ew; simpl in Hg; [| discriminate].
  injection Hg as <-.
  destruct (dea_applies_of _ _ _ Hd) as (b' & -> & Hb).
  exists (va', dea), b'; split; [reflexivity | split; [reflexivity | exists w; split; assumption]].
Qed.

Lemma not_contains_loc_of l o : ~ state_contains_loc l (to_combined o) -> ~ BCSem.state_contains_loc l o.
Proof.
  intros Hn Hc; apply Hn; inversion Hc as [? fp v ? Hfp Hb]; subst.
  exact (SCL _ _ _ _ (fp_applies_to _ _ _ Hfp) (is_borrow_loan_to _ _ Hb)).
Qed.

Lemma not_contains_shr_bor_of l o :
  ~ state_contains_shr_bor l (to_combined o) -> ~ BCSem.state_contains_shr_bor l o.
Proof.
  intros Hn Hc; apply Hn; inversion Hc as [? ? fp v Hfp Hb]; subst.
  exact (SCSB _ _ _ _ (fp_applies_to _ _ _ Hfp) (has_shr_entry_to _ _ Hb)).
Qed.

Lemma state_set_va_of va b' o o' :
  state_set_va (to_va va) (to_combined_v b') (to_combined o) o' ->
  exists ob, to_combined ob = o' /\ BCSem.state_set_va va b' o ob.
Proof.
  destruct o as [fr an]; destruct va as [n x | n]; intro H; unfold to_combined in H;
    cbn [BCState.frames BCState.anons to_va] in H; inversion H; subst.
  - match goal with Hn : nth_error _ _ = Some _ |- _ =>
      destruct (nth_error_map_inv _ _ _ _ Hn) as [f0 [Hf0 <-]] end.
    match goal with Hu : list_update _ _ _ _ |- _ =>
      replace (frame_set x (to_combined_v b') (to_combined_frame f0))
        with (to_combined_frame (BCSem.frame_set x b' f0)) in Hu by (destruct f0, x; reflexivity);
      destruct (list_update_map_inv _ _ _ _ _ Hu) as [lb [-> Hlb]] end.
    exists {| BCState.frames := lb; BCState.anons := an |}; split;
      [reflexivity | econstructor; [exact Hf0 | exact Hlb]].
  - match goal with Hu : list_update _ _ _ _ |- _ =>
      destruct (list_update_map_inv _ _ _ _ _ Hu) as [lb [-> Hlb]] end.
    exists {| BCState.frames := fr; BCState.anons := lb |}; split; [reflexivity | constructor; exact Hlb].
Qed.

Lemma borrow_updates_of q c b bc' :
  borrow_updates q (to_combined_c c) (to_combined_e b) bc' ->
  exists c', bc' = to_combined_c c' /\ CVP.borrow_updates q c b c'.
Proof. destruct c; simpl; inversion 1; subst; eexists; (split; [| constructor]); reflexivity. Qed.

Lemma val_updates_of dp v w v' :
  val_updates dp (to_combined_v v) (to_combined_v w) v' ->
  exists b', to_combined_v b' = v' /\ CVP.val_updates dp v w b'.
Proof.
  remember (to_combined_v v) as cv eqn:Ev; remember (to_combined_v w) as cw eqn:Ew.
  intro H; revert v Ev; induction H; intros b Eb; subst.
  1:{ exists w; split; [reflexivity |]; constructor; rewrite !ty_of_to in H; exact H. }
  all: destruct b; simpl in Eb; try discriminate; injection Eb; intros; subst.
  6:{ destruct (vp_applies_of _ _ _ H) as ([l' x | |] & Eb' & Hq); simpl in Eb'; try discriminate.
      injection Eb'; intros; subst.
      destruct (IHval_updates eq_refl _ eq_refl) as (y & <- & Hy).
      destruct (borrow_updates_of _ _ (BCV.BMut l' y) _ H1) as (c' & -> & Hc).
      exists (BCV.VBorrow t0 c'); split; [reflexivity | econstructor; eassumption]. }
  all: destruct (IHval_updates eq_refl _ eq_refl) as (q & <- & Hq);
       eexists; split; [| econstructor; exact Hq]; reflexivity.
Qed.

Lemma state_updates_of fp o w o' :
  state_updates (to_fp fp) (to_combined o) (to_combined_v w) o' ->
  exists ob, to_combined ob = o' /\ BCSem.state_updates fp o w ob.
Proof.
  intros (bv & bv' & Hg & Hu & Hs); cbn [to_fp fst snd] in *.
  rewrite get_va_to in Hg; destruct (BCSem.state_get_va (fst fp) o) as [b |] eqn:Eb; simpl in Hg; [| discriminate].
  injection Hg as <-.
  destruct (val_updates_of _ _ _ _ Hu) as (b' & <- & Hb').
  destruct (state_set_va_of _ _ _ _ Hs) as (ob & <- & Hob).
  exists ob; split; [reflexivity | exists b, b'; split; [exact Eb | split; assumption]].
Qed.

Lemma state_updates_entry_of fea o b' o' :
  state_updates_entry (to_fea fea) (to_combined o) (to_combined_e b') o' ->
  exists ob, to_combined ob = o' /\ BCSem.state_updates_entry fea o b' ob.
Proof.
  intros (bv & bv' & Hg & (t & bc & bc' & Hd & Hb & Hu) & Hs); cbn [to_fea fst snd] in *.
  rewrite get_va_to in Hg; destruct (BCSem.state_get_va (fst fea) o) as [b |] eqn:Eb; simpl in Hg; [| discriminate].
  injection Hg as <-.
  destruct (dp_applies_of _ _ _ Hd) as (u & Eu & Hd').
  destruct u; simpl in Eu; try discriminate; injection Eu; intros; subst.
  destruct (borrow_updates_of _ _ _ _ Hb) as (c' & -> & Hc).
  destruct (val_updates_of _ _ (BCV.VBorrow t0 c') _ Hu) as (b2 & <- & Hvu).
  destruct (state_set_va_of _ _ _ _ Hs) as (ob & <- & Hob).
  exists ob; split; [reflexivity |].
  exists b, b2; split; [exact Eb | split; [exists t0, b0, c'; split; [exact Hd' | split; assumption] | exact Hob]].
Qed.

(** * Reads *)

Lemma place_address_aux_of o pi v pc k pi' :
  place_address_aux (to_combined o) pi v pc k pi' ->
  forall pib vb, pi = to_fp pib -> v = to_combined_v vb ->
  exists pib', pi' = to_fp pib' /\ BCSem.place_address_aux o pib vb pc k pib'.
Proof.
  remember (to_combined o) as oc eqn:Eo; intro H; revert Eo.
  induction H; intros Eo pib vb Ep Ev; subst.
  1: exists pib; split; [reflexivity | constructor].
  1-4: destruct vb; simpl in Ev; try discriminate; injection Ev; intros; subst;
       destruct (IHplace_address_aux eq_refl (BCSem.push_backf _ pib) _ eq_refl eq_refl) as (q & -> & Hq);
       exists q; split; [reflexivity | constructor; exact Hq].
  1:{ destruct vb; simpl in Ev; try discriminate; injection Ev; intros; subst.
      destruct (IHplace_address_aux eq_refl (BCSem.push_backf PiUnloan pib) _ eq_refl eq_refl) as (q & -> & Hq).
      exists q; split; [reflexivity | econstructor; [assumption | exact Hq]]. }
  1:{ destruct vb; simpl in Ev; try discriminate; injection Ev; intros; subst.
      destruct (vp_applies_of _ _ _ H) as ([l' x | |] & Eb & Hq); simpl in Eb; try discriminate.
      injection Eb; intros; subst.
      destruct (IHplace_address_aux eq_refl (BCSem.push_backf (PiUnbor q) pib) x eq_refl eq_refl) as (r & -> & Hr).
      exists r; split; [reflexivity | econstructor; eassumption]. }
  destruct vb; simpl in Ev; try discriminate; injection Ev; intros; subst.
  destruct (vp_applies_of _ _ _ H) as ([| l' u' |] & Eb & Hq); simpl in Eb; try discriminate.
  injection Eb; intros; subst.
  destruct (fp_applies_of _ _ _ H0) as (pj & w & -> & Ew & Hw).
  destruct w; simpl in Ew; try discriminate; injection Ew; intros; subst.
  destruct (IHplace_address_aux eq_refl pj (BCV.VShrLoan _ w) eq_refl eq_refl) as (r & -> & Hr).
  exists r; split; [reflexivity | econstructor; eassumption].
Qed.

Lemma place_address_of o p k pi :
  place_address (to_combined o) p k pi -> exists pib, pi = to_fp pib /\ BCSem.place_address o p k pib.
Proof.
  intros (bv & Hg & Ha); rewrite state_get_to in Hg.
  destruct (BCSem.state_get (snd p) o) as [b |] eqn:Eb; simpl in Hg; [| discriminate].
  injection Hg as <-.
  destruct (place_address_aux_of _ _ _ _ _ _ Ha (BCSemData.Inframes 0 (snd p), []) b eq_refl eq_refl) as (q & -> & Hq).
  exists q; split; [reflexivity | exists b; split; assumption].
Qed.

Lemma read_at_of o p k pi v :
  read_at (to_combined o) p k pi v ->
  exists pib vb, pi = to_fp pib /\ v = to_combined_v vb /\ BCSem.read_at o p k pib vb.
Proof.
  intros [Hpa Hfp]; destruct (place_address_of _ _ _ _ Hpa) as (q & -> & Hq).
  destruct (fp_applies_at_of _ _ _ Hfp) as (vb & -> & Hv).
  exists q, vb; split; [reflexivity | split; [reflexivity | split; assumption]].
Qed.

Lemma read_of o p k v : read (to_combined o) p k v -> exists vb, v = to_combined_v vb /\ BCSem.read o p k vb.
Proof.
  intros [pi H]; destruct (read_at_of _ _ _ _ _ H) as (q & vb & _ & -> & Hq).
  exists vb; split; [reflexivity | exists q; exact Hq].
Qed.

Lemma read_write_of o p k v w o' :
  read_write (to_combined o) p k v w o' ->
  exists pib vb, v = to_combined_v vb /\ BCSem.read_at o p k pib vb /\
    forall wb, w = to_combined_v wb -> exists ob, to_combined ob = o' /\ BCSem.state_updates pib o wb ob.
Proof.
  intros [pi [Hr Hu]]; destruct (read_at_of _ _ _ _ _ Hr) as (q & vb & -> & -> & Hq).
  exists q, vb; split; [reflexivity | split; [exact Hq |]].
  intros wb ->; exact (state_updates_of _ _ _ _ Hu).
Qed.

(** * Writes that leave the state as it is *)

Lemma val_updates_self dp b v : CVP.dp_applies dp b v -> CVP.val_updates dp b v b.
Proof.
  induction 1.
  1:{ constructor; reflexivity. }
  1-5: constructor; assumption.
  econstructor; [exact H | exact IHdp_applies | destruct H; constructor].
Qed.

Lemma state_updates_self fp o v : BCSem.fp_applies fp o v -> BCSem.state_updates fp o v o.
Proof.
  intros (b & Hg & Hd); exists b, b; split; [exact Hg | split; [exact (val_updates_self _ _ _ Hd) |]].
  destruct o as [fr an]; destruct (fst fp) as [n x | n]; simpl in Hg.
  - destruct (nth_error fr n) as [f |] eqn:Ef; simpl in Hg; [| discriminate].
    injection Hg as <-.
    refine (BCSem.StateSetFrames n x _ fr fr f an Ef _).
    replace (BCSem.frame_set x (BCSem.frame_get x f) f) with f by (destruct f, x; reflexivity).
    exact (list_update_self n fr f Ef).
  - constructor; exact (list_update_self n an b Hg).
Qed.

(** * Statement steps *)

Lemma op_evals_of o op v o' :
  op_evals (to_combined o) op v o' ->
  exists vb ob, v = to_combined_v vb /\ to_combined ob = o' /\ BCSem.op_evals o op vb ob.
Proof.
  remember (to_combined o) as oc eqn:Eo; intro H; revert o Eo.
  induction H as [oa ob p u Hrw Hnb Hnl | o0 o1 o2 op0 op1 u0 u1 H0 IH0 H1 IH1
                 | oa ob opr u t H IH | oa ob opr u t H IH | oa]; intros b ->.
  - destruct (read_write_of _ _ _ _ _ _ Hrw) as (q & ub & -> & Hra & Hup).
    destruct (Hup (CVP.bot_of (CVP.ty_of ub))) as (obb & <- & Hsb);
      [rewrite to_combined_bot_of, ty_of_to; reflexivity |].
    exists ub, obb; split; [reflexivity | split; [reflexivity |]].
    constructor; [exists q; split; assumption | exact (no_bottoms_of _ Hnb) | exact (no_loans_of _ Hnl)].
  - destruct (IH0 b eq_refl) as (w0 & c1 & -> & <- & Hb0).
    destruct (IH1 c1 eq_refl) as (w1 & c2 & -> & <- & Hb1).
    exists (BCV.VPair w0 w1), c2; split; [reflexivity | split; [reflexivity | econstructor; eassumption]].
  - destruct (IH b eq_refl) as (w & c & -> & <- & Hb).
    exists (BCV.VLeft w t), c; split; [reflexivity | split; [reflexivity | constructor; exact Hb]].
  - destruct (IH b eq_refl) as (w & c & -> & <- & Hb).
    exists (BCV.VRight t w), c; split; [reflexivity | split; [reflexivity | constructor; exact Hb]].
  - exists BCV.VUnit, b; split; [reflexivity | split; [reflexivity | constructor]].
Qed.

Lemma borrow_at_of o p k b o' :
  borrow_at (to_combined o) p k b o' ->
  exists bb ob, b = to_combined_e bb /\ to_combined ob = o' /\ BCSem.borrow_at o p k bb ob.
Proof.
  remember (to_combined o) as oc eqn:Eo; intro H; revert o Eo.
  destruct H as [oc oc' p v l Hrw Hnb Hnl Hf | oc oc' p pi v l Hr Hnb Hnml Hsb]; intros o ->.
  - destruct (read_write_of _ _ _ _ _ _ Hrw) as (q & ub & -> & Hra & Hup).
    destruct (Hup (BCV.VMutLoan l (CVP.ty_of ub))) as (ob & <- & Hsu); [simpl; rewrite ty_of_to; reflexivity |].
    exists (BCV.BMut l ub), ob; split; [reflexivity | split; [reflexivity |]].
    constructor; [exists q; split; assumption | exact (no_bottoms_of _ Hnb) | exact (no_loans_of _ Hnl)
                 | exact (not_contains_loc_of _ _ Hf)].
  - inversion Hsb; subst.
    + destruct (read_at_of _ _ _ _ _ Hr) as (q & ub & -> & Eu & Hra).
      destruct ub as [| | | | | | lu ub |]; simpl in Eu; try discriminate.
      injection Eu as E1 E2; subst.
      destruct (fresh_loc_exists_bc o) as [lf Hlf].
      exists (BCV.BShared lu (CVP.ty_of (BCV.VShrLoan lu ub))), o; split;
        [simpl; rewrite ty_of_to; reflexivity | split; [reflexivity |]].
      exact (BCSem.SharedBorrowAt o o p (BCV.VShrLoan lu ub) lf
               (ex_intro _ q (conj Hra (state_updates_self _ _ _ (proj2 Hra))))
               (no_bottoms_of (BCV.VShrLoan lu ub) Hnb) (no_mut_loans_of (BCV.VShrLoan lu ub) Hnml) Hlf).
    + destruct (read_at_of _ _ _ _ _ Hr) as (q & ub & -> & -> & Hra).
      match goal with Hup : state_updates _ _ (VShrLoan ?l _) _ |- _ =>
        destruct (state_updates_of q o (BCV.VShrLoan l ub) _ Hup) as (ob & <- & Hsu);
        exists (BCV.BShared l (CVP.ty_of ub)), ob; split; [simpl; rewrite ty_of_to; reflexivity | split; [reflexivity |]] end.
      match goal with Hnl : forall _ _, to_combined_v ub <> VShrLoan _ _ |- _ =>
        destruct ub; try (exfalso; eapply Hnl; reflexivity) end.
      all: match goal with Hf : ~ state_contains_loc ?l _ |- _ =>
        exact (BCSem.SharedBorrowAt o ob p _ l (ex_intro _ q (conj Hra Hsu))
                 (no_bottoms_of _ Hnb) (no_mut_loans_of _ Hnml) (not_contains_loc_of _ _ Hf)) end.
    + exfalso; destruct (read_at_of _ _ _ _ _ Hr) as (q & ub & -> & _).
      match goal with Habs : fst _ = InAbs _ _ |- _ => destruct q as [[n x | n] dp]; discriminate Habs end.
Qed.

Lemma push_anon_of x o2 ob :
  to_combined ob = push_anon (to_combined_v x) o2 ->
  exists o2b, to_combined o2b = o2 /\ ob = BCSem.push_anon x o2b.
Proof.
  destruct ob as [fr an], o2 as [fr2 an2 ab2]; unfold to_combined, push_anon; simpl; intro E.
  injection E as Ef Ea Eab.
  destruct an as [| a an]; simpl in Ea; [discriminate |].
  injection Ea as Ex Ean; apply to_combined_v_inj in Ex; subst.
  exists {| BCState.frames := fr; BCState.anons := an |}; split; reflexivity.
Qed.

Lemma borrow_evals_of o p V bc o' :
  borrow_evals (to_combined o) p V bc o' ->
  exists bcb ob, bc = to_combined_c bcb /\ to_combined ob = o' /\ BCSem.borrow_evals o p V bcb ob.
Proof.
  remember (to_combined o) as oc eqn:Eo; intro H; revert o Eo.
  destruct H as [oc oc' p q k b Hb | o0 o1 o2 p k0 k1 b0 b1 H0 H1]; intros o ->.
  - destruct (borrow_at_of _ _ _ _ _ Hb) as (bb & ob & -> & <- & Hbb).
    exists (BCV.SingleBorrow q bb), ob; split; [reflexivity | split; [reflexivity | constructor; exact Hbb]].
  - destruct (borrow_at_of _ _ _ _ _ H0) as (bb0 & ob1 & -> & <- & Hb0).
    rewrite entry_content_to in H1.
    change (push_anon (to_combined_v (CVP.entry_content bb0)) (to_combined ob1))
      with (to_combined (BCSem.push_anon (CVP.entry_content bb0) ob1)) in H1.
    destruct (borrow_at_of _ _ _ _ _ H1) as (bb1 & ob2' & -> & E2 & Hb1).
    destruct (push_anon_of _ _ _ E2) as (ob2 & <- & ->).
    exists (BCV.DoubleBorrow bb0 bb1), ob2; split; [reflexivity | split; [reflexivity | econstructor; eassumption]].
Qed.

Lemma place_type_of o p : place_type (to_combined o) p = BCSem.place_type o p.
Proof.
  unfold place_type, BCSem.place_type; rewrite state_get_to.
  destruct (BCSem.state_get (snd p) o); simpl; [rewrite ty_of_to |]; reflexivity.
Qed.

Lemma rv_evals_of o rv v o' :
  rv_evals (to_combined o) rv v o' ->
  exists vb ob, v = to_combined_v vb /\ to_combined ob = o' /\ BCSem.rv_evals o rv vb ob.
Proof.
  remember (to_combined o) as oc eqn:Eo; intro H; revert o Eo.
  destruct H as [oc op v oc' Hop | oc oc' p V t bc Ht Hva Hb]; intros o ->.
  - destruct (op_evals_of _ _ _ _ Hop) as (vb & ob & -> & <- & H).
    exists vb, ob; split; [reflexivity | split; [reflexivity | constructor; exact H]].
  - destruct (borrow_evals_of _ _ _ _ _ Hb) as (bcb & ob & -> & <- & H).
    exists (BCV.VBorrow t bcb), ob; split; [reflexivity | split; [reflexivity |]].
    rewrite place_type_of in Ht; econstructor; eassumption.
Qed.

Lemma assign_val_evals_of o p v o' :
  assign_val_evals (to_combined o) p (to_combined_v v) o' ->
  exists ob, to_combined ob = o' /\ BCSem.assign_val_evals o p v ob.
Proof.
  intro H; inversion H; subst.
  match goal with Hrw : read_write _ _ MMut ?vp _ ?ob |- _ =>
    destruct (read_write_of _ _ _ _ _ _ Hrw) as (q & vpb & -> & Hra & Hup) end.
  destruct (Hup v eq_refl) as (ob & <- & Hsu).
  exists (BCSem.push_anon vpb ob); split; [reflexivity |].
  constructor; [exists q; split; assumption | apply has_outer_loan_of; assumption].
Qed.

Lemma assign_evals_of o p rv o' :
  assign_evals (to_combined o) p rv o' ->
  exists ob, to_combined ob = o' /\ BCSem.assign_evals o p rv ob.
Proof.
  intro H; inversion H; subst.
  match goal with H : rv_evals _ _ _ _ |- _ =>
    destruct (rv_evals_of _ _ _ _ H) as (vb & om & -> & <- & Hrv) end.
  match goal with H : assign_val_evals _ _ _ _ |- _ =>
    destruct (assign_val_evals_of _ _ _ _ H) as (ob & <- & Hav) end.
  exists ob; split; [reflexivity | econstructor; eassumption].
Qed.

Lemma give_back_of fp w o v o' :
  give_back (to_fp fp) w (to_combined o) (to_combined_v v) o' ->
  exists ob, to_combined ob = o' /\ BCSem.state_updates fp o v ob.
Proof.
  intro H; inversion H; subst.
  - match goal with Hu : state_updates _ _ _ _ |- _ => exact (state_updates_of _ _ _ _ Hu) end.
  - exfalso; destruct fp as [[n x | n] dp]; simpl in *; discriminate.
Qed.

Lemma env_reorg_of o o' :
  env_reorg (to_combined o) o' -> exists ob, to_combined ob = o' /\ BCSem.env_reorg o ob.
Proof.
  remember (to_combined o) as oc eqn:Eo; intro H; revert o Eo.
  destruct H as [l v pi oc oc' Hnb Hgb
                | oc oc' fea l u Hib Hia Hfea Hsl Hu
                | oc o1 o2 fea owner l v t' Hib Hia Hfea Hnl Hu Hgb
                | oc oc' pi t bc Hfp Hdead Hu
                | a res abs_hd abs_tl anons' frame Hend]; intros o Eo.
  - subst; destruct (fp_applies_of _ _ _ (give_back_applies _ _ _ _ _ Hgb)) as (q & w & -> & Ew & Hw).
    destruct w; simpl in Ew; try discriminate; injection Ew as -> ->.
    destruct (give_back_of _ _ _ _ _ Hgb) as (ob & <- & Hsu).
    exists ob; split; [reflexivity |].
    eapply BCSem.ReorgEndShrLoan; [exact (not_contains_shr_bor_of _ _ Hnb) | exact Hw | exact Hsu].
  - subst; destruct (fea_applies_of _ _ _ Hfea) as (fe & b & -> & Eb & Hfe).
    destruct b; simpl in Eb; try discriminate; injection Eb as -> ->.
    destruct (state_updates_entry_of fe o (BCV.BDead TShr) _ Hu) as (ob & <- & Hub).
    exists ob; split; [reflexivity |].
    eapply BCSem.ReorgEndShrEntry; [exact Hib | exact Hfe | exact Hub].
  - subst; destruct (fea_applies_of _ _ _ Hfea) as (fe & b & -> & Eb & Hfe).
    destruct b; simpl in Eb; try discriminate; injection Eb as -> ->.
    destruct (state_updates_entry_of fe o (BCV.BDead TMut) _ Hu) as (o1b & <- & Hub).
    destruct (fp_applies_of _ _ _ (give_back_applies _ _ _ _ _ Hgb)) as (ow & w & -> & Ew & Hw).
    destruct w; simpl in Ew; try discriminate; injection Ew as -> ->.
    destruct (give_back_of _ _ _ _ _ Hgb) as (ob & <- & Hsu).
    exists ob; split; [reflexivity |].
    eapply BCSem.ReorgEndMutEntry; [exact Hib | exact Hfe | exact (no_loans_of _ Hnl) | exact Hub | exact Hw | exact Hsu].
  - subst; destruct (fp_applies_of _ _ _ Hfp) as (q & w & -> & Ew & Hw).
    destruct w; simpl in Ew; try discriminate; injection Ew as -> ->.
    rewrite all_dead_to in Hdead; rewrite view_of_to in Hu.
    rewrite <- (to_combined_bot_of (TRef (CVP.view_of _) _)) in Hu.
    destruct (state_updates_of _ _ _ _ Hu) as (ob & <- & Hsu).
    exists ob; split; [reflexivity |].
    eapply BCSem.ReorgDropDead; [exact Hw | exact Hdead | exact Hsu].
  - exfalso; unfold to_combined in Eo; injection Eo; intros; destruct abs_hd; discriminate.
Qed.

Lemma pop_frame_of o v o' :
  pop_frame (to_combined o) v o' ->
  exists vb ob, to_combined_v vb = v /\ to_combined ob = o' /\ BCSem.pop_frame o vb ob.
Proof.
  intro H; inversion H as [o0 fr v0 vi vl Ef Hli Hii Hb Hl]; subst.
  destruct o as [frs an]; unfold to_combined in Ef |- *; simpl in Ef |- *.
  destruct frs as [| f frs]; simpl in Ef; [discriminate |].
  destruct f as [l i r]; unfold to_combined_frame in Ef; simpl in Ef.
  injection Ef as El Ei Er Efr; subst.
  exists r, {| BCState.frames := frs; BCState.anons := i :: l :: an |}; split; [reflexivity | split].
  - unfold to_combined; reflexivity.
  - exact (BCSem.PopFrame {| BCState.frames := _ :: frs; BCState.anons := an |} frs r i l eq_refl
             (has_outer_loan_of _ Hli) (has_outer_loan_of _ Hii) (no_bottoms_of r Hb) (no_loans_of r Hl)).
Qed.

(** * Runs *)

Lemma exit_fn_lifted_singleton p body_r fn_res :
  exit_fn_lifted p [body_r] fn_res -> exists fn_r, fn_res = [fn_r] /\ exit_fn p body_r fn_r.
Proof.
  intro H; inversion H as [| a b l1 l2 Hx Hrest]; subst.
  inversion Hrest; subst; exists b; split; [reflexivity | assumption].
Qed.

Definition stable_res pr ob s n (R : list stmt_res) : Prop :=
  exists s_res, R = [s_res] /\
    ((s_res = NoFuel /\ BCSem.stmt_evals pr ob s n BCSemData.NoFuel) \/
     exists r o'plus, s_res = Finished r o'plus /\
       exists o', to_combined o' = o'plus /\ BCSem.stmt_evals pr ob s n (BCSemData.Finished r o')).

Lemma seq_stability pr o s0 s1 n s0_res s_sharp_is ob :
  to_combined ob = o ->
  (forall ob', to_combined ob' = o -> stable_res pr ob' s0 (n + 1) s0_res) ->
  Forall2 (fun oi s_sharp_i => forall ob', to_combined ob' = oi -> stable_res pr ob' s1 (n + 1) s_sharp_i)
    (unit_states s0_res) s_sharp_is ->
  stable_res pr ob (SSeq s0 s1) (n + 1) (concat s_sharp_is ++ non_unit s0_res).
Proof.
  intros Eo IH0 IH1.
  destruct (IH0 ob Eo) as [x [-> Hxc]].
  destruct x as [| tg ox]; [| destruct tg].
  - inversion IH1; subst; simpl.
    exists NoFuel; split; [reflexivity |].
    destruct Hxc as [[_ ev] | (r' & o'p & Hbad & _)]; [| discriminate].
    left; split; [reflexivity |].
    eapply BCSem.ESeqPropagate; [| eassumption]; intros o' Hbad; discriminate.
  - inversion IH1; subst; simpl.
    destruct Hxc as [[Hbad _] | (r' & o'p & Heq & o'bc & Ho'bc & ev)]; [discriminate |].
    inversion Heq; subst.
    eexists; split; [reflexivity |].
    right; do 2 eexists; split; [reflexivity |].
    exists o'bc; split; [reflexivity |].
    eapply BCSem.ESeqPropagate; [| eassumption]; intros o' Hbad; discriminate.
  - inversion IH1; subst; simpl.
    destruct Hxc as [[Hbad _] | (r' & o'p & Heq & o'bc & Ho'bc & ev)]; [discriminate |].
    inversion Heq; subst.
    eexists; split; [reflexivity |].
    right; do 2 eexists; split; [reflexivity |].
    exists o'bc; split; [reflexivity |].
    eapply BCSem.ESeqPropagate; [| eassumption]; intros o' Hbad; discriminate.
  - destruct Hxc as [[Hbad _] | (r' & o'p & Heq & o'bc & Ho'bc & ev0)]; [discriminate |].
    inversion Heq; subst.
    simpl in IH1; inversion IH1; subst.
    match goal with H : Forall2 _ [] _ |- _ => inversion H; subst end.
    match goal with H : forall _ : BCState.state, to_combined _ = _ -> _ |- _ =>
      destruct (H o'bc eq_refl) as [yres [-> Hyc]] end.
    simpl; exists yres; split; [reflexivity |].
    destruct Hyc as [[Hnf ev1] | (r'' & o''p & Heq2 & o''bc & Ho''bc & ev1)]; subst.
    + left; split; [reflexivity | eapply BCSem.ESeqUnit; eassumption].
    + right; do 2 eexists; split; [reflexivity |].
      exists o''bc; split; [reflexivity | eapply BCSem.ESeqUnit; eassumption].
Qed.

Lemma llbc_stability_general pr o s R n :
  stmt_evals pr o s n R -> forall ob, to_combined ob = o -> stable_res pr ob s n R.
Proof.
  intro evals.
  set (P := fun o s n R => forall ob, to_combined ob = o -> stable_res pr ob s n R).
  change (P o s n R).
  eapply (stmt_evals_easy_induction P).
  12: exact evals.
  all: clear evals o s n R; unfold P; intros.
  (* EStepZero *)
  - exists NoFuel; split; [reflexivity | left; split; [reflexivity | apply BCSem.EStepZero]].
  (* EReturn *)
  - exists (Finished RRet o); split; [reflexivity |].
    right; exists RRet, o; split; [reflexivity | exists ob; split; [assumption | apply BCSem.EReturn]].
  (* EPanic *)
  - exists (Finished RPanic o); split; [reflexivity |].
    right; exists RPanic, o; split; [reflexivity | exists ob; split; [assumption | apply BCSem.EPanic]].
  (* EReorg *)
  - subst; destruct (env_reorg_of _ _ e) as (o1b & E1 & Hr).
    destruct (H o1b E1) as (x & -> & Hx); exists x; split; [reflexivity |].
    destruct Hx as [[-> Hev] | (r & o'p & -> & o' & Eo' & Hev)].
    + left; split; [reflexivity | eapply BCSem.EReorg; eassumption].
    + right; exists r, o'p; split; [reflexivity | exists o'; split; [exact Eo' | eapply BCSem.EReorg; eassumption]].
  (* ESeq *)
  - eapply seq_stability; eassumption.
  (* EAssign *)
  - subst; destruct (assign_evals_of _ _ _ _ a) as (o'b & E & Ha).
    exists (Finished RUnit o'); split; [reflexivity |].
    right; exists RUnit, o'; split; [reflexivity | exists o'b; split; [exact E | apply BCSem.EAssign; exact Ha]].
  (* EMatchSymbolic *)
  - exfalso; subst; destruct (read_at_of _ _ _ _ _ H) as (q & vb & _ & -> & _).
    destruct H0 as [[E _] | [E _]];
      [exact (to_combined_v_not_sym _ _ E) | exact (to_combined_v_not_shr_sym _ _ _ E)].
  (* EMatchLeft *)
  - subst; destruct (read_of _ _ _ _ r) as (vb & -> & Hr).
    assert (Hb : exists vb', vb = BCV.VLeft vb' t \/ vb = BCV.VShrLoan l (BCV.VLeft vb' t)).
    { destruct o0 as [E | E].
      - destruct (left_inv _ _ _ E) as [x ->]; exists x; left; reflexivity.
      - destruct (shr_loan_inv _ _ _ E) as (x & -> & Ex); destruct (left_inv _ _ _ Ex) as [y ->].
        exists y; right; reflexivity. }
    destruct Hb as [vb' Hb].
    destruct (H ob eq_refl) as (x & -> & Hx); exists x; split; [reflexivity |].
    destruct Hx as [[-> Hev] | (r' & o'p & -> & o' & Eo' & Hev)].
    + left; split; [reflexivity | eapply BCSem.EMatchLeft; eassumption].
    + right; exists r', o'p; split; [reflexivity | exists o'; split; [exact Eo' | eapply BCSem.EMatchLeft; eassumption]].
  (* EMatchRight *)
  - subst; destruct (read_of _ _ _ _ r) as (vb & -> & Hr).
    assert (Hb : exists vb', vb = BCV.VRight t vb' \/ vb = BCV.VShrLoan l (BCV.VRight t vb')).
    { destruct o0 as [E | E].
      - destruct (right_inv _ _ _ E) as [x ->]; exists x; left; reflexivity.
      - destruct (shr_loan_inv _ _ _ E) as (x & -> & Ex); destruct (right_inv _ _ _ Ex) as [y ->].
        exists y; right; reflexivity. }
    destruct Hb as [vb' Hb].
    destruct (H ob eq_refl) as (x & -> & Hx); exists x; split; [reflexivity |].
    destruct Hx as [[-> Hev] | (r' & o'p & -> & o' & Eo' & Hev)].
    + left; split; [reflexivity | eapply BCSem.EMatchRight; eassumption].
    + right; exists r', o'p; split; [reflexivity | exists o'; split; [exact Eo' | eapply BCSem.EMatchRight; eassumption]].
  (* ECall *)
  - subst; destruct (op_evals_of _ _ _ _ o) as (vb & omb & -> & <- & Hop).
    set (obeg := {| BCState.frames := {| BCState.locv := CVP.bot_of (local fndec); BCState.inv := vb;
                                          BCState.retv := CVP.bot_of (ret fndec) |} :: BCState.frames omb;
                    BCState.anons := BCState.anons omb |}).
    destruct (H obeg ltac:(unfold obeg, to_combined, to_combined_frame; simpl; rewrite !to_combined_bot_of; reflexivity))
      as (body_r & Eb & Hbody).
    rewrite Eb in e; destruct (exit_fn_lifted_singleton _ _ _ e) as (fn_r & -> & Hexit).
    exists fn_r; split; [reflexivity |].
    destruct Hbody as [[-> Hev] | (rb & o'p & -> & o'b & Eo' & Hev)].
    + inversion Hexit; subst; left; split; [reflexivity |].
      eapply BCSem.ECall; [eassumption | exact Hop | exact Hev | apply BCSem.ExitNoFuel].
    + right; inversion Hexit; subst.
      * exists RPanic, (to_combined o'b); split; [reflexivity | exists o'b; split; [reflexivity |]].
        eapply BCSem.ECall; [eassumption | exact Hop | exact Hev | apply BCSem.ExitPanic].
      * match goal with Hp : pop_frame _ _ _ |- _ =>
          destruct (pop_frame_of _ _ _ Hp) as (vr & o1b & <- & <- & Hpop) end.
        match goal with Ha : assign_val_evals _ _ _ _ |- _ =>
          destruct (assign_val_evals_of _ _ _ _ Ha) as (o2b & <- & Hav) end.
        exists RUnit, (to_combined o2b); split; [reflexivity | exists o2b; split; [reflexivity |]].
        eapply BCSem.ECall; [eassumption | exact Hop | exact Hev | econstructor; eassumption].
  (* ENil *)
  - exists (Finished RUnit o); split; [reflexivity |].
    right; exists RUnit, o; split; [reflexivity | exists ob; split; [assumption | apply BCSem.ENil]].
Qed.

Theorem llbc_stability pr (o : BCState.state) s res_set n :
  stmt_evals pr (to_combined o) s n res_set ->
  exists s_res, res_set = [s_res] /\
    ((s_res = NoFuel /\ BCSem.stmt_evals pr o s n BCSemData.NoFuel) \/
     exists r o'plus, s_res = Finished r o'plus /\
       exists o', to_combined o' = o'plus /\ BCSem.stmt_evals pr o s n (BCSemData.Finished r o')).
Proof. intro H; exact (llbc_stability_general pr _ s res_set n H o eq_refl). Qed.
