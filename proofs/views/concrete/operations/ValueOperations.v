From Stdlib Require Import List.
Require Export Mechanization.semantics.views.concrete.operations.ValueOperations.
Require Import Mechanization.semantics.common.data.Base Mechanization.proofs.common.lib Mechanization.proofs.common.operations.CommonOperations.
Require Import Mechanization.proofs.views.common.operations.ViewsOperations.
From Stdlib Require Import Arith Lia.
Import ListNotations.

Lemma vp_applies_det q bc b1 b2 :
  vp_applies q bc b1 -> vp_applies q bc b2 -> b1 = b2.
Proof. intros H1 H2; inversion H1; subst; inversion H2; reflexivity. Qed.

Lemma dp_applies_det (dp : direct_path) (bigv v1 v2 : val) :
  dp_applies dp bigv v1 -> dp_applies dp bigv v2 -> v1 = v2.
Proof.
  intro app1; revert v2; induction app1; intros v2 app2; inversion app2; subst; auto.
  match goal with H : vp_applies _ _ _, H' : vp_applies _ _ _ |- _ =>
    pose proof (vp_applies_det _ _ _ _ H H') as E end.
  inversion E; subst; auto.
Qed.

Lemma dp_applies_split (dp1 dp2 : direct_path) (v u : val) :
  dp_applies (dp1 ++ dp2) v u -> exists w, dp_applies dp1 v w /\ dp_applies dp2 w u.
Proof.
  revert v; induction dp1 as [| s dp1 IH]; intros v H; simpl in H.
  - exists v; split; [constructor | exact H].
  - inversion H; subst;
      match goal with Hd : dp_applies (dp1 ++ dp2) _ _ |- _ => destruct (IH _ Hd) as (w & Hw1 & Hw2) end;
      exists w; split; try exact Hw2; econstructor; eassumption.
Qed.

Lemma leaf_mut_loan d s big l t' x : dp_applies d big (VMutLoan l t') -> dp_applies (d ++ s) big x -> s = [].
Proof.
  intro H; remember (VMutLoan l t') as z eqn:Ez; revert s x Ez; induction H as [v | v0 v1 v dp H IH | v0 v1 v dp H IH | v0 v t dp H IH | v0 v t dp H IH
                                     | v0 v l0 dp H IH | t bc q l0 v0 v dp He H IH]; intros s x Ez Hx; subst.
  1: destruct s as [| seg s]; [reflexivity | inversion Hx].
  all: simpl in Hx; inversion Hx; subst;
    try (match goal with H1 : vp_applies ?q ?bc _, H2 : vp_applies ?q ?bc _ |- _ =>
           pose proof (vp_applies_det _ _ _ _ H1 H2) as E; injection E as <- <- end);
    eapply IH; [reflexivity | eassumption].
Qed.

Lemma vp_applies_update q bc b b' : vp_applies q bc b -> exists bc', borrow_updates q bc b' bc'.
Proof. intro H; inversion H; subst; eexists; constructor. Qed.

Lemma borrow_updates_new q bc b' bc' : borrow_updates q bc b' bc' -> vp_applies q bc' b'.
Proof. destruct 1; constructor. Qed.

Lemma borrow_updates_other q q' bc b' bc' c :
  borrow_updates q bc b' bc' -> q' <> q -> vp_applies q' bc c -> vp_applies q' bc' c.
Proof. destruct 1; intros Hne He; inversion He; subst; try congruence; constructor. Qed.

Lemma borrow_updates_overwrite q bc b1 b2 bc1 bc2 :
  borrow_updates q bc b1 bc1 -> borrow_updates q bc b2 bc2 -> borrow_updates q bc1 b2 bc2.
Proof. destruct 1; intro H; inversion H; subst; constructor. Qed.

Lemma borrow_updates_back q q' bc b' bc' c :
  borrow_updates q bc b' bc' -> q' <> q -> vp_applies q' bc' c -> vp_applies q' bc c.
Proof. destruct 1; intros Hne He; inversion He; subst; try congruence; constructor. Qed.

Lemma val_updates_applies (dp : direct_path) (v w v' : val) :
  val_updates dp v w v' -> dp_applies dp v' w.
Proof.
  induction 1; try (constructor; assumption).
  eapply DPUnbor; [exact (borrow_updates_new _ _ _ _ H1) | assumption].
Qed.

Lemma val_updates_exists (dp : direct_path) (b old w : val) :
  dp_applies dp b old -> ty_of w = ty_of old -> exists b', val_updates dp b w b'.
Proof.
  intro H; revert w; induction H; intros w Hty.
  1: exists w; constructor; exact Hty.
  all: destruct (IHdp_applies w Hty) as [b' Hb'].
  all: try (eexists; constructor; exact Hb').
  match goal with He : vp_applies _ _ (BMut ?l ?v0) |- _ =>
    destruct (vp_applies_update _ _ _ (BMut l b') He) as [bc' Hr];
    eexists; econstructor; [exact He | exact Hb' | exact Hr] end.
Qed.

Lemma val_updates_overwrite (dp : direct_path) (b w1 w2 b1 b2 : val) :
  val_updates dp b w1 b1 -> val_updates dp b w2 b2 -> val_updates dp b1 w2 b2.
Proof.
  intro H; revert w2 b2; induction H; intros w2 b2 H2; inversion H2; subst.
  1: constructor; congruence.
  all: try (constructor; eauto).
  match goal with Ha : vp_applies q bc _, Ha' : vp_applies q bc _,
                   Hb : borrow_updates q bc _ _, Hb' : borrow_updates q bc _ _ |- _ =>
    pose proof (vp_applies_det _ _ _ _ Ha Ha') as E; injection E as <- <-;
    econstructor; [exact (borrow_updates_new _ _ _ _ Hb) | eauto | exact (borrow_updates_overwrite _ _ _ _ _ _ Hb Hb')] end.
Qed.

Lemma val_updates_old (dp : direct_path) (b w b' : val) :
  val_updates dp b w b' -> exists old, dp_applies dp b old /\ ty_of w = ty_of old.
Proof.
  induction 1.
  1: exists v; split; [constructor | assumption].
  all: destruct IHval_updates as [old [Hd Hty]]; exists old; split; [| exact Hty].
  all: try (constructor; exact Hd).
  eapply DPUnbor; [eassumption | exact Hd].
Qed.

Lemma val_updates_disjoint (dp1 dp2 : direct_path) (b w b' u : val) :
  dp_disjoint dp1 dp2 -> val_updates dp1 b w b' -> dp_applies dp2 b u -> dp_applies dp2 b' u.
Proof.
  intros Hd H; revert dp2 u Hd; induction H; intros dp2 u Hd Ha.
  1: exfalso; exact (dp_disjoint_nil_l _ Hd).
  all: inversion Ha; subst; try (exfalso; exact (dp_disjoint_nil_r _ Hd)).
  all: try (constructor; assumption).
  all: try (constructor; apply IHval_updates; [apply (dp_disjoint_cons _ _ _ Hd) | assumption]).
  match goal with He : vp_applies ?q' bc _ |- dp_applies (PiUnbor ?q' :: _) _ _ =>
    destruct (viewpoint_eq_dec q' q) as [->|Hne] end.
  - match goal with He : vp_applies q bc _, Hold : vp_applies q bc (BMut l v_old) |- _ =>
      pose proof (vp_applies_det _ _ _ _ He Hold) as E; injection E as -> -> end.
    econstructor; [exact (borrow_updates_new _ _ _ _ H1) |].
    apply IHval_updates; [apply (dp_disjoint_cons _ _ _ Hd) | assumption].
  - econstructor; [exact (borrow_updates_other _ _ _ _ _ _ H1 Hne ltac:(eassumption)) | assumption].
Qed.

Lemma val_updates_disjoint_back (dp1 dp2 : direct_path) (b w b' u : val) :
  dp_disjoint dp1 dp2 -> val_updates dp1 b w b' -> dp_applies dp2 b' u -> dp_applies dp2 b u.
Proof.
  intros Hd H; revert dp2 u Hd; induction H; intros dp2 u Hd Ha.
  1: exfalso; exact (dp_disjoint_nil_l _ Hd).
  all: inversion Ha; subst; try (exfalso; exact (dp_disjoint_nil_r _ Hd)).
  all: try (constructor; assumption).
  all: try (constructor; apply IHval_updates; [apply (dp_disjoint_cons _ _ _ Hd) | assumption]).
  match goal with He : vp_applies ?q' bc_new _ |- dp_applies (PiUnbor ?q' :: _) _ _ =>
    destruct (viewpoint_eq_dec q' q) as [->|Hne] end.
  - match goal with He : vp_applies q bc_new _ |- _ =>
      pose proof (vp_applies_det _ _ _ _ He (borrow_updates_new _ _ _ _ H1)) as E; injection E as -> -> end.
    econstructor; [exact H |].
    apply IHval_updates; [apply (dp_disjoint_cons _ _ _ Hd) | assumption].
  - econstructor; [exact (borrow_updates_back _ _ _ _ _ _ H1 Hne ltac:(eassumption)) | assumption].
Qed.

Lemma borrow_updates_twice q bc b1 b2 bc1 bc2 :
  borrow_updates q bc b1 bc1 -> borrow_updates q bc1 b2 bc2 -> borrow_updates q bc b2 bc2.
Proof. destruct 1; intro H; inversion H; subst; constructor. Qed.

Lemma borrow_updates_comm q q' bc b b' bc1 bc2 :
  q <> q' -> borrow_updates q bc b bc1 -> borrow_updates q' bc1 b' bc2 ->
  exists bcm, borrow_updates q' bc b' bcm /\ borrow_updates q bcm b bc2.
Proof. intros Hne H; destruct H; intro H'; inversion H'; subst; try congruence; eexists; split; constructor. Qed.

Lemma val_updates_comm d1 d2 v w1 w2 v1 v2 :
  dp_disjoint d1 d2 -> val_updates d1 v w1 v1 -> val_updates d2 v1 w2 v2 ->
  exists vm, val_updates d2 v w2 vm /\ val_updates d1 vm w1 v2.
Proof.
  intros Hd H; revert d2 v2 Hd; induction H; intros d2 v2 Hd H2.
  1: exfalso; exact (dp_disjoint_nil_l _ Hd).
  all: inversion H2; subst; try (exfalso; exact (dp_disjoint_nil_r _ Hd)).
  all: try (destruct (IHval_updates _ _ (dp_disjoint_cons _ _ _ Hd) ltac:(eassumption)) as (m & Hm1 & Hm2);
            eexists; split; constructor; eassumption).
  all: try (eexists; split; constructor; eassumption).
  match goal with Ha : vp_applies q0 bc_new _ |- _ => destruct (viewpoint_eq_dec q0 q) as [->|Hne] end.
  - match goal with Ha : vp_applies q bc_new _ |- _ =>
      pose proof (vp_applies_det _ _ _ _ Ha (borrow_updates_new _ _ _ _ H1)) as E; injection E as -> -> end.
    match goal with Hv : val_updates pi0 v_new _ _ |- _ =>
      destruct (IHval_updates _ _ (dp_disjoint_cons _ _ _ Hd) Hv) as (m & Hm1 & Hm2) end.
    destruct (vp_applies_update _ _ _ (BMut l m) H) as [bcm Hbm].
    exists (VBorrow t bcm); split; [econstructor; eassumption |].
    econstructor; [exact (borrow_updates_new _ _ _ _ Hbm) | exact Hm2 |].
    apply (borrow_updates_overwrite _ _ _ _ _ _ Hbm).
    match goal with Hb : borrow_updates q bc_new _ bc_new0 |- _ => exact (borrow_updates_twice _ _ _ _ _ _ H1 Hb) end.
  - match goal with Ha : vp_applies q0 bc_new _, Hb : borrow_updates q0 bc_new _ _ |- _ =>
      pose proof (borrow_updates_back _ _ _ _ _ _ H1 Hne Ha) as Ha';
      destruct (borrow_updates_comm _ _ _ _ _ _ _ (fun E => Hne (eq_sym E)) H1 Hb) as (bcm & Hb1 & Hb2) end.
    exists (VBorrow t bcm); split; [econstructor; eassumption |].
    econstructor; [exact (borrow_updates_other _ _ _ _ _ _ Hb1 (fun E => Hne (eq_sym E)) H) | eassumption | exact Hb2].
Qed.
