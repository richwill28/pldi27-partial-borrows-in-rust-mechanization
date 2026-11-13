Require Import Mechanization.syntax.vanilla.Syntax.
Require Import Mechanization.semantics.common.data.Base.
Require Import Mechanization.semantics.vanilla.common.operations.VanillaOperations.
Require Import Mechanization.semantics.vanilla.concrete.data.Values.
Require Import Mechanization.semantics.vanilla.concrete.operations.ValueOperations.
Require Import Mechanization.proofs.vanilla.common.operations.VanillaOperations.
From Stdlib Require Import List.
Import ListNotations.

Lemma dp_applies_app (dp1 dp2 : direct_path) (v w u : val) :
  dp_applies dp1 v w -> dp_applies dp2 w u -> dp_applies (dp1 ++ dp2) v u.
Proof. induction 1; intro H2; simpl; try (econstructor; eauto); exact H2. Qed.

Lemma dp_applies_app_inv (dp1 dp2 : direct_path) (v u : val) :
  dp_applies (dp1 ++ dp2) v u -> exists w, dp_applies dp1 v w /\ dp_applies dp2 w u.
Proof.
  revert v; induction dp1 as [|s dp1 IH]; intros v H; simpl in H.
  - exists v; split; [constructor | exact H].
  - inversion H; subst.
    all: match goal with Hd : dp_applies (_ ++ _) _ _ |- _ =>
        destruct (IH _ Hd) as [w [H1 H2]] end.
    all: exists w; split; [| exact H2].
    all: first [apply DPPair0 | apply DPPair1 | apply DPLeft | apply DPRight | apply DPUnloan | apply DPUnbor]; exact H1.
Qed.

Lemma dp_applies_det (dp : direct_path) (v u u' : val) :
  dp_applies dp v u -> dp_applies dp v u' -> u = u'.
Proof. intro H; revert u'; induction H; intros u' H'; inversion H'; subst; auto. Qed.

Lemma val_updates_ty (dp : direct_path) (v w v' : val) :
  val_updates dp v w v' -> ty_of v' = ty_of v.
Proof. induction 1; simpl; congruence. Qed.

Lemma val_updates_applies (dp : direct_path) (v w v' : val) :
  val_updates dp v w v' -> dp_applies dp v' w.
Proof. induction 1; constructor; assumption. Qed.

Lemma val_updates_det (dp : direct_path) (b w b1 b2 : val) :
  val_updates dp b w b1 -> val_updates dp b w b2 -> b1 = b2.
Proof.
  intro H; revert b2; induction H; intros b2 H2; inversion H2; subst; f_equal; auto.
Qed.

