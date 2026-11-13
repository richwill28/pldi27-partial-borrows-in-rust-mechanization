Require Export Mechanization.semantics.common.operations.CommonOperations.
Require Import Mechanization.syntax.common.Syntax.
Require Import Mechanization.semantics.common.data.Base.
Require Import Mechanization.proofs.common.lib.
Require Import Stdlib.Lists.List.
From Stdlib Require Import Arith Lia Permutation.
Import ListNotations.

Lemma projection_compose_nil (p : projection) : projection_compose p PNil = p.
Proof. induction p; simpl; congruence. Qed.

(*@ lib *)
Lemma list_update_map {A B : Type} (f : A -> B) (i : nat) (v : A) (l l' : list A) :
  list_update i v l l' -> list_update i (f v) (map f l) (map f l').
Proof.
  intro H; destruct H; subst.
  econstructor; try (rewrite map_app; reflexivity).
  rewrite length_map; reflexivity.
Qed.

(*@ lib *)
Lemma list_update_other {A : Type} (i j : nat)(v : A)(l l' : list A) :
  list_update i v l l' -> j <> i -> nth_error l' j = nth_error l j.
Proof.
  intros H Hne; destruct H as [i v l l' hd vp tl El El' Ei]; subst.
  destruct (Nat.lt_ge_cases j (length hd)) as [Hlt | Hge].
  1: rewrite !nth_error_app1 by assumption; reflexivity.
  rewrite !nth_error_app2 by lia.
  destruct (j - length hd) as [|k] eqn:E; [lia | reflexivity].
Qed.

(*@ lib *)
Lemma list_update_In {A : Type} (i : nat)(v : A)(l l' : list A)(x : A) :
  list_update i v l l' -> In x l' -> x = v \/ In x l.
Proof.
  intro H; destruct H; subst; intro Hin.
  apply in_app_or in Hin as [Hin | [Heq | Hin]].
  1: right; apply in_or_app; left; assumption.
  1: left; symmetry; assumption.
  right; apply in_or_app; right; right; assumption.
Qed.

(*@ lib *)
Lemma list_update_map_inv {A B : Type} (f : A -> B)(n : nat)(x : A)(l : list A)(l' : list B) :
  list_update n (f x) (map f l) l' ->
  exists lb, l' = map f lb /\ list_update n x l lb.
Proof.
  intro Hup; inversion Hup as [i y pl pl' hd vp tl Hl Hl' Hlen Ei Ey Epl Epl']; subst.
  destruct (map_eq_app_inv f l hd (vp :: tl) Hl) as [q1 [q2 [-> [<- Hq2]]]].
  destruct q2 as [|z q2]; cbn [map] in Hq2; [discriminate|].
  injection Hq2 as <- <-.
  exists (q1 ++ x :: q2); split.
  1: subst; rewrite map_app; reflexivity.
  econstructor; [reflexivity | reflexivity | rewrite length_map; reflexivity].
Qed.

(*@ lib *)
(*@ lib *)
Lemma list_update_list_set {A : Type} (n : nat)(a : A)(l l' : list A) :
  list_update n a l l' -> l' = list_set n a l.
Proof.
  intro H; inversion H as [i u pl pl' hd vp tl Hl Hl' Hlen]; subst; clear H.
  induction hd as [|y hd IH]; cbn [app length list_set]; [reflexivity | f_equal; exact IH].
Qed.

(*@ lib *)
Lemma list_set_update {A : Type} (n : nat)(a a0 : A)(l : list A) :
  nth_error l n = Some a0 -> list_update n a l (list_set n a l).
Proof.
  intro H; destruct (nth_error_split l n H) as [hd [tl [El Ei]]]; subst.
  rewrite list_set_app; apply (LUpd _ a _ _ hd a0 tl); reflexivity.
Qed.

Lemma list_update_at {A : Type} (i : nat) (v : A) (l l' : list A) :
  list_update i v l l' -> nth_error l' i = Some v.
Proof. intro H; destruct H as [i v l l' hd vp tl El El' Ei]; subst; apply (nth_error_length v hd tl). Qed.

(*@ lib *)
Lemma list_update_app {A : Type} (i : nat)(v : A)(l l' g : list A) :
  list_update i v l l' -> list_update i v (l ++ g) (l' ++ g).
Proof.
  intro H; destruct H; subst.
  apply (LUpd (List.length l_hd) v ((l_hd ++ vp :: l_tl) ++ g)
              ((l_hd ++ v :: l_tl) ++ g) l_hd vp (l_tl ++ g));
    [ rewrite <- app_assoc; reflexivity
    | rewrite <- app_assoc; reflexivity
    | reflexivity ].
Qed.

(** * Label renaming *)

Lemma ren_ren l0 l1 x : ren l0 l1 (ren l0 l1 x) = x.
Proof.
  unfold ren.
  destruct (Nat.eqb_spec x l0) as [-> | H0].
  - destruct (Nat.eqb_spec l1 l0) as [-> | H1]; [reflexivity |].
    rewrite Nat.eqb_refl; reflexivity.
  - destruct (Nat.eqb_spec x l1) as [-> | H1].
    + rewrite Nat.eqb_refl; reflexivity.
    + destruct (Nat.eqb_spec x l0); [contradiction |].
      destruct (Nat.eqb_spec x l1); [contradiction | reflexivity].
Qed.

Lemma ren_inj l0 l1 x y : ren l0 l1 x = ren l0 l1 y -> x = y.
Proof. intro E; rewrite <- (ren_ren l0 l1 x), <- (ren_ren l0 l1 y), E; reflexivity. Qed.

Lemma ren_absent l0 l1 x : x <> l0 -> x <> l1 -> ren l0 l1 x = x.
Proof.
  intros H0 H1; unfold ren.
  destruct (Nat.eqb_spec x l0); [contradiction |]; destruct (Nat.eqb_spec x l1); [contradiction | reflexivity].
Qed.

Lemma ren_target l0 l1 : ren l0 l1 l1 = l0.
Proof. unfold ren; destruct (Nat.eqb_spec l1 l0) as [-> | _]; [reflexivity | rewrite Nat.eqb_refl; reflexivity]. Qed.

Lemma ren_source l0 l1 : ren l0 l1 l0 = l1.
Proof. unfold ren; rewrite Nat.eqb_refl; reflexivity. Qed.

Lemma ren_to_source l0 l1 x : ren l0 l1 x = l0 -> x = l1.
Proof. intro E; rewrite <- (ren_ren l0 l1 x), E; apply ren_source. Qed.

Lemma ren_to_target l0 l1 x : ren l0 l1 x = l1 -> x = l0.
Proof. intro E; rewrite <- (ren_ren l0 l1 x), E; apply ren_target. Qed.

Lemma ren_conj (f : loc -> loc) a b x :
  (forall y z, f y = f z -> y = z) -> f (ren a b x) = ren (f a) (f b) (f x).
Proof.
  intro Hf; unfold ren.
  destruct (Nat.eqb_spec x a) as [-> | Ha]; [rewrite Nat.eqb_refl; reflexivity |].
  destruct (Nat.eqb_spec (f x) (f a)) as [E | _]; [exfalso; exact (Ha (Hf _ _ E)) |].
  destruct (Nat.eqb_spec x b) as [-> | Hb]; [rewrite Nat.eqb_refl; reflexivity |].
  destruct (Nat.eqb_spec (f x) (f b)) as [E | _]; [exfalso; exact (Hb (Hf _ _ E)) | reflexivity].
Qed.

(*@ struct *)
Lemma ren_sym (k k' m : loc) : ren k' k m = ren k k' m.
Proof.
  unfold ren; destruct (Nat.eqb_spec m k'), (Nat.eqb_spec m k); congruence.
Qed.

(*@ struct *)
Lemma ren_cases (a b m : loc) :
  (m = a /\ ren a b m = b) \/ (m <> a /\ m = b /\ ren a b m = a) \/ (m <> a /\ m <> b /\ ren a b m = m).
Proof.
  unfold ren; destruct (Nat.eqb_spec m a); [left; tauto|].
  destruct (Nat.eqb_spec m b); [right; left; tauto | right; right; tauto].
Qed.

Lemma ren_ren_conj (k k' l0 l1 m : loc) :
  ren k k' (ren l0 l1 m) = ren (ren k k' l0) (ren k k' l1) (ren k k' m).
Proof.
  destruct (ren_cases l0 l1 m) as [[E1 R1] | [[N1 [E1 R1]] | [N1 [N2 R1]]]]; rewrite R1;
    destruct (ren_cases (ren k k' l0) (ren k k' l1) (ren k k' m)) as [[E2 R2] | [[N3 [E2 R2]] | [N3 [N4 R2]]]];
    rewrite R2; try reflexivity; try (apply ren_inj in E2); congruence.
Qed.

Lemma list_update_rel {A B : Type} (R : A -> B -> Prop) (l : list A) (l' l'' : list B)
  (n : nat) (x : A) (y : B) :
  Forall2 R l l' -> list_update n y l' l'' -> R x y ->
  exists l1, list_update n x l l1 /\ Forall2 R l1 l''.
Proof.
  intros HF Hu HR; destruct Hu as [n y l' l'' hd vp tl El El' Ei]; subst.
  destruct (Forall2_app_inv_r _ _ HF) as [la [lb [Ha [Hb ->]]]].
  inversion Hb as [| x0 y0 la' lb' Hx0 Hlb]; subst.
  exists (la ++ x :: la'); split.
  - apply (LUpd _ _ _ _ la x0 la'); [reflexivity | reflexivity | exact (Forall2_length Ha)].
  - apply Forall2_app; [exact Ha | constructor; [exact HR | exact Hlb]].
Qed.

Lemma list_update_self {A : Type} (n : nat) (l : list A) (x : A) :
  nth_error l n = Some x -> list_update n x l l.
Proof.
  intro E; destruct (nth_error_split l n E) as [hd [tl [-> <-]]].
  apply (LUpd _ x _ _ hd x tl); reflexivity.
Qed.
