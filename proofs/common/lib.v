Require Import Stdlib.Strings.String.
Require Import Stdlib.Lists.List.
From Stdlib Require Import Arith Lia Permutation Relations.Relation_Operators.
Import ListNotations.

Definition option_bind {A B} (f : A -> option B) (o : option A) : option B :=
  match o with Some a => f a | None => None end.

Fixpoint list_set {A : Type} (i : nat)(v : A)(l : list A) : list A :=
  match l, i with
  | [], _ => []
  | _ :: tl, 0 => v :: tl
  | hd :: tl, S i => hd :: list_set i v tl
  end.

Fixpoint remove_nth {A : Type} (i : nat)(l : list A) : list A :=
  match i, l with
  | _, [] => []
  | 0, _ :: tl => tl
  | S i, h :: tl => h :: remove_nth i tl
  end.

(*@ lib *)
Lemma map_eq_app_inv {A B : Type} (f : A -> B)(l : list A)(p1 p2 : list B) :
  map f l = p1 ++ p2 ->
  exists q1 q2, l = q1 ++ q2 /\ map f q1 = p1 /\ map f q2 = p2.
Proof.
  revert l; induction p1 as [|x p1 IH]; intros l E; cbn [app] in E.
  1: exists [], l; split; [reflexivity | split; [reflexivity | exact E]].
  destruct l as [|y l]; cbn [map] in E; [discriminate|].
  injection E as <- E.
  destruct (IH l E) as [q1 [q2 [-> [<- <-]]]].
  exists (y :: q1), q2; split; [reflexivity | split; [reflexivity | reflexivity]].
Qed.

(*@ lib *)
Lemma Forall2_forall {T1 T2 : Type} (P : T1 -> T2 -> Prop)(t1s : list T1)(t2s : list T2)
  (holds: Forall2 P t1s t2s) :
  forall t1, In t1 t1s -> exists t2, In t2 t2s /\ P t1 t2.
Proof.
  induction holds; intros.
  1: inversion H.
  inversion H0; subst.
  1:{
    exists y; split; [|assumption].
    econstructor; auto.
  }
  specialize (IHholds t1 H1) as [t2 [int2 holdst2]].
  exists t2.
  split; [|assumption].
  right; auto.
Qed.

(*@ lib *)
Lemma Forall2_In_r {A B : Type} (R : A -> B -> Prop)(xs : list A)(ys : list B)(y : B) :
  Forall2 R xs ys -> In y ys -> exists x, In x xs /\ R x y.
Proof.
  intros Hf Hin; apply Forall2_flip in Hf.
  destruct (Forall2_forall _ _ _ Hf _ Hin) as [x [Hx HR]]; exists x; split; assumption.
Qed.

(*@ lib *)
Lemma Forall2_nth_error_l {A B : Type} (R : A -> B -> Prop)(xs : list A)(ys : list B)(i : nat)(x : A) :
  Forall2 R xs ys -> nth_error xs i = Some x -> exists y, nth_error ys i = Some y /\ R x y.
Proof.
  intros H; revert i; induction H as [| x0 y0 xs ys Hxy _ IH]; intros i Hi; [destruct i; discriminate Hi |].
  destruct i as [| i]; simpl in *; [injection Hi as <-; exists y0; split; [reflexivity | exact Hxy] | exact (IH i Hi)].
Qed.

(*@ lib *)
Lemma Forall2_nth_error_r {A B : Type} (R : A -> B -> Prop)(xs : list A)(ys : list B)(i : nat)(y : B) :
  Forall2 R xs ys -> nth_error ys i = Some y -> exists x, nth_error xs i = Some x /\ R x y.
Proof.
  intros H Hi; apply Forall2_flip in H.
  destruct (Forall2_nth_error_l _ _ _ _ _ H Hi) as [x [Hx HR]]; exists x; split; assumption.
Qed.

(*@ lib *)
Lemma nth_error_length {T : Type} (v : T) (hd tl : list T): nth_error (hd ++ (v :: tl)) (List.length hd) = Some v.
Proof.
  induction hd; simpl; auto.
Qed.

(*@ lib *)
Lemma list_set_app {A : Type} (hd tl : list A)(vp v : A) :
  list_set (length hd) v (hd ++ vp :: tl) = hd ++ v :: tl.
Proof. induction hd; simpl; [reflexivity | f_equal; exact IHhd]. Qed.

Lemma remove_nth_mid {A : Type} (hd tl : list A)(x : A) : remove_nth (length hd) (hd ++ x :: tl) = hd ++ tl.
Proof. induction hd as [|h hd IH]; cbn; [reflexivity | rewrite IH; reflexivity]. Qed.

Lemma remove_nth_nil {A : Type} (i : nat) : remove_nth i (@nil A) = [].
Proof. destruct i; reflexivity. Qed.

Lemma remove_nth_app_l {A : Type} (i : nat)(a b : list A) :
  i < length a -> remove_nth i (a ++ b) = remove_nth i a ++ b.
Proof.
  revert i; induction a as [|x a IH]; intros [|i] H; cbn in *; try lia; [reflexivity |].
  rewrite IH by lia; reflexivity.
Qed.

Lemma remove_nth_app_r {A : Type} (i : nat)(a b : list A) :
  length a <= i -> remove_nth i (a ++ b) = a ++ remove_nth (i - length a) b.
Proof.
  revert i; induction a as [|x a IH]; intros i H; cbn in *; [rewrite Nat.sub_0_r; reflexivity |].
  destruct i as [|i]; [lia |]; cbn; rewrite IH by lia; reflexivity.
Qed.

Lemma remove_nth_In {A : Type} (i : nat)(l : list A)(x w : A) :
  nth_error l i = Some w -> In x l -> x <> w -> In x (remove_nth i l).
Proof.
  revert i; induction l as [|y l IH]; intros [|i] Hw Hx Hne; cbn in *; try discriminate.
  - injection Hw as <-; destruct Hx as [<- | Hx]; [contradiction | exact Hx].
  - destruct Hx as [<- | Hx]; [left; reflexivity | right; exact (IH i Hw Hx Hne)].
Qed.

(*@ lib *)
Lemma nth_error_list_set {A : Type} (n : nat)(a : A)(l : list A) :
  nth_error l n <> None -> nth_error (list_set n a l) n = Some a.
Proof.
  revert n; induction l as [|h t IH]; intros [|n] H; simpl in *; try contradiction; try reflexivity.
  apply IH; exact H.
Qed.

(*@ lib *)
Lemma nth_error_list_set_other {A : Type} (n m : nat)(a : A)(l : list A) :
  m <> n -> nth_error (list_set n a l) m = nth_error l m.
Proof.
  revert n m; induction l as [|h t IH]; intros [|n] [|m] H; simpl; try reflexivity; try congruence.
  apply IH; congruence.
Qed.

(*@ lib *)
Lemma list_set_set_same {A : Type} (n : nat)(a a' : A)(l : list A) :
  list_set n a (list_set n a' l) = list_set n a l.
Proof. revert n; induction l; intros [|n]; simpl; try reflexivity; rewrite IHl; reflexivity. Qed.

(*@ lib *)
Lemma list_set_comm {A : Type} (n m : nat)(a b : A)(l : list A) :
  m <> n -> list_set n a (list_set m b l) = list_set m b (list_set n a l).
Proof.
  revert n m; induction l; intros [|n] [|m] H; simpl; try reflexivity; try congruence.
  rewrite IHl; [reflexivity | congruence].
Qed.

(*@ lib *)
Lemma list_set_self {A : Type} (n : nat)(a : A)(l : list A) :
  nth_error l n = Some a -> list_set n a l = l.
Proof.
  revert n; induction l as [|h t IH]; intros [|n] H; simpl in *; try discriminate.
  1: injection H as <-; reflexivity.
  rewrite IH by exact H; reflexivity.
Qed.

Lemma list_set_map {A B : Type} (f : A -> B)(n : nat)(a : A)(l : list A) :
  list_set n (f a) (map f l) = map f (list_set n a l).
Proof. revert n; induction l as [|h t IH]; intros [|n]; simpl; [reflexivity | reflexivity | reflexivity | rewrite IH; reflexivity]. Qed.

Lemma perm_two_front {A : Type} (hd md tl : list A) (x y : A) :
  Permutation (hd ++ x :: md ++ y :: tl) (x :: y :: hd ++ md ++ tl).
Proof.
  eapply perm_trans; [apply Permutation_sym; apply Permutation_middle|].
  apply perm_skip; rewrite app_assoc.
  eapply perm_trans; [apply Permutation_sym; apply Permutation_middle|].
  rewrite <- app_assoc; apply Permutation_refl.
Qed.

Lemma list_set_app_r {A : Type} (l1 l2 : list A) (i : nat) (a : A) :
  list_set (length l1 + i) a (l1 ++ l2) = l1 ++ list_set i a l2.
Proof. induction l1 as [| h l1 IH]; simpl; [reflexivity | rewrite IH; reflexivity]. Qed.

Lemma firstn_list_set {A : Type} m n (y : A) l :
  firstn m (list_set n y l) = if n <? m then list_set n y (firstn m l) else firstn m l.
Proof.
  revert m n; induction l as [| h l IH]; intros [| m] [| n]; simpl; try reflexivity;
    try (destruct (_ <? _); reflexivity); rewrite IH; destruct (_ <? _); reflexivity.
Qed.

Lemma skipn_list_set {A : Type} m n (y : A) l :
  skipn m (list_set n y l) = if n <? m then skipn m l else list_set (n - m) y (skipn m l).
Proof.
  revert m n; induction l as [| h l IH]; intros [| m] [| n]; simpl; try reflexivity.
  all: try (destruct (_ <? _); reflexivity).
  all: try (rewrite IH; destruct (_ <? _); reflexivity).
  destruct (_ <? _); [reflexivity | destruct (n - m); reflexivity].
Qed.

Lemma length_list_set {A : Type} n (a : A) l : length (list_set n a l) = length l.
Proof. revert n; induction l as [| h l IH]; intros [| n]; simpl; rewrite ?IH; reflexivity. Qed.

Lemma list_set_app_l {A : Type} (l1 l2 : list A) i a : i < length l1 -> list_set i a (l1 ++ l2) = list_set i a l1 ++ l2.
Proof. revert i; induction l1 as [| h l1 IH]; intros [| i] Hi; simpl in *; try lia; [reflexivity | rewrite IH by lia; reflexivity]. Qed.

Lemma NoDup_app_disjoint {A : Type} (l1 l2 : list A) :
  NoDup (l1 ++ l2) -> forall a, In a l1 -> In a l2 -> False.
Proof.
  induction l1 as [|x l1 IH]; intros Hnd a Ha1 Ha2; [destruct Ha1|].
  inversion Hnd as [| ? ? Hx Hnd']; subst.
  destruct Ha1 as [<-|Ha1]; [apply Hx; apply in_or_app; right; exact Ha2 | exact (IH Hnd' a Ha1 Ha2)].
Qed.

Lemma flat_map_in_perm {A B : Type} (g : A -> list B) (l : list A) (x : A) :
  In x l -> exists r, Permutation (flat_map g l) (g x ++ r).
Proof.
  intro H; destruct (in_split _ _ H) as (l1 & l2 & ->).
  exists (flat_map g l1 ++ flat_map g l2); rewrite flat_map_app; simpl; apply Permutation_app_swap_app.
Qed.

Lemma perm_index {A : Type} (l1 l2 : list A) (k : nat) (x : A) :
  Permutation l1 l2 -> nth_error l2 k = Some x ->
  exists k', nth_error l1 k' = Some x /\ forall y, Permutation (list_set k' y l1) (list_set k y l2).
Proof.
  intros Hp Hk; destruct (nth_error_split _ _ Hk) as (l2a & l2b & -> & <-).
  assert (Hin : In x l1) by (apply (Permutation_in _ (Permutation_sym Hp)); apply in_elt).
  destruct (in_split _ _ Hin) as (l1a & l1b & ->).
  exists (length l1a); split; [apply nth_error_length | intro y].
  rewrite !list_set_app; apply Permutation_elt; exact (Permutation_app_inv _ _ _ _ _ Hp).
Qed.

Lemma nth_error_mid_ne {A : Type} (hd tl : list A) (x y : A) (r : nat) :
  r <> length hd -> nth_error (hd ++ x :: tl) r = nth_error (hd ++ y :: tl) r.
Proof.
  intro Hne; destruct (Nat.lt_ge_cases r (length hd)) as [Hlt | Hge].
  - rewrite !nth_error_app1 by exact Hlt; reflexivity.
  - rewrite !nth_error_app2 by exact Hge; destruct (r - length hd) as [|d] eqn:E; [lia | reflexivity].
Qed.

Lemma list_set_other_mid {A : Type} (hd tl : list A) (y : A) (r : nat) :
  r <> length hd -> exists hd' tl', length hd' = length hd /\ forall x, list_set r y (hd ++ x :: tl) = hd' ++ x :: tl'.
Proof.
  intro Hne; destruct (Nat.lt_ge_cases r (length hd)) as [Hlt | Hge].
  - exists (list_set r y hd), tl; split; [apply length_list_set | intro x; rewrite list_set_app_l by exact Hlt; reflexivity].
  - exists hd, (list_set (r - S (length hd)) y tl); split; [reflexivity | intro x].
    replace r with (length hd + (r - length hd)) at 1 by lia; rewrite list_set_app_r.
    replace (r - length hd) with (S (r - S (length hd))) by lia; reflexivity.
Qed.

Lemma list_set_app_ge {A : Type} (l1 l2 : list A) (i : nat) (a : A) :
  length l1 <= i -> list_set i a (l1 ++ l2) = l1 ++ list_set (i - length l1) a l2.
Proof. intro H; replace i with (length l1 + (i - length l1)) at 1 by lia; apply list_set_app_r. Qed.

Lemma In_list_set {A : Type} (l : list A) (i : nat) (x y r : A) :
  In x l -> nth_error l i = Some r -> x <> r -> In x (list_set i y l).
Proof.
  intros Hx Hr Hne; destruct (In_nth_error _ _ Hx) as [j Hj].
  apply nth_error_In with (n := j); rewrite nth_error_list_set_other; [exact Hj | intros ->; rewrite Hj in Hr; injection Hr as ->; exact (Hne eq_refl)].
Qed.

Lemma concat_list_set {A : Type} (X : list (list A)) (i : nat) (e : A) :
  nth_error (concat X) i = Some e ->
  exists j B k, nth_error X j = Some B /\ nth_error B k = Some e /\
    forall e', concat (list_set j (list_set k e' B) X) = list_set i e' (concat X).
Proof.
  revert i; induction X as [|B X IH]; intros i Hi; [destruct i; discriminate Hi |]; cbn in Hi |- *.
  destruct (Nat.lt_ge_cases i (length B)) as [H | H].
  - exists 0, B, i; split; [reflexivity | split; [rewrite <- (nth_error_app1 _ (concat X) H); exact Hi |]].
    intro e'; cbn; symmetry; apply list_set_app_l; exact H.
  - rewrite nth_error_app2 in Hi by exact H.
    destruct (IH _ Hi) as [j [B' [k [HB [Hk Hc]]]]].
    exists (S j), B', k; split; [exact HB | split; [exact Hk |]].
    intro e'; cbn; rewrite Hc, list_set_app_ge by exact H; reflexivity.
Qed.

Lemma fold_max_in x xs : In x xs -> x <= fold_right Nat.max 0 xs.
Proof. induction xs as [| y xs IH]; simpl; [intros [] | intros [<- | H]; [lia | specialize (IH H); lia]]. Qed.

Lemma perm_set_at {X : Type} (la lb : list X) j i x x' :
  Permutation la lb -> nth_error la j = Some x -> nth_error lb i = Some x -> Permutation (list_set j x' la) (list_set i x' lb).
Proof.
  intros Hp Hj Hi.
  destruct (nth_error_split _ _ Hj) as (a1 & a2 & -> & Ha1); destruct (nth_error_split _ _ Hi) as (b1 & b2 & -> & Hb1).
  rewrite <- Ha1, <- Hb1, <- (Nat.add_0_r (length a1)), <- (Nat.add_0_r (length b1)), !list_set_app_r; simpl.
  apply Permutation_app_inv in Hp; apply Permutation_trans with (x' :: a1 ++ a2); [apply Permutation_sym, Permutation_middle |].
  apply Permutation_trans with (x' :: b1 ++ b2); [apply perm_skip, Hp | apply Permutation_middle].
Qed.

(** * Swapping two neighbours *)

(** [lswap k l] swaps the elements at [k] and [S k]. *)
Fixpoint lswap {A : Type} (k : nat) (l : list A) {struct l} : list A :=
  match l with
  | [] => []
  | x :: tl =>
      match k with
      | 0 => match tl with y :: tl' => y :: x :: tl' | [] => [x] end
      | S k => x :: lswap k tl
      end
  end.

Definition sw_idx (k n : nat) : nat := if Nat.eqb n k then S k else if Nat.eqb n (S k) then k else n.

Lemma sw_idx_invol k n : sw_idx k (sw_idx k n) = n.
Proof.
  unfold sw_idx; destruct (Nat.eqb_spec n k) as [-> | H1]; [rewrite (proj2 (Nat.eqb_neq (S k) k)) by lia; rewrite Nat.eqb_refl; reflexivity |].
  destruct (Nat.eqb_spec n (S k)) as [-> | H2]; [rewrite Nat.eqb_refl; reflexivity |].
  rewrite (proj2 (Nat.eqb_neq n k)) by exact H1; rewrite (proj2 (Nat.eqb_neq n (S k))) by exact H2; reflexivity.
Qed.

Lemma sw_idx_S k n : sw_idx (S k) (S n) = S (sw_idx k n).
Proof. unfold sw_idx; simpl; destruct (Nat.eqb n k); [reflexivity | destruct (Nat.eqb n (S k)); reflexivity]. Qed.

Lemma nth_error_lswap {A : Type} k (l : list A) n : S k < length l -> nth_error (lswap k l) n = nth_error l (sw_idx k n).
Proof.
  revert k n; induction l as [| x l IH]; intros k n H; simpl in H; [lia |].
  destruct k as [| k].
  - destruct l as [| y tl]; simpl in H; [lia |]; destruct n as [| [| n]]; reflexivity.
  - destruct n as [| n]; [reflexivity |]; rewrite sw_idx_S; simpl; apply IH; lia.
Qed.

Lemma list_set_lswap {A : Type} k (l : list A) n w :
  S k < length l -> list_set (sw_idx k n) w (lswap k l) = lswap k (list_set n w l).
Proof.
  revert k n; induction l as [| x l IH]; intros k n H; simpl in H; [lia |].
  destruct k as [| k].
  - destruct l as [| y tl]; simpl in H; [lia |]; destruct n as [| [| n]]; reflexivity.
  - destruct n as [| n]; [reflexivity |]; rewrite sw_idx_S; simpl; rewrite IH by lia; reflexivity.
Qed.

Lemma remove_nth_lswap {A : Type} k (l : list A) i :
  S k < length l ->
  remove_nth (sw_idx k i) (lswap k l) = remove_nth i l \/
  exists k', S k' < length (remove_nth i l) /\ remove_nth (sw_idx k i) (lswap k l) = lswap k' (remove_nth i l).
Proof.
  revert k i; induction l as [| x l IH]; intros k i H; simpl in H; [lia |].
  destruct k as [| k].
  - destruct l as [| y tl]; simpl in H; [lia |].
    destruct i as [| [| i]]; [left; reflexivity | left; reflexivity |].
    right; exists 0; split; [simpl; lia | reflexivity].
  - destruct i as [| i].
    + right; exists k; split; [simpl; lia | reflexivity].
    + rewrite sw_idx_S; simpl; destruct (IH k i ltac:(lia)) as [E | (k' & Hk & E)]; rewrite E; [left; reflexivity |].
      right; exists (S k'); split; [simpl; lia | reflexivity].
Qed.

Lemma lswap_app_r {A : Type} (h l : list A) k : lswap (length h + k) (h ++ l) = h ++ lswap k l.
Proof. induction h as [| x h IH]; [reflexivity | simpl; rewrite IH; reflexivity]. Qed.

Lemma lswap_app_l {A : Type} (l m : list A) k : S k < length l -> lswap k (l ++ m) = lswap k l ++ m.
Proof.
  revert k; induction l as [| x l IH]; intros k H; simpl in H; [lia |].
  destruct k as [| k]; [destruct l as [| y tl]; simpl in H; [lia | reflexivity] |].
  simpl; rewrite IH by lia; reflexivity.
Qed.

Lemma Forall2_lswap {A B : Type} (R : A -> B -> Prop) k a b : Forall2 R a b -> Forall2 R (lswap k a) (lswap k b).
Proof.
  intro H; revert k; induction H as [| x y a b Hxy H IH]; intro k; [destruct k; constructor |].
  destruct k as [| k]; simpl; [| constructor; [exact Hxy | apply IH]].
  destruct H as [| x' y' a' b' Hxy' H']; simpl; repeat constructor; assumption.
Qed.

Lemma Permutation_lswap {A : Type} k (l : list A) : Permutation (lswap k l) l.
Proof.
  revert k; induction l as [| x [| y tl] IH]; intros [| k]; simpl in *; try reflexivity.
  - apply perm_swap.
  - apply perm_skip, IH.
Qed.

Lemma perm_lswaps {A : Type} (l l' : list A) :
  Permutation l l' -> clos_refl_trans (list A) (fun a b => exists k, S k < length b /\ a = lswap k b) l l'.
Proof.
  induction 1 as [| x l l' _ IH | x y l | l l' l'' _ IH1 _ IH2].
  - apply rt_refl.
  - induction IH as [a b (k & Hk & ->) | a | a b c _ IHa _ IHb]; [| apply rt_refl | exact (rt_trans _ _ _ _ _ IHa IHb)].
    apply rt_step; exists (S k); split; [simpl; lia | reflexivity].
  - apply rt_step; exists 0; split; [simpl; lia | reflexivity].
  - exact (rt_trans _ _ _ _ _ IH1 IH2).
Qed.

Lemma remove_nth_list_set_same {A : Type} r (x : A) l : remove_nth r (list_set r x l) = remove_nth r l.
Proof. revert r; induction l as [| y l IH]; intros [| r]; simpl; rewrite ?IH; reflexivity. Qed.

Lemma list_set_nil {A : Type} i (v : A) : list_set i v [] = [].
Proof. destruct i; reflexivity. Qed.

(** The index [r0] takes once [r] is removed. *)
Definition idx_after (r r0 : nat) : nat := if Nat.ltb r0 r then r0 else pred r0.

Lemma remove_nth_list_set_other {A : Type} r r0 (x : A) l :
  r <> r0 -> remove_nth r (list_set r0 x l) = list_set (idx_after r r0) x (remove_nth r l).
Proof.
  revert r r0; induction l as [| y l IH]; intros r r0 H; [rewrite list_set_nil, !remove_nth_nil, list_set_nil; reflexivity |].
  destruct r as [| r], r0 as [| r0]; [lia | reflexivity | reflexivity |].
  simpl; rewrite IH by lia; unfold idx_after.
  destruct (Nat.ltb_spec r0 r), (Nat.ltb_spec (S r0) (S r)); try lia; [reflexivity |].
  destruct r0; [lia | reflexivity].
Qed.

Lemma nth_error_remove_nth_other {A : Type} r r0 (l : list A) :
  r <> r0 -> nth_error (remove_nth r l) (idx_after r r0) = nth_error l r0.
Proof.
  revert r r0; induction l as [| y l IH]; intros r r0 H; [rewrite remove_nth_nil, !nth_error_nil; reflexivity |].
  destruct r as [| r], r0 as [| r0]; [lia | reflexivity | reflexivity |].
  simpl; rewrite <- (IH r r0) by lia; unfold idx_after.
  destruct (Nat.ltb_spec r0 r), (Nat.ltb_spec (S r0) (S r)); try lia; [reflexivity |].
  destruct r0; [lia | reflexivity].
Qed.

Lemma Forall_list_set {A : Type} (P : A -> Prop) i y l : P y -> Forall P l -> Forall P (list_set i y l).
Proof. intros Hy Hl; revert i; induction Hl as [| x l Hx Hl IH]; intros [| i]; simpl; constructor; auto. Qed.

Lemma Forall_remove_nth {A : Type} (P : A -> Prop) i l : Forall P l -> Forall P (remove_nth i l).
Proof. intro Hl; revert i; induction Hl as [| x l Hx Hl IH]; intros [| i]; simpl; auto. Qed.

Lemma in_list_set_inv {A : Type} i (y x : A) l : In x (list_set i y l) -> x = y \/ In x l.
Proof.
  revert i; induction l as [| z l IH]; intros [| i] H; simpl in *; try contradiction.
  - destruct H as [<- | H]; [left; reflexivity | right; right; exact H].
  - destruct H as [<- | H]; [right; left; reflexivity | destruct (IH i H) as [E | H']; [left; exact E | right; right; exact H']].
Qed.

Lemma Forall2_list_set {A B : Type} (R : A -> B -> Prop) (n : nat) (x : A) (y : B) (l : list A) (l' : list B) :
  Forall2 R l l' -> R x y -> Forall2 R (list_set n x l) (list_set n y l').
Proof. intros H; revert n; induction H; intros [| n] Hr; simpl; constructor; auto. Qed.

Lemma Forall2_same {A : Type} (R : A -> A -> Prop) l : (forall x, R x x) -> Forall2 R l l.
Proof. intro H; induction l; constructor; auto. Qed.

Lemma app_last_cases {A : Type} (hd tl P : list A) (a x : A) :
  hd ++ [a] ++ tl = P ++ [x] -> (hd = P /\ a = x /\ tl = []) \/ (exists tl', tl = tl' ++ [x] /\ P = hd ++ [a] ++ tl').
Proof.
  intro E; destruct tl as [| y tl] using rev_ind.
  - left; rewrite app_nil_r in E; apply app_inj_tail in E as [-> ->]; split; [reflexivity | split; reflexivity].
  - right; rewrite !app_assoc in E; apply app_inj_tail in E as [E ->].
    exists tl; split; [reflexivity | rewrite <- E, <- app_assoc; reflexivity].
Qed.

Lemma count_split (xs ys : list nat) l : count_occ Nat.eq_dec (xs ++ ys) l = 1 -> In l xs -> ~ In l ys.
Proof.
  rewrite count_occ_app; intros E Hx Hy; apply (count_occ_In Nat.eq_dec) in Hx; apply (count_occ_In Nat.eq_dec) in Hy; lia.
Qed.

Lemma count_split_r (xs ys : list nat) l : count_occ Nat.eq_dec (xs ++ ys) l = 1 -> In l ys -> ~ In l xs.
Proof. rewrite count_occ_app; intros E Hy Hx; apply (count_occ_In Nat.eq_dec) in Hx; apply (count_occ_In Nat.eq_dec) in Hy; lia. Qed.

Lemma count_in_r (xs ys : list nat) l : count_occ Nat.eq_dec (xs ++ ys) l = 1 -> ~ In l xs -> count_occ Nat.eq_dec ys l = 1.
Proof. rewrite count_occ_app; intros E Hx; apply (count_occ_not_In Nat.eq_dec) in Hx; lia. Qed.

Lemma count_in_l (xs ys : list nat) l : count_occ Nat.eq_dec (xs ++ ys) l = 1 -> ~ In l ys -> count_occ Nat.eq_dec xs l = 1.
Proof. rewrite count_occ_app; intros E Hy; apply (count_occ_not_In Nat.eq_dec) in Hy; lia. Qed.

Lemma in_remove_nth {X : Type} (L : list X) j y : In y (remove_nth j L) -> In y L.
Proof.
  revert j; induction L as [| x L IH]; intros [| j] H; cbn in H; try contradiction; [right; exact H |].
  destruct H as [<- | H]; [left; reflexivity | right; exact (IH _ H)].
Qed.

Lemma remove_nth_perm {X : Type} (L : list X) j x : nth_error L j = Some x -> Permutation L (x :: remove_nth j L).
Proof.
  intro H; destruct (nth_error_split _ _ H) as (l1 & l2 & -> & <-).
  rewrite remove_nth_mid; apply Permutation_sym, Permutation_middle.
Qed.

Lemma remove_nth_perm_eq {X : Type} (L : list X) j k x : nth_error L j = Some x -> nth_error L k = Some x -> Permutation (remove_nth j L) (remove_nth k L).
Proof. intros Hj Hk; exact (Permutation_cons_inv (perm_trans (Permutation_sym (remove_nth_perm _ _ _ Hj)) (remove_nth_perm _ _ _ Hk))). Qed.

Lemma length_remove_nth {X : Type} (L : list X) j x : nth_error L j = Some x -> S (length (remove_nth j L)) = length L.
Proof. intro H; exact (eq_sym (Permutation_length (remove_nth_perm _ _ _ H))). Qed.

Lemma nodup_count (xs : list nat) l : NoDup xs -> In l xs -> count_occ Nat.eq_dec xs l = 1.
Proof. intros Hn Hi; exact (proj1 (NoDup_count_occ' Nat.eq_dec xs) Hn l Hi). Qed.

(*@ lib *)
Lemma map_id_ext {A : Type} (f : A -> A)(l : list A) :
  (forall x, In x l -> f x = x) -> map f l = l.
Proof. intro H; etransitivity; [apply map_ext_in; exact H | apply map_id]. Qed.

(*@ lib *)
Lemma concat_perm {A} (l l' : list (list A)) : Permutation l l' -> Permutation (concat l) (concat l').
Proof.
  induction 1; simpl; [reflexivity | apply Permutation_app_head; assumption | | eapply Permutation_trans; eassumption].
  rewrite !app_assoc; apply Permutation_app_tail, Permutation_app_comm.
Qed.

Lemma Forall2_repeat {A B} (R : A -> B -> Prop) a b k : R a b -> Forall2 R (repeat a k) (repeat b k).
Proof. intro H; induction k; simpl; constructor; assumption. Qed.

Lemma flat_map_nil_of {A B} (f : A -> list B) a : (forall e, In e a -> f e = []) -> flat_map f a = [].
Proof.
  induction a as [| x a IH]; intro H; simpl; [reflexivity |].
  rewrite (H x (or_introl eq_refl)), IH; [reflexivity | intros e He; exact (H e (or_intror He))].
Qed.

Lemma nth_error_map_inv {A B : Type} (f : A -> B) (l : list A) (n : nat) (y : B) :
  nth_error (map f l) n = Some y -> exists x, nth_error l n = Some x /\ f x = y.
Proof.
  rewrite nth_error_map; destruct (nth_error l n) as [x |]; simpl; intro E; [| discriminate].
  injection E as <-; exists x; split; reflexivity.
Qed.

Lemma Forall2_perm_r {A B : Type} (R : A -> B -> Prop) (l1 : list A) (l2 l2' : list B) :
  Forall2 R l1 l2 -> Permutation l2 l2' -> exists l1', Permutation l1 l1' /\ Forall2 R l1' l2'.
Proof.
  intros HF HP; revert l1 HF; induction HP as [| x l l' _ IH | y x l | l l' l'' _ IH1 _ IH2]; intros l1 HF.
  - inversion HF; subst; exists []; split; constructor.
  - inversion HF as [| a ? l0 ? Ha HF']; subst.
    destruct (IH _ HF') as [l3 [P3 F3]]; exists (a :: l3); split; [apply perm_skip; exact P3 | constructor; assumption].
  - inversion HF as [| b ? l0 ? Hb HF']; subst; inversion HF' as [| a ? l1' ? Ha HF'']; subst.
    exists (a :: b :: l1'); split; [apply perm_swap | repeat constructor; assumption].
  - destruct (IH1 _ HF) as [l3 [P3 F3]]; destruct (IH2 _ F3) as [l4 [P4 F4]].
    exists l4; split; [exact (perm_trans P3 P4) | exact F4].
Qed.

Lemma Forall2_In_l {A B : Type} (R : A -> B -> Prop) (a : list A) (b : list B) (x : A) :
  Forall2 R a b -> In x a -> exists y, In y b /\ R x y.
Proof.
  induction 1 as [| x' y a b Hxy _ IH]; intro Hin; [destruct Hin |].
  destruct Hin as [<- | Hin]; [exists y; split; [left; reflexivity | exact Hxy] |].
  destruct (IH Hin) as [y' [Hy' Hr]]; exists y'; split; [right; exact Hy' | exact Hr].
Qed.

Lemma Forall2_concat {A B : Type} (R : A -> B -> Prop) (a : list (list A)) (b : list (list B)) :
  Forall2 (Forall2 R) a b -> Forall2 R (concat a) (concat b).
Proof. induction 1; simpl; [constructor | apply Forall2_app; assumption]. Qed.
