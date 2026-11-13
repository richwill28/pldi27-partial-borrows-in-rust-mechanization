Require Export Mechanization.semantics.views.common.operations.ViewsOperations.
From Stdlib Require Import List Lia.
Require Export Mechanization.proofs.views.syntax.Syntax.
Import ListNotations.

Definition dp_is_prefix (pref pi : direct_path) :=
  exists suf,
    pref ++ suf = pi.

Definition dp_nested (pi1 pi2 : direct_path) :=
  dp_is_prefix pi1 pi2 \/ dp_is_prefix pi2 pi1.

Definition dp_disjoint (pi1 pi2 : direct_path) :=
  ~ dp_nested pi1 pi2.

Lemma dp_disjoint_cons (s : dp_segment) (a b : direct_path) :
  dp_disjoint (s :: a) (s :: b) -> dp_disjoint a b.
Proof.
  intros H [[suf E]|[suf E]]; apply H; [left|right]; exists suf; simpl; rewrite E; reflexivity.
Qed.

Lemma dp_disjoint_nil_l (a : direct_path) : ~ dp_disjoint [] a.
Proof. intro H; apply H; left; exists a; reflexivity. Qed.

Lemma dp_disjoint_nil_r (a : direct_path) : ~ dp_disjoint a [].
Proof. intro H; apply H; right; exists a; reflexivity. Qed.

Lemma dp_segment_eq_dec (a b : dp_segment) : {a = b} + {a <> b}.
Proof. decide equality; [apply PeanoNat.Nat.eq_dec | apply viewpoint_eq_dec]. Qed.

Lemma dp_is_prefix_dec (a b : direct_path) : {dp_is_prefix a b} + {~ dp_is_prefix a b}.
Proof.
  revert b; induction a as [| s a IH]; intros [| s' b].
  - left; exists []; reflexivity.
  - left; exists (s' :: b); reflexivity.
  - right; intros [suf E]; discriminate.
  - destruct (dp_segment_eq_dec s s') as [<- | Hs].
    + destruct (IH b) as [Hp | Hn]; [left; destruct Hp as [suf E]; exists suf; simpl; rewrite E; reflexivity |].
      right; intros [suf E]; injection E as E; apply Hn; exists suf; exact E.
    + right; intros [suf E]; injection E as E _; congruence.
Qed.

(** Two paths: one extends the other, or they are disjoint. *)
Lemma dp_cases (a b : direct_path) :
  (exists s, b = a ++ s) \/ (exists seg s, a = b ++ seg :: s) \/ dp_disjoint a b.
Proof.
  destruct (dp_is_prefix_dec a b) as [[s E] | H1]; [left; exists s; symmetry; exact E |].
  destruct (dp_is_prefix_dec b a) as [[[| seg s] E] | H2].
  - left; exists []; rewrite <- E, !app_nil_r; reflexivity.
  - right; left; exists seg, s; symmetry; exact E.
  - right; right; intros [H | H]; [exact (H1 H) | exact (H2 H)].
Qed.

Fixpoint dp_strip (pre d : direct_path) : option direct_path :=
  match pre, d with
  | [], _ => Some d
  | s :: pre', s' :: d' => if dp_segment_eq_dec s s' then dp_strip pre' d' else None
  | _, _ => None
  end.

Lemma dp_strip_some pre d s : dp_strip pre d = Some s <-> d = pre ++ s.
Proof.
  revert d; induction pre as [| a pre IH]; intro d.
  - simpl; split; [intro H; injection H as ->; reflexivity | intros ->; reflexivity].
  - destruct d as [| b d]; simpl; [split; [discriminate | intro E; discriminate E] |].
    destruct (dp_segment_eq_dec a b) as [<- | Hne].
    + rewrite IH; split; [intros ->; reflexivity | intro E; injection E as E; exact E].
    + split; [discriminate | intro E; injection E as E _; congruence].
Qed.

Lemma dp_strip_none pre d : dp_strip pre d = None <-> ~ dp_is_prefix pre d.
Proof.
  split.
  - intros H [s E]; symmetry in E; apply dp_strip_some in E; congruence.
  - intro H; destruct (dp_strip pre d) as [s|] eqn:E; [| reflexivity].
    exfalso; apply H; exists s; symmetry; apply dp_strip_some; exact E.
Qed.

Lemma dp_disjoint_ext a b s s' : dp_disjoint a b -> a ++ s <> b ++ s'.
Proof.
  intros H E; destruct (app_eq_app _ _ _ _ E) as [l [[-> _] | [-> _]]]; apply H;
    [right | left]; exists l; reflexivity.
Qed.

Lemma inside_cons s dp : dp_inside_borrowed_val dp -> dp_inside_borrowed_val (s :: dp).
Proof. intros [H | (q & H)]; [left; right; exact H | right; exists q; right; exact H]. Qed.

Lemma inside_app a b : dp_inside_borrowed_val (a ++ b) -> dp_inside_borrowed_val a \/ dp_inside_borrowed_val b.
Proof.
  intros [H | (q & H)]; apply in_app_or in H as [H | H];
    [left; left | right; left | left; right; exists q | right; right; exists q]; exact H.
Qed.

Lemma inside_app_r a b : dp_inside_borrowed_val b -> dp_inside_borrowed_val (a ++ b).
Proof. intros [H | (q & H)]; [left | right; exists q]; apply in_or_app; right; exact H. Qed.

Lemma inside_app_l a b : dp_inside_borrowed_val a -> dp_inside_borrowed_val (a ++ b).
Proof. intros [H | (q & H)]; [left | right; exists q]; apply in_or_app; left; exact H. Qed.

Lemma prefix_strict_contra d seg s : ~ dp_is_prefix (d ++ seg :: s) d.
Proof. intros [s' E]; apply (f_equal (@length _)) in E; rewrite !length_app in E; simpl in E; lia. Qed.

Lemma strict_prefix_dec (d d' : direct_path) : (exists seg s, d' = d ++ seg :: s) \/ ~ (exists seg s, d' = d ++ seg :: s).
Proof.
  destruct (dp_cases d d') as [[[| seg s] ->] | [(seg & s & ->) | Hd]].
  - right; intros (seg & s & E); rewrite app_nil_r in E; apply (f_equal (@length _)) in E;
      rewrite length_app in E; simpl in E; lia.
  - left; exists seg, s; reflexivity.
  - right; intros (seg' & s' & E); apply (f_equal (@length _)) in E; rewrite !length_app in E; simpl in E; lia.
  - right; intros (seg & s & ->); apply Hd; left; exists (seg :: s); reflexivity.
Qed.

Lemma prefix_chain d d' d'' s : dp_is_prefix d d' -> d'' = d' ++ s -> dp_is_prefix d d''.
Proof. intros [s' <-] ->; exists (s' ++ s); rewrite app_assoc; reflexivity. Qed.

Lemma in_push_back s dp : In PiUnloan (push_back s dp) -> In PiUnloan dp \/ s = PiUnloan.
Proof. unfold push_back; intro H; apply in_app_or in H as [H | [H | []]]; [left | right]; assumption. Qed.

Lemma not_inside_nil : ~ dp_inside_borrowed_val [].
Proof. intros [[] | (q & [])]. Qed.

Lemma inside_proj n dp : dp_inside_borrowed_val (PiProj n :: dp) -> dp_inside_borrowed_val dp.
Proof. intros [[E | H] | (q & [E | H])]; try discriminate; [left | right; exists q]; exact H. Qed.

Lemma inside_push_back s dp : dp_inside_borrowed_val (push_back s dp) -> dp_inside_borrowed_val dp \/ s = PiUnloan \/ exists q, s = PiUnbor q.
Proof.
  unfold push_back; intro H; apply inside_app in H as [H | [[H | []] | (q & [H | []])]]; auto.
  right; right; exists q; exact H.
Qed.

Lemma not_inside_child d n : ~ dp_inside_borrowed_val d -> ~ dp_inside_borrowed_val (d ++ [PiProj n]).
Proof. intros H Hc; apply inside_app in Hc as [Hc | [[E | []] | (q & [E | []])]]; [exact (H Hc) | discriminate | discriminate]. Qed.

Lemma projected_type_compose T p1 p2 :
  projected_type T (projection_compose p1 p2) =
  match projected_type T p1 with Some u => projected_type u p2 | None => None end.
Proof.
  revert T; induction p1 as [| p1 IH | n p1 IH]; intro T; simpl; [reflexivity | |].
  - destruct T; try reflexivity; apply IH.
  - destruct T, n as [| [| n]]; try reflexivity; apply IH.
Qed.

Lemma viewpoint_type_projected t q u :
  viewpoint_type t q = Some u -> projected_type t (vp_to_projection q) = Some u.
Proof. destruct q, t; simpl; congruence. Qed.

Lemma projected_type_vp t q u p :
  viewpoint_type t q = Some u -> projected_type t (projection_compose (vp_to_projection q) p) = projected_type u p.
Proof. intro E; rewrite projected_type_compose, (viewpoint_type_projected _ _ _ E); reflexivity. Qed.
