Require Export Mechanization.semantics.vanilla.symbolic.operations.ValueOperations.
Require Import Mechanization.syntax.vanilla.Syntax Mechanization.semantics.common.operations.CommonOperations Mechanization.semantics.vanilla.common.operations.VanillaOperations.
Require Import Stdlib.Strings.String.
Require Import Mechanization.semantics.common.data.Base Mechanization.proofs.common.lib Mechanization.proofs.common.operations.CommonOperations.
Require Import Mechanization.semantics.vanilla.symbolic.data.Values.
Require Import Stdlib.Lists.List.
Import ListNotations.
From Stdlib Require Import Bool.
From Stdlib Require Import Arith.PeanoNat.
Require Import Mechanization.semantics.vanilla.common.operations.VanillaOperations.
Require Import Mechanization.proofs.vanilla.common.operations.VanillaOperations.

Definition no_shr_loans (v : val) : Prop := not (has_shr_loan v).

Inductive val_kind : Type :=
| KMutLoan
| KShrLoan
| KPair
| KLeft
| KRight
| KMutBor
| KShrBor
| KSym
| KBot
| KIgnored
| KUnit.

Definition get_val_kind(v : val) : val_kind :=
  match v with
  | VMutLoan _ _ => KMutLoan
  | VShrLoan _ _ => KShrLoan
  | VPair _ _ => KPair
  | VLeft _ _ => KLeft
  | VRight _ _ => KRight
  | VMutBor _ _ => KMutBor
  | VShrBor _ _ => KShrBor
  | VSymbolic _ => KSym
  | VBot _ => KBot
  | VIgnored _ => KIgnored
  | VUnit => KUnit
  end.

(* Some node below [v] has head constructor [K]. *)
Definition has_kind (K : val_kind)(v : val) : Prop :=
  exists dp sv, dp_applies dp v sv /\ get_val_kind sv = K.

Fixpoint val_loan_b (l : loc) (v : val) : bool :=
  match v with
  | VMutLoan k _  => Nat.eqb k l
  | VShrLoan k v' => orb (Nat.eqb k l) (val_loan_b l v')
  | VMutBor _ v'  => val_loan_b l v'
  | VLeft v' _    => val_loan_b l v'
  | VRight _ v'   => val_loan_b l v'
  | VPair v1 v2   => orb (val_loan_b l v1) (val_loan_b l v2)
  | VShrBor _ _ | VUnit | VSymbolic _ | VBot _ | VIgnored _ => false
  end.

Fixpoint val_bor_b (l : loc) (v : val) : bool :=
  match v with
  | VMutBor k v'  => orb (Nat.eqb k l) (val_bor_b l v')
  | VShrBor k _   => Nat.eqb k l
  | VShrLoan _ v' => val_bor_b l v'
  | VLeft v' _    => val_bor_b l v'
  | VRight _ v'   => val_bor_b l v'
  | VPair v1 v2   => orb (val_bor_b l v1) (val_bor_b l v2)
  | VMutLoan _ _ | VUnit | VSymbolic _ | VBot _ | VIgnored _ => false
  end.

Definition val_loc_b (l : loc) (v : val) : bool :=
  orb (val_loan_b l v) (val_bor_b l v).

Fixpoint erase (v : val) : val :=
  match v with
  | VMutLoan _ t  => VMutLoan 0 t
  | VShrLoan _ v' => VShrLoan 0 (erase v')
  | VMutBor  _ v' => VMutBor  0 (erase v')
  | VShrBor  _ t  => VShrBor 0 t
  | VPair a b     => VPair (erase a) (erase b)
  | VLeft  v' t   => VLeft  (erase v') t
  | VRight t v'   => VRight t (erase v')
  | VUnit | VSymbolic _ | VBot _ | VIgnored _ => v
  end.

Definition same_shape (v w : val) : Prop := erase v = erase w.

(*@ struct *)
Lemma ty_of_bot_of (t : ty) : ty_of (bot_of t) = t.
Proof. induction t; simpl; try reflexivity; rewrite IHt1, IHt2; reflexivity. Qed.

(*@ struct *)
Lemma ty_of_sym_of (t : ty) : ty_of (sym_of t) = t.
Proof. induction t; simpl; try reflexivity; rewrite IHt1, IHt2; reflexivity. Qed.

Lemma dp_applies_app (dp1 dp2 : direct_path) (v w u : val) :
  dp_applies dp1 v w -> dp_applies dp2 w u -> dp_applies (dp1 ++ dp2) v u.
Proof. induction 1; intro H2; simpl; try (econstructor; eauto); exact H2. Qed.

Lemma dp_applies_split (dp1 dp2 : direct_path) (v u : val) :
  dp_applies (dp1 ++ dp2) v u -> exists w, dp_applies dp1 v w /\ dp_applies dp2 w u.
Proof.
  revert v; induction dp1 as [|s dp1 IH]; intros v H; simpl in H.
  - exists v; split; [constructor | exact H].
  - inversion H; subst.
    all: match goal with Hd : dp_applies (_ ++ _) _ _ |- _ => destruct (IH _ Hd) as [w [H1 H2]] end.
    all: exists w; split; [| exact H2].
    all: first [apply DPPair0 | apply DPPair1 | apply DPLeft | apply DPRight | apply DPUnloan | apply DPUnbor]; exact H1.
Qed.

(** The leaves of a type-directed tree are the leaves of its type. *)
Lemma sym_of_sub (dq : direct_path)(t : ty)(u : val) :
  dp_applies dq (sym_of t) u -> exists t', u = sym_of t'.
Proof.
  intro Hd; remember (sym_of t) as w eqn:Ew; revert t Ew; induction Hd; intros t2 Ew.
  1: exists t2; exact Ew.
  all: destruct t2; simpl in Ew; try discriminate Ew; injection Ew as E0 E1; subst; eauto.
Qed.

Lemma bot_of_sub (dq : direct_path)(t : ty)(u : val) :
  dp_applies dq (bot_of t) u -> exists t', u = bot_of t'.
Proof.
  intro Hd; remember (bot_of t) as w eqn:Ew; revert t Ew; induction Hd; intros t2 Ew.
  1: exists t2; exact Ew.
  all: destruct t2; simpl in Ew; try discriminate Ew; injection Ew as E0 E1; subst; eauto.
Qed.

Lemma sym_of_no_shr_loans (t : ty)(dq : direct_path)(l : loc)(u : val) :
  ~ dp_applies dq (sym_of t) (VShrLoan l u).
Proof. intro Hd; destruct (sym_of_sub _ _ _ Hd) as [t' E]; destruct t'; discriminate E. Qed.

Lemma bot_of_no_shr_loans (t : ty)(dq : direct_path)(l : loc)(u : val) :
  ~ dp_applies dq (bot_of t) (VShrLoan l u).
Proof. intro Hd; destruct (bot_of_sub _ _ _ Hd) as [t' E]; destruct t'; discriminate E. Qed.

Lemma sym_of_not_sbor (t : ty)(dq : direct_path)(l : loc)(t' : ty) :
  ~ dp_applies dq (sym_of t) (VShrBor l t').
Proof. intro Hd; destruct (sym_of_sub _ _ _ Hd) as [t2 E]; destruct t2; discriminate E. Qed.

Lemma bot_of_not_sbor (t : ty)(dq : direct_path)(l : loc)(t' : ty) :
  ~ dp_applies dq (bot_of t) (VShrBor l t').
Proof. intro Hd; destruct (bot_of_sub _ _ _ Hd) as [t2 E]; destruct t2; discriminate E. Qed.

(*@ struct *)
Lemma val_ty_shrloan (l : loc) (v : val) (t : ty) : val_ty v t -> val_ty (VShrLoan l v) t.
Proof. unfold val_ty; simpl; congruence. Qed.

(*@ struct *)
Lemma val_ty_mutbor (l : loc) (v : val) (t : ty) : val_ty v t -> val_ty (VMutBor l v) (TRef TMut t).
Proof. unfold val_ty; simpl; congruence. Qed.

(*@ struct *)
Lemma has_bottom_kind (v : val) : has_bottom v <-> has_kind KBot v.
Proof.
  split; [intros [dp [t H]]; exists dp, (VBot t); split; [exact H | reflexivity]|].
  intros [dp [sv [H E]]]; destruct sv; try discriminate; exists dp, t; exact H.
Qed.

(*@ struct *)
Lemma has_mut_loan_kind (v : val) : has_mut_loan v <-> has_kind KMutLoan v.
Proof.
  split; [intros [dp [l [t H]]]; exists dp, (VMutLoan l t); split; [exact H | reflexivity]|].
  intros [dp [sv [H E]]]; destruct sv; try discriminate; exists dp, l, t; exact H.
Qed.

(*@ struct *)
Lemma has_shr_loan_kind (v : val) : has_shr_loan v <-> has_kind KShrLoan v.
Proof.
  split; [intros [dp [l [v' H]]]; exists dp, (VShrLoan l v'); split; [exact H | reflexivity]|].
  intros [dp [sv [H E]]]; destruct sv; try discriminate; exists dp, l, sv; exact H.
Qed.

(*@ struct *)
Lemma sym_has_no_locs(t : ty) : val_has_no_locs (VSymbolic t).
Proof.
  unfold val_has_no_locs; intros l Q; inversion Q; subst.
  inversion H; subst.
  inversion H0.
Qed.

(*@ struct *)
Lemma bot_has_no_locs(t : ty) : val_has_no_locs (VBot t).
Proof.
  unfold val_has_no_locs; intros l Q; inversion Q; subst.
  inversion H; subst.
  inversion H0.
Qed.

(*@ congr relabel *)
Lemma dp_relabel (l l' : loc) (dp : direct_path) (v sv : val) :
  dp_applies dp v sv -> dp_applies dp (relabel_val l l' v) (relabel_val l l' sv).
Proof. induction 1; simpl; econstructor; eassumption. Qed.


(*@ struct *)
Lemma vcl_here (l : loc) (v : val) : is_borrow_loan l v -> val_contains_loc l v.
Proof. intro; econstructor; [apply DPNil | eassumption]. Qed.

Lemma val_contains_loc_b (l : loc) (v : val) :
  val_contains_loc l v <-> val_loc_b l v = true.
Proof.
  unfold val_loc_b; split.
  - intro H; destruct H as [l' dp v' sv Hdp Hbl].
    induction Hdp; simpl in *.
    + inversion Hbl; subst; simpl; rewrite Nat.eqb_refl;
        repeat rewrite orb_true_iff; tauto.
    + specialize (IHHdp Hbl); repeat rewrite orb_true_iff in *; tauto.
    + specialize (IHHdp Hbl); repeat rewrite orb_true_iff in *; tauto.
    + specialize (IHHdp Hbl); repeat rewrite orb_true_iff in *; tauto.
    + specialize (IHHdp Hbl); repeat rewrite orb_true_iff in *; tauto.
    + specialize (IHHdp Hbl); repeat rewrite orb_true_iff in *; tauto.
    + specialize (IHHdp Hbl); repeat rewrite orb_true_iff in *; tauto.
  - induction v; simpl; intro H; try discriminate.
    + (* VPair *)
      repeat rewrite orb_true_iff in H.
      assert (val_loan_b l v1 || val_bor_b l v1 = true \/
              val_loan_b l v2 || val_bor_b l v2 = true) as [Hc|Hc]
        by (repeat rewrite orb_true_iff; tauto).
      * destruct (IHv1 Hc) as [? dp ? sv Hdp Hbl];
          econstructor; [ eapply DPPair0; eassumption | eassumption ].
      * destruct (IHv2 Hc) as [? dp ? sv Hdp Hbl];
          econstructor; [ eapply DPPair1; eassumption | eassumption ].
    + (* VLeft *)
      destruct (IHv H) as [? dp ? sv Hdp Hbl];
        econstructor; [ eapply DPLeft; eassumption | eassumption ].
    + (* VRight *)
      destruct (IHv H) as [? dp ? sv Hdp Hbl];
        econstructor; [ eapply DPRight; eassumption | eassumption ].
    + (* VMutLoan *)
      rewrite orb_false_r in H; apply Nat.eqb_eq in H; subst.
      apply vcl_here; econstructor.
    + (* VShrLoan *)
      destruct (Nat.eqb l0 l) eqn:E.
      * apply Nat.eqb_eq in E; subst; apply vcl_here; econstructor.
      * destruct (IHv H) as [? dp ? sv Hdp Hbl];
          econstructor; [ eapply DPUnloan; eassumption | eassumption ].
    + (* VMutBor *)
      destruct (Nat.eqb l0 l) eqn:E.
      * apply Nat.eqb_eq in E; subst; apply vcl_here; econstructor.
      * destruct (IHv H) as [? dp ? sv Hdp Hbl];
          econstructor; [ eapply DPUnbor; eassumption | eassumption ].
    + (* VShrBor *)
      apply Nat.eqb_eq in H; subst; apply vcl_here; econstructor.
Qed.

(*@ struct *)
Lemma no_locs_sub (seg : dp_segment)(v u : val) :
  dp_applies [seg] v u -> val_has_no_locs v -> val_has_no_locs u.
Proof.
  intros Hd Hnl l Hc; apply (Hnl l); apply val_contains_loc_b in Hc; apply val_contains_loc_b.
  inversion Hd; subst;
    match goal with Hnil : dp_applies [] _ _ |- _ => inversion Hnil; subst end;
    unfold val_loc_b in *; simpl in *; repeat rewrite orb_true_iff in *; tauto.
Qed.

(*@ struct *)
Lemma no_locs_no_mut_loans (v : val) : val_has_no_locs v -> no_mut_loans v.
Proof. intros H [dp [m [u Hdp]]]; apply (H m); econstructor; [eassumption | constructor]. Qed.

(*@ struct *)
Lemma no_locs_no_borrows (v : val) : val_has_no_locs v -> no_borrows v.
Proof.
  intros H; split; [intros [dp [m [u Hdp]]] | intros [dp [m [u Hdp]]]];
    apply (H m); econstructor; [eassumption | constructor | eassumption | constructor].
Qed.

(*@ struct *)
Lemma ty_of_strip_outer_loans (v : val) : ty_of (strip_outer_loans v) = ty_of v.
Proof.
  induction v; simpl; try reflexivity; try assumption; try apply ty_of_sym_of; f_equal; assumption.
Qed.

Lemma ref_under dp v x : dp_applies dp v x -> contains_ref (ty_of x) = true -> contains_ref (ty_of v) = true.
Proof.
  induction 1; simpl; intro Hr; auto; try (rewrite IHdp_applies by exact Hr; reflexivity).
  all: try (rewrite IHdp_applies by exact Hr; apply Bool.orb_true_r).
Qed.

Lemma no_ref_no_locs w : contains_ref (ty_of w) = false -> no_loans w -> val_has_no_locs w.
Proof.
  intros Hr [Hml Hsl] x Hc; inversion Hc as [? dp ? sv Hd Hb]; subst.
  destruct Hb.
  - rewrite (ref_under _ _ _ Hd eq_refl) in Hr; discriminate.
  - rewrite (ref_under _ _ _ Hd eq_refl) in Hr; discriminate.
  - apply Hml; eexists _, _, _; exact Hd.
  - apply Hsl; eexists _, _, _; exact Hd.
Qed.

Lemma no_ref_no_borrows w : contains_ref (ty_of w) = false -> no_borrows w.
Proof.
  intro Hr; split; intros (dp & l & w' & Hd); rewrite (ref_under _ _ _ Hd eq_refl) in Hr; discriminate.
Qed.

(*@ struct *)
Lemma no_locs_pair_of (a b : val) :
  val_has_no_locs a -> val_has_no_locs b -> val_has_no_locs (VPair a b).
Proof.
  intros Ha Hb l Q; inversion Q as [l0 dp w sv Hd Hbl]; subst; inversion Hd; subst.
  1: inversion Hbl.
  1: eapply Ha; econstructor; eassumption.
  eapply Hb; econstructor; eassumption.
Qed.

(*@ struct *)
Lemma no_locs_left_of (a : val)(t : ty) : val_has_no_locs a -> val_has_no_locs (VLeft a t).
Proof.
  intros Ha l Q; inversion Q as [l0 dp w sv Hd Hbl]; subst; inversion Hd; subst.
  1: inversion Hbl.
  eapply Ha; econstructor; eassumption.
Qed.

(*@ struct *)
Lemma no_locs_right_of (a : val)(t : ty) : val_has_no_locs a -> val_has_no_locs (VRight t a).
Proof.
  intros Ha l Q; inversion Q as [l0 dp w sv Hd Hbl]; subst; inversion Hd; subst.
  1: inversion Hbl.
  eapply Ha; econstructor; eassumption.
Qed.

(*@ struct *)
Lemma sym_of_no_locs (t : ty) : val_has_no_locs (sym_of t).
Proof. induction t; simpl; try apply sym_has_no_locs; apply no_locs_pair_of; assumption. Qed.

(*@ struct *)
Lemma bot_of_no_locs (t : ty) : val_has_no_locs (bot_of t).
Proof. induction t; simpl; try apply bot_has_no_locs; apply no_locs_pair_of; assumption. Qed.

(*@ struct *)
Lemma sym_of_no_bottoms (t : ty) : no_bottoms (sym_of t).
Proof.
  intros [dq [t0 Hd]]; destruct (sym_of_sub _ _ _ Hd) as [t' E].
  destruct t'; discriminate E.
Qed.

(*@ struct *)
Lemma sym_of_no_mut_loans (t : ty) : no_mut_loans (sym_of t).
Proof.
  intros [dq [l [t0 Hd]]]; destruct (sym_of_sub _ _ _ Hd) as [t' E].
  destruct t'; discriminate E.
Qed.

(*@ struct *)
Lemma sym_of_no_ignored (t : ty) : no_ignored (sym_of t).
Proof.
  intros [dq [t0 Hd]]; destruct (sym_of_sub _ _ _ Hd) as [t' E].
  destruct t'; discriminate E.
Qed.

(*@ struct *)
Lemma bot_of_no_ignored (t : ty) : no_ignored (bot_of t).
Proof.
  intros [dq [t0 Hd]]; destruct (bot_of_sub _ _ _ Hd) as [t' E].
  destruct t'; discriminate E.
Qed.

(*@ struct *)
Lemma no_ignored_leaf (v : val) :
  match v with VIgnored _ => False | VUnit | VSymbolic _ | VBot _ | VMutLoan _ _ | VShrBor _ _ => True | _ => False end ->
  no_ignored v.
Proof. intros Hv [dq [t Hd]]; destruct v; try contradiction; inversion Hd; subst; exact Hv. Qed.

(*@ struct *)
Lemma no_ignored_mutbor (l : loc)(a : val) : no_ignored a -> no_ignored (VMutBor l a).
Proof. intros Ha [dq [t' Hd]]; inversion Hd; subst; apply Ha; eexists _, _; eassumption. Qed.

(*@ struct *)
Lemma no_ignored_pair (a b : val) : no_ignored a -> no_ignored b -> no_ignored (VPair a b).
Proof. intros Ha Hb [dq [t Hd]]; inversion Hd; subst; [apply Ha | apply Hb]; eexists _, _; eassumption. Qed.

(*@ struct *)
Lemma no_ignored_shrloan (l : loc)(a : val) : no_ignored a -> no_ignored (VShrLoan l a).
Proof. intros Ha [dq [t' Hd]]; inversion Hd; subst; apply Ha; eexists _, _; eassumption. Qed.

(*@ struct *)
Lemma leaf_no_bottoms (x : val) :
  match x with VUnit | VSymbolic _ | VIgnored _ | VMutLoan _ _ | VShrBor _ _ => True | _ => False end ->
  no_bottoms x.
Proof. intros Hx [dp [t Hd]]; destruct x; try contradiction; inversion Hd. Qed.

(*@ struct *)
Lemma no_borrows_dp (dq : direct_path)(v u : val) : dp_applies dq v u -> no_borrows v -> no_borrows u.
Proof.
  induction 1 as [| | | | | |]; intro Hb; [exact Hb | ..]; (apply IHdp_applies; destruct Hb as [Hm Hs]; split;
    [intros [dq0 [l0 [w0 Hq]]]; apply Hm; eexists _, l0, w0 | intros [dq0 [l0 [t0 Hq]]]; apply Hs; eexists _, l0, t0]);
    first [apply DPPair0; exact Hq | apply DPPair1; exact Hq | apply DPLeft; exact Hq
          | apply DPRight; exact Hq | apply DPUnloan; exact Hq | apply DPUnbor; exact Hq].
Qed.

(*@ struct *)
Lemma ignored_has_no_locs (t : ty) : val_has_no_locs (VIgnored t).
Proof. intros l H; inversion H as [l' dp v sv Hd Hb]; subst; inversion Hd; subst; inversion Hb. Qed.

(*@ struct *)
Lemma no_ignored_left (a : val)(t : ty) : no_ignored a -> no_ignored (VLeft a t).
Proof. intros Ha [dq [t' Hd]]; inversion Hd; subst; apply Ha; eexists _, _; eassumption. Qed.

(*@ struct *)
Lemma no_ignored_right (a : val)(t : ty) : no_ignored a -> no_ignored (VRight t a).
Proof. intros Ha [dq [t' Hd]]; inversion Hd; subst; apply Ha; eexists _, _; eassumption. Qed.

(*@ struct *)
Lemma strip_outer_loans_not_loan (u : val)(l : loc)(w : val) : strip_outer_loans u <> VShrLoan l w.
Proof. induction u; simpl; try discriminate; try exact IHu; match goal with |- sym_of ?x <> _ => destruct x; discriminate end. Qed.

Lemma dp_applies_det (dp : direct_path) (v u u' : val) :
  dp_applies dp v u -> dp_applies dp v u' -> u = u'.
Proof. intro H; revert u'; induction H; intros u' H'; inversion H'; subst; auto. Qed.

Lemma dp_nil_eq u x : dp_applies [] u x -> u = x.
Proof. intro H; inversion H; reflexivity. Qed.

(*@ struct *)
Lemma dp_applies_cons_step (s : dp_segment)(dq : direct_path)(v x ul : val) :
  dp_applies (s :: dq) v x -> dp_applies [s] v ul -> dp_applies dq ul x.
Proof.
  intros H1 H2; inversion H1; subst; inversion H2; subst;
    match goal with Hn : dp_applies [] _ _ |- _ => inversion Hn; subst end; assumption.
Qed.

Lemma bot_below e t x : dp_applies e (VBot t) x -> e = [] /\ x = VBot t.
Proof. inversion 1; split; reflexivity. Qed.

Lemma sym_of_not_pair t : (forall a b, t <> TPair a b) -> sym_of t = VSymbolic t.
Proof. destruct t; try reflexivity; intro H; exfalso; exact (H _ _ eq_refl). Qed.

Lemma strip_outer_loans_sym_of t : strip_outer_loans (sym_of t) = sym_of t.
Proof. induction t; simpl; try reflexivity; rewrite IHt1, IHt2; reflexivity. Qed.

Lemma sym_leaf u seg y : ~ dp_applies [seg] (VSymbolic (ty_of u)) y.
Proof. intro H; inversion H. Qed.

Lemma loan_dec v : {exists k u, v = VShrLoan k u} + {forall k u, v <> VShrLoan k u}.
Proof. destruct v; try (right; intros ? ? E; discriminate E); left; eexists _, _; reflexivity. Qed.

Lemma vcl_pair x a b : val_contains_loc x (VPair a b) <-> val_contains_loc x a \/ val_contains_loc x b.
Proof.
  split.
  - inversion 1 as [? dp ? sv Hd Hb]; subst; inversion Hd; subst;
      [inversion Hb | left; econstructor; eassumption | right; econstructor; eassumption].
  - intros [H | H]; inversion H as [? dp ? sv Hd Hb]; subst; econstructor; [apply DPPair0 | | apply DPPair1 |]; eassumption.
Qed.

Lemma vcl_left x a t : val_contains_loc x (VLeft a t) <-> val_contains_loc x a.
Proof.
  split.
  - inversion 1 as [? dp ? sv Hd Hb]; subst; inversion Hd; subst; [inversion Hb | econstructor; eassumption].
  - inversion 1 as [? dp ? sv Hd Hb]; subst; econstructor; [apply DPLeft |]; eassumption.
Qed.

Lemma vcl_right x a t : val_contains_loc x (VRight t a) <-> val_contains_loc x a.
Proof.
  split.
  - inversion 1 as [? dp ? sv Hd Hb]; subst; inversion Hd; subst; [inversion Hb | econstructor; eassumption].
  - inversion 1 as [? dp ? sv Hd Hb]; subst; econstructor; [apply DPRight |]; eassumption.
Qed.

Lemma vcl_shr_loan x l a : val_contains_loc x (VShrLoan l a) <-> x = l \/ val_contains_loc x a.
Proof.
  split.
  - inversion 1 as [? dp ? sv Hd Hb]; subst; inversion Hd; subst;
      [inversion Hb; subst; left; reflexivity | right; econstructor; eassumption].
  - intros [-> | Hl]; [apply vcl_here; apply IsShrLoan |].
    inversion Hl as [? dp ? sv Hd Hb]; subst; econstructor; [apply DPUnloan |]; eassumption.
Qed.

Lemma sub_loc dp v x l : dp_applies dp v x -> val_contains_loc l x -> val_contains_loc l v.
Proof. intros Hd Hc; inversion Hc as [? dq ? sv Hs Hb]; subst; exact (VCL _ _ _ _ (dp_applies_app _ _ _ _ _ Hd Hs) Hb). Qed.

Lemma sub_contains_loc x a v :
  (forall dp sv, dp_applies dp a sv -> exists dp', dp_applies dp' v sv) ->
  val_contains_loc x a -> val_contains_loc x v.
Proof.
  intros Hs Hc; inversion Hc as [? dp ? sv Hd Hb]; subst.
  destruct (Hs _ _ Hd) as [dp' Hd']; exact (VCL _ _ _ _ Hd' Hb).
Qed.

Lemma bot_of_no_outer_loan t : ~ has_outer_loan (bot_of t).
Proof.
  unfold has_outer_loan; enough (E : has_outer_loan_b (bot_of t) = false) by (rewrite E; discriminate).
  induction t; simpl; try reflexivity; rewrite IHt1, IHt2; reflexivity.
Qed.

Lemma outer_loan_under v e x :
  ~ has_outer_loan v -> dp_applies e v x -> ((exists l u, x = VShrLoan l u) \/ (exists l t, x = VMutLoan l t)) -> In PiUnbor e.
Proof.
  unfold has_outer_loan; intros Hn Hd; induction Hd as [v | v0 v1 v dp Hd IH | v0 v1 v dp Hd IH | v0 v t dp Hd IH | v0 v t dp Hd IH
                                                     | v0 v l dp Hd IH | v0 v l dp Hd IH]; intro Hx; simpl in Hn.
  - destruct Hx as [(l & u & ->) | (l & t & ->)]; exfalso; apply Hn; reflexivity.
  - right; exact (IH ltac:(intro E; apply Hn; rewrite E; reflexivity) Hx).
  - right; exact (IH ltac:(intro E; apply Hn; rewrite E, Bool.orb_true_r; reflexivity) Hx).
  - right; exact (IH Hn Hx).
  - right; exact (IH Hn Hx).
  - exfalso; apply Hn; reflexivity.
  - left; reflexivity.
Qed.

Lemma no_outer_loan_path v dq l u : ~ has_outer_loan v -> dp_applies dq v (VShrLoan l u) -> exists a b, dq = a ++ PiUnbor :: b.
Proof.
  revert v; induction dq as [| s0 dq IH]; intros v Hn Hd.
  - inversion Hd; subst; exfalso; apply Hn; reflexivity.
  - inversion Hd as [| v0 v1 ? ? Hd' | v0 v1 ? ? Hd' | v0 ? t ? Hd' | v0 ? t ? Hd' | v0 ? l0 ? Hd' | v0 ? l0 ? Hd']; subst.
    + destruct (IH v0) as (a & b & ->); [intro C; apply Hn; unfold has_outer_loan in *; simpl; rewrite C; reflexivity | exact Hd' |].
      exists (PiProj 0 :: a), b; reflexivity.
    + destruct (IH v1) as (a & b & ->); [intro C; apply Hn; unfold has_outer_loan in *; simpl; rewrite C, Bool.orb_true_r; reflexivity | exact Hd' |].
      exists (PiProj 1 :: a), b; reflexivity.
    + destruct (IH v0) as (a & b & ->); [exact Hn | exact Hd' | exists (PiProj 0 :: a), b; reflexivity].
    + destruct (IH v0) as (a & b & ->); [exact Hn | exact Hd' | exists (PiProj 1 :: a), b; reflexivity].
    + exfalso; apply Hn; reflexivity.
    + exists [], dq; reflexivity.
Qed.

(*@ struct *)
Lemma no_mut_loans_sub (dq : direct_path)(x y : val) : dp_applies dq x y -> no_mut_loans x -> no_mut_loans y.
Proof. intros Hd Hn [dq' [k [t Hd']]]; apply Hn; exists (dq ++ dq'), k, t; exact (dp_applies_app _ _ _ _ _ Hd Hd'). Qed.

Lemma strip_outer_loans_no_locs (v : val) : no_mut_loans v -> no_borrows v -> val_has_no_locs (strip_outer_loans v).
Proof.
  assert (Sub : forall d x y, dp_applies d x y -> no_mut_loans x -> no_borrows x -> no_mut_loans y /\ no_borrows y)
    by (intros d x y Hd Hm Hb; exact (conj (no_mut_loans_sub _ _ _ Hd Hm) (no_borrows_dp _ _ _ Hd Hb))).
  induction v as [ | t | a IHa b IHb | a IHa t | t a IHa | t | l t | l u IHu | l u | l t | t ]; simpl; intros Hm Hb.
  1: intros l Q; inversion Q as [l0 dp w sv Hd Hbl]; subst; inversion Hd; subst; inversion Hbl.
  1: apply sym_has_no_locs.
  1: apply no_locs_pair_of;
       [destruct (Sub _ _ _ (DPPair0 a b a [] (DPNil a)) Hm Hb); auto | destruct (Sub _ _ _ (DPPair1 a b b [] (DPNil b)) Hm Hb); auto].
  1: apply no_locs_left_of; destruct (Sub [PiProj 0] (VLeft a t) a ltac:(repeat constructor) Hm Hb); auto.
  1: apply no_locs_right_of; destruct (Sub [PiProj 1] (VRight t a) a ltac:(repeat constructor) Hm Hb); auto.
  1: apply bot_has_no_locs.
  1: exfalso; apply Hm; exists [], l, t; constructor.
  1: destruct (Sub [PiUnloan] (VShrLoan l u) u ltac:(repeat constructor) Hm Hb); auto.
  1: exfalso; apply (proj1 Hb); exists [], l, u; constructor.
  1: exfalso; apply (proj2 Hb); exists [], l, t; constructor.
  intros l Q; inversion Q as [l0 dp w sv Hd Hbl]; subst; inversion Hd; subst; inversion Hbl.
Qed.

(** [strip_outer_loans] as it acts on the values [LeReborrowSharedBorrow] gives it:
    one with no mutable loan and no borrow.  The lemmas about the copy are
    proved for this total form and carried over by [strip_outer_loans_total_eq]. *)
Fixpoint strip_outer_loans_total (v : val) : val :=
  match v with
  | VPair a b => VPair (strip_outer_loans_total a) (strip_outer_loans_total b)
  | VLeft a t => VLeft (strip_outer_loans_total a) t
  | VRight t a => VRight t (strip_outer_loans_total a)
  | VShrLoan _ u => strip_outer_loans_total u
  | VMutLoan _ t => sym_of t
  | VMutBor _ u => VSymbolic (TRef TMut (ty_of u))
  | VShrBor _ t => VSymbolic (TRef TShr t)
  | VUnit | VSymbolic _ | VBot _ | VIgnored _ => v
  end.

Lemma strip_outer_loans_total_eq (v : val) : no_mut_loans v -> no_borrows v -> strip_outer_loans v = strip_outer_loans_total v.
Proof.
  assert (Sub : forall d x y, dp_applies d x y -> no_mut_loans x -> no_borrows x -> no_mut_loans y /\ no_borrows y)
    by (intros d x y Hd Hm Hb; exact (conj (no_mut_loans_sub _ _ _ Hd Hm) (no_borrows_dp _ _ _ Hd Hb))).
  induction v as [ | t | a IHa b IHb | a IHa t | t a IHa | t | l t | l u IHu | l u | l t | t ]; simpl; intros Hm Hb; try reflexivity.
  - destruct (Sub _ _ _ (DPPair0 a b a [] (DPNil a)) Hm Hb), (Sub _ _ _ (DPPair1 a b b [] (DPNil b)) Hm Hb).
    rewrite IHa, IHb by assumption; reflexivity.
  - destruct (Sub [PiProj 0] (VLeft a t) a ltac:(repeat constructor) Hm Hb); rewrite IHa by assumption; reflexivity.
  - destruct (Sub [PiProj 1] (VRight t a) a ltac:(repeat constructor) Hm Hb); rewrite IHa by assumption; reflexivity.
  - exfalso; apply Hm; exists [], l, t; constructor.
  - destruct (Sub [PiUnloan] (VShrLoan l u) u ltac:(repeat constructor) Hm Hb); apply IHu; assumption.
  - exfalso; apply (proj1 Hb); exists [], l, u; constructor.
  - exfalso; apply (proj2 Hb); exists [], l, t; constructor.
Qed.

Lemma no_bottoms_sub d v x : dp_applies d v x -> no_bottoms v -> no_bottoms x.
Proof. intros Hd Hn (d' & t & H); apply Hn; exists (d ++ d'), t; exact (dp_applies_app _ _ _ _ _ Hd H). Qed.

Lemma no_ignored_sub d v x : dp_applies d v x -> no_ignored v -> no_ignored x.
Proof. intros Hd Hn (d' & t & H); apply Hn; exists (d ++ d'), t; exact (dp_applies_app _ _ _ _ _ Hd H). Qed.

Lemma mut_loan_no_borrows (l : loc)(t : ty) : no_borrows (VMutLoan l t).
Proof. split; [intros [dp [m [u H]]] | intros [dp [m [u H]]]]; inversion H. Qed.

Lemma mut_loan_no_bottoms (l : loc)(t : ty) : no_bottoms (VMutLoan l t).
Proof. intros [dp [u H]]; inversion H. Qed.

Lemma val_updates_applies (dp : direct_path) (v w v' : val) :
  val_updates dp v w v' -> dp_applies dp v' w.
Proof. induction 1; constructor; assumption. Qed.

(*@ access *)
Lemma val_updates_then_applies2(bigv bigv' v : val)(dp : direct_path)(up : val_updates dp bigv v bigv') :
  exists vp, dp_applies dp bigv vp.
Proof.
  induction up.
  1: eexists; econstructor.
  all: destruct IHup as [vp app]; eexists; econstructor; eauto.
Qed.

Lemma val_updates_ty (dp : direct_path) (v w v' : val) :
  val_updates dp v w v' -> ty_of v' = ty_of v.
Proof. induction 1; simpl; congruence. Qed.

Lemma val_updates_det (dp : direct_path) (b w b1 b2 : val) :
  val_updates dp b w b1 -> val_updates dp b w b2 -> b1 = b2.
Proof. intro H; revert b2; induction H; intros b2 H2; inversion H2; subst; f_equal; auto. Qed.

Lemma val_updates_disjoint (dp1 dp2 : direct_path) (b w b' u : val) :
  dp_disjoint dp1 dp2 -> val_updates dp1 b w b' -> dp_applies dp2 b u -> dp_applies dp2 b' u.
Proof.
  intros Hd H; revert dp2 u Hd; induction H; intros dp2 u Hd Ha.
  1: exfalso; exact (dp_disjoint_nil_l _ Hd).
  all: inversion Ha; subst; try (exfalso; exact (dp_disjoint_nil_r _ Hd)).
  all: constructor; try assumption.
  all: match goal with IH : forall dp2 u, dp_disjoint ?pi dp2 -> _ |- _ =>
         apply IH; [apply (dp_disjoint_cons _ _ _ Hd) | assumption] end.
Qed.

(** A sub-value of the updated value: inside the written value, untouched
    beside the write, or a node above the write. *)
Lemma val_updates_sub (dp : direct_path)(v w v' : val) :
  val_updates dp v w v' ->
  forall dq sv, dp_applies dq v' sv ->
    (exists dq', dq = dp ++ dq' /\ dp_applies dq' w sv) \/
    (dp_applies dq v sv /\ ~ dp_is_prefix dp dq /\ ~ dp_is_prefix dq dp) \/
    (exists dp' sv0, dp = dq ++ dp' /\ dp' <> [] /\ dp_applies dq v sv0 /\ val_updates dp' sv0 w sv).
Proof.
  induction 1 as [v w Hty | v w v' t pi H IH | v w v' t pi H IH | v0 v1 w v0' pi H IH
                 | v0 v1 w v1' pi H IH | v w v' l pi H IH | v w v' l pi H IH];
    intros dq sv Hq.
  1: left; exists dq; split; [reflexivity | exact Hq].
  all: inversion Hq; subst.
  1,3,5,8,11,13: right; right; eexists _, _; split; [reflexivity|]; split; [discriminate|];
                 split; [constructor | constructor; exact H].
  4,5: right; left; split; [constructor; assumption | split; intros [suf E]; discriminate E].
  all: match goal with Hd : dp_applies ?dq0 _ ?svv |- _ =>
         destruct (IH dq0 svv Hd) as [[dq' [-> Hw]] | [[Hv [Hp1 Hp2]] | [dp' [sv0 [-> [Hne [Hv Hup]]]]]]] end.
  all: try solve [left; eexists; split; [reflexivity | exact Hw]].
  all: try solve [right; left; split; [constructor; exact Hv |];
                  split; intro C; [apply Hp1 | apply Hp2]; exact (dp_is_prefix_cons_inv _ _ _ C)].
  all: right; right; eexists _, _; split; [reflexivity|]; split; [exact Hne|];
       split; [constructor; exact Hv | exact Hup].
Qed.
