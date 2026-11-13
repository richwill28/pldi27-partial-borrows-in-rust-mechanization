From Stdlib Require Import List Bool.
Require Export Mechanization.semantics.views.symbolic.operations.ValueOperations.
Require Import Mechanization.semantics.common.data.Base Mechanization.proofs.common.lib Mechanization.proofs.common.operations.CommonOperations.
Require Import Mechanization.proofs.views.common.operations.ViewsOperations.
From Stdlib Require Import Arith Lia.
Import ListNotations.

Definition no_shr_loans (v : val) :=
  ~ has_shr_loan v.

(** The labels of an entry: its own, and those its content holds. *)
Definition entry_contains_loc (x : loc) (b : borrow_entry) : Prop :=
  match b with
  | BMut l a => x = l \/ val_contains_loc x a
  | BShared l _ => x = l
  | BDead _ => False
  end.

Lemma vp_applies_det q bc b1 b2 :
  vp_applies q bc b1 ->
  vp_applies q bc b2 ->
  b1 = b2.
Proof.
  intros H1 H2; inversion H1; subst; inversion H2; reflexivity.
Qed.

Lemma dp_applies_det
  (dp : direct_path) (bigv v1 v2 : val)
  (app1 : dp_applies dp bigv v1) (app2 : dp_applies dp bigv v2) :
  v1 = v2.
Proof.
  revert v2 app2; induction app1; intros v2 app2; inversion app2; subst; auto.
  pose proof (vp_applies_det _ _ _ _ H H5) as E.
  inversion E; subst; auto.
Qed.

Lemma dp_applies_app dp1 dp2 v w u : dp_applies dp1 v w -> dp_applies dp2 w u -> dp_applies (dp1 ++ dp2) v u.
Proof. induction 1; intro Hn; simpl; try econstructor; eauto. Qed.

Lemma dp_applies_split dp1 dp2 v u :
  dp_applies (dp1 ++ dp2) v u -> exists w, dp_applies dp1 v w /\ dp_applies dp2 w u.
Proof.
  revert v; induction dp1 as [| s dp1 IH]; intros v H; simpl in H.
  - exists v; split; [constructor | exact H].
  - inversion H; subst;
      match goal with Hd : dp_applies (dp1 ++ dp2) _ _ |- _ => destruct (IH _ Hd) as (w & Hw1 & Hw2) end;
      exists w; split; try exact Hw2; econstructor; eassumption.
Qed.

Lemma dp_nil_eq u x : dp_applies [] u x -> u = x.
Proof. intro H; inversion H; reflexivity. Qed.

Lemma dp_applies_cons_step s dq v x ul : dp_applies (s :: dq) v x -> dp_applies [s] v ul -> dp_applies dq ul x.
Proof.
  intros H1 H2; inversion H1; subst; inversion H2; subst;
    match goal with Hn : dp_applies [] _ _ |- _ => inversion Hn; subst end; try assumption.
  match goal with He : vp_applies _ _ (BMut _ ?a), He' : vp_applies _ _ (BMut _ ?b) |- dp_applies _ ?b _ =>
    pose proof (vp_applies_det _ _ _ _ He He') as E; injection E as _ <-; assumption end.
Qed.

Lemma bot_below e t x : dp_applies e (VBot t) x -> e = [] /\ x = VBot t.
Proof. inversion 1; split; reflexivity. Qed.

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

Lemma single_mut_loan d e big t q b l t' :
  dp_applies d big (VBorrow t (SingleBorrow q b)) -> dp_applies (d ++ e) big (VMutLoan l t') -> exists e', e = PiUnbor q :: e'.
Proof.
  intro H; remember (VBorrow t (SingleBorrow q b)) as z eqn:Ez; revert e Ez; induction H as [v | v0 v1 v dp H IH | v0 v1 v dp H IH | v0 v t0 dp H IH | v0 v t0 dp H IH
                                   | v0 v l0 dp H IH | t0 bc q0 l0 v0 v dp He H IH]; intros e Ez Hx; subst.
  1: destruct e as [| seg e]; [inversion Hx |]; inversion Hx; subst;
       match goal with Hv : vp_applies _ (SingleBorrow _ _) _ |- _ => inversion Hv; subst end; eexists; reflexivity.
  all: simpl in Hx; inversion Hx; subst;
    try (match goal with H1 : vp_applies ?q ?bc _, H2 : vp_applies ?q ?bc _ |- _ =>
           pose proof (vp_applies_det _ _ _ _ H1 H2) as E; injection E as <- <- end);
    eapply IH; [reflexivity | eassumption].
Qed.

Lemma ty_of_bot_of t : ty_of (bot_of t) = t.
Proof. induction t; simpl; try reflexivity; rewrite IHt1, IHt2; reflexivity. Qed.

Lemma ty_of_sym_of t : ty_of (sym_of t) = t.
Proof. induction t; simpl; congruence. Qed.

Lemma ty_of_strip_outer_loans v : ty_of (strip_outer_loans v) = ty_of v.
Proof. induction v; simpl; rewrite ?ty_of_sym_of; congruence. Qed.

Lemma ref_under dp v x : dp_applies dp v x -> contains_ref (ty_of x) = true -> contains_ref (ty_of v) = true.
Proof.
  induction 1; simpl; intro Hr; auto; try (rewrite IHdp_applies by exact Hr; reflexivity).
  all: try (rewrite IHdp_applies by exact Hr; apply Bool.orb_true_r).
Qed.

Lemma bot_of_sub t dp sv : dp_applies dp (bot_of t) sv -> exists t', sv = bot_of t'.
Proof.
  revert dp; induction t as [| t1 IH1 t2 IH2 | t1 IH1 t2 IH2 | v t IH]; intros dp H; simpl in H;
    inversion H; subst;
    [exists TUnit | exists (TPair t1 t2) | eauto | eauto | exists (TSum t1 t2) | exists (TRef v t)];
    reflexivity.
Qed.

Lemma sym_of_sub t dp sv : dp_applies dp (sym_of t) sv -> exists t', sv = sym_of t'.
Proof.
  revert dp; induction t as [| t1 IH1 t2 IH2 | t1 IH1 t2 IH2 | v t IH]; intros dp H; simpl in H;
    inversion H; subst;
    [exists TUnit | exists (TPair t1 t2) | eauto | eauto | exists (TSum t1 t2) | exists (TRef v t)];
    reflexivity.
Qed.

Lemma bot_of_pair t a b : bot_of t = VPair a b -> exists ta tb, t = TPair ta tb /\ a = bot_of ta /\ b = bot_of tb.
Proof. destruct t; simpl; intro E; try discriminate; injection E as <- <-; eauto. Qed.

Lemma bot_of_path t dp sv : dp_applies dp (bot_of t) sv -> ~ dp_inside_borrowed_val dp.
Proof.
  revert dp; induction t; intros dp H; simpl in H; inversion H; subst;
    try (intros [Hi | [q Hi]]; destruct Hi; fail);
    intros Hi; [eapply IHt1 | eapply IHt2]; try eassumption;
    destruct Hi as [[Hi | Hi] | [q [Hi | Hi]]]; first [discriminate | left; exact Hi | right; exists q; exact Hi].
Qed.

Lemma shr_elem_sub u l dp sv :
  dp_applies dp (VBorrow u (SingleBorrow VPEpsilon (BShared l u))) sv -> sv = VBorrow u (SingleBorrow VPEpsilon (BShared l u)).
Proof. intro Hd; inversion Hd as [| | | | | | t' bc q l' v0 sv' dp' He Hd']; subst; [reflexivity | inversion He]. Qed.

Lemma sym_of_not_pair t : (forall a b, t <> TPair a b) -> sym_of t = VSymbolic t.
Proof. destruct t; try reflexivity; intro H; exfalso; exact (H _ _ eq_refl). Qed.

Lemma strip_outer_loans_sym_of t : strip_outer_loans (sym_of t) = sym_of t.
Proof. induction t; simpl; try reflexivity; rewrite IHt1, IHt2; reflexivity. Qed.

Lemma strip_outer_loans_not_loan v l u : strip_outer_loans v <> VShrLoan l u.
Proof. induction v; simpl; try discriminate; auto. Qed.

Lemma sym_leaf u seg y : ~ dp_applies [seg] (VSymbolic (ty_of u)) y.
Proof. intro H; inversion H. Qed.

Lemma shr_ref_not_sym t l u dp t' : ~ dp_applies dp (VBorrow t (SingleBorrow VPEpsilon (BShared l u))) (VSymbolic t').
Proof. intro Hd; inversion Hd; subst; match goal with H : vp_applies _ _ _ |- _ => inversion H end. Qed.

Lemma fresh_ref_no_loan t l0 l1 u dq l v :
  ~ dp_applies dq (VBorrow t (SingleBorrow VPEpsilon (BMut l0 (VMutLoan l1 u)))) (VShrLoan l v).
Proof.
  intro Hd; inversion Hd; subst; match goal with H : vp_applies _ _ _ |- _ => inversion H; subst end.
  match goal with H : dp_applies _ (VMutLoan _ _) _ |- _ => inversion H end.
Qed.

Lemma loan_dec v : {exists k u, v = VShrLoan k u} + {forall k u, v <> VShrLoan k u}.
Proof. destruct v; try (right; intros ? ? E; discriminate E); left; eexists _, _; reflexivity. Qed.

Lemma all_dead_no_mut bc q l v : all_dead bc = true -> ~ vp_applies q bc (BMut l v).
Proof. intros E He; destruct bc as [q0 [] | [] []]; simpl in E; try discriminate E; inversion He. Qed.

Lemma dead_entry q bc b : all_dead bc = true -> vp_applies q bc b -> entry_dead b = true.
Proof. intros Ha Hv; inversion Hv; subst; simpl in Ha; [exact Ha | | ]; apply andb_prop in Ha; tauto. Qed.

Lemma has_dead_all bc : all_dead bc = true -> has_dead_entry bc.
Proof.
  destruct bc as [q b | b0 b1]; intro E.
  - exists q; destruct b as [| | k]; try discriminate E; exists k; constructor.
  - exists VP0; destruct b0 as [| | k]; try (cbn in E; discriminate E); exists k; constructor.
Qed.

Lemma live_loc b : (forall k, b <> BDead k) -> forall t bc q, vp_applies q bc b -> exists l, is_borrow_loan l (VBorrow t bc).
Proof.
  intros Hb t bc q Hv; destruct b as [l x | l u | k]; [| | exfalso; exact (Hb k eq_refl)]; exists l.
  - apply IsMutEntry; econstructor; exact Hv.
  - apply IsShrEntry; econstructor; exact Hv.
Qed.

Lemma vcl_here x v : is_borrow_loan x v -> val_contains_loc x v.
Proof. exact (VCL _ _ _ _ (DPNil _)). Qed.

Lemma vcl_pair x a b : val_contains_loc x (VPair a b) <-> val_contains_loc x a \/ val_contains_loc x b.
Proof.
  split.
  - inversion 1 as [? dp ? sv Hd Hb]; subst; inversion Hd; subst;
      [inversion Hb as [? ? Hm | ? ? Hs | |]; subst; [inversion Hm | inversion Hs]
      | left; econstructor; eassumption | right; econstructor; eassumption].
  - intros [H | H]; inversion H as [? dp ? sv Hd Hb]; subst; econstructor; [apply DPPair0 | | apply DPPair1 |]; eassumption.
Qed.

Lemma vcl_left x a t : val_contains_loc x (VLeft a t) <-> val_contains_loc x a.
Proof.
  split.
  - inversion 1 as [? dp ? sv Hd Hb]; subst; inversion Hd; subst;
      [inversion Hb as [? ? Hm | ? ? Hs | |]; subst; [inversion Hm | inversion Hs] | econstructor; eassumption].
  - inversion 1 as [? dp ? sv Hd Hb]; subst; econstructor; [apply DPLeft |]; eassumption.
Qed.

Lemma vcl_right x a t : val_contains_loc x (VRight t a) <-> val_contains_loc x a.
Proof.
  split.
  - inversion 1 as [? dp ? sv Hd Hb]; subst; inversion Hd; subst;
      [inversion Hb as [? ? Hm | ? ? Hs | |]; subst; [inversion Hm | inversion Hs] | econstructor; eassumption].
  - inversion 1 as [? dp ? sv Hd Hb]; subst; econstructor; [apply DPRight |]; eassumption.
Qed.

Lemma vcl_shr_loan x l a : val_contains_loc x (VShrLoan l a) <-> x = l \/ val_contains_loc x a.
Proof.
  split.
  - inversion 1 as [? dp ? sv Hd Hb]; subst; inversion Hd; subst;
      [inversion Hb as [? ? Hm | ? ? Hs | |]; subst; [inversion Hm | inversion Hs | left; reflexivity]
      | right; econstructor; eassumption].
  - intros [E | Hl]; [subst; apply vcl_here; apply IsShrLoan |].
    inversion Hl as [? dp ? sv Hd Hb]; subst; econstructor; [apply DPUnloan |]; eassumption.
Qed.

Lemma entry_contains_in t bc q b x :
  vp_applies q bc b -> entry_contains_loc x b -> val_contains_loc x (VBorrow t bc).
Proof.
  intros He Hx; destruct b as [l a | l u | k]; simpl in Hx.
  - destruct Hx as [-> | Hc].
    + exact (VCL _ _ _ _ (DPNil _) (IsMutEntry _ _ (HasMutEntry _ t _ _ _ He))).
    + inversion Hc as [? dp ? sv Hd Hb]; subst.
      exact (VCL _ _ _ _ (DPUnbor _ _ _ _ _ _ _ He Hd) Hb).
  - subst; exact (VCL _ _ _ _ (DPNil _) (IsShrEntry _ _ (HasShrEntry _ t _ _ _ He))).
  - contradiction.
Qed.

Lemma vcl_borrow x t bc :
  val_contains_loc x (VBorrow t bc) <-> exists q b, vp_applies q bc b /\ entry_contains_loc x b.
Proof.
  split.
  - inversion 1 as [? dp ? sv Hd Hb]; subst; inversion Hd as [| | | | | | t' bc' q l v0 sv' dp' He Hd']; subst.
    + inversion Hb as [? ? Hm | ? ? Hs | |]; subst;
        [inversion Hm as [? ? ? q ? He]; subst | inversion Hs as [? ? ? q ? He]; subst];
        exists q; eexists; split; [exact He | left; reflexivity | exact He | reflexivity].
    + exists q, (BMut l v0); split; [exact He | right; econstructor; eassumption].
  - intros (q & b & He & Hx); exact (entry_contains_in t _ _ _ _ He Hx).
Qed.

Lemma vcl_single x t q b : val_contains_loc x (VBorrow t (SingleBorrow q b)) <-> entry_contains_loc x b.
Proof.
  rewrite vcl_borrow; split; [intros (q' & b' & He & Hx); inversion He; subst; exact Hx | intro Hx; exists q, b; split; [constructor | exact Hx]].
Qed.

Lemma vcl_double x t b0 b1 :
  val_contains_loc x (VBorrow t (DoubleBorrow b0 b1)) <-> entry_contains_loc x b0 \/ entry_contains_loc x b1.
Proof.
  rewrite vcl_borrow; split.
  - intros (q' & b' & He & Hx); inversion He; subst; auto.
  - intros [Hx | Hx]; [exists VP0, b0 | exists VP1, b1]; split; try constructor; exact Hx.
Qed.

Lemma entry_labels_single t q b x : val_contains_loc x (VBorrow t (SingleBorrow q b)) -> entry_contains_loc x b.
Proof.
  intro Hc; inversion Hc as [? dp ? sv Hd Hb]; subst.
  inversion Hd as [| | | | | | t' bc q' l v0 sv' dp' He Hd']; subst.
  - inversion Hb as [? ? Hm | ? ? Hs | |]; subst.
    + inversion Hm as [? ? ? ? ? He]; subst; inversion He; subst; left; reflexivity.
    + inversion Hs as [? ? ? ? ? He]; subst; inversion He; subst; reflexivity.
  - inversion He; subst; right; exact (VCL _ _ _ _ Hd' Hb).
Qed.

Lemma content_contains b l : val_contains_loc l (entry_content b) -> entry_contains_loc l b.
Proof.
  destruct b as [l0 a | l0 u | k]; simpl; [intro H; right; exact H | |];
    intro H; inversion H as [? dp ? sv Hd Hb]; subst; inversion Hd; subst; inversion Hb; subst;
    match goal with H' : has_mut_entry _ _ |- _ => inversion H' | H' : has_shr_entry _ _ |- _ => inversion H' end.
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

Lemma no_locs_sub dp v w : dp_applies dp v w -> val_has_no_locs v -> val_has_no_locs w.
Proof.
  intros Hd Hn l Hc; inversion Hc as [? dp' ? sv Hd' Hb]; subst.
  exact (Hn l (VCL _ _ _ _ (dp_applies_app _ _ _ _ _ Hd Hd') Hb)).
Qed.

Lemma bot_of_no_locs x t : ~ val_contains_loc x (bot_of t).
Proof.
  induction t; simpl; intro Hc; try (apply vcl_pair in Hc as [Hc | Hc]; auto);
    inversion Hc as [? dp ? sv Hd Hb]; subst; inversion Hd; subst;
    inversion Hb as [? ? Hm | ? ? Hs | |]; subst; [inversion Hm | inversion Hs | inversion Hm | inversion Hs
                                                 | inversion Hm | inversion Hs].
Qed.

Lemma sym_of_no_locs t : val_has_no_locs (sym_of t).
Proof.
  induction t; intros x Hc; simpl in Hc;
    try (apply vcl_pair in Hc as [Hc | Hc]; [exact (IHt1 _ Hc) | exact (IHt2 _ Hc)]);
    inversion Hc as [? dp ? sv Hd Hb]; subst; inversion Hd; subst;
    inversion Hb as [? ? Hm | ? ? Hs | |]; subst; first [inversion Hm | inversion Hs].
Qed.

Lemma ignored_has_no_locs u : val_has_no_locs (VIgnored u).
Proof.
  intros x Hc; inversion Hc as [? dp ? sv Hd Hb]; subst; inversion Hd; subst;
    inversion Hb as [? ? Hm | ? ? Hs | |]; subst; [inversion Hm | inversion Hs].
Qed.

Lemma dead_no_locs t bc : all_dead bc = true -> val_has_no_locs (VBorrow t bc).
Proof.
  intros Hd x Hc; apply vcl_borrow in Hc as (q & b & He & Hx).
  inversion He; subst; simpl in Hd; [| apply andb_prop in Hd as [Hd _] | apply andb_prop in Hd as [_ Hd]];
    destruct b; simpl in *; discriminate || exact Hx.
Qed.

Lemma entry_labels_bind k u l x :
  entry_contains_loc x (match k with TMut => BMut l (sym_of u) | TShr => BShared l u end) <-> x = l.
Proof.
  destruct k; simpl; split; auto.
  intros [E | Hc]; [exact E | exfalso; exact (sym_of_no_locs _ _ Hc)].
Qed.

Lemma loan_labels_bind k u l x :
  val_contains_loc x (match k with TMut => VMutLoan l u | TShr => VShrLoan l (sym_of u) end) <-> x = l.
Proof.
  destruct k; split.
  - intro Hc; inversion Hc as [? dp ? sv Hd Hb]; subst; inversion Hd; subst;
      inversion Hb as [? ? Hm | ? ? Hs | |]; subst; [inversion Hm | inversion Hs | reflexivity].
  - intros ->; apply vcl_here, IsMutLoan.
  - intro Hc; apply vcl_shr_loan in Hc as [E | Hc]; [exact E | exfalso; exact (sym_of_no_locs _ _ Hc)].
  - intros ->; apply vcl_here, IsShrLoan.
Qed.

Lemma extern_elem_labels k u l x :
  val_contains_loc x (VBorrow u (SingleBorrow VPEpsilon (match k with TMut => BMut l (VIgnored u) | TShr => BShared l u end)))
  <-> x = l.
Proof.
  rewrite vcl_single; destruct k; simpl; split; auto.
  intros [E | Hc]; [exact E | exfalso; exact (ignored_has_no_locs _ _ Hc)].
Qed.

Lemma borrow_loc_or_dead t bc : (exists l, val_contains_loc l (VBorrow t bc)) \/ has_dead_entry bc.
Proof.
  destruct bc as [q [l v | l u | k] | [l v | l u | k] b1].
  - left; exists l; exact (VCL _ _ _ _ (DPNil _) (IsMutEntry _ _ (HasMutEntry _ _ _ _ _ (EntrySingle _ _)))).
  - left; exists l; exact (VCL _ _ _ _ (DPNil _) (IsShrEntry _ _ (HasShrEntry _ _ _ _ _ (EntrySingle _ _)))).
  - right; exists q, k; constructor.
  - left; exists l; exact (VCL _ _ _ _ (DPNil _) (IsMutEntry _ _ (HasMutEntry _ _ _ _ _ (EntryDouble0 _ _)))).
  - left; exists l; exact (VCL _ _ _ _ (DPNil _) (IsShrEntry _ _ (HasShrEntry _ _ _ _ _ (EntryDouble0 _ _)))).
  - right; exists VP0, k; constructor.
Qed.

Lemma no_ref_no_locs w : contains_ref (ty_of w) = false -> no_loans w -> val_has_no_locs w.
Proof.
  intros Hr [Hml Hsl] x Hc; inversion Hc as [? dp ? sv Hd Hb]; subst.
  destruct Hb as [? ? Hm | ? ? Hs | ? ? | ? ?].
  - inversion Hm; subst; rewrite (ref_under _ _ _ Hd eq_refl) in Hr; discriminate.
  - inversion Hs; subst; rewrite (ref_under _ _ _ Hd eq_refl) in Hr; discriminate.
  - apply Hml; eexists _, _, _; exact Hd.
  - apply Hsl; eexists _, _, _; exact Hd.
Qed.

Lemma outer_has_loan v :
  has_outer_loan v -> exists dp x, dp_applies dp v x /\ ((exists l t, x = VMutLoan l t) \/ (exists l w, x = VShrLoan l w)).
Proof.
  unfold has_outer_loan; induction v; simpl; intro H; try discriminate.
  - apply orb_true_iff in H as [H | H]; [destruct (IHv1 H) as (dp & x & Hx & E) | destruct (IHv2 H) as (dp & x & Hx & E)];
      [exists (PiProj 0 :: dp) | exists (PiProj 1 :: dp)]; exists x; split; [constructor; exact Hx | exact E | constructor; exact Hx | exact E].
  - destruct (IHv H) as (dp & x & Hx & E); exists (PiProj 0 :: dp), x; split; [constructor; exact Hx | exact E].
  - destruct (IHv H) as (dp & x & Hx & E); exists (PiProj 1 :: dp), x; split; [constructor; exact Hx | exact E].
  - exists [], (VMutLoan l t); split; [constructor | left; eauto].
  - exists [], (VShrLoan l v); split; [constructor | right; eauto].
Qed.

Lemma no_locs_no_outer v : val_has_no_locs v -> ~ has_outer_loan v.
Proof.
  intros Hn Ho; destruct (outer_has_loan _ Ho) as (dp & x & Hx & [(l & t & ->) | (l & w & ->)]);
    apply (Hn l); econstructor; [exact Hx | apply IsMutLoan | exact Hx | apply IsShrLoan].
Qed.

Lemma bot_of_no_outer_loan t : ~ has_outer_loan (bot_of t).
Proof.
  unfold has_outer_loan; enough (E : has_outer_loan_b (bot_of t) = false) by (rewrite E; discriminate).
  induction t; simpl; try reflexivity; rewrite IHt1, IHt2; reflexivity.
Qed.

Lemma outer_loan_under v e x :
  ~ has_outer_loan v -> dp_applies e v x -> ((exists l u, x = VShrLoan l u) \/ (exists l t, x = VMutLoan l t)) -> exists q, In (PiUnbor q) e.
Proof.
  unfold has_outer_loan; intros Hn Hd; induction Hd as [v | v0 v1 v dp Hd IH | v0 v1 v dp Hd IH | v0 v t dp Hd IH | v0 v t dp Hd IH
                                                     | v0 v l dp Hd IH | t bc q l v0 v dp He Hd IH]; intro Hx; simpl in Hn.
  - destruct Hx as [(l & u & ->) | (l & t & ->)]; exfalso; apply Hn; reflexivity.
  - destruct (IH ltac:(intro E; apply Hn; rewrite E; reflexivity) Hx) as [q Hq]; exists q; right; exact Hq.
  - destruct (IH ltac:(intro E; apply Hn; rewrite E, Bool.orb_true_r; reflexivity) Hx) as [q Hq]; exists q; right; exact Hq.
  - destruct (IH Hn Hx) as [q Hq]; exists q; right; exact Hq.
  - destruct (IH Hn Hx) as [q Hq]; exists q; right; exact Hq.
  - exfalso; apply Hn; reflexivity.
  - exists q; left; reflexivity.
Qed.

Lemma no_outer_loan_path v dq l u : ~ has_outer_loan v -> dp_applies dq v (VShrLoan l u) -> exists a q b, dq = a ++ PiUnbor q :: b.
Proof.
  revert v; induction dq as [| s0 dq IH]; intros v Hn Hd.
  - inversion Hd; subst; exfalso; apply Hn; reflexivity.
  - inversion Hd as [| v0 v1 ? ? Hd' | v0 v1 ? ? Hd' | v0 ? t ? Hd' | v0 ? t ? Hd' | v0 ? l0 ? Hd' | t bc q l0 v0 ? ? He Hd']; subst.
    + destruct (IH v0) as (a & q & b & ->); [intro C; apply Hn; unfold has_outer_loan in *; simpl; rewrite C; reflexivity | exact Hd' |].
      exists (PiProj 0 :: a), q, b; reflexivity.
    + destruct (IH v1) as (a & q & b & ->); [intro C; apply Hn; unfold has_outer_loan in *; simpl; rewrite C, Bool.orb_true_r; reflexivity | exact Hd' |].
      exists (PiProj 1 :: a), q, b; reflexivity.
    + destruct (IH v0) as (a & q & b & ->); [exact Hn | exact Hd' | exists (PiProj 0 :: a), q, b; reflexivity].
    + destruct (IH v0) as (a & q & b & ->); [exact Hn | exact Hd' | exists (PiProj 1 :: a), q, b; reflexivity].
    + exfalso; apply Hn; reflexivity.
    + exists [], q, dq; reflexivity.
Qed.

Lemma has_shr_loan_pair a b : has_shr_loan (VPair a b) -> has_shr_loan a \/ has_shr_loan b.
Proof. intros (dp & l & u & Hd); inversion Hd; subst; [left | right]; eexists _, _, _; eassumption. Qed.

Lemma has_shr_loan_left a t : has_shr_loan (VLeft a t) -> has_shr_loan a.
Proof. intros (dp & l & u & Hd); inversion Hd; subst; eexists _, _, _; eassumption. Qed.

Lemma has_shr_loan_right t a : has_shr_loan (VRight t a) -> has_shr_loan a.
Proof. intros (dp & l & u & Hd); inversion Hd; subst; eexists _, _, _; eassumption. Qed.

Lemma has_shr_loan_borrow t bc : has_shr_loan (VBorrow t bc) -> exists q l v, vp_applies q bc (BMut l v) /\ has_shr_loan v.
Proof. intros (dp & l & u & Hd); inversion Hd; subst; eexists _, _, _; split; [eassumption | eexists _, _, _; eassumption]. Qed.

Lemma noshr_dead t bc : (forall q b, vp_applies q bc b -> exists k, b = BDead k) -> ~ has_shr_loan (VBorrow t bc).
Proof. intros Hd H; destruct (has_shr_loan_borrow _ _ H) as (q & l & v & He & _); destruct (Hd _ _ He) as [k E]; discriminate E. Qed.

Lemma shr_ref_no_shr_loans t q l u : no_shr_loans (VBorrow t (SingleBorrow q (BShared l u))).
Proof. intros [dq [l' [w Hd]]]; inversion Hd; subst; match goal with H : vp_applies _ _ _ |- _ => inversion H end. Qed.

Lemma ignored_ref_no_shr_loans t q l u : no_shr_loans (VBorrow t (SingleBorrow q (BMut l (VIgnored u)))).
Proof.
  intros [dq [l' [w Hd]]]; inversion Hd; subst.
  match goal with H : vp_applies _ _ _ |- _ => inversion H; subst end.
  match goal with H : dp_applies _ (VIgnored _) _ |- _ => inversion H end.
Qed.

Lemma dead_ref_no_shr_loans t bc : all_dead bc = true -> no_shr_loans (VBorrow t bc).
Proof.
  intros E [dq [l' [w Hd]]]; inversion Hd; subst; destruct bc as [q0 [] | [] []]; simpl in E; try discriminate E;
    match goal with H : vp_applies _ _ _ |- _ => inversion H end.
Qed.

Lemma no_locs_no_shr_loans v : val_has_no_locs v -> no_shr_loans v.
Proof. intros Hn [dq [l [u Hd]]]; exact (Hn l (VCL _ _ _ _ Hd (IsShrLoan _ _))). Qed.

(** A leaf with no label or bottom below it is left as it is by every
    value predicate a rule asks of a written value. *)
Lemma no_locs_no_mut_loans v : val_has_no_locs v -> no_mut_loans v.
Proof. intros Hn (dq & l & t & Hd); exact (Hn l (VCL _ _ _ _ Hd (IsMutLoan _ _))). Qed.

Lemma no_locs_no_borrows v : val_has_no_locs v -> no_borrows v.
Proof.
  intros Hn; split; intros (dq & l & w & Hd & Hb);
    [exact (Hn l (VCL _ _ _ _ Hd (IsMutEntry _ _ Hb))) | exact (Hn l (VCL _ _ _ _ Hd (IsShrEntry _ _ Hb)))].
Qed.

Lemma no_mut_loans_sub dq x y : dp_applies dq x y -> no_mut_loans x -> no_mut_loans y.
Proof. intros Hd Hn [dq' [k [tk Hd']]]; apply Hn; exists (dq ++ dq'), k, tk; exact (dp_applies_app _ _ _ _ _ Hd Hd'). Qed.

Lemma no_borrows_dp d v x : dp_applies d v x -> no_borrows v -> no_borrows x.
Proof.
  intros Hd [Hm Hs]; split; intros (d' & l & w & Hd' & Ha); [apply Hm | apply Hs]; exists (d ++ d'), l, w;
    split; [exact (dp_applies_app _ _ _ _ _ Hd Hd') | exact Ha | exact (dp_applies_app _ _ _ _ _ Hd Hd') | exact Ha].
Qed.

Lemma no_borrows_all_dead t bc : no_borrows (VBorrow t bc) -> all_dead bc = true.
Proof.
  intros [Hm Hs]; destruct bc as [q b | b0 b1]; [destruct b | destruct b0, b1]; simpl; try reflexivity; exfalso;
    solve [ apply Hm; do 3 eexists; split; [apply DPNil | econstructor; first [apply EntrySingle | apply EntryDouble0 | apply EntryDouble1]]
          | apply Hs; do 3 eexists; split; [apply DPNil | econstructor; first [apply EntrySingle | apply EntryDouble0 | apply EntryDouble1]] ].
Qed.

Lemma strip_outer_loans_no_locs v : no_mut_loans v -> no_borrows v -> val_has_no_locs (strip_outer_loans v).
Proof.
  assert (Sub : forall d x y, dp_applies d x y -> no_mut_loans x -> no_borrows x -> no_mut_loans y /\ no_borrows y)
    by (intros d x y Hd Hm Hb; exact (conj (no_mut_loans_sub _ _ _ Hd Hm) (no_borrows_dp _ _ _ Hd Hb))).
  induction v; simpl; intros Hm Hb x Hc.
  - inversion Hc as [? dp ? sv Hd Hb']; subst; inversion Hd; subst; inversion Hb' as [? ? Hm' | ? ? Hs | |]; subst; first [inversion Hm' | inversion Hs].
  - apply vcl_pair in Hc as [Hc | Hc].
    + destruct (Sub _ _ _ (DPPair0 _ _ _ _ (DPNil v1) : dp_applies [PiProj 0] (VPair v1 v2) v1) Hm Hb); exact (IHv1 H H0 _ Hc).
    + destruct (Sub _ _ _ (DPPair1 _ _ _ _ (DPNil v2) : dp_applies [PiProj 1] (VPair v1 v2) v2) Hm Hb); exact (IHv2 H H0 _ Hc).
  - apply vcl_left in Hc; destruct (Sub [PiProj 0] (VLeft v t) v ltac:(repeat constructor) Hm Hb); exact (IHv H H0 _ Hc).
  - apply vcl_right in Hc; destruct (Sub [PiProj 1] (VRight t v) v ltac:(repeat constructor) Hm Hb); exact (IHv H H0 _ Hc).
  - inversion Hc as [? dp ? sv Hd Hb']; subst; inversion Hd; subst; inversion Hb' as [? ? Hm' | ? ? Hs | |]; subst; first [inversion Hm' | inversion Hs].
  - apply Hm; exists [], l, t; constructor.
  - destruct (Sub [PiUnloan] (VShrLoan l v) v ltac:(repeat constructor) Hm Hb); exact (IHv H H0 _ Hc).
  - exact (dead_no_locs _ _ (no_borrows_all_dead _ _ Hb) _ Hc).
  - inversion Hc as [? dp ? sv Hd Hb']; subst; inversion Hd; subst; inversion Hb' as [? ? Hm' | ? ? Hs | |]; subst; first [inversion Hm' | inversion Hs].
  - inversion Hc as [? dp ? sv Hd Hb']; subst; inversion Hd; subst; inversion Hb' as [? ? Hm' | ? ? Hs | |]; subst; first [inversion Hm' | inversion Hs].
Qed.

Lemma strip_outer_loans_not_borrow v tb bc : no_borrows v -> strip_outer_loans v = VBorrow tb bc -> all_dead bc = true.
Proof.
  induction v; simpl; intros Hb E; try discriminate.
  - exact (IHv (no_borrows_dp [PiUnloan] _ v ltac:(repeat constructor) Hb) E).
  - injection E as -> ->; exact (no_borrows_all_dead _ _ Hb).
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
  | VBorrow t bc => VSymbolic (TRef (view_of bc) t)
  | VUnit | VSymbolic _ | VBot _ | VIgnored _ => v
  end.

Lemma strip_outer_loans_total_eq v : no_mut_loans v -> no_borrows v -> no_bottoms v -> strip_outer_loans v = strip_outer_loans_total v.
Proof.
  assert (Sub : forall d x y, dp_applies d x y -> no_mut_loans x -> no_borrows x -> no_bottoms x ->
                  no_mut_loans y /\ no_borrows y /\ no_bottoms y)
    by (intros d x y Hd Hm Hb Hn; split; [exact (no_mut_loans_sub _ _ _ Hd Hm) | split; [exact (no_borrows_dp _ _ _ Hd Hb) |]];
        intros [(d' & t' & Hd') | (d' & t' & bc' & Hd' & Hdd)]; apply Hn;
        [left; exists (d ++ d'), t' | right; exists (d ++ d'), t', bc'; split; [| exact Hdd]]; exact (dp_applies_app _ _ _ _ _ Hd Hd')).
  induction v; simpl; intros Hm Hb Hn; try reflexivity.
  - destruct (Sub _ _ _ (DPPair0 _ _ _ _ (DPNil v1) : dp_applies [PiProj 0] (VPair v1 v2) v1) Hm Hb Hn) as (? & ? & ?),
             (Sub _ _ _ (DPPair1 _ _ _ _ (DPNil v2) : dp_applies [PiProj 1] (VPair v1 v2) v2) Hm Hb Hn) as (? & ? & ?).
    rewrite IHv1, IHv2 by assumption; reflexivity.
  - destruct (Sub [PiProj 0] (VLeft v t) v ltac:(repeat constructor) Hm Hb Hn) as (? & ? & ?); rewrite IHv by assumption; reflexivity.
  - destruct (Sub [PiProj 1] (VRight t v) v ltac:(repeat constructor) Hm Hb Hn) as (? & ? & ?); rewrite IHv by assumption; reflexivity.
  - exfalso; apply Hm; exists [], l, t; constructor.
  - destruct (Sub [PiUnloan] (VShrLoan l v) v ltac:(repeat constructor) Hm Hb Hn) as (? & ? & ?); apply IHv; assumption.
  - exfalso; pose proof (no_borrows_all_dead _ _ Hb) as Hd; apply Hn; right; exists [], t, b; split; [constructor |].
    destruct b as [q e | e0 e1]; simpl in Hd.
    + destruct e; try discriminate; exists q, t0; constructor.
    + destruct e0; try discriminate; exists VP0, t0; constructor.
Qed.

Lemma no_bottoms_sub d v x : dp_applies d v x -> no_bottoms v -> no_bottoms x.
Proof.
  intros Hd Hn [(d' & t & H) | (d' & t & bc & H & Hx)]; apply Hn;
    [left; exists (d ++ d'), t | right; exists (d ++ d'), t, bc; split; [| exact Hx]]; exact (dp_applies_app _ _ _ _ _ Hd H).
Qed.

Lemma no_ignored_sub d v x : dp_applies d v x -> no_ignored v -> no_ignored x.
Proof. intros Hd Hn (d' & t & H); apply Hn; exists (d ++ d'), t; exact (dp_applies_app _ _ _ _ _ Hd H). Qed.

Lemma live_in_noborrows x d t bc q b : no_borrows x -> dp_applies d x (VBorrow t bc) -> vp_applies q bc b -> (forall k, b <> BDead k) -> False.
Proof.
  intros [Hm Hs] Hd Hv Hb; destruct b as [l c | l u | k]; [| | exact (Hb k eq_refl)].
  - apply Hm; exists d, l, (VBorrow t bc); split; [exact Hd | econstructor; exact Hv].
  - apply Hs; exists d, l, (VBorrow t bc); split; [exact Hd | econstructor; exact Hv].
Qed.

Lemma mut_loan_no_borrows l u : no_borrows (VMutLoan l u).
Proof. split; intros (dp & l' & w & Hd & He); inversion Hd; subst; inversion He. Qed.

Lemma mut_loan_no_bottoms l u : no_bottoms (VMutLoan l u).
Proof. intros [(dp & t & Hd) | (dp & t & bc & Hd & _)]; inversion Hd. Qed.

Lemma no_ref_no_borrows w : contains_ref (ty_of w) = false -> no_borrows w.
Proof.
  intro Hr; split; intros (dp & l & w' & Hd & He); inversion He; subst;
    rewrite (ref_under _ _ _ Hd eq_refl) in Hr; discriminate.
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

Lemma borrow_updates_view q bc b b' bc' :
  borrow_updates q bc b' bc' -> vp_applies q bc b -> entry_mode b' = entry_mode b -> view_of bc' = view_of bc.
Proof. destruct 1; intros He E; inversion He; subst; simpl; rewrite E; reflexivity. Qed.

Lemma borrow_updates_back q q' bc b' bc' c :
  borrow_updates q bc b' bc' -> q' <> q -> vp_applies q' bc' c -> vp_applies q' bc c.
Proof. destruct 1; intros Hne He; inversion He; subst; try congruence; constructor. Qed.

(** * Values *)

Lemma val_updates_applies
  (bigv bigv' v : val) (dp : direct_path)
  (up : val_updates dp bigv v bigv') :
  dp_applies dp bigv' v.
Proof.
  induction up; try solve [econstructor; eauto].
  eapply DPUnbor; [exact (borrow_updates_new _ _ _ _ H0) | exact IHup].
Qed.

Lemma val_updates_ty (dp : direct_path) (v w v' : val) :
  val_updates dp v w v' ->
  ty_of v' = ty_of v.
Proof.
  induction 1; cbn; try congruence.
  rewrite (borrow_updates_view _ _ _ _ _ H1 H eq_refl); reflexivity.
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

Lemma val_updates_nil u w x : val_updates [] u w x -> x = w.
Proof. intro H; inversion H; reflexivity. Qed.

Lemma val_updates_loan_out s dq k u w vr : val_updates (s :: dq) (VShrLoan k u) w vr -> exists u', vr = VShrLoan k u'.
Proof. intro H; inversion H; subst; eexists; reflexivity. Qed.

Lemma val_updates_loan_in s dq vl w k u : val_updates (s :: dq) vl w (VShrLoan k u) -> exists u', vl = VShrLoan k u'.
Proof. intro H; inversion H; subst; eexists; reflexivity. Qed.

(** * States *)

Definition out_shape (sv : val) : Prop :=
  (exists t, sv = sym_of t) \/ (exists a b, sv = VPair a b) \/
  (exists t bc, sv = VBorrow t bc /\ ~ has_dead_entry bc).
