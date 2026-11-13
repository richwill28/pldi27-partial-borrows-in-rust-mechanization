From Stdlib Require Import List.
Require Export Mechanization.semantics.views.symbolic.SymbolicSemantics.
Require Export Mechanization.proofs.views.symbolic.operations.ValueOperations.
Require Import Mechanization.proofs.views.common.operations.ViewsOperations.
From Stdlib Require Import List Arith Lia.
Require Export Mechanization.semantics.views.symbolic.data.State Mechanization.semantics.views.symbolic.SymbolicSemantics.
Require Import Mechanization.semantics.common.data.Base Mechanization.proofs.common.lib Mechanization.proofs.common.operations.CommonOperations.
Require Export Mechanization.proofs.views.common.operations.ViewsOperations.
Import ListNotations.

Definition fp_is_prefix (pref pi : full_path) : Prop :=
  (fst pref) = fst pi /\ (dp_is_prefix (snd pref) (snd pi)).

Definition fp_nested (pi1 pi2 : full_path) : Prop :=
  fp_is_prefix pi1 pi2 \/ fp_is_prefix pi2 pi1.

Definition fp_disjoint (pi1 pi2 : full_path) : Prop :=
  ~ (fp_nested pi1 pi2).

(** The path of the entry's content. *)
Definition fea_content (fea : full_entry_addr) : full_path :=
  (fst fea, fst (snd fea) ++ [PiUnbor (snd (snd fea))]).

Definition state_set (x : var) (v : val) (o : state) : state :=
  {|
    vars := frame_set x v (vars o);
    anons := anons o;
    abs := abs o
  |}.

Inductive state_contains_mut_bor : loc -> state -> Prop :=
  | SCMB :
    forall l o fp v,
      fp_applies fp o v ->
      has_mut_entry l v ->
      state_contains_mut_bor l o.

(** * Addresses *)

Lemma state_get_va_after_set (va : val_addr) (v : val) (o o' : state) :
  state_set_va va v o o' -> state_get_va va o' = Some v.
Proof.
  intro H; destruct H as [n v fr an an' ab Hlu | x v fr an ab | i v ahd atl a a' fr an ab0 ab1 Hlu]; simpl.
  - exact (list_update_at _ _ _ _ Hlu).
  - destruct x; reflexivity.
  - unfold ab1; unfold get_abs; simpl; rewrite nth_error_length; exact (list_update_at _ _ _ _ Hlu).
Qed.

(** The functional form of [state_set_va]. *)
Definition sset (va : val_addr) (u : val) (o : state) : state :=
  match va with
  | Var x => {| vars := frame_set x u (vars o); anons := anons o; abs := abs o |}
  | Anon n => {| vars := vars o; anons := list_set n u (anons o); abs := abs o |}
  | InAbs r i =>
      match nth_error (abs o) r with
      | Some a => {| vars := vars o; anons := anons o; abs := list_set r (list_set i u a) (abs o) |}
      | None => o
      end
  end.

Lemma state_set_va_sset (va : val_addr) (u : val) (o o' : state) :
  state_set_va va u o o' -> o' = sset va u o.
Proof.
  intro H; destruct H as [n w fr an an' ab Hlu | x w fr an ab | i w ahd atl a a' fr an ab0 ab1 Hlu]; simpl.
  - rewrite (list_update_list_set _ _ _ _ Hlu); reflexivity.
  - reflexivity.
  - unfold ab0, ab1; simpl; rewrite nth_error_length, (list_update_list_set _ _ _ _ Hlu), list_set_app; reflexivity.
Qed.

Lemma sset_state_set_va (va : val_addr) (u : val) (o : state) :
  (exists b, state_get_va va o = Some b) -> state_set_va va u o (sset va u o).
Proof.
  destruct o as [fr an ab]; destruct va as [x | n | r i]; simpl; intros [b Hb].
  - constructor.
  - constructor; apply (list_set_update _ _ b); exact Hb.
  - unfold get_abs in Hb; simpl in Hb.
    destruct (nth_error ab r) as [a|] eqn:Ha; simpl in Hb; [| discriminate].
    destruct (nth_error_split _ _ Ha) as [hd [tl [-> Hlen]]]; subst r.
    rewrite list_set_app.
    apply (StateSetAbs _ _ hd tl a); apply (list_set_update _ _ b); exact Hb.
Qed.

Lemma sset_get_here (va : val_addr) (u : val) (o : state) (b : val) :
  state_get_va va o = Some b -> state_get_va va (sset va u o) = Some u.
Proof.
  destruct o as [fr an ab]; destruct va as [x | n | r i]; simpl; intro Hb.
  - destruct x; reflexivity.
  - apply nth_error_list_set; rewrite Hb; discriminate.
  - unfold get_abs in *; simpl in *.
    destruct (nth_error ab r) as [a|] eqn:Ha; simpl in Hb; [| discriminate]; simpl.
    rewrite nth_error_list_set by (rewrite Ha; discriminate).
    apply nth_error_list_set; rewrite Hb; discriminate.
Qed.

Lemma sset_same (va : val_addr) (u1 u2 : val) (o : state) :
  sset va u1 (sset va u2 o) = sset va u1 o.
Proof.
  destruct o as [fr an ab]; destruct va as [x | n | r i]; simpl.
  - destruct x; reflexivity.
  - rewrite list_set_set_same; reflexivity.
  - destruct (nth_error ab r) as [a|] eqn:Ha; simpl; [| rewrite Ha; reflexivity].
    rewrite nth_error_list_set by (rewrite Ha; discriminate).
    rewrite !list_set_set_same; reflexivity.
Qed.

Lemma state_set_va_exists (va : val_addr) (b : val) (o : state) :
  (exists u, state_get_va va o = Some u) -> exists o', state_set_va va b o o'.
Proof. intro H; exists (sset va b o); apply sset_state_set_va; exact H. Qed.

(** * Paths *)

Lemma val_addr_eq_dec (a b : val_addr) : {a = b} + {a <> b}.
Proof. decide equality; try apply Nat.eq_dec; decide equality. Qed.

Lemma fp_disjoint_sym (a b : full_path) : fp_disjoint a b -> fp_disjoint b a.
Proof. intros H [Hp|Hp]; apply H; [right|left]; exact Hp. Qed.

Lemma fp_disjoint_dp (va : val_addr) (a b : direct_path) :
  fp_disjoint (va, a) (va, b) -> dp_disjoint a b.
Proof. intros H [Hp|Hp]; apply H; [left|right]; split; [reflexivity | exact Hp | reflexivity | exact Hp]. Qed.

Lemma state_set_va_other (va va' : val_addr) (v : val) (o o' : state) :
  state_set_va va v o o' -> va' <> va -> state_get_va va' o' = state_get_va va' o.
Proof.
  intros H Hne; destruct H as [n v fr an an' ab Hlu | x v fr an ab | i v ahd atl a a' fr an ab0 ab1 Hlu];
    try (unfold ab0, ab1); destruct va' as [x' | n' | r' i']; simpl; try reflexivity.
  - destruct (Nat.eq_dec n' n) as [->|Hn']; [exfalso; apply Hne; reflexivity |].
    exact (list_update_other _ _ _ _ _ Hlu Hn').
  - destruct x, x'; try (exfalso; apply Hne; reflexivity); reflexivity.
  - unfold get_abs; simpl.
    destruct (Nat.eq_dec r' (length ahd)) as [->|Hr].
    + rewrite !nth_error_length.
      destruct (Nat.eq_dec i' i) as [->|Hi]; [exfalso; apply Hne; reflexivity |].
      exact (list_update_other _ _ _ _ _ Hlu Hi).
    + destruct (Nat.lt_ge_cases r' (length ahd)) as [Hlt|Hge].
      * rewrite !nth_error_app1 by assumption; reflexivity.
      * rewrite !nth_error_app2 by lia.
        destruct (r' - length ahd) eqn:E; [lia | reflexivity].
Qed.

Lemma fp_applies_det (fp : full_path) (o : state) (u u' : val) :
  fp_applies fp o u -> fp_applies fp o u' -> u = u'.
Proof.
  intros [b [Hg Hd]] [b' [Hg' Hd']]; rewrite Hg in Hg'; injection Hg' as <-.
  exact (dp_applies_det _ _ _ _ Hd Hd').
Qed.

(** * Entries *)

Definition fea_of (fp : full_path) (q : viewpoint) : full_entry_addr :=
  (fst fp, (snd fp, q)).

(** The part of the reference the entry covers. *)
Definition fea_vp (fea : full_entry_addr) : viewpoint :=
  snd (snd fea).

Lemma fea_path_of fp q : fea_path (fea_of fp q) = fp.
Proof. destruct fp; reflexivity. Qed.

Lemma fea_applies_inv fea o b :
  fea_applies fea o b ->
  exists t bc, fp_applies (fea_path fea) o (VBorrow t bc) /\ vp_applies (fea_vp fea) bc b.
Proof.
  intros (bigv & Hg & t & bc & Hd & He); exists t, bc; split; [exists bigv; split |]; assumption.
Qed.

Lemma fea_applies_at fp q o t bc b :
  fp_applies fp o (VBorrow t bc) -> vp_applies q bc b -> fea_applies (fea_of fp q) o b.
Proof. intros (bigv & Hg & Hd) He; exists bigv; split; [exact Hg | exists t, bc; split; assumption]. Qed.

Lemma dead_single_disjoint fp o t q k owner l t' :
  fp_applies fp o (VBorrow t (SingleBorrow q (BDead k))) -> fp_applies owner o (VMutLoan l t') -> fp_disjoint fp owner.
Proof.
  destruct fp as [va d], owner as [vo d']; intros (big & Hg & Hd) (big' & Hg' & Hd') [[E (s & P)] | [E (s & P)]];
    cbn [fst snd] in *; subst; rewrite Hg in Hg'; injection Hg' as <-.
  - destruct (single_mut_loan _ _ _ _ _ _ _ _ Hd Hd') as (e' & ->).
    destruct (dp_applies_split _ _ _ _ Hd') as (x & Hx & Hs).
    rewrite (dp_applies_det _ _ _ _ Hx Hd) in Hs; inversion Hs; subst.
    match goal with He : vp_applies _ (SingleBorrow _ _) _ |- _ => inversion He end.
  - pose proof (leaf_mut_loan _ _ _ _ _ _ Hd' Hd) as ->; rewrite app_nil_r in Hd.
    pose proof (dp_applies_det _ _ _ _ Hd Hd') as E; discriminate E.
Qed.

Lemma bot_loan_disjoint fp o t owner l t' :
  fp_applies fp o (VBot t) -> fp_applies owner o (VMutLoan l t') -> fp_disjoint fp owner.
Proof.
  destruct fp as [va d], owner as [vo d']; intros (big & Hg & Hd) (big' & Hg' & Hd') [[E (s & P)] | [E (s & P)]];
    cbn [fst snd] in *; subst; rewrite Hg in Hg'; injection Hg' as <-.
  - destruct (dp_applies_split _ _ _ _ Hd') as (x & Hx & Hs).
    rewrite (dp_applies_det _ _ _ _ Hx Hd) in Hs; inversion Hs.
  - pose proof (leaf_mut_loan _ _ _ _ _ _ Hd' Hd) as ->; rewrite app_nil_r in Hd.
    pose proof (dp_applies_det _ _ _ _ Hd Hd') as E; discriminate E.
Qed.

(** * Entries *)

Lemma state_updates_applies (fp : full_path) (o : state) (w : val) (o' : state) :
  state_updates fp o w o' -> fp_applies fp o' w.
Proof.
  intros [big [big' [Hg [Hup Hs]]]]; exists big'; split.
  - exact (state_get_va_after_set _ _ _ _ Hs).
  - exact (val_updates_applies _ _ _ _ Hup).
Qed.

Lemma state_updates_exists (fp : full_path) (o : state) (old w : val) :
  fp_applies fp o old -> ty_of w = ty_of old -> exists o', state_updates fp o w o'.
Proof.
  intros [b [Hg Hd]] Hty.
  destruct (val_updates_exists _ _ _ _ Hd Hty) as [b' Hb'].
  destruct (state_set_va_exists (fst fp) b' o (ex_intro _ b Hg)) as [o' Ho'].
  exists o', b, b'; auto.
Qed.

Lemma state_updates_overwrite (fp : full_path) (o : state) (w1 w2 : val) (o1 o2 : state) :
  state_updates fp o w1 o1 -> state_updates fp o w2 o2 -> state_updates fp o1 w2 o2.
Proof.
  intros [b [b1 [Hg [Hv1 Hs1]]]] [b' [b2 [Hg' [Hv2 Hs2]]]].
  rewrite Hg in Hg'; injection Hg' as <-.
  exists b1, b2; split; [exact (state_get_va_after_set _ _ _ _ Hs1) |].
  split; [exact (val_updates_overwrite _ _ _ _ _ _ Hv1 Hv2) |].
  rewrite (state_set_va_sset _ _ _ _ Hs1), (state_set_va_sset _ _ _ _ Hs2), <- (sset_same _ b2 b1 o).
  apply sset_state_set_va; exists b1; exact (sset_get_here _ _ _ _ Hg).
Qed.

Lemma state_updates_old (fp : full_path) (o : state) (w : val) (o' : state) :
  state_updates fp o w o' -> exists old, fp_applies fp o old /\ ty_of w = ty_of old.
Proof.
  intros [b [b' [Hg [Hv _]]]]; destruct (val_updates_old _ _ _ _ Hv) as [old [Hd Hty]].
  exists old; split; [exists b; split; assumption | exact Hty].
Qed.

Lemma state_updates_disjoint (fp1 fp2 : full_path) (o : state) (w : val) (o' : state) (u : val) :
  fp_disjoint fp1 fp2 -> state_updates fp2 o w o' -> fp_applies fp1 o u -> fp_applies fp1 o' u.
Proof.
  destruct fp1 as [va1 dp1], fp2 as [va2 dp2].
  intros Hd [b [b' [Hg [Hv Hs]]]] [c [Hc Hdc]]; simpl in *.
  destruct (val_addr_eq_dec va1 va2) as [->|Hne].
  - rewrite Hg in Hc; injection Hc as <-.
    exists b'; split; [exact (state_get_va_after_set _ _ _ _ Hs) |].
    apply (val_updates_disjoint dp2 dp1 b w); [| exact Hv | exact Hdc].
    apply (fp_disjoint_dp va2); exact (fp_disjoint_sym _ _ Hd).
  - exists c; split; [simpl; rewrite (state_set_va_other _ _ _ _ _ Hs Hne); exact Hc | exact Hdc].
Qed.

Lemma state_updates_entry_inv fea o b' o' :
  state_updates_entry fea o b' o' ->
  exists t bc bc',
    fp_applies (fea_path fea) o (VBorrow t bc) /\
    borrow_updates (fea_vp fea) bc b' bc' /\
    state_updates (fea_path fea) o (VBorrow t bc') o'.
Proof.
  intros (bigv & bigv' & Hg & (t & bc & bc' & Hd & Hr & Hv) & Hs).
  exists t, bc, bc'; split; [exists bigv; split; assumption |].
  split; [exact Hr | exists bigv, bigv'; repeat split; assumption].
Qed.

Lemma state_updates_entry_at fp q o t bc b' bc' o' :
  fp_applies fp o (VBorrow t bc) -> borrow_updates q bc b' bc' ->
  state_updates fp o (VBorrow t bc') o' -> state_updates_entry (fea_of fp q) o b' o'.
Proof.
  intros (bigv & Hg & Hd) Hr (bigv1 & bigv' & Hg1 & Hv & Hs).
  rewrite Hg in Hg1; injection Hg1 as <-.
  exists bigv, bigv'; split; [exact Hg | split; [exists t, bc, bc'; repeat split; assumption | exact Hs]].
Qed.

Lemma give_back_applies (fp : full_path) (w : val) (o : state) (v : val) (o' : state) :
  give_back fp w o v o' -> fp_applies fp o w.
Proof.
  destruct 1 as [fp w o v o' _ Hw _ | v e FR an abs_hd a_hd a_tl abs_tl _]; [exact Hw |].
  exists e; split; [| constructor]; simpl; unfold get_abs; simpl.
  rewrite nth_error_app2, Nat.sub_diag by lia; simpl.
  rewrite nth_error_app2, Nat.sub_diag by lia; reflexivity.
Qed.

Lemma give_back_disjoint (fp owner : full_path) (w : val) (o : state) (v : val) (o' : state) (u : val) :
  fp_disjoint fp owner -> ~ fp_inside_region_abs fp ->
  give_back owner w o v o' -> fp_applies fp o u -> fp_applies fp o' u.
Proof.
  intros Hd Hna Hg; destruct Hg as [owner w o v o' _ _ Hu | v e FR an abs_hd a_hd a_tl abs_tl _].
  - exact (state_updates_disjoint _ _ _ _ _ _ Hd Hu).
  - destruct fp as [[x | n | r i] dp]; [exact (fun H => H) | exact (fun H => H) |].
    exfalso; apply Hna; exists r, i; reflexivity.
Qed.

Lemma sset_comm (va va' : val_addr) (u u' : val) (o : state) :
  va <> va' -> sset va u (sset va' u' o) = sset va' u' (sset va u o).
Proof.
  intro Hne; destruct o as [fr an ab]; destruct va as [x | n | r i], va' as [x' | n' | r' i']; simpl.
  all: first [ reflexivity
             | destruct x, x'; try congruence; reflexivity
             | rewrite list_set_comm by congruence; reflexivity
             | destruct (nth_error ab r') eqn:E; simpl; reflexivity
             | destruct (nth_error ab r) eqn:E; simpl; reflexivity
             | idtac ].
  destruct (Nat.eq_dec r r') as [<- | Hr].
    + destruct (nth_error ab r) as [a|] eqn:Ha; simpl; [| rewrite Ha; reflexivity].
      rewrite !nth_error_list_set by (rewrite Ha; discriminate).
      rewrite !list_set_set_same, list_set_comm by congruence; reflexivity.
    + destruct (nth_error ab r) as [a|] eqn:Ha, (nth_error ab r') as [a'|] eqn:Ha'; simpl;
        rewrite ?nth_error_list_set_other by congruence; rewrite ?Ha, ?Ha'; try reflexivity.
      rewrite list_set_comm by congruence; reflexivity.
Qed.

Lemma state_updates_disjoint_back (fp1 fp2 : full_path) (o : state) (w : val) (o' : state) (u : val) :
  fp_disjoint fp1 fp2 -> state_updates fp2 o w o' -> fp_applies fp1 o' u -> fp_applies fp1 o u.
Proof.
  destruct fp1 as [va1 dp1], fp2 as [va2 dp2].
  intros Hd [b [b' [Hg [Hv Hs]]]] [c [Hc Hdc]]; simpl in *.
  destruct (val_addr_eq_dec va1 va2) as [->|Hne].
  - rewrite (state_get_va_after_set _ _ _ _ Hs) in Hc; injection Hc as <-.
    exists b; split; [exact Hg |].
    apply (val_updates_disjoint_back dp2 dp1 b w b'); [| exact Hv | exact Hdc].
    apply (fp_disjoint_dp va2); exact (fp_disjoint_sym _ _ Hd).
  - exists c; split; [simpl; rewrite <- (state_set_va_other _ _ _ _ _ Hs Hne); exact Hc | exact Hdc].
Qed.

Lemma state_updates_comm (fp1 fp2 : full_path) (o : state) (w1 w2 : val) (o1 o2 : state) :
  fp_disjoint fp1 fp2 -> state_updates fp1 o w1 o1 -> state_updates fp2 o1 w2 o2 ->
  exists o1', state_updates fp2 o w2 o1' /\ state_updates fp1 o1' w1 o2.
Proof.
  destruct fp1 as [va1 d1], fp2 as [va2 d2].
  intros Hd (b & b' & Hg1 & Hv1 & Hs1) (c & c' & Hg2 & Hv2 & Hs2); simpl in *.
  apply state_set_va_sset in Hs1, Hs2; subst o1 o2.
  destruct (val_addr_eq_dec va1 va2) as [<-|Hne].
  - rewrite (sset_get_here _ _ _ _ Hg1) in Hg2; injection Hg2 as <-.
    destruct (val_updates_comm _ _ _ _ _ _ _ (fp_disjoint_dp _ _ _ Hd) Hv1 Hv2) as (m & Hm1 & Hm2).
    exists (sset va1 m o); split.
    + exists b, m; split; [exact Hg1 | split; [exact Hm1 | apply sset_state_set_va; exists b; exact Hg1]].
    + exists m, c'; split; [exact (sset_get_here _ _ _ _ Hg1) | split; [exact Hm2 |]].
      rewrite sset_same, <- (sset_same va1 c' m o).
      apply sset_state_set_va; exists m; exact (sset_get_here _ _ _ _ Hg1).
  - pose proof (sset_state_set_va va1 b' o (ex_intro _ b Hg1)) as H1.
    rewrite (state_set_va_other _ _ _ _ _ H1 (fun E => Hne (eq_sym E))) in Hg2.
    pose proof (sset_state_set_va va2 c' o (ex_intro _ c Hg2)) as H2.
    exists (sset va2 c' o); split.
    + exists c, c'; split; [exact Hg2 | split; [exact Hv2 | exact H2]].
    + exists b, b'; simpl; split; [rewrite (state_set_va_other _ _ _ _ _ H2 Hne); exact Hg1 | split; [exact Hv1 |]].
      rewrite (sset_comm va2 va1) by (intro E; apply Hne; symmetry; exact E).
      apply sset_state_set_va; exists b; rewrite (state_set_va_other _ _ _ _ _ H2 Hne); exact Hg1.
Qed.

Lemma updates_give_back_comm (fp owner : full_path) (w : val) (o : state) (v : val) (o1 : state) (u : val) (o2 : state) :
  fp_disjoint fp owner -> ~ fp_inside_region_abs fp ->
  state_updates fp o u o1 -> give_back owner w o1 v o2 ->
  exists o1', give_back owner w o v o1' /\ state_updates fp o1' u o2.
Proof.
  intros Hd Hna Hu Hg; destruct Hg as [owner w o1 v o2 Hno Hw Hv | v e FR an abs_hd a_hd a_tl abs_tl Hnl].
  - destruct (state_updates_comm _ _ _ _ _ _ _ Hd Hu Hv) as (o1' & H1 & H2).
    exists o1'; split; [| exact H2].
    apply GiveBackInPlace; [exact Hno | exact (state_updates_disjoint_back _ _ _ _ _ _ (fp_disjoint_sym _ _ Hd) Hu Hw) | exact H1].
  - destruct Hu as (b & b' & Hg & Hv & Hs); apply state_set_va_sset in Hs.
    destruct o as [FR0 an0 ab0].
    destruct fp as [[x | n | r i] dp]; [| | exfalso; apply Hna; exists r, i; reflexivity]; simpl in *;
      injection Hs as -> -> <-.
    + exists {| vars := FR0; anons := an0; abs := abs_hd ++ [a_hd ++ a_tl] ++ abs_tl |}; split; [apply GiveBackAbs; exact Hnl |].
      exists b, b'; split; [exact Hg | split; [exact Hv | constructor]].
    + exists {| vars := FR0; anons := an0; abs := abs_hd ++ [a_hd ++ a_tl] ++ abs_tl |}; split; [apply GiveBackAbs; exact Hnl |].
      exists b, b'; split; [exact Hg | split; [exact Hv | constructor; apply (list_set_update _ _ b); exact Hg]].
Qed.

(** * Calls *)

Lemma proj_output_entry_live k u b loan : proj_output_entry k u b loan -> forall k', b <> BDead k'.
Proof. destruct 1; discriminate. Qed.

Lemma proj_output_sub t v a dp sv : proj_output t v a -> dp_applies dp v sv -> out_shape sv.
Proof.
  intro H; revert dp sv; induction H as [t Hc | t0 t1 v0 v1 a0 a1 Hc H0 IH0 H1 IH1 Hd | t V bc a Hpc];
    intros dp sv Hdp.
  - left; eapply sym_of_sub; eassumption.
  - inversion Hdp; subst; eauto.
    right; left; eauto.
  - inversion Hdp as [| | | | | | t' bc' q l v0 sv' dp' He Hd]; subst.
    + right; right; exists t, bc; split; [reflexivity |].
      intros (q & k & He).
      destruct Hpc as [? ? ? ? ? ? _ Hb | ? ? ? ? ? ? ? ? Hb0 Hb1 _]; inversion He; subst;
        [exact (proj_output_entry_live _ _ _ _ Hb _ eq_refl)
        | exact (proj_output_entry_live _ _ _ _ Hb0 _ eq_refl)
        | exact (proj_output_entry_live _ _ _ _ Hb1 _ eq_refl)].
    + left.
      assert (Hv0 : exists u, v0 = sym_of u).
      { destruct Hpc as [? ? ? ? ? ? _ Hb | ? ? ? ? ? ? ? ? Hb0 Hb1 _]; inversion He; subst;
          [inversion Hb | inversion Hb0 | inversion Hb1]; subst; eexists; reflexivity. }
      destruct Hv0 as [u ->]; eapply sym_of_sub; eassumption.
Qed.

Lemma inst_sig_vout_constraints o v tout a vout :
  inst_sig o v tout a vout -> no_bottoms vout /\ no_loans vout.
Proof.
  inversion 1 as [? ? ? ? ? ? _ Hpo _]; subst.
  split; [intros [(dp & t & Hd) | (dp & t & bc & Hd & Hdead)] | split; intros (dp & l & x & Hd)];
    destruct (proj_output_sub _ _ _ _ _ Hpo Hd) as [[t' E] | [(a & b & E) | (t' & bc' & E & Hnd)]];
    try (destruct t'; discriminate E); try discriminate E.
  injection E as <- <-; exact (Hnd Hdead).
Qed.

Lemma proj_output_entry_mode k u b loan : proj_output_entry k u b loan -> entry_mode b = k.
Proof. destruct 1; reflexivity. Qed.

Lemma proj_output_ty t v a : proj_output t v a -> ty_of v = t.
Proof.
  induction 1 as [t _ | t0 t1 v0 v1 a0 a1 _ _ IH0 _ IH1 _ | t V bc a Hc]; simpl.
  - apply ty_of_sym_of.
  - rewrite IH0, IH1; reflexivity.
  - destruct Hc as [t q k u b loan _ Hb | t0 t1 k0 k1 b0 b1 loan0 loan1 Hb0 Hb1 _]; simpl;
      rewrite ?(proj_output_entry_mode _ _ _ _ Hb), ?(proj_output_entry_mode _ _ _ _ Hb0), ?(proj_output_entry_mode _ _ _ _ Hb1);
      reflexivity.
Qed.

(** * Runs *)

Scheme stmt_evals_mut := Induction for stmt_evals Sort Prop
  with stmt_evals_lifted_mut := Induction for stmt_evals_lifted Sort Prop.

(** Induction over symbolic runs, with the induction hypothesis for every
    unit result of [ESeq]'s first statement. *)
Theorem stmt_evals_easy_induction
  (pr : program)
  (P : state -> stmt -> list (res * state) -> Prop)
  (f : forall o, P o SRet [(RRet, o)])
  (f0 : forall o, P o SPanic [(RPanic, o)])
  (f1 : forall o s0 s1 (s0_res : list (res * state)) (s_sharp_is : list (list (res * state))),
    stmt_evals pr o s0 s0_res -> P o s0 s0_res ->
    stmt_evals_lifted pr (unit_states s0_res) s1 s_sharp_is ->
    Forall2 (fun oi s_sharp_i => P oi s1 s_sharp_i) (unit_states s0_res) s_sharp_is ->
    P o (SSeq s0 s1) (concat s_sharp_is ++ non_unit s0_res))
  (f2 : forall o p rv o', assign_evals o p rv o' -> P o (SAssign p rv) [(RUnit, o')])
  (f4 : forall o o0 o1 p pi pi' v (pr0 : program) l stm0 stm1 t0 t1 s0_sharp s1_sharp,
    read_at o p MImm pi v ->
    v = VSymbolic (TSum t0 t1) /\ pi' = pi \/
    v = VShrLoan l (VSymbolic (TSum t0 t1)) /\ pi' = push_backf PiUnloan pi ->
    state_updates pi' o (VLeft (sym_of t0) t1) o0 ->
    state_updates pi' o (VRight t0 (sym_of t1)) o1 ->
    stmt_evals pr o0 stm0 s0_sharp -> P o0 stm0 s0_sharp ->
    stmt_evals pr o1 stm1 s1_sharp -> P o1 stm1 s1_sharp ->
    P o (SMatch p stm0 stm1) (s0_sharp ++ s1_sharp))
  (f5 : forall o p l v v' t s1 s2 res, read o p MImm v ->
    v = VLeft v' t \/ v = VShrLoan l (VLeft v' t) ->
    stmt_evals pr o s1 res -> P o s1 res -> P o (SMatch p s1 s2) res)
  (f6 : forall o p l v v' t s1 s2 res, read o p MImm v ->
    v = VRight t v' \/ v = VShrLoan l (VRight t v') ->
    stmt_evals pr o s2 res -> P o s2 res -> P o (SMatch p s1 s2) res)
  (f7 : forall o0 o1 s res, env_reorg o0 o1 -> stmt_evals pr o1 s res -> P o1 s res -> P o0 s res)
  (f8 : forall o p fn op o', call_evals pr o p fn op o' -> P o (SCall p fn op) [(RUnit, o')])
  (f9 : forall o, P o SNil [(RUnit, o)])
  (o : state) (s : stmt) (r : list (res * state)) (evals : stmt_evals pr o s r) : P o s r.
Proof.
  set (P' := fun p o s r (evals : stmt_evals p o s r) => p = pr -> P o s r).
  set (P0' := fun p os s rs (evals : stmt_evals_lifted p os s rs) =>
    p = pr -> Forall2 (fun oi s_sharp_i => P oi s s_sharp_i) os rs).
  eapply (stmt_evals_mut P' P0').
  Unshelve.
  13: eassumption.
  13: reflexivity.
  all: unfold P', P0' in *; intros; subst.
  all: try solve [eauto].
  all: try constructor; auto.
Qed.
