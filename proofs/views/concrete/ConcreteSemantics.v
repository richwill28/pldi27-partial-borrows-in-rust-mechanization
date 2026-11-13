Require Import Mechanization.semantics.views.concrete.ConcreteSemantics.
Require Import Mechanization.proofs.views.common.operations.ViewsOperations.
Require Export Mechanization.proofs.views.concrete.operations.ValueOperations.
From Stdlib Require Import List.
Require Import Mechanization.semantics.views.concrete.data.State Mechanization.semantics.views.concrete.ConcreteSemantics.
Require Import Mechanization.semantics.common.data.Base Mechanization.proofs.common.lib Mechanization.proofs.common.operations.CommonOperations.
Require Export Mechanization.proofs.views.common.operations.ViewsOperations.
From Stdlib Require Import List Arith.
Import ListNotations.

Definition fp_is_prefix (pref pi : full_path) : Prop :=
  fst pref = fst pi /\ dp_is_prefix (snd pref) (snd pi).

Definition fp_nested (pi1 pi2 : full_path) : Prop :=
  fp_is_prefix pi1 pi2 \/ fp_is_prefix pi2 pi1.

Definition fp_disjoint (pi1 pi2 : full_path) : Prop :=
  ~ (fp_nested pi1 pi2).

(** The path of the entry's content. *)
Definition fea_content (fea : full_entry_addr) : full_path :=
  (fst fea, fst (snd fea) ++ [PiUnbor (snd (snd fea))]).

Lemma state_get_va_after_set (va : val_addr) (v : val) (o o' : state) :
  state_set_va va v o o' -> state_get_va va o' = Some v.
Proof.
  intro H; destruct H as [n v fr an an' Hlu | n x v fr fr' f an Hn Hlu]; simpl.
  - exact (list_update_at _ _ _ _ Hlu).
  - rewrite (list_update_at _ _ _ _ Hlu); destruct x; reflexivity.
Qed.

Lemma state_set_va_exists (va : val_addr) (b : val) (o : state) :
  (exists u, state_get_va va o = Some u) -> exists o', state_set_va va b o o'.
Proof.
  intros [u Hu]; destruct o as [fr an]; destruct va as [n x | n]; simpl in Hu.
  - destruct (nth_error fr n) as [f|] eqn:Hf; [| discriminate].
    exists {| frames := list_set n (frame_set x b f) fr; anons := an |}.
    apply (StateSetFrames _ _ _ _ _ f); [exact Hf | apply (list_set_update _ _ f); exact Hf].
  - exists {| frames := fr; anons := list_set n b an |}.
    constructor; apply (list_set_update _ _ u); exact Hu.
Qed.

(** The functional form of [state_set_va]. *)
Definition sset (va : val_addr) (u : val) (o : state) : state :=
  match va with
  | Inanons n => {| frames := frames o; anons := list_set n u (anons o) |}
  | Inframes n x =>
      match nth_error (frames o) n with
      | Some f => {| frames := list_set n (frame_set x u f) (frames o); anons := anons o |}
      | None => o
      end
  end.

Lemma state_set_va_sset (va : val_addr) (u : val) (o o' : state) :
  state_set_va va u o o' -> o' = sset va u o.
Proof.
  intro H; destruct H as [n w fr an an' Hu | n x w fr fr' f an Hn Hu]; simpl.
  - rewrite (list_update_list_set _ _ _ _ Hu); reflexivity.
  - rewrite Hn, (list_update_list_set _ _ _ _ Hu); reflexivity.
Qed.

Lemma sset_state_set_va (va : val_addr) (u : val) (o : state) :
  (exists b, state_get_va va o = Some b) -> state_set_va va u o (sset va u o).
Proof.
  destruct o as [fr an]; destruct va as [n x | n]; simpl; intros [b Hb].
  - destruct (nth_error fr n) as [f|] eqn:Hf; simpl in Hb; [| discriminate].
    apply (StateSetFrames _ _ _ _ _ f); [exact Hf | apply (list_set_update _ _ f); exact Hf].
  - constructor; apply (list_set_update _ _ b); exact Hb.
Qed.

Lemma sset_get_here (va : val_addr) (u : val) (o : state) (b : val) :
  state_get_va va o = Some b -> state_get_va va (sset va u o) = Some u.
Proof.
  destruct o as [fr an]; destruct va as [n x | n]; simpl; intro Hb.
  - destruct (nth_error fr n) as [f|] eqn:Hf; simpl in Hb; [| discriminate]; simpl.
    rewrite nth_error_list_set by (rewrite Hf; discriminate); destruct x; reflexivity.
  - apply nth_error_list_set; rewrite Hb; discriminate.
Qed.

Lemma sset_same (va : val_addr) (u1 u2 : val) (o : state) :
  sset va u1 (sset va u2 o) = sset va u1 o.
Proof.
  destruct o as [fr an]; destruct va as [n x | n]; simpl.
  - destruct (nth_error fr n) as [f|] eqn:Hf; simpl; [| rewrite Hf; reflexivity].
    rewrite nth_error_list_set by (rewrite Hf; discriminate).
    rewrite list_set_set_same; destruct x; reflexivity.
  - rewrite list_set_set_same; reflexivity.
Qed.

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
  intros H Hne; destruct H as [n v fr an an' Hlu | n x v fr fr' f an Hn Hlu];
    destruct va' as [n' x' | n']; simpl; try reflexivity.
  - destruct (Nat.eq_dec n' n) as [->|Hn']; [exfalso; apply Hne; reflexivity|].
    exact (list_update_other _ _ _ _ _ Hlu Hn').
  - destruct (Nat.eq_dec n' n) as [->|Hn'].
    2: rewrite (list_update_other _ _ _ _ _ Hlu Hn'); reflexivity.
    rewrite (list_update_at _ _ _ _ Hlu), Hn; simpl.
    destruct x, x'; try (exfalso; apply Hne; reflexivity); reflexivity.
Qed.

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

Lemma sset_comm (va va' : val_addr) (u u' : val) (o : state) :
  va <> va' -> sset va u (sset va' u' o) = sset va' u' (sset va u o).
Proof.
  intro Hne; destruct o as [fr an]; destruct va as [n x | n], va' as [n' x' | n']; simpl.
  - destruct (Nat.eq_dec n n') as [<- | Hn].
    + destruct (nth_error fr n) as [f|] eqn:Hf; simpl; [| rewrite Hf; reflexivity].
      rewrite !nth_error_list_set by (rewrite Hf; discriminate).
      rewrite !list_set_set_same; destruct x, x'; first [congruence | reflexivity].
    + destruct (nth_error fr n) as [f|] eqn:Hf, (nth_error fr n') as [f'|] eqn:Hf'; simpl;
        rewrite ?nth_error_list_set_other by congruence; rewrite ?Hf, ?Hf'; try reflexivity.
      rewrite list_set_comm by congruence; reflexivity.
  - destruct (nth_error fr n); reflexivity.
  - destruct (nth_error fr n'); reflexivity.
  - rewrite list_set_comm by congruence; reflexivity.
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

Lemma fp_applies_det (fp : full_path) (o : state) (u u' : val) :
  fp_applies fp o u -> fp_applies fp o u' -> u = u'.
Proof.
  intros [b [Hg Hd]] [b' [Hg' Hd']]; rewrite Hg in Hg'; injection Hg' as <-.
  exact (dp_applies_det _ _ _ _ Hd Hd').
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
