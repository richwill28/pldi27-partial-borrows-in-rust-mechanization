(*! [LeToSymbolic] answers every reorganisation run: the symbolised value
    holds no location and no bottom, so the two sides are related by
    [ReorgCongruence.v]'s congruence along the whole run. *)

From Stdlib Require Import List Relations.Relation_Operators.
Require Import Mechanization.semantics.views.combined.PlusSemantics.
Require Import Mechanization.semantics.common.data.Base Mechanization.proofs.common.lib Mechanization.proofs.common.operations.CommonOperations.
Require Import Mechanization.proofs.views.combined.PlusSemantics.
Require Import Mechanization.proofs.views.symbolic.operations.ValueOperations.
Require Import Mechanization.proofs.views.simulation.reorg.ReorgReorder.
Require Import Mechanization.proofs.views.simulation.reorg.ReorgCongruence.
Import ListNotations.

Definition symbolizes (x y : val) : Prop :=
  y = VSymbolic (ty_of x) /\ val_has_no_locs x /\ no_bottoms x /\ no_ignored x /\ (forall ta tb, ty_of x <> TPair ta tb).

Lemma symbolizes_quiet x y : symbolizes x y -> quiet x /\ quiet y /\ ty_of x = ty_of y.
Proof.
  intros (-> & Hn & Hb & _ & _); split; [split; assumption |]; split; [| reflexivity]; split.
  - intros l Hc; inversion Hc as [? d ? sv Hd Hl]; subst; inversion Hd; subst; inversion Hl as [? ? Hm | ? ? Hs | |];
      subst; [inversion Hm | inversion Hs].
  - intros [(d & t & Hd) | (d & t & bc & Hd & _)]; inversion Hd.
Qed.

Lemma vc_le x y : vc symbolizes x y -> forall o va d, fp_applies (va, d) o x -> le_sharp o (state_write (va, d) o y).
Proof.
  apply (vc_mut symbolizes (fun x y _ => forall o va d, fp_applies (va, d) o x -> le_sharp o (state_write (va, d) o y))
           (fun b b' _ => forall o va d t bc q, fp_applies (va, d) o (VBorrow t bc) -> vp_applies q bc b ->
                            le_sharp o (state_write (va, d) o (VBorrow t (content_upd q (fun _ => b') bc))))
           (fun bc bc' _ => forall o va d t, fp_applies (va, d) o (VBorrow t bc) -> le_sharp o (state_write (va, d) o (VBorrow t bc'))));
    clear x y.
  - intros x o va d H; rewrite (state_write_self _ _ _ H); apply rt_refl.
  - intros x y (-> & Hn & Hb & Hi & Hp) o va d H; apply rt_step.
    apply (LeToSymbolic (va, d) x o); [exact H | apply state_updates_write; split; [exists x; split; [exact H | reflexivity] | reflexivity] | assumption..].
  - intros a a' b b' _ IHa _ IHb o va d H.
    assert (H0 : fp_applies (va, d ++ [PiProj 0]) o a) by exact (fp_applies_app (va, d) _ _ _ _ H (DPPair0 _ _ _ _ (DPNil _))).
    pose proof (IHa _ _ _ H0) as L1; rewrite (state_write_nest _ _ _ _ _ _ H) in L1; cbn in L1.
    pose proof (state_write_applies _ _ _ (VPair a' b) H) as H'.
    assert (H1 : fp_applies (va, d ++ [PiProj 1]) (state_write (va, d) o (VPair a' b)) b) by exact (fp_applies_app (va, d) _ _ _ _ H' (DPPair1 _ _ _ _ (DPNil _))).
    pose proof (IHb _ _ _ H1) as L2; rewrite (state_write_nest _ _ _ _ _ _ H'), state_write_write in L2; cbn in L2.
    exact (rt_trans _ _ _ _ _ L1 L2).
  - intros a a' t _ IH o va d H.
    pose proof (IH _ _ _ (fp_applies_app (va, d) _ _ _ _ H (DPLeft _ _ _ _ (DPNil _)))) as L1; rewrite (state_write_nest _ _ _ _ _ _ H) in L1; exact L1.
  - intros t a a' _ IH o va d H.
    pose proof (IH _ _ _ (fp_applies_app (va, d) _ _ _ _ H (DPRight _ _ _ _ (DPNil _)))) as L1; rewrite (state_write_nest _ _ _ _ _ _ H) in L1; exact L1.
  - intros l a a' _ IH o va d H.
    pose proof (IH _ _ _ (fp_applies_app (va, d) _ _ _ _ H (DPUnloan _ _ _ _ (DPNil _)))) as L1; rewrite (state_write_nest _ _ _ _ _ _ H) in L1; exact L1.
  - intros t bc bc' _ IH o va d H; exact (IH _ _ _ _ H).
  - intros b o va d t bc q H Hv.
    replace (content_upd q (fun _ => b) bc) with bc by (inversion Hv; subst; simpl; rewrite ?vp_eqb_refl; reflexivity).
    rewrite (state_write_self _ _ _ H); apply rt_refl.
  - intros l c c' _ IH o va d t bc q H Hv.
    pose proof (IH _ _ _ (fp_applies_app (va, d) _ _ _ _ H (DPUnbor _ _ _ _ _ _ _ Hv (DPNil _)))) as L1.
    rewrite (state_write_nest _ _ _ _ _ _ H) in L1; cbn in L1; unfold content_map in L1.
    rewrite (content_upd_ext_at q bc (BMut l c) (entry_map (fun _ => c')) (fun _ => BMut l c') Hv eq_refl) in L1; exact L1.
  - intros q b b' _ IH o va d t H.
    pose proof (IH _ _ _ _ _ _ H (EntrySingle _ _)) as L1; simpl in L1; rewrite vp_eqb_refl in L1; exact L1.
  - intros b0 b0' b1 b1' _ IH0 _ IH1 o va d t H.
    pose proof (IH0 _ _ _ _ _ _ H (EntryDouble0 _ _)) as L1; simpl in L1.
    pose proof (state_write_applies _ _ _ (VBorrow t (DoubleBorrow b0' b1)) H) as H'.
    pose proof (IH1 _ _ _ _ _ _ H' (EntryDouble1 _ _)) as L2; simpl in L2; rewrite state_write_write in L2.
    exact (rt_trans _ _ _ _ _ L1 L2).
Qed.

Lemma write_top o va x y : state_get_va va o = Some x -> vc symbolizes x y -> le_sharp o (state_set_fun va y o).
Proof.
  intros Hg H; pose proof (vc_le _ _ H o va [] (ex_intro _ x (conj Hg (DPNil _)))) as L1.
  rewrite (state_write_root _ _ _ _ _ Hg) in L1; exact L1.
Qed.

Lemma le_anons fr ab pre an an' : Forall2 (vc symbolizes) an an' -> le_sharp {| frames := fr; anons := pre ++ an; abs := ab |} {| frames := fr; anons := pre ++ an'; abs := ab |}.
Proof.
  intro H; revert pre; induction H as [| x x' an an' Hx _ IH]; intro pre; [apply rt_refl |].
  eapply rt_trans; [apply (write_top _ (Anon (length pre)) x x'); [apply nth_error_length | exact Hx] |].
  cbn [state_set_fun anons frames abs]; rewrite list_set_app.
  replace (pre ++ x' :: an) with ((pre ++ [x']) ++ an) by (rewrite <- app_assoc; reflexivity).
  replace (pre ++ x' :: an') with ((pre ++ [x']) ++ an') by (rewrite <- app_assoc; reflexivity).
  apply IH.
Qed.

Lemma le_elems fr an hd tl pre A A' :
  Forall2 (vc symbolizes) A A' -> le_sharp {| frames := fr; anons := an; abs := hd ++ (pre ++ A) :: tl |} {| frames := fr; anons := an; abs := hd ++ (pre ++ A') :: tl |}.
Proof.
  intro H; revert pre; induction H as [| x x' A A' Hx _ IH]; intro pre; [apply rt_refl |].
  eapply rt_trans; [apply (write_top _ (InAbs (length hd) (length pre)) x x'); [| exact Hx] |].
  - unfold state_get_va, get_abs; simpl; rewrite nth_error_length; apply nth_error_length.
  - cbn [state_set_fun anons frames abs]; rewrite nth_error_length, list_set_app, list_set_app.
    replace (pre ++ x' :: A) with ((pre ++ [x']) ++ A) by (rewrite <- app_assoc; reflexivity).
    replace (pre ++ x' :: A') with ((pre ++ [x']) ++ A') by (rewrite <- app_assoc; reflexivity).
    apply IH.
Qed.

Lemma le_abs fr an pre ab ab' :
  Forall2 (Forall2 (vc symbolizes)) ab ab' -> le_sharp {| frames := fr; anons := an; abs := pre ++ ab |} {| frames := fr; anons := an; abs := pre ++ ab' |}.
Proof.
  intro H; revert pre; induction H as [| A A' ab ab' HA _ IH]; intro pre; [apply rt_refl |].
  eapply rt_trans; [exact (le_elems fr an pre ab [] A A' HA) |]; cbn [app].
  replace (pre ++ A' :: ab) with ((pre ++ [A']) ++ ab) by (rewrite <- app_assoc; reflexivity).
  replace (pre ++ A' :: ab') with ((pre ++ [A']) ++ ab') by (rewrite <- app_assoc; reflexivity).
  apply IH.
Qed.

Lemma le_frames an ab pre fr fr' :
  Forall2 (fc symbolizes) fr fr' -> le_sharp {| frames := pre ++ fr; anons := an; abs := ab |} {| frames := pre ++ fr'; anons := an; abs := ab |}.
Proof.
  intro H; revert pre; induction H as [| f f' fr fr' (Hl & Hi & Hr) _ IH]; intro pre; [apply rt_refl |].
  set (o0 := {| frames := pre ++ f :: fr; anons := an; abs := ab |}).
  assert (E : forall g, nth_error (pre ++ g :: fr) (length pre) = Some g) by (intro g; apply nth_error_length).
  eapply rt_trans; [apply (write_top o0 (Inframes (length pre) LocVar) (locv f) (locv f')); [unfold o0; simpl; rewrite E; reflexivity | exact Hl] |].
  unfold o0; cbn [state_set_fun frames anons abs]; rewrite E, list_set_app.
  eapply rt_trans; [apply (write_top _ (Inframes (length pre) InVar) (inv f) (inv f')); [simpl; rewrite E; reflexivity | exact Hi] |].
  cbn [state_set_fun frames anons abs]; rewrite E, list_set_app.
  eapply rt_trans; [apply (write_top _ (Inframes (length pre) RetVar) (retv f) (retv f')); [simpl; rewrite E; reflexivity | exact Hr] |].
  cbn [state_set_fun frames anons abs]; rewrite E, list_set_app; simpl.
  replace (pre ++ {| locv := locv f'; inv := inv f'; retv := retv f' |} :: fr) with ((pre ++ [f']) ++ fr)
    by (destruct f'; rewrite <- app_assoc; reflexivity).
  replace (pre ++ f' :: fr') with ((pre ++ [f']) ++ fr') by (rewrite <- app_assoc; reflexivity).
  apply IH.
Qed.

Lemma sc_le s m : sc symbolizes s m -> le_sharp s m.
Proof.
  intros (Hf & Ha & Hb); destruct s as [fr an ab], m as [fr' an' ab']; simpl in *.
  eapply rt_trans; [exact (le_frames an ab [] fr fr' Hf) |].
  eapply rt_trans; [exact (le_anons fr' ab [] an an' Ha) |].
  exact (le_abs fr' an' [] ab ab' Hb).
Qed.

Lemma sc_refl L s : sc L s s.
Proof.
  repeat split; apply Forall2_same; [intro f; repeat split; apply VcRefl | apply VcRefl | intro A; apply Forall2_same, VcRefl].
Qed.

Lemma symbolize_answers fp v ov os :
  fp_applies fp ov v -> state_updates fp ov (VSymbolic (ty_of v)) os ->
  val_has_no_locs v -> no_bottoms v -> no_ignored v -> (forall ta tb, ty_of v <> TPair ta tb) ->
  answers ov os.
Proof.
  intros Hf Hu Hn Hb Hi Hp out Hr.
  assert (H : sc symbolizes ov os).
  { destruct fp as [va d]; destruct Hu as (y & y' & Hg & Hvu & Hs); simpl in *; rewrite (state_set_va_fun _ _ _ _ Hs).
    destruct Hf as (y0 & Hg0 & Hd); simpl in *; rewrite Hg in Hg0; injection Hg0 as <-.
    rewrite <- (state_set_fun_self _ _ _ Hg) at 1.
    apply sc_set; [apply sc_refl | rewrite Hg; discriminate |].
    exact (vc_write _ _ _ _ _ _ Hd (conj eq_refl (conj Hn (conj Hb (conj Hi Hp)))) Hvu). }
  destruct (sc_runs _ symbolizes_quiet _ _ _ H Hr) as (s' & Rs & H'); exists s'; split; [exact Rs | exact (sc_le _ _ H')].
Qed.
