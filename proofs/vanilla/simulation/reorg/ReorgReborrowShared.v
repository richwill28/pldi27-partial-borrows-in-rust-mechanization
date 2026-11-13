(*! [LeReborrowSharedBorrow] answers every reorganisation run.  The right
    side is a state [p] with the new abstraction [rsA l0 l1 T u] as its last
    one; the left is [p] with its shared borrows of label [l1] collapsed
    onto [l0] ([cs]).  The loan [l0] keeps a content whose [strip_outer_loans] is [u]
    (ReorgFrozenLoan.v).  Once the loan [l1] ends, the abstraction holds the
    borrow [shr_ref l0 T] alone ([sf_rel]); when it ends, that borrow is
    padding. *)

From Stdlib Require Import List Arith Lia Relations.Relation_Operators Permutation.
Require Import Mechanization.semantics.vanilla.combined.PlusSemantics.
Require Import Mechanization.semantics.vanilla.combined.data.State Mechanization.semantics.vanilla.combined.PlusSemantics.
Require Import Mechanization.semantics.vanilla.symbolic.data.Values.
Require Import Mechanization.syntax.vanilla.Syntax Mechanization.semantics.common.operations.CommonOperations Mechanization.semantics.vanilla.common.operations.VanillaOperations.
Require Import Mechanization.semantics.vanilla.common.operations.VanillaOperations.
Require Import Mechanization.semantics.common.data.Base Mechanization.proofs.common.lib Mechanization.proofs.common.operations.CommonOperations.
Require Import Mechanization.proofs.vanilla.spec.StateWF.
Require Import Mechanization.proofs.vanilla.combined.PlusSemantics.
Require Import Mechanization.proofs.vanilla.common.operations.VanillaOperations.
Require Import Mechanization.proofs.vanilla.symbolic.operations.ValueOperations.
Require Import Mechanization.proofs.vanilla.invariants.StateWFPreservation.
Require Import Mechanization.proofs.vanilla.invariants.Endpoints.
Require Import Mechanization.proofs.vanilla.invariants.VanillaWF.
Require Import Mechanization.proofs.vanilla.simulation.reorg.ReorgReorder.
Require Import Mechanization.proofs.vanilla.simulation.reorg.ReorgMove.
Require Import Mechanization.proofs.vanilla.simulation.reorg.ReorgCollapse.
Require Import Mechanization.proofs.vanilla.simulation.reorg.ReorgReborrowMut.
Require Import Mechanization.proofs.vanilla.simulation.reorg.ReorgFrozenLoan.
Import ListNotations.

Definition add_abs (a : region_abs) (o : state) : state := {| frames := frames o; anons := anons o; abs := abs o ++ [a] |}.

(** * A last abstraction the step leaves alone *)

Section AddAbs.

Variables (A : region_abs) (p : state).

Definition in_last (va : val_addr) : Prop := exists i, va = InAbs (length (abs p)) i.

Lemma aa_get_not va : ~ in_last va -> state_get_va va (add_abs A p) = state_get_va va p.
Proof.
  intro Hn; destruct va as [n x | n | r i]; try reflexivity; cbn [state_get_va]; unfold get_abs, add_abs; cbn [abs].
  destruct (Nat.lt_ge_cases r (length (abs p))) as [H | H]; [rewrite nth_error_app1 by exact H; reflexivity |].
  assert (r <> length (abs p)) by (intro E; apply Hn; exists i; rewrite E; reflexivity).
  rewrite (proj2 (nth_error_None (abs p) r)) by lia.
  rewrite (proj2 (nth_error_None (abs p ++ [A]) r)) by (rewrite length_app; simpl; lia); reflexivity.
Qed.

Lemma aa_get_last i : state_get_va (InAbs (length (abs p)) i) (add_abs A p) = nth_error A i.
Proof. cbn [state_get_va]; unfold get_abs, add_abs; cbn [abs]; rewrite nth_error_app2, Nat.sub_diag by lia; reflexivity. Qed.

Lemma aa_valid va x : state_get_va va p = Some x -> ~ in_last va.
Proof. intros Hg (i & ->); cbn [state_get_va] in Hg; unfold get_abs in Hg; rewrite (proj2 (nth_error_None (abs p) _)) in Hg by lia; discriminate. Qed.

Lemma aa_set va w : state_get_va va p <> None -> state_set_fun va w (add_abs A p) = add_abs A (state_set_fun va w p).
Proof.
  intro Hv; destruct va as [n x | n | r i]; unfold state_set_fun; cbn [add_abs frames anons abs].
  - destruct (nth_error (frames p) n); reflexivity.
  - reflexivity.
  - cbn [state_get_va] in Hv; unfold get_abs in Hv; destruct (nth_error (abs p) r) as [a |] eqn:E; [| exfalso; exact (Hv eq_refl)].
    assert (Hr : r < length (abs p)) by (apply nth_error_Some; rewrite E; discriminate).
    rewrite nth_error_app1, E, list_set_app_l by exact Hr; reflexivity.
Qed.

Lemma aa_fp_inv fp x : fp_applies fp (add_abs A p) x ->
  (exists i e, fst fp = InAbs (length (abs p)) i /\ nth_error A i = Some e /\ dp_applies (snd fp) e x) \/
  (~ in_last (fst fp) /\ fp_applies fp p x).
Proof.
  intros (y & Hg & Hd); destruct fp as [va d]; cbn [fst snd] in *; destruct va as [n x' | n | r i].
  1, 2: right; split; [intros (i & E); discriminate E | exists y; split; [exact Hg | exact Hd]].
  destruct (Nat.eq_dec r (length (abs p))) as [-> | Hne].
  - left; exists i, y; split; [reflexivity | split; [rewrite <- aa_get_last; exact Hg | exact Hd]].
  - assert (Hn : ~ in_last (InAbs r i)) by (intros (i' & E); injection E as E _; exact (Hne E)).
    right; split; [exact Hn | exists y; split; [cbn [fst]; rewrite <- (aa_get_not _ Hn); exact Hg | exact Hd]].
Qed.

Lemma aa_fp fp x : fp_applies fp p x -> fp_applies fp (add_abs A p) x.
Proof. intros (y & Hg & Hd); exists y; split; [rewrite aa_get_not; [exact Hg | exact (aa_valid _ _ Hg)] | exact Hd]. Qed.

Lemma aa_updates fp w m' : ~ in_last (fst fp) -> state_updates fp (add_abs A p) w m' ->
  exists p', state_updates fp p w p' /\ m' = add_abs A p'.
Proof.
  intros Hne Hu; apply state_updates_write in Hu as [(x & Hx & Ht) ->].
  destruct (aa_fp_inv _ _ Hx) as [(i & e & E & _) | [_ Hx']]; [exfalso; apply Hne; exists i; exact E |].
  exists (state_write fp p w); split; [apply state_updates_write; split; [exists x; split; assumption | reflexivity] |].
  destruct Hx' as (y & Hg & _); unfold state_write, state_map; rewrite (aa_get_not _ Hne), Hg.
  apply aa_set; rewrite Hg; discriminate.
Qed.

Lemma aa_give_back fp x w m' : ~ in_last (fst fp) -> give_back fp x (add_abs A p) w m' ->
  exists p', give_back fp x p w p' /\ m' = add_abs A p'.
Proof.
  intros Hne Hg; destruct fp as [va d]; destruct va as [n y | n | r i].
  1, 2: inversion Hg as [fp u o w0 o' Hn Hx Hu |]; subst; destruct (aa_updates _ _ _ Hne Hu) as (p' & Hp & ->);
        destruct (aa_fp_inv _ _ Hx) as [(i & e & E & _) | [_ Hx']]; [exfalso; apply Hne; exists i; exact E |];
        exists p'; split; [apply GiveBackInPlace; assumption | reflexivity].
  assert (E : d = []) by (inversion Hg as [fp u o w0 o' Hn _ Hu |]; subst; [exfalso; apply Hn; exists r, i; reflexivity | reflexivity]); subst d.
  destruct (give_back_abs_inv _ _ _ _ _ _ Hg) as (A0 & HA & He & -> & Hnl); cbn [add_abs abs] in HA.
  assert (Hr : r < length (abs p)).
  { assert (H : r < length (abs p ++ [A])) by (apply nth_error_Some; rewrite HA; discriminate).
    rewrite length_app in H; simpl in H; destruct (Nat.eq_dec r (length (abs p))) as [-> | ]; [exfalso; apply Hne; exists i; reflexivity | lia]. }
  rewrite nth_error_app1 in HA by exact Hr.
  exists (gb_st r i A0 p); split; [exact (give_back_at p r i A0 x w HA He Hnl) |].
  unfold gb_st, add_abs; cbn [frames anons abs]; rewrite list_set_app_l by exact Hr; reflexivity.
Qed.

Lemma aa_shr_bor l : state_contains_shr_bor l p -> state_contains_shr_bor l (add_abs A p).
Proof. intro H; inversion H as [? ? fp v Hf Hs]; subst; exact (SCSB _ _ _ _ (aa_fp _ _ Hf) Hs). Qed.

Lemma aa_shr_loan_inv l : state_contains_shr_loan l (add_abs A p) ->
  state_contains_shr_loan l p \/ exists i e d w, nth_error A i = Some e /\ dp_applies d e (VShrLoan l w).
Proof.
  intro H; inversion H as [? ? fp v Hf Hs]; subst; inversion Hs; subst.
  destruct (aa_fp_inv _ _ Hf) as [(i & e & _ & Hi & Hd) | [_ Hf']]; [right; exists i, e, (snd fp), v0; split; assumption |].
  left; exact (SCSL _ _ _ _ Hf' (IsShrLoan_ _ _)).
Qed.

Lemma aa_eps : Permutation (state_eps (add_abs A p)) (state_eps p ++ flat_map val_eps A).
Proof.
  destruct p as [fr an ab]; unfold add_abs; cbn [frames anons abs]; rewrite !state_eps_parts, concat_app, flat_map_app; cbn [concat].
  rewrite app_nil_r; perm_solve.
Qed.

End AddAbs.

Lemma sall_add_abs P A p : sall P p -> (forall e, In e A -> P e) -> sall P (add_abs A p).
Proof.
  intros Hp HA w Hw; unfold state_vals, add_abs in Hw; cbn [frames anons abs] in Hw; rewrite concat_app in Hw.
  apply in_app_or in Hw as [Hw | Hw]; [apply Hp; apply in_or_app; left; exact Hw |].
  apply in_app_or in Hw as [Hw | Hw]; [apply Hp; apply in_or_app; right; apply in_or_app; left; exact Hw |].
  apply in_app_or in Hw as [Hw | Hw]; [apply Hp; apply in_or_app; right; apply in_or_app; right; exact Hw |].
  cbn [concat] in Hw; rewrite app_nil_r in Hw; exact (HA _ Hw).
Qed.

(** * Facts about the abstraction *)

Lemma shr_ref_dp l t d x : dp_applies d (shr_ref l t) x -> d = [] /\ x = shr_ref l t.
Proof. intro H; inversion H; subst; split; reflexivity. Qed.

Lemma noeps_loan u d e : val_eps u = [] -> ~ (exists w, dp_applies d u w /\ ep_at e w).
Proof. intros E (w & Hd & Ha); pose proof (eps_of_dp _ _ _ _ Hd (ep_at_here _ _ Ha)) as Hi; rewrite E in Hi; exact Hi. Qed.

Lemma loan_of_eps l T o : In (ELoan TShr l T) (state_eps o) -> exists fp y, fp_applies fp o (VShrLoan l y) /\ ty_of y = T.
Proof.
  intro H; destruct (state_eps_at _ _ H) as (fp & sv & Hf & Ha).
  destruct sv as [| t | x y | x t | t x | t | l' t | l' y | l' x | l' t | t]; cbn in Ha; try discriminate Ha; try contradiction.
  injection Ha as E1 E2; subst; exists fp, y; split; [exact Hf | reflexivity].
Qed.

Lemma eps_keep_loan m m' l T t : env_reorg m m' -> In (ELoan TShr l T) (state_eps m) -> In (EBorrow TShr l t) (state_eps m) ->
  In (ELoan TShr l T) (state_eps m').
Proof.
  intros H Hl He; destruct (reorg_eps_cases _ _ H) as (D & HP & HD).
  apply (Permutation_in _ (Permutation_sym HP)) in Hl; apply in_app_or in Hl as [Hl | Hl]; [exact Hl |].
  exfalso; destruct HD as [-> | [(l' & t' & -> & Hn) | [(l' & t' & ->) | (l' & t' & ->)]]]; simpl in Hl; try (intuition discriminate).
  destruct Hl as [E | []]; injection E as E1 E2; subst; exact (Hn _ He).
Qed.

(** * After the loan [l1] ends *)

Definition sf_rel (s m : state) : Prop :=
  exists l0 T, m = add_abs [shr_ref l0 T] s /\ state_wf m /\ In (ELoan TShr l0 T) (state_eps s).

Lemma sf_le s m : sf_rel s m -> le_sharp s m.
Proof.
  intros (l0 & T & -> & Hw & Hin); destruct (loan_of_eps _ _ _ Hin) as (fp & y & Hf & <-).
  eapply rt_trans; [apply rt_step; exact (LeFreshSharedBorrow s l0 y _ (ex_intro _ fp Hf) eq_refl) |].
  eapply rt_trans; [apply rt_step; apply (LeToAbs (frames s) _ (anons s) (abs s) [[shr_ref l0 (ty_of y)]]); apply SymbolicSemantics.ToAbsSharedBorrow |].
  apply rt_step; apply LePermAbs; cbn [app]; apply Permutation_cons_append.
Qed.

Lemma sf_lift s s' l0 T m' :
  state_wf (add_abs [shr_ref l0 T] s) -> In (ELoan TShr l0 T) (state_eps s) ->
  env_reorg (add_abs [shr_ref l0 T] s) m' -> env_reorg s s' -> m' = add_abs [shr_ref l0 T] s' ->
  exists s'', runs s s'' /\ ((exists m'', sf_rel s'' m'' /\ padded_star m'' m') \/ answers s'' m').
Proof.
  intros Hw Hin Hm Hs ->; exists s'; split; [apply rt_step; exact Hs |].
  left; exists (add_abs [shr_ref l0 T] s'); split; [| apply rt_refl].
  exists l0, T; split; [reflexivity | split; [exact (env_reorg_state_wf _ _ Hm Hw) |]].
  assert (H1 : In (ELoan TShr l0 T) (state_eps (add_abs [shr_ref l0 T] s))) by (apply (Permutation_in _ (Permutation_sym (aa_eps _ _))); apply in_or_app; left; exact Hin).
  assert (H2 : In (EBorrow TShr l0 T) (state_eps (add_abs [shr_ref l0 T] s))) by (apply (Permutation_in _ (Permutation_sym (aa_eps _ _))); apply in_or_app; right; left; reflexivity).
  pose proof (Permutation_in _ (aa_eps _ _) (eps_keep_loan _ _ _ _ _ Hm H1 H2)) as H3.
  apply in_app_or in H3 as [H3 | [E | []]]; [exact H3 | discriminate E].
Qed.

Lemma sf_step s m m' : sf_rel s m -> env_reorg m m' ->
  exists s', runs s s' /\ ((exists m'', sf_rel s' m'' /\ padded_star m'' m') \/ answers s' m').
Proof.
  intros (l0 & T & -> & Hw & Hin) Hm.
  pose proof Hm as Hm0; remember (add_abs [shr_ref l0 T] s) as m eqn:Em.
  destruct Hm as [l w pi o o' Hnb Hg | o o' fp l t Hnbv Hna Hb Hl Hu
                 | o o1 o2 fp owner l w t' Hnbv Hna Hb Hnl Hu Hg Hty
                 | x res hd tl an fr He].
  (* ReorgEndShrLoan *)
  - subst o; destruct (aa_fp_inv _ _ _ _ (give_back_applies _ _ _ _ _ Hg)) as [(i & e & _ & Hi & Hd) | [Hne Hf']].
    + destruct i as [| [| i]]; cbn in Hi; try discriminate Hi; injection Hi as <-.
      destruct (shr_ref_dp _ _ _ _ Hd) as [_ E]; discriminate E.
    + destruct (aa_give_back _ _ _ _ _ _ Hne Hg) as (s' & Hg' & ->).
      exact (sf_lift s s' l0 T _ Hw Hin Hm0 (ReorgEndShrLoan l w pi s s' (fun Hc => Hnb (aa_shr_bor _ _ _ Hc)) Hg') eq_refl).
  (* ReorgEndShrBor *)
  - subst o; destruct (aa_fp_inv _ _ _ _ Hb) as [(i & e & Ei & _) | [Hne Hb']]; [exfalso; apply Hna; exists (length (abs s)), i; exact Ei |].
    destruct (aa_updates _ _ _ _ _ Hne Hu) as (s' & Hu' & ->).
    destruct (aa_shr_loan_inv _ _ _ Hl) as [Hl' | (i & e & d & w & Hi & Hd)].
    + exact (sf_lift s s' l0 T _ Hw Hin Hm0 (ReorgEndShrBor _ _ fp l t Hnbv Hna Hb' Hl' Hu') eq_refl).
    + destruct i as [| [| i]]; cbn in Hi; try discriminate Hi; injection Hi as <-.
      destruct (shr_ref_dp _ _ _ _ Hd) as [_ E]; discriminate E.
  (* ReorgEndMutBor *)
  - subst o; destruct (aa_fp_inv _ _ _ _ Hb) as [(i & e & Ei & _) | [Hne Hb']]; [exfalso; apply Hna; exists (length (abs s)), i; exact Ei |].
    destruct (aa_updates _ _ _ _ _ Hne Hu) as (s1 & Hu' & ->).
    destruct (aa_fp_inv _ _ _ _ (give_back_applies _ _ _ _ _ Hg)) as [(i & e & _ & Hi & Hdo) | [Hneo Ho']].
    + destruct i as [| [| i]]; cbn in Hi; try discriminate Hi; injection Hi as <-.
      destruct (shr_ref_dp _ _ _ _ Hdo) as [_ E]; discriminate E.
    + destruct (aa_give_back _ _ _ _ _ _ Hneo Hg) as (s2 & Hg' & ->).
      exact (sf_lift s s2 l0 T _ Hw Hin Hm0 (ReorgEndMutBor _ _ _ fp owner l w t' Hnbv Hna Hb' Hnl Hu' Hg' Hty) eq_refl).
  (* ReorgEndAbstraction *)
  - destruct s as [sf sa sb]; unfold add_abs in Em; cbn [frames anons abs] in Em; injection Em as E1 E2 E3; subst fr an.
    destruct (app_last_cases _ _ _ _ _ E3) as [(<- & -> & ->) | (tl' & -> & ->)].
    + inversion He as [| ? e' ? res' Hee Hres]; subst; inversion Hres; subst.
      inversion Hee; subst.
      exists {| frames := sf; anons := sa; abs := hd |}; split; [apply rt_refl | right].
      apply padded_star_answers, rt_step.
      exists {| frames := sf; anons := sa ++ [shr_ref l0 T]; abs := hd |}; split.
      * exists [shr_ref l0 T]; split.
        -- split; [reflexivity | split; [constructor; [right; exists l0, T; reflexivity | constructor] | split; [reflexivity |]]].
           exists []; split; [constructor | cbn; rewrite app_nil_r; reflexivity].
        -- intros l t [E | []]; unfold shr_ref in E; injection E as <- <-.
           change {| frames := sf; anons := sa ++ [shr_ref l0 T]; abs := hd |} with (add_last (shr_ref l0 T) {| frames := sf; anons := sa; abs := hd |}).
           apply (Permutation_in _ (Permutation_sym (al_eps _ _))); apply in_or_app; left; exact Hin.
      * cbn [app]; rewrite app_nil_r; apply reorder_anons; apply Permutation_sym, Permutation_cons_append.
    + assert (Hw' : state_wf (add_abs [shr_ref l0 T] {| frames := sf; anons := sa; abs := hd ++ [x] ++ tl' |}))
        by (unfold add_abs; cbn [frames anons abs]; rewrite <- !app_assoc; exact Hw).
      assert (Hm' : env_reorg (add_abs [shr_ref l0 T] {| frames := sf; anons := sa; abs := hd ++ [x] ++ tl' |}) {| frames := sf; abs := hd ++ tl' ++ [[shr_ref l0 T]]; anons := res ++ sa |})
        by (unfold add_abs; cbn [frames anons abs]; rewrite <- !app_assoc; exact Hm0).
      clear Hw Hm0; rename Hw' into Hw, Hm' into Hm0.
      exact (sf_lift {| frames := sf; anons := sa; abs := hd ++ [x] ++ tl' |} {| frames := sf; anons := res ++ sa; abs := hd ++ tl' |} l0 T _ Hw Hin Hm0
               (ReorgEndAbstraction _ _ _ _ _ _ He) ltac:(unfold add_abs; cbn [frames anons abs]; rewrite <- app_assoc; reflexivity)).
Qed.

Lemma sf_answers s m : sf_rel s m -> answers s m.
Proof. exact (rule_answers sf_rel sf_le sf_step s m). Qed.

(** * The loan [l0] *)

Lemma shr_loan_path_unique o fp1 fp2 l y1 y2 : own (state_eps o) -> fp_applies fp1 o (VShrLoan l y1) -> fp_applies fp2 o (VShrLoan l y2) -> fp1 = fp2.
Proof.
  intros Ho.
  assert (Two : forall fp y, fp_applies fp o (VShrLoan l y) ->
                  ((exists t, In (ELoan TShr l t) (val_eps y)) \/ exists fp' y', fp_disjoint fp' fp /\ fp_applies fp' o (VShrLoan l y')) -> False).
  { intros fp y Hf Hc.
    set (o1 := state_write fp o (VSymbolic (ty_of (VShrLoan l y)))).
    assert (Hu : state_updates fp o (VSymbolic (ty_of (VShrLoan l y))) o1)
      by (apply state_updates_write; split; [exists (VShrLoan l y); split; [exact Hf | reflexivity] | reflexivity]).
    assert (Hn : NoDup (loan_labs (state_eps o1 ++ val_eps (VShrLoan l y)))).
    { unfold loan_labs; refine (Permutation_NoDup (Permutation_sym (Permutation_flat_map _ (state_updates_eps_at _ _ _ _ _ Hu Hf))) _).
      cbn [val_eps]; rewrite app_nil_r; exact (own_loans _ Ho). }
    unfold loan_labs in Hn; rewrite flat_map_app in Hn; cbn [val_eps flat_map app] in Hn.
    destruct Hc as [(t & Hi) | (fp' & y' & Hd & Hf')].
    - apply NoDup_app_remove_l, NoDup_cons_iff in Hn as [Hn _]; apply Hn, in_flat_map; exists (ELoan TShr l t); split; [exact Hi | left; reflexivity].
    - pose proof (at_state_eps _ _ _ (ELoan TShr l (ty_of y')) (state_updates_disjoint _ _ _ _ _ _ Hd Hu Hf') eq_refl) as Hi.
      refine (NoDup_app_disjoint _ _ Hn l _ (or_introl eq_refl)); apply in_flat_map; exists (ELoan TShr l (ty_of y')); split; [exact Hi | left; reflexivity]. }
  intros H1 H2; destruct fp1 as [va1 d1], fp2 as [va2 d2].
  destruct (val_addr_eq_dec va1 va2) as [<- | Hva].
  - destruct (dp_cases d1 d2) as [([| s0 s] & ->) | [(seg & s & ->) | Hdd]].
    + rewrite app_nil_r; reflexivity.
    + exfalso; pose proof (fp_applies_below _ _ _ _ _ _ H1 H2) as Hb; inversion Hb as [| | | | | ? ? ? ? Hb' |]; subst.
      exact (Two _ _ H1 (or_introl (ex_intro (fun t => In (ELoan TShr l t) _) _ (eps_of_dp _ _ _ _ Hb' (ep_at_here _ (VShrLoan l y2) eq_refl))))).
    + exfalso; pose proof (fp_applies_below _ _ _ _ _ _ H2 H1) as Hb; inversion Hb as [| | | | | ? ? ? ? Hb' |]; subst.
      exact (Two _ _ H2 (or_introl (ex_intro (fun t => In (ELoan TShr l t) _) _ (eps_of_dp _ _ _ _ Hb' (ep_at_here _ (VShrLoan l y1) eq_refl))))).
    + exfalso; exact (Two _ _ H1 (or_intror (ex_intro _ (va1, d2) (ex_intro _ y2 (conj (fp_disjoint_app va1 [] d2 d1 (dp_disjoint_sym _ _ Hdd)) H2))))).
  - exfalso; refine (Two _ _ H1 (or_intror (ex_intro _ (va2, d2) (ex_intro _ y2 (conj _ H2))))).
    intros [[E _] | [E _]]; cbn in E; congruence.
Qed.

Lemma shr_loan_unique o fp1 fp2 l y1 y2 : own (state_eps o) -> fp_applies fp1 o (VShrLoan l y1) -> fp_applies fp2 o (VShrLoan l y2) -> y1 = y2.
Proof.
  intros Ho H1 H2; rewrite (shr_loan_path_unique _ _ _ _ _ _ Ho H1 H2) in H1.
  pose proof (fp_applies_det _ _ _ _ H1 H2) as E; injection E as E; exact E.
Qed.

Lemma frz_of v : no_bottoms v -> no_mut_loans v -> no_borrows v -> frz (strip_outer_loans v) v.
Proof.
  intros Hb Hm Hn; split; [| split; [apply no_mut_loans_nob; exact Hm | split; [exact Hn | reflexivity]]].
  intros d sv Hd (t & ->); apply Hb; exists d, t; exact Hd.
Qed.

Lemma frz_props u y : frz u y -> no_bottoms y /\ no_mut_loans y /\ no_borrows y.
Proof.
  intros (Hb & Hm & Hn & _); split; [| split; [apply no_mut_loans_nob; exact Hm | exact Hn]].
  intros (d & t & Hd); exact (Hb _ _ Hd (ex_intro _ t eq_refl)).
Qed.

Lemma no_borrows_no_bor y k l t : no_borrows y -> ~ In (EBorrow k l t) (val_eps y).
Proof.
  intros [Hm Hs] Hi; destruct (eps_at _ _ Hi) as (d & sv & Hd & Ha).
  destruct sv; cbn in Ha; try discriminate Ha; try contradiction; injection Ha as -> -> ?;
    [apply Hm | apply Hs]; do 3 eexists; exact Hd.
Qed.

(** * Before the loan [l1] ends *)

Definition rsA (l0 l1 : loc) (T : ty) (u : val) : region_abs := [shr_ref l0 T; VShrLoan l1 u].

Lemma rsA_eps l0 l1 T u : val_eps u = [] -> flat_map val_eps (rsA l0 l1 T u) = [EBorrow TShr l0 T; ELoan TShr l1 (ty_of u)].
Proof. intro E; cbn; rewrite E; reflexivity. Qed.

Definition rs_rel (s m : state) : Prop :=
  exists p l0 l1 T u, m = add_abs (rsA l0 l1 T u) p /\ s = cs TShr l1 l0 p /\ state_wf m /\
    In (ELoan TShr l0 T) (state_eps p) /\ sall (fl l0 u) m /\ val_eps u = [] /\
    forall t, In (EBorrow TShr l1 t) (state_eps p) -> t = T.

Record rs_facts (l1 : loc) (es : list endpoint) : Prop := {
  sr_loan : forall k t, ~ In (ELoan k l1 t) es;
  sr_mut : forall t, ~ In (EBorrow TMut l1 t) es;
}.

Lemma rs_facts_wf l0 l1 T u p : state_wf (add_abs (rsA l0 l1 T u) p) -> val_eps u = [] -> rs_facts l1 (state_eps p).
Proof.
  intros Hw Hu; pose proof (own_perm _ _ (aa_eps _ _) (own_of_wf _ Hw)) as [Hl Hk _]; rewrite (rsA_eps _ _ _ _ Hu) in Hl, Hk.
  unfold loan_labs in Hl; rewrite flat_map_app in Hl; simpl in Hl; constructor.
  - intros k t Hi; apply (NoDup_remove_2 _ [] _ Hl); rewrite app_nil_r; apply in_flat_map; exists (ELoan k l1 t); split; [exact Hi | left; reflexivity].
  - intros t Hi; assert (E := Hk _ (ELoan TShr l1 (ty_of u)) ltac:(apply in_or_app; left; exact Hi) ltac:(apply in_or_app; right; right; left; reflexivity) eq_refl).
    discriminate E.
Qed.

Lemma collapse_back l0 l1 T : l0 <> l1 ->
  forall k p, cnt (EBorrow TShr l1 T) (state_eps p) = k -> (forall t, In (EBorrow TShr l1 t) (state_eps p) -> t = T) ->
  exists fps, replace_values_at fps (repeat (VShrBor l0 T) k) (repeat (VShrBor l1 T) k) (cs TShr l1 l0 p) p.
Proof.
  intros Hne k; induction k as [| k IH]; intros p Hk HT.
  - exists []; rewrite (cs_id _ _ _ p); [constructor |].
    intros t Hi; rewrite (HT _ Hi) in Hi; apply (count_occ_In ep_eq_dec) in Hi; unfold cnt in Hk; lia.
  - assert (Hi : In (EBorrow TShr l1 T) (state_eps p)) by (apply (count_occ_In ep_eq_dec); unfold cnt in Hk; lia).
    destruct (state_eps_at _ _ Hi) as (fp & sv & Hf & Ha).
    destruct sv as [| t | x y | x t | t x | t | l' t | l' y | l' x | l' t | t]; cbn in Ha; try discriminate Ha; try contradiction.
    injection Ha as E1 E2; subst l' t.
    set (p0 := state_write fp p (VShrBor l0 T)).
    assert (H0u : state_updates fp p (VShrBor l0 T) p0)
      by (apply state_updates_write; split; [exists (VShrBor l1 T); split; [exact Hf | reflexivity] | reflexivity]).
    pose proof (state_updates_eps_at _ _ _ _ _ H0u Hf) as HP; cbn [val_eps] in HP.
    assert (Hk0 : cnt (EBorrow TShr l1 T) (state_eps p0) = k).
    { pose proof (proj1 (perm_cnt _ _) HP (EBorrow TShr l1 T)) as C.
      rewrite !cnt_app in C; unfold cnt in C, Hk |- *.
      rewrite count_occ_cons_eq, count_occ_cons_neq in C by first [reflexivity | congruence]; cbn in C; lia. }
    assert (HT0 : forall t, In (EBorrow TShr l1 t) (state_eps p0) -> t = T).
    { intros t Ht; pose proof (Permutation_in _ HP (in_or_app _ _ _ (or_introl Ht))) as Ht'.
      apply in_app_or in Ht' as [Ht' | [E | []]]; [exact (HT _ Ht') |].
      injection E as E _; congruence. }
    assert (Hb0 : fp_applies fp p0 (VShrBor l0 T)) by exact (state_write_applies _ _ _ _ Hf).
    assert (Hup : state_updates fp p0 (VShrBor l1 T) p).
    { apply state_updates_write; split; [exists (VShrBor l0 T); split; [exact Hb0 | reflexivity] |].
      unfold p0; rewrite state_write_write, (state_write_self _ _ _ Hf); reflexivity. }
    assert (Ecs : cs TShr l1 l0 p0 = cs TShr l1 l0 p).
    { pose proof (cs_updates TShr l1 l0 _ _ _ _ H0u) as Hc; cbn [cv] in Hc; rewrite clk_other in Hc by exact Hne.
      pose proof (cs_fp TShr l1 l0 _ _ _ Hf) as Hc'; cbn [cv] in Hc'; rewrite clk_same in Hc'.
      apply state_updates_write in Hc as [_ ->]; exact (state_write_self _ _ _ Hc'). }
    destruct (IH p0 Hk0 HT0) as (fps & Hr); rewrite Ecs in Hr.
    exists (fp :: fps); exact (ReplaceValsAtCons _ _ _ _ _ _ _ _ _ Hr Hb0 Hup).
Qed.

Lemma rs_le s m : rs_rel s m -> le_sharp s m.
Proof.
  intros (p & l0 & l1 & T & u & -> & -> & Hw & Hin & Hfl & Hu0 & HT); pose proof (rs_facts_wf _ _ _ _ _ Hw Hu0) as F.
  assert (Hne : l0 <> l1) by (intros ->; exact (sr_loan _ _ F TShr _ Hin)).
  destruct (loan_of_eps _ _ _ Hin) as (fp & y & Hf & <-).
  pose proof (fp_applies_fl _ _ _ _ _ (aa_fp _ _ _ _ Hf) Hfl [] y (DPNil _)) as Hz.
  destruct (frz_props _ _ Hz) as (Hb & Hm & Hn); destruct Hz as (_ & _ & _ & <-).
  destruct (collapse_back l0 l1 (ty_of y) Hne _ p eq_refl HT) as (fps & Hrep).
  assert (Hc : state_contains (VShrLoan l0 y) (cs TShr l1 l0 p)).
  { exists fp; pose proof (cs_fp TShr l1 l0 _ _ _ Hf) as H'; cbn [cv] in H'.
    rewrite (cv_id _ _ _ y) in H' by (intros t; exact (no_borrows_no_bor _ _ _ _ Hn)); exact H'. }
  assert (Hfr : ~ state_contains_loc l1 (cs TShr l1 l0 p)).
  { intro Hcl; apply scl_eps in Hcl; rewrite cs_eps, map_map in Hcl; apply in_map_iff in Hcl as (e & El & He).
    destruct e as [k l t | [|] l t]; cbn [cep ep_label] in El.
    - subst l; exact (sr_loan _ _ F k t He).
    - cbn [clk] in El; subst l; exact (sr_mut _ _ F t He).
    - destruct (Nat.eq_dec l l1) as [-> | Hl]; [rewrite clk_same in El; exact (Hne El) | rewrite clk_other in El by exact Hl; exact (Hl El)]. }
  eapply rt_trans; [apply rt_step; exact (LeReborrowSharedBorrow _ l0 l1 y _ p Hfr Hb Hm Hn Hc (ex_intro _ fps Hrep)) |].
  apply rt_step, LePermAbs, Permutation_cons_append.
Qed.

Lemma rs_lift p p' l0 l1 T u m' :
  state_wf (add_abs (rsA l0 l1 T u) p) -> In (ELoan TShr l0 T) (state_eps p) -> sall (fl l0 u) (add_abs (rsA l0 l1 T u) p) ->
  val_eps u = [] -> (forall t, In (EBorrow TShr l1 t) (state_eps p) -> t = T) ->
  env_reorg (add_abs (rsA l0 l1 T u) p) m' -> env_reorg (cs TShr l1 l0 p) (cs TShr l1 l0 p') -> m' = add_abs (rsA l0 l1 T u) p' ->
  exists s', runs (cs TShr l1 l0 p) s' /\ ((exists m'', rs_rel s' m'' /\ padded_star m'' m') \/ answers s' m').
Proof.
  intros Hw Hin Hfl Hu0 HT Hm Hs ->; pose proof (rs_facts_wf _ _ _ _ _ Hw Hu0) as F.
  exists (cs TShr l1 l0 p'); split; [apply rt_step; exact Hs |].
  left; exists (add_abs (rsA l0 l1 T u) p'); split; [| apply rt_refl].
  exists p', l0, l1, T, u; split; [reflexivity | split; [reflexivity | split; [exact (env_reorg_state_wf _ _ Hm Hw) |]]].
  destruct (reorg_eps_cases _ _ Hm) as (D & HP & _).
  assert (Hsub : forall e, In e (state_eps p') -> In e (state_eps p) \/ In e (flat_map val_eps (rsA l0 l1 T u))).
  { intros e He; pose proof (Permutation_in _ (Permutation_sym (aa_eps (rsA l0 l1 T u) p')) (in_or_app _ _ _ (or_introl He))) as H1.
    exact (in_app_or _ _ _ (Permutation_in _ (aa_eps _ _) (Permutation_in _ HP (in_or_app _ D _ (or_introl H1))))). }
  split; [| split; [exact (env_reorg_fl _ _ _ _ Hm Hfl) | split; [exact Hu0 |]]].
  - assert (H1 : In (ELoan TShr l0 T) (state_eps (add_abs (rsA l0 l1 T u) p))) by (apply (Permutation_in _ (Permutation_sym (aa_eps _ _))); apply in_or_app; left; exact Hin).
    assert (H2 : In (EBorrow TShr l0 T) (state_eps (add_abs (rsA l0 l1 T u) p)))
      by (apply (Permutation_in _ (Permutation_sym (aa_eps _ _))); apply in_or_app; right; rewrite (rsA_eps _ _ _ _ Hu0); left; reflexivity).
    pose proof (Permutation_in _ (aa_eps _ _) (eps_keep_loan _ _ _ _ _ Hm H1 H2)) as H3; rewrite (rsA_eps _ _ _ _ Hu0) in H3.
    apply in_app_or in H3 as [H3 | [E | [E | []]]]; [exact H3 | discriminate E |].
    injection E as E _; rewrite <- E in Hin; exfalso; exact (sr_loan _ _ F TShr _ Hin).
  - intros t Ht; destruct (Hsub _ Ht) as [Ht' | Ht']; [exact (HT _ Ht') |].
    rewrite (rsA_eps _ _ _ _ Hu0) in Ht'; destruct Ht' as [E | [E | []]]; [injection E as E _; exfalso; exact (sr_loan _ _ F TShr _ ltac:(rewrite <- E; exact Hin)) | discriminate E].
Qed.

Lemma rs_shr_ref_at l0 l1 T u p : fp_applies (InAbs (length (abs p)) 0, []) (add_abs (rsA l0 l1 T u) p) (shr_ref l0 T).
Proof. exists (shr_ref l0 T); split; [cbn [fst]; rewrite aa_get_last; reflexivity | constructor]. Qed.

Lemma rs_elem l0 l1 T u i e d x : nth_error (rsA l0 l1 T u) i = Some e -> dp_applies d e x ->
  (d = [] /\ x = shr_ref l0 T) \/ (d = [] /\ x = VShrLoan l1 u) \/ (exists d', d = PiUnloan :: d' /\ dp_applies d' u x).
Proof.
  intros Hi Hd; unfold rsA in Hi; destruct i as [| [| [| i]]]; cbn in Hi; try discriminate Hi; injection Hi as <-.
  - left; exact (shr_ref_dp _ _ _ _ Hd).
  - inversion Hd; subst; [right; left; split; reflexivity | right; right; eexists; split; [reflexivity | eassumption]].
Qed.

Lemma rs_step s m m' : rs_rel s m -> env_reorg m m' ->
  exists s', runs s s' /\ ((exists m'', rs_rel s' m'' /\ padded_star m'' m') \/ answers s' m').
Proof.
  intros (p & l0 & l1 & T & u & -> & -> & Hw & Hin & Hfl & Hu0 & HT) Hm; pose proof (rs_facts_wf _ _ _ _ _ Hw Hu0) as F.
  assert (Hne : l0 <> l1) by (intros ->; exact (sr_loan _ _ F TShr _ Hin)).
  pose proof Hm as Hm0; remember (add_abs (rsA l0 l1 T u) p) as m eqn:Em.
  destruct Hm as [l w pi o o' Hnb Hg | o o' fp l t Hnbv Hna Hb Hl Hu
                 | o o1 o2 fp owner l w t' Hnbv Hna Hb Hnl Hu Hg Hty
                 | x res hd tl an fr He].
  (* ReorgEndShrLoan *)
  - subst o; destruct (aa_fp_inv _ _ _ _ (give_back_applies _ _ _ _ _ Hg)) as [(i & e & Ei & Hi & Hd) | [Hnl Hf']].
    + destruct (rs_elem _ _ _ _ _ _ _ _ Hi Hd) as [(_ & E) | [(Ed & E) | (d' & _ & Hd')]].
      * discriminate E.
      * injection E as -> ->.
        assert (Hn1 : forall t, ~ In (EBorrow TShr l1 t) (state_eps p)) by (intros t Hc; exact (Hnb (aa_shr_bor _ _ _ (state_shared_borrow_ep _ _ _ Hc)))).
        destruct pi as [va d]; cbn [fst snd] in Ei, Ed; subst va d.
        assert (Ei : i = 1).
        { unfold rsA in Hi; destruct i as [| [| [| i]]]; cbn in Hi; try discriminate Hi; [| reflexivity].
          injection Hi as Ev; rewrite <- Ev in Hd; cbn [snd] in Hd; inversion Hd. }
        subst i.
        destruct (give_back_abs_inv _ _ _ _ _ _ Hg) as (A0 & HA & _ & -> & _); cbn [add_abs abs] in HA.
        rewrite nth_error_app2, Nat.sub_diag in HA by lia; cbn in HA; injection HA as <-.
        rewrite (cs_id _ _ _ _ Hn1); exists p; split; [apply rt_refl | right].
        apply sf_answers; exists l0, T; split.
        -- unfold gb_st, add_abs, rsA; cbn [frames anons abs remove_nth].
           rewrite list_set_app; reflexivity.
        -- split; [| exact Hin].
           exact (env_reorg_state_wf _ _ Hm0 Hw).
      * exfalso; exact (noeps_loan _ _ (ELoan TShr l (ty_of w)) Hu0 (ex_intro _ _ (conj Hd' eq_refl))).
    + destruct (aa_give_back _ _ _ _ _ _ Hnl Hg) as (p' & Hg' & ->).
      apply (rs_lift p p' l0 l1 T u _ Hw Hin Hfl Hu0 HT Hm0); [| reflexivity].
      apply (ReorgEndShrLoan l (cv TShr l1 l0 w) pi); [| exact (cs_give_back TShr l1 l0 _ _ _ _ _ Hg')].
      intro Hc; destruct (cs_shr_bor_inv _ _ _ _ _ Hc) as (l' & Hc' & El).
      destruct (Nat.eq_dec l' l1) as [-> | Hl'].
      * rewrite clk_same in El; subst l; exact (Hnb (SCSB _ _ _ _ (rs_shr_ref_at _ _ _ _ _) (IsShrBor_ _ _))).
      * rewrite clk_other in El by exact Hl'; subst l'; exact (Hnb (aa_shr_bor _ _ _ Hc')).
  (* ReorgEndShrBor *)
  - subst o; destruct (aa_fp_inv _ _ _ _ Hb) as [(i & e & Ei & _) | [Hnl Hb']]; [exfalso; apply Hna; exists (length (abs p)), i; exact Ei |].
    destruct (aa_updates _ _ _ _ _ Hnl Hu) as (p' & Hu' & ->).
    apply (rs_lift p p' l0 l1 T u _ Hw Hin Hfl Hu0 HT Hm0); [| reflexivity].
    pose proof (cs_fp TShr l1 l0 _ _ _ Hb') as Hbs; cbn [cv] in Hbs.
    apply (ReorgEndShrBor _ _ fp (clk TShr l1 l0 TShr l) t Hnbv Hna Hbs); [| exact (cs_updates TShr l1 l0 _ _ _ _ Hu')].
    destruct (Nat.eq_dec l l1) as [-> | Hl1].
    + rewrite clk_same; destruct (loan_of_eps _ _ _ Hin) as (fp' & y & Hf & _); exact (cs_shr_loan TShr l1 l0 _ _ (SCSL _ _ _ _ Hf (IsShrLoan_ _ _))).
    + rewrite clk_other by exact Hl1; destruct (aa_shr_loan_inv _ _ _ Hl) as [Hl' | (i & e & d & w & Hi & Hd)].
      * exact (cs_shr_loan TShr l1 l0 _ _ Hl').
      * destruct (rs_elem _ _ _ _ _ _ _ _ Hi Hd) as [(_ & E) | [(_ & E) | (d' & _ & Hd')]].
        -- discriminate E.
        -- injection E as E _; exfalso; exact (Hl1 E).
        -- exfalso; exact (noeps_loan _ _ (ELoan TShr l (ty_of w)) Hu0 (ex_intro _ _ (conj Hd' eq_refl))).
  (* ReorgEndMutBor *)
  - subst o; destruct (aa_fp_inv _ _ _ _ Hb) as [(i & e & Ei & _) | [Hnl0 Hb']]; [exfalso; apply Hna; exists (length (abs p)), i; exact Ei |].
    destruct (aa_updates _ _ _ _ _ Hnl0 Hu) as (p1 & Hu' & ->).
    destruct (aa_fp_inv _ _ _ _ (give_back_applies _ _ _ _ _ Hg)) as [(i & e & _ & Hi & Hdo) | [Hneo Ho']].
    + exfalso; destruct (rs_elem _ _ _ _ _ _ _ _ Hi Hdo) as [(_ & E) | [(_ & E) | (d' & _ & Hd')]]; try discriminate E.
      exact (noeps_loan _ _ (ELoan TMut l t') Hu0 (ex_intro _ _ (conj Hd' eq_refl))).
    + destruct (aa_give_back _ _ _ _ _ _ Hneo Hg) as (p2 & Hg' & ->).
      apply (rs_lift p p2 l0 l1 T u _ Hw Hin Hfl Hu0 HT Hm0); [| reflexivity].
      pose proof (cs_fp TShr l1 l0 _ _ _ Hb') as Hbs; cbn [cv clk] in Hbs.
      pose proof (cs_updates TShr l1 l0 _ _ _ _ Hu') as Hus; rewrite <- (cv_ty TShr l1 l0 w) in Hus.
      exact (ReorgEndMutBor _ _ _ fp owner l (cv TShr l1 l0 w) t' Hnbv Hna Hbs
               (cv_no_loans TShr l1 l0 _ Hnl) Hus (cs_give_back TShr l1 l0 _ _ _ _ _ Hg') (eq_trans (cv_ty TShr l1 l0 w) Hty)).
  (* ReorgEndAbstraction *)
  - destruct p as [pf pa pb]; unfold add_abs in Em; cbn [frames anons abs] in Em; injection Em as E1 E2 E3; subst fr an.
    destruct (app_last_cases _ _ _ _ _ E3) as [(<- & -> & ->) | (tl' & -> & ->)].
    + inversion He as [| ? ? ? ? _ Hres]; subst; inversion Hres as [| ? ? ? ? Hee]; subst; inversion Hee.
    + assert (Hw' : state_wf (add_abs (rsA l0 l1 T u) {| frames := pf; anons := pa; abs := hd ++ [x] ++ tl' |}))
        by (unfold add_abs; cbn [frames anons abs]; rewrite <- !app_assoc; exact Hw).
      assert (Hf' : sall (fl l0 u) (add_abs (rsA l0 l1 T u) {| frames := pf; anons := pa; abs := hd ++ [x] ++ tl' |}))
        by (unfold add_abs; cbn [frames anons abs]; rewrite <- !app_assoc; exact Hfl).
      assert (Hm' : env_reorg (add_abs (rsA l0 l1 T u) {| frames := pf; anons := pa; abs := hd ++ [x] ++ tl' |})
                      {| frames := pf; abs := hd ++ tl' ++ [rsA l0 l1 T u]; anons := res ++ pa |})
        by (unfold add_abs; cbn [frames anons abs]; rewrite <- !app_assoc; exact Hm0).
      apply (rs_lift _ {| frames := pf; anons := res ++ pa; abs := hd ++ tl' |} l0 l1 T u _ Hw' Hin Hf' Hu0 HT Hm').
      * unfold cs; cbn [frames anons abs]; rewrite !map_app; cbn [map].
        exact (ReorgEndAbstraction _ _ _ _ _ _ (cs_end_abs TShr l1 l0 _ _ He)).
      * unfold add_abs; cbn [frames anons abs]; rewrite <- app_assoc; reflexivity.
Qed.

Lemma replace_collapse l0 l1 T n o o' : l0 <> l1 ->
  replace_values (repeat (VShrBor l0 T) n) (repeat (VShrBor l1 T) n) o o' -> cs TShr l1 l0 o' = cs TShr l1 l0 o.
Proof.
  intros Hne Hr; refine (replace_shr_bors (fun o1 => cs TShr l1 l0 o1 = cs TShr l1 l0 o) n l0 l1 T o o' _ Hr eq_refl).
  intros fp o1 o2 Hb Hu E; rewrite <- E.
  pose proof (cs_updates TShr l1 l0 _ _ _ _ Hu) as Hc; cbn [cv] in Hc; rewrite clk_same in Hc.
  pose proof (cs_fp TShr l1 l0 _ _ _ Hb) as Hc'; cbn [cv] in Hc'; rewrite clk_other in Hc' by exact Hne.
  apply state_updates_write in Hc as [_ ->]; exact (state_write_self _ _ _ Hc').
Qed.

Lemma replace_fl l0 u l l' T n o o' : replace_values (repeat (VShrBor l T) n) (repeat (VShrBor l' T) n) o o' ->
  sall (fl l0 u) o -> sall (fl l0 u) o'.
Proof.
  apply replace_shr_bors; intros fp o1 o2 Hb Hu Ho.
  exact (state_updates_fl _ _ _ _ _ _ Hu Ho (fl_leaf _ _ (VShrBor _ _) I) (write_not_frozen _ _ _ _ _ _ Hb (or_intror (or_intror (ex_intro _ l (ex_intro _ T eq_refl)))) Ho)).
Qed.

Lemma reborrow_shared_answers n l0 l1 v o o' :
  state_wf o -> ~ state_contains_loc l1 o -> no_bottoms v -> no_mut_loans v -> no_borrows v -> state_contains (VShrLoan l0 v) o ->
  replace_values (repeat (VShrBor l0 (ty_of v)) n) (repeat (VShrBor l1 (ty_of v)) n) o o' ->
  answers o (push_abs [VShrBor l0 (ty_of v); VShrLoan l1 (strip_outer_loans v)] o').
Proof.
  intros Hw Hf Hb Hm Hn Hc Hr.
  set (A := rsA l0 l1 (ty_of v) (strip_outer_loans v)).
  assert (Hle : le_sharp o (add_abs A o')).
  { eapply rt_trans; [apply rt_step; exact (LeReborrowSharedBorrow n l0 l1 v o o' Hf Hb Hm Hn Hc Hr) | apply rt_step, LePermAbs, Permutation_cons_append]. }
  pose proof (state_eps_fresh _ _ Hf) as Hfr; destruct Hc as [fp0 Hf0].
  assert (Hin0 : In (ELoan TShr l0 (ty_of v)) (state_eps o)) by exact (at_state_eps _ _ _ _ Hf0 eq_refl).
  assert (Hne : l0 <> l1) by (intros ->; exact (Hfr _ Hin0 eq_refl)).
  pose proof (replace_collapse _ _ _ _ _ _ Hne Hr) as Ecs.
  destruct Hr as [fps Hr0]; pose proof (replace_values_at_eps _ _ _ _ _ Hr0) as HP;
  rewrite !repeat_shr_eps in HP.
  assert (Hfl : sall (fl l0 (strip_outer_loans v)) o).
  { intros w Hw0 d y Hd; destruct (state_vals_addr _ _ Hw0) as [va Hva].
    rewrite (shr_loan_unique o (va, d) fp0 l0 y v (own_of_wf _ Hw) (ex_intro _ w (conj Hva Hd)) Hf0); exact (frz_of _ Hb Hm Hn). }
  pose proof (replace_fl l0 (strip_outer_loans v) _ _ _ _ _ _ (ex_intro _ fps Hr0) Hfl) as Hfl'.
  assert (HR : rs_rel o (add_abs A o')).
  { exists o', l0, l1, (ty_of v), (strip_outer_loans v); split; [reflexivity | split; [| split; [exact (le_sharp_state_wf _ _ Hle Hw) | split; [| split; [| split; [apply strip_outer_loans_eps; assumption |]]]]]].
    - rewrite Ecs; symmetry; apply cs_id; intros t Hi; exact (Hfr _ Hi eq_refl).
    - pose proof (Permutation_in _ (Permutation_sym HP) (in_or_app _ _ _ (or_introl Hin0))) as Hi.
      apply in_app_or in Hi as [Hi | Hi]; [exact Hi |]; exfalso; apply repeat_spec in Hi; discriminate Hi.
    - apply sall_add_abs; [exact Hfl' |]; intros e [<- | [<- | []]].
      + apply fl_leaf; exact I.
      + apply (fl_shr_loan l0 (strip_outer_loans v)); [intro E; exfalso; exact (Hne (eq_sym E)) |].
        intros d y Hd; exfalso; exact (noeps_loan _ _ (ELoan TShr l0 (ty_of y)) ltac:(apply (strip_outer_loans_eps v); assumption) (ex_intro _ _ (conj Hd eq_refl))).
    - intros t Ht; pose proof (Permutation_in _ HP (in_or_app _ _ _ (or_introl Ht))) as Hi.
      apply in_app_or in Hi as [Hi | Hi]; [exfalso; exact (Hfr _ Hi eq_refl) |]; apply repeat_spec in Hi; injection Hi as E; exact E. }
  apply (answers_trans _ _ _ (rule_answers rs_rel rs_le rs_step _ _ HR)).
  intro out; apply padded_runs; eexists; split; [apply pad_refl |].
  destruct o' as [fr an ab]; apply reorder_abs, Permutation_sym, Permutation_cons_append.
Qed.
