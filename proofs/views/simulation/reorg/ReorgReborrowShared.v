(*! [LeReborrowSharedBorrow] answers every reorganisation run.  The right
    side is a state [p] with the new abstraction [rsA l0 l1 T u] as its last
    one; the left is [p] with its shared entries of label [l1] collapsed
    onto [l0] ([cs]).  The loan [l0] keeps a content whose [strip_outer_loans] is [u]
    (ReorgFrozenLoan.v).  Once the loan [l1] ends, the abstraction holds the
    reference [shr_ref l0 T] alone ([sf_rel]); when it ends, that reference
    is padding. *)

From Stdlib Require Import List Arith Lia Relations.Relation_Operators Permutation.
Require Import Mechanization.semantics.views.combined.PlusSemantics.
Require Import Mechanization.semantics.common.data.Base Mechanization.proofs.common.lib Mechanization.proofs.common.operations.CommonOperations.
Require Import Mechanization.proofs.views.spec.StateWF.
Require Import Mechanization.proofs.views.combined.PlusSemantics.
Require Import Mechanization.proofs.views.symbolic.operations.ValueOperations.
Require Import Mechanization.proofs.views.invariants.StateWFPreservation.
Require Import Mechanization.proofs.views.invariants.Endpoints.
Require Import Mechanization.proofs.views.invariants.LabelsTyped.
Require Import Mechanization.proofs.views.invariants.EntryLoans.
Require Import Mechanization.proofs.views.common.operations.ViewsOperations.
Require Import Mechanization.proofs.views.combined.FreshLabel.
Require Import Mechanization.proofs.views.invariants.VanillaWF.
Require Import Mechanization.proofs.views.simulation.reorg.ReorgReorder.
Require Import Mechanization.proofs.views.simulation.reorg.ReorgMove.
Require Import Mechanization.proofs.views.simulation.reorg.ReorgCollapse.
Require Import Mechanization.proofs.views.simulation.reorg.ReorgReborrowMut.
Require Import Mechanization.proofs.views.simulation.reorg.ReorgFrozenLoan.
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

Lemma aa_updates_entry fea b m' : ~ in_last (fst fea) -> state_updates_entry fea (add_abs A p) b m' ->
  exists p', state_updates_entry fea p b p' /\ m' = add_abs A p'.
Proof.
  intros Hne Hu; destruct fea as [va [d q]].
  destruct (state_updates_entry_inv _ _ _ _ Hu) as (t & bc & bc' & Hp & Hb & Hup); unfold fea_path, fea_vp in *; cbn [fst snd] in *.
  destruct (aa_fp_inv _ _ Hp) as [(i & e & E & _) | [_ Hp']]; [exfalso; apply Hne; exists i; exact E |].
  destruct (aa_updates (va, d) _ _ Hne Hup) as (p' & Hu' & ->).
  exists p'; split; [exact (state_updates_entry_at (va, d) q _ _ _ _ _ _ Hp' Hb Hu') | reflexivity].
Qed.

Lemma aa_fea_inv fea b : fea_applies fea (add_abs A p) b -> in_last (fst fea) \/ (~ in_last (fst fea) /\ fea_applies fea p b).
Proof.
  intro Hb; destruct fea as [va [d q]]; destruct (fea_applies_inv _ _ _ Hb) as (t & bc & Hp & Hv); unfold fea_path, fea_vp in *; cbn [fst snd] in *.
  destruct (aa_fp_inv _ _ Hp) as [(i & e & E & _) | [Hne Hp']]; [left; exists i; exact E |].
  right; split; [exact Hne | exact (fea_applies_at (va, d) q _ _ _ _ Hp' Hv)].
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

Lemma aa_vals e : In e A -> In e (state_vals (add_abs A p)).
Proof.
  intro H; unfold state_vals, add_abs; cbn [frames anons abs]; apply in_or_app; right; apply in_or_app; right.
  rewrite concat_app; apply in_or_app; right; cbn [concat]; rewrite app_nil_r; exact H.
Qed.

Lemma aa_vals_inv w : In w (state_vals p) -> In w (state_vals (add_abs A p)).
Proof.
  unfold state_vals, add_abs; cbn [frames anons abs]; rewrite concat_app; intro H.
  apply in_app_or in H as [H | H]; [apply in_or_app; left; exact H |]; apply in_or_app; right.
  apply in_app_or in H as [H | H]; [apply in_or_app; left; exact H |]; apply in_or_app; right; apply in_or_app; left; exact H.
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

Lemma labels_typed_add_abs G A p : labels_typed G (add_abs A p) -> labels_typed G p.
Proof. intros H w Hw; exact (H _ (aa_vals_inv _ _ _ Hw)). Qed.

(** * Facts about the abstraction *)

Lemma shr_ref_dp l t d x : dp_applies d (shr_ref l t) x -> d = [] /\ x = shr_ref l t.
Proof. intro H; inversion H as [| | | | | | t' bc q l' v0 v dp He Hd]; subst; [split; reflexivity | inversion He]. Qed.

Lemma noeps_loan u d k l : val_eps u = [] -> ~ (exists w, dp_applies d u w /\ ep_at (ELoan k l) w).
Proof. intros E (w & Hd & Ha); pose proof (eps_of_dp _ _ _ _ Hd (ep_at_here _ _ Ha)) as Hi; rewrite E in Hi; exact Hi. Qed.

Lemma loan_of_eps l o : In (ELoan TShr l) (state_eps o) -> exists fp y, fp_applies fp o (VShrLoan l y).
Proof. intro H; destruct (state_eps_at _ _ H) as (fp & sv & Hf & Ha); inversion Ha; subst; exists fp, v; exact Hf. Qed.

Lemma eps_keep_loan m m' l : env_reorg m m' -> In (ELoan TShr l) (state_eps m) -> In (EEntry TShr l) (state_eps m) -> In (ELoan TShr l) (state_eps m').
Proof.
  intros H Hl He; destruct (reorg_eps_cases _ _ H) as (D & HP & HD).
  apply (Permutation_in _ (Permutation_sym HP)) in Hl; apply in_app_or in Hl as [Hl | Hl]; [exact Hl |].
  exfalso; destruct HD as [-> | [(l' & -> & Hn) | [(l' & ->) | (l' & ->)]]]; simpl in Hl; try (intuition discriminate).
  destruct Hl as [E | []]; injection E as <-; exact (Hn He).
Qed.

Lemma not_abs_in_last p va d : in_last p va -> fp_inside_region_abs (va, d).
Proof. intros (i & ->); exists (length (abs p)), i; reflexivity. Qed.

(** * After the loan [l1] ends *)

Definition sf_rel (s m : state) : Prop :=
  exists l0 T, m = add_abs [shr_ref l0 T] s /\ state_wf m /\ In (ELoan TShr l0) (state_eps s).

Lemma sf_ty l0 T s fp y : state_wf (add_abs [shr_ref l0 T] s) -> fp_applies fp s (VShrLoan l0 y) -> T = ty_of y.
Proof.
  intros Hw Hf; destruct (wf_labels_typed _ Hw) as [G HG].
  pose proof (HG _ (aa_vals [shr_ref l0 T] s _ (or_introl eq_refl))) as H1; cbn in H1.
  pose proof (fp_applies_typed _ _ _ _ (aa_fp [shr_ref l0 T] s _ _ Hf) HG) as H2; cbn in H2; destruct H2 as [H2 _]; congruence.
Qed.

Lemma sf_le s m : sf_rel s m -> le_sharp s m.
Proof.
  intros (l0 & T & -> & Hw & Hin); destruct (loan_of_eps _ _ Hin) as (fp & y & Hf); rewrite (sf_ty _ _ _ _ _ Hw Hf).
  eapply rt_trans; [apply rt_step; exact (LeFreshSharedBorrow s l0 y (ex_intro _ fp Hf)) |].
  eapply rt_trans; [apply rt_step; apply (LeToAbs (frames s) _ (anons s) (abs s) [[shr_ref l0 (ty_of y)]]); repeat constructor |].
  apply rt_step; apply LePermAbs; cbn [app]; apply Permutation_cons_append.
Qed.

Lemma sf_lift s s' l0 T m' :
  state_wf (add_abs [shr_ref l0 T] s) -> In (ELoan TShr l0) (state_eps s) ->
  env_reorg (add_abs [shr_ref l0 T] s) m' -> env_reorg s s' -> m' = add_abs [shr_ref l0 T] s' ->
  exists s'', runs s s'' /\ ((exists m'', sf_rel s'' m'' /\ padded_star m'' m') \/ answers s'' m').
Proof.
  intros Hw Hin Hm Hs ->; exists s'; split; [apply rt_step; exact Hs |].
  left; exists (add_abs [shr_ref l0 T] s'); split; [| apply rt_refl].
  exists l0, T; split; [reflexivity | split; [exact (env_reorg_state_wf _ _ Hm Hw) |]].
  assert (H1 : In (ELoan TShr l0) (state_eps (add_abs [shr_ref l0 T] s))) by (apply (Permutation_in _ (Permutation_sym (aa_eps _ _))); apply in_or_app; left; exact Hin).
  assert (H2 : In (EEntry TShr l0) (state_eps (add_abs [shr_ref l0 T] s))) by (apply (Permutation_in _ (Permutation_sym (aa_eps _ _))); apply in_or_app; right; left; reflexivity).
  pose proof (Permutation_in _ (aa_eps _ _) (eps_keep_loan _ _ _ Hm H1 H2)) as H3.
  apply in_app_or in H3 as [H3 | [E | []]]; [exact H3 | discriminate E].
Qed.

Lemma sf_step s m m' : sf_rel s m -> env_reorg m m' ->
  exists s', runs s s' /\ ((exists m'', sf_rel s' m'' /\ padded_star m'' m') \/ answers s' m').
Proof.
  intros (l0 & T & -> & Hw & Hin) Hm.
  pose proof Hm as Hm0; remember (add_abs [shr_ref l0 T] s) as m eqn:Em.
  destruct Hm as [l w pi o o' Hnb Hg | o o' fea l u Hnbv Hna Hb Hl Hu
                 | o o1 o2 fea owner l w t' Hnbv Hna Hb Hnl Hu Hg | o o' pi t bc Hf Had Hu
                 | x res hd tl an fr He].
  (* ReorgEndShrLoan *)
  - subst o; destruct (aa_fp_inv _ _ _ _ (give_back_applies _ _ _ _ _ Hg)) as [(i & e & _ & Hi & Hd) | [Hne Hf']].
    + destruct i as [| [| i]]; cbn in Hi; try discriminate Hi; injection Hi as <-.
      destruct (shr_ref_dp _ _ _ _ Hd) as [_ E]; discriminate E.
    + destruct (aa_give_back _ _ _ _ _ _ Hne Hg) as (s' & Hg' & ->).
      exact (sf_lift s s' l0 T _ Hw Hin Hm0 (ReorgEndShrLoan l w pi s s' (fun Hc => Hnb (aa_shr_bor _ _ _ Hc)) Hg') eq_refl).
  (* ReorgEndShrEntry *)
  - subst o; destruct (aa_fea_inv _ _ _ _ Hb) as [Hl0 | [Hne Hb']]; [exfalso; exact (Hna (not_abs_in_last _ _ _ Hl0)) |].
    destruct (aa_updates_entry _ _ _ _ _ Hne Hu) as (s' & Hu' & ->).
    destruct (aa_shr_loan_inv _ _ _ Hl) as [Hl' | (i & e & d & w & Hi & Hd)].
    + exact (sf_lift s s' l0 T _ Hw Hin Hm0 (ReorgEndShrEntry _ _ fea l u Hnbv Hna Hb' Hl' Hu') eq_refl).
    + destruct i as [| [| i]]; cbn in Hi; try discriminate Hi; injection Hi as <-.
      destruct (shr_ref_dp _ _ _ _ Hd) as [_ E]; discriminate E.
  (* ReorgEndMutEntry *)
  - subst o; destruct (aa_fea_inv _ _ _ _ Hb) as [Hl0 | [Hne Hb']]; [exfalso; exact (Hna (not_abs_in_last _ _ _ Hl0)) |].
    destruct (aa_updates_entry _ _ _ _ _ Hne Hu) as (s1 & Hu' & ->).
    destruct (aa_fp_inv _ _ _ _ (give_back_applies _ _ _ _ _ Hg)) as [(i & e & _ & Hi & Hdo) | [Hneo Ho']].
    + destruct i as [| [| i]]; cbn in Hi; try discriminate Hi; injection Hi as <-.
      destruct (shr_ref_dp _ _ _ _ Hdo) as [_ E]; discriminate E.
    + destruct (aa_give_back _ _ _ _ _ _ Hneo Hg) as (s2 & Hg' & ->).
      exact (sf_lift s s2 l0 T _ Hw Hin Hm0 (ReorgEndMutEntry _ _ _ fea owner l w t' Hnbv Hna Hb' Hnl Hu' Hg') eq_refl).
  (* ReorgDropDead *)
  - subst o; destruct (aa_fp_inv _ _ _ _ Hf) as [(i & e & _ & Hi & Hd) | [Hne Hf']].
    + destruct i as [| [| i]]; cbn in Hi; try discriminate Hi; injection Hi as <-.
      destruct (shr_ref_dp _ _ _ _ Hd) as [_ E]; unfold shr_ref in E; injection E as -> ->; discriminate Had.
    + destruct (aa_updates _ _ _ _ _ Hne Hu) as (s' & Hu' & ->).
      exact (sf_lift s s' l0 T _ Hw Hin Hm0 (ReorgDropDead _ _ pi t bc Hf' Had Hu') eq_refl).
  (* ReorgEndAbstraction *)
  - destruct s as [sf sa sb]; unfold add_abs in Em; cbn [frames anons abs] in Em; injection Em as E1 E2 E3; subst fr an.
    destruct (app_last_cases _ _ _ _ _ E3) as [(<- & -> & ->) | (tl' & -> & ->)].
    + inversion He as [| ? e' ? res' Hee Hres]; subst; inversion Hres; subst.
      inversion Hee as [t b b' Hb]; subst; inversion Hb; subst.
      exists {| frames := sf; anons := sa; abs := hd |}; split; [apply rt_refl | right].
      apply padded_star_answers, rt_step.
      exists {| frames := sf; anons := sa ++ [shr_ref l0 T]; abs := hd |}; split.
      * exists [shr_ref l0 T]; split.
        -- split; [reflexivity | split; [constructor; [right; exists l0, T; reflexivity | constructor] | split; [reflexivity |]]].
           exists []; split; [constructor | cbn; rewrite app_nil_r; reflexivity].
        -- intros l t [E | []]; unfold shr_ref in E; injection E as <- <-; split.
           ++ destruct (wf_labels_typed _ Hw) as [G HG]; exists G.
              intros x Hx; apply HG; unfold state_vals in *; cbn [frames anons abs] in *.
              rewrite concat_app; cbn [concat]; rewrite app_nil_r.
              apply in_app_or in Hx as [Hx | Hx]; [apply in_or_app; left; exact Hx |]; apply in_or_app; right.
              apply in_app_or in Hx as [Hx | Hx]; [apply in_app_or in Hx as [Hx | [<- | []]] |].
              ** apply in_or_app; left; exact Hx.
              ** apply in_or_app; right; apply in_or_app; right; left; reflexivity.
              ** apply in_or_app; right; apply in_or_app; left; exact Hx.
           ++ change {| frames := sf; anons := sa ++ [shr_ref l0 T]; abs := hd |} with (add_last (shr_ref l0 T) {| frames := sf; anons := sa; abs := hd |}).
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

Lemma cnt_loan_le es k l : NoDup (loan_labs es) -> cnt (ELoan k l) es <= 1.
Proof.
  induction es as [| e es IH]; intro H; [simpl; lia |].
  rewrite cnt_cons; unfold loan_labs in H; simpl in H.
  destruct e as [k' m | k' m]; simpl in H.
  - inversion H as [| ? ? Hn Hd]; subst.
    destruct (ep_eq_dec (ELoan k l) (ELoan k' m)) as [E | Hne]; [| rewrite cnt_other by exact Hne; exact (IH Hd)].
    injection E as <- <-; rewrite cnt_same; assert (cnt (ELoan k l) es = 0); [| lia].
    apply cnt_not_in; intro Hi; apply Hn; apply in_flat_map; exists (ELoan k l); split; [exact Hi | left; reflexivity].
  - rewrite cnt_other by discriminate; exact (IH H).
Qed.

Lemma shr_loan_unique o fp1 fp2 l y1 y2 : own (state_eps o) -> fp_applies fp1 o (VShrLoan l y1) -> fp_applies fp2 o (VShrLoan l y2) -> y1 = y2.
Proof.
  intros Ho.
  assert (Two : forall fp y, fp_applies fp o (VShrLoan l y) ->
                  (In (ELoan TShr l) (val_eps y) \/ exists fp' y', fp_disjoint fp' fp /\ fp_applies fp' o (VShrLoan l y')) -> False).
  { intros fp y Hf Hc; pose proof (cnt_loan_le _ TShr l (own_loans _ Ho)) as C.
    destruct (state_updates_exists _ _ _ (VSymbolic (ty_of (VShrLoan l y))) Hf eq_refl) as (o1 & Hu).
    pose proof (proj1 (perm_cnt _ _) (state_updates_eps_at _ _ _ _ _ Hu Hf) (ELoan TShr l)) as C1.
    cbn [val_eps] in C1; rewrite app_nil_r, cnt_app, cnt_cons, cnt_same in C1.
    destruct Hc as [Hi | (fp' & y' & Hd & Hf')].
    - apply (count_occ_In ep_eq_dec) in Hi; unfold cnt in *; lia.
    - pose proof (at_state_eps _ _ _ (ELoan TShr l) (state_updates_disjoint _ _ _ _ _ _ Hd Hu Hf') (IsShrLoan_ _ _)) as Hi.
      apply (count_occ_In ep_eq_dec) in Hi; unfold cnt in *; lia. }
  intros H1 H2; destruct fp1 as [va1 d1], fp2 as [va2 d2].
  destruct (val_addr_eq_dec va1 va2) as [<- | Hva].
  - destruct (dp_cases d1 d2) as [([| s0 s] & ->) | [(seg & s & ->) | Hdd]].
    + rewrite app_nil_r in H2; pose proof (fp_applies_det _ _ _ _ H1 H2) as E; injection E as E; exact E.
    + exfalso; pose proof (fp_applies_below _ _ _ _ _ _ H1 H2) as Hb; inversion Hb as [| | | | | ? ? ? ? Hb' |]; subst.
      exact (Two _ _ H1 (or_introl (eps_of_dp _ _ _ _ Hb' (ep_at_here (ELoan TShr l) _ (IsShrLoan_ _ _))))).
    + exfalso; pose proof (fp_applies_below _ _ _ _ _ _ H2 H1) as Hb; inversion Hb as [| | | | | ? ? ? ? Hb' |]; subst.
      exact (Two _ _ H2 (or_introl (eps_of_dp _ _ _ _ Hb' (ep_at_here (ELoan TShr l) _ (IsShrLoan_ _ _))))).
    + exfalso; exact (Two _ _ H1 (or_intror (ex_intro _ (va1, d2) (ex_intro _ y2 (conj (fp_disjoint_app va1 [] d2 d1 (dp_disjoint_sym _ _ Hdd)) H2))))).
  - exfalso; refine (Two _ _ H1 (or_intror (ex_intro _ (va2, d2) (ex_intro _ y2 (conj _ H2))))).
    intros [[E _] | [E _]]; cbn in E; congruence.
Qed.

Lemma nbr_of v : no_bottoms v -> no_borrows v -> nbr v.
Proof.
  intros Hb [Hm Hs] d t bc Hd.
  assert (Hq : exists q b, vp_applies q bc b) by (destruct bc as [q b | b0 b1]; [exists q, b | exists VP0, b0]; constructor).
  destruct Hq as (q & [l w | l t' | k] & Hq).
  - apply Hm; exists d, l, (VBorrow t bc); split; [exact Hd | exact (HasMutEntry _ _ _ _ _ Hq)].
  - apply Hs; exists d, l, (VBorrow t bc); split; [exact Hd | exact (HasShrEntry _ _ _ _ _ Hq)].
  - apply Hb; right; exists d, t, bc; split; [exact Hd | exists q, k; exact Hq].
Qed.

Lemma nbr_no_entry y k l : nbr y -> ~ In (EEntry k l) (val_eps y).
Proof.
  intros Hn Hi; destruct (eps_at _ _ Hi) as (d & sv & Hd & Ha).
  destruct k; inversion Ha; subst; exact (Hn _ _ _ Hd).
Qed.

Lemma nbr_sym t : nbr (sym_of t).
Proof. induction t; simpl; intros d t' bc Hd; inversion Hd; subst; eauto; [eapply IHt1 | eapply IHt2]; eassumption. Qed.

Lemma nbr_strip_outer_loans v :
  no_mut_loans v -> no_borrows v -> no_bottoms v -> nbr (strip_outer_loans v).
Proof.
  intros Hsm Hsb Hsn; rewrite (strip_outer_loans_total_eq v Hsm Hsb Hsn); clear Hsm Hsb Hsn.
  induction v; simpl; intros d t' bc0 Hd;
    first [exact (nbr_sym _ _ _ _ Hd) | inversion Hd; subst; first [eapply IHv1; eassumption | eapply IHv2; eassumption | eapply IHv; eassumption]].
Qed.

Lemma frz_of v : no_bottoms v -> no_mut_loans v -> no_borrows v -> frz (strip_outer_loans v) v.
Proof.
  intros Hb Hm Hn; split; [| split; [apply no_mut_loans_nob; exact Hm | split; [exact (nbr_of _ Hb Hn) | reflexivity]]].
  intros d sv Hd (t & ->); apply Hb; left; exists d, t; exact Hd.
Qed.

Lemma frz_props u y : frz u y -> no_bottoms y /\ no_mut_loans y /\ no_borrows y.
Proof.
  intros (Hb & Hm & Hn & _); split; [| split; [apply no_mut_loans_nob; exact Hm |]].
  - intros [(d & t & Hd) | (d & t & bc & Hd & _)]; [exact (Hb _ _ Hd (ex_intro _ t eq_refl)) | exact (Hn _ _ _ Hd)].
  - split; intros (d & l & w & Hd & Ha); inversion Ha; subst; exact (Hn _ _ _ Hd).
Qed.

(** * Before the loan [l1] ends *)

Definition rsA (l0 l1 : loc) (T : ty) (u : val) : region_abs := [shr_ref l0 T; VShrLoan l1 u].

Lemma rsA_eps l0 l1 T u : val_eps u = [] -> flat_map val_eps (rsA l0 l1 T u) = [EEntry TShr l0; ELoan TShr l1].
Proof. intro E; cbn; rewrite E; reflexivity. Qed.

Definition rs_rel (s m : state) : Prop :=
  exists p l0 l1 T u, m = add_abs (rsA l0 l1 T u) p /\ s = cs TShr l1 l0 p /\ state_wf m /\
    In (ELoan TShr l0) (state_eps p) /\ sall (fl l0 u) m /\ val_eps u = [] /\ nbr u.

Record rs_facts (l1 : loc) (es : list endpoint) : Prop := {
  sr_loan : forall k, ~ In (ELoan k l1) es;
  sr_mut : ~ In (EEntry TMut l1) es;
}.

Lemma rs_facts_wf l0 l1 T u p : state_wf (add_abs (rsA l0 l1 T u) p) -> val_eps u = [] -> rs_facts l1 (state_eps p).
Proof.
  intros Hw Hu; pose proof (own_perm _ _ (aa_eps _ _) (own_of_wf _ Hw)) as [Hl Hk _]; rewrite (rsA_eps _ _ _ _ Hu) in Hl, Hk.
  unfold loan_labs in Hl; rewrite flat_map_app in Hl; simpl in Hl; constructor.
  - intros k Hi; apply (NoDup_remove_2 _ [] _ Hl); rewrite app_nil_r; apply in_flat_map; exists (ELoan k l1); split; [exact Hi | left; reflexivity].
  - intro Hi; assert (E := Hk _ (ELoan TShr l1) ltac:(apply in_or_app; left; exact Hi) ltac:(apply in_or_app; right; right; left; reflexivity) eq_refl).
    discriminate E.
Qed.

Lemma collapse_back l0 l1 T G : l0 <> l1 -> G l0 = T -> G l1 = T ->
  forall k p, cnt (EEntry TShr l1) (state_eps p) = k -> labels_typed G p ->
  exists feas, replace_entries_at feas (repeat (BShared l0 T) k) (repeat (BShared l1 T) k) (cs TShr l1 l0 p) p.
Proof.
  intros Hne H0 H1 k; induction k as [| k IH]; intros p Hk HG.
  - exists []; rewrite (cs_id _ _ _ p) by (intro Hi; apply (count_occ_In ep_eq_dec) in Hi; unfold cnt in Hk; lia); constructor.
  - assert (Hi : In (EEntry TShr l1) (state_eps p)) by (apply (count_occ_In ep_eq_dec); unfold cnt in Hk; lia).
    destruct (state_eps_at _ _ Hi) as ([va d] & sv & Hf & Ha); inversion Ha as [? t bc q t' Hv]; subst sv.
    pose proof (fea_applies_at (va, d) q _ _ _ _ Hf Hv) as Hb.
    assert (Et : t' = T) by (pose proof (fea_typed G _ _ _ Hb HG) as E; cbn in E; congruence); subst t'.
    set (p0 := state_map (va, d) (relabel_node q l0) p).
    assert (H0u : state_updates_entry (fea_of (va, d) q) p (BShared l0 T) p0)
      by (apply (state_updates_entry_label _ _ (BShared l1 T) l0 _ Hb); reflexivity).
    pose proof (state_updates_entry_eps_at _ _ _ _ _ H0u Hb) as HP.
    assert (Hk0 : cnt (EEntry TShr l1) (state_eps p0) = k).
    { pose proof (proj1 (perm_cnt _ _) HP (EEntry TShr l1)) as C; cbn [entry_eps] in C.
      rewrite !cnt_app, cnt_same, (cnt_other (EEntry TShr l1) (EEntry TShr l0)) in C by congruence; lia. }
    assert (HG0 : labels_typed G p0) by exact (state_updates_entry_typed G _ _ _ _ H0u HG H0).
    assert (Ecs : cs TShr l1 l0 p0 = cs TShr l1 l0 p).
    { pose proof (cs_updates_entry TShr l1 l0 _ _ _ _ H0u) as Hc; cbn [ce clk] in Hc; rewrite cl_other in Hc by exact Hne.
      pose proof (cs_fea TShr l1 l0 _ _ _ Hb) as Hc'; cbn [ce clk] in Hc'; rewrite cl_same in Hc'.
      apply (state_updates_entry_label _ _ (BShared l0 T) l0 _ Hc') in Hc.
      change (fea_path (fea_of (va, d) q)) with (va, d) in Hc; change (fea_vp (fea_of (va, d) q)) with q in Hc.
      rewrite (relabel_same _ _ _ _ _ Hc' eq_refl) in Hc; exact Hc. }
    destruct (IH p0 Hk0 HG0) as (feas & Hr); rewrite Ecs in Hr.
    assert (Hb0 : fea_applies (fea_of (va, d) q) p0 (BShared l0 T)).
    { apply (fea_applies_at (va, d) q _ t (content_upd q (set_label l0) bc)); [exact (state_map_applies _ _ _ _ Hf) | exact (content_upd_applies _ _ _ _ Hv)]. }
    exists (fea_of (va, d) q :: feas); cbn [repeat].
    apply (ReplaceEntriesAtCons _ _ _ _ _ _ _ _ _ Hr Hb0).
    apply (state_updates_entry_label _ _ (BShared l0 T) l1 _ Hb0); unfold p0; cbn [fea_path fea_vp fea_of fst snd].
    rewrite state_map_comp, (state_map_ext _ _ (relabel_node q l1) _ (relabel_node_twice q l1 l0)), (relabel_same _ _ _ _ _ Hb eq_refl); reflexivity.
Qed.

Lemma rs_le s m : rs_rel s m -> le_sharp s m.
Proof.
  intros (p & l0 & l1 & T & u & -> & -> & Hw & Hin & Hfl & Hu0 & Hnu); pose proof (rs_facts_wf _ _ _ _ _ Hw Hu0) as F.
  assert (Hne : l0 <> l1) by (intros ->; exact (sr_loan _ _ F TShr Hin)).
  destruct (loan_of_eps _ _ Hin) as (fp & y & Hf).
  pose proof (fp_applies_fl _ _ _ _ _ (aa_fp _ _ _ _ Hf) Hfl [] y (DPNil _)) as Hz.
  destruct (frz_props _ _ Hz) as (Hb & Hm & Hn); destruct Hz as (_ & _ & Hny & Hp).
  destruct (wf_labels_typed _ Hw) as [G HG].
  pose proof (HG _ (aa_vals (rsA l0 l1 T u) p (shr_ref l0 T) (or_introl eq_refl))) as HT0; cbn in HT0.
  pose proof (HG _ (aa_vals (rsA l0 l1 T u) p (VShrLoan l1 u) (or_intror (or_introl eq_refl)))) as HT1; cbn in HT1; destruct HT1 as [HT1 _].
  pose proof (fp_applies_typed _ _ _ _ (aa_fp _ _ _ _ Hf) HG) as HTy; cbn in HTy; destruct HTy as [HTy _].
  assert (ET : T = ty_of y) by congruence; clear HT0; subst T u.
  assert (HG1 : G l1 = ty_of y) by (rewrite HT1, ty_of_strip_outer_loans; reflexivity).
  destruct (collapse_back l0 l1 (ty_of y) G Hne HTy HG1 _ p eq_refl (labels_typed_add_abs _ _ _ HG)) as (feas & Hrep).
  assert (Hc : state_contains (VShrLoan l0 y) (cs TShr l1 l0 p)).
  { exists fp; pose proof (cs_fp TShr l1 l0 _ _ _ Hf) as H'; cbn [cv] in H'; rewrite (cv_id _ _ _ _ (nbr_no_entry _ _ _ Hny)) in H'; exact H'. }
  assert (Hfr : ~ state_contains_loc l1 (cs TShr l1 l0 p)).
  { intro Hcl; apply scl_eps in Hcl; rewrite cs_eps, map_map in Hcl; apply in_map_iff in Hcl as (e & El & He).
    destruct e as [k l | [|] l]; cbn [cep clk ep_label] in El.
    - subst l; exact (sr_loan _ _ F k He).
    - subst l; exact (sr_mut _ _ F He).
    - destruct (Nat.eq_dec l l1) as [-> | Hl]; [rewrite cl_same in El; exact (Hne El) | rewrite cl_other in El by exact Hl; exact (Hl El)]. }
  eapply rt_trans; [apply rt_step; exact (LeReborrowSharedBorrow _ l0 l1 y _ p Hfr Hb Hm Hn Hc (ex_intro _ feas Hrep)) |].
  apply rt_step, LePermAbs, Permutation_cons_append.
Qed.

Lemma rs_lift p p' l0 l1 T u m' :
  state_wf (add_abs (rsA l0 l1 T u) p) -> In (ELoan TShr l0) (state_eps p) -> sall (fl l0 u) (add_abs (rsA l0 l1 T u) p) ->
  val_eps u = [] -> nbr u ->
  env_reorg (add_abs (rsA l0 l1 T u) p) m' -> env_reorg (cs TShr l1 l0 p) (cs TShr l1 l0 p') -> m' = add_abs (rsA l0 l1 T u) p' ->
  exists s', runs (cs TShr l1 l0 p) s' /\ ((exists m'', rs_rel s' m'' /\ padded_star m'' m') \/ answers s' m').
Proof.
  intros Hw Hin Hfl Hu0 Hnu Hm Hs ->; pose proof (rs_facts_wf _ _ _ _ _ Hw Hu0) as F.
  exists (cs TShr l1 l0 p'); split; [apply rt_step; exact Hs |].
  left; exists (add_abs (rsA l0 l1 T u) p'); split; [| apply rt_refl].
  exists p', l0, l1, T, u; split; [reflexivity | split; [reflexivity | split; [exact (env_reorg_state_wf _ _ Hm Hw) |]]].
  split; [| split; [exact (env_reorg_fl _ _ _ _ Hm Hfl) | split; assumption]].
  assert (H1 : In (ELoan TShr l0) (state_eps (add_abs (rsA l0 l1 T u) p))) by (apply (Permutation_in _ (Permutation_sym (aa_eps _ _))); apply in_or_app; left; exact Hin).
  assert (H2 : In (EEntry TShr l0) (state_eps (add_abs (rsA l0 l1 T u) p)))
    by (apply (Permutation_in _ (Permutation_sym (aa_eps _ _))); apply in_or_app; right; rewrite (rsA_eps _ _ _ _ Hu0); left; reflexivity).
  pose proof (Permutation_in _ (aa_eps _ _) (eps_keep_loan _ _ _ Hm H1 H2)) as H3; rewrite (rsA_eps _ _ _ _ Hu0) in H3.
  apply in_app_or in H3 as [H3 | [E | [E | []]]]; [exact H3 | discriminate E |].
  injection E as E; rewrite <- E in Hin; exfalso; exact (sr_loan _ _ F TShr Hin).
Qed.

Lemma rs_shr_ref_at l0 l1 T u p : fp_applies (InAbs (length (abs p)) 0, []) (add_abs (rsA l0 l1 T u) p) (shr_ref l0 T).
Proof. exists (shr_ref l0 T); split; [cbn [fst]; rewrite aa_get_last; reflexivity | constructor]. Qed.

Lemma rs_elem l0 l1 T u i e d x : nth_error (rsA l0 l1 T u) i = Some e -> dp_applies d e x -> val_eps u = [] -> nbr u ->
  (d = [] /\ x = shr_ref l0 T) \/ (d = [] /\ x = VShrLoan l1 u) \/ (exists d', d = PiUnloan :: d' /\ dp_applies d' u x).
Proof.
  intros Hi Hd Hu Hn; unfold rsA in Hi; destruct i as [| [| [| i]]]; cbn in Hi; try discriminate Hi; injection Hi as <-.
  - left; exact (shr_ref_dp _ _ _ _ Hd).
  - inversion Hd; subst; [right; left; split; reflexivity | right; right; eexists; split; [reflexivity | eassumption]].
Qed.

Lemma rs_step s m m' : rs_rel s m -> env_reorg m m' ->
  exists s', runs s s' /\ ((exists m'', rs_rel s' m'' /\ padded_star m'' m') \/ answers s' m').
Proof.
  intros (p & l0 & l1 & T & u & -> & -> & Hw & Hin & Hfl & Hu0 & Hnu) Hm; pose proof (rs_facts_wf _ _ _ _ _ Hw Hu0) as F.
  assert (Hne : l0 <> l1) by (intros ->; exact (sr_loan _ _ F TShr Hin)).
  pose proof Hm as Hm0; remember (add_abs (rsA l0 l1 T u) p) as m eqn:Em.
  destruct Hm as [l w pi o o' Hnb Hg | o o' fea l u' Hnbv Hna Hb Hl Hu
                 | o o1 o2 fea owner l w t' Hnbv Hna Hb Hnl Hu Hg | o o' pi t bc Hf Had Hu
                 | x res hd tl an fr He].
  (* ReorgEndShrLoan *)
  - subst o; destruct (aa_fp_inv _ _ _ _ (give_back_applies _ _ _ _ _ Hg)) as [(i & e & Ei & Hi & Hd) | [Hnl Hf']].
    + destruct (rs_elem _ _ _ _ _ _ _ _ Hi Hd Hu0 Hnu) as [(_ & E) | [(Ed & E) | (d' & _ & Hd')]].
      * discriminate E.
      * injection E as -> ->.
        assert (Hn1 : ~ In (EEntry TShr l1) (state_eps p)) by (intro Hc; exact (Hnb (aa_shr_bor _ _ _ (state_shared_borrow_ep _ _ Hc)))).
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
           rewrite <- (Nat.add_0_r (length (abs p))), list_set_app_r; reflexivity.
        -- split; [| exact Hin].
           exact (env_reorg_state_wf _ _ Hm0 Hw).
      * exfalso; exact (noeps_loan _ _ TShr l Hu0 (ex_intro _ _ (conj Hd' (IsShrLoan_ _ _)))).
    + destruct (aa_give_back _ _ _ _ _ _ Hnl Hg) as (p' & Hg' & ->).
      apply (rs_lift p p' l0 l1 T u _ Hw Hin Hfl Hu0 Hnu Hm0); [| reflexivity].
      apply (ReorgEndShrLoan l (cv TShr l1 l0 w) pi); [| exact (cs_give_back TShr l1 l0 _ _ _ _ _ Hg')].
      intro Hc; destruct (cs_shr_bor_inv _ _ _ _ _ Hc) as (l' & Hc' & El); cbn [clk] in El.
      destruct (Nat.eq_dec l' l1) as [-> | Hl'].
      * rewrite cl_same in El; subst l; exact (Hnb (SCSB _ _ _ _ (rs_shr_ref_at _ _ _ _ _) (HasShrEntry _ _ _ VPEpsilon _ (EntrySingle _ _)))).
      * rewrite cl_other in El by exact Hl'; subst l'; exact (Hnb (aa_shr_bor _ _ _ Hc')).
  (* ReorgEndShrEntry *)
  - subst o; destruct (aa_fea_inv _ _ _ _ Hb) as [Hl0 | [Hnl Hb']]; [exfalso; exact (Hna (not_abs_in_last _ _ _ Hl0)) |].
    destruct (aa_updates_entry _ _ _ _ _ Hnl Hu) as (p' & Hu' & ->).
    apply (rs_lift p p' l0 l1 T u _ Hw Hin Hfl Hu0 Hnu Hm0); [| reflexivity].
    pose proof (cs_fea TShr l1 l0 _ _ _ Hb') as Hbs; cbn [ce clk] in Hbs.
    apply (ReorgEndShrEntry _ _ fea (cl l1 l0 l) u' Hnbv Hna Hbs); [| exact (cs_updates_entry TShr l1 l0 _ _ _ _ Hu')].
    destruct (Nat.eq_dec l l1) as [-> | Hl1].
    + rewrite cl_same; destruct (loan_of_eps _ _ Hin) as (fp & y & Hf); exact (cs_shr_loan TShr l1 l0 _ _ (SCSL _ _ _ _ Hf (IsShrLoan_ _ _))).
    + rewrite cl_other by exact Hl1; destruct (aa_shr_loan_inv _ _ _ Hl) as [Hl' | (i & e & d & w & Hi & Hd)].
      * exact (cs_shr_loan TShr l1 l0 _ _ Hl').
      * destruct (rs_elem _ _ _ _ _ _ _ _ Hi Hd Hu0 Hnu) as [(_ & E) | [(_ & E) | (d' & _ & Hd')]].
        -- discriminate E.
        -- injection E as E _; exfalso; exact (Hl1 E).
        -- exfalso; exact (noeps_loan _ _ TShr l Hu0 (ex_intro _ _ (conj Hd' (IsShrLoan_ _ _)))).
  (* ReorgEndMutEntry *)
  - subst o; destruct (aa_fea_inv _ _ _ _ Hb) as [Hl0 | [Hnl0 Hb']]; [exfalso; exact (Hna (not_abs_in_last _ _ _ Hl0)) |].
    destruct (aa_updates_entry _ _ _ _ _ Hnl0 Hu) as (p1 & Hu' & ->).
    destruct (aa_fp_inv _ _ _ _ (give_back_applies _ _ _ _ _ Hg)) as [(i & e & _ & Hi & Hdo) | [Hneo Ho']].
    + exfalso; destruct (rs_elem _ _ _ _ _ _ _ _ Hi Hdo Hu0 Hnu) as [(_ & E) | [(_ & E) | (d' & _ & Hd')]]; try discriminate E.
      exact (noeps_loan _ _ TMut l Hu0 (ex_intro _ _ (conj Hd' (ex_intro _ t' eq_refl)))).
    + destruct (aa_give_back _ _ _ _ _ _ Hneo Hg) as (p2 & Hg' & ->).
      apply (rs_lift p p2 l0 l1 T u _ Hw Hin Hfl Hu0 Hnu Hm0); [| reflexivity].
      pose proof (cs_fea TShr l1 l0 _ _ _ Hb') as Hbs; cbn [ce clk] in Hbs.
      exact (ReorgEndMutEntry _ _ _ fea owner l (cv TShr l1 l0 w) t' Hnbv Hna Hbs (cv_no_loans TShr l1 l0 _ Hnl)
               (cs_updates_entry TShr l1 l0 _ _ _ _ Hu') (cs_give_back TShr l1 l0 _ _ _ _ _ Hg')).
  (* ReorgDropDead *)
  - subst o; destruct (aa_fp_inv _ _ _ _ Hf) as [(i & e & _ & Hi & Hd) | [Hnl Hf']].
    + exfalso; destruct (rs_elem _ _ _ _ _ _ _ _ Hi Hd Hu0 Hnu) as [(_ & E) | [(_ & E) | (d' & _ & Hd')]].
      * unfold shr_ref in E; injection E as -> ->; discriminate Had.
      * discriminate E.
      * exact (Hnu _ _ _ Hd').
    + destruct (aa_updates _ _ _ _ _ Hnl Hu) as (p' & Hu' & ->).
      apply (rs_lift p p' l0 l1 T u _ Hw Hin Hfl Hu0 Hnu Hm0); [| reflexivity].
      apply (ReorgDropDead _ _ pi t (cc TShr l1 l0 bc)); [exact (cs_fp TShr l1 l0 _ _ _ Hf') | rewrite cc_dead; exact Had |].
      pose proof (cs_updates TShr l1 l0 _ _ _ _ Hu') as Hu2; rewrite cv_bot, <- (cc_view TShr l1 l0) in Hu2; exact Hu2.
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
      apply (rs_lift _ {| frames := pf; anons := res ++ pa; abs := hd ++ tl' |} l0 l1 T u _ Hw' Hin Hf' Hu0 Hnu Hm').
      * unfold cs; cbn [frames anons abs]; rewrite !map_app; cbn [map].
        exact (ReorgEndAbstraction _ _ _ _ _ _ (cs_end_abs TShr l1 l0 _ _ He)).
      * unfold add_abs; cbn [frames anons abs]; rewrite <- app_assoc; reflexivity.
Qed.

Lemma replace_collapse l0 l1 T feas bs bs' o o' : l0 <> l1 -> replace_entries_at feas bs bs' o o' ->
  Forall (eq (BShared l0 T)) bs -> Forall (eq (BShared l1 T)) bs' ->
  cs TShr l1 l0 o' = cs TShr l1 l0 o /\ Permutation (state_eps o' ++ flat_map (entry_eps val_eps) bs) (state_eps o ++ flat_map (entry_eps val_eps) bs').
Proof.
  intros Hne; induction 1 as [o | feas bs bs' fea b b' o o1 o2 Hr IH Hb Hu]; intros Hbs Hbs'.
  - split; [reflexivity | rewrite !app_nil_r; reflexivity].
  - inversion Hbs as [| ? ? <- Hbs0]; inversion Hbs' as [| ? ? <- Hbs0']; subst.
    destruct (IH Hbs0 Hbs0') as [IH1 IH2]; split.
    + pose proof (cs_updates_entry TShr l1 l0 _ _ _ _ Hu) as Hc; cbn [ce clk] in Hc; rewrite cl_same in Hc.
      pose proof (cs_fea TShr l1 l0 _ _ _ Hb) as Hc'; cbn [ce clk] in Hc'; rewrite cl_other in Hc' by exact Hne.
      destruct fea as [va [d q]].
      apply (state_updates_entry_label _ _ (BShared l0 T) l0 _ Hc') in Hc.
      change (fea_path (va, (d, q))) with (va, d) in Hc; change (fea_vp (va, (d, q))) with q in Hc.
      rewrite (relabel_same (va, d) q _ _ _ Hc' eq_refl) in Hc; rewrite Hc; exact IH1.
    + pose proof (state_updates_entry_eps_at _ _ _ _ _ Hu Hb) as HQ; cbn [flat_map entry_eps] in *; perm_solve.
Qed.

Lemma replace_fl l0 u l T feas bs bs' o o' : replace_entries_at feas bs bs' o o' -> Forall (eq (BShared l T)) bs' ->
  sall (fl l0 u) o -> sall (fl l0 u) o'.
Proof.
  induction 1 as [o | feas bs bs' fea b b' o o1 o2 Hr IH _ Hu]; intros Hn Ho; [exact Ho |].
  inversion Hn as [| ? ? <- Hn0]; subst; apply (entry_not_mut_fl _ _ _ _ _ _ Hu (IH Hn0 Ho)); intros l' v' E; discriminate E.
Qed.

Lemma reborrow_shared_answers n l0 l1 v o o' :
  state_wf o -> ~ state_contains_loc l1 o -> no_bottoms v -> no_mut_loans v -> no_borrows v -> state_contains (VShrLoan l0 v) o ->
  replace_entries (repeat (BShared l0 (ty_of v)) n) (repeat (BShared l1 (ty_of v)) n) o o' ->
  answers o (push_abs [VBorrow (ty_of v) (SingleBorrow VPEpsilon (BShared l0 (ty_of v))); VShrLoan l1 (strip_outer_loans v)] o').
Proof.
  intros Hw Hf Hb Hm Hn Hc Hr.
  set (A := rsA l0 l1 (ty_of v) (strip_outer_loans v)).
  assert (Hle : le_sharp o (add_abs A o')).
  { eapply rt_trans; [apply rt_step; exact (LeReborrowSharedBorrow n l0 l1 v o o' Hf Hb Hm Hn Hc Hr) | apply rt_step, LePermAbs, Permutation_cons_append]. }
  pose proof (state_eps_fresh _ _ Hf) as Hfr; destruct Hc as [fp0 Hf0].
  assert (Hin0 : In (ELoan TShr l0) (state_eps o)) by exact (at_state_eps _ _ _ (ELoan TShr l0) Hf0 (IsShrLoan_ _ _)).
  assert (Hne : l0 <> l1) by (intros ->; exact (Hfr _ Hin0 eq_refl)).
  destruct Hr as [feas Hr].
  assert (Hrep : Forall (eq (BShared l0 (ty_of v))) (repeat (BShared l0 (ty_of v)) n) /\ Forall (eq (BShared l1 (ty_of v))) (repeat (BShared l1 (ty_of v)) n))
    by (split; apply Forall_forall; intros x Hx; apply repeat_spec in Hx; exact (eq_sym Hx)).
  destruct (replace_collapse _ _ _ _ _ _ _ _ Hne Hr (proj1 Hrep) (proj2 Hrep)) as [Ecs HP].
  assert (Hfl : sall (fl l0 (strip_outer_loans v)) o).
  { intros w Hw0 d y Hd; destruct (state_vals_va _ _ Hw0) as [va Hva].
    rewrite (shr_loan_unique o (va, d) fp0 l0 y v (own_of_wf _ Hw) (ex_intro _ w (conj Hva Hd)) Hf0); exact (frz_of _ Hb Hm Hn). }
  pose proof (replace_fl l0 (strip_outer_loans v) _ _ _ _ _ _ _ Hr (proj2 Hrep) Hfl) as Hfl'.
  assert (HR : rs_rel o (add_abs A o')).
  { exists o', l0, l1, (ty_of v), (strip_outer_loans v); split; [reflexivity | split; [| split; [exact (le_sharp_state_wf _ _ Hle Hw) | split; [| split; [| split; [apply strip_outer_loans_eps; assumption | apply nbr_strip_outer_loans; assumption]]]]]].
    - rewrite Ecs; symmetry; apply cs_id; intro Hi; exact (Hfr _ Hi eq_refl).
    - pose proof (Permutation_in _ (Permutation_sym HP) (in_or_app _ _ _ (or_introl Hin0))) as Hi.
      apply in_app_or in Hi as [Hi | Hi]; [exact Hi |]; exfalso; rewrite repeat_shr_eps in Hi; apply repeat_spec in Hi; discriminate Hi.
    - apply sall_add_abs; [exact Hfl' |]; intros e [<- | [<- | []]].
      + apply (fl_borrow l0 (strip_outer_loans v)); intros q l v' Hq; inversion Hq.
      + apply (fl_shr_loan l0 (strip_outer_loans v)); [intro E; exfalso; exact (Hne (eq_sym E)) |].
        intros d y Hd; exfalso; exact (noeps_loan _ _ TShr l0 ltac:(apply (strip_outer_loans_eps v); assumption) (ex_intro _ _ (conj Hd (IsShrLoan_ _ _)))). }
  apply (answers_trans _ _ _ (rule_answers rs_rel rs_le rs_step _ _ HR)).
  intro out; apply padded_runs; eexists; split; [apply pad_refl |].
  destruct o' as [fr an ab]; apply reorder_abs, Permutation_sym, Permutation_cons_append.
Qed.
