(*! [LeMergeAbs] answers every reorganisation run.  The left side keeps the
    two abstractions [L0] and [L1]; the right side has their merge [R].  Up
    to the order inside each abstraction, [L0] is the cancelled mutable
    loans, the pending shared loans and [R0]; [L1] is the cancelled
    borrows, the dropped shared borrows and [R1]; [R] is [R0 ++ R1].
    A shared loan whose borrow the merge dropped may end on the right
    and not on the left: it is pending, and its label is gone from the right.
    When [R] ends, the left ends [L1], the cancelled and dropped borrows,
    the pending loans, then [L0], and keeps the bottoms they leave as
    padding. *)

From Stdlib Require Import List Arith Lia Relations.Relation_Operators Permutation.
Require Import Mechanization.semantics.vanilla.combined.PlusSemantics.
Require Import Mechanization.semantics.vanilla.combined.data.State Mechanization.semantics.vanilla.combined.PlusSemantics.
Require Import Mechanization.semantics.vanilla.symbolic.data.Values.
Require Import Mechanization.syntax.vanilla.Syntax Mechanization.semantics.common.operations.CommonOperations Mechanization.semantics.vanilla.common.operations.VanillaOperations.
Require Import Mechanization.semantics.common.data.Base Mechanization.proofs.common.lib Mechanization.proofs.common.operations.CommonOperations.
Require Import Mechanization.proofs.vanilla.spec.StateWF.
Require Import Mechanization.proofs.vanilla.combined.PlusSemantics.
Require Import Mechanization.proofs.vanilla.symbolic.operations.ValueOperations.
Require Import Mechanization.proofs.vanilla.invariants.StateWFPreservation.
Require Import Mechanization.proofs.vanilla.invariants.Endpoints.
Require Import Mechanization.proofs.vanilla.simulation.reorg.ReorgReorder.
Require Import Mechanization.proofs.vanilla.simulation.reorg.ReorgMove.
Require Import Mechanization.proofs.vanilla.simulation.reorg.ReorgReborrowMut.
Require Import Mechanization.proofs.vanilla.simulation.reorg.ReorgReborrowShared.
Require Import Mechanization.proofs.vanilla.simulation.reorg.ReorgToAbs.
Require Import Mechanization.proofs.vanilla.simulation.reorg.ReorgLeftJunk.
Import ListNotations.

Definition mloan (x : loc * ty) : val := VMutLoan (fst x) (snd x).
Definition mrefI (x : loc * ty) : val := VMutBor (fst x) (VIgnored (snd x)).
Definition sloan (x : loc * val) : val := VShrLoan (fst x) (snd x).
Definition sref (x : loc * ty) : val := shr_ref (fst x) (snd x).

Lemma merge_build Mc Sd P R1 : (forall x, In x Sd -> exists w, In (VShrLoan (fst x) w) P) ->
  SymbolicSemantics.merge_abs (map mloan Mc ++ P) (map mrefI Mc ++ map sref Sd ++ R1) (P ++ R1).
Proof.
  intro HS; induction Mc as [| [l t] Mc IH]; cbn [map app].
  - induction Sd as [| x Sd IHS]; cbn [map app]; [apply SymbolicSemantics.MergeAbsUnion |].
    destruct (HS x (or_introl eq_refl)) as (w & Hw).
    exact (SymbolicSemantics.MergeAbsShared _ w _ _ _ _ Hw (IHS (fun y Hy => HS y (or_intror Hy)))).
  - exact (SymbolicSemantics.MergeAbsMut l t _ _ _ IH).
Qed.

Lemma reorder_second fr an a b b' tl : Permutation b b' ->
  reorder {| frames := fr; anons := an; abs := a :: b :: tl |} {| frames := fr; anons := an; abs := a :: b' :: tl |}.
Proof.
  intro H; eapply rt_trans; [apply reorder_abs, perm_swap |].
  eapply rt_trans; [apply reorder_in_abs, H |]; apply reorder_abs, perm_swap.
Qed.

Lemma end_pending fr an tl Pd Q :
  Forall (fun x => val_has_no_locs (snd x)) Pd -> NoDup (map fst Pd) ->
  (forall x, In x Pd -> ~ In (fst x) (map ep_label (state_eps {| frames := fr; anons := an; abs := Q :: tl |}))) ->
  le_sharp {| frames := fr; anons := an; abs := (map sloan Pd ++ Q) :: tl |} {| frames := fr; anons := an; abs := Q :: tl |}.
Proof.
  induction Pd as [| [l w] Pd IH]; intros Hn Hd Hl; [apply rt_refl |].
  inversion Hn as [| ? ? Hw Hn']; inversion Hd as [| ? ? Hnl Hd']; subst; cbn [map app fst snd] in *.
  eapply rt_trans; [| apply IH; [exact Hn' | exact Hd' | intros x Hx; exact (Hl x (or_intror Hx))]].
  apply rt_step; apply (LeEndSharedLoan _ _ (InAbs 0 0, []) l w).
  - left; exists 0, 0; reflexivity.
  - exact (GiveBackAbs w (VShrLoan l w) fr an [] [] (map sloan Pd ++ Q) tl Hw).
  - intro Hc; apply scl_eps in Hc; rewrite state_eps_parts in Hc; cbn [concat] in Hc.
    rewrite !flat_map_app, !map_app, !in_app_iff in Hc.
    assert (Hpd : forall y, In y Pd -> val_eps (sloan y) = [ELoan TShr (fst y) (ty_of (snd y))])
      by (intros y Hy; cbn; rewrite (no_locs_eps _ (proj1 (Forall_forall _ _) Hn' y Hy)); reflexivity).
    assert (HnP : ~ In l (map ep_label (flat_map val_eps (map sloan Pd)))).
    { intro Hc'; apply in_map_iff in Hc' as (e & El & He); apply in_flat_map in He as (y & Hy & He); apply in_map_iff in Hy as (z & <- & Hz).
      rewrite (Hpd z Hz) in He; destruct He as [<- | []]; cbn in El; apply Hnl; apply in_map_iff; exists z; split; [exact El | exact Hz]. }
    apply (Hl (l, w) (or_introl eq_refl)); cbn [fst]; rewrite state_eps_parts; cbn [concat]; rewrite !flat_map_app, !map_app, !in_app_iff; tauto.
Qed.

(** * The relation *)

Definition mg_rel (s m : state) : Prop :=
  exists p L0 L1 R Mc Sd Pd R0 R1,
    s = add_abss [L0; L1] p /\ m = add_abss [R] p /\
    Permutation L0 (map mloan Mc ++ map sloan Pd ++ R0) /\
    Permutation L1 (map mrefI Mc ++ map sref Sd ++ R1) /\
    Permutation R (R0 ++ R1) /\
    (forall x, In x Sd -> exists w, In (VShrLoan (fst x) w) (map sloan Pd ++ R0)) /\
    Forall (fun x => val_has_no_locs (snd x)) Pd /\ NoDup (map fst Pd) /\
    (forall x, In x Pd -> ~ In (fst x) (map ep_label (state_eps m))) /\
    state_wf s.

Lemma labels_perm es fs l : Permutation es fs -> In l (map ep_label es) -> In l (map ep_label fs).
Proof. intros Hp Hi; exact (Permutation_in _ (Permutation_map _ Hp) Hi). Qed.

Lemma mg_le s m : mg_rel s m -> le_sharp s m.
Proof.
  intros (p & L0 & L1 & R & Mc & Sd & Pd & R0 & R1 & -> & -> & H0 & H1 & HR & HS & Hn & Hd & Hl & _).
  destruct p as [fr an ab]; unfold add_abss; cbn [frames anons abs].
  eapply rt_trans; [apply reorder_le, reorder_abs, Permutation_app_comm |]; cbn [app].
  eapply rt_trans; [apply reorder_le, reorder_in_abs, H0 |].
  eapply rt_trans; [apply reorder_le, reorder_second, H1 |].
  eapply rt_trans; [apply rt_step, LeMergeAbs, merge_build, HS |].
  rewrite <- app_assoc; eapply rt_trans; [apply end_pending; [exact Hn | exact Hd |] |].
  - intros x Hx Hi; apply (Hl x Hx); unfold add_abss; cbn [frames anons abs].
    refine (labels_perm _ _ _ _ Hi); unfold state_eps, state_vals; cbn [frames anons abs concat].
    apply Permutation_flat_map, Permutation_app_head, Permutation_app_head; rewrite concat_app; cbn [concat]; rewrite app_nil_r.
    eapply perm_trans; [apply Permutation_app_comm | apply Permutation_app_head, Permutation_sym, HR].
  - eapply rt_trans; [apply reorder_le, reorder_in_abs, Permutation_sym, HR |]; apply reorder_le, reorder_abs.
    exact (Permutation_cons_append _ _).
Qed.

(** * Steps inside [p] *)

Lemma ab_up_updates A p fp w p' : state_updates fp p w p' -> state_updates fp (add_abss A p) w (add_abss A p').
Proof.
  intro Hu; apply state_updates_write in Hu as [(x & Hx & Ht) ->].
  apply state_updates_write; split; [exists x; split; [exact (ab_fp _ _ _ _ Hx) | exact Ht] |].
  destruct Hx as (y & Hg & _); unfold state_write, state_map; rewrite (ab_get_not _ _ _ (ab_valid _ _ _ Hg)), Hg.
  symmetry; apply ab_set; rewrite Hg; discriminate.
Qed.

Lemma ab_up_give_back A p fp u w p' : give_back fp u p w p' -> give_back fp u (add_abss A p) w (add_abss A p').
Proof.
  intro Hg; destruct Hg as [fp u o w0 o' Hn Hx Hu | w0 e FR an ahd ahd' atl abtl Hnl].
  - exact (GiveBackInPlace _ _ _ _ _ Hn (ab_fp _ _ _ _ Hx) (ab_up_updates _ _ _ _ _ Hu)).
  - unfold add_abss; cbn [frames anons abs]; rewrite <- !app_assoc; exact (GiveBackAbs _ _ _ _ _ _ _ _ Hnl).
Qed.

(** * Endpoints of the two sides *)

Lemma elem_loan_at e d x : elem_shape e -> dp_applies d e x -> is_loan x -> d = [] /\ x = e.
Proof.
  intros He Hd Hx; destruct He as [l t | l c Hc | l t | l c Hc].
  - inversion Hd; subst; split; reflexivity.
  - inversion Hd; subst; [split; reflexivity | exfalso; exact (nolocs_loan _ _ _ Hc ltac:(eassumption) Hx)].
  - inversion Hd; subst; destruct Hx as [(? & ? & E) | (? & ? & E)]; discriminate E.
  - inversion Hd; subst; [destruct Hx as [(? & ? & E) | (? & ? & E)]; discriminate E |].
    exfalso; exact (nolocs_loan _ _ _ Hc ltac:(eassumption) Hx).
Qed.

Definition mg_extra (Mc Sd : list (loc * ty)) (Pd : list (loc * val)) : list endpoint :=
  map (fun x => ELoan TMut (fst x) (snd x)) Mc ++ map (fun x => ELoan TShr (fst x) (ty_of (snd x))) Pd ++
  map (fun x => EBorrow TMut (fst x) (snd x)) Mc ++ map (fun x => EBorrow TShr (fst x) (snd x)) Sd.

Lemma fm_map {X : Type} (f : X -> val) (g : X -> endpoint) L : (forall x, In x L -> val_eps (f x) = [g x]) -> flat_map val_eps (map f L) = map g L.
Proof. induction L as [| x L IH]; intro H; [reflexivity | cbn; rewrite (H x (or_introl eq_refl)), IH; [reflexivity | intros y Hy; exact (H y (or_intror Hy))]]. Qed.

Lemma mg_eps p L0 L1 R Mc Sd Pd R0 R1 :
  Permutation L0 (map mloan Mc ++ map sloan Pd ++ R0) -> Permutation L1 (map mrefI Mc ++ map sref Sd ++ R1) -> Permutation R (R0 ++ R1) ->
  Forall (fun x => val_has_no_locs (snd x)) Pd ->
  Permutation (state_eps (add_abss [L0; L1] p)) (state_eps (add_abss [R] p) ++ mg_extra Mc Sd Pd).
Proof.
  intros H0 H1 HR Hn.
  eapply perm_trans; [apply ab_eps |]; eapply perm_trans; [| apply Permutation_app_tail, Permutation_sym, ab_eps].
  cbn [concat]; rewrite !app_nil_r, flat_map_app.
  pose proof (Permutation_flat_map val_eps H0) as P0; pose proof (Permutation_flat_map val_eps H1) as P1; pose proof (Permutation_flat_map val_eps HR) as PR.
  rewrite !flat_map_app in P0; rewrite !flat_map_app in P1; rewrite !flat_map_app in PR; unfold mg_extra.
  rewrite (fm_map mloan (fun x => ELoan TMut (fst x) (snd x))) in P0 by reflexivity.
  rewrite (fm_map sloan (fun x => ELoan TShr (fst x) (ty_of (snd x)))) in P0
    by (intros x Hx; cbn; rewrite (no_locs_eps _ (proj1 (Forall_forall _ _) Hn x Hx)); reflexivity).
  rewrite (fm_map mrefI (fun x => EBorrow TMut (fst x) (snd x))) in P1 by reflexivity.
  rewrite (fm_map sref (fun x => EBorrow TShr (fst x) (snd x))) in P1 by reflexivity.
  perm_solve.
Qed.

Lemma ab_gb A p j i X : gb_st (length (abs p) + j) i X (add_abss A p) = add_abss (list_set j (remove_nth i X) A) p.
Proof. unfold gb_st, add_abss; cbn [frames anons abs]; rewrite list_set_app_r; reflexivity. Qed.

Lemma ab_elem A p j X i e : nth_error A j = Some X -> nth_error X i = Some e -> fp_applies (InAbs (length (abs p) + j) i, []) (add_abss A p) e.
Proof.
  intros Hj Hi; exists e; split; [| constructor]; cbn [fst]; rewrite ab_get_tail.
  match goal with |- context [match ?t with _ => _ end] => replace t with (Some X) by (symmetry; exact Hj) end; exact Hi.
Qed.

Lemma ab_give_elem A p j X i e w : nth_error A j = Some X -> nth_error X i = Some e -> val_has_no_locs w ->
  give_back (InAbs (length (abs p) + j) i, []) e (add_abss A p) w (add_abss (list_set j (remove_nth i X) A) p).
Proof.
  intros Hj Hi Hw; rewrite <- ab_gb; apply (give_back_at _ _ _ _ e w); [| exact Hi | exact Hw].
  unfold add_abss; cbn [abs]; rewrite nth_error_app2, Nat.add_comm, Nat.add_sub by lia; exact Hj.
Qed.

Lemma pend_keep m m' (Pd : list (loc * val)) : env_reorg m m' -> (forall x, In x Pd -> ~ In (fst x) (map ep_label (state_eps m))) ->
  forall x, In x Pd -> ~ In (fst x) (map ep_label (state_eps m')).
Proof.
  intros Hr Hl x Hx Hi; destruct (env_reorg_eps _ _ Hr) as (D & HP & _); apply (Hl x Hx).
  apply in_map_iff in Hi as (e & El & He); apply in_map_iff; exists e; split; [exact El | apply (Permutation_in _ HP); apply in_or_app; left; exact He].
Qed.

Lemma loan_p_abs p R l w w' pi : own (state_eps (add_abss [R] p)) -> fp_applies pi p (VShrLoan l w) -> In (VShrLoan l w') R -> False.
Proof.
  intros Ho Hf Hi; destruct (own_perm _ _ (ab_eps [R] p) Ho) as [Hl _ _]; rewrite loan_labs_app in Hl.
  apply (NoDup_app_disjoint _ _ Hl l).
  - apply loan_labs_flat_map; exists TShr, (ty_of w); exact (at_state_eps _ _ _ (ELoan TShr l (ty_of w)) Hf eq_refl).
  - apply loan_labs_flat_map; exists TShr, (ty_of w'); apply in_flat_map; exists (VShrLoan l w'); split; [cbn; rewrite app_nil_r; exact Hi | left; reflexivity].
Qed.

Lemma perm_remove (L M : list val) e : Permutation L (e :: M) -> exists i, nth_error L i = Some e /\ Permutation (remove_nth i L) M.
Proof.
  intro H; destruct (In_nth_error L e (Permutation_in _ (Permutation_sym H) (or_introl eq_refl))) as (i & Hi).
  exists i; split; [exact Hi | exact (Permutation_cons_inv (perm_trans (Permutation_sym (remove_nth_perm _ _ _ Hi)) H))].
Qed.

Lemma pick (L : list val) e : In e L -> exists M, Permutation L (e :: M).
Proof. intro H; destruct (in_split _ _ H) as (a & b & ->); exists (a ++ b); apply Permutation_sym, Permutation_middle. Qed.

Lemma mg_intro p L0 L1 R Mc Sd Pd R0 R1 :
  Permutation L0 (map mloan Mc ++ map sloan Pd ++ R0) -> Permutation L1 (map mrefI Mc ++ map sref Sd ++ R1) -> Permutation R (R0 ++ R1) ->
  (forall x, In x Sd -> exists w, In (VShrLoan (fst x) w) (map sloan Pd ++ R0)) ->
  Forall (fun x => val_has_no_locs (snd x)) Pd -> NoDup (map fst Pd) ->
  (forall x, In x Pd -> ~ In (fst x) (map ep_label (state_eps (add_abss [R] p)))) ->
  state_wf (add_abss [L0; L1] p) -> mg_rel (add_abss [L0; L1] p) (add_abss [R] p).
Proof. intros; exists p, L0, L1, R, Mc, Sd, Pd, R0, R1; split; [reflexivity | split; [reflexivity | tauto]]. Qed.

(** * When the merge ends *)

Definition endf (e : val) : val :=
  match e with
  | VMutBor l c => VMutBor l (sym_of (ty_of c))
  | _ => e
  end.

Lemma end_elem_endf e e' : vanilla.symbolic.operations.ValueOperations.end_elem e e' -> e' = endf e.
Proof. destruct 1; reflexivity. Qed.

Definition endable (e : val) : Prop := exists e', vanilla.symbolic.operations.ValueOperations.end_elem e e'.

Lemma endable_endf L : Forall endable L -> Forall2 vanilla.symbolic.operations.ValueOperations.end_elem L (map endf L).
Proof. induction 1 as [| e L (e' & He) _ IH]; constructor; [rewrite <- (end_elem_endf _ _ He); exact He | exact IH]. Qed.

Lemma end_abs_endable L res : SymbolicSemantics.end_abstraction L res -> Forall endable L /\ res = map endf L.
Proof.
  induction 1 as [| e e' L res He _ [IH E]]; [split; [constructor | reflexivity] |].
  split; [constructor; [exists e'; exact He | exact IH] | cbn; rewrite <- (end_elem_endf _ _ He), E; reflexivity].
Qed.

Lemma endable_mrefI x : endable (mrefI x).
Proof. eexists; constructor; intros l Hc; inversion Hc as [? d ? sv Hd Hl]; subst; inversion Hd; subst; inversion Hl. Qed.

Lemma endable_sref x : endable (sref x).
Proof. eexists; constructor. Qed.

Definition msym (x : loc * ty) : val := VMutBor (fst x) (sym_of (snd x)).
Definition deadM (x : loc * ty) : val := VBot (TRef TMut (snd x)).
Definition deadS (x : loc * ty) : val := VBot (TRef TShr (snd x)).

Lemma ans_runs s s' t : runs s s' -> answers s' t -> answers s t.
Proof. intros R H out Ro; destruct (H _ Ro) as (r & Rr & Le); exists r; split; [exact (rt_trans _ _ _ _ _ R Rr) | exact Le]. Qed.

Lemma ans_reorder s s' t : reorder s s' -> answers s' t -> answers s t.
Proof. intros Ro H; apply (answers_trans _ s'); [intro out; apply padded_runs; exists s; split; [apply pad_refl | exact Ro] | exact H]. Qed.

Lemma junk_list fr an ab J : Forall val_has_no_locs J ->
  answers {| frames := fr; anons := an ++ J; abs := ab |} {| frames := fr; anons := an; abs := ab |}.
Proof.
  revert an; induction J as [| x J IH]; intros an HJ; [rewrite app_nil_r; apply answers_refl |].
  inversion HJ as [| ? ? Hx HJ']; subst.
  replace (an ++ x :: J) with ((an ++ [x]) ++ J) by (rewrite <- app_assoc; reflexivity).
  apply (answers_trans _ {| frames := fr; anons := an ++ [x]; abs := ab |}); [exact (IH _ HJ') |].
  exact (left_junk_answers x {| frames := fr; anons := an; abs := ab |} Hx).
Qed.

Lemma get_tail_abs fr an pb X i : state_get_va (InAbs (length pb) i) {| frames := fr; anons := an; abs := pb ++ [X] |} = nth_error X i.
Proof. cbn [state_get_va]; unfold get_abs; cbn [abs]; rewrite nth_error_app2, Nat.sub_diag by lia; reflexivity. Qed.

Lemma gb_tail fr an pb e X : gb_st (length pb) 0 (e :: X) {| frames := fr; anons := an; abs := pb ++ [e :: X] |} = {| frames := fr; anons := an; abs := pb ++ [X] |}.
Proof. unfold gb_st; cbn [frames anons abs remove_nth]; rewrite <- (Nat.add_0_r (length pb)), list_set_app_r; reflexivity. Qed.

Lemma give_tail fr an pb e X w : val_has_no_locs w ->
  give_back (InAbs (length pb) 0, []) e {| frames := fr; anons := an; abs := pb ++ [e :: X] |} w {| frames := fr; anons := an; abs := pb ++ [X] |}.
Proof.
  intro Hw; rewrite <- (gb_tail fr an pb e X); apply (give_back_at _ _ _ _ e w); [| reflexivity | exact Hw].
  cbn [abs]; rewrite nth_error_app2, Nat.sub_diag by lia; reflexivity.
Qed.

Lemma write_head fr D x Y ab w :
  state_write (Inanons (length D), []) {| frames := fr; anons := D ++ x :: Y; abs := ab |} w =
  {| frames := fr; anons := D ++ w :: Y; abs := ab |}.
Proof.
  unfold state_write, state_map; cbn [fst snd state_get_va anons]; rewrite nth_error_app2, Nat.sub_diag by lia; cbn [nth_error val_map state_set_fun anons].
  rewrite <- (Nat.add_0_r (length D)), list_set_app_r; reflexivity.
Qed.

Lemma fp_anon_head fr D x Y ab : fp_applies (Inanons (length D), []) {| frames := fr; anons := D ++ x :: Y; abs := ab |} x.
Proof. exists x; split; [apply nth_error_length | constructor]. Qed.

Lemma write_anon_head fr D x Y ab w : ty_of w = ty_of x ->
  state_updates (Inanons (length D), []) {| frames := fr; anons := D ++ x :: Y; abs := ab |} w {| frames := fr; anons := D ++ w :: Y; abs := ab |}.
Proof. intro Ht; apply state_updates_write; split; [exists x; split; [apply fp_anon_head | exact Ht] | symmetry; apply write_head]. Qed.

Lemma drain_mc fr Z pb W : forall Mc D,
  runs {| frames := fr; anons := D ++ map msym Mc ++ Z; abs := pb ++ [map mloan Mc ++ W] |}
       {| frames := fr; anons := D ++ map deadM Mc ++ Z; abs := pb ++ [W] |}.
Proof.
  induction Mc as [| [l t] Mc IH]; intro D; [apply rt_refl |]; cbn [map app].
  set (Y := map msym Mc ++ Z).
  eapply rt_trans; [apply rt_step | pose proof (IH (D ++ [deadM (l, t)])) as R; rewrite <- !app_assoc in R; exact R].
  apply (ReorgEndMutBor _ {| frames := fr; anons := D ++ deadM (l, t) :: Y; abs := pb ++ [mloan (l, t) :: map mloan Mc ++ W] |} _
           (Inanons (length D), []) (InAbs (length pb) 0, []) l (sym_of t) t).
  - intros [[] | []].
  - intros (r & i & E); discriminate E.
  - apply fp_anon_head.
  - split; intros (d & l' & x & Hd);
      [exact (nolocs_loan _ _ _ (sym_of_no_locs t) Hd (or_intror (ex_intro _ l' (ex_intro _ x eq_refl))))
      | exact (nolocs_loan _ _ _ (sym_of_no_locs t) Hd (or_introl (ex_intro _ l' (ex_intro _ x eq_refl))))].
  - rewrite ty_of_sym_of; apply write_anon_head; cbn; rewrite ty_of_sym_of; reflexivity.
  - exact (give_tail _ _ _ _ _ _ (sym_of_no_locs t)).
  - apply ty_of_sym_of.
Qed.

Lemma drain_sd fr Z pb W Sd : (forall x, In x Sd -> exists w, In (VShrLoan (fst x) w) W) -> forall D,
  runs {| frames := fr; anons := D ++ map sref Sd ++ Z; abs := pb ++ [W] |}
       {| frames := fr; anons := D ++ map deadS Sd ++ Z; abs := pb ++ [W] |}.
Proof.
  induction Sd as [| [l t] Sd IH]; intros HS D; [apply rt_refl |]; cbn [map app].
  set (Y := map sref Sd ++ Z).
  eapply rt_trans; [apply rt_step | pose proof (IH (fun x Hx => HS x (or_intror Hx)) (D ++ [deadS (l, t)])) as R; rewrite <- !app_assoc in R; exact R].
  destruct (HS (l, t) (or_introl eq_refl)) as (w & Hw); destruct (In_nth_error _ _ Hw) as (k & Hk).
  apply (ReorgEndShrBor _ _ (Inanons (length D), []) l t); [intros [[] | []] | intros (r & i & E); discriminate E | apply fp_anon_head | |].
  - apply (SCSL _ _ (InAbs (length pb) k, []) (VShrLoan l w)); [exists (VShrLoan l w); split; [cbn [fst]; rewrite get_tail_abs; exact Hk | constructor] | constructor].
  - apply write_anon_head; reflexivity.
Qed.

Lemma eps_pending fr Z pb Pd W : Forall (fun x => val_has_no_locs (snd x)) Pd ->
  Permutation (state_eps {| frames := fr; anons := Z; abs := pb ++ [map sloan Pd ++ W] |})
              (state_eps {| frames := fr; anons := Z; abs := pb ++ [W] |} ++ map (fun x => ELoan TShr (fst x) (ty_of (snd x))) Pd).
Proof.
  intro Hn; rewrite !state_eps_parts, !concat_app; cbn [concat]; rewrite !app_nil_r, !flat_map_app.
  rewrite (fm_map sloan (fun x => ELoan TShr (fst x) (ty_of (snd x)))) by (intros x Hx; cbn; rewrite (no_locs_eps _ (proj1 (Forall_forall _ _) Hn x Hx)); reflexivity).
  perm_solve.
Qed.

Lemma drain_pd fr Z pb W : forall Pd, Forall (fun x => val_has_no_locs (snd x)) Pd ->
  (forall x t, In x Pd -> ~ In (EBorrow TShr (fst x) t) (state_eps {| frames := fr; anons := Z; abs := pb ++ [W] |})) ->
  runs {| frames := fr; anons := Z; abs := pb ++ [map sloan Pd ++ W] |} {| frames := fr; anons := Z; abs := pb ++ [W] |}.
Proof.
  induction Pd as [| [l w] Pd IH]; intros Hn Hl; [apply rt_refl |]; inversion Hn as [| ? ? Hw Hn']; subst; cbn [map app].
  eapply rt_trans; [apply rt_step | exact (IH Hn' (fun x t Hx => Hl x t (or_intror Hx)))].
  apply (ReorgEndShrLoan l w (InAbs (length pb) 0, [])); [| exact (give_tail _ _ _ _ _ _ Hw)].
  intro Hc; apply eps_shr_bor in Hc as (t & Hc); apply (Hl (l, w) t (or_introl eq_refl)).
  apply (Permutation_in _ (eps_pending fr Z pb ((l, w) :: Pd) W Hn)) in Hc; apply in_app_or in Hc as [Hc | Hc]; [exact Hc |].
  exfalso; apply in_map_iff in Hc as (? & E & _); discriminate E.
Qed.

Lemma eps_endf e : endable e -> val_eps (endf e) = val_eps e.
Proof. intros (e' & He); rewrite <- (end_elem_endf _ _ He); exact (end_elem_eps _ _ He). Qed.

Lemma fm_endf L : Forall endable L -> flat_map val_eps (map endf L) = flat_map val_eps L.
Proof. induction 1 as [| e L He _ IH]; [reflexivity | cbn; rewrite eps_endf, IH by exact He; reflexivity]. Qed.

Lemma fm_deadM Mc : flat_map val_eps (map deadM Mc) = [].
Proof. induction Mc; [reflexivity | exact IHMc]. Qed.

Lemma fm_deadS Sd : flat_map val_eps (map deadS Sd) = [].
Proof. induction Sd; [reflexivity | exact IHSd]. Qed.

Lemma drained_labels pf pa pb R R0 R1 Mc Sd e : Permutation R (R0 ++ R1) -> Forall endable R1 ->
  In e (state_eps {| frames := pf; anons := map deadM Mc ++ map deadS Sd ++ map endf R1 ++ pa; abs := pb ++ [R0] |}) ->
  In e (state_eps (add_abss [R] {| frames := pf; anons := pa; abs := pb |})).
Proof.
  intros HR HE Hc; unfold add_abss in *; cbn [frames anons abs] in *.
  refine (Permutation_in _ _ Hc); rewrite !state_eps_parts, !concat_app; cbn [concat]; rewrite !app_nil_r, !flat_map_app, fm_deadM, fm_deadS, (fm_endf _ HE).
  pose proof (Permutation_flat_map val_eps HR) as PR; rewrite flat_map_app in PR; perm_solve.
Qed.

Lemma mg_escape pf pa pb L0 L1 R Mc Sd Pd R0 R1 res :
  Permutation L0 (map mloan Mc ++ map sloan Pd ++ R0) -> Permutation L1 (map mrefI Mc ++ map sref Sd ++ R1) -> Permutation R (R0 ++ R1) ->
  (forall x, In x Sd -> exists w, In (VShrLoan (fst x) w) (map sloan Pd ++ R0)) ->
  Forall (fun x => val_has_no_locs (snd x)) Pd ->
  (forall x, In x Pd -> ~ In (fst x) (map ep_label (state_eps (add_abss [R] {| frames := pf; anons := pa; abs := pb |})))) ->
  SymbolicSemantics.end_abstraction R res ->
  answers (add_abss [L0; L1] {| frames := pf; anons := pa; abs := pb |}) {| frames := pf; abs := pb ++ []; anons := res ++ pa |}.
Proof.
  intros H0 H1 HR HS Hn Hl He.
  destruct (end_abs_endable _ _ He) as [HeR ->].
  assert (HE01 : Forall endable (R0 ++ R1)) by (apply Forall_forall; intros e Hi; exact (proj1 (Forall_forall _ _) HeR e (Permutation_in _ (Permutation_sym HR) Hi))).
  apply Forall_app in HE01 as [HE0 HE1].
  assert (HL1 : Forall endable L1).
  { apply Forall_forall; intros e Hi; apply (Permutation_in _ H1) in Hi; rewrite !in_app_iff in Hi.
    destruct Hi as [Hi | [Hi | Hi]]; [apply in_map_iff in Hi as (x & <- & _); apply endable_mrefI | apply in_map_iff in Hi as (x & <- & _); apply endable_sref
      | exact (proj1 (Forall_forall _ _) HE1 e Hi)]. }
  replace (add_abss [L0; L1] {| frames := pf; anons := pa; abs := pb |}) with {| frames := pf; abs := (pb ++ [L0]) ++ [L1] ++ []; anons := pa |}
    by (unfold add_abss; cbn [frames anons abs]; rewrite <- app_assoc; reflexivity).
  apply (ans_runs _ {| frames := pf; abs := (pb ++ [L0]) ++ []; anons := map endf L1 ++ pa |}); [apply rt_step, ReorgEndAbstraction, endable_endf, HL1 |].
  set (Z1 := map sref Sd ++ map endf R1 ++ pa).
  apply (ans_reorder _ {| frames := pf; anons := map msym Mc ++ Z1; abs := pb ++ [map mloan Mc ++ map sloan Pd ++ R0] |}).
  { assert (EL1 : Permutation (map endf L1) (map msym Mc ++ map sref Sd ++ map endf R1)).
    { eapply perm_trans; [apply Permutation_map, H1 |]; rewrite !map_app, !map_map; apply Permutation_refl'.
      rewrite (map_ext (fun x => endf (mrefI x)) msym) by (intros [l t]; reflexivity).
      rewrite (map_ext (fun x => endf (sref x)) sref) by (intros [l t]; reflexivity); reflexivity. }
    eapply rt_trans; [apply reorder_anons; eapply perm_trans; [apply Permutation_app_tail, EL1 | unfold Z1; rewrite <- !app_assoc; apply Permutation_refl] |].
    rewrite app_nil_r; eapply rt_trans; [apply reorder_abs, Permutation_sym, Permutation_cons_append |].
    eapply rt_trans; [apply reorder_in_abs, H0 |]; apply reorder_abs, Permutation_cons_append. }
  apply (ans_runs _ {| frames := pf; anons := map deadM Mc ++ map deadS Sd ++ map endf R1 ++ pa; abs := pb ++ [R0] |}).
  { eapply rt_trans; [exact (drain_mc pf Z1 pb (map sloan Pd ++ R0) Mc []) |]; cbn [app]; unfold Z1.
    eapply rt_trans; [exact (drain_sd pf (map endf R1 ++ pa) pb (map sloan Pd ++ R0) Sd HS (map deadM Mc)) |].
    apply drain_pd; [exact Hn |].
    intros x t Hx Hc; apply (Hl x Hx); apply in_map_iff; exists (EBorrow TShr (fst x) t); split; [reflexivity |].
    exact (drained_labels _ _ _ _ _ _ _ _ _ HR HE1 Hc). }
  apply (ans_runs _ {| frames := pf; abs := pb ++ []; anons := map endf R0 ++ map deadM Mc ++ map deadS Sd ++ map endf R1 ++ pa |}).
  { change {| frames := pf; anons := map deadM Mc ++ map deadS Sd ++ map endf R1 ++ pa; abs := pb ++ [R0] |}
      with {| frames := pf; abs := pb ++ [R0] ++ []; anons := map deadM Mc ++ map deadS Sd ++ map endf R1 ++ pa |}.
    apply rt_step, ReorgEndAbstraction, endable_endf, HE0. }
  apply (ans_reorder _ {| frames := pf; abs := pb ++ []; anons := (map endf R ++ pa) ++ (map deadM Mc ++ map deadS Sd) |}).
  { apply reorder_anons; pose proof (Permutation_map endf HR) as PR; rewrite map_app in PR.
    eapply perm_trans; [apply Permutation_app_head; rewrite (app_assoc (map deadM Mc) (map deadS Sd)); apply Permutation_app_comm |].
    rewrite (app_assoc (map endf R0)), (app_assoc (map endf R0)); apply Permutation_app_tail, Permutation_app_tail, Permutation_sym, PR. }
  apply junk_list; apply Forall_app; split; apply Forall_forall; intros y Hy; apply in_map_iff in Hy as ([l t] & <- & _); apply bot_has_no_locs.
Qed.

Lemma mg_step s m m' : mg_rel s m -> env_reorg m m' ->
  exists s', runs s s' /\ ((exists m'', mg_rel s' m'' /\ padded_star m'' m') \/ answers s' m').
Proof.
  intros (p & L0 & L1 & R & Mc & Sd & Pd & R0 & R1 & -> & -> & H0 & H1 & HR & HS & Hn & Hd & Hl & Hw) Hm.
  pose proof (mg_intro _ _ _ _ _ _ _ _ _ H0 H1 HR HS Hn Hd Hl Hw) as Hrel.
  pose proof (le_sharp_state_wf _ _ (mg_le _ _ Hrel) Hw) as HwM.
  pose proof (mg_eps p _ _ _ _ _ _ _ _ H0 H1 HR Hn) as HE.
  assert (F1 : forall l, state_contains_shr_bor l (add_abss [L0; L1] p) -> state_contains_shr_bor l (add_abss [R] p) \/ exists x, In x Sd /\ fst x = l).
  { intros l Hc; apply eps_shr_bor in Hc as (t & Hc); apply (Permutation_in _ HE), in_app_or in Hc as [Hc | Hc]; [left; apply eps_shr_bor; exists t; exact Hc | right].
    unfold mg_extra in Hc; rewrite !in_app_iff, !in_map_iff in Hc.
    destruct Hc as [(x & E & _) | [(x & E & _) | [(x & E & _) | (x & E & Hx)]]]; try discriminate E; injection E as E _; exists x; split; assumption. }
  assert (F2 : forall l, state_contains_shr_loan l (add_abss [R] p) -> state_contains_shr_loan l (add_abss [L0; L1] p)).
  { intros l Hc; apply eps_shr_loan in Hc as (t & Hc); apply eps_shr_loan; exists t; apply (Permutation_in _ (Permutation_sym HE)), in_or_app; left; exact Hc. }
  assert (Hsame : forall p', env_reorg (add_abss [L0; L1] p) (add_abss [L0; L1] p') -> env_reorg (add_abss [R] p) (add_abss [R] p') ->
            exists s', runs (add_abss [L0; L1] p) s' /\ ((exists m'', mg_rel s' m'' /\ padded_star m'' (add_abss [R] p')) \/ answers s' (add_abss [R] p'))).
  { intros p' Hs Hm'; exists (add_abss [L0; L1] p'); split; [apply rt_step; exact Hs |]; left; exists (add_abss [R] p'); split; [| apply rt_refl].
    exact (mg_intro _ _ _ _ _ _ _ _ _ H0 H1 HR HS Hn Hd (pend_keep _ _ _ Hm' Hl) (env_reorg_state_wf _ _ Hs Hw)). }
  pose proof Hm as Hm0; remember (add_abss [R] p) as m eqn:Em.
  destruct Hm as [l w pi o o' Hnb Hg | o o' fp l t Hnbv Hna Hf Hlo Hu
                 | o o1 o2 fp owner l w t' Hnbv Hna Hf Hnl Hu Hg Hty
                 | x res hd tl an fr He].
  (* ReorgEndShrLoan *)
  - pose proof (give_back_applies _ _ _ _ _ Hg) as Hf.
    subst o; destruct (ab_fp_inv _ _ _ _ Hf) as [(j & i & X & e & Epi & Hj & Hi & Hde) | [Hne Hf']].
    + destruct j as [| j]; [| destruct j; discriminate Hj]; injection Hj as <-.
      destruct (elem_loan_at _ _ _ (wf_abs _ HwM R e ltac:(unfold add_abss; cbn [abs]; apply in_or_app; right; left; reflexivity) (nth_error_In _ _ Hi)) Hde
                  (or_introl (ex_intro _ l (ex_intro _ w eq_refl)))) as [Ed <-].
      destruct pi as [va d]; cbn [fst snd] in Epi, Ed; subst va d; rewrite Nat.add_0_r in *.
      destruct (ab_give_back_tail [R] p 0 i (VShrLoan l w) w o') as (X1 & Hj1 & Hi1 & Hw0 & ->); [rewrite Nat.add_0_r; exact Hg |].
      injection Hj1 as <-; cbn [list_set] in *.
      pose proof (remove_nth_perm _ _ _ Hi) as PRi.
      assert (HeR : In (VShrLoan l w) (R0 ++ R1)) by exact (Permutation_in _ HR (nth_error_In _ _ Hi)).
      assert (Hlm : In l (map ep_label (state_eps (add_abss [R] p))))
        by (apply in_map_iff; exists (ELoan TShr l (ty_of w)); split; [reflexivity | exact (at_state_eps _ _ _ (ELoan TShr l (ty_of w)) Hf eq_refl)]).
      assert (HnPd : ~ In l (map fst Pd)) by (intro Hc; apply in_map_iff in Hc as (y & Ey & Hy); apply (Hl y Hy); rewrite Ey; exact Hlm).
      destruct (in_dec Nat.eq_dec l (map fst Sd)) as [HSd | HSd].
      * (* pending *)
        apply in_map_iff in HSd as (x & Ex & Hx); destruct (HS x Hx) as (w' & Hw'); rewrite Ex in Hw'.
        apply in_app_or in Hw' as [Hw' | Hw']; [exfalso; apply in_map_iff in Hw' as (y & Ey & Hy); unfold sloan in Ey; injection Ey as Ey _; apply HnPd; apply in_map_iff; exists y; split; assumption |].
        assert (Ew : w' = w).
        { destruct (In_nth_error R (VShrLoan l w') (Permutation_in _ (Permutation_sym HR) (in_or_app _ _ _ (or_introl Hw')))) as (i' & Hi').
          exact (shr_loan_unique _ _ _ _ _ _ (own_of_wf _ HwM) (ab_elem [R] p 0 R i' _ eq_refl Hi') Hf). }
        subst w'; destruct (pick _ _ Hw') as (R0r & PR0).
        exists (add_abss [L0; L1] p); split; [apply rt_refl | left]; exists (add_abss [remove_nth i R] p); split; [| apply rt_refl].
        apply (mg_intro p L0 L1 (remove_nth i R) Mc Sd ((l, w) :: Pd) R0r R1); [| exact H1 | | | | | | exact Hw].
        -- eapply perm_trans; [exact H0 |]; cbn [map app]; apply Permutation_app_head.
           eapply perm_trans; [apply Permutation_app_head, PR0 |]; apply Permutation_sym, Permutation_middle.
        -- apply Permutation_cons_inv with (a := VShrLoan l w); eapply perm_trans; [apply Permutation_sym, PRi |].
           eapply perm_trans; [exact HR |]; exact (Permutation_app_tail _ PR0).
        -- intros y Hy; destruct (HS y Hy) as (w2 & Hw2); exists w2.
           apply in_app_or in Hw2 as [Hw2 | Hw2]; cbn [map app]; [right; apply in_or_app; left; exact Hw2 |].
           apply (Permutation_in _ PR0) in Hw2 as [E | Hw2]; [left; rewrite <- E; reflexivity | right; apply in_or_app; right; exact Hw2].
        -- constructor; [exact Hw0 | exact Hn].
        -- constructor; [exact HnPd | exact Hd].
        -- intros y [<- | Hy]; [| exact (pend_keep _ _ _ Hm0 Hl y Hy)]; cbn [fst]; intro Hc.
           pose proof (give_back_eps _ _ _ _ _ Hg) as HP; cbn [val_eps] in HP; rewrite (no_locs_eps _ Hw0), app_nil_r in HP.
           destruct (own_of_wf _ HwM) as [Ol Ok _].
           apply in_map_iff in Hc as (ep & El & Hep).
           destruct ep as [k l2 t2 | [|] l2 t2]; cbn [ep_label] in El; subst l2.
           ++ unfold loan_labs in Ol; pose proof (Permutation_NoDup (Permutation_flat_map _ (Permutation_sym HP)) Ol) as Ol'.
              rewrite flat_map_app in Ol'; cbn in Ol'.
              apply (NoDup_app_disjoint _ _ Ol' l); [exact (proj2 (loan_labs_flat_map _ _) (ex_intro _ k (ex_intro _ t2 Hep))) | left; reflexivity].
           ++ assert (Hl2 : In (ELoan TShr l (ty_of w)) (state_eps (add_abss [R] p))) by (apply (Permutation_in _ HP); apply in_or_app; right; left; reflexivity).
              assert (E := Ok (EBorrow TMut l t2) (ELoan TShr l (ty_of w)) (Permutation_in _ HP (in_or_app _ _ _ (or_introl Hep))) Hl2 eq_refl); discriminate E.
           ++ exact (Hnb (proj2 (eps_shr_bor _ _) (ex_intro _ t2 (Permutation_in _ HP (in_or_app _ _ _ (or_introl Hep)))))).
      * (* the left ends the same loan *)
        assert (Hnb' : ~ state_contains_shr_bor l (add_abss [L0; L1] p))
          by (intro Hc; destruct (F1 _ Hc) as [Hc' | (x & Hx & Ex)]; [exact (Hnb Hc') | apply HSd; apply in_map_iff; exists x; split; assumption]).
        apply in_app_or in HeR as [HeR | HeR]; destruct (pick _ _ HeR) as (Rr & PRr).
        -- destruct (perm_remove L0 (map mloan Mc ++ map sloan Pd ++ Rr) (VShrLoan l w)) as (i0 & Hi0 & PL0).
           { eapply perm_trans; [exact H0 |]; eapply perm_trans; [do 2 apply Permutation_app_head; exact PRr |].
             rewrite app_assoc; apply Permutation_sym; rewrite app_assoc; apply Permutation_middle. }
           exists (add_abss [remove_nth i0 L0; L1] p); split.
           ++ apply rt_step; apply (ReorgEndShrLoan l w (InAbs (length (abs p) + 0) i0, []) _ _ Hnb').
              exact (ab_give_elem [L0; L1] p 0 L0 i0 _ w eq_refl Hi0 Hw0).
           ++ left; exists (add_abss [remove_nth i R] p); split; [| apply rt_refl].
              apply (mg_intro p _ L1 _ Mc Sd Pd Rr R1 PL0 H1); [| | exact Hn | exact Hd | exact (pend_keep _ _ _ Hm0 Hl) |].
              ** apply Permutation_cons_inv with (a := VShrLoan l w); eapply perm_trans; [apply Permutation_sym, PRi |].
                 eapply perm_trans; [exact HR |]; exact (Permutation_app_tail _ PRr).
              ** intros y Hy; destruct (HS y Hy) as (w2 & Hw2); exists w2; apply in_app_or in Hw2 as [Hw2 | Hw2]; [apply in_or_app; left; exact Hw2 |].
                 apply (Permutation_in _ PRr) in Hw2 as [E | Hw2]; [| apply in_or_app; right; exact Hw2].
                 exfalso; injection E as E _; apply HSd; apply in_map_iff; exists y; split; [symmetry; exact E | exact Hy].
              ** refine (env_reorg_state_wf _ _ _ Hw); apply (ReorgEndShrLoan l w (InAbs (length (abs p) + 0) i0, []) _ _ Hnb').
                 exact (ab_give_elem [L0; L1] p 0 L0 i0 _ w eq_refl Hi0 Hw0).
        -- destruct (perm_remove L1 (map mrefI Mc ++ map sref Sd ++ Rr) (VShrLoan l w)) as (i0 & Hi0 & PL1).
           { eapply perm_trans; [exact H1 |]; eapply perm_trans; [do 2 apply Permutation_app_head; exact PRr |].
             rewrite app_assoc; apply Permutation_sym; rewrite app_assoc; apply Permutation_middle. }
           exists (add_abss [L0; remove_nth i0 L1] p); split.
           ++ apply rt_step; apply (ReorgEndShrLoan l w (InAbs (length (abs p) + 1) i0, []) _ _ Hnb').
              exact (ab_give_elem [L0; L1] p 1 L1 i0 _ w eq_refl Hi0 Hw0).
           ++ left; exists (add_abss [remove_nth i R] p); split; [| apply rt_refl].
              apply (mg_intro p L0 _ _ Mc Sd Pd R0 Rr H0 PL1); [| exact HS | exact Hn | exact Hd | exact (pend_keep _ _ _ Hm0 Hl) |].
              ** apply Permutation_cons_inv with (a := VShrLoan l w); eapply perm_trans; [apply Permutation_sym, PRi |].
                 eapply perm_trans; [exact HR |]; eapply perm_trans; [exact (Permutation_app_head _ PRr) |]; apply Permutation_sym, Permutation_middle.
              ** refine (env_reorg_state_wf _ _ _ Hw); apply (ReorgEndShrLoan l w (InAbs (length (abs p) + 1) i0, []) _ _ Hnb').
                 exact (ab_give_elem [L0; L1] p 1 L1 i0 _ w eq_refl Hi0 Hw0).
    + destruct (ab_give_back _ _ _ _ _ _ Hne Hg) as (p' & Hg' & ->).
      apply Hsame; [| exact Hm0].
      apply (ReorgEndShrLoan l w pi _ _); [| exact (ab_up_give_back _ _ _ _ _ _ Hg')].
      intro Hc; destruct (F1 _ Hc) as [Hc' | (x & Hx & <-)]; [exact (Hnb Hc') |].
      destruct (HS x Hx) as (w' & Hw'); apply in_app_or in Hw' as [Hw' | Hw'].
      * apply in_map_iff in Hw' as (y & Ey & Hy); unfold sloan in Ey; injection Ey as Ey Ew.
        apply (Hl y Hy); rewrite Ey; apply in_map_iff; exists (ELoan TShr (fst x) (ty_of w)); split; [reflexivity |].
        exact (at_state_eps _ _ _ (ELoan TShr _ (ty_of w)) (ab_fp _ _ _ _ Hf') eq_refl).
      * exact (loan_p_abs _ _ _ _ _ _ (own_of_wf _ HwM) Hf' (Permutation_in _ (Permutation_sym HR) (in_or_app _ _ _ (or_introl Hw')))).
  (* ReorgEndShrBor *)
  - subst o; destruct (ab_fp_inv _ _ _ _ Hf) as [(j & i & X & e & Epi & _) | [Hne Hf']]; [exfalso; apply Hna; exists (length (abs p) + j), i; exact Epi |].
    destruct (ab_updates _ _ _ _ _ Hne Hu) as (p' & Hu' & ->).
    apply Hsame; [| exact Hm0].
    exact (ReorgEndShrBor _ _ fp l t Hnbv Hna (ab_fp _ _ _ _ Hf') (F2 _ Hlo) (ab_up_updates _ _ _ _ _ Hu')).
  (* ReorgEndMutBor *)
  - subst o; destruct (ab_fp_inv _ _ _ _ Hf) as [(j & i & X & e & Epi & _) | [Hne Hf']]; [exfalso; apply Hna; exists (length (abs p) + j), i; exact Epi |].
    destruct (ab_updates _ _ _ _ _ Hne Hu) as (p2 & Hu' & ->).
    destruct (ab_fp_inv _ _ _ _ (give_back_applies _ _ _ _ _ Hg)) as [(j & i & X & e & Eo & Hj & Hi & Hde) | [Hneo Ho']].
    + destruct j as [| j]; [| destruct j; discriminate Hj]; injection Hj as <-.
      destruct (elem_loan_at _ _ _ (wf_abs _ HwM R e ltac:(unfold add_abss; cbn [abs]; apply in_or_app; right; left; reflexivity) (nth_error_In _ _ Hi)) Hde
                  (or_intror (ex_intro _ l (ex_intro _ t' eq_refl)))) as [Ed <-].
      destruct owner as [va d]; cbn [fst snd] in Eo, Ed; subst va d; rewrite Nat.add_0_r in *.
      destruct (ab_give_back_tail [R] p2 0 i (VMutLoan l t') w o2) as (X1 & Hj1 & Hi1 & Hw0 & ->); [rewrite Nat.add_0_r; exact Hg |].
      injection Hj1 as <-; cbn [list_set] in *.
      pose proof (remove_nth_perm _ _ _ Hi) as PRi.
      assert (HeR : In (VMutLoan l t') (R0 ++ R1)) by exact (Permutation_in _ HR (nth_error_In _ _ Hi)).
      apply in_app_or in HeR as [HeR | HeR]; destruct (pick _ _ HeR) as (Rr & PRr).
      * destruct (perm_remove L0 (map mloan Mc ++ map sloan Pd ++ Rr) (VMutLoan l t')) as (i0 & Hi0 & PL0).
        { eapply perm_trans; [exact H0 |]; eapply perm_trans; [do 2 apply Permutation_app_head; exact PRr |].
          rewrite app_assoc; apply Permutation_sym; rewrite app_assoc; apply Permutation_middle. }
        assert (Hs : env_reorg (add_abss [L0; L1] p) (add_abss [remove_nth i0 L0; L1] p2)).
        { exact (ReorgEndMutBor _ (add_abss [L0; L1] p2) _ fp (InAbs (length (abs p2) + 0) i0, []) l w t' Hnbv Hna (ab_fp _ _ _ _ Hf') Hnl
                   (ab_up_updates _ _ _ _ _ Hu') (ab_give_elem [L0; L1] p2 0 L0 i0 _ w eq_refl Hi0 Hw0) Hty). }
        exists (add_abss [remove_nth i0 L0; L1] p2); split; [apply rt_step; exact Hs | left]; exists (add_abss [remove_nth i R] p2); split; [| apply rt_refl].
        apply (mg_intro p2 _ L1 _ Mc Sd Pd Rr R1 PL0 H1); [| | exact Hn | exact Hd | exact (pend_keep _ _ _ Hm0 Hl) | exact (env_reorg_state_wf _ _ Hs Hw)].
        -- apply Permutation_cons_inv with (a := VMutLoan l t'); eapply perm_trans; [apply Permutation_sym, PRi |].
           eapply perm_trans; [exact HR |]; exact (Permutation_app_tail _ PRr).
        -- intros y Hy; destruct (HS y Hy) as (w2 & Hw2); exists w2; apply in_app_or in Hw2 as [Hw2 | Hw2]; [apply in_or_app; left; exact Hw2 |].
           apply (Permutation_in _ PRr) in Hw2 as [E | Hw2]; [discriminate E | apply in_or_app; right; exact Hw2].
      * destruct (perm_remove L1 (map mrefI Mc ++ map sref Sd ++ Rr) (VMutLoan l t')) as (i0 & Hi0 & PL1).
        { eapply perm_trans; [exact H1 |]; eapply perm_trans; [do 2 apply Permutation_app_head; exact PRr |].
          rewrite app_assoc; apply Permutation_sym; rewrite app_assoc; apply Permutation_middle. }
        assert (Hs : env_reorg (add_abss [L0; L1] p) (add_abss [L0; remove_nth i0 L1] p2)).
        { exact (ReorgEndMutBor _ (add_abss [L0; L1] p2) _ fp (InAbs (length (abs p2) + 1) i0, []) l w t' Hnbv Hna (ab_fp _ _ _ _ Hf') Hnl
                   (ab_up_updates _ _ _ _ _ Hu') (ab_give_elem [L0; L1] p2 1 L1 i0 _ w eq_refl Hi0 Hw0) Hty). }
        exists (add_abss [L0; remove_nth i0 L1] p2); split; [apply rt_step; exact Hs | left]; exists (add_abss [remove_nth i R] p2); split; [| apply rt_refl].
        apply (mg_intro p2 L0 _ _ Mc Sd Pd R0 Rr H0 PL1); [| exact HS | exact Hn | exact Hd | exact (pend_keep _ _ _ Hm0 Hl) | exact (env_reorg_state_wf _ _ Hs Hw)].
        apply Permutation_cons_inv with (a := VMutLoan l t'); eapply perm_trans; [apply Permutation_sym, PRi |].
        eapply perm_trans; [exact HR |]; eapply perm_trans; [exact (Permutation_app_head _ PRr) |]; apply Permutation_sym, Permutation_middle.
    + destruct (ab_give_back _ _ _ _ _ _ Hneo Hg) as (p3 & Hg' & ->).
      apply Hsame; [| exact Hm0].
      exact (ReorgEndMutBor _ _ _ fp owner l w t' Hnbv Hna (ab_fp _ _ _ _ Hf') Hnl (ab_up_updates _ _ _ _ _ Hu') (ab_up_give_back _ _ _ _ _ _ Hg') Hty).
  (* ReorgEndAbstraction *)
  - destruct p as [pf pa pb]; unfold add_abss in Em; cbn [frames anons abs] in Em; injection Em as E1 E2 E3; subst fr an.
    destruct (app_last_cases _ _ _ _ _ E3) as [(<- & -> & ->) | (tl' & -> & ->)].
    + exists (add_abss [L0; L1] {| frames := pf; anons := pa; abs := hd |}); split; [apply rt_refl | right].
      exact (mg_escape pf pa hd L0 L1 R Mc Sd Pd R0 R1 res H0 H1 HR HS Hn Hl He).
    + replace {| frames := pf; abs := hd ++ tl' ++ [R]; anons := res ++ pa |} with (add_abss [R] {| frames := pf; anons := res ++ pa; abs := hd ++ tl' |})
        by (unfold add_abss; cbn [frames anons abs]; rewrite <- app_assoc; reflexivity).
      apply Hsame; unfold add_abss; cbn [frames anons abs]; rewrite <- !app_assoc; exact (ReorgEndAbstraction _ _ _ _ _ _ He).
Qed.

Lemma merge_decomp a0 a1 a : SymbolicSemantics.merge_abs a0 a1 a ->
  exists Mc Sd R0 R1, Permutation a0 (map mloan Mc ++ R0) /\ Permutation a1 (map mrefI Mc ++ map sref Sd ++ R1) /\ a = R0 ++ R1 /\
    forall x, In x Sd -> exists w, In (VShrLoan (fst x) w) R0.
Proof.
  induction 1 as [a0 a1 | l t a0 a1 a _ (Mc & Sd & R0 & R1 & P0 & P1 & -> & HS) | l v t a0 a1 a Hv _ (Mc & Sd & R0 & R1 & P0 & P1 & -> & HS)].
  - exists [], [], a0, a1; repeat split; [reflexivity | reflexivity | intros x []].
  - exists ((l, t) :: Mc), Sd, R0, R1; split; [cbn; apply perm_skip, P0 | split; [cbn; apply perm_skip, P1 | split; [reflexivity | exact HS]]].
  - exists Mc, ((l, t) :: Sd), R0, R1; split; [exact P0 | split; [| split; [reflexivity |]]].
    + cbn; eapply perm_trans; [apply perm_skip, P1 |]; apply Permutation_middle.
    + intros x [<- | Hx]; [| exact (HS x Hx)]; exists v; cbn [fst].
      apply (Permutation_in _ P0) in Hv; apply in_app_or in Hv as [Hv | Hv]; [| exact Hv].
      exfalso; apply in_map_iff in Hv as (y & E & _); discriminate E.
Qed.

Lemma mg_answers s m : mg_rel s m -> answers s m.
Proof. exact (rule_answers mg_rel mg_le mg_step s m). Qed.

Lemma merge_answers frame anons' abs_tl a0 a1 a :
  state_wf {| frames := frame; anons := anons'; abs := a0 :: a1 :: abs_tl |} -> SymbolicSemantics.merge_abs a0 a1 a ->
  answers {| frames := frame; anons := anons'; abs := a0 :: a1 :: abs_tl |} {| frames := frame; anons := anons'; abs := a :: abs_tl |}.
Proof.
  intros Hw Hm; destruct (merge_decomp _ _ _ Hm) as (Mc & Sd & R0 & R1 & P0 & P1 & -> & HS).
  set (p := {| frames := frame; anons := anons'; abs := abs_tl |}).
  assert (Ro : reorder {| frames := frame; anons := anons'; abs := a0 :: a1 :: abs_tl |} (add_abss [a0; a1] p))
    by (apply reorder_abs; exact (Permutation_app_comm [a0; a1] abs_tl)).
  apply (ans_reorder _ _ _ Ro), (answers_trans _ (add_abss [R0 ++ R1] p)).
  - apply mg_answers, (mg_intro p a0 a1 (R0 ++ R1) Mc Sd [] R0 R1); [exact P0 | exact P1 | reflexivity | exact HS | constructor | constructor | intros x [] |].
    exact (le_sharp_state_wf _ _ (reorder_le _ _ Ro) Hw).
  - intro out; apply padded_runs; exists (add_abss [R0 ++ R1] p); split; [apply pad_refl |].
    apply reorder_abs; exact (Permutation_app_comm abs_tl [R0 ++ R1]).
Qed.
