(*! [LeToAbs] answers every reorganisation run.  The left side is a state
    [p] with the moved value [v] as its last anonymous value; the right side
    is [p] with [to_abs v] appended to its abstractions.  A loan element is
    found in [v] by its label: a loan's label is unique.  The end of a
    borrow's abstraction is [LeMoveValue] of the borrow, a symbolisation of
    a mutable borrow's content, then a smaller instance. *)

From Stdlib Require Import List Arith Lia Relations.Relation_Operators Permutation.
Require Import Mechanization.semantics.vanilla.combined.PlusSemantics.
Require Import Mechanization.semantics.vanilla.combined.data.State Mechanization.semantics.vanilla.combined.PlusSemantics.
Require Import Mechanization.semantics.vanilla.symbolic.data.Values.
Require Import Mechanization.syntax.vanilla.Syntax Mechanization.semantics.common.operations.CommonOperations Mechanization.semantics.vanilla.common.operations.VanillaOperations.
Require Import Mechanization.semantics.vanilla.common.operations.VanillaOperations.
Require Import Mechanization.semantics.common.data.Base Mechanization.proofs.common.lib Mechanization.proofs.common.operations.CommonOperations.
Require Import Mechanization.proofs.vanilla.spec.StateWF.
Require Import Mechanization.proofs.vanilla.combined.PlusSemantics.
Require Import Mechanization.proofs.vanilla.symbolic.operations.ValueOperations.
Require Import Mechanization.proofs.vanilla.invariants.StateWFPreservation.
Require Import Mechanization.proofs.vanilla.invariants.Endpoints.
Require Import Mechanization.proofs.vanilla.invariants.VanillaWF.
Require Import Mechanization.proofs.vanilla.simulation.reorg.ReorgReorder.
Require Import Mechanization.proofs.vanilla.simulation.reorg.ReorgCongruence.
Require Import Mechanization.proofs.vanilla.simulation.reorg.ReorgSymbolize.
Require Import Mechanization.proofs.vanilla.simulation.reorg.ReorgMove.
Require Import Mechanization.proofs.vanilla.simulation.reorg.ReorgFrozenLoan.
Require Import Mechanization.proofs.vanilla.simulation.reorg.ReorgReborrowMut.
Require Import Mechanization.proofs.vanilla.simulation.reorg.ReorgReborrowShared.
Import ListNotations.

(** * Where [to_abs] finds loans and borrows *)

Definition is_loan (e : val) : Prop := (exists l w, e = VShrLoan l w) \/ (exists l t, e = VMutLoan l t).

Lemma loan_loc e : is_loan e -> exists l, is_borrow_loan l e.
Proof. intros [(l & w & ->) | (l & t & ->)]; exists l; [apply IsShrLoan | apply IsMutLoan]. Qed.

Lemma nolocs_loan v d e : val_has_no_locs v -> dp_applies d v e -> is_loan e -> False.
Proof. intros Hn Hd He; destruct (loan_loc _ He) as [l Hl]; exact (Hn l (VCL _ _ _ _ Hd Hl)). Qed.

Lemma to_abs_ne v a : SymbolicSemantics.to_abs v a -> Forall (fun X => X <> []) a.
Proof.
  induction 1; try (repeat constructor; discriminate); try assumption.
  apply Forall_app; split; assumption.
Qed.

Lemma ta_loan_in v a : SymbolicSemantics.to_abs v a -> forall d e, dp_applies d v e -> is_loan e -> In e (concat a).
Proof.
  induction 1 as [v Hn | v v' t a [-> | ->] _ IH | l t | l v Hn | vl al vr ar _ IHl _ IHr | l t | l v va _ _ _ IH]; intros d e Hd He.
  - exfalso; exact (nolocs_loan _ _ _ Hn Hd He).
  - inversion Hd; subst; [destruct He as [(? & ? & E) | (? & ? & E)]; discriminate E | eapply IH; eassumption].
  - inversion Hd; subst; [destruct He as [(? & ? & E) | (? & ? & E)]; discriminate E | eapply IH; eassumption].
  - inversion Hd; subst; left; reflexivity.
  - inversion Hd; subst; [left; reflexivity | exfalso; eapply nolocs_loan; eassumption].
  - rewrite concat_app; inversion Hd; subst;
      [destruct He as [(? & ? & E) | (? & ? & E)]; discriminate E | apply in_or_app; left; eapply IHl; eassumption
      | apply in_or_app; right; eapply IHr; eassumption].
  - inversion Hd; subst; destruct He as [(? & ? & E) | (? & ? & E)]; discriminate E.
  - inversion Hd; subst; [destruct He as [(? & ? & E) | (? & ? & E)]; discriminate E |].
    cbn; right; rewrite app_nil_r; eapply IH; eassumption.
Qed.

Lemma ta_loan_from v a : SymbolicSemantics.to_abs v a -> forall e, In e (concat a) -> is_loan e -> exists d, dp_applies d v e.
Proof.
  induction 1 as [v Hn | v v' t a [-> | ->] _ IH | l t | l v Hn | vl al vr ar _ IHl _ IHr | l t | l v va _ _ _ IH]; intros e Hi He.
  - destruct Hi.
  - destruct (IH _ Hi He) as (d & Hd); exists (PiProj 0 :: d); constructor; exact Hd.
  - destruct (IH _ Hi He) as (d & Hd); exists (PiProj 1 :: d); constructor; exact Hd.
  - destruct Hi as [<- | []]; exists []; constructor.
  - destruct Hi as [<- | []]; exists []; constructor.
  - rewrite concat_app in Hi; apply in_app_or in Hi as [Hi | Hi];
      [destruct (IHl _ Hi He) as (d & Hd); exists (PiProj 0 :: d) | destruct (IHr _ Hi He) as (d & Hd); exists (PiProj 1 :: d)]; constructor; exact Hd.
  - destruct Hi as [<- | []]; destruct He as [(? & ? & E) | (? & ? & E)]; discriminate E.
  - cbn [concat] in Hi; rewrite app_nil_r in Hi; destruct Hi as [<- | Hi]; [destruct He as [(? & ? & E) | (? & ? & E)]; discriminate E |].
    destruct (IH _ Hi He) as (d & Hd); exists (PiUnbor :: d); constructor; exact Hd.
Qed.

Lemma ta_nil_nolocs x va : SymbolicSemantics.to_abs x va -> concat va = [] -> no_borrows x -> val_has_no_locs x.
Proof.
  intros Ht E [Hm Hs] l Hc; inversion Hc as [? d ? sv Hd Hl]; subst.
  inversion Hl as [? w | ? t | ? t | ? w]; subst.
  - apply Hm; exists d, l, w; exact Hd.
  - apply Hs; exists d, l, t; exact Hd.
  - pose proof (ta_loan_in _ _ Ht _ _ Hd (or_intror (ex_intro _ l (ex_intro _ t eq_refl)))) as Hi; rewrite E in Hi; exact Hi.
  - pose proof (ta_loan_in _ _ Ht _ _ Hd (or_introl (ex_intro _ l (ex_intro _ w eq_refl)))) as Hi; rewrite E in Hi; exact Hi.
Qed.

(** * Ending a loan inside the moved value *)

Definition loan_lab (l : loc) (e : val) : bool :=
  match e with VMutLoan l' _ | VShrLoan l' _ => Nat.eqb l l' | _ => false end.

Definition rmL (l : loc) (X : region_abs) : region_abs := filter (fun e => negb (loan_lab l e)) X.

Definition fne (A : list region_abs) : list region_abs := filter (fun X => match X with [] => false | _ => true end) A.

Lemma fne_ne A : Forall (fun X => X <> []) A -> fne A = A.
Proof. unfold fne; induction 1 as [| X A HX _ IH]; [reflexivity | destruct X as [| e X]; [contradiction | cbn; rewrite IH; reflexivity]]. Qed.

Lemma fne_app A B : fne (A ++ B) = fne A ++ fne B.
Proof. apply filter_app. Qed.

Lemma concat_fne A : concat (fne A) = concat A.
Proof. unfold fne; induction A as [| [| e X] A IH]; cbn; [reflexivity | exact IH | rewrite IH; reflexivity]. Qed.

Lemma rmL_concat l A : rmL l (concat A) = concat (map (rmL l) A).
Proof. induction A as [| X A IH]; cbn; [reflexivity | unfold rmL in *; rewrite filter_app, IH; reflexivity]. Qed.

Lemma lab_loan l e : loan_lab l e = true -> is_loan e.
Proof. destruct e; cbn; try discriminate; intros _; [right | left]; eauto. Qed.

Lemma loan_labs_app a b : loan_labs (a ++ b) = loan_labs a ++ loan_labs b.
Proof. apply flat_map_app. Qed.

Lemma loan_lab_eps l e : loan_lab l e = true -> In l (loan_labs (val_eps e)).
Proof. destruct e; cbn; try discriminate; intro E; apply Nat.eqb_eq in E; subst; left; reflexivity. Qed.

Lemma loan_labs_flat_map es l : In l (loan_labs es) <-> exists k t, In (ELoan k l t) es.
Proof.
  split; [intro H; destruct (loan_labs_in _ _ H) as (e & He & _ & k & t & ->); exists k, t; exact He |].
  intros (k & t & H); exact (loan_label_member _ _ _ _ H).
Qed.

Lemma rmL_id v a l : SymbolicSemantics.to_abs v a -> ~ In l (loan_labs (val_eps v)) -> map (rmL l) a = a.
Proof.
  intros Ht Hn; pose proof (to_abs_eps _ _ Ht) as HP.
  rewrite <- map_id; apply map_ext_in; intros X HX; unfold rmL; rewrite <- (filter_true X) at 2.
  apply filter_ext_in; intros e He; destruct (loan_lab l e) eqn:E; [| reflexivity]; exfalso; apply Hn.
  destruct (proj1 (loan_labs_flat_map _ _) (loan_lab_eps _ _ E)) as (k & t & Hk).
  apply loan_labs_flat_map; exists k, t; apply (Permutation_in _ (Permutation_sym HP)), in_flat_map; exists e; split; [apply in_concat; exists X; split; assumption | exact Hk].
Qed.

Lemma loan_in_eps d v e l : dp_applies d v e -> loan_lab l e = true -> In l (loan_labs (val_eps v)).
Proof.
  intros Hd E; destruct (proj1 (loan_labs_flat_map _ _) (loan_lab_eps _ _ E)) as (k & t & Hk).
  apply loan_labs_flat_map; exists k, t; exact (eps_of_dp _ _ _ _ Hd Hk).
Qed.

Definition clean (y : val) : Prop := no_borrows y /\ no_bottoms y.

Lemma clean_set d x e w : clean x -> dp_applies d x e -> val_has_no_locs w -> no_bottoms w -> ty_of w = ty_of e -> clean (val_set d x w).
Proof.
  intros [Hnb Hbt] Hd Hw Hwb Ht.
  assert (Hu : vanilla.symbolic.operations.ValueOperations.val_updates d x w (val_set d x w)) by (apply val_updates_set; split; [exists e; split; [exact Hd | exact Ht] | reflexivity]).
  assert (Hnw : no_borrows w) by (split; intros (d' & l & sv & Hd'); apply (Hw l); [exact (VCL _ _ _ _ Hd' (IsMutBor _ _)) | exact (VCL _ _ _ _ Hd' (IsShrBor _ _))]).
  split; [exact (val_updates_no_borrows_w _ _ _ _ Hu Hnb Hnw) |].
  assert (Hb : nob is_bot (val_set d x w)).
  { apply (val_updates_nob _ is_bot_leafy _ _ _ _ Hu); intros dq sv Hs (t & ->); [apply Hbt | apply Hwb]; exists dq, t; exact Hs. }
  intros (d' & t & Hd'); exact (Hb _ _ Hd' (ex_intro _ t eq_refl)).
Qed.

Lemma ta_loan_end v a : SymbolicSemantics.to_abs v a -> forall d e l w, dp_applies d v e -> loan_lab l e = true ->
  count_occ Nat.eq_dec (loan_labs (val_eps v)) l = 1 -> val_has_no_locs w -> no_bottoms w -> ty_of w = ty_of e ->
  SymbolicSemantics.to_abs (val_set d v w) (fne (map (rmL l) a)).
Proof.
  induction 1 as [v Hn | v v' t a Hv _ IH | l0 t | l0 v Hn | vl al vr ar Hl IHl Hr IHr | l0 t | l0 v va Hnb Hnbt Hv IH];
    intros d e l w Hd E Hc Hw Hwb Ht.
  - exfalso; exact (nolocs_loan _ _ _ Hn Hd (lab_loan _ _ E)).
  - destruct Hv as [-> | ->]; inversion Hd; subst; try (cbn in E; discriminate E).
    + exact (SymbolicSemantics.ToAbsSum _ _ t _ (or_introl eq_refl) (IH _ _ _ _ ltac:(eassumption) E Hc Hw Hwb Ht)).
    + exact (SymbolicSemantics.ToAbsSum _ _ t _ (or_intror eq_refl) (IH _ _ _ _ ltac:(eassumption) E Hc Hw Hwb Ht)).
  - inversion Hd; subst; cbn in E; apply Nat.eqb_eq in E; subst.
    cbn; rewrite Nat.eqb_refl; cbn; apply SymbolicSemantics.ToAbsEmpty; exact Hw.
  - inversion Hd; subst.
    + cbn in E; apply Nat.eqb_eq in E; subst; cbn; rewrite Nat.eqb_refl; cbn; apply SymbolicSemantics.ToAbsEmpty; exact Hw.
    + exfalso; exact (nolocs_loan _ _ _ Hn ltac:(eassumption) (lab_loan _ _ E)).
  - cbn in Hc; rewrite loan_labs_app in Hc; inversion Hd; subst; try (cbn in E; discriminate E).
    + unfold val_set; cbn [val_map]; rewrite (map_app (A := region_abs)), fne_app, (rmL_id _ _ _ Hr (count_split _ _ _ Hc (loan_in_eps _ _ _ _ ltac:(eassumption) E))), (fne_ne _ (to_abs_ne _ _ Hr)).
      apply SymbolicSemantics.ToAbsPair; [eapply IHl; try eassumption; exact (count_in_l _ _ _ Hc (count_split _ _ _ Hc (loan_in_eps _ _ _ _ ltac:(eassumption) E))) | exact Hr].
    + unfold val_set; cbn [val_map]; rewrite (map_app (A := region_abs)), fne_app, (rmL_id _ _ _ Hl (count_split_r _ _ _ Hc (loan_in_eps _ _ _ _ ltac:(eassumption) E))), (fne_ne _ (to_abs_ne _ _ Hl)).
      apply SymbolicSemantics.ToAbsPair; [exact Hl | eapply IHr; try eassumption; exact (count_in_r _ _ _ Hc (count_split_r _ _ _ Hc (loan_in_eps _ _ _ _ ltac:(eassumption) E)))].
  - inversion Hd; subst; cbn in E; discriminate E.
  - inversion Hd as [| | | | | | ? ? ? d0 Hd0]; subst; [cbn in E; discriminate E |].
    destruct (clean_set _ _ _ _ (conj Hnb Hnbt) Hd0 Hw Hwb Ht) as [Hnb' Hnbt'].
    assert (Hty : ty_of (val_set d0 v w) = ty_of v) by exact (val_set_ty _ _ _ _ Hd0 Ht).
    replace (fne (map (rmL l) [VMutBor l0 (VIgnored (ty_of v)) :: concat va]))
      with [VMutBor l0 (VIgnored (ty_of (val_set d0 v w))) :: concat (fne (map (rmL l) va))]
      by (rewrite Hty, concat_fne, <- rmL_concat; reflexivity).
    apply SymbolicSemantics.ToAbsMutBorrow; [exact Hnb' | exact Hnbt' | eapply IH; eassumption].
Qed.

(** * Moving a borrow out of the moved value *)

Definition mpiece (l : loc) (x : val) (va : list region_abs) : region_abs :=
  VMutBor l (VIgnored (ty_of x)) :: concat va.

Lemma ta_dead_nil v a : SymbolicSemantics.to_abs v a -> no_borrows v -> forall X, In X a ->
  (exists l t, X = [VMutLoan l t]) \/ (exists l w, X = [VShrLoan l w] /\ val_has_no_locs w).
Proof.
  induction 1 as [v Hn | v v' t a [-> | ->] _ IH | l t | l w Hw | vl al vr ar _ IHl _ IHr | l t | l v va _ _ _ _]; intros Hnb X HX.
  - destruct HX.
  - exact (IH (no_borrows_dp _ _ _ (DPLeft _ _ _ _ (DPNil _)) Hnb) X HX).
  - exact (IH (no_borrows_dp _ _ _ (DPRight _ _ _ _ (DPNil _)) Hnb) X HX).
  - destruct HX as [<- | []]; left; eauto.
  - destruct HX as [<- | []]; right; eauto.
  - apply in_app_or in HX as [HX | HX];
      [exact (IHl (no_borrows_dp _ _ _ (DPPair0 _ _ _ _ (DPNil _)) Hnb) X HX) | exact (IHr (no_borrows_dp _ _ _ (DPPair1 _ _ _ _ (DPNil _)) Hnb) X HX)].
  - exfalso; apply (proj2 Hnb); exists [], l, t; constructor.
  - exfalso; apply (proj1 Hnb); exists [], l, v; constructor.
Qed.

Lemma ta_kill v a : SymbolicSemantics.to_abs v a -> forall j X res, nth_error a j = Some X -> SymbolicSemantics.end_abstraction X res ->
  exists d b b', dp_applies d v b /\ ~ dp_inside_borrowed_val d /\
    SymbolicSemantics.to_abs (val_set d v (VBot (ty_of b))) (remove_nth j a) /\ res = [b'] /\
    ((b' = b /\ exists l t, b = VShrBor l t) \/
     (exists l x, b = VMutBor l x /\ b' = VMutBor l (sym_of (ty_of x)) /\ val_has_no_locs x /\ no_bottoms x)).
Proof.
  induction 1 as [v Hn | v v' t a Hv _ IH | l t | l w Hw | vl al vr ar Hl IHl Hr IHr | l t | l v va Hnb Hbt Hv _];
    intros j X res Hj He.
  - destruct j; discriminate Hj.
  - destruct (IH _ _ _ Hj He) as (d & b & b' & Hd & Ho & Ht & Hres & Hbb); destruct Hv as [-> | ->];
      [exists (PiProj 0 :: d) | exists (PiProj 1 :: d)]; exists b, b';
      (split; [constructor; exact Hd | split; [intros [[E | H] | [E | H]]; try discriminate E; apply Ho; [left | right]; exact H |]]);
      (split; [| split; assumption]).
    + exact (SymbolicSemantics.ToAbsSum _ _ t _ (or_introl eq_refl) Ht).
    + exact (SymbolicSemantics.ToAbsSum _ _ t _ (or_intror eq_refl) Ht).
  - destruct j as [| j]; [injection Hj as <- | destruct j; discriminate Hj].
    inversion He as [| ? ? ? ? Hee]; subst; inversion Hee.
  - destruct j as [| j]; [injection Hj as <- | destruct j; discriminate Hj].
    inversion He as [| ? ? ? ? Hee]; subst; inversion Hee.
  - destruct (Nat.lt_ge_cases j (length al)) as [Hjl | Hjl].
    + rewrite nth_error_app1 in Hj by exact Hjl.
      destruct (IHl _ _ _ Hj He) as (d & b & b' & Hd & Ho & Ht & Hres & Hbb).
      exists (PiProj 0 :: d), b, b'; split; [constructor; exact Hd | split; [intros [[E | H] | [E | H]]; try discriminate E; apply Ho; [left | right]; exact H |]].
      split; [| split; assumption].
      rewrite remove_nth_app_l by exact Hjl; exact (SymbolicSemantics.ToAbsPair _ _ _ _ Ht Hr).
    + rewrite nth_error_app2 in Hj by exact Hjl.
      destruct (IHr _ _ _ Hj He) as (d & b & b' & Hd & Ho & Ht & Hres & Hbb).
      exists (PiProj 1 :: d), b, b'; split; [constructor; exact Hd | split; [intros [[E | H] | [E | H]]; try discriminate E; apply Ho; [left | right]; exact H |]].
      split; [| split; assumption].
      rewrite remove_nth_app_r by exact Hjl; exact (SymbolicSemantics.ToAbsPair _ _ _ _ Hl Ht).
  - destruct j as [| j]; [injection Hj as <- | destruct j; discriminate Hj].
    inversion He as [| ? e' ? r' Hee Hr]; subst; inversion Hr; subst; inversion Hee; subst.
    exists [], (VShrBor l t), (VShrBor l t); split; [constructor | split; [intros [[] | []] | split; [| split; [reflexivity | left; split; [reflexivity | eauto]]]]].
    apply SymbolicSemantics.ToAbsEmpty, bot_has_no_locs.
  - destruct j as [| j]; [injection Hj as <- | destruct j; discriminate Hj].
    inversion He as [| ? e' ? r' Hee Hr]; subst; inversion Hee; subst.
    assert (Ec : concat va = []).
    { destruct (concat va) as [| y ys] eqn:Ec; [reflexivity | exfalso].
      assert (Hin : In y (concat va)) by (rewrite Ec; left; reflexivity).
      inversion Hr as [| ? ? ? ? Hy]; subst.
      apply in_concat in Hin as (Y & HY & Hy'); destruct (ta_dead_nil _ _ Hv Hnb _ HY) as [(l2 & t2 & ->) | (l2 & w2 & -> & _)];
        destruct Hy' as [<- | []]; inversion Hy. }
    rewrite Ec in Hr; inversion Hr; subst.
    exists [], (VMutBor l v), (VMutBor l (sym_of (ty_of v))); split; [constructor | split; [intros [[] | []] |]].
    split; [apply SymbolicSemantics.ToAbsEmpty, bot_has_no_locs | split; [reflexivity | right]].
    exists l, v; split; [reflexivity | split; [reflexivity | split; [exact (ta_nil_nolocs _ _ Hv Ec Hnb) | exact Hbt]]].
Qed.

(** * Abstractions appended at the end *)

Definition add_abss (A : list region_abs) (o : state) : state := {| frames := frames o; anons := anons o; abs := abs o ++ A |}.

Section AddAbss.

Variables (A : list region_abs) (p : state).

Definition in_tail (va : val_addr) : Prop := exists j i, va = InAbs (length (abs p) + j) i.

Lemma ab_get_not va : ~ in_tail va -> state_get_va va (add_abss A p) = state_get_va va p.
Proof.
  intro Hn; destruct va as [n x | n | r i]; try reflexivity; cbn [state_get_va]; unfold get_abs, add_abss; cbn [abs].
  destruct (Nat.lt_ge_cases r (length (abs p))) as [H | H]; [rewrite nth_error_app1 by exact H; reflexivity |].
  exfalso; apply Hn; exists (r - length (abs p)), i; f_equal; lia.
Qed.

Lemma ab_get_tail j i : state_get_va (InAbs (length (abs p) + j) i) (add_abss A p) =
  match nth_error A j with Some X => nth_error X i | None => None end.
Proof. cbn [state_get_va]; unfold get_abs, add_abss; cbn [abs]; rewrite nth_error_app2, Nat.add_comm, Nat.add_sub by lia; reflexivity. Qed.

Lemma ab_valid va x : state_get_va va p = Some x -> ~ in_tail va.
Proof.
  intros Hg (j & i & ->); cbn [state_get_va] in Hg; unfold get_abs in Hg; rewrite (proj2 (nth_error_None (abs p) _)) in Hg by lia; discriminate.
Qed.

Lemma ab_set va w : state_get_va va p <> None -> state_set_fun va w (add_abss A p) = add_abss A (state_set_fun va w p).
Proof.
  intro Hv; destruct va as [n x | n | r i]; unfold state_set_fun; cbn [add_abss frames anons abs].
  - destruct (nth_error (frames p) n); reflexivity.
  - reflexivity.
  - cbn [state_get_va] in Hv; unfold get_abs in Hv; destruct (nth_error (abs p) r) as [a |] eqn:E; [| exfalso; exact (Hv eq_refl)].
    assert (Hr : r < length (abs p)) by (apply nth_error_Some; rewrite E; discriminate).
    rewrite nth_error_app1, E, list_set_app_l by exact Hr; reflexivity.
Qed.

Lemma ab_fp_inv fp x : fp_applies fp (add_abss A p) x ->
  (exists j i X e, fst fp = InAbs (length (abs p) + j) i /\ nth_error A j = Some X /\ nth_error X i = Some e /\ dp_applies (snd fp) e x) \/
  (~ in_tail (fst fp) /\ fp_applies fp p x).
Proof.
  intros (y & Hg & Hd); destruct fp as [va d]; cbn [fst snd] in *.
  assert (Hc : in_tail va \/ ~ in_tail va).
  { destruct va as [n x' | n | r i]; [right; intros (j & i & E); discriminate E | right; intros (j & i & E); discriminate E |].
    destruct (Nat.lt_ge_cases r (length (abs p))) as [H | H]; [right; intros (j & i' & E); injection E as E _; lia | left; exists (r - length (abs p)), i; f_equal; lia]. }
  destruct Hc as [(j & i & ->) | Hn].
  - left; rewrite ab_get_tail in Hg; destruct (nth_error A j) as [X |] eqn:EX; [| discriminate].
    exists j, i, X, y; repeat split; assumption.
  - right; split; [exact Hn | exists y; split; [cbn [fst]; rewrite <- (ab_get_not _ Hn); exact Hg | exact Hd]].
Qed.

Lemma ab_fp fp x : fp_applies fp p x -> fp_applies fp (add_abss A p) x.
Proof. intros (y & Hg & Hd); exists y; split; [rewrite ab_get_not; [exact Hg | exact (ab_valid _ _ Hg)] | exact Hd]. Qed.

Lemma ab_updates fp w m' : ~ in_tail (fst fp) -> state_updates fp (add_abss A p) w m' ->
  exists p', state_updates fp p w p' /\ m' = add_abss A p'.
Proof.
  intros Hne Hu; apply state_updates_write in Hu as [(x & Hx & Ht) ->].
  destruct (ab_fp_inv _ _ Hx) as [(j & i & X & e & E & _) | [_ Hx']]; [exfalso; apply Hne; exists j, i; exact E |].
  exists (state_write fp p w); split; [apply state_updates_write; split; [exists x; split; assumption | reflexivity] |].
  destruct Hx' as (y & Hg & _); unfold state_write, state_map; rewrite (ab_get_not _ Hne), Hg.
  apply ab_set; rewrite Hg; discriminate.
Qed.

Lemma ab_give_back fp x w m' : ~ in_tail (fst fp) -> give_back fp x (add_abss A p) w m' ->
  exists p', give_back fp x p w p' /\ m' = add_abss A p'.
Proof.
  intros Hne Hg; destruct fp as [va d]; destruct va as [n y | n | r i].
  1, 2: inversion Hg as [fp u o w0 o' Hn Hx Hu |]; subst; destruct (ab_updates _ _ _ Hne Hu) as (p' & Hp & ->);
        destruct (ab_fp_inv _ _ Hx) as [(j & i & X & e & E & _) | [_ Hx']]; [exfalso; apply Hne; exists j, i; exact E |];
        exists p'; split; [apply GiveBackInPlace; assumption | reflexivity].
  assert (E : d = []) by (inversion Hg as [fp u o w0 o' Hn _ Hu |]; subst; [exfalso; apply Hn; exists r, i; reflexivity | reflexivity]); subst d.
  destruct (give_back_abs_inv _ _ _ _ _ _ Hg) as (A0 & HA & He & -> & Hnl); cbn [add_abss abs] in HA.
  assert (Hr : r < length (abs p)).
  { destruct (Nat.lt_ge_cases r (length (abs p))) as [H | H]; [exact H |].
    exfalso; apply Hne; exists (r - length (abs p)), i; cbn; f_equal; lia. }
  rewrite nth_error_app1 in HA by exact Hr.
  exists (gb_st r i A0 p); split; [exact (give_back_at p r i A0 x w HA He Hnl) |].
  unfold gb_st, add_abss; cbn [frames anons abs]; rewrite list_set_app_l by exact Hr; reflexivity.
Qed.

Lemma ab_give_back_tail j i u w m' : give_back (InAbs (length (abs p) + j) i, []) u (add_abss A p) w m' ->
  exists X, nth_error A j = Some X /\ nth_error X i = Some u /\ val_has_no_locs w /\ m' = add_abss (list_set j (remove_nth i X) A) p.
Proof.
  intro Hg; destruct (give_back_abs_inv _ _ _ _ _ _ Hg) as (A0 & HA & He & -> & Hnl); cbn [add_abss abs] in HA.
  rewrite nth_error_app2, Nat.add_comm, Nat.add_sub in HA by lia.
  exists A0; repeat split; [exact HA | exact He | exact Hnl |].
  unfold gb_st, add_abss; cbn [frames anons abs]; rewrite list_set_app_r; reflexivity.
Qed.

Lemma ab_eps : Permutation (state_eps (add_abss A p)) (state_eps p ++ flat_map val_eps (concat A)).
Proof.
  destruct p as [fr an ab]; unfold add_abss; cbn [frames anons abs]; rewrite !state_eps_parts, concat_app, flat_map_app; perm_solve.
Qed.

Lemma ab_vals w : In w (state_vals (add_abss A p)) <-> In w (state_vals p) \/ In w (concat A).
Proof.
  unfold state_vals, add_abss; cbn [frames anons abs]; rewrite concat_app, !in_app_iff; tauto.
Qed.

End AddAbss.

(** * The moved value as the last anon *)

Lemma al_up_updates v p fp w p' : state_updates fp p w p' -> state_updates fp (add_last v p) w (add_last v p').
Proof.
  intro Hu; apply state_updates_write in Hu as [(x & Hx & Ht) ->].
  apply state_updates_write; split; [exists x; split; [exact (al_fp _ _ _ _ Hx) | exact Ht] |].
  destruct fp as [va d]; symmetry; apply write_not_last; destruct Hx as (y & Hg & _); cbn [fst] in Hg; rewrite Hg; discriminate.
Qed.

Lemma al_up_give_back v p fp u w p' : give_back fp u p w p' -> give_back fp u (add_last v p) w (add_last v p').
Proof.
  intro Hg; destruct Hg as [fp u o w0 o' Hn Hx Hu | w0 e FR an ahd ahd' atl abtl Hnl].
  - exact (GiveBackInPlace _ _ _ _ _ Hn (al_fp _ _ _ _ Hx) (al_up_updates _ _ _ _ _ Hu)).
  - unfold add_last; cbn [frames anons abs]; exact (GiveBackAbs _ _ _ _ _ _ _ _ Hnl).
Qed.

Lemma al_ab_eps v A p : SymbolicSemantics.to_abs v A -> Permutation (state_eps (add_last v p)) (state_eps (add_abss A p)).
Proof.
  intro Ht; eapply perm_trans; [apply al_eps |]; eapply perm_trans; [| apply Permutation_sym, ab_eps].
  apply Permutation_app_head, to_abs_eps, Ht.
Qed.

(** * The pieces [to_abs] builds *)

Lemma ta_pieces v a : SymbolicSemantics.to_abs v a -> forall X, In X a ->
  (exists l t, X = [VMutLoan l t]) \/ (exists l w, X = [VShrLoan l w] /\ val_has_no_locs w) \/ (exists l t, X = [VShrBor l t]) \/
  (exists l x va, X = mpiece l x va /\ SymbolicSemantics.to_abs x va /\ no_borrows x /\ no_bottoms x).
Proof.
  induction 1 as [v Hn | v v' t a _ _ IH | l t | l w Hw | vl al vr ar _ IHl _ IHr | l t | l v va Hnb Hbt Hv _]; intros X HX.
  - destruct HX.
  - exact (IH X HX).
  - destruct HX as [<- | []]; left; eauto.
  - destruct HX as [<- | []]; right; left; eauto.
  - apply in_app_or in HX as [HX | HX]; [exact (IHl X HX) | exact (IHr X HX)].
  - destruct HX as [<- | []]; right; right; left; eauto.
  - destruct HX as [<- | []]; right; right; right; exists l, v, va; split; [reflexivity | split; [exact Hv | split; [exact Hnb | exact Hbt]]].
Qed.

Lemma ta_elems v A e : SymbolicSemantics.to_abs v A -> In e (concat A) ->
  (exists l t, e = VMutLoan l t) \/ (exists l w, e = VShrLoan l w /\ val_has_no_locs w) \/ (exists l t, e = VShrBor l t) \/
  (exists l t, e = VMutBor l (VIgnored t)).
Proof.
  intros Ht He; apply in_concat in He as (X & HX & He).
  destruct (ta_pieces _ _ Ht _ HX) as [(l & t & ->) | [(l & w & -> & Hw) | [(l & t & ->) | (l & x & va & -> & Hx & Hnb & _)]]].
  - destruct He as [<- | []]; left; eauto.
  - destruct He as [<- | []]; right; left; eauto.
  - destruct He as [<- | []]; right; right; left; eauto.
  - destruct He as [<- | He]; [right; right; right; eauto |].
    apply in_concat in He as (Y & HY & He); destruct (ta_dead_nil _ _ Hx Hnb _ HY) as [(l' & t & ->) | (l' & w & -> & Hw)];
      destruct He as [<- | []]; [left | right; left]; eauto.
Qed.

Lemma ta_loan_at v A e d x : SymbolicSemantics.to_abs v A -> In e (concat A) -> dp_applies d e x -> is_loan x -> d = [] /\ x = e.
Proof.
  intros Ht He Hd Hx; destruct (ta_elems _ _ _ Ht He) as [(l & t & ->) | [(l & w & -> & Hw) | [(l & t & ->) | (l & t & ->)]]].
  - inversion Hd; subst; split; reflexivity.
  - inversion Hd; subst; [split; reflexivity | exfalso; exact (nolocs_loan _ _ _ Hw ltac:(eassumption) Hx)].
  - inversion Hd; subst; destruct Hx as [(? & ? & E) | (? & ? & E)]; discriminate E.
  - inversion Hd as [| | | | | | ? ? ? d0 Hd0]; subst; [destruct Hx as [(? & ? & E) | (? & ? & E)]; discriminate E |].
    inversion Hd0; subst; destruct Hx as [(? & ? & E) | (? & ? & E)]; discriminate E.
Qed.

(** * One element per label *)

Lemma in_loan_labs_sub es fs l : (forall x, In x es -> In x fs) -> In l (loan_labs es) -> In l (loan_labs fs).
Proof. intros H Hl; apply loan_labs_flat_map in Hl as (k & t & Hk); apply loan_labs_flat_map; exists k, t; exact (H _ Hk). Qed.

Lemma rmL_nolab l X : ~ In l (loan_labs (flat_map val_eps X)) -> rmL l X = X.
Proof.
  induction X as [| a X IH]; intro Hn; [reflexivity |]; unfold rmL in *; cbn.
  destruct (loan_lab l a) eqn:E; cbn.
  - exfalso; apply Hn; apply (in_loan_labs_sub (val_eps a)); [intros x Hx; apply in_or_app; left; exact Hx | exact (loan_lab_eps _ _ E)].
  - f_equal; apply IH; intro Hi; apply Hn; apply (in_loan_labs_sub _ _ _ (fun x Hx => in_or_app _ _ _ (or_intror Hx)) Hi).
Qed.

Lemma rmL_unique1 l X i e : nth_error X i = Some e -> loan_lab l e = true -> NoDup (loan_labs (flat_map val_eps X)) -> rmL l X = remove_nth i X.
Proof.
  revert i; induction X as [| a X IH]; intros [| i] Hi E Hn; try discriminate Hi; cbn in Hi |- *; cbn [flat_map] in Hn; rewrite loan_labs_app in Hn.
  - injection Hi as ->; unfold rmL; cbn; rewrite E; cbn; apply rmL_nolab.
    intro Hx; exact (NoDup_app_disjoint _ _ Hn _ (loan_lab_eps _ _ E) Hx).
  - unfold rmL in *; cbn; destruct (loan_lab l a) eqn:Ea; cbn.
    + exfalso; apply (NoDup_app_disjoint _ _ Hn l (loan_lab_eps _ _ Ea)).
      apply (in_loan_labs_sub (val_eps e)); [intros x Hx; apply in_flat_map; exists e; split; [exact (nth_error_In _ _ Hi) | exact Hx] | exact (loan_lab_eps _ _ E)].
    + f_equal; exact (IH _ Hi E (NoDup_app_remove_l _ _ Hn)).
Qed.

Lemma loan_labs_concat l X A : In X A -> In l (loan_labs (flat_map val_eps X)) -> In l (loan_labs (flat_map val_eps (concat A))).
Proof.
  intros HX; apply in_loan_labs_sub; intros x Hx; apply in_flat_map in Hx as (e & He & Hx); apply in_flat_map; exists e; split; [apply in_concat; exists X; split; assumption | exact Hx].
Qed.

Lemma rmL_unique l A j X i e : nth_error A j = Some X -> nth_error X i = Some e -> loan_lab l e = true ->
  NoDup (loan_labs (flat_map val_eps (concat A))) -> map (rmL l) A = list_set j (remove_nth i X) A.
Proof.
  revert j; induction A as [| Y A IH]; intros [| j] Hj Hi E Hn; try discriminate Hj; cbn in Hj |- *;
    cbn [concat] in Hn; rewrite flat_map_app, loan_labs_app in Hn.
  - injection Hj as ->; rewrite (rmL_unique1 _ _ _ _ Hi E (NoDup_app_remove_r _ _ Hn)); f_equal.
    rewrite <- map_id; apply map_ext_in; intros X' HX'; apply rmL_nolab; intro Hx.
    apply (NoDup_app_disjoint _ _ Hn l); [apply (in_loan_labs_sub (val_eps e)); [intros x Hx'; apply in_flat_map; exists e; split; [exact (nth_error_In _ _ Hi) | exact Hx'] | exact (loan_lab_eps _ _ E)] |].
    exact (loan_labs_concat _ _ _ HX' Hx).
  - rewrite rmL_nolab; [f_equal; exact (IH _ Hj Hi E (NoDup_app_remove_l _ _ Hn)) |].
    intro Hy; apply (NoDup_app_disjoint _ _ Hn l Hy).
    apply (loan_labs_concat l X A (nth_error_In _ _ Hj)).
    apply (in_loan_labs_sub (val_eps e)); [intros x Hx; apply in_flat_map; exists e; split; [exact (nth_error_In _ _ Hi) | exact Hx] | exact (loan_lab_eps _ _ E)].
Qed.

(** * Emptied abstractions are padding *)

Lemma perm_fne B : Permutation (fne B ++ filter (fun X => match X with [] => true | _ => false end) B) B.
Proof.
  unfold fne; induction B as [| [| e X] B IH]; cbn; [reflexivity | | apply perm_skip, IH].
  apply Permutation_sym; eapply perm_trans; [apply perm_skip, Permutation_sym, IH | apply Permutation_middle].
Qed.

Lemma pad_fne B p : padded (add_abss (fne B) p) (add_abss B p).
Proof.
  set (E := filter (fun X : region_abs => match X with [] => true | _ => false end) B).
  exists {| frames := frames p; anons := anons p; abs := abs p ++ fne B ++ E |}; split.
  - exists []; split; [| intros l t []].
    split; [reflexivity | split; [constructor | split; [cbn; rewrite app_nil_r; reflexivity |]]].
    exists E; split; [| cbn; rewrite app_assoc; reflexivity].
    apply Forall_forall; intros X HX; apply filter_In in HX as [_ HX]; destruct X; [reflexivity | discriminate HX].
  - apply reorder_abs, Permutation_app_head, perm_fne.
Qed.

(** * Symbolising a tree *)

Lemma nsp_sub d v x : dp_applies d v x -> no_sym_pair v -> no_sym_pair x.
Proof. intros Hd Hn (d' & ta & tb & H); apply Hn; exists (d ++ d'), ta, tb; exact (dp_applies_app _ _ _ _ _ Hd H). Qed.

Lemma vc_sym x : val_has_no_locs x -> no_bottoms x -> no_ignored x -> no_sym_pair x -> vc symbolizes x (sym_of (ty_of x)).
Proof.
  induction x as [| t | a IHa b IHb | a IHa t | t a IHa | t | l t | l a IHa | l a IHa | l t | t]; intros Hn Hb Hi Hs.
  1, 4, 5: apply VcLeaf; split; [reflexivity | split; [exact Hn | split; [exact Hb | split; [exact Hi | intros ta tb E; discriminate E]]]].
  - destruct t; try apply VcRefl; exfalso; apply Hs; do 3 eexists; constructor.
  - cbn; apply VcPair; [apply IHa | apply IHb]; first [exact (no_locs_sub _ _ _ (DPPair0 _ _ _ _ (DPNil _)) Hn) | exact (no_locs_sub _ _ _ (DPPair1 _ _ _ _ (DPNil _)) Hn)
      | exact (no_bottoms_sub _ _ _ (DPPair0 _ _ _ _ (DPNil _)) Hb) | exact (no_bottoms_sub _ _ _ (DPPair1 _ _ _ _ (DPNil _)) Hb)
      | exact (no_ignored_sub _ _ _ (DPPair0 _ _ _ _ (DPNil _)) Hi) | exact (no_ignored_sub _ _ _ (DPPair1 _ _ _ _ (DPNil _)) Hi)
      | exact (nsp_sub _ _ _ (DPPair0 _ _ _ _ (DPNil _)) Hs) | exact (nsp_sub _ _ _ (DPPair1 _ _ _ _ (DPNil _)) Hs)].
  - exfalso; apply Hb; exists [], t; constructor.
  - exfalso; exact (Hn l (VCL _ _ _ _ (DPNil _) (IsMutLoan _ _))).
  - exfalso; exact (Hn l (VCL _ _ _ _ (DPNil _) (IsShrLoan _ _))).
  - exfalso; exact (Hn l (VCL _ _ _ _ (DPNil _) (IsMutBor _ _))).
  - exfalso; exact (Hn l (VCL _ _ _ _ (DPNil _) (IsShrBor _ _))).
  - exfalso; apply Hi; exists [], t; constructor.
Qed.

(** * State facts used by the steps *)

Lemma bp_under x d y : bot_plain x -> dp_applies d x y -> dp_inside_borrowed_val d -> no_bottoms y.
Proof.
  intros H Hd Hin (d' & t & H').
  apply (H _ _ (dp_applies_app _ _ _ _ _ Hd H')); destruct Hin as [Hi | Hi]; [left | right]; apply in_or_app; left; exact Hi.
Qed.

Lemma sc_answers s m : sc symbolizes s m -> answers s m.
Proof. intros H out Hr; destruct (sc_runs _ symbolizes_quiet _ _ _ H Hr) as (s' & Rs & H'); exists s'; split; [exact Rs | exact (sc_le _ _ H')]. Qed.

(** * The relation *)

Definition ta_rel (n : nat) (s m : state) : Prop :=
  exists p v A, s = add_last v p /\ m = add_abss A p /\ SymbolicSemantics.to_abs v A /\ length A <= n /\ state_wf s.

Lemma ta_le_raw v A p : SymbolicSemantics.to_abs v A -> le_sharp (add_last v p) (add_abss A p).
Proof.
  intro Ht; destruct p as [fr an ab]; unfold add_last, add_abss; cbn [frames anons abs].
  eapply rt_trans; [apply rt_step, LePermAnons, Permutation_sym, Permutation_cons_append |].
  eapply rt_trans; [apply rt_step; exact (LeToAbs fr v an ab A Ht) |].
  apply rt_step, LePermAbs, Permutation_app_comm.
Qed.

Lemma ta_le n s m : ta_rel n s m -> le_sharp s m.
Proof. intros (p & v & A & -> & -> & Ht & _ & _); exact (ta_le_raw _ _ _ Ht). Qed.

Lemma ta_close n v p v' p' A' m' :
  state_wf (add_last v p) -> env_reorg (add_last v p) (add_last v' p') -> SymbolicSemantics.to_abs v' A' -> length A' <= n -> padded_star (add_abss A' p') m' ->
  exists s', runs (add_last v p) s' /\ ((exists m'', ta_rel n s' m'' /\ padded_star m'' m') \/ answers s' m').
Proof.
  intros Hw Hs Ht Hn Hp; exists (add_last v' p'); split; [apply rt_step; exact Hs |].
  left; exists (add_abss A' p'); split; [| exact Hp].
  exists p', v', A'; split; [reflexivity | split; [reflexivity | split; [exact Ht | split; [exact Hn | exact (env_reorg_state_wf _ _ Hs Hw)]]]].
Qed.

Lemma len_fne_map l A : length (fne (map (rmL l) A)) <= length A.
Proof. unfold fne; eapply Nat.le_trans; [apply filter_length_le | rewrite length_map; apply Nat.le_refl]. Qed.

Lemma own_split_l es fs : own (es ++ fs) -> NoDup (loan_labs fs) /\ NoDup (mut_labs fs).
Proof.
  intros [Hl _ Hm]; rewrite loan_labs_app in Hl; unfold mut_labs in Hm; rewrite flat_map_app in Hm;
    split; [exact (NoDup_app_remove_l _ _ Hl) | exact (NoDup_app_remove_l _ _ Hm)].
Qed.

Lemma in_vals_last v p : In v (state_vals (add_last v p)).
Proof. unfold state_vals, add_last; cbn [frames anons abs]; rewrite !in_app_iff; right; left; right; left; reflexivity. Qed.

Lemma ta_end_in n (IH : forall k, k < n -> forall s m, ta_rel k s m -> answers s m) v pf pa pb A1 x tl res :
  SymbolicSemantics.to_abs v (A1 ++ x :: tl) -> length (A1 ++ x :: tl) <= n -> state_wf (add_last v {| frames := pf; anons := pa; abs := pb |}) ->
  SymbolicSemantics.end_abstraction x res ->
  exists s', runs (add_last v {| frames := pf; anons := pa; abs := pb |}) s' /\
    ((exists m'', ta_rel n s' m'' /\ padded_star m'' {| frames := pf; abs := (pb ++ A1) ++ tl; anons := res ++ pa |}) \/
     answers s' {| frames := pf; abs := (pb ++ A1) ++ tl; anons := res ++ pa |}).
Proof.
  intros Ht Hn Hw He.
  set (A := A1 ++ x :: tl) in *; set (p0 := {| frames := pf; anons := pa; abs := pb |}).
  assert (Hjx : nth_error A (length A1) = Some x) by apply nth_error_length.
  destruct (ta_kill _ _ Ht _ _ _ Hjx He) as (dl & b & b' & Hdl & Hout & Ht' & -> & Hbb).
  set (v' := val_set dl v (VBot (ty_of b))).
  set (fp := (Inanons (length (anons p0)), dl)).
  assert (Hf : fp_applies fp (add_last v p0) b) by (exists v; split; [apply get_last | exact Hdl]).
  assert (Hu : state_updates fp (add_last v p0) (VBot (ty_of b)) (add_last v' p0))
    by (apply state_updates_write; split; [exists b; split; [exact Hf | reflexivity] | symmetry; apply write_last]).
  assert (Hnl : ~ has_outer_loan b) by (unfold has_outer_loan; destruct Hbb as [(_ & l & t & ->) | (l & x0 & -> & _)]; intro E; discriminate E).
  assert (Hin : ~ (fp_inside_region_abs fp \/ fp_inside_borrowed_val fp))
    by (intros [H | H]; [revert H; apply not_abs_path; intros r i E; discriminate E | exact (Hout H)]).
  assert (Hp : forall ta tb, ty_of b <> TPair ta tb) by (destruct Hbb as [(_ & l & t & ->) | (l & x0 & -> & _)]; intros ta tb E; discriminate E).
  assert (Hsc : sc symbolizes (push_anon b (add_last v' p0)) (push_anon b' (add_last v' p0))).
  { destruct (sc_refl symbolizes (add_last v' p0)) as (Hf0 & Ha0 & Hb0); split; [exact Hf0 | split; [| exact Hb0]].
    constructor; [| exact Ha0].
    destruct Hbb as [(-> & _) | (l & x0 & -> & -> & Hn0 & Hb1)]; [apply VcRefl |].
    assert (Hd1 : dp_applies (dl ++ [PiUnbor]) v x0) by exact (dp_applies_app _ _ _ _ _ Hdl (DPUnbor _ _ _ _ (DPNil _))).
    apply VcBor, vc_sym; [exact Hn0 | exact Hb1 | |].
    - apply (no_ignored_sub _ _ _ Hd1); apply (proj1 (wf_ignored _ Hw)); unfold frame_vals, add_last; cbn [frames anons].
      rewrite !in_app_iff; right; right; left; reflexivity.
    - exact (nsp_sub _ _ _ Hd1 (wf_sym _ Hw _ (in_vals_last _ _))). }
  assert (Hle : le_sharp (add_last v p0) (push_anon b' (add_last v' p0))).
  { eapply rt_trans; [apply rt_step; exact (LeMoveValue fp _ _ b _ Hf Hu Hnl Hin Hp eq_refl) | exact (sc_le _ _ Hsc)]. }
  exists (add_last v p0); split; [apply rt_refl | right].
  apply (answers_trans _ _ _ (move_answers fp _ _ b Hf Hu Hnl Hin Hp)).
  apply (answers_trans _ _ _ (sc_answers _ _ Hsc)).
  apply (IH (length (A1 ++ tl))); [unfold A in Hn; rewrite !length_app in *; cbn in Hn; lia |].
  exists {| frames := pf; anons := b' :: pa; abs := pb |}, v', (A1 ++ tl); split; [reflexivity | split].
  - unfold add_abss; cbn [frames anons abs app]; rewrite app_assoc; reflexivity.
  - split; [unfold A in Ht'; rewrite remove_nth_mid in Ht'; exact Ht' | split; [apply Nat.le_refl | exact (le_sharp_state_wf _ _ Hle Hw)]].
Qed.

Lemma ta_step n (IH : forall k, k < n -> forall s m, ta_rel k s m -> answers s m) s m m' :
  ta_rel n s m -> env_reorg m m' -> exists s', runs s s' /\ ((exists m'', ta_rel n s' m'' /\ padded_star m'' m') \/ answers s' m').
Proof.
  intros (p & v & A & -> & -> & Ht & Hn & Hw) Hm.
  pose proof (le_sharp_state_wf _ _ (ta_le_raw _ _ p Ht) Hw) as HwM.
  pose proof (al_ab_eps v A p Ht) as HE.
  destruct (own_split_l _ _ (own_perm _ _ (ab_eps A p) (own_of_wf _ HwM))) as [HlA _].
  destruct (own_split_l _ _ (own_perm _ _ (al_eps v p) (own_of_wf _ Hw))) as [Hlv _].
  assert (Hnb : forall l, ~ state_contains_shr_bor l (add_abss A p) -> ~ state_contains_shr_bor l (add_last v p)).
  { intros l H Hc; apply H; apply eps_shr_bor; destruct (proj1 (eps_shr_bor _ _) Hc) as (t & Hi); exists t; exact (Permutation_in _ HE Hi). }
  assert (Hsl : forall l, state_contains_shr_loan l (add_abss A p) -> state_contains_shr_loan l (add_last v p)).
  { intros l H; apply eps_shr_loan; destruct (proj1 (eps_shr_loan _ _) H) as (t & Hi); exists t; exact (Permutation_in _ (Permutation_sym HE) Hi). }
  pose proof Hm as Hm0; remember (add_abss A p) as m eqn:Em.
  destruct Hm as [l w pi o o' Hnb0 Hg | o o' fp l t Hnbv Hna Hf Hl Hu
                 | o o1 o2 fp owner l w t Hnbv Hna Hf Hnl Hu Hg Hty
                 | x res hd tl an fr He].
  (* ReorgEndShrLoan *)
  - pose proof (give_back_applies _ _ _ _ _ Hg) as Hf.
    subst o; destruct (ab_fp_inv _ _ _ _ Hf) as [(j & i & X & e & Epi & Hj & Hi & Hde) | [Hne Hf']].
    + assert (HeA : In e (concat A)) by (apply in_concat; exists X; split; [exact (nth_error_In _ _ Hj) | exact (nth_error_In _ _ Hi)]).
      destruct (ta_loan_at _ _ _ _ _ Ht HeA Hde (or_introl (ex_intro _ l (ex_intro _ w eq_refl)))) as [Ed <-].
      destruct pi as [va d]; cbn [fst snd] in Epi, Ed; subst va d.
      destruct (ab_give_back_tail _ _ _ _ _ _ _ Hg) as (X1 & Hj1 & Hi1 & Hw0 & ->).
      rewrite Hj in Hj1; injection Hj1 as <-.
      destruct (ta_loan_from _ _ Ht _ HeA (or_introl (ex_intro _ l (ex_intro _ w eq_refl)))) as (dl & Hdl).
      assert (Hbw : no_bottoms w)
        by exact (bp_under _ _ _ (wf_bots _ Hw _ (in_vals_last _ _)) (dp_applies_app _ _ _ _ _ Hdl (DPUnloan _ _ _ _ (DPNil w))) (or_introl (in_or_app _ _ _ (or_intror (in_eq _ _))))).
      assert (Hc : count_occ Nat.eq_dec (loan_labs (val_eps v)) l = 1) by (apply nodup_count; [exact Hlv | exact (loan_in_eps _ _ _ _ Hdl (Nat.eqb_refl l))]).
      apply (ta_close n v p (val_set dl v w) p (fne (map (rmL l) A)) _ Hw).
      * apply (ReorgEndShrLoan l w (Inanons (length (anons p)), dl)); [exact (Hnb _ Hnb0) |].
        apply GiveBackInPlace; [apply not_abs_path; intros r0 i0 E; discriminate E | exists v; split; [apply get_last | exact Hdl] |].
        rewrite <- write_last; apply state_updates_write; split; [exists (VShrLoan l w); split; [exists v; split; [apply get_last | exact Hdl] | reflexivity] | reflexivity].
      * exact (ta_loan_end _ _ Ht _ _ l w Hdl (Nat.eqb_refl l) Hc Hw0 Hbw eq_refl).
      * exact (Nat.le_trans _ _ _ (len_fne_map _ _) Hn).
      * rewrite (rmL_unique _ _ _ _ _ _ Hj Hi (Nat.eqb_refl l) HlA); apply rt_step, pad_fne.
    + destruct (ab_give_back _ _ _ _ _ _ Hne Hg) as (p' & Hg' & ->).
      apply (ta_close n v p v p' A _ Hw (ReorgEndShrLoan l w pi _ _ (Hnb _ Hnb0) (al_up_give_back _ _ _ _ _ _ Hg')) Ht Hn (rt_refl _ _ _)).
  (* ReorgEndShrBor *)
  - subst o; destruct (ab_fp_inv _ _ _ _ Hf) as [(j & i & X & e & Epi & _) | [Hne Hf']]; [exfalso; apply Hna; exists (length (abs p) + j), i; exact Epi |].
    destruct (ab_updates _ _ _ _ _ Hne Hu) as (p' & Hu' & ->).
    apply (ta_close n v p v p' A _ Hw (ReorgEndShrBor _ _ fp l t Hnbv Hna (al_fp _ _ _ _ Hf') (Hsl _ Hl) (al_up_updates _ _ _ _ _ Hu')) Ht Hn (rt_refl _ _ _)).
  (* ReorgEndMutBor *)
  - subst o; destruct (ab_fp_inv _ _ _ _ Hf) as [(j & i & X & e & Epi & _) | [Hne Hf']]; [exfalso; apply Hna; exists (length (abs p) + j), i; exact Epi |].
    destruct (ab_updates _ _ _ _ _ Hne Hu) as (p2 & Hu' & ->).
    destruct (ab_fp_inv _ _ _ _ (give_back_applies _ _ _ _ _ Hg)) as [(j & i & X & e & Eo & Hj & Hi & Hde) | [Hneo Ho']].
    + assert (HeA : In e (concat A)) by (apply in_concat; exists X; split; [exact (nth_error_In _ _ Hj) | exact (nth_error_In _ _ Hi)]).
      destruct (ta_loan_at _ _ _ _ _ Ht HeA Hde (or_intror (ex_intro _ l (ex_intro _ t eq_refl)))) as [Ed <-].
      destruct owner as [va d]; cbn [fst snd] in Eo, Ed; subst va d.
      destruct (ab_give_back_tail _ _ _ _ _ _ _ Hg) as (X1 & Hj1 & Hi1 & Hw0 & ->).
      rewrite Hj in Hj1; injection Hj1 as <-.
      destruct (ta_loan_from _ _ Ht _ HeA (or_intror (ex_intro _ l (ex_intro _ t eq_refl)))) as (dl & Hdl).
      assert (Hbw : no_bottoms w).
      { destruct Hf' as (y & Hgy & Hdy).
        apply (bp_under y (snd fp ++ [PiUnbor])); [| exact (dp_applies_app _ _ _ _ _ Hdy (DPUnbor _ _ _ _ (DPNil _))) | right; apply in_or_app; right; left; reflexivity].
        apply (sall_get bot_plain (fst fp) (add_last v p)); [exact (wf_bots _ Hw) |].
        rewrite (get_not_last _ _ _ (valid_not_last _ _ _ Hgy)); exact Hgy. }
      assert (Hc : count_occ Nat.eq_dec (loan_labs (val_eps v)) l = 1) by (apply nodup_count; [exact Hlv | exact (loan_in_eps _ _ _ _ Hdl (Nat.eqb_refl l))]).
      apply (ta_close n v p (val_set dl v w) p2 (fne (map (rmL l) A)) _ Hw).
      * assert (HfL : fp_applies (Inanons (length (anons p2)), dl) (add_last v p2) (VMutLoan l t)) by (exists v; split; [apply get_last | exact Hdl]).
        apply (ReorgEndMutBor _ (add_last v p2) _ fp (Inanons (length (anons p2)), dl) l w t Hnbv Hna (al_fp _ _ _ _ Hf') Hnl).
        -- exact (al_up_updates _ _ _ _ _ Hu').
        -- apply GiveBackInPlace; [apply not_abs_path; intros r0 i0 E; discriminate E | exact HfL |].
           rewrite <- write_last; apply state_updates_write; split; [exists (VMutLoan l t); split; [exact HfL | exact Hty] | reflexivity].
        -- exact Hty.
      * exact (ta_loan_end _ _ Ht _ _ l w Hdl (Nat.eqb_refl l) Hc Hw0 Hbw Hty).
      * exact (Nat.le_trans _ _ _ (len_fne_map _ _) Hn).
      * rewrite (rmL_unique _ _ _ _ _ _ Hj Hi (Nat.eqb_refl l) HlA); apply rt_step, pad_fne.
    + destruct (ab_give_back _ _ _ _ _ _ Hneo Hg) as (p3 & Hg' & ->).
      apply (ta_close n v p v p3 A _ Hw (ReorgEndMutBor _ _ _ fp owner l w t Hnbv Hna (al_fp _ _ _ _ Hf') Hnl
                                          (al_up_updates _ _ _ _ _ Hu') (al_up_give_back _ _ _ _ _ _ Hg') Hty) Ht Hn (rt_refl _ _ _)).
  (* ReorgEndAbstraction *)
  - destruct p as [pf pa pb]; unfold add_abss in Em; cbn [frames anons abs] in Em; injection Em as E1 E2 E3; subst fr an.
    destruct (app_eq_app _ _ _ _ E3) as (l' & [[-> ->] | [-> Ex]]).
    + exact (ta_end_in n IH v pf pa pb l' x tl res Ht Hn Hw He).
    + destruct l' as [| y l'']; cbn in Ex; [subst A | injection Ex as <- ->].
      * replace (hd ++ tl) with (((hd ++ []) ++ []) ++ tl) by (rewrite !app_nil_r; reflexivity).
        exact (ta_end_in n IH v pf pa (hd ++ []) [] x tl res Ht Hn Hw He).
      * apply (ta_close n v _ v {| frames := pf; anons := res ++ pa; abs := hd ++ l'' |} A _ Hw).
        -- unfold add_last; cbn [frames anons abs]; rewrite <- app_assoc; exact (ReorgEndAbstraction _ _ _ _ _ _ He).
        -- exact Ht.
        -- exact Hn.
        -- unfold add_abss; cbn [frames anons abs]; rewrite <- app_assoc; apply rt_refl.
Qed.

Lemma ta_answers n : forall s m, ta_rel n s m -> answers s m.
Proof.
  induction n as [n IH] using lt_wf_ind; intros s m H.
  exact (rule_answers (ta_rel n) (ta_le n) (ta_step n IH) s m H).
Qed.

Lemma to_abs_answers frame v anons' abs' (a : list region_abs) :
  state_wf {| frames := frame; anons := v :: anons'; abs := abs' |} -> SymbolicSemantics.to_abs v a ->
  answers {| frames := frame; anons := v :: anons'; abs := abs' |} {| frames := frame; anons := anons'; abs := a ++ abs' |}.
Proof.
  intros Hw Ht; set (p := {| frames := frame; anons := anons'; abs := abs' |}).
  assert (Hle : le_sharp {| frames := frame; anons := v :: anons'; abs := abs' |} (add_last v p))
    by (apply rt_step, LePermAnons, Permutation_cons_append).
  apply (answers_trans _ (add_last v p)); [intro out; apply padded_runs; eexists; split; [apply pad_refl | apply reorder_anons, Permutation_cons_append] |].
  apply (answers_trans _ (add_abss a p)).
  - apply (ta_answers (length a)); exists p, v, a; split; [reflexivity | split; [reflexivity | split; [exact Ht | split; [apply Nat.le_refl | exact (le_sharp_state_wf _ _ Hle Hw)]]]].
  - intro out; apply padded_runs; eexists; split; [apply pad_refl | apply reorder_abs, Permutation_app_comm].
Qed.
