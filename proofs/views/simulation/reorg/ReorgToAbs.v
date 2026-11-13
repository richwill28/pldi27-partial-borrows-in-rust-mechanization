(*! [LeToAbs] answers every reorganisation run.  The left side is a state
    [p] with the moved value [v] as its last anonymous value; the right side
    is [p] with [to_abs v] appended to its abstractions.  An abstraction
    element is found in [v] by its label: a loan's and a mutable entry's
    label is unique, and two pieces of one shared label are equal.  The end
    of a mutable entry's abstraction is [LeMoveEntry], a symbolisation of
    the entry's content, then a smaller instance. *)

From Stdlib Require Import List Arith Lia Relations.Relation_Operators Permutation.
Require Import Mechanization.semantics.views.combined.PlusSemantics.
Require Import Mechanization.semantics.common.data.Base Mechanization.proofs.common.lib Mechanization.proofs.common.operations.CommonOperations.
Require Import Mechanization.proofs.views.common.operations.ViewsOperations.
Require Import Mechanization.proofs.views.combined.FreshLabel.
Require Import Mechanization.proofs.views.spec.StateWF.
Require Import Mechanization.proofs.views.combined.PlusSemantics.
Require Import Mechanization.proofs.views.symbolic.operations.ValueOperations.
Require Import Mechanization.proofs.views.invariants.StateWFPreservation.
Require Import Mechanization.proofs.views.invariants.Endpoints.
Require Import Mechanization.proofs.views.invariants.EntryLoans.
Require Import Mechanization.proofs.views.invariants.LabelsTyped.
Require Import Mechanization.proofs.views.invariants.VanillaWF.
Require Import Mechanization.proofs.views.simulation.reorg.ReorgReorder.
Require Import Mechanization.proofs.views.simulation.reorg.ReorgCongruence.
Require Import Mechanization.proofs.views.simulation.reorg.ReorgSymbolize.
Require Import Mechanization.proofs.views.simulation.reorg.ReorgMove.
Require Import Mechanization.proofs.views.simulation.reorg.ReorgMoveEntry.
Require Import Mechanization.proofs.views.simulation.reorg.ReorgFrozenLoan.
Require Import Mechanization.proofs.views.simulation.reorg.ReorgReborrowMut.
Require Import Mechanization.proofs.views.simulation.reorg.ReorgReborrowShared.
Import ListNotations.

(** * Where [to_abs] finds loans and entries *)

Definition is_loan (e : val) : Prop := (exists l w, e = VShrLoan l w) \/ (exists l t, e = VMutLoan l t).

Lemma loan_loc e : is_loan e -> exists l, is_borrow_loan l e.
Proof. intros [(l & w & ->) | (l & t & ->)]; exists l; [apply IsShrLoan | apply IsMutLoan]. Qed.

Lemma nolocs_loan v d e : val_has_no_locs v -> dp_applies d v e -> is_loan e -> False.
Proof. intros Hn Hd He; destruct (loan_loc _ He) as [l Hl]; exact (Hn l (VCL _ _ _ _ Hd Hl)). Qed.

Lemma to_abs_ne : forall v a, to_abs v a -> Forall (fun X => X <> []) a.
Proof.
  apply (to_abs_mut (fun v a _ => Forall (fun X => X <> []) a) (fun b a _ => Forall (fun X => X <> []) a)
                    (fun bc a _ => Forall (fun X => X <> []) a)); intros; try (repeat constructor; discriminate); try assumption.
  all: apply Forall_app; split; assumption.
Qed.

Lemma ta_loan_in : forall v a, to_abs v a -> forall d e, dp_applies d v e -> is_loan e -> In e (concat a).
Proof.
  apply (to_abs_mut (fun v a _ => forall d e, dp_applies d v e -> is_loan e -> In e (concat a))
                    (fun b a _ => forall l x d e, b = BMut l x -> dp_applies d x e -> is_loan e -> In e (concat a))
                    (fun bc a _ => forall q l x d e, vp_applies q bc (BMut l x) -> dp_applies d x e -> is_loan e -> In e (concat a))).
  - intros v Hn d e Hd He; exfalso; exact (nolocs_loan _ _ _ Hn Hd He).
  - intros v v' t a [-> | ->] _ IH d e Hd He; inversion Hd; subst;
      [destruct He as [(? & ? & E) | (? & ? & E)]; discriminate E | eapply IH; eassumption
      | destruct He as [(? & ? & E) | (? & ? & E)]; discriminate E | eapply IH; eassumption].
  - intros l t d e Hd _; inversion Hd; subst; left; reflexivity.
  - intros l v Hn d e Hd He; inversion Hd; subst; [left; reflexivity | exfalso; eapply nolocs_loan; eassumption].
  - intros vl al vr ar _ IHl _ IHr d e Hd He; rewrite concat_app; inversion Hd; subst;
      [destruct He as [(? & ? & E) | (? & ? & E)]; discriminate E | apply in_or_app; left; eapply IHl; eassumption
      | apply in_or_app; right; eapply IHr; eassumption].
  - intros t bc a _ IH d e Hd He; inversion Hd; subst; [destruct He as [(? & ? & E) | (? & ? & E)]; discriminate E | eapply IH; eassumption].
  - intros l t l' x d e E; discriminate E.
  - intros l v va _ _ _ IH l' x d e E Hd He; injection E as <- <-; cbn; right; rewrite app_nil_r; exact (IH _ _ Hd He).
  - intros k l x d e E; discriminate E.
  - intros q b a _ IH q' l x d e Hv Hd He; inversion Hv; subst; exact (IH l x d e eq_refl Hd He).
  - intros b0 b1 a0 a1 _ IH0 _ IH1 q l x d e Hv Hd He; rewrite concat_app; apply in_or_app; inversion Hv; subst;
      [left; eapply IH0 | right; eapply IH1]; first [reflexivity | eassumption].
Qed.

Lemma ta_mut_content : forall v a, to_abs v a -> forall d t bc q l x, dp_applies d v (VBorrow t bc) -> vp_applies q bc (BMut l x) ->
  no_borrows x /\ no_bottoms x.
Proof.
  apply (to_abs_mut (fun v a _ => forall d t bc q l x, dp_applies d v (VBorrow t bc) -> vp_applies q bc (BMut l x) -> no_borrows x /\ no_bottoms x)
                    (fun b a _ => forall l x, b = BMut l x -> no_borrows x /\ no_bottoms x)
                    (fun bc a _ => forall q l x, vp_applies q bc (BMut l x) -> no_borrows x /\ no_bottoms x)).
  - intros v Hn d t bc q l x Hd Hv; exfalso; destruct (live_loc (BMut l x) ltac:(discriminate) t bc q Hv) as [l' Hl]; exact (Hn l' (VCL _ _ _ _ Hd Hl)).
  - intros v v' t' a [-> | ->] _ IH d t bc q l x Hd Hv; inversion Hd; subst; eapply IH; eassumption.
  - intros l' t' d t bc q l x Hd; inversion Hd.
  - intros l' v Hn d t bc q l x Hd Hv; inversion Hd; subst; exfalso.
    destruct (live_loc (BMut l x) ltac:(discriminate) t bc q Hv) as [l2 Hl]; exact (Hn l2 (VCL _ _ _ _ ltac:(eassumption) Hl)).
  - intros vl al vr ar _ IHl _ IHr d t bc q l x Hd Hv; inversion Hd; subst; [eapply IHl | eapply IHr]; eassumption.
  - intros t' bc' a _ IH d t bc q l x Hd Hv; inversion Hd as [| | | | | | t0 bc0 q0 l0 x0 sv d0 Hv0 Hd0]; subst.
    + exact (IH _ _ _ Hv).
    + destruct (IH _ _ _ Hv0) as [[Hm Hs] _]; exfalso; destruct (live_loc (BMut l x) ltac:(discriminate) t bc q Hv) as [l2 Hl].
      inversion Hl as [? ? Hm' | ? ? Hs' | |]; subst; [apply Hm | apply Hs]; exists d0, l2, (VBorrow t bc); split; assumption.
  - intros l' t l x E; discriminate E.
  - intros l' v va Hnb Hnbt _ _ l x E; injection E as <- <-; split; assumption.
  - intros k l x E; discriminate E.
  - intros q b a _ IH q' l x Hv; inversion Hv; subst; eapply IH; reflexivity.
  - intros b0 b1 a0 a1 _ IH0 _ IH1 q l x Hv; inversion Hv; subst; [eapply IH0 | eapply IH1]; reflexivity.
Qed.

Lemma ta_entry_out : forall v a, to_abs v a -> forall d t bc q b, dp_applies d v (VBorrow t bc) -> vp_applies q bc b ->
  (forall k, b <> BDead k) -> ~ dp_inside_borrowed_val d.
Proof.
  apply (to_abs_mut (fun v a _ => forall d t bc q b, dp_applies d v (VBorrow t bc) -> vp_applies q bc b -> (forall k, b <> BDead k) -> ~ dp_inside_borrowed_val d)
                    (fun b a _ => True) (fun bc a _ => True)); try (intros; exact I).
  - intros v Hn d t bc q b Hd Hv Hb; exfalso; destruct (live_loc b Hb t bc q Hv) as [l Hl]; exact (Hn l (VCL _ _ _ _ Hd Hl)).
  - intros v v' t' a [-> | ->] _ IH d t bc q b Hd Hv Hb; inversion Hd; subst;
      intros [Hi | (q' & Hi)]; (eapply IH; [eassumption | eassumption | exact Hb |]); cbn in Hi; destruct Hi as [E | Hi]; try discriminate E;
      solve [left; exact Hi | right; exists q'; exact Hi].
  - intros l t' d t bc q b Hd; inversion Hd.
  - intros l v Hn d t bc q b Hd Hv Hb; inversion Hd; subst; exfalso.
    destruct (live_loc b Hb t bc q Hv) as [l2 Hl]; exact (Hn l2 (VCL _ _ _ _ ltac:(eassumption) Hl)).
  - intros vl al vr ar _ IHl _ IHr d t bc q b Hd Hv Hb; inversion Hd; subst;
      intros [Hi | (q' & Hi)]; [eapply IHl | eapply IHl | eapply IHr | eapply IHr]; try eassumption; cbn in Hi; destruct Hi as [E | Hi]; try discriminate E;
      solve [left; exact Hi | right; exists q'; exact Hi].
  - intros t' bc' a Hc _ d t bc q b Hd Hv Hb; inversion Hd as [| | | | | | t0 bc0 q0 l0 x0 sv d0 Hv0 Hd0]; subst.
    + intros [[] | (? & [])].
    + exfalso; destruct (ta_mut_content _ _ (ToAbsBorrow t' _ _ Hc) [] _ _ _ _ _ (DPNil _) Hv0) as [[Hm Hs] _].
      destruct (live_loc b Hb t bc q Hv) as [l2 Hl].
      inversion Hl as [? ? Hm' | ? ? Hs' | |]; subst; [apply Hm | apply Hs]; exists d0, l2, (VBorrow t bc); split; assumption.
Qed.

Lemma ta_nil_nolocs x va : to_abs x va -> concat va = [] -> no_borrows x -> val_has_no_locs x.
Proof.
  intros Ht E [Hm Hs] l Hc; inversion Hc as [? d ? sv Hd Hl]; subst.
  inversion Hl as [? ? Hm' | ? ? Hs' | ? t | ? w]; subst.
  - apply Hm; exists d, l, sv; split; assumption.
  - apply Hs; exists d, l, sv; split; assumption.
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

Lemma loan_labs_flat_map es l : In l (loan_labs es) <-> exists k, In (ELoan k l) es.
Proof.
  split; [intro H; destruct (loan_labs_in _ _ H) as (e & He & _ & k & ->); exists k; exact He |].
  intros (k & H); apply in_flat_map; exists (ELoan k l); split; [exact H | left; reflexivity].
Qed.

Lemma rmL_id v a l : to_abs v a -> ~ In l (loan_labs (val_eps v)) -> map (rmL l) a = a.
Proof.
  intros Ht Hn; pose proof (to_abs_eps _ _ Ht) as HP.
  rewrite <- map_id; apply map_ext_in; intros X HX; unfold rmL; rewrite <- (filter_true X) at 2.
  apply filter_ext_in; intros e He; destruct (loan_lab l e) eqn:E; [| reflexivity]; exfalso; apply Hn.
  destruct (proj1 (loan_labs_flat_map _ _) (loan_lab_eps _ _ E)) as (k & Hk).
  apply loan_labs_flat_map; exists k; apply (Permutation_in _ (Permutation_sym HP)), in_flat_map; exists e; split; [apply in_concat; exists X; split; assumption | exact Hk].
Qed.

Lemma loan_in_eps d v e l : dp_applies d v e -> loan_lab l e = true -> In l (loan_labs (val_eps v)).
Proof.
  intros Hd E; destruct (proj1 (loan_labs_flat_map _ _) (loan_lab_eps _ _ E)) as (k & Hk).
  apply loan_labs_flat_map; exists k; exact (eps_of_dp _ _ _ _ Hd Hk).
Qed.

Definition clean (y : val) : Prop := no_borrows y /\ no_bottoms y.

Lemma clean_set d x e w : clean x -> dp_applies d x e -> val_has_no_locs w -> no_bottoms w -> ty_of w = ty_of e -> clean (val_set d x w).
Proof.
  intros [Hnb Hbt] Hd Hw Hwb Ht.
  assert (Hu : val_updates d x w (val_set d x w)) by (apply val_updates_set; split; [exists e; split; [exact Hd | exact Ht] | reflexivity]).
  assert (Hnw : no_borrows w) by (split; intros (d' & l & sv & Hd' & Ha); apply (Hw l); [exact (VCL _ _ _ _ Hd' (IsMutEntry _ _ Ha)) | exact (VCL _ _ _ _ Hd' (IsShrEntry _ _ Ha))]).
  pose proof (val_updates_nbr _ _ _ _ Hu (nbr_of _ Hbt Hnb) (nbr_of _ Hwb Hnw)) as Hn.
  assert (Hb : nob is_bot (val_set d x w)).
  { apply (val_updates_nob _ is_bot_leafy _ _ _ _ Hu); intros dq sv Hs (t & ->); [apply Hbt | apply Hwb]; left; exists dq, t; exact Hs. }
  split.
  - split; intros (d' & l & sv & Hd' & Ha); inversion Ha; subst; exact (Hn _ _ _ Hd').
  - intros [(d' & t & Hd') | (d' & t & bc & Hd' & _)]; [exact (Hb _ _ Hd' (ex_intro _ t eq_refl)) | exact (Hn _ _ _ Hd')].
Qed.

Lemma ta_loan_end : forall v a, to_abs v a -> forall d e l w, dp_applies d v e -> loan_lab l e = true ->
  count_occ Nat.eq_dec (loan_labs (val_eps v)) l = 1 -> val_has_no_locs w -> no_bottoms w -> ty_of w = ty_of e ->
  to_abs (val_set d v w) (fne (map (rmL l) a)).
Proof.
  apply (to_abs_mut
    (fun v a _ => forall d e l w, dp_applies d v e -> loan_lab l e = true ->
       count_occ Nat.eq_dec (loan_labs (val_eps v)) l = 1 -> val_has_no_locs w -> no_bottoms w -> ty_of w = ty_of e ->
       to_abs (val_set d v w) (fne (map (rmL l) a)))
    (fun b a _ => forall l' x d e l w, b = BMut l' x -> dp_applies d x e -> loan_lab l e = true ->
       count_occ Nat.eq_dec (loan_labs (val_eps x)) l = 1 -> val_has_no_locs w -> no_bottoms w -> ty_of w = ty_of e ->
       entry_to_abs (BMut l' (val_set d x w)) (fne (map (rmL l) a)))
    (fun bc a _ => forall q l' x d e l w, vp_applies q bc (BMut l' x) -> dp_applies d x e -> loan_lab l e = true ->
       count_occ Nat.eq_dec (loan_labs (content_eps bc)) l = 1 -> val_has_no_locs w -> no_bottoms w -> ty_of w = ty_of e ->
       content_to_abs (content_map q (val_map d (fun _ => w)) bc) (fne (map (rmL l) a)))).
  - intros v Hn d e l w Hd E; exfalso; exact (nolocs_loan _ _ _ Hn Hd (lab_loan _ _ E)).
  - intros v v' t a Hv _ IH d e l w Hd E Hc Hw Hwb Ht; destruct Hv as [-> | ->]; inversion Hd; subst; try (cbn in E; discriminate E); cbn [val_set val_map].
    + exact (ToAbsSum _ _ t _ (or_introl eq_refl) (IH _ _ _ _ ltac:(eassumption) E Hc Hw Hwb Ht)).
    + exact (ToAbsSum _ _ t _ (or_intror eq_refl) (IH _ _ _ _ ltac:(eassumption) E Hc Hw Hwb Ht)).
  - intros l0 t d e l w Hd E _ Hw _ _; inversion Hd; subst; cbn in E; apply Nat.eqb_eq in E; subst.
    cbn; rewrite Nat.eqb_refl; cbn; apply ToAbsEmpty; exact Hw.
  - intros l0 v Hn d e l w Hd E _ Hw _ _; inversion Hd; subst.
    + cbn in E; apply Nat.eqb_eq in E; subst; cbn; rewrite Nat.eqb_refl; cbn; apply ToAbsEmpty; exact Hw.
    + exfalso; exact (nolocs_loan _ _ _ Hn ltac:(eassumption) (lab_loan _ _ E)).
  - intros vl al vr ar Hl IHl Hr IHr d e l w Hd E Hc Hw Hwb Ht; cbn in Hc; rewrite loan_labs_app in Hc; inversion Hd; subst; try (cbn in E; discriminate E).
    + cbn; rewrite map_app, fne_app, (rmL_id _ _ _ Hr (count_split _ _ _ Hc (loan_in_eps _ _ _ _ ltac:(eassumption) E))), (fne_ne _ (to_abs_ne _ _ Hr)).
      apply ToAbsPair; [eapply IHl; try eassumption; exact (count_in_l _ _ _ Hc (count_split _ _ _ Hc (loan_in_eps _ _ _ _ ltac:(eassumption) E))) | exact Hr].
    + cbn; rewrite map_app, fne_app, (rmL_id _ _ _ Hl (count_split_r _ _ _ Hc (loan_in_eps _ _ _ _ ltac:(eassumption) E))), (fne_ne _ (to_abs_ne _ _ Hl)).
      apply ToAbsPair; [exact Hl | eapply IHr; try eassumption; exact (count_in_r _ _ _ Hc (count_split_r _ _ _ Hc (loan_in_eps _ _ _ _ ltac:(eassumption) E)))].
  - intros t bc a _ IH d e l w Hd E Hc Hw Hwb Ht; inversion Hd; subst; [cbn in E; discriminate E |].
    apply ToAbsBorrow; rewrite val_eps_borrow in Hc; eapply IH; eassumption.
  - intros l0 t l' x d e l w E'; discriminate E'.
  - intros l0 v va Hnb Hnbt Hv IH l' x d e l w E' Hd E Hc Hw Hwb Ht; injection E' as <- <-.
    destruct (clean_set _ _ _ _ (conj Hnb Hnbt) Hd Hw Hwb Ht) as [Hnb' Hnbt'].
    assert (Hty : ty_of (val_set d v w) = ty_of v) by (eapply val_updates_ty; apply val_updates_set; split; [exists e; split; eassumption | reflexivity]).
    replace (fne (map (rmL l) [VBorrow (ty_of v) (SingleBorrow VPEpsilon (BMut l0 (VIgnored (ty_of v)))) :: concat va]))
      with [VBorrow (ty_of (val_set d v w)) (SingleBorrow VPEpsilon (BMut l0 (VIgnored (ty_of (val_set d v w))))) :: concat (fne (map (rmL l) va))]
      by (rewrite Hty, concat_fne, <- rmL_concat; reflexivity).
    apply EntryToAbsMut; [exact Hnb' | exact Hnbt' | eapply IH; eassumption].
  - intros k l' x d e l w E'; discriminate E'.
  - intros q b a _ IH q' l' x d e l w Hv Hd E Hc Hw Hwb Ht; inversion Hv; subst; cbn; rewrite vp_eqb_refl.
    apply ContentToAbsSingle; cbn in Hc; eapply IH; [reflexivity | eassumption ..].
  - intros b0 b1 a0 a1 H0 IH0 H1 IH1 q l' x d e l w Hv Hd E Hc Hw Hwb Ht; cbn in Hc; rewrite loan_labs_app in Hc.
    rewrite map_app, fne_app; inversion Hv; subst; cbn.
    + assert (Hin : In l (loan_labs (entry_eps val_eps (BMut l' x)))) by (exact (loan_in_eps _ _ _ _ Hd E)).
      rewrite (rmL_id (VBorrow (ty_of x) (SingleBorrow VPEpsilon b1)) a1 l (ToAbsBorrow _ _ _ (ContentToAbsSingle _ _ _ H1)) (count_split _ _ _ Hc Hin)).
      rewrite (fne_ne _ (to_abs_ne _ _ (ToAbsBorrow (ty_of x) _ _ (ContentToAbsSingle VPEpsilon _ _ H1)))).
      apply ContentToAbsDouble; [eapply IH0; [reflexivity | eassumption | eassumption | exact (count_in_l _ _ _ Hc (count_split _ _ _ Hc Hin)) | eassumption ..] | exact H1].
    + assert (Hin : In l (loan_labs (entry_eps val_eps (BMut l' x)))) by (exact (loan_in_eps _ _ _ _ Hd E)).
      rewrite (rmL_id (VBorrow (ty_of x) (SingleBorrow VPEpsilon b0)) a0 l (ToAbsBorrow _ _ _ (ContentToAbsSingle _ _ _ H0)) (count_split_r _ _ _ Hc Hin)).
      rewrite (fne_ne _ (to_abs_ne _ _ (ToAbsBorrow (ty_of x) _ _ (ContentToAbsSingle VPEpsilon _ _ H0)))).
      apply ContentToAbsDouble; [exact H0 | eapply IH1; [reflexivity | eassumption | eassumption | exact (count_in_r _ _ _ Hc (count_split_r _ _ _ Hc Hin)) | eassumption ..]].
Qed.

(** * Killing a live entry inside the moved value *)

Lemma ta_kill : forall v a, to_abs v a -> forall d t bc q b, dp_applies d v (VBorrow t bc) -> vp_applies q bc b -> (forall k, b <> BDead k) ->
  exists j X, nth_error a j = Some X /\ entry_to_abs b [X] /\ to_abs (val_map d (kill_node q (entry_mode b)) v) (remove_nth j a).
Proof.
  apply (to_abs_mut
    (fun v a _ => forall d t bc q b, dp_applies d v (VBorrow t bc) -> vp_applies q bc b -> (forall k, b <> BDead k) ->
       exists j X, nth_error a j = Some X /\ entry_to_abs b [X] /\ to_abs (val_map d (kill_node q (entry_mode b)) v) (remove_nth j a))
    (fun b a _ => (forall k, b <> BDead k) -> exists X, a = [X])
    (fun bc a _ => forall q b, vp_applies q bc b -> (forall k, b <> BDead k) ->
       exists j X, nth_error a j = Some X /\ entry_to_abs b [X] /\ content_to_abs (content_upd q (fun _ => BDead (entry_mode b)) bc) (remove_nth j a))).
  - intros v Hn d t bc q b Hd Hv Hb; exfalso; destruct (live_loc b Hb t bc q Hv) as [l Hl]; exact (Hn l (VCL _ _ _ _ Hd Hl)).
  - intros v v' t' a Hv _ IH d t bc q b Hd Hq Hb; destruct Hv as [-> | ->]; inversion Hd; subst; cbn [val_map];
      destruct (IH _ _ _ _ _ ltac:(eassumption) Hq Hb) as (j & X & Hj & HX & Ht); exists j, X; (split; [exact Hj | split; [exact HX |]]);
      [exact (ToAbsSum _ _ t' _ (or_introl eq_refl) Ht) | exact (ToAbsSum _ _ t' _ (or_intror eq_refl) Ht)].
  - intros l t' d t bc q b Hd; inversion Hd.
  - intros l v Hn d t bc q b Hd Hq Hb; inversion Hd; subst; exfalso.
    destruct (live_loc b Hb t bc q Hq) as [l2 Hl]; exact (Hn l2 (VCL _ _ _ _ ltac:(eassumption) Hl)).
  - intros vl al vr ar Hl IHl Hr IHr d t bc q b Hd Hq Hb; inversion Hd; subst; cbn [val_map].
    + destruct (IHl _ _ _ _ _ ltac:(eassumption) Hq Hb) as (j & X & Hj & HX & Ht).
      assert (Hjl : j < length al) by (apply nth_error_Some; rewrite Hj; discriminate).
      exists j, X; split; [rewrite nth_error_app1 by exact Hjl; exact Hj | split; [exact HX |]].
      rewrite remove_nth_app_l by exact Hjl; exact (ToAbsPair _ _ _ _ Ht Hr).
    + destruct (IHr _ _ _ _ _ ltac:(eassumption) Hq Hb) as (j & X & Hj & HX & Ht).
      exists (length al + j), X; split; [rewrite nth_error_app2, Nat.add_comm, Nat.add_sub by lia; exact Hj | split; [exact HX |]].
      rewrite remove_nth_app_r, Nat.add_comm, Nat.add_sub by lia; exact (ToAbsPair _ _ _ _ Hl Ht).
  - intros t' bc' a Hc IH d t bc q b Hd Hq Hb; inversion Hd as [| | | | | | t0 bc0 q0 l0 x0 sv d0 Hv0 Hd0]; subst.
    + destruct (IH _ _ Hq Hb) as (j & X & Hj & HX & Ht); exists j, X; split; [exact Hj | split; [exact HX |]].
      cbn [val_map kill_node]; exact (ToAbsBorrow _ _ _ Ht).
    + exfalso; destruct (ta_mut_content _ _ (ToAbsBorrow t _ _ Hc) [] _ _ _ _ _ (DPNil _) Hv0) as [Hnb _].
      exact (live_in_noborrows _ _ _ _ _ _ Hnb Hd0 Hq Hb).
  - intros l t _; exists [VBorrow t (SingleBorrow VPEpsilon (BShared l t))]; reflexivity.
  - intros l v va _ _ _ _ _; eexists; reflexivity.
  - intros k Hk; exfalso; exact (Hk k eq_refl).
  - intros q b a He IH q' b' Hq Hb; inversion Hq; subst; destruct (IH Hb) as (X & ->).
    exists 0, X; split; [reflexivity | split; [exact He |]]; cbn; rewrite vp_eqb_refl; exact (ContentToAbsSingle _ _ _ (EntryToAbsDead _)).
  - intros b0 b1 a0 a1 H0 IH0 H1 IH1 q b Hq Hb; inversion Hq; subst.
    + destruct (IH0 Hb) as (X & ->); exists 0, X; split; [reflexivity | split; [exact H0 |]].
      cbn; exact (ContentToAbsDouble _ _ _ _ (EntryToAbsDead _) H1).
    + destruct (IH1 Hb) as (X & ->); exists (length a0), X; split; [rewrite nth_error_app2, Nat.sub_diag by lia; reflexivity | split; [exact H1 |]].
      cbn; rewrite <- (Nat.add_0_r (length a0)), remove_nth_app_r, Nat.add_comm, Nat.add_sub by lia; cbn.
      exact (ContentToAbsDouble _ _ _ _ H0 (EntryToAbsDead _)).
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
  destruct (Nat.eq_dec 0 0) as [_ | ]; [| lia].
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

Lemma ab_updates_entry fea b m' : ~ in_tail (fst fea) -> state_updates_entry fea (add_abss A p) b m' ->
  exists p', state_updates_entry fea p b p' /\ m' = add_abss A p'.
Proof.
  intros Hne Hu; destruct fea as [va [d q]].
  destruct (state_updates_entry_inv _ _ _ _ Hu) as (t & bc & bc' & Hp & Hb & Hup); unfold fea_path, fea_vp in *; cbn [fst snd] in *.
  destruct (ab_fp_inv _ _ Hp) as [(j & i & X & e & E & _) | [_ Hp']]; [exfalso; apply Hne; exists j, i; exact E |].
  destruct (ab_updates (va, d) _ _ Hne Hup) as (p' & Hu' & ->).
  exists p'; split; [exact (state_updates_entry_at (va, d) q _ _ _ _ _ _ Hp' Hb Hu') | reflexivity].
Qed.

Lemma ab_fea_inv fea b : fea_applies fea (add_abss A p) b -> in_tail (fst fea) \/ (~ in_tail (fst fea) /\ fea_applies fea p b).
Proof.
  intro Hb; destruct fea as [va [d q]]; destruct (fea_applies_inv _ _ _ Hb) as (t & bc & Hp & Hv); unfold fea_path, fea_vp in *; cbn [fst snd] in *.
  destruct (ab_fp_inv _ _ Hp) as [(j & i & X & e & E & _) | [Hne Hp']]; [left; exists j, i; exact E |].
  right; split; [exact Hne | exact (fea_applies_at (va, d) q _ _ _ _ Hp' Hv)].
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

Lemma not_abs_tail p va d : in_tail p va -> fp_inside_region_abs (va, d).
Proof. intros (j & i & ->); exists (length (abs p) + j), i; reflexivity. Qed.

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

Lemma al_up_updates_entry v p fea b p' : state_updates_entry fea p b p' -> state_updates_entry fea (add_last v p) b (add_last v p').
Proof.
  intro Hu; destruct fea as [va [d q]]; destruct (state_updates_entry_inv _ _ _ _ Hu) as (t & bc & bc' & Hp & Hb & Hup).
  unfold fea_path, fea_vp in *; cbn [fst snd] in *.
  exact (state_updates_entry_at (va, d) q _ _ _ _ _ _ (al_fp _ _ _ _ Hp) Hb (al_up_updates _ _ _ _ _ Hup)).
Qed.

Lemma al_ab_eps v A p : to_abs v A -> Permutation (state_eps (add_last v p)) (state_eps (add_abss A p)).
Proof.
  intro Ht; eapply perm_trans; [apply al_eps |]; eapply perm_trans; [| apply Permutation_sym, ab_eps].
  apply Permutation_app_head, to_abs_eps, Ht.
Qed.

(** * The pieces [to_abs] builds *)

Definition mpiece (l : loc) (x : val) (va : list region_abs) : region_abs :=
  VBorrow (ty_of x) (SingleBorrow VPEpsilon (BMut l (VIgnored (ty_of x)))) :: concat va.

Lemma ta_pieces : forall v a, to_abs v a -> forall X, In X a ->
  (exists l t, X = [VMutLoan l t]) \/ (exists l w, X = [VShrLoan l w] /\ val_has_no_locs w) \/ (exists l u, X = [shr_ref l u]) \/
  (exists l x va, X = mpiece l x va /\ to_abs x va /\ no_borrows x /\ no_bottoms x).
Proof.
  apply (to_abs_mut
    (fun v a _ => forall X, In X a -> (exists l t, X = [VMutLoan l t]) \/ (exists l w, X = [VShrLoan l w] /\ val_has_no_locs w) \/ (exists l u, X = [shr_ref l u]) \/
       (exists l x va, X = mpiece l x va /\ to_abs x va /\ no_borrows x /\ no_bottoms x))
    (fun b a _ => forall X, In X a -> (exists l t, X = [VMutLoan l t]) \/ (exists l w, X = [VShrLoan l w] /\ val_has_no_locs w) \/ (exists l u, X = [shr_ref l u]) \/
       (exists l x va, X = mpiece l x va /\ to_abs x va /\ no_borrows x /\ no_bottoms x))
    (fun bc a _ => forall X, In X a -> (exists l t, X = [VMutLoan l t]) \/ (exists l w, X = [VShrLoan l w] /\ val_has_no_locs w) \/ (exists l u, X = [shr_ref l u]) \/
       (exists l x va, X = mpiece l x va /\ to_abs x va /\ no_borrows x /\ no_bottoms x))).
  - intros v Hn X HX; destruct HX.
  - intros v v' t a _ _ IH X HX; exact (IH X HX).
  - intros l t X [<- | []]; left; eauto.
  - intros l w Hw X [<- | []]; right; left; eauto.
  - intros vl al vr ar _ IHl _ IHr X HX; apply in_app_or in HX as [HX | HX]; [exact (IHl X HX) | exact (IHr X HX)].
  - intros t bc a _ IH X HX; exact (IH X HX).
  - intros l t X [<- | []]; right; right; left; exists l, t; reflexivity.
  - intros l v va Hnb Hbt Hv _ X [<- | []]; right; right; right; exists l, v, va; split; [reflexivity | split; [exact Hv | split; [exact Hnb | exact Hbt]]].
  - intros k X [].
  - intros q b a _ IH X HX; exact (IH X HX).
  - intros b0 b1 a0 a1 _ IH0 _ IH1 X HX; apply in_app_or in HX as [HX | HX]; [exact (IH0 X HX) | exact (IH1 X HX)].
Qed.

Lemma ta_dead_nil : forall v a, to_abs v a -> no_borrows v -> forall X, In X a -> (exists l t, X = [VMutLoan l t]) \/ (exists l w, X = [VShrLoan l w] /\ val_has_no_locs w).
Proof.
  apply (to_abs_mut
    (fun v a _ => no_borrows v -> forall X, In X a -> (exists l t, X = [VMutLoan l t]) \/ (exists l w, X = [VShrLoan l w] /\ val_has_no_locs w))
    (fun b a _ => entry_dead b = true -> a = [])
    (fun bc a _ => (forall q b, vp_applies q bc b -> entry_dead b = true) -> a = [])).
  - intros v Hn _ X [].
  - intros v v' t a Hv _ IH Hnb X HX; destruct Hv as [-> | ->];
      [exact (IH (no_borrows_dp _ _ _ (DPLeft _ _ _ _ (DPNil _)) Hnb) X HX) | exact (IH (no_borrows_dp _ _ _ (DPRight _ _ _ _ (DPNil _)) Hnb) X HX)].
  - intros l t _ X [<- | []]; left; eauto.
  - intros l w Hw _ X [<- | []]; right; eauto.
  - intros vl al vr ar _ IHl _ IHr Hnb X HX; apply in_app_or in HX as [HX | HX];
      [exact (IHl (no_borrows_dp _ _ _ (DPPair0 _ _ _ _ (DPNil _)) Hnb) X HX) | exact (IHr (no_borrows_dp _ _ _ (DPPair1 _ _ _ _ (DPNil _)) Hnb) X HX)].
  - intros t bc a _ IH Hnb X HX; rewrite IH in HX; [destruct HX |]; intros q b Hq.
    destruct b as [l x | l u | k]; [| | reflexivity]; exfalso; exact (live_in_noborrows _ _ _ _ _ _ Hnb (DPNil _) Hq ltac:(discriminate)).
  - intros l t E; discriminate E.
  - intros l v va _ _ _ _ E; discriminate E.
  - intros k _; reflexivity.
  - intros q b a _ IH H; apply IH; exact (H q b (EntrySingle q b)).
  - intros b0 b1 a0 a1 _ IH0 _ IH1 H; rewrite IH0, IH1; [reflexivity | exact (H VP1 b1 (EntryDouble1 _ _)) | exact (H VP0 b0 (EntryDouble0 _ _))].
Qed.

Lemma ta_elems v A e : to_abs v A -> In e (concat A) ->
  (exists l t, e = VMutLoan l t) \/ (exists l w, e = VShrLoan l w /\ val_has_no_locs w) \/ (exists l u, e = shr_ref l u) \/
  (exists l t, e = VBorrow t (SingleBorrow VPEpsilon (BMut l (VIgnored t)))).
Proof.
  intros Ht He; apply in_concat in He as (X & HX & He).
  destruct (ta_pieces _ _ Ht _ HX) as [(l & t & ->) | [(l & w & -> & Hw) | [(l & u & ->) | (l & x & va & -> & Hx & Hnb & _)]]].
  - destruct He as [<- | []]; left; eauto.
  - destruct He as [<- | []]; right; left; eauto.
  - destruct He as [<- | []]; right; right; left; eauto.
  - destruct He as [<- | He]; [right; right; right; eauto |].
    apply in_concat in He as (Y & HY & He); destruct (ta_dead_nil _ _ Hx Hnb _ HY) as [(l' & t & ->) | (l' & w & -> & Hw)];
      destruct He as [<- | []]; [left | right; left]; eauto.
Qed.

Lemma ta_loan_at v A e d x : to_abs v A -> In e (concat A) -> dp_applies d e x -> is_loan x -> d = [] /\ x = e.
Proof.
  intros Ht He Hd Hx; destruct (ta_elems _ _ _ Ht He) as [(l & t & ->) | [(l & w & -> & Hw) | [(l & u & ->) | (l & t & ->)]]].
  - inversion Hd; subst; split; reflexivity.
  - inversion Hd; subst; [split; reflexivity | exfalso; exact (nolocs_loan _ _ _ Hw ltac:(eassumption) Hx)].
  - inversion Hd as [| | | | | | t0 bc q l0 v0 sv d0 Hv Hd0]; subst; [destruct Hx as [(? & ? & E) | (? & ? & E)]; discriminate E | inversion Hv].
  - inversion Hd as [| | | | | | t0 bc q l0 v0 sv d0 Hv Hd0]; subst; [destruct Hx as [(? & ? & E) | (? & ? & E)]; discriminate E |].
    inversion Hv; subst; inversion Hd0; subst; destruct Hx as [(? & ? & E) | (? & ? & E)]; discriminate E.
Qed.

Lemma ta_end_piece v A X res : to_abs v A -> In X A -> end_abstraction X res ->
  (exists l u, X = [shr_ref l u] /\ res = [shr_ref l u]) \/
  (exists l x va, X = mpiece l x va /\ concat va = [] /\ to_abs x va /\ no_borrows x /\ no_bottoms x /\
                  res = [VBorrow (ty_of x) (SingleBorrow VPEpsilon (BMut l (sym_of (ty_of x))))]).
Proof.
  intros Ht HX He; destruct (ta_pieces _ _ Ht _ HX) as [(l & t & ->) | [(l & w & -> & Hw) | [(l & u & ->) | (l & x & va & -> & Hx & Hnb & Hbt)]]].
  - inversion He as [| ? ? ? ? Hee]; subst; inversion Hee.
  - inversion He as [| ? ? ? ? Hee]; subst; inversion Hee.
  - inversion He as [| ? e' ? r' Hee Hr]; subst; inversion Hr; subst; inversion Hee as [t b b' Hb]; subst; inversion Hb; subst.
    left; exists l, u; split; reflexivity.
  - right; exists l, x, va; inversion He as [| ? e' ? r' Hee Hr]; subst.
    destruct (concat va) as [| y ys] eqn:Ec.
    + inversion Hr; subst; inversion Hee as [t b b' Hb]; subst; inversion Hb; subst.
      split; [reflexivity | split; [reflexivity | split; [exact Hx | split; [exact Hnb | split; [exact Hbt | reflexivity]]]]].
    + exfalso; inversion Hr as [| ? ? ? ? Hy]; subst.
      assert (Hin : In y (concat va)) by (rewrite Ec; left; reflexivity).
      destruct (proj1 (in_concat _ _) Hin) as (Y & HY & Hy').
      destruct (ta_dead_nil _ _ Hx Hnb _ HY) as [(l2 & t2 & ->) | (l2 & w2 & -> & _)]; destruct Hy' as [<- | []]; inversion Hy.
Qed.

(** * One element per label *)

Lemma in_loan_labs_sub es fs l : (forall x, In x es -> In x fs) -> In l (loan_labs es) -> In l (loan_labs fs).
Proof. intros H Hl; apply loan_labs_flat_map in Hl as (k & Hk); apply loan_labs_flat_map; exists k; exact (H _ Hk). Qed.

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

Lemma mut_labs_app a b : mut_labs (a ++ b) = mut_labs a ++ mut_labs b.
Proof. apply flat_map_app. Qed.

Lemma mut_labs_of es l : In (EEntry TMut l) es -> In l (mut_labs es).
Proof. intro H; apply in_flat_map; exists (EEntry TMut l); split; [exact H | left; reflexivity]. Qed.

Lemma mut_concat l X A : In X A -> In (EEntry TMut l) (flat_map val_eps X) -> In (EEntry TMut l) (flat_map val_eps (concat A)).
Proof. intros HX Hx; apply in_flat_map in Hx as (e & He & Hx); apply in_flat_map; exists e; split; [apply in_concat; exists X; split; assumption | exact Hx]. Qed.

Lemma mut_idx A j j' X X' l : NoDup (mut_labs (flat_map val_eps (concat A))) -> nth_error A j = Some X -> nth_error A j' = Some X' ->
  In (EEntry TMut l) (flat_map val_eps X) -> In (EEntry TMut l) (flat_map val_eps X') -> j = j'.
Proof.
  revert j j'; induction A as [| Y A IH]; intros [| j] [| j'] Hn Hj Hj' Hx Hx'; try discriminate Hj; try discriminate Hj'; cbn in Hj, Hj';
    cbn [concat] in Hn; rewrite flat_map_app, mut_labs_app in Hn; try reflexivity.
  - injection Hj as ->; exfalso; exact (NoDup_app_disjoint _ _ Hn l (mut_labs_of _ _ Hx) (mut_labs_of _ _ (mut_concat _ _ _ (nth_error_In _ _ Hj') Hx'))).
  - injection Hj' as ->; exfalso; exact (NoDup_app_disjoint _ _ Hn l (mut_labs_of _ _ Hx') (mut_labs_of _ _ (mut_concat _ _ _ (nth_error_In _ _ Hj) Hx))).
  - f_equal; exact (IH _ _ (NoDup_app_remove_l _ _ Hn) Hj Hj' Hx Hx').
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
  induction x as [| a IHa b IHb | a IHa t | t a IHa | t | l t | l a IHa | t bc | t | t]; intros Hn Hb Hi Hs.
  1, 3, 4, 8: apply VcLeaf; split; [reflexivity | split; [exact Hn | split; [exact Hb | split; [exact Hi | intros ta tb E; discriminate E]]]].
  - cbn; apply VcPair; [apply IHa | apply IHb]; first [exact (no_locs_sub _ _ _ (DPPair0 _ _ _ _ (DPNil _)) Hn) | exact (no_locs_sub _ _ _ (DPPair1 _ _ _ _ (DPNil _)) Hn)
      | exact (no_bottoms_sub _ _ _ (DPPair0 _ _ _ _ (DPNil _)) Hb) | exact (no_bottoms_sub _ _ _ (DPPair1 _ _ _ _ (DPNil _)) Hb)
      | exact (no_ignored_sub _ _ _ (DPPair0 _ _ _ _ (DPNil _)) Hi) | exact (no_ignored_sub _ _ _ (DPPair1 _ _ _ _ (DPNil _)) Hi)
      | exact (nsp_sub _ _ _ (DPPair0 _ _ _ _ (DPNil _)) Hs) | exact (nsp_sub _ _ _ (DPPair1 _ _ _ _ (DPNil _)) Hs)].
  - exfalso; apply Hb; left; exists [], t; constructor.
  - exfalso; exact (Hn l (VCL _ _ _ _ (DPNil _) (IsMutLoan _ _))).
  - exfalso; exact (Hn l (VCL _ _ _ _ (DPNil _) (IsShrLoan _ _))).
  - destruct t; try (apply VcLeaf; split; [reflexivity | split; [exact Hn | split; [exact Hb | split; [exact Hi | intros ta' tb' E; discriminate E]]]]).
    exfalso; apply Hs; do 3 eexists; constructor.
  - exfalso; apply Hi; exists [], t; constructor.
Qed.

(** * State facts used by the steps *)

Lemma concat_remove_perm (A : list region_abs) j X : nth_error A j = Some X -> Permutation (concat A) (X ++ concat (remove_nth j A)).
Proof.
  intro H; destruct (nth_error_split _ _ H) as (l1 & l2 & -> & <-); rewrite remove_nth_mid, !concat_app; cbn [concat].
  apply Permutation_app_swap_app.
Qed.

Lemma map_last_d v p d f : state_map (Anon (length (anons p)), d) f (add_last v p) = add_last (val_map d f v) p.
Proof.
  unfold state_map; cbn [fst snd]; rewrite get_last; unfold add_last; cbn [state_set_fun frames anons abs].
  rewrite <- (Nat.add_0_r (length (anons p))), list_set_app_r; reflexivity.
Qed.

Lemma bp_under x d y : bot_plain x -> dp_applies d x y -> dp_inside_borrowed_val d -> no_bottoms y.
Proof.
  intros [H1 H2] Hd Hin.
  assert (Hin' : forall d', dp_inside_borrowed_val (d ++ d')) by
    (intro d'; destruct Hin as [Hi | (q & Hi)]; [left | right; exists q]; apply in_or_app; left; exact Hi).
  intros [(d' & t & H) | (d' & t & bc & H & Hx)];
    [exact (H1 _ _ (dp_applies_app _ _ _ _ _ Hd H) (Hin' d')) | exact (H2 _ _ _ (dp_applies_app _ _ _ _ _ Hd H) Hx (Hin' d'))].
Qed.

Lemma ab_fp_in A p e : In e (concat A) -> exists va, ~ fp_inside_borrowed_val (va, []) /\ fp_applies (va, []) (add_abss A p) e.
Proof.
  intro H; apply in_concat in H as (X & HX & He).
  destruct (In_nth_error _ _ HX) as (j & Hj); destruct (In_nth_error _ _ He) as (i & Hi).
  exists (InAbs (length (abs p) + j) i); split; [intros [[] | (q & [])] |].
  exists e; split; [cbn [fst]; rewrite ab_get_tail; match goal with |- context [match ?t with _ => _ end] => replace t with (Some X) by (symmetry; exact Hj) end; exact Hi | constructor].
Qed.

Lemma sc_answers s m : sc symbolizes s m -> answers s m.
Proof. intros H out Hr; destruct (sc_runs _ symbolizes_quiet _ _ _ H Hr) as (s' & Rs & H'); exists s'; split; [exact Rs | exact (sc_le _ _ H')]. Qed.

(** * The relation *)

Definition ta_rel (n : nat) (s m : state) : Prop :=
  exists p v A, s = add_last v p /\ m = add_abss A p /\ to_abs v A /\ length A <= n /\ state_wf s.

Lemma ta_le_raw v A p : to_abs v A -> le_sharp (add_last v p) (add_abss A p).
Proof.
  intro Ht; destruct p as [fr an ab]; unfold add_last, add_abss; cbn [frames anons abs].
  eapply rt_trans; [apply rt_step, LePermAnons, Permutation_sym, Permutation_cons_append |].
  eapply rt_trans; [apply rt_step; exact (LeToAbs fr v an ab A Ht) |].
  apply rt_step, LePermAbs, Permutation_app_comm.
Qed.

Lemma ta_le n s m : ta_rel n s m -> le_sharp s m.
Proof. intros (p & v & A & -> & -> & Ht & _ & _); exact (ta_le_raw _ _ _ Ht). Qed.

Lemma ta_close n v p v' p' A' m' :
  state_wf (add_last v p) -> env_reorg (add_last v p) (add_last v' p') -> to_abs v' A' -> length A' <= n -> padded_star (add_abss A' p') m' ->
  exists s', runs (add_last v p) s' /\ ((exists m'', ta_rel n s' m'' /\ padded_star m'' m') \/ answers s' m').
Proof.
  intros Hw Hs Ht Hn Hp; exists (add_last v' p'); split; [apply rt_step; exact Hs |].
  left; exists (add_abss A' p'); split; [| exact Hp].
  exists p', v', A'; split; [reflexivity | split; [reflexivity | split; [exact Ht | split; [exact Hn | exact (env_reorg_state_wf _ _ Hs Hw)]]]].
Qed.

Lemma len_fne_map l A : length (fne (map (rmL l) A)) <= length A.
Proof. unfold fne; eapply Nat.le_trans; [apply filter_length_le | rewrite length_map; apply Nat.le_refl]. Qed.

Lemma own_split_l es fs : own (es ++ fs) -> NoDup (loan_labs fs) /\ NoDup (mut_labs fs).
Proof. intros [Hl _ Hm]; rewrite loan_labs_app in Hl; rewrite mut_labs_app in Hm; split; [exact (NoDup_app_remove_l _ _ Hl) | exact (NoDup_app_remove_l _ _ Hm)]. Qed.

Lemma ta_shr_root t l u A : to_abs (VBorrow t (SingleBorrow VPEpsilon (BShared l u))) A -> A = [[shr_ref l u]].
Proof.
  intro H; inversion H as [? Hn | ? ? ? ? Hs _ | | | | ? ? ? Hc]; subst.
  - exfalso; exact (Hn l (VCL _ _ _ _ (DPNil _) (IsShrEntry _ _ (HasShrEntry _ _ _ _ _ (EntrySingle _ _))))).
  - destruct Hs as [E | E]; discriminate E.
  - inversion Hc as [? ? ? He |]; subst; inversion He; subst; reflexivity.
Qed.

Lemma in_vals_add_last s Y w : In w (state_vals (add_last s Y)) -> In w (state_vals Y) \/ w = s.
Proof.
  unfold state_vals, add_last; cbn [frames anons abs]; rewrite !in_app_iff; intros [H | [[H | [H | []]] | H]]; [left; left | left; right; left | right | left; right; right]; auto.
Qed.

Lemma ta_end_in n (IH : forall k, k < n -> forall s m, ta_rel k s m -> answers s m) v pf pa pb A1 x tl res :
  to_abs v (A1 ++ x :: tl) -> length (A1 ++ x :: tl) <= n -> state_wf (add_last v {| frames := pf; anons := pa; abs := pb |}) ->
  NoDup (mut_labs (flat_map val_eps (concat (A1 ++ x :: tl)))) -> end_abstraction x res ->
  exists s', runs (add_last v {| frames := pf; anons := pa; abs := pb |}) s' /\
    ((exists m'', ta_rel n s' m'' /\ padded_star m'' {| frames := pf; abs := (pb ++ A1) ++ tl; anons := res ++ pa |}) \/
     answers s' {| frames := pf; abs := (pb ++ A1) ++ tl; anons := res ++ pa |}).
Proof.
  intros Ht Hn Hw HmA He.
  set (A := A1 ++ x :: tl) in *; set (p0 := {| frames := pf; anons := pa; abs := pb |}).
  assert (HxA : In x A) by (apply in_or_app; right; left; reflexivity).
  assert (Hjx : nth_error A (length A1) = Some x) by apply nth_error_length.
  assert (HvL : In v (state_vals (add_last v p0))) by (apply in_state_vals_anon; apply in_or_app; right; left; reflexivity).
  destruct (wf_labels_typed _ Hw) as [G HG]; pose proof (HG _ HvL) as Hvt.
  assert (HfL : forall dl sv, dp_applies dl v sv -> fp_applies (Anon (length (anons p0)), dl) (add_last v p0) sv) by (intros dl sv Hd; exists v; split; [apply get_last | exact Hd]).
  destruct (ta_end_piece _ _ _ _ Ht HxA He) as [(l & u & -> & ->) | (l & x0 & va & -> & Hc0 & Hva & Hnb0 & Hbt0 & ->)].
  (* a shared entry's piece *)
  - assert (Hev : In (EEntry TShr l) (val_eps v)).
    { apply (Permutation_in _ (Permutation_sym (to_abs_eps _ _ Ht))); apply in_flat_map; exists (shr_ref l u); split; [apply in_concat; exists [shr_ref l u]; split; [exact HxA | left; reflexivity] | left; reflexivity]. }
    destruct (eps_at _ _ Hev) as (dl & sv & Hdl & Ha); inversion Ha as [? t bc q u' Hq]; subst sv.
    assert (Eu : u' = u).
    { pose proof (to_abs_typed G _ _ Ht Hvt _ _ HxA (or_introl eq_refl)) as T1; cbn in T1.
      pose proof (content_typed_entry G _ _ _ (typed_dp G _ _ _ Hdl Hvt) Hq) as T2; cbn in T2; congruence. }
    subst u'.
    destruct (in_dec ep_eq_dec (ELoan TShr l) (state_eps (add_last v p0))) as [Hl | Hnl].
    + destruct (ta_kill _ _ Ht _ _ _ _ _ Hdl Hq ltac:(discriminate)) as (j' & X' & Hj' & HX' & Ht').
      inversion HX'; subst X'.
      set (v' := val_map dl (kill_node q TShr) v).
      assert (Hfea : fea_applies (Anon (length (anons p0)), (dl, q)) (add_last v p0) (BShared l u)) by exact (fea_applies_at _ q _ t bc _ (HfL _ _ Hdl) Hq).
      assert (Hk : state_updates_entry (Anon (length (anons p0)), (dl, q)) (add_last v p0) (BDead TShr) (add_last v' p0))
        by (apply (state_updates_entry_kill _ _ _ _ _ Hfea eq_refl); symmetry; apply map_last_d).
      apply (ta_close n v p0 v' p0 (remove_nth j' A) _ Hw).
      * apply (ReorgEndShrEntry _ _ (Anon (length (anons p0)), (dl, q)) l u); [exact (ta_entry_out _ _ Ht _ _ _ _ _ Hdl Hq ltac:(discriminate))
          | apply not_abs_path; intros r0 i0 E; discriminate E | exact Hfea | apply shr_loan_eps; exact Hl | exact Hk].
      * exact Ht'.
      * pose proof (length_remove_nth _ _ _ Hj'); lia.
      * apply rt_step; exists (add_last (shr_ref l u) (add_abss (remove_nth j' A) p0)); split.
        -- exists [shr_ref l u]; split.
           ++ split; [reflexivity | split; [constructor; [right; exists l, u; reflexivity | constructor] | split; [reflexivity |]]].
              exists []; split; [constructor | cbn; rewrite app_nil_r; reflexivity].
           ++ intros l7 t7 [E | []]; unfold shr_ref in E; injection E as <- <-; split.
              ** exists G; intros w Hw0; apply in_vals_add_last in Hw0 as [Hw0 | ->]; [apply ab_vals in Hw0 as [Hw0 | Hw0] |].
                 --- apply HG; unfold state_vals, add_last in *; cbn [frames anons abs] in *; rewrite !in_app_iff in *; tauto.
                 --- apply in_concat in Hw0 as (Y & HY & Hw0); apply (to_abs_typed G _ _ Ht Hvt Y); [| exact Hw0].
                     apply (Permutation_in _ (Permutation_sym (remove_nth_perm _ _ _ Hj'))); right; exact HY.
                 --- exact (to_abs_typed G _ _ Ht Hvt _ _ HxA (or_introl eq_refl)).
              ** apply (Permutation_in _ (Permutation_sym (al_eps _ _))); apply in_or_app; left.
                 apply (Permutation_in _ (Permutation_sym (ab_eps _ _))).
                 apply (Permutation_in _ (al_eps _ _)) in Hl; apply in_app_or in Hl as [Hl | Hl]; apply in_or_app; [left; exact Hl | right].
                 apply (Permutation_in _ (to_abs_eps _ _ Ht)) in Hl.
                 apply (Permutation_in _ (Permutation_flat_map val_eps (concat_remove_perm _ _ _ Hj'))) in Hl.
                 rewrite flat_map_app in Hl; apply in_app_or in Hl as [Hl | Hl]; [cbn in Hl; destruct Hl as [E | []]; discriminate E | exact Hl].
        -- eapply rt_trans; [apply reorder_anons, Permutation_sym, Permutation_cons_append |].
           cbn [app]; rewrite <- app_assoc; apply reorder_abs, Permutation_app_head.
           replace (A1 ++ tl) with (remove_nth (length A1) A) by (unfold A; rewrite remove_nth_mid; reflexivity).
           exact (remove_nth_perm_eq _ _ _ _ Hj' Hjx).
    + destruct (wf_shr_entries_loaned _ Hw v dl t bc l HvL Hdl (HasShrEntry _ _ _ _ _ Hq)) as [Hl | (_ & -> & u0 & ->)].
      * exfalso; apply Hnl; apply shr_loan_eps; exact Hl.
      * assert (Ev : v = VBorrow t (SingleBorrow VPEpsilon (BShared l u0))) by (inversion Hdl; reflexivity); subst v.
        pose proof (ta_shr_root _ _ _ _ Ht) as EA; inversion Hq; subst.
        destruct A1 as [| y A1']; [| exfalso; cbn in EA; injection EA as _ EA; destruct A1'; discriminate EA].
        cbn in EA; inversion EA; subst.
        assert (Et : t = u) by (pose proof (wf_refs_fit _ Hw _ HvL) as F; cbn in F; destruct F as [F _]; cbn in F; congruence); subst t.
        exists (add_last (shr_ref l u) p0); split; [apply rt_refl | right].
        apply padded_star_answers, rt_step; exists (add_last (shr_ref l u) p0); split; [apply pad_refl |].
        cbn [app]; rewrite !app_nil_r; apply reorder_anons, Permutation_sym, Permutation_cons_append.
  (* a mutable entry's piece *)
  - set (Xr := VBorrow (ty_of x0) (SingleBorrow VPEpsilon (BMut l (sym_of (ty_of x0))))).
    assert (Hev : In (EEntry TMut l) (val_eps v)).
    { apply (Permutation_in _ (Permutation_sym (to_abs_eps _ _ Ht))); apply in_flat_map.
      exists (VBorrow (ty_of x0) (SingleBorrow VPEpsilon (BMut l (VIgnored (ty_of x0))))); split; [apply in_concat; exists (mpiece l x0 va); split; [exact HxA | left; reflexivity] | left; reflexivity]. }
    destruct (eps_at _ _ Hev) as (dl & sv & Hdl & Ha); inversion Ha as [? t bc q x1 Hq]; subst sv.
    destruct (ta_kill _ _ Ht _ _ _ _ _ Hdl Hq ltac:(discriminate)) as (j' & X' & Hj' & HX' & Ht').
    inversion HX' as [| l2 x2 va1 Hnb1 Hbt1 Hva1 |]; subst.
    assert (Ej : j' = length A1).
    { apply (mut_idx A j' (length A1) _ _ l HmA Hj' Hjx); cbn; left; reflexivity. }
    subst j'; rewrite Hjx in Hj'; injection Hj' as Ety _ Ec1.
    rewrite Hc0 in Ec1; symmetry in Ec1.
    assert (Hn1 : val_has_no_locs x1) by exact (ta_nil_nolocs _ _ Hva1 Ec1 Hnb1).
    assert (Hd1 : dp_applies (dl ++ [PiUnbor q]) v x1) by exact (dp_applies_app _ _ _ _ _ Hdl (DPUnbor _ _ _ _ _ _ _ Hq (DPNil _))).
    assert (Hi1 : no_ignored x1).
    { apply (no_ignored_sub _ _ _ Hd1); apply (proj1 (wf_ignored _ Hw)); apply in_or_app; right; apply in_or_app; right; left; reflexivity. }
    assert (Hs1 : no_sym_pair x1) by exact (nsp_sub _ _ _ Hd1 (wf_sym _ Hw _ HvL)).
    set (v' := val_map dl (kill_node q TMut) v).
    assert (Hfea : fea_applies (Anon (length (anons p0)), (dl, q)) (add_last v p0) (BMut l x1)) by exact (fea_applies_at _ q _ t bc _ (HfL _ _ Hdl) Hq).
    assert (Hk : state_updates_entry (Anon (length (anons p0)), (dl, q)) (add_last v p0) (BDead TMut) (add_last v' p0))
      by (apply (state_updates_entry_kill _ _ _ _ _ Hfea eq_refl); symmetry; apply map_last_d).
    assert (Hna' : ~ fp_inside_region_abs (Anon (length (anons p0)), dl)) by (apply not_abs_path; intros r0 i0 E; discriminate E).
    assert (Hnbv' : ~ fp_inside_borrowed_val (Anon (length (anons p0)), dl)) by exact (ta_entry_out _ _ Ht _ _ _ _ _ Hdl Hq ltac:(discriminate)).
    assert (Hsc : sc symbolizes (push_anon (mref l x1) (add_last v' p0)) (push_anon Xr (add_last v' p0))).
    { destruct (sc_refl symbolizes (add_last v' p0)) as (Hf0 & Ha0 & Hb0); split; [exact Hf0 | split; [| exact Hb0]].
      constructor; [| exact Ha0]; unfold mref, Xr; rewrite Ety.
      apply VcBor, CcSingle, EcMut, vc_sym; assumption. }
    assert (Hle : le_sharp (add_last v p0) (push_anon Xr (add_last v' p0))).
    { eapply rt_trans; [apply rt_step; exact (LeMoveEntry (Anon (length (anons p0)), (dl, q)) l x1 _ _ Hna' Hnbv' Hfea Hk) | exact (sc_le _ _ Hsc)]. }
    exists (add_last v p0); split; [apply rt_refl | right].
    apply (answers_trans _ _ _ (move_entry_answers (Anon (length (anons p0)), (dl, q)) l x1 _ _ Hna' Hnbv' Hfea Hk)).
    apply (answers_trans _ _ _ (sc_answers _ _ Hsc)).
    apply (IH (length (A1 ++ tl))); [unfold A in Hn; rewrite !length_app in *; cbn in Hn; lia |].
    exists {| frames := pf; anons := Xr :: pa; abs := pb |}, v', (A1 ++ tl); split; [reflexivity | split].
    + unfold add_abss; cbn [frames anons abs app]; rewrite app_assoc; reflexivity.
    + split; [unfold A in Ht'; rewrite remove_nth_mid in Ht'; exact Ht' | split; [lia | exact (le_sharp_state_wf _ _ Hle Hw)]].
Qed.

Lemma ta_step n (IH : forall k, k < n -> forall s m, ta_rel k s m -> answers s m) s m m' :
  ta_rel n s m -> env_reorg m m' -> exists s', runs s s' /\ ((exists m'', ta_rel n s' m'' /\ padded_star m'' m') \/ answers s' m').
Proof.
  intros (p & v & A & -> & -> & Ht & Hn & Hw) Hm.
  pose proof (le_sharp_state_wf _ _ (ta_le_raw _ _ p Ht) Hw) as HwM.
  pose proof (al_ab_eps v A p Ht) as HE.
  destruct (own_split_l _ _ (own_perm _ _ (ab_eps A p) (own_of_wf _ HwM))) as [HlA HmA].
  destruct (own_split_l _ _ (own_perm _ _ (al_eps v p) (own_of_wf _ Hw))) as [Hlv _].
  assert (Hnb : forall l, ~ state_contains_shr_bor l (add_abss A p) -> ~ state_contains_shr_bor l (add_last v p))
    by (intros l H Hc; apply H; apply eps_shr_bor; apply (Permutation_in _ HE); apply eps_shr_bor; exact Hc).
  assert (Hsl : forall l, state_contains_shr_loan l (add_abss A p) -> state_contains_shr_loan l (add_last v p))
    by (intros l H; apply shr_loan_eps; apply (Permutation_in _ (Permutation_sym HE)); apply shr_loan_eps; exact H).
  pose proof Hm as Hm0; remember (add_abss A p) as m eqn:Em.
  destruct Hm as [l w pi o o' Hnb0 Hg | o o' fea l u Hnbv Hna Hb Hl Hu
                 | o o1 o2 fea owner l w t' Hnbv Hna Hb Hnl Hu Hg | o o' pi t bc Hf Had Hu
                 | x res hd tl an fr He].
  (* ReorgEndShrLoan *)
  - pose proof (give_back_applies _ _ _ _ _ Hg) as Hf.
    subst o; destruct (ab_fp_inv _ _ _ _ Hf) as [(j & i & X & e & Epi & Hj & Hi & Hde) | [Hne Hf']].
    + assert (HeA : In e (concat A)) by (apply in_concat; exists X; split; [exact (nth_error_In _ _ Hj) | exact (nth_error_In _ _ Hi)]).
      destruct (ta_loan_at _ _ _ _ _ Ht HeA Hde (or_introl (ex_intro _ l (ex_intro _ w eq_refl)))) as [Ed <-].
      destruct pi as [va d]; cbn [fst snd] in Epi, Ed; subst va d.
      destruct (ab_give_back_tail _ _ _ _ _ _ _ Hg) as (X1 & Hj1 & Hi1 & Hw0 & ->).
      rewrite Hj in Hj1; injection Hj1 as <-.
      assert (Hev : In (ELoan TShr l) (val_eps v)).
      { apply (Permutation_in _ (Permutation_sym (to_abs_eps _ _ Ht))); apply in_flat_map; exists (VShrLoan l w); split; [exact HeA | left; reflexivity]. }
      destruct (eps_at _ _ Hev) as (dl & sv & Hdl & Ha); inversion Ha as [? w']; subst sv.
      assert (Ew : w' = w).
      { destruct (ab_fp_in A p _ (ta_loan_in _ _ Ht _ _ Hdl (or_introl (ex_intro _ l (ex_intro _ w' eq_refl))))) as (va2 & _ & Hf2).
        exact (shr_loan_unique _ _ _ _ _ _ (own_of_wf _ HwM) Hf2 Hf). }
      subst w'.
      assert (Hbw : no_bottoms w)
        by exact (bp_under _ _ _ (wf_bots _ HwM _ (proj2 (ab_vals _ _ _) (or_intror HeA))) (DPUnloan _ _ _ _ (DPNil w)) (or_introl (or_introl eq_refl))).
      assert (Hc : count_occ Nat.eq_dec (loan_labs (val_eps v)) l = 1) by (apply nodup_count; [exact Hlv | apply loan_labs_flat_map; exists TShr; exact Hev]).
      apply (ta_close n v p (val_set dl v w) p (fne (map (rmL l) A)) _ Hw).
      * apply (ReorgEndShrLoan l w (Anon (length (anons p)), dl)); [exact (Hnb _ Hnb0) |].
        apply GiveBackInPlace; [apply not_abs_path; intros r0 i0 E; discriminate E | exists v; split; [apply get_last | exact Hdl] |].
        rewrite <- write_last; apply state_updates_write; split; [exists (VShrLoan l w); split; [exists v; split; [apply get_last | exact Hdl] | reflexivity] | reflexivity].
      * exact (ta_loan_end _ _ Ht _ _ l w Hdl (Nat.eqb_refl l) Hc Hw0 Hbw eq_refl).
      * exact (Nat.le_trans _ _ _ (len_fne_map _ _) Hn).
      * rewrite (rmL_unique _ _ _ _ _ _ Hj Hi (Nat.eqb_refl l) HlA); apply rt_step, pad_fne.
    + destruct (ab_give_back _ _ _ _ _ _ Hne Hg) as (p' & Hg' & ->).
      apply (ta_close n v p v p' A _ Hw (ReorgEndShrLoan l w pi _ _ (Hnb _ Hnb0) (al_up_give_back _ _ _ _ _ _ Hg')) Ht Hn (rt_refl _ _ _)).
  (* ReorgEndShrEntry *)
  - subst o; destruct (ab_fea_inv _ _ _ _ Hb) as [Htl | [Hne Hb']]; [exfalso; exact (Hna (not_abs_tail _ _ _ Htl)) |].
    destruct (ab_updates_entry _ _ _ _ _ Hne Hu) as (p' & Hu' & ->).
    apply (ta_close n v p v p' A _ Hw (ReorgEndShrEntry _ _ fea l u Hnbv Hna (al_fea v p _ _ Hb') (Hsl _ Hl) (al_up_updates_entry _ _ _ _ _ Hu')) Ht Hn (rt_refl _ _ _)).
  (* ReorgEndMutEntry *)
  - subst o; destruct (ab_fea_inv _ _ _ _ Hb) as [Htl | [Hne Hb']]; [exfalso; exact (Hna (not_abs_tail _ _ _ Htl)) |].
    destruct (ab_updates_entry _ _ _ _ _ Hne Hu) as (p2 & Hu' & ->).
    destruct (ab_fp_inv _ _ _ _ (give_back_applies _ _ _ _ _ Hg)) as [(j & i & X & e & Eo & Hj & Hi & Hde) | [Hneo Ho']].
    + assert (HeA : In e (concat A)) by (apply in_concat; exists X; split; [exact (nth_error_In _ _ Hj) | exact (nth_error_In _ _ Hi)]).
      destruct (ta_loan_at _ _ _ _ _ Ht HeA Hde (or_intror (ex_intro _ l (ex_intro _ t' eq_refl)))) as [Ed <-].
      destruct owner as [va d]; cbn [fst snd] in Eo, Ed; subst va d.
      destruct (ab_give_back_tail _ _ _ _ _ _ _ Hg) as (X1 & Hj1 & Hi1 & Hw0 & ->).
      rewrite Hj in Hj1; injection Hj1 as <-.
      assert (Hev : In (ELoan TMut l) (val_eps v)).
      { apply (Permutation_in _ (Permutation_sym (to_abs_eps _ _ Ht))); apply in_flat_map; exists (VMutLoan l t'); split; [exact HeA | left; reflexivity]. }
      destruct (eps_at _ _ Hev) as (dl & sv & Hdl & (t2 & ->)).
      assert (HfL : fp_applies (Anon (length (anons p)), dl) (add_last v p) (VMutLoan l t2)) by (exists v; split; [apply get_last | exact Hdl]).
      destruct (wf_labels_typed _ Hw) as [G HG].
      pose proof (fp_applies_typed G _ _ _ HfL HG) as H1; cbn in H1.
      destruct (fea_typed G _ _ _ (al_fea v p _ _ Hb') HG) as [H2 _].
      destruct (fea_applies_inv _ _ _ (al_fea v p _ _ Hb')) as (tb & bcb & (y & Hgy & Hdy) & Hvb).
      assert (Hbw : no_bottoms w).
      { apply (bp_under y (snd (fea_path fea) ++ [PiUnbor (fea_vp fea)])); [exact (wf_bots _ Hw _ (state_get_va_in _ _ _ Hgy)) | |].
        - exact (dp_applies_app _ _ _ _ _ Hdy (DPUnbor _ _ _ _ _ _ _ Hvb (DPNil _))).
        - right; exists (fea_vp fea); apply in_or_app; right; left; reflexivity. }
      assert (Hc : count_occ Nat.eq_dec (loan_labs (val_eps v)) l = 1) by (apply nodup_count; [exact Hlv | apply loan_labs_flat_map; exists TMut; exact Hev]).
      apply (ta_close n v p (val_set dl v w) p2 (fne (map (rmL l) A)) _ Hw).
      * assert (HfL2 : fp_applies (Anon (length (anons p2)), dl) (add_last v p2) (VMutLoan l t2)) by (exists v; split; [apply get_last | exact Hdl]).
        apply (ReorgEndMutEntry _ (add_last v p2) _ fea (Anon (length (anons p2)), dl) l w t2 Hnbv Hna (al_fea v p _ _ Hb') Hnl).
        -- exact (al_up_updates_entry _ _ _ _ _ Hu').
        -- apply GiveBackInPlace; [apply not_abs_path; intros r0 i0 E; discriminate E | exact HfL2 |].
           rewrite <- write_last; apply state_updates_write; split; [exists (VMutLoan l t2); split; [exact HfL2 | cbn; congruence] | reflexivity].
      * exact (ta_loan_end _ _ Ht _ _ l w Hdl (Nat.eqb_refl l) Hc Hw0 Hbw ltac:(cbn; congruence)).
      * exact (Nat.le_trans _ _ _ (len_fne_map _ _) Hn).
      * rewrite (rmL_unique _ _ _ _ _ _ Hj Hi (Nat.eqb_refl l) HlA); apply rt_step, pad_fne.
    + destruct (ab_give_back _ _ _ _ _ _ Hneo Hg) as (p3 & Hg' & ->).
      apply (ta_close n v p v p3 A _ Hw (ReorgEndMutEntry _ _ _ fea owner l w t' Hnbv Hna (al_fea v p _ _ Hb') Hnl
                                          (al_up_updates_entry _ _ _ _ _ Hu') (al_up_give_back _ _ _ _ _ _ Hg')) Ht Hn (rt_refl _ _ _)).
  (* ReorgDropDead *)
  - subst o; destruct (ab_fp_inv _ _ _ _ Hf) as [(j & i & X & e & Epi & Hj & Hi & Hde) | [Hne Hf']].
    + exfalso; assert (HeA : In e (concat A)) by (apply in_concat; exists X; split; [exact (nth_error_In _ _ Hj) | exact (nth_error_In _ _ Hi)]).
      destruct (ta_elems _ _ _ Ht HeA) as [(l & t0 & ->) | [(l & w & -> & Hw0) | [(l & u & ->) | (l & t0 & ->)]]].
      * inversion Hde.
      * inversion Hde as [| | | | | ? ? ? d' Hd' |]; subst.
        pose proof (wf_bots _ HwM _ (proj2 (ab_vals _ _ _) (or_intror HeA))) as Hbp.
        exact (proj2 Hbp (PiUnloan :: d') t bc (DPUnloan _ _ _ _ Hd') (has_dead_all _ Had) (or_introl (or_introl eq_refl))).
      * inversion Hde as [| | | | | | ? ? ? ? ? ? ? Hv _]; subst; [cbn in Had; discriminate Had | inversion Hv].
      * inversion Hde as [| | | | | | ? ? ? ? ? ? ? Hv Hd0]; subst; [cbn in Had; discriminate Had | inversion Hv; subst; inversion Hd0].
    + destruct (ab_updates _ _ _ _ _ Hne Hu) as (p' & Hu' & ->).
      apply (ta_close n v p v p' A _ Hw (ReorgDropDead _ _ pi t bc (al_fp _ _ _ _ Hf') Had (al_up_updates _ _ _ _ _ Hu')) Ht Hn (rt_refl _ _ _)).
  (* ReorgEndAbstraction *)
  - destruct p as [pf pa pb]; unfold add_abss in Em; cbn [frames anons abs] in Em; injection Em as E1 E2 E3; subst fr an.
    destruct (app_eq_app _ _ _ _ E3) as (l' & [[-> ->] | [-> Ex]]).
    + exact (ta_end_in n IH v pf pa pb l' x tl res Ht Hn Hw HmA He).
    + destruct l' as [| y l'']; cbn in Ex; [subst A | injection Ex as <- ->].
      * replace (hd ++ tl) with (((hd ++ []) ++ []) ++ tl) by (rewrite !app_nil_r; reflexivity).
        exact (ta_end_in n IH v pf pa (hd ++ []) [] x tl res Ht Hn Hw HmA He).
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
  state_wf {| frames := frame; anons := v :: anons'; abs := abs' |} -> to_abs v a ->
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
