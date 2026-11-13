(*! Erasing the shared loan [l] ([er], [ers]): the loan is replaced by its
    content.  A path of the erased value is a path of the value with
    [PiUnloan] added where it crosses the loan ([er_path]); when loan [l] only
    sits under a loan [l0] ([under]), a path with no [PiUnloan] is the same
    on both sides. *)

From Stdlib Require Import List Arith Lia Permutation.
Require Import Mechanization.semantics.vanilla.combined.PlusSemantics.
Require Import Mechanization.semantics.vanilla.combined.data.State Mechanization.semantics.vanilla.combined.PlusSemantics.
Require Import Mechanization.semantics.vanilla.symbolic.data.Values.
Require Import Mechanization.syntax.vanilla.Syntax Mechanization.semantics.common.operations.CommonOperations Mechanization.semantics.vanilla.common.operations.VanillaOperations.
Require Import Mechanization.semantics.vanilla.common.operations.VanillaOperations.
Require Import Mechanization.semantics.common.data.Base Mechanization.proofs.common.lib Mechanization.proofs.common.operations.CommonOperations.
Require Import Mechanization.proofs.vanilla.combined.PlusSemantics.
Require Import Mechanization.proofs.vanilla.symbolic.operations.ValueOperations.
Require Import Mechanization.proofs.vanilla.invariants.Endpoints.
Require Import Mechanization.proofs.vanilla.spec.StateWF.
Require Import Mechanization.proofs.vanilla.invariants.VanillaWF.
Import ListNotations.

Section Erase.

Variable l : loc.

Fixpoint er (v : val) : val :=
  match v with
  | VPair a b => VPair (er a) (er b)
  | VLeft a t => VLeft (er a) t
  | VRight t a => VRight t (er a)
  | VShrLoan l' a => if Nat.eqb l' l then er a else VShrLoan l' (er a)
  | VMutBor l' c => VMutBor l' (er c)
  | _ => v
  end.

Lemma er_ty v : ty_of (er v) = ty_of v.
Proof.
  induction v; cbn; try congruence.
  destruct (Nat.eqb_spec l0 l); cbn; congruence.
Qed.

Lemma er_id v : (forall t, ~ In (ELoan TShr l t) (val_eps v)) -> er v = v.
Proof.
  induction v; cbn [er val_eps]; intro H; try reflexivity.
  - rewrite IHv1, IHv2; [reflexivity | intros t1 Ht; apply (H t1); apply in_or_app; tauto ..].
  - rewrite IHv; [reflexivity | exact H].
  - rewrite IHv; [reflexivity | exact H].
  - destruct (Nat.eqb_spec l0 l) as [-> | _]; [exfalso; exact (H _ (or_introl eq_refl)) |].
    rewrite IHv; [reflexivity | intros t1 Ht; exact (H t1 (or_intror Ht))].
  - rewrite IHv; [reflexivity | intros t1 Ht; exact (H t1 (or_intror Ht))].
Qed.

Definition erp (v : val) : Prop := forall d x, dp_applies d (er v) x ->
  exists d' x', dp_applies d' v x' /\ x = er x' /\ (forall u, x' <> VShrLoan l u) /\
    forall w, er (val_set d' v w) = val_set d (er v) (er w).

Lemma erp_here v : (forall u, v <> VShrLoan l u) -> exists d' x', dp_applies d' v x' /\ er v = er x' /\ (forall u, x' <> VShrLoan l u) /\
    forall w, er (val_set d' v w) = val_set [] (er v) (er w).
Proof. intro H; exists [], v; split; [constructor | split; [reflexivity | split; [exact H | intro w; reflexivity]]]. Qed.

(** A path of [er v], read back in [v]; the write commutes with [er]. *)
Lemma er_path : forall v, erp v.
Proof.
  induction v as [| t | a IHa b IHb | a IHa t | t a IHa | t | l0 t | l0 a IHa | l0 c IHc | l0 t | t]; unfold erp in *; intros d x Hd.
  all: try (cbn in Hd; inversion Hd; subst; apply erp_here; intros u E; discriminate E).
  - inversion Hd as [y | ? ? ? d0 Hd0 | ? ? ? d0 Hd0 | | | |]; subst.
    + apply erp_here; intros u E; discriminate E.
    + destruct (IHa _ _ Hd0) as (d' & x' & H1 & -> & H2 & H3); exists (PiProj 0 :: d'), x'; repeat split; [constructor; exact H1 | exact H2 |].
      intro w; unfold val_set in *; cbn; rewrite <- H3; reflexivity.
    + destruct (IHb _ _ Hd0) as (d' & x' & H1 & -> & H2 & H3); exists (PiProj 1 :: d'), x'; repeat split; [constructor; exact H1 | exact H2 |].
      intro w; unfold val_set in *; cbn; rewrite <- H3; reflexivity.
  - inversion Hd as [y | | | ? ? ? d0 Hd0 | | |]; subst.
    + apply erp_here; intros u E; discriminate E.
    + destruct (IHa _ _ Hd0) as (d' & x' & H1 & -> & H2 & H3); exists (PiProj 0 :: d'), x'; repeat split; [constructor; exact H1 | exact H2 |].
      intro w; unfold val_set in *; cbn; rewrite <- H3; reflexivity.
  - inversion Hd as [y | | | | ? ? ? d0 Hd0 | |]; subst.
    + apply erp_here; intros u E; discriminate E.
    + destruct (IHa _ _ Hd0) as (d' & x' & H1 & -> & H2 & H3); exists (PiProj 1 :: d'), x'; repeat split; [constructor; exact H1 | exact H2 |].
      intro w; unfold val_set in *; cbn; rewrite <- H3; reflexivity.
  - cbn in Hd; destruct (Nat.eqb_spec l0 l) as [-> | Hne].
    + destruct (IHa _ _ Hd) as (d' & x' & H1 & -> & H2 & H3); exists (PiUnloan :: d'), x'; repeat split; [constructor; exact H1 | exact H2 |].
      intro w; unfold val_set in *; cbn; rewrite Nat.eqb_refl; exact (H3 w).
    + inversion Hd as [y | | | | | ? ? ? d0 Hd0 |]; subst.
      * exists [], (VShrLoan l0 a); split; [constructor | split; [cbn; destruct (Nat.eqb_spec l0 l); [contradiction | reflexivity] |]].
        split; [intros u E; injection E as E; contradiction | intro w; reflexivity].
      * destruct (IHa _ _ Hd0) as (d' & x' & H1 & -> & H2 & H3); exists (PiUnloan :: d'), x'; repeat split; [constructor; exact H1 | exact H2 |].
        intro w; unfold val_set in *; cbn; destruct (Nat.eqb_spec l0 l); [contradiction |]; rewrite <- H3; reflexivity.
  - inversion Hd as [y | | | | | | ? ? ? d0 Hd0]; subst.
    + apply erp_here; intros u E; discriminate E.
    + destruct (IHc _ _ Hd0) as (d' & x' & H1 & -> & H2 & H3); exists (PiUnbor :: d'), x'; repeat split; [constructor; exact H1 | exact H2 |].
      intro w; unfold val_set in *; cbn; rewrite <- H3; reflexivity.
Qed.

Lemma er_path_fwd : forall v d' x', dp_applies d' v x' -> exists d, dp_applies d (er v) (er x').
Proof.
  intros v d' x' Hd; induction Hd as [v | v0 v1 v dp _ IH | v0 v1 v dp _ IH | v0 v t dp _ IH | v0 v t dp _ IH | v0 v l0 dp _ IH | v0 v l0 dp _ IH];
    try (destruct IH as (d & H)).
  - exists []; constructor.
  - exists (PiProj 0 :: d); constructor; exact H.
  - exists (PiProj 1 :: d); constructor; exact H.
  - exists (PiProj 0 :: d); constructor; exact H.
  - exists (PiProj 1 :: d); constructor; exact H.
  - cbn; destruct (Nat.eqb_spec l0 l); [exists d; exact H | exists (PiUnloan :: d); constructor; exact H].
  - exists (PiUnbor :: d); constructor; exact H.
Qed.

Lemma er_set_loan d r w : dp_applies d r (VShrLoan l w) -> er (val_set d r w) = er r.
Proof.
  intro H; remember (VShrLoan l w) as x eqn:Ex.
  induction H as [v | v0 v1 v dp _ IH | v0 v1 v dp _ IH | v0 v t dp _ IH | v0 v t dp _ IH | v0 v l0 dp _ IH | v0 v l0 dp _ IH];
    subst; unfold val_set in *; cbn.
  1: rewrite Nat.eqb_refl; reflexivity.
  all: rewrite IH by reflexivity; reflexivity.
Qed.

End Erase.

(** * Loan [l] only below a loan [l0] *)

Section Under.

Variables (l l0 : loc).
Hypothesis Hll : l <> l0.

Local Notation er := (er l).

Fixpoint und (v : val) : Prop :=
  match v with
  | VPair a b => und a /\ und b
  | VLeft a _ | VRight _ a => und a
  | VShrLoan l' a => if Nat.eqb l' l0 then True else l' <> l /\ und a
  | VMutBor _ c => und c
  | _ => True
  end.

Definition crosses (d : direct_path) (v : val) : Prop := exists d1 d2 y, d = d1 ++ PiUnloan :: d2 /\ dp_applies d1 v (VShrLoan l0 y).

(** A subvalue reached without crossing a loan [l0] keeps the property. *)
Lemma und_sub d v x : und v -> dp_applies d v x -> ~ crosses d v -> und x.
Proof.
  intros Hu Hd; revert Hu; induction Hd as [v | v0 v1 v dp Hd IH | v0 v1 v dp Hd IH | v0 v t dp Hd IH | v0 v t dp Hd IH | v0 v l' dp Hd IH | v0 v l' dp Hd IH];
    intros Hu Hc; cbn in Hu.
  - exact Hu.
  - apply IH; [tauto |]; intros (d1 & d2 & y & E & Hy); apply Hc; exists (PiProj 0 :: d1), d2, y; split; [rewrite E; reflexivity | constructor; exact Hy].
  - apply IH; [tauto |]; intros (d1 & d2 & y & E & Hy); apply Hc; exists (PiProj 1 :: d1), d2, y; split; [rewrite E; reflexivity | constructor; exact Hy].
  - apply IH; [tauto |]; intros (d1 & d2 & y & E & Hy); apply Hc; exists (PiProj 0 :: d1), d2, y; split; [rewrite E; reflexivity | constructor; exact Hy].
  - apply IH; [tauto |]; intros (d1 & d2 & y & E & Hy); apply Hc; exists (PiProj 1 :: d1), d2, y; split; [rewrite E; reflexivity | constructor; exact Hy].
  - destruct (Nat.eqb_spec l' l0) as [-> | Hne].
    + exfalso; apply Hc; exists [], dp, v0; split; [reflexivity | constructor].
    + apply IH; [tauto |]; intros (d1 & d2 & y & E & Hy); apply Hc; exists (PiUnloan :: d1), d2, y; split; [rewrite E; reflexivity | constructor; exact Hy].
  - apply IH; [exact Hu |]; intros (d1 & d2 & y & E & Hy); apply Hc.
    exists (PiUnbor :: d1), d2, y; split; [rewrite E; reflexivity | constructor; exact Hy].
Qed.

Lemma nocross d v : ~ In PiUnloan d -> ~ crosses d v.
Proof. intros H (d1 & d2 & y & -> & _); apply H; apply in_or_app; right; left; reflexivity. Qed.

Lemma crosses_lift s d v v' : crosses d v -> dp_applies [s] v' v -> crosses (s :: d) v'.
Proof. intros (d1 & d2 & y & -> & Hy) Hs; exists (s :: d1), d2, y; split; [reflexivity | exact (dp_applies_app [s] d1 _ _ _ Hs Hy)]. Qed.

(** A loan [l] lies below a loan [l0]. *)
Lemma und_loan d v u : und v -> dp_applies d v (VShrLoan l u) -> crosses d v.
Proof.
  intros Hu Hd; remember (VShrLoan l u) as x eqn:Ex; revert Hu.
  induction Hd as [v | v0 v1 v dp Hd IH | v0 v1 v dp Hd IH | v0 v t dp Hd IH | v0 v t dp Hd IH | v0 v l' dp Hd IH | v0 v l' dp Hd IH];
    intro Hu; subst; cbn in Hu.
  - destruct (Nat.eqb_spec l l0); [contradiction | tauto].
  - exact (crosses_lift _ _ _ _ (IH eq_refl (proj1 Hu)) (DPPair0 _ _ _ _ (DPNil _))).
  - exact (crosses_lift _ _ _ _ (IH eq_refl (proj2 Hu)) (DPPair1 _ _ _ _ (DPNil _))).
  - exact (crosses_lift _ _ _ _ (IH eq_refl Hu) (DPLeft _ _ _ _ (DPNil _))).
  - exact (crosses_lift _ _ _ _ (IH eq_refl Hu) (DPRight _ _ _ _ (DPNil _))).
  - destruct (Nat.eqb_spec l' l0) as [-> | Hne]; [exists [], dp, v0; split; [reflexivity | constructor] |].
    exact (crosses_lift _ _ _ _ (IH eq_refl (proj2 Hu)) (DPUnloan _ _ _ _ (DPNil _))).
  - exact (crosses_lift _ _ _ _ (IH eq_refl Hu) (DPUnbor _ _ _ _ (DPNil _))).
Qed.

Lemma crosses_down s d v v' : crosses (s :: d) v -> dp_applies [s] v v' -> (forall y, v <> VShrLoan l0 y) -> crosses d v'.
Proof.
  intros (d1 & d2 & y & E & Hy) Hs Hn; destruct d1 as [| s1 d1]; cbn in E; injection E as E1 E2; subst.
  - inversion Hy; subst; exfalso; exact (Hn _ eq_refl).
  - exists d1, d2, y; split; [reflexivity |]; destruct (proj1 (dp_applies_concat [_] d1 _ _) Hy) as (z & Hz & Hz').
    rewrite (dp_applies_det _ _ _ _ Hz Hs) in Hz'; exact Hz'.
Qed.

Lemma und_set d v x w : und v -> dp_applies d v x -> (und w \/ crosses d v) -> und (val_set d v w).
Proof.
  intros Hu Hd; revert Hu; induction Hd as [v | v0 v1 v dp Hd IH | v0 v1 v dp Hd IH | v0 v t dp Hd IH | v0 v t dp Hd IH | v0 v l' dp Hd IH | v0 v l' dp Hd IH];
    intros Hu Hw; unfold val_set in *; cbn in Hu |- *.
  - destruct Hw as [Hw | (d1 & d2 & y & E & _)]; [exact Hw | destruct d1; discriminate E].
  - split; [| tauto]; apply IH; [tauto |]; destruct Hw as [Hw | Hw]; [left; exact Hw | right; exact (crosses_down _ _ _ _ Hw (DPPair0 _ _ _ _ (DPNil _)) ltac:(intros y E; discriminate E))].
  - split; [tauto |]; apply IH; [tauto |]; destruct Hw as [Hw | Hw]; [left; exact Hw | right; exact (crosses_down _ _ _ _ Hw (DPPair1 _ _ _ _ (DPNil _)) ltac:(intros y E; discriminate E))].
  - apply IH; [tauto |]; destruct Hw as [Hw | Hw]; [left; exact Hw | right; exact (crosses_down _ _ _ _ Hw (DPLeft _ _ _ _ (DPNil _)) ltac:(intros y E; discriminate E))].
  - apply IH; [tauto |]; destruct Hw as [Hw | Hw]; [left; exact Hw | right; exact (crosses_down _ _ _ _ Hw (DPRight _ _ _ _ (DPNil _)) ltac:(intros y E; discriminate E))].
  - destruct (Nat.eqb_spec l' l0) as [-> | Hne]; [exact I |]; split; [tauto |]; apply IH; [tauto |].
    destruct Hw as [Hw | Hw]; [left; exact Hw | right; refine (crosses_down _ _ _ _ Hw (DPUnloan _ _ _ _ (DPNil _)) _); intros y E; injection E as E _; exact (Hne E)].
  - apply IH; [exact Hu |]; destruct Hw as [Hw | Hw]; [left; exact Hw | right; refine (crosses_down _ _ _ _ Hw (DPUnbor _ _ _ _ (DPNil _)) _); intros y E; discriminate E].
Qed.

Lemma er_same : forall v d x, und v -> ~ In PiUnloan d -> dp_applies d (er v) x ->
  exists x', dp_applies d v x' /\ x = er x' /\ forall w, er (val_set d v w) = val_set d (er v) (er w).
Proof.
  induction v as [| t | a IHa b IHb | a IHa t | t a IHa | t | l' t | l' a IHa | l' c IHc | l' t | t]; intros d x Hu Hn Hd.
  all: try (cbn in Hd; inversion Hd; subst; eexists; split; [constructor | split; reflexivity]).
  - inversion Hd as [y | ? ? ? d0 Hd0 | ? ? ? d0 Hd0 | | | |]; subst; [eexists; split; [constructor | split; reflexivity] | |].
    + destruct (IHa _ _ (proj1 Hu) (fun H => Hn (or_intror H)) Hd0) as (x' & H1 & -> & H3); exists x'; split; [constructor; exact H1 | split; [reflexivity |]].
      intro w; unfold val_set in *; cbn; rewrite <- H3; reflexivity.
    + destruct (IHb _ _ (proj2 Hu) (fun H => Hn (or_intror H)) Hd0) as (x' & H1 & -> & H3); exists x'; split; [constructor; exact H1 | split; [reflexivity |]].
      intro w; unfold val_set in *; cbn; rewrite <- H3; reflexivity.
  - inversion Hd as [y | | | ? ? ? d0 Hd0 | | |]; subst; [eexists; split; [constructor | split; reflexivity] |].
    destruct (IHa _ _ Hu (fun H => Hn (or_intror H)) Hd0) as (x' & H1 & -> & H3); exists x'; split; [constructor; exact H1 | split; [reflexivity |]].
    intro w; unfold val_set in *; cbn; rewrite <- H3; reflexivity.
  - inversion Hd as [y | | | | ? ? ? d0 Hd0 | |]; subst; [eexists; split; [constructor | split; reflexivity] |].
    destruct (IHa _ _ Hu (fun H => Hn (or_intror H)) Hd0) as (x' & H1 & -> & H3); exists x'; split; [constructor; exact H1 | split; [reflexivity |]].
    intro w; unfold val_set in *; cbn; rewrite <- H3; reflexivity.
  - cbn in Hu, Hd; destruct (Nat.eqb_spec l' l0) as [-> | Hne0].
    + destruct (Nat.eqb_spec l0 l) as [E | _]; [exfalso; exact (Hll (eq_sym E)) |].
      inversion Hd as [| | | | | ? ? ? d0 Hd0 |]; subst; [| exfalso; apply Hn; left; reflexivity].
      exists (VShrLoan l0 a); split; [constructor | split; [cbn; destruct (Nat.eqb_spec l0 l) as [E | _]; [exfalso; exact (Hll (eq_sym E)) | reflexivity] | intro w; reflexivity]].
    + destruct Hu as [Hl' _]; destruct (Nat.eqb_spec l' l) as [E | _]; [contradiction |].
      inversion Hd as [| | | | | ? ? ? d0 Hd0 |]; subst; [| exfalso; apply Hn; left; reflexivity].
      exists (VShrLoan l' a); split; [constructor | split; [cbn; destruct (Nat.eqb_spec l' l); [contradiction | reflexivity] | intro w; reflexivity]].
  - inversion Hd as [y | | | | | | ? ? ? d0 Hd0]; subst; [eexists; split; [constructor | split; reflexivity] |].
    destruct (IHc _ _ Hu (fun H => Hn (or_intror H)) Hd0) as (x' & H1 & -> & H3); exists x'; split; [constructor; exact H1 | split; [reflexivity |]].
    intro w; unfold val_set in *; cbn; rewrite <- H3; reflexivity.
Qed.

Lemma er_ibl l' x : is_borrow_loan l' x -> (forall u, x <> VShrLoan l u) -> is_borrow_loan l' (er x).
Proof.
  intros H Hx; inversion H as [? v | ? t | ? t | ? u]; subst; cbn; try constructor.
  destruct (Nat.eqb_spec l' l) as [-> | _]; [exfalso; exact (Hx _ eq_refl) | apply IsShrLoan].
Qed.

Lemma l0_kept d w y : dp_applies d w (VShrLoan l0 y) -> exists d0, dp_applies d0 (er w) (VShrLoan l0 (er y)).
Proof.
  intro Hd; destruct (er_path_fwd l _ _ _ Hd) as (d0 & H); exists d0; cbn in H.
  destruct (Nat.eqb_spec l0 l) as [E | _]; [exfalso; exact (Hll (eq_sym E)) | exact H].
Qed.

Lemma nolocs_er w : und w -> val_has_no_locs (er w) -> val_has_no_locs w.
Proof.
  intros Hu Hn l' Hc; inversion Hc as [? d ? sv Hd Hl]; subst.
  assert (Hloan : forall u, sv = VShrLoan l u -> False).
  { intros u ->; destruct (und_loan _ _ _ Hu Hd) as (d1 & d2 & y & _ & Hy); destruct (l0_kept _ _ _ Hy) as (d0 & H0).
    exact (Hn l0 (VCL _ _ _ _ H0 (IsShrLoan _ _))). }
  destruct (er_path_fwd l _ _ _ Hd) as (d0 & H0); exact (Hn l' (VCL _ _ _ _ H0 (er_ibl _ _ Hl (fun u E => Hloan u E)))).
Qed.

Lemma noloans_er w : und w -> no_loans (er w) -> no_loans w.
Proof.
  intros Hu [Hm Hs]; split.
  - intros (d & l' & t & Hd); destruct (er_path_fwd l _ _ _ Hd) as (d0 & H0); apply Hm; exists d0, l', t; exact H0.
  - intros (d & l' & u & Hd); destruct (Nat.eqb_spec l' l) as [-> | Hne].
    + destruct (und_loan _ _ _ Hu Hd) as (d1 & d2 & y & _ & Hy); destruct (l0_kept _ _ _ Hy) as (d0 & H0); apply Hs; exists d0, l0, (er y); exact H0.
    + destruct (er_path_fwd l _ _ _ Hd) as (d0 & H0); cbn in H0; destruct (Nat.eqb_spec l' l); [contradiction |].
      apply Hs; exists d0, l', (er u); exact H0.
Qed.

End Under.

(** * Erasing a loan in a state *)

Section States.

Variable l : loc.

Definition erf (f : frame) : frame := {| locv := er l (locv f); inv := er l (inv f); retv := er l (retv f) |}.

Definition ers (o : state) : state := {| frames := map erf (frames o); anons := map (er l) (anons o); abs := map (map (er l)) (abs o) |}.

Lemma ers_get_abs (L : list region_abs) r i :
  match nth_error (map (map (er l)) L) r with Some A => nth_error A i | None => None end =
  option_map (er l) (match nth_error L r with Some A => nth_error A i | None => None end).
Proof. revert r; induction L as [| A L IH]; intros [| r]; simpl; [reflexivity | reflexivity | apply nth_error_map | apply IH]. Qed.

Lemma ers_get va o : state_get_va va (ers o) = option_map (er l) (state_get_va va o).
Proof.
  destruct va as [n x | n | r i]; simpl.
  - rewrite nth_error_map; destruct (nth_error (frames o) n); [destruct x |]; reflexivity.
  - apply nth_error_map.
  - unfold get_abs; simpl; apply ers_get_abs.
Qed.

Lemma ers_set va w o : state_set_fun va (er l w) (ers o) = ers (state_set_fun va w o).
Proof.
  destruct o as [fr an ab]; destruct va as [n x | n | r i]; unfold ers; simpl.
  - rewrite nth_error_map; destruct (nth_error fr n) as [f |] eqn:E; simpl; [| reflexivity].
    f_equal; rewrite <- list_set_map; f_equal; destruct x; reflexivity.
  - rewrite list_set_map; reflexivity.
  - rewrite nth_error_map; change (@nth_error (list val) ab r) with (@nth_error region_abs ab r).
    destruct (nth_error ab r) as [A |]; simpl; [| reflexivity].
    rewrite list_set_map, <- (list_set_map (map (er l)) r (list_set i w A)); reflexivity.
Qed.

Lemma ers_write va d r o w : state_get_va va o = Some r ->
  ers (state_write (va, d) o w) = state_set_fun va (er l (val_set d r w)) (ers o).
Proof. intro Hg; rewrite (state_write_root _ _ _ _ _ Hg), ers_set; reflexivity. Qed.

Lemma ers_fp_inv va d o x : fp_applies (va, d) (ers o) x ->
  exists d' x', fp_applies (va, d') o x' /\ x = er l x' /\ (forall u, x' <> VShrLoan l u) /\
    forall w, ers (state_write (va, d') o w) = state_write (va, d) (ers o) (er l w).
Proof.
  intros (y & Hg & Hd); cbn [fst snd] in *; rewrite ers_get in Hg; destruct (state_get_va va o) as [r |] eqn:E; [| discriminate].
  injection Hg as <-; destruct (er_path l _ _ _ Hd) as (d' & x' & H1 & -> & H2 & H3).
  exists d', x'; split; [exists r; split; assumption | split; [reflexivity | split; [exact H2 |]]].
  intro w; rewrite (ers_write _ _ _ _ _ E), H3, (state_write_root _ _ _ _ _ (eq_trans (ers_get va o) (f_equal _ E))); reflexivity.
Qed.

Lemma ers_fp va d' o x' : fp_applies (va, d') o x' -> exists d, fp_applies (va, d) (ers o) (er l x').
Proof.
  intros (r & Hg & Hd); cbn [fst snd] in Hg, Hd; destruct (er_path_fwd l _ _ _ Hd) as (d & H); exists d, (er l r); split; [cbn; rewrite ers_get, Hg; reflexivity | exact H].
Qed.

Lemma ers_shr_bor l' o : state_contains_shr_bor l' (ers o) <-> state_contains_shr_bor l' o.
Proof.
  split; intro H; inversion H as [? ? [va d] v Hf Hs]; subst; inversion Hs as [? t]; subst.
  - destruct (ers_fp_inv _ _ _ _ Hf) as (d' & x' & Hx & E & Hnl & _); destruct x'; try discriminate E.
    + cbn in E; destruct (Nat.eqb_spec l0 l) as [-> | _]; [exfalso; exact (Hnl _ eq_refl) | discriminate E].
    + injection E as -> ->; exact (SCSB _ _ _ _ Hx (IsShrBor_ _ _)).
  - destruct (ers_fp _ _ _ _ Hf) as (d0 & H0); exact (SCSB _ _ _ _ H0 (IsShrBor_ _ _)).
Qed.

Lemma ers_shr_loan_inv l' o : state_contains_shr_loan l' (ers o) -> state_contains_shr_loan l' o.
Proof.
  intro H; inversion H as [? ? [va d] v Hf Hs]; subst; inversion Hs as [? u]; subst.
  destruct (ers_fp_inv _ _ _ _ Hf) as (d' & x' & Hx & E & Hnl & _); destruct x'; try discriminate E.
  cbn in E; destruct (Nat.eqb_spec l0 l) as [-> | _]; [exfalso; exact (Hnl _ eq_refl) | injection E as <- _].
  exact (SCSL _ _ _ _ Hx (IsShrLoan_ _ _)).
Qed.

Lemma ers_id o : (forall t, ~ In (ELoan TShr l t) (state_eps o)) -> ers o = o.
Proof.
  intro H; assert (Hw : forall w, In w (state_vals o) -> er l w = w).
  { intros w Hw; apply er_id; intros t Hi; apply (H t); apply in_flat_map; exists w; split; assumption. }
  destruct o as [fr an ab]; unfold state_vals in Hw; cbn [frames anons abs] in Hw; unfold ers; cbn [frames anons abs].
  f_equal; rewrite <- map_id; apply map_ext_in; intros x Hx.
  - destruct x as [x0 x1 x2]; unfold erf; cbn [locv inv retv].
    rewrite !Hw; [reflexivity | ..]; apply in_or_app; left; apply in_flat_map; exists {| locv := x0; inv := x1; retv := x2 |}; simpl; tauto.
  - apply Hw; apply in_or_app; right; apply in_or_app; left; exact Hx.
  - rewrite <- map_id; apply map_ext_in; intros w Hw'; apply Hw; apply in_or_app; right; apply in_or_app; right.
    apply in_concat; exists x; split; assumption.
Qed.

Lemma ers_unique va d o w : fp_applies (va, d) o (VShrLoan l w) -> NoDup (loan_labs (state_eps o)) -> ers o = state_write (va, d) o w.
Proof.
  intros Hf Hc; pose proof Hf as (r & Hg & Hd); cbn [fst snd] in Hg, Hd.
  assert (Hu : state_updates (va, d) o w (state_write (va, d) o w))
    by (apply state_updates_write; split; [exists (VShrLoan l w); split; [exact Hf | reflexivity] | reflexivity]).
  assert (HP : count_occ Nat.eq_dec (loan_labs (state_eps (state_write (va, d) o w))) l + S (count_occ Nat.eq_dec (loan_labs (val_eps w)) l) =
                count_occ Nat.eq_dec (loan_labs (state_eps o)) l + count_occ Nat.eq_dec (loan_labs (val_eps w)) l).
  { pose proof (Permutation_flat_map (fun e => match e with ELoan _ l _ => [l] | _ => [] end) (state_updates_eps_at _ _ _ _ _ Hu Hf)) as HP.
    apply (Permutation_count_occ Nat.eq_dec) with (x := l) in HP; cbn [val_eps] in HP; rewrite !flat_map_app, !count_occ_app in HP.
    cbn [flat_map app] in HP; rewrite count_occ_cons_eq in HP by reflexivity; exact HP. }
  pose proof (nodup_count _ l Hc (loan_label_member _ _ _ _ (at_state_eps _ _ _ _ Hf eq_refl))) as C.
  rewrite <- (ers_id (state_write (va, d) o w)).
  - rewrite (ers_write _ _ _ _ _ Hg), (er_set_loan _ _ _ _ Hd), state_set_fun_self; [reflexivity |].
    rewrite ers_get, Hg; reflexivity.
  - intros t Hi; pose proof (loan_label_member _ _ _ _ Hi) as Hl; apply (count_occ_In Nat.eq_dec) in Hl; lia.
Qed.

End States.

(** * [under] along reorganisations *)

Section UnderSteps.

Variables (l l0 : loc).
Hypothesis Hll : l <> l0.

Local Notation und := (und l l0).
Local Notation crosses := (crosses l0).

Lemma und_sym t : und (sym_of t).
Proof. induction t; cbn; tauto. Qed.

Lemma und_sub_or d v x : und v -> dp_applies d v x -> und x \/ crosses d v.
Proof.
  intros Hu Hd; revert Hu; induction Hd as [v | v0 v1 v dp Hd IH | v0 v1 v dp Hd IH | v0 v t dp Hd IH | v0 v t dp Hd IH | v0 v l' dp Hd IH | v0 v l' dp Hd IH];
    intros Hu; cbn in Hu.
  - left; exact Hu.
  - destruct (IH (proj1 Hu)) as [H | H]; [left; exact H | right; exact (crosses_lift _ _ _ _ _ H (DPPair0 _ _ _ _ (DPNil _)))].
  - destruct (IH (proj2 Hu)) as [H | H]; [left; exact H | right; exact (crosses_lift _ _ _ _ _ H (DPPair1 _ _ _ _ (DPNil _)))].
  - destruct (IH Hu) as [H | H]; [left; exact H | right; exact (crosses_lift _ _ _ _ _ H (DPLeft _ _ _ _ (DPNil _)))].
  - destruct (IH Hu) as [H | H]; [left; exact H | right; exact (crosses_lift _ _ _ _ _ H (DPRight _ _ _ _ (DPNil _)))].
  - destruct (Nat.eqb_spec l' l0) as [-> | Hne]; [right; exists [], dp, v0; split; [reflexivity | constructor] |].
    destruct (IH (proj2 Hu)) as [H | H]; [left; exact H | right; exact (crosses_lift _ _ _ _ _ H (DPUnloan _ _ _ _ (DPNil _)))].
  - destruct (IH Hu) as [H | H]; [left; exact H | right; exact (crosses_lift _ _ _ _ _ H (DPUnbor _ _ _ _ (DPNil _)))].
Qed.

Lemma end_elem_und e e' : vanilla.symbolic.operations.ValueOperations.end_elem e e' -> und e'.
Proof. destruct 1; cbn; [exact I | apply und_sym]. Qed.

Lemma crosses_snoc d v l' w : crosses (d ++ [PiUnloan]) v -> dp_applies d v (VShrLoan l' w) -> l' <> l0 -> crosses d v.
Proof.
  intros (d1 & d2 & y & E & Hy) Hd Hne; destruct d2 as [| z d2] using rev_ind.
  - apply app_inj_tail in E as [-> _]; exfalso; pose proof (dp_applies_det _ _ _ _ Hd Hy) as E; injection E as E _; exact (Hne E).
  - rewrite app_comm_cons, app_assoc in E; apply app_inj_tail in E as [-> _]; exists d1, d2, y; split; [reflexivity | exact Hy].
Qed.

Lemma state_updates_und va d o w o' : state_updates (va, d) o w o' -> sall und o ->
  (und w \/ forall r, state_get_va va o = Some r -> crosses d r) -> sall und o'.
Proof.
  intros (b & b' & Hg & Hv & Hs) Ho Hw; cbn [fst snd] in *; apply (sall_set _ _ _ _ _ Hs Ho).
  apply val_updates_set in Hv as [(u & Hu & _) ->].
  apply (und_set _ _ _ _ _ _ (sall_get _ _ _ _ Ho Hg) Hu); destruct Hw as [Hw | Hw]; [left; exact Hw | right; exact (Hw _ Hg)].
Qed.

Lemma env_reorg_und o o' : env_reorg o o' -> sall und o -> state_contains_shr_bor l0 o -> sall und o'.
Proof.
  intros H Ho Hb; destruct H as [l' w [va d] o o' Hnb Hg | o o' [va d] l' t Hnbv Hna Hbf Hl Hu
                                | o o1 o2 [va d] owner l' w t' Hnbv Hna Hbf Hnl Hu Hg Hty
                                | a res hd tl an fr He].
  - assert (Hne : l' <> l0) by (intros ->; exact (Hnb Hb)).
    remember (VShrLoan l' w) as x eqn:Ex.
    destruct Hg as [fp x o w0 o' _ Hf Hup | w0 e FR an ahd ahd' atl abtl _]; [subst x | exact (sall_drop_elem _ _ _ _ _ _ _ _ Ho)].
    apply (state_updates_und _ _ _ _ _ Hup Ho); destruct Hf as (r & Hg & Hd); cbn [fst snd] in *.
    destruct (und_sub_or _ _ _ (sall_get _ _ _ _ Ho Hg) (dp_applies_app _ _ _ _ _ Hd (DPUnloan _ _ _ _ (DPNil _)))) as [Hc | Hc]; [left; exact Hc |].
    right; intros r' Hg'; rewrite Hg in Hg'; injection Hg' as <-; exact (crosses_snoc _ _ _ _ Hc Hd Hne).
  - exact (state_updates_und _ _ _ _ _ Hu Ho (or_introl I)).
  - pose proof (state_updates_und _ _ _ _ _ Hu Ho (or_introl I)) as Ho1.
    destruct Hbf as (r & Hgr & Hdr).
    destruct Hg as [[vo dw] x o1x w0 o2x _ _ Hup | w0 e FR an ahd ahd' atl abtl _]; [| exact (sall_drop_elem _ _ _ _ _ _ _ _ Ho1)].
    apply (state_updates_und _ _ _ _ _ Hup Ho1); left.
    apply (und_sub _ _ (d ++ [PiUnbor]) r); [exact (sall_get _ _ _ _ Ho Hgr) | exact (dp_applies_app _ _ _ _ _ Hdr (DPUnbor _ _ _ _ (DPNil _))) |].
    apply nocross; intro Hi; apply in_app_or in Hi as [Hi | [E | []]]; [exact (Hnbv (or_introl Hi)) | discriminate E].
  - exact (sall_end_abstraction _ _ _ _ _ _ _ (Forall2_impl _ end_elem_und He) Ho).
Qed.

Lemma ers_fp_same va d o x : sall und o -> ~ In PiUnloan d -> fp_applies (va, d) (ers l o) x ->
  exists x', fp_applies (va, d) o x' /\ x = er l x' /\ (forall u, x' <> VShrLoan l u) /\
    forall w, ers l (state_write (va, d) o w) = state_write (va, d) (ers l o) (er l w).
Proof.
  intros Ho Hn (y & Hg & Hd); cbn [fst snd] in *; rewrite ers_get in Hg; destruct (state_get_va va o) as [r |] eqn:E; [| discriminate].
  injection Hg as <-; destruct (er_same l l0 Hll r d x (sall_get _ _ _ _ Ho E) Hn Hd) as (x' & H1 & -> & H3).
  exists x'; split; [exists r; split; assumption | split; [reflexivity | split]].
  - intros u ->; pose proof (und_sub _ _ _ _ _ (sall_get _ _ _ _ Ho E) H1 (nocross _ _ _ Hn)) as Hu; cbn in Hu.
    destruct (Nat.eqb_spec l l0); [contradiction | tauto].
  - intro w; rewrite (ers_write _ _ _ _ _ _ E), H3, (state_write_root _ _ _ _ _ (eq_trans (ers_get l va o) (f_equal _ E))); reflexivity.
Qed.

End UnderSteps.
