(*! Erasing the shared loan [l] ([er], [ers]): the loan is replaced by its
    content.  A path of the erased value is a path of the value with
    [PiUnloan] added where it crosses the loan ([er_path]); when loan [l] only
    sits under a loan [l0] ([under]), a path with no [PiUnloan] is the same
    on both sides. *)

From Stdlib Require Import List Arith Lia.
Require Import Mechanization.semantics.views.combined.PlusSemantics.
Require Import Mechanization.semantics.common.data.Base Mechanization.proofs.common.lib Mechanization.proofs.common.operations.CommonOperations.
Require Import Mechanization.proofs.views.combined.PlusSemantics.
Require Import Mechanization.proofs.views.symbolic.operations.ValueOperations.
Require Import Mechanization.proofs.views.invariants.Endpoints.
Require Import Mechanization.proofs.views.invariants.EntryLoans.
Require Import Mechanization.proofs.views.spec.StateWF.
Require Import Mechanization.proofs.views.invariants.VanillaWF.
Import ListNotations.

Section Erase.

Variable l : loc.

Fixpoint er (v : val) : val :=
  match v with
  | VPair a b => VPair (er a) (er b)
  | VLeft a t => VLeft (er a) t
  | VRight t a => VRight t (er a)
  | VShrLoan l' a => if Nat.eqb l' l then er a else VShrLoan l' (er a)
  | VBorrow t bc =>
      VBorrow t match bc with
                | SingleBorrow q b => SingleBorrow q (match b with BMut l' c => BMut l' (er c) | _ => b end)
                | DoubleBorrow b0 b1 => DoubleBorrow (match b0 with BMut l' c => BMut l' (er c) | _ => b0 end)
                                                     (match b1 with BMut l' c => BMut l' (er c) | _ => b1 end)
                end
  | _ => v
  end.

Definition ee (b : borrow_entry) : borrow_entry := match b with BMut l' c => BMut l' (er c) | _ => b end.

Definition ec (bc : borrow_content) : borrow_content :=
  match bc with SingleBorrow q b => SingleBorrow q (ee b) | DoubleBorrow b0 b1 => DoubleBorrow (ee b0) (ee b1) end.

Lemma er_borrow t bc : er (VBorrow t bc) = VBorrow t (ec bc).
Proof. destruct bc; reflexivity. Qed.

Lemma ee_mode b : entry_mode (ee b) = entry_mode b.
Proof. destruct b; reflexivity. Qed.

Lemma ec_view bc : view_of (ec bc) = view_of bc.
Proof. destruct bc; cbn; rewrite ?ee_mode; reflexivity. Qed.

Lemma ec_dead bc : all_dead (ec bc) = all_dead bc.
Proof. destruct bc as [q [] | [] []]; reflexivity. Qed.

Lemma er_ty v : ty_of (er v) = ty_of v.
Proof.
  induction v; cbn; try congruence.
  - destruct (Nat.eqb_spec l0 l); cbn; congruence.
  - destruct b as [q [] | [] []]; reflexivity.
Qed.

Lemma er_id v : ~ In (ELoan TShr l) (val_eps v) -> er v = v.
Proof.
  revert v; apply (val_ind_mut (fun v => ~ In (ELoan TShr l) (val_eps v) -> er v = v)
                     (fun b => ~ In (ELoan TShr l) (entry_eps val_eps b) -> ee b = b)
                     (fun bc => ~ In (ELoan TShr l) (content_eps bc) -> ec bc = bc)); cbn; intros; rewrite ?in_app_iff in *.
  all: try reflexivity.
  all: try (rewrite H; [reflexivity | tauto]).
  all: try (rewrite H, H0; [reflexivity | tauto | tauto]).
  - destruct (Nat.eqb_spec l0 l) as [-> | _]; [exfalso; tauto | rewrite H; [reflexivity | tauto]].
  - rewrite <- (H H0) at 2; destruct b; reflexivity.
Qed.

Lemma er_vp q bc b : vp_applies q bc b -> vp_applies q (ec bc) (ee b).
Proof. destruct 1; constructor. Qed.

Lemma er_vp_inv q bc b' : vp_applies q (ec bc) b' -> exists b, vp_applies q bc b /\ b' = ee b.
Proof. destruct bc; cbn; inversion 1; subst; eexists; split; constructor || reflexivity. Qed.

Lemma ee_mut b l' c' : ee b = BMut l' c' -> exists c, b = BMut l' c /\ c' = er c.
Proof. destruct b; cbn; intro E; try discriminate E; injection E as E1 E2; subst; eexists; split; reflexivity. Qed.

Lemma ec_map q bc l' c h h' : vp_applies q bc (BMut l' c) -> er (h c) = h' (er c) ->
  ec (content_map q h bc) = content_map q h' (ec bc).
Proof. inversion 1; subst; intro E; cbn; rewrite ?vp_eqb_refl; cbn; rewrite E; reflexivity. Qed.

Definition erp (v : val) : Prop := forall d x, dp_applies d (er v) x ->
  exists d' x', dp_applies d' v x' /\ x = er x' /\ (forall u, x' <> VShrLoan l u) /\
    forall w, er (val_set d' v w) = val_set d (er v) (er w).

Lemma erp_here v : (forall u, v <> VShrLoan l u) -> exists d' x', dp_applies d' v x' /\ er v = er x' /\ (forall u, x' <> VShrLoan l u) /\
    forall w, er (val_set d' v w) = val_set [] (er v) (er w).
Proof. intro H; exists [], v; split; [constructor | split; [reflexivity | split; [exact H | intro w; reflexivity]]]. Qed.

(** A path of [er v], read back in [v]; the write commutes with [er]. *)
Lemma er_path : forall v, erp v.
Proof.
  apply (val_ind_mut erp (fun b => forall l' c, b = BMut l' c -> erp c) (fun bc => forall q l' c, vp_applies q bc (BMut l' c) -> erp c)); unfold erp.
  - intros d x Hd; inversion Hd; subst; apply erp_here; intros u E; discriminate E.
  - intros a IHa b IHb d x Hd; inversion Hd as [y | ? ? ? d0 Hd0 | ? ? ? d0 Hd0 | | | |]; subst.
    + apply erp_here; intros u E; discriminate E.
    + destruct (IHa _ _ Hd0) as (d' & x' & H1 & -> & H2 & H3); exists (PiProj 0 :: d'), x'; repeat split; [constructor; exact H1 | exact H2 |].
      intro w; unfold val_set in *; cbn; rewrite <- H3; reflexivity.
    + destruct (IHb _ _ Hd0) as (d' & x' & H1 & -> & H2 & H3); exists (PiProj 1 :: d'), x'; repeat split; [constructor; exact H1 | exact H2 |].
      intro w; unfold val_set in *; cbn; rewrite <- H3; reflexivity.
  - intros a IHa t d x Hd; inversion Hd as [y | | | ? ? ? d0 Hd0 | | |]; subst.
    + apply erp_here; intros u E; discriminate E.
    + destruct (IHa _ _ Hd0) as (d' & x' & H1 & -> & H2 & H3); exists (PiProj 0 :: d'), x'; repeat split; [constructor; exact H1 | exact H2 |].
      intro w; unfold val_set in *; cbn; rewrite <- H3; reflexivity.
  - intros t a IHa d x Hd; inversion Hd as [y | | | | ? ? ? d0 Hd0 | |]; subst.
    + apply erp_here; intros u E; discriminate E.
    + destruct (IHa _ _ Hd0) as (d' & x' & H1 & -> & H2 & H3); exists (PiProj 1 :: d'), x'; repeat split; [constructor; exact H1 | exact H2 |].
      intro w; unfold val_set in *; cbn; rewrite <- H3; reflexivity.
  - intros t d x Hd; inversion Hd; subst; apply erp_here; intros u E; discriminate E.
  - intros l0 t d x Hd; inversion Hd; subst; apply erp_here; intros u E; discriminate E.
  - intros l0 a IHa d x Hd; cbn in Hd; destruct (Nat.eqb_spec l0 l) as [-> | Hne].
    + destruct (IHa _ _ Hd) as (d' & x' & H1 & -> & H2 & H3); exists (PiUnloan :: d'), x'; repeat split; [constructor; exact H1 | exact H2 |].
      intro w; unfold val_set in *; cbn; rewrite Nat.eqb_refl; exact (H3 w).
    + inversion Hd as [y | | | | | ? ? ? d0 Hd0 |]; subst.
      * exists [], (VShrLoan l0 a); split; [constructor | split; [cbn; destruct (Nat.eqb_spec l0 l); [contradiction | reflexivity] |]].
        split; [intros u E; injection E as E; contradiction | intro w; reflexivity].
      * destruct (IHa _ _ Hd0) as (d' & x' & H1 & -> & H2 & H3); exists (PiUnloan :: d'), x'; repeat split; [constructor; exact H1 | exact H2 |].
        intro w; unfold val_set in *; cbn; destruct (Nat.eqb_spec l0 l); [contradiction |]; rewrite <- H3; reflexivity.
  - intros t bc IH d x Hd; rewrite er_borrow in Hd; inversion Hd as [y | | | | | | t0 bc0 q l' c' x0 d0 Hv Hd0]; subst.
    + apply erp_here; intros u E; discriminate E.
    + destruct (er_vp_inv _ _ _ Hv) as (b & Hv' & Eb); destruct (ee_mut _ _ _ (eq_sym Eb)) as (c & -> & ->).
      destruct (IH _ _ _ Hv' _ _ Hd0) as (d' & x' & H1 & -> & H2 & H3); exists (PiUnbor q :: d'), x'; repeat split; [econstructor; eassumption | exact H2 |].
      intro w; unfold val_set in *; rewrite !er_borrow; cbn [val_map]; rewrite er_borrow; f_equal; exact (ec_map _ _ _ _ _ _ Hv' (H3 w)).
  - intros t d x Hd; inversion Hd; subst; apply erp_here; intros u E; discriminate E.
  - intros t d x Hd; inversion Hd; subst; apply erp_here; intros u E; discriminate E.
  - intros l' c IH l2 c2 E; injection E as <- <-; exact IH.
  - intros l' t l2 c E; discriminate E.
  - intros k l2 c E; discriminate E.
  - intros q b IH q' l2 c Hv; inversion Hv; subst; exact (IH _ _ eq_refl).
  - intros b0 IH0 b1 IH1 q l2 c Hv; inversion Hv; subst; [exact (IH0 _ _ eq_refl) | exact (IH1 _ _ eq_refl)].
Qed.

Lemma er_path_fwd : forall v d' x', dp_applies d' v x' -> exists d, dp_applies d (er v) (er x').
Proof.
  apply (val_ind_mut (fun v => forall d' x', dp_applies d' v x' -> exists d, dp_applies d (er v) (er x'))
                     (fun b => forall l' c, b = BMut l' c -> forall d' x', dp_applies d' c x' -> exists d, dp_applies d (er c) (er x'))
                     (fun bc => forall q l' c, vp_applies q bc (BMut l' c) -> forall d' x', dp_applies d' c x' -> exists d, dp_applies d (er c) (er x'))).
  - intros d' x' Hd; inversion Hd; subst; exists []; constructor.
  - intros a IHa b IHb d' x' Hd; inversion Hd as [| ? ? ? d0 Hd0 | ? ? ? d0 Hd0 | | | |]; subst; [exists []; constructor | |].
    + destruct (IHa _ _ Hd0) as (d & H); exists (PiProj 0 :: d); constructor; exact H.
    + destruct (IHb _ _ Hd0) as (d & H); exists (PiProj 1 :: d); constructor; exact H.
  - intros a IHa t d' x' Hd; inversion Hd as [| | | ? ? ? d0 Hd0 | | |]; subst; [exists []; constructor |].
    destruct (IHa _ _ Hd0) as (d & H); exists (PiProj 0 :: d); constructor; exact H.
  - intros t a IHa d' x' Hd; inversion Hd as [| | | | ? ? ? d0 Hd0 | |]; subst; [exists []; constructor |].
    destruct (IHa _ _ Hd0) as (d & H); exists (PiProj 1 :: d); constructor; exact H.
  - intros t d' x' Hd; inversion Hd; subst; exists []; constructor.
  - intros l0 t d' x' Hd; inversion Hd; subst; exists []; constructor.
  - intros l0 a IHa d' x' Hd; inversion Hd as [| | | | | ? ? ? d0 Hd0 |]; subst; [exists []; constructor |].
    destruct (IHa _ _ Hd0) as (d & H); cbn; destruct (Nat.eqb_spec l0 l); [exists d; exact H | exists (PiUnloan :: d); constructor; exact H].
  - intros t bc IH d' x' Hd; inversion Hd as [| | | | | | t0 bc0 q l' c x0 d0 Hv Hd0]; subst; [exists []; constructor |].
    destruct (IH _ _ _ Hv _ _ Hd0) as (d & H); exists (PiUnbor q :: d); rewrite er_borrow; exact (DPUnbor _ _ _ _ _ _ _ (er_vp _ _ _ Hv) H).
  - intros t d' x' Hd; inversion Hd; subst; exists []; constructor.
  - intros t d' x' Hd; inversion Hd; subst; exists []; constructor.
  - intros l' c IH l2 c2 E; injection E as <- <-; exact IH.
  - intros l' t l2 c E; discriminate E.
  - intros k l2 c E; discriminate E.
  - intros q b IH q' l2 c Hv; inversion Hv; subst; exact (IH _ _ eq_refl).
  - intros b0 IH0 b1 IH1 q l2 c Hv; inversion Hv; subst; [exact (IH0 _ _ eq_refl) | exact (IH1 _ _ eq_refl)].
Qed.

Lemma er_set_loan d r w : dp_applies d r (VShrLoan l w) -> er (val_set d r w) = er r.
Proof.
  intro H; remember (VShrLoan l w) as x eqn:Ex.
  induction H as [v | v0 v1 v dp _ IH | v0 v1 v dp _ IH | v0 v t dp _ IH | v0 v t dp _ IH | v0 v l0 dp _ IH | t bc q l0 v0 v dp He _ IH];
    subst; unfold val_set in *; cbn.
  - rewrite Nat.eqb_refl; reflexivity.
  - rewrite IH; reflexivity.
  - rewrite IH; reflexivity.
  - rewrite IH; reflexivity.
  - rewrite IH; reflexivity.
  - rewrite IH; reflexivity.
  - f_equal; inversion He; subst; cbn; rewrite ?vp_eqb_refl; cbn; rewrite IH; reflexivity.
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
  | VBorrow _ bc =>
      match bc with
      | SingleBorrow _ b => match b with BMut _ c => und c | _ => True end
      | DoubleBorrow b0 b1 => match b0 with BMut _ c => und c | _ => True end /\ match b1 with BMut _ c => und c | _ => True end
      end
  | _ => True
  end.

Definition crosses (d : direct_path) (v : val) : Prop := exists d1 d2 y, d = d1 ++ PiUnloan :: d2 /\ dp_applies d1 v (VShrLoan l0 y).

Lemma und_vp q bc l' c : (match bc with
      | SingleBorrow _ b => match b with BMut _ c => und c | _ => True end
      | DoubleBorrow b0 b1 => match b0 with BMut _ c => und c | _ => True end /\ match b1 with BMut _ c => und c | _ => True end
      end) -> vp_applies q bc (BMut l' c) -> und c.
Proof. intros H Hv; inversion Hv; subst; cbn in H; tauto. Qed.

(** A subvalue reached without crossing a loan [l0] keeps the property. *)
Lemma und_sub d v x : und v -> dp_applies d v x -> ~ crosses d v -> und x.
Proof.
  intros Hu Hd; revert Hu; induction Hd as [v | v0 v1 v dp Hd IH | v0 v1 v dp Hd IH | v0 v t dp Hd IH | v0 v t dp Hd IH | v0 v l' dp Hd IH | t bc q l' v0 v dp He Hd IH];
    intros Hu Hc; cbn in Hu.
  - exact Hu.
  - apply IH; [tauto |]; intros (d1 & d2 & y & E & Hy); apply Hc; exists (PiProj 0 :: d1), d2, y; split; [rewrite E; reflexivity | constructor; exact Hy].
  - apply IH; [tauto |]; intros (d1 & d2 & y & E & Hy); apply Hc; exists (PiProj 1 :: d1), d2, y; split; [rewrite E; reflexivity | constructor; exact Hy].
  - apply IH; [tauto |]; intros (d1 & d2 & y & E & Hy); apply Hc; exists (PiProj 0 :: d1), d2, y; split; [rewrite E; reflexivity | constructor; exact Hy].
  - apply IH; [tauto |]; intros (d1 & d2 & y & E & Hy); apply Hc; exists (PiProj 1 :: d1), d2, y; split; [rewrite E; reflexivity | constructor; exact Hy].
  - destruct (Nat.eqb_spec l' l0) as [-> | Hne].
    + exfalso; apply Hc; exists [], dp, v0; split; [reflexivity | constructor].
    + apply IH; [tauto |]; intros (d1 & d2 & y & E & Hy); apply Hc; exists (PiUnloan :: d1), d2, y; split; [rewrite E; reflexivity | constructor; exact Hy].
  - apply IH; [exact (und_vp _ _ _ _ Hu He) |]; intros (d1 & d2 & y & E & Hy); apply Hc.
    exists (PiUnbor q :: d1), d2, y; split; [rewrite E; reflexivity | econstructor; eassumption].
Qed.

Lemma nocross d v : ~ In PiUnloan d -> ~ crosses d v.
Proof. intros H (d1 & d2 & y & -> & _); apply H; apply in_or_app; right; left; reflexivity. Qed.

Lemma crosses_lift s d v v' : crosses d v -> dp_applies [s] v' v -> crosses (s :: d) v'.
Proof. intros (d1 & d2 & y & -> & Hy) Hs; exists (s :: d1), d2, y; split; [reflexivity | exact (dp_applies_app [s] d1 _ _ _ Hs Hy)]. Qed.

(** A loan [l] lies below a loan [l0]. *)
Lemma und_loan d v u : und v -> dp_applies d v (VShrLoan l u) -> crosses d v.
Proof.
  intros Hu Hd; remember (VShrLoan l u) as x eqn:Ex; revert Hu.
  induction Hd as [v | v0 v1 v dp Hd IH | v0 v1 v dp Hd IH | v0 v t dp Hd IH | v0 v t dp Hd IH | v0 v l' dp Hd IH | t bc q l' v0 v dp He Hd IH];
    intro Hu; subst; cbn in Hu.
  - destruct (Nat.eqb_spec l l0); [contradiction | tauto].
  - exact (crosses_lift _ _ _ _ (IH eq_refl (proj1 Hu)) (DPPair0 _ _ _ _ (DPNil _))).
  - exact (crosses_lift _ _ _ _ (IH eq_refl (proj2 Hu)) (DPPair1 _ _ _ _ (DPNil _))).
  - exact (crosses_lift _ _ _ _ (IH eq_refl Hu) (DPLeft _ _ _ _ (DPNil _))).
  - exact (crosses_lift _ _ _ _ (IH eq_refl Hu) (DPRight _ _ _ _ (DPNil _))).
  - destruct (Nat.eqb_spec l' l0) as [-> | Hne]; [exists [], dp, v0; split; [reflexivity | constructor] |].
    exact (crosses_lift _ _ _ _ (IH eq_refl (proj2 Hu)) (DPUnloan _ _ _ _ (DPNil _))).
  - exact (crosses_lift _ _ _ _ (IH eq_refl (und_vp _ _ _ _ Hu He)) (DPUnbor _ _ _ _ _ _ _ He (DPNil _))).
Qed.

Lemma crosses_down s d v v' : crosses (s :: d) v -> dp_applies [s] v v' -> (forall y, v <> VShrLoan l0 y) -> crosses d v'.
Proof.
  intros (d1 & d2 & y & E & Hy) Hs Hn; destruct d1 as [| s1 d1]; cbn in E; injection E as E1 E2; subst.
  - inversion Hy; subst; exfalso; exact (Hn _ eq_refl).
  - exists d1, d2, y; split; [reflexivity |]; destruct (dp_applies_split [_] d1 _ _ Hy) as (z & Hz & Hz').
    rewrite (dp_applies_det _ _ _ _ Hz Hs) in Hz'; exact Hz'.
Qed.

Lemma und_set d v x w : und v -> dp_applies d v x -> (und w \/ crosses d v) -> und (val_set d v w).
Proof.
  intros Hu Hd; revert Hu; induction Hd as [v | v0 v1 v dp Hd IH | v0 v1 v dp Hd IH | v0 v t dp Hd IH | v0 v t dp Hd IH | v0 v l' dp Hd IH | t bc q l' v0 v dp He Hd IH];
    intros Hu Hw; unfold val_set in *; cbn in Hu |- *.
  - destruct Hw as [Hw | (d1 & d2 & y & E & _)]; [exact Hw | destruct d1; discriminate E].
  - split; [| tauto]; apply IH; [tauto |]; destruct Hw as [Hw | Hw]; [left; exact Hw | right; exact (crosses_down _ _ _ _ Hw (DPPair0 _ _ _ _ (DPNil _)) ltac:(intros y E; discriminate E))].
  - split; [tauto |]; apply IH; [tauto |]; destruct Hw as [Hw | Hw]; [left; exact Hw | right; exact (crosses_down _ _ _ _ Hw (DPPair1 _ _ _ _ (DPNil _)) ltac:(intros y E; discriminate E))].
  - apply IH; [tauto |]; destruct Hw as [Hw | Hw]; [left; exact Hw | right; exact (crosses_down _ _ _ _ Hw (DPLeft _ _ _ _ (DPNil _)) ltac:(intros y E; discriminate E))].
  - apply IH; [tauto |]; destruct Hw as [Hw | Hw]; [left; exact Hw | right; exact (crosses_down _ _ _ _ Hw (DPRight _ _ _ _ (DPNil _)) ltac:(intros y E; discriminate E))].
  - destruct (Nat.eqb_spec l' l0) as [-> | Hne]; [exact I |]; split; [tauto |]; apply IH; [tauto |].
    destruct Hw as [Hw | Hw]; [left; exact Hw | right; refine (crosses_down _ _ _ _ Hw (DPUnloan _ _ _ _ (DPNil _)) _); intros y E; injection E as E _; exact (Hne E)].
  - assert (Hc : und v0) by exact (und_vp _ _ _ _ Hu He).
    assert (Hw' : und (val_map dp (fun _ => w) v0)).
    { apply IH; [exact Hc |]; destruct Hw as [Hw | Hw]; [left; exact Hw | right; refine (crosses_down _ _ _ _ Hw (DPUnbor _ _ _ _ _ _ _ He (DPNil _)) _); intros y E; discriminate E]. }
    inversion He; subst; cbn in Hu |- *; rewrite ?vp_eqb_refl; cbn; tauto.
Qed.

Lemma er_same : forall v d x, und v -> ~ In PiUnloan d -> dp_applies d (er v) x ->
  exists x', dp_applies d v x' /\ x = er x' /\ forall w, er (val_set d v w) = val_set d (er v) (er w).
Proof.
  apply (val_ind_mut (fun v => forall d x, und v -> ~ In PiUnloan d -> dp_applies d (er v) x ->
                        exists x', dp_applies d v x' /\ x = er x' /\ forall w, er (val_set d v w) = val_set d (er v) (er w))
                     (fun b => forall l' c, b = BMut l' c -> forall d x, und c -> ~ In PiUnloan d -> dp_applies d (er c) x ->
                        exists x', dp_applies d c x' /\ x = er x' /\ forall w, er (val_set d c w) = val_set d (er c) (er w))
                     (fun bc => forall q l' c, vp_applies q bc (BMut l' c) -> forall d x, und c -> ~ In PiUnloan d -> dp_applies d (er c) x ->
                        exists x', dp_applies d c x' /\ x = er x' /\ forall w, er (val_set d c w) = val_set d (er c) (er w))).
  all: try (intros t d x _ _ Hd; inversion Hd; subst; eexists; split; [constructor | split; reflexivity]).
  - intros d x _ _ Hd; inversion Hd; subst; eexists; split; [constructor | split; reflexivity].
  - intros a IHa b IHb d x Hu Hn Hd; inversion Hd as [y | ? ? ? d0 Hd0 | ? ? ? d0 Hd0 | | | |]; subst; [eexists; split; [constructor | split; reflexivity] | |].
    + destruct (IHa _ _ (proj1 Hu) (fun H => Hn (or_intror H)) Hd0) as (x' & H1 & -> & H3); exists x'; split; [constructor; exact H1 | split; [reflexivity |]].
      intro w; unfold val_set in *; cbn; rewrite <- H3; reflexivity.
    + destruct (IHb _ _ (proj2 Hu) (fun H => Hn (or_intror H)) Hd0) as (x' & H1 & -> & H3); exists x'; split; [constructor; exact H1 | split; [reflexivity |]].
      intro w; unfold val_set in *; cbn; rewrite <- H3; reflexivity.
  - intros a IHa t d x Hu Hn Hd; inversion Hd as [y | | | ? ? ? d0 Hd0 | | |]; subst; [eexists; split; [constructor | split; reflexivity] |].
    destruct (IHa _ _ Hu (fun H => Hn (or_intror H)) Hd0) as (x' & H1 & -> & H3); exists x'; split; [constructor; exact H1 | split; [reflexivity |]].
    intro w; unfold val_set in *; cbn; rewrite <- H3; reflexivity.
  - intros t a IHa d x Hu Hn Hd; inversion Hd as [y | | | | ? ? ? d0 Hd0 | |]; subst; [eexists; split; [constructor | split; reflexivity] |].
    destruct (IHa _ _ Hu (fun H => Hn (or_intror H)) Hd0) as (x' & H1 & -> & H3); exists x'; split; [constructor; exact H1 | split; [reflexivity |]].
    intro w; unfold val_set in *; cbn; rewrite <- H3; reflexivity.
  - intros l' t d x _ _ Hd; inversion Hd; subst; eexists; split; [constructor | split; reflexivity].
  - intros l' a IHa d x Hu Hn Hd; cbn in Hu, Hd; destruct (Nat.eqb_spec l' l0) as [-> | Hne0].
    + destruct (Nat.eqb_spec l0 l) as [E | _]; [exfalso; exact (Hll (eq_sym E)) |].
      inversion Hd as [| | | | | ? ? ? d0 Hd0 |]; subst; [| exfalso; apply Hn; left; reflexivity].
      exists (VShrLoan l0 a); split; [constructor | split; [cbn; destruct (Nat.eqb_spec l0 l) as [E | _]; [exfalso; exact (Hll (eq_sym E)) | reflexivity] | intro w; reflexivity]].
    + destruct Hu as [Hl' _]; destruct (Nat.eqb_spec l' l) as [E | _]; [contradiction |].
      inversion Hd as [| | | | | ? ? ? d0 Hd0 |]; subst; [| exfalso; apply Hn; left; reflexivity].
      exists (VShrLoan l' a); split; [constructor | split; [cbn; destruct (Nat.eqb_spec l' l); [contradiction | reflexivity] | intro w; reflexivity]].
  - intros t bc IH d x Hu Hn Hd; rewrite er_borrow in Hd; inversion Hd as [y | | | | | | t0 bc0 q l' c' x0 d0 Hv Hd0]; subst.
    + eexists; split; [constructor | split; [rewrite er_borrow; reflexivity | reflexivity]].
    + destruct (er_vp_inv l _ _ _ Hv) as (b & Hv' & Eb); destruct (ee_mut l _ _ _ (eq_sym Eb)) as (c & -> & ->).
      destruct (IH _ _ _ Hv' _ _ (und_vp _ _ _ _ Hu Hv') (fun H => Hn (or_intror H)) Hd0) as (x' & H1 & -> & H3); exists x'; split; [econstructor; eassumption | split; [reflexivity |]].
      intro w; unfold val_set in *; rewrite !er_borrow; cbn [val_map]; rewrite er_borrow; f_equal; exact (ec_map l _ _ _ _ _ _ Hv' (H3 w)).
  - intros l' c IH l2 c2 E; injection E as <- <-; exact IH.
  - intros l' t l2 c E; discriminate E.
  - intros k l2 c E; discriminate E.
  - intros q b IH q' l2 c Hv; inversion Hv; subst; exact (IH _ _ eq_refl).
  - intros b0 IH0 b1 IH1 q l2 c Hv; inversion Hv; subst; [exact (IH0 _ _ eq_refl) | exact (IH1 _ _ eq_refl)].
Qed.

Lemma er_ibl l' x : is_borrow_loan l' x -> (forall u, x <> VShrLoan l u) -> is_borrow_loan l' (er x).
Proof.
  intros H Hx; inversion H as [? ? Hm | ? ? Hs | ? t | ? u]; subst.
  - inversion Hm as [? t bc q c Hv]; subst; rewrite er_borrow; apply IsMutEntry; econstructor; exact (er_vp l _ _ _ Hv).
  - inversion Hs as [? t bc q u Hv]; subst; rewrite er_borrow; apply IsShrEntry; econstructor; exact (er_vp l _ _ _ Hv).
  - apply IsMutLoan.
  - cbn; destruct (Nat.eqb_spec l' l) as [-> | _]; [exfalso; exact (Hx _ eq_refl) | apply IsShrLoan].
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
  split; intro H; inversion H as [? ? [va d] v Hf Hs]; subst; inversion Hs as [? t bc q u Hv]; subst.
  - destruct (ers_fp_inv _ _ _ _ Hf) as (d' & x' & Hx & E & Hnl & _); destruct x'; try discriminate E.
    + cbn in E; destruct (Nat.eqb_spec l0 l) as [-> | _]; [exfalso; exact (Hnl _ eq_refl) | discriminate E].
    + rewrite er_borrow in E; injection E as -> ->; destruct (er_vp_inv l _ _ _ Hv) as ([l2 c | l2 u2 | k] & Hv' & Eb); try discriminate Eb.
      injection Eb as <- <-; exact (SCSB _ _ _ _ Hx (HasShrEntry _ _ _ _ _ Hv')).
  - destruct (ers_fp _ _ _ _ Hf) as (d0 & H0); rewrite er_borrow in H0.
    exact (SCSB _ _ _ _ H0 (HasShrEntry _ _ _ _ _ (er_vp l _ _ _ Hv))).
Qed.

Lemma ers_shr_loan_inv l' o : state_contains_shr_loan l' (ers o) -> state_contains_shr_loan l' o.
Proof.
  intro H; inversion H as [? ? [va d] v Hf Hs]; subst; inversion Hs as [? u]; subst.
  destruct (ers_fp_inv _ _ _ _ Hf) as (d' & x' & Hx & E & Hnl & _); destruct x'; try discriminate E.
  cbn in E; destruct (Nat.eqb_spec l0 l) as [-> | _]; [exfalso; exact (Hnl _ eq_refl) | injection E as <- _].
  exact (SCSL _ _ _ _ Hx (IsShrLoan_ _ _)).
Qed.

Lemma ers_id o : ~ In (ELoan TShr l) (state_eps o) -> ers o = o.
Proof.
  intro H; assert (Hw : forall w, In w (state_vals o) -> er l w = w).
  { intros w Hw; apply er_id; intro Hi; apply H; apply in_flat_map; exists w; split; assumption. }
  destruct o as [fr an ab]; unfold state_vals in Hw; cbn [frames anons abs] in Hw; unfold ers; cbn [frames anons abs].
  f_equal; rewrite <- map_id; apply map_ext_in; intros x Hx.
  - destruct x as [x0 x1 x2]; unfold erf; cbn [locv inv retv].
    rewrite !Hw; [reflexivity | ..]; apply in_or_app; left; apply in_flat_map; exists {| locv := x0; inv := x1; retv := x2 |}; simpl; tauto.
  - apply Hw; apply in_or_app; right; apply in_or_app; left; exact Hx.
  - rewrite <- map_id; apply map_ext_in; intros w Hw'; apply Hw; apply in_or_app; right; apply in_or_app; right.
    apply in_concat; exists x; split; assumption.
Qed.

Lemma ers_unique va d o w : fp_applies (va, d) o (VShrLoan l w) -> cnt (ELoan TShr l) (state_eps o) = 1 -> ers o = state_write (va, d) o w.
Proof.
  intros Hf Hc; pose proof Hf as (r & Hg & Hd); cbn [fst snd] in Hg, Hd.
  assert (Hu : state_updates (va, d) o w (state_write (va, d) o w))
    by (apply state_updates_write; split; [exists (VShrLoan l w); split; [exact Hf | reflexivity] | reflexivity]).
  pose proof (proj1 (perm_cnt _ _) (state_updates_eps_at _ _ _ _ _ Hu Hf) (ELoan TShr l)) as C; cbn [val_eps] in C.
  rewrite cnt_app, cnt_cons, cnt_same, cnt_app in C.
  rewrite <- (ers_id (state_write (va, d) o w)) by (intro Hi; apply (count_occ_In ep_eq_dec) in Hi; unfold cnt in *; lia).
  rewrite (ers_write _ _ _ _ _ Hg), (er_set_loan _ _ _ _ Hd), state_set_fun_self; [reflexivity |].
  rewrite ers_get, Hg; reflexivity.
Qed.

End States.

(** * [under] along reorganisations *)

Section UnderSteps.

Variables (l l0 : loc).
Hypothesis Hll : l <> l0.

Local Notation und := (und l l0).
Local Notation crosses := (crosses l0).

Lemma und_bot t : und (bot_of t).
Proof. induction t; cbn; tauto. Qed.

Lemma und_sym t : und (sym_of t).
Proof. induction t; cbn; tauto. Qed.

Lemma und_kill t bc q b' bc' : und (VBorrow t bc) -> borrow_updates q bc b' bc' -> (forall lx c, b' = BMut lx c -> und c) -> und (VBorrow t bc').
Proof.
  intros Hu Hb Hn; inversion Hb; subst; cbn in Hu |- *; destruct b' as [lx c | lx u | k];
    try (pose proof (Hn _ _ eq_refl)); tauto.
Qed.

Lemma und_sub_or d v x : und v -> dp_applies d v x -> und x \/ crosses d v.
Proof.
  intros Hu Hd; revert Hu; induction Hd as [v | v0 v1 v dp Hd IH | v0 v1 v dp Hd IH | v0 v t dp Hd IH | v0 v t dp Hd IH | v0 v l' dp Hd IH | t bc q l' v0 v dp He Hd IH];
    intros Hu; cbn in Hu.
  - left; exact Hu.
  - destruct (IH (proj1 Hu)) as [H | H]; [left; exact H | right; exact (crosses_lift _ _ _ _ _ H (DPPair0 _ _ _ _ (DPNil _)))].
  - destruct (IH (proj2 Hu)) as [H | H]; [left; exact H | right; exact (crosses_lift _ _ _ _ _ H (DPPair1 _ _ _ _ (DPNil _)))].
  - destruct (IH Hu) as [H | H]; [left; exact H | right; exact (crosses_lift _ _ _ _ _ H (DPLeft _ _ _ _ (DPNil _)))].
  - destruct (IH Hu) as [H | H]; [left; exact H | right; exact (crosses_lift _ _ _ _ _ H (DPRight _ _ _ _ (DPNil _)))].
  - destruct (Nat.eqb_spec l' l0) as [-> | Hne]; [right; exists [], dp, v0; split; [reflexivity | constructor] |].
    destruct (IH (proj2 Hu)) as [H | H]; [left; exact H | right; exact (crosses_lift _ _ _ _ _ H (DPUnloan _ _ _ _ (DPNil _)))].
  - destruct (IH (und_vp _ _ _ _ _ _ Hu He)) as [H | H]; [left; exact H | right; exact (crosses_lift _ _ _ _ _ H (DPUnbor _ _ _ _ _ _ _ He (DPNil _)))].
Qed.

Lemma end_elem_und e e' : end_elem e e' -> und e'.
Proof. destruct 1 as [t b b' Hb0]; destruct Hb0; cbn; [apply und_sym | exact I]. Qed.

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

Lemma kill_und fea o b' o' : state_updates_entry fea o b' o' -> sall und o -> ~ fp_inside_borrowed_val (fea_path fea) ->
  (forall lx c, b' = BMut lx c -> False) -> sall und o'.
Proof.
  intros Hu Ho Hn Hb'; destruct (state_updates_entry_inv _ _ _ _ Hu) as (t & bc & bc' & (r & Hg & Hd) & Hb & Hup).
  destruct fea as [va [d q]]; unfold fea_path in *; cbn [fst snd] in *.
  apply (state_updates_und _ _ _ _ _ Hup Ho); left.
  apply (und_kill t bc q b' bc'); [| exact Hb | intros lx c E; exfalso; exact (Hb' _ _ E)].
  exact (und_sub _ _ _ _ _ (sall_get _ _ _ _ Ho Hg) Hd (nocross _ _ _ (fun H => Hn (or_introl H)))).
Qed.

Lemma env_reorg_und o o' : env_reorg o o' -> sall und o -> state_contains_shr_bor l0 o -> sall und o'.
Proof.
  intros H Ho Hb; destruct H as [l' w [va d] o o' Hnb Hg | o o' fea l' u Hnbv Hna Hbf Hl Hu
                                | o o1 o2 fea owner l' w t' Hnbv Hna Hbf Hnl Hu Hg | o o' [va d] t bc Hf Had Hu
                                | a res hd tl an fr He].
  - assert (Hne : l' <> l0) by (intros ->; exact (Hnb Hb)).
    remember (VShrLoan l' w) as x eqn:Ex.
    destruct Hg as [fp x o w0 o' _ Hf Hup | w0 e FR an ahd ahd' atl abtl _]; [subst x | exact (sall_drop_elem _ _ _ _ _ _ _ _ Ho)].
    apply (state_updates_und _ _ _ _ _ Hup Ho); destruct Hf as (r & Hg & Hd); cbn [fst snd] in *.
    destruct (und_sub_or _ _ _ (sall_get _ _ _ _ Ho Hg) (dp_applies_app _ _ _ _ _ Hd (DPUnloan _ _ _ _ (DPNil _)))) as [Hc | Hc]; [left; exact Hc |].
    right; intros r' Hg'; rewrite Hg in Hg'; injection Hg' as <-; exact (crosses_snoc _ _ _ _ Hc Hd Hne).
  - exact (kill_und _ _ _ _ Hu Ho Hnbv ltac:(intros lx c E; discriminate E)).
  - pose proof (kill_und _ _ _ _ Hu Ho Hnbv ltac:(intros lx c E; discriminate E)) as Ho1.
    destruct (fea_applies_inv _ _ _ Hbf) as (t & bc & (r & Hgr & Hdr) & Hv).
    destruct Hg as [[vo dw] x o1x w0 o2x _ _ Hup | w0 e FR an ahd ahd' atl abtl _]; [| exact (sall_drop_elem _ _ _ _ _ _ _ _ Ho1)].
    apply (state_updates_und _ _ _ _ _ Hup Ho1); left.
    apply (und_sub _ _ (snd (fea_path fea) ++ [PiUnbor (fea_vp fea)]) r); [exact (sall_get _ _ _ _ Ho Hgr) | exact (dp_applies_app _ _ _ _ _ Hdr (DPUnbor _ _ _ _ _ _ _ Hv (DPNil _))) |].
    apply nocross; intro Hi; apply in_app_or in Hi as [Hi | [E | []]]; [exact (Hnbv (or_introl Hi)) | discriminate E].
  - exact (state_updates_und _ _ _ _ _ Hu Ho (or_introl (und_bot _))).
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
