(*! Collapsing the label [a] of the entries of one mode onto [b] ([cv],
    [cs]): loans keep their labels.  Paths, writes, [give_back] and the
    reorganisation steps commute with it, up to label premises that each
    step states. *)

From Stdlib Require Import List Arith Lia Relations.Relation_Operators.
Require Import Mechanization.semantics.views.combined.PlusSemantics.
Require Import Mechanization.semantics.common.data.Base Mechanization.proofs.common.lib Mechanization.proofs.common.operations.CommonOperations.
Require Import Mechanization.proofs.views.combined.PlusSemantics.
Require Import Mechanization.proofs.views.symbolic.operations.ValueOperations.
Require Import Mechanization.proofs.views.spec.StateWF.
Require Import Mechanization.proofs.views.invariants.Endpoints.
Import ListNotations.

Definition cl (a b l : loc) : loc := if Nat.eqb l a then b else l.

Section Collapse.

Variables (k : tyref_mode) (a b : loc).

Definition clk (k' : tyref_mode) (l : loc) : loc :=
  match k, k' with TMut, TMut | TShr, TShr => cl a b l | _, _ => l end.

Definition ce (f : val -> val) (e : borrow_entry) : borrow_entry :=
  match e with
  | BMut l c => BMut (clk TMut l) (f c)
  | BShared l t => BShared (clk TShr l) t
  | BDead m => BDead m
  end.

Fixpoint cv (v : val) : val :=
  match v with
  | VPair x y => VPair (cv x) (cv y)
  | VLeft x t => VLeft (cv x) t
  | VRight t x => VRight t (cv x)
  | VShrLoan l x => VShrLoan l (cv x)
  | VBorrow t bc =>
      VBorrow t match bc with
                | SingleBorrow q e => SingleBorrow q (ce cv e)
                | DoubleBorrow e0 e1 => DoubleBorrow (ce cv e0) (ce cv e1)
                end
  | _ => v
  end.

Definition cc (bc : borrow_content) : borrow_content :=
  match bc with
  | SingleBorrow q e => SingleBorrow q (ce cv e)
  | DoubleBorrow e0 e1 => DoubleBorrow (ce cv e0) (ce cv e1)
  end.

Definition cfr (f : frame) : frame := {| locv := cv (locv f); inv := cv (inv f); retv := cv (retv f) |}.

Definition cs (o : state) : state :=
  {| frames := map cfr (frames o); anons := map cv (anons o); abs := map (map cv) (abs o) |}.

Lemma ce_mode e : entry_mode (ce cv e) = entry_mode e.
Proof. destruct e; reflexivity. Qed.

Lemma cc_view bc : view_of (cc bc) = view_of bc.
Proof. destruct bc; simpl; rewrite ?ce_mode; reflexivity. Qed.

Lemma cc_dead bc : all_dead (cc bc) = all_dead bc.
Proof. destruct bc as [q [] | [] []]; reflexivity. Qed.

Lemma cv_ty v : ty_of (cv v) = ty_of v.
Proof.
  induction v; simpl; try congruence.
  match goal with |- context [match ?bc with SingleBorrow _ _ => _ | DoubleBorrow _ _ => _ end] => destruct bc end; simpl; rewrite ?ce_mode; reflexivity.
Qed.

Lemma cv_bot t : cv (bot_of t) = bot_of t.
Proof. induction t; simpl; congruence. Qed.

Lemma cv_sym t : cv (sym_of t) = sym_of t.
Proof. induction t; simpl; congruence. Qed.

Lemma cv_vp q bc e : vp_applies q bc e -> vp_applies q (cc bc) (ce cv e).
Proof. destruct 1; constructor. Qed.

Lemma cv_vp_inv q bc e' : vp_applies q (cc bc) e' -> exists e, vp_applies q bc e /\ e' = ce cv e.
Proof. destruct bc; simpl; inversion 1; subst; eexists; split; constructor || reflexivity. Qed.

Lemma cv_dp d v x : dp_applies d v x -> dp_applies d (cv v) (cv x).
Proof.
  induction 1 as [v | v0 v1 v dp _ IH | v0 v1 v dp _ IH | v0 v t dp _ IH | v0 v t dp _ IH | v0 v l dp _ IH | t bc q l v0 v dp He _ IH];
    simpl; try (constructor; exact IH).
  apply (DPUnbor _ _ _ (clk TMut l) (cv v0)); [exact (cv_vp _ _ _ He) | exact IH].
Qed.

Lemma cv_dp_inv d : forall v sv, dp_applies d (cv v) sv -> exists x, dp_applies d v x /\ sv = cv x.
Proof.
  induction d as [| seg d IH]; intros v sv H.
  - inversion H; subst; exists v; split; [constructor | reflexivity].
  - destruct v as [| x0 y0 | x0 t0 | t0 x0 | t0 | l0 t0 | l0 x0 | t0 bc | t0 | t0]; simpl in H; inversion H; subst;
      try (destruct (IH _ _ ltac:(eassumption)) as (x & Hx & ->); exists x; split; [constructor; exact Hx | reflexivity]).
    match goal with He : vp_applies _ _ _ |- _ => destruct (cv_vp_inv _ bc _ He) as ([l2 c2 | l2 u2 | m2] & Hv & E) end; try discriminate E.
    injection E as -> ->.
    destruct (IH _ _ ltac:(eassumption)) as (x & Hx & ->); exists x; split; [eapply DPUnbor; eassumption | reflexivity].
Qed.

Lemma cv_bu q bc e bc' : borrow_updates q bc e bc' -> borrow_updates q (cc bc) (ce cv e) (cc bc').
Proof. destruct 1; constructor. Qed.

Lemma cv_vu d v w v' : val_updates d v w v' -> val_updates d (cv v) (cv w) (cv v').
Proof.
  induction 1 as [v w Ht | v w v' t pi _ IH | v w v' t pi _ IH | v0 v1 w v0' pi _ IH | v0 v1 w v1' pi _ IH
                 | v w v' l pi _ IH | t bc bc_new q pi l v_old w v_new He _ IH Hb]; simpl; try (constructor; exact IH).
  - constructor; rewrite !cv_ty; exact Ht.
  - eapply (VUnbor _ _ _ q _ (clk TMut l) (cv v_old) _ (cv v_new)); [exact (cv_vp _ _ _ He) | exact IH | exact (cv_bu _ _ _ _ Hb)].
Qed.

Lemma cs_get_abs (L : list region_abs) r i :
  match nth_error (map (map cv) L) r with Some A => nth_error A i | None => None end =
  option_map cv (match nth_error L r with Some A => nth_error A i | None => None end).
Proof. revert r; induction L as [| A L IH]; intros [| r]; simpl; [reflexivity | reflexivity | apply nth_error_map | apply IH]. Qed.

Lemma cs_get va o : state_get_va va (cs o) = option_map cv (state_get_va va o).
Proof.
  destruct va as [n x | n | r i]; simpl.
  - rewrite nth_error_map; destruct (nth_error (frames o) n); [destruct x |]; reflexivity.
  - apply nth_error_map.
  - unfold get_abs; simpl; apply cs_get_abs.
Qed.

Lemma cs_fp p o x : fp_applies p o x -> fp_applies p (cs o) (cv x).
Proof. intros (y & Hg & Hd); exists (cv y); split; [rewrite cs_get, Hg; reflexivity | exact (cv_dp _ _ _ Hd)]. Qed.

Lemma cs_fp_inv p o x' : fp_applies p (cs o) x' -> exists x, fp_applies p o x /\ x' = cv x.
Proof.
  intros (y & Hg & Hd); rewrite cs_get in Hg; destruct (state_get_va (fst p) o) as [y0 |] eqn:E; [| discriminate].
  injection Hg as <-; destruct (cv_dp_inv _ _ _ Hd) as (x & Hx & ->); exists x; split; [exists y0; split; assumption | reflexivity].
Qed.

Lemma cs_set va w o : state_set_fun va (cv w) (cs o) = cs (state_set_fun va w o).
Proof.
  destruct o as [fr an ab]; destruct va as [n x | n | r i]; unfold cs; simpl.
  - rewrite nth_error_map; destruct (nth_error fr n) as [f |] eqn:E; simpl; [| reflexivity].
    f_equal; rewrite <- list_set_map; f_equal; destruct x; reflexivity.
  - rewrite list_set_map; reflexivity.
  - rewrite nth_error_map; change (@nth_error (list val) ab r) with (@nth_error region_abs ab r).
    destruct (nth_error ab r) as [A |]; simpl; [| reflexivity].
    rewrite list_set_map, <- (list_set_map (map cv) r (list_set i w A)); reflexivity.
Qed.

Lemma cs_updates p o w o' : state_updates p o w o' -> state_updates p (cs o) (cv w) (cs o').
Proof.
  intros (y & y' & Hg & Hv & Hs); rewrite (state_set_va_fun _ _ _ _ Hs).
  exists (cv y), (cv y'); split; [rewrite cs_get, Hg; reflexivity | split; [exact (cv_vu _ _ _ _ Hv) |]].
  rewrite <- cs_set; apply state_set_fun_va; rewrite cs_get, Hg; discriminate.
Qed.

Lemma cs_fea fea o e : fea_applies fea o e -> fea_applies fea (cs o) (ce cv e).
Proof.
  intros (y & Hg & t & bc & Hd & Hv); exists (cv y); split; [rewrite cs_get, Hg; reflexivity |].
  exists t, (cc bc); split; [exact (cv_dp _ _ _ Hd) | exact (cv_vp _ _ _ Hv)].
Qed.

Lemma cs_updates_entry fea o e o' : state_updates_entry fea o e o' -> state_updates_entry fea (cs o) (ce cv e) (cs o').
Proof.
  intros (y & y' & Hg & (t & bc & bc' & Hd & Hb & Hv) & Hs); rewrite (state_set_va_fun _ _ _ _ Hs).
  exists (cv y), (cv y'); split; [rewrite cs_get, Hg; reflexivity | split].
  - exists t, (cc bc), (cc bc'); split; [exact (cv_dp _ _ _ Hd) | split; [exact (cv_bu _ _ _ _ Hb) | exact (cv_vu _ _ _ _ Hv)]].
  - rewrite <- cs_set; apply state_set_fun_va; rewrite cs_get, Hg; discriminate.
Qed.

Lemma cv_ibl l x : is_borrow_loan l (cv x) -> exists l', is_borrow_loan l' x.
Proof.
  intro H; destruct x as [| x0 y0 | x0 t0 | t0 x0 | t0 | l0 t0 | l0 x0 | t0 bc | t0 | t0]; simpl in H;
    inversion H as [? ? Hm | ? ? Hs | ? ? | ? ?]; subst;
    try (eexists; first [apply IsMutLoan | apply IsShrLoan]; fail); try (inversion Hm; fail); try (inversion Hs; fail).
  - inversion Hm as [? ? ? q c Hv]; subst; destruct (cv_vp_inv _ bc _ Hv) as ([l2 c2 | l2 u2 | m2] & Hv' & E); try discriminate E.
    exists l2; apply IsMutEntry; econstructor; exact Hv'.
  - inversion Hs as [? ? ? q u Hv]; subst; destruct (cv_vp_inv _ bc _ Hv) as ([l2 c2 | l2 u2 | m2] & Hv' & E); try discriminate E.
    exists l2; apply IsShrEntry; econstructor; exact Hv'.
Qed.

Lemma cv_no_locs v : val_has_no_locs v -> val_has_no_locs (cv v).
Proof.
  intros Hn l Hc; inversion Hc as [? d ? sv Hd Hb]; subst.
  destruct (cv_dp_inv _ _ _ Hd) as (x & Hx & ->); destruct (cv_ibl _ _ Hb) as (l' & Hb').
  exact (Hn l' (VCL _ _ _ _ Hx Hb')).
Qed.

Lemma cv_no_loans v : no_loans v -> no_loans (cv v).
Proof.
  intros [Hm Hs]; split.
  - intros (d & l & t & Hd); destruct (cv_dp_inv _ _ _ Hd) as (x & Hx & E).
    destruct x as [| | | | | l0 t0 | | | |]; try discriminate E; apply Hm; exists d, l0, t0; exact Hx.
  - intros (d & l & u & Hd); destruct (cv_dp_inv _ _ _ Hd) as (x & Hx & E).
    destruct x as [| | | | | | l0 x0 | | |]; try discriminate E; apply Hs; exists d, l0, x0; exact Hx.
Qed.

Lemma cs_give_back fp x o w o' : give_back fp x o w o' -> give_back fp (cv x) (cs o) (cv w) (cs o').
Proof.
  destruct 1 as [fp x o w o' Hn Hx Hu | w e FR an ahd ahd' atl abtl Hnl].
  - apply GiveBackInPlace; [exact Hn | exact (cs_fp _ _ _ Hx) | exact (cs_updates _ _ _ _ Hu)].
  - unfold cs; simpl; rewrite !map_app; simpl; rewrite !map_app; simpl.
    rewrite <- (length_map (map cv) ahd), <- (length_map cv ahd').
    exact (GiveBackAbs (cv w) (cv e) _ _ _ _ _ _ (cv_no_locs _ Hnl)).
Qed.

Lemma cs_shr_loan l o : state_contains_shr_loan l o -> state_contains_shr_loan l (cs o).
Proof. intro H; inversion H as [? ? fp v Hf Hs]; subst; inversion Hs; subst; exact (SCSL _ _ _ _ (cs_fp _ _ _ Hf) (IsShrLoan_ _ _)). Qed.

Lemma cs_shr_bor_inv l o : state_contains_shr_bor l (cs o) -> exists l', state_contains_shr_bor l' o /\ clk TShr l' = l.
Proof.
  intro H; inversion H as [? ? fp v Hf Hs]; subst; inversion Hs as [? t bc q u Hv]; subst.
  destruct (cs_fp_inv _ _ _ Hf) as (x & Hx & E); destruct x; try discriminate E; injection E as -> ->.
  destruct (cv_vp_inv _ _ _ Hv) as ([l' c | l' u' | m] & Hv' & E); try discriminate E; injection E as E1 E2; subst.
  exists l'; split; [exact (SCSB _ _ _ _ Hx (HasShrEntry _ _ _ _ _ Hv')) | reflexivity].
Qed.

Lemma cv_end_elem e e' : end_elem e e' -> end_elem (cv e) (cv e').
Proof.
  destruct 1 as [t x x' Hx]; simpl; constructor; destruct Hx as [l v Hn | l t0]; simpl.
  - rewrite cv_sym, <- (cv_ty v); constructor; exact (cv_no_locs _ Hn).
  - constructor.
Qed.

Lemma cs_end_abs a0 r : end_abstraction a0 r -> end_abstraction (map cv a0) (map cv r).
Proof. induction 1; constructor; [exact (cv_end_elem _ _ H) | exact IHForall2]. Qed.

Definition cep (e : endpoint) : endpoint :=
  match e with EEntry k' l => EEntry k' (clk k' l) | _ => e end.

Lemma val_eps_cv v : val_eps (cv v) = map cep (val_eps v).
Proof.
  revert v; apply (val_ind_mut (fun v => val_eps (cv v) = map cep (val_eps v))
                     (fun e => entry_eps val_eps (ce cv e) = map cep (entry_eps val_eps e))
                     (fun bc => content_eps (cc bc) = map cep (content_eps bc))); simpl; intros; rewrite ?map_app; try congruence.
  destruct b0; exact H.
Qed.

Lemma clk_id k' l : EEntry k' l <> EEntry k a -> clk k' l = l.
Proof.
  intro H; unfold clk, cl; destruct k, k'; try reflexivity;
    destruct (Nat.eqb_spec l a) as [-> | _]; [congruence | reflexivity | congruence | reflexivity].
Qed.

Lemma cv_id v : ~ In (EEntry k a) (val_eps v) -> cv v = v.
Proof.
  revert v; apply (val_ind_mut (fun v => ~ In (EEntry k a) (val_eps v) -> cv v = v)
                     (fun e => ~ In (EEntry k a) (entry_eps val_eps e) -> ce cv e = e)
                     (fun bc => ~ In (EEntry k a) (content_eps bc) -> cc bc = bc)); simpl; intros; rewrite ?in_app_iff in *.
  all: try reflexivity.
  all: try (rewrite H; [reflexivity | tauto]).
  all: try (rewrite H, H0; [reflexivity | tauto | tauto]).
  - destruct b0; exact (f_equal _ (H H0)).
  - rewrite clk_id, H; [reflexivity | tauto | tauto].
  - rewrite clk_id; [reflexivity | tauto].
Qed.

Lemma cs_vals o : state_vals (cs o) = map cv (state_vals o).
Proof.
  destruct o as [fr an ab]; unfold cs, state_vals; simpl; rewrite !map_app; f_equal; [| f_equal].
  - induction fr as [| f fr IH]; simpl; [reflexivity | rewrite IH; reflexivity].
  - induction ab as [| A ab IH]; simpl; [reflexivity | rewrite map_app, IH; reflexivity].
Qed.

Lemma cs_eps o : state_eps (cs o) = map cep (state_eps o).
Proof.
  unfold state_eps; rewrite cs_vals; induction (state_vals o) as [| w ws IH]; simpl; [reflexivity |].
  rewrite map_app, val_eps_cv, IH; reflexivity.
Qed.

Lemma cs_id o : ~ In (EEntry k a) (state_eps o) -> cs o = o.
Proof.
  intro H; assert (Hw : forall w, In w (state_vals o) -> cv w = w).
  { intros w Hw; apply cv_id; intro Hi; apply H; apply in_flat_map; exists w; split; assumption. }
  destruct o as [fr an ab]; unfold state_vals in Hw; cbn [frames anons abs] in Hw; unfold cs; cbn [frames anons abs].
  f_equal; rewrite <- map_id; apply map_ext_in; intros x Hx.
  - destruct x as [x0 x1 x2]; unfold cfr; cbn [locv inv retv].
    rewrite !Hw; [reflexivity | ..]; apply in_or_app; left; apply in_flat_map; exists {| locv := x0; inv := x1; retv := x2 |}; simpl; tauto.
  - apply Hw; apply in_or_app; right; apply in_or_app; left; exact Hx.
  - rewrite <- map_id; apply map_ext_in; intros w Hw'; apply Hw; apply in_or_app; right; apply in_or_app; right.
    apply in_concat; exists x; split; assumption.
Qed.

End Collapse.

Lemma cs_step a b p p' : env_reorg p p' -> ~ In (ELoan TMut a) (state_eps p) -> env_reorg (cs TMut a b p) (cs TMut a b p').
Proof.
  intros Hr Hn; destruct Hr as [l w pi o o' Hnb Hg | o o' fea l u Hnbv Hna Hb Hl Hu
                           | o o1 o2 fea owner l w t' Hnbv Hna Hb Hnl Hu Hg | o o' pi t bc Hf Had Hu
                           | x res hd tl an fr He].
  - apply (ReorgEndShrLoan l (cv TMut a b w) pi); [| exact (cs_give_back TMut a b _ _ _ _ _ Hg)].
    intro Hc; destruct (cs_shr_bor_inv TMut a b _ _ Hc) as (l' & Hc' & E); exact (Hnb ltac:(rewrite <- E; exact Hc')).
  - exact (ReorgEndShrEntry _ _ fea l u Hnbv Hna (cs_fea TMut a b _ _ _ Hb) (cs_shr_loan TMut a b _ _ Hl) (cs_updates_entry TMut a b _ _ _ _ Hu)).
  - assert (El : clk TMut a b TMut l = l).
    { unfold clk, cl; destruct (Nat.eqb_spec l a) as [-> | _]; [| reflexivity].
      exfalso; apply Hn, (state_updates_entry_dead_in _ _ _ _ _ _ Hu Hb).
      apply (at_state_eps _ _ _ _ (give_back_applies _ _ _ _ _ Hg)); exists t'; reflexivity. }
    pose proof (cs_fea TMut a b _ _ _ Hb) as Hb'; cbn [ce] in Hb'; rewrite El in Hb'.
    exact (ReorgEndMutEntry _ _ _ fea owner l (cv TMut a b w) t' Hnbv Hna Hb' (cv_no_loans TMut a b _ Hnl)
             (cs_updates_entry TMut a b _ _ _ _ Hu) (cs_give_back TMut a b _ _ _ _ _ Hg)).
  - apply (ReorgDropDead _ _ pi t (cc TMut a b bc)); [exact (cs_fp TMut a b _ _ _ Hf) | rewrite cc_dead; exact Had |].
    pose proof (cs_updates TMut a b _ _ _ _ Hu) as Hu'; rewrite cv_bot, <- (cc_view TMut a b) in Hu'; exact Hu'.
  - unfold cs; cbn [frames anons abs]; rewrite !map_app; cbn [map].
    exact (ReorgEndAbstraction _ _ _ _ _ _ (cs_end_abs TMut a b _ _ He)).
Qed.
