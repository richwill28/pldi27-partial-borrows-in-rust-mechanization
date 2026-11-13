(*! Collapsing the label [a] of the borrows of one mode onto [b] ([cv],
    [cs]): loans keep their labels.  Paths, writes, [give_back] and the
    reorganisation steps commute with it, up to label premises that each
    step states. *)

From Stdlib Require Import List Arith Lia Relations.Relation_Operators.
Require Import Mechanization.semantics.vanilla.combined.PlusSemantics.
Require Import Mechanization.semantics.vanilla.combined.data.State Mechanization.semantics.vanilla.combined.PlusSemantics.
Require Import Mechanization.semantics.vanilla.symbolic.data.Values.
Require Import Mechanization.syntax.vanilla.Syntax Mechanization.semantics.common.operations.CommonOperations Mechanization.semantics.vanilla.common.operations.VanillaOperations.
Require Import Mechanization.semantics.common.data.Base Mechanization.proofs.common.lib Mechanization.proofs.common.operations.CommonOperations.
Require Import Mechanization.proofs.vanilla.combined.PlusSemantics.
Require Import Mechanization.proofs.vanilla.symbolic.operations.ValueOperations.
Require Import Mechanization.proofs.vanilla.spec.StateWF.
Require Import Mechanization.proofs.vanilla.invariants.Endpoints.
Import ListNotations.

Definition cl (a b l : loc) : loc := if Nat.eqb l a then b else l.

Section Collapse.

Variables (k : tyref_mode) (a b : loc).

Definition clk (k' : tyref_mode) (l : loc) : loc :=
  match k, k' with TMut, TMut | TShr, TShr => cl a b l | _, _ => l end.

Fixpoint cv (v : val) : val :=
  match v with
  | VPair x y => VPair (cv x) (cv y)
  | VLeft x t => VLeft (cv x) t
  | VRight t x => VRight t (cv x)
  | VShrLoan l x => VShrLoan l (cv x)
  | VMutBor l x => VMutBor (clk TMut l) (cv x)
  | VShrBor l t => VShrBor (clk TShr l) t
  | _ => v
  end.

Definition cfr (f : frame) : frame := {| locv := cv (locv f); inv := cv (inv f); retv := cv (retv f) |}.

Definition cs (o : state) : state :=
  {| frames := map cfr (frames o); anons := map cv (anons o); abs := map (map cv) (abs o) |}.

Lemma cv_ty v : ty_of (cv v) = ty_of v.
Proof. induction v; simpl; congruence. Qed.

Lemma cv_sym t : cv (sym_of t) = sym_of t.
Proof. induction t; simpl; congruence. Qed.

Lemma cv_dp d v x : dp_applies d v x -> dp_applies d (cv v) (cv x).
Proof.
  induction 1 as [v | v0 v1 v dp _ IH | v0 v1 v dp _ IH | v0 v t dp _ IH | v0 v t dp _ IH | v0 v l dp _ IH | v0 v l dp _ IH];
    simpl; constructor; exact IH.
Qed.

Lemma cv_dp_inv d : forall v sv, dp_applies d (cv v) sv -> exists x, dp_applies d v x /\ sv = cv x.
Proof.
  induction d as [| seg d IH]; intros v sv H.
  - inversion H; subst; exists v; split; [constructor | reflexivity].
  - destruct v; simpl in H; inversion H; subst;
      destruct (IH _ _ ltac:(eassumption)) as (x & Hx & ->); exists x; (split; [| reflexivity]); constructor; exact Hx.
Qed.

Lemma cv_vu d v w v' : vanilla.symbolic.operations.ValueOperations.val_updates d v w v' -> vanilla.symbolic.operations.ValueOperations.val_updates d (cv v) (cv w) (cv v').
Proof.
  induction 1 as [v w Ht | v w v' t pi _ IH | v w v' t pi _ IH | v0 v1 w v0' pi _ IH | v0 v1 w v1' pi _ IH
                 | v w v' l pi _ IH | v w v' l pi _ IH]; simpl; try (constructor; exact IH).
  constructor; rewrite !cv_ty; exact Ht.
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

Lemma cv_ibl l x : is_borrow_loan l (cv x) -> exists l', is_borrow_loan l' x.
Proof.
  intro H; destruct x as [| t0 | x0 y0 | x0 t0 | t0 x0 | t0 | l0 t0 | l0 x0 | l0 x0 | l0 t0 | t0]; simpl in H;
    inversion H; subst; eexists; constructor.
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
    destruct x as [| | | | | | l0 t0 | | | |]; try discriminate E; apply Hm; exists d, l0, t0; exact Hx.
  - intros (d & l & u & Hd); destruct (cv_dp_inv _ _ _ Hd) as (x & Hx & E).
    destruct x as [| | | | | | | l0 x0 | | |]; try discriminate E; apply Hs; exists d, l0, x0; exact Hx.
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
  intro H; inversion H as [? ? fp v Hf Hs]; subst; inversion Hs as [? t]; subst.
  destruct (cs_fp_inv _ _ _ Hf) as (x & Hx & E); destruct x; try discriminate E; injection E as E1 E2; subst.
  exists l0; split; [exact (SCSB _ _ _ _ Hx (IsShrBor_ _ _)) | reflexivity].
Qed.

Lemma cv_end_elem e e' : vanilla.symbolic.operations.ValueOperations.end_elem e e' -> vanilla.symbolic.operations.ValueOperations.end_elem (cv e) (cv e').
Proof.
  destruct 1 as [l t | l v Hn]; simpl; [constructor |].
  rewrite cv_sym, <- (cv_ty v); constructor; exact (cv_no_locs _ Hn).
Qed.

Lemma cs_end_abs a0 r : SymbolicSemantics.end_abstraction a0 r -> SymbolicSemantics.end_abstraction (map cv a0) (map cv r).
Proof. induction 1; constructor; [exact (cv_end_elem _ _ H) | exact IHForall2]. Qed.

Definition cep (e : endpoint) : endpoint :=
  match e with EBorrow k' l t => EBorrow k' (clk k' l) t | _ => e end.

Lemma val_eps_cv v : val_eps (cv v) = map cep (val_eps v).
Proof. induction v; simpl; rewrite ?map_app, ?cv_ty; congruence. Qed.

Lemma clk_id k' l t : EBorrow k' l t <> EBorrow k a t -> clk k' l = l.
Proof.
  intro H; unfold clk, cl; destruct k, k'; try reflexivity;
    destruct (Nat.eqb_spec l a) as [-> | _]; [congruence | reflexivity | congruence | reflexivity].
Qed.

Lemma cv_id v : (forall t, ~ In (EBorrow k a t) (val_eps v)) -> cv v = v.
Proof.
  induction v; cbn [cv val_eps]; intro H; try reflexivity.
  - rewrite IHv1, IHv2; [reflexivity | intros t1 Ht; apply (H t1); apply in_or_app; tauto ..].
  - rewrite IHv; [reflexivity | exact H].
  - rewrite IHv; [reflexivity | exact H].
  - rewrite IHv; [reflexivity | intros t1 Ht; exact (H t1 (or_intror Ht))].
  - rewrite (clk_id _ _ (ty_of v)), IHv; [reflexivity | intros t1 Ht; exact (H t1 (or_intror Ht)) | intro E; exact (H _ (or_introl E))].
  - rewrite (clk_id _ _ t); [reflexivity | intro E; exact (H _ (or_introl E))].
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

Lemma cs_id o : (forall t, ~ In (EBorrow k a t) (state_eps o)) -> cs o = o.
Proof.
  intro H; assert (Hw : forall w, In w (state_vals o) -> cv w = w).
  { intros w Hw; apply cv_id; intros t Hi; apply (H t); apply in_flat_map; exists w; split; assumption. }
  destruct o as [fr an ab]; unfold state_vals in Hw; cbn [frames anons abs] in Hw; unfold cs; cbn [frames anons abs].
  f_equal; rewrite <- map_id; apply map_ext_in; intros x Hx.
  - destruct x as [x0 x1 x2]; unfold cfr; cbn [locv inv retv].
    rewrite !Hw; [reflexivity | ..]; apply in_or_app; left; apply in_flat_map; exists {| locv := x0; inv := x1; retv := x2 |}; simpl; tauto.
  - apply Hw; apply in_or_app; right; apply in_or_app; left; exact Hx.
  - rewrite <- map_id; apply map_ext_in; intros w Hw'; apply Hw; apply in_or_app; right; apply in_or_app; right.
    apply in_concat; exists x; split; assumption.
Qed.

End Collapse.

Lemma clk_same k a b : clk k a b k a = b.
Proof. destruct k; unfold clk, cl; rewrite Nat.eqb_refl; reflexivity. Qed.

Lemma clk_other k a b l : l <> a -> clk k a b k l = l.
Proof. intro H; destruct k; unfold clk, cl; destruct (Nat.eqb_spec l a); [contradiction | reflexivity | contradiction | reflexivity]. Qed.

Lemma cs_step a b p p' : env_reorg p p' -> (forall t, ~ In (ELoan TMut a t) (state_eps p)) -> env_reorg (cs TMut a b p) (cs TMut a b p').
Proof.
  intros Hr Hn; destruct Hr as [l w pi o o' Hnb Hg | o o' fp l t Hnbv Hna Hb Hl Hu
                           | o o1 o2 fp owner l w t' Hnbv Hna Hb Hnl Hu Hg Hty
                           | x res hd tl an fr He].
  - apply (ReorgEndShrLoan l (cv TMut a b w) pi); [| exact (cs_give_back TMut a b _ _ _ _ _ Hg)].
    intro Hc; destruct (cs_shr_bor_inv TMut a b _ _ Hc) as (l' & Hc' & E); exact (Hnb ltac:(rewrite <- E; exact Hc')).
  - pose proof (cs_updates TMut a b _ _ _ _ Hu) as Hu'.
    exact (ReorgEndShrBor _ _ fp l t Hnbv Hna (cs_fp TMut a b _ _ _ Hb) (cs_shr_loan TMut a b _ _ Hl) Hu').
  - assert (El : clk TMut a b TMut l = l).
    { unfold clk, cl; destruct (Nat.eqb_spec l a) as [-> | _]; [| reflexivity].
      exfalso; apply (Hn t'), (state_updates_bot_in _ _ _ _ _ _ Hu Hb).
      exact (at_state_eps _ _ _ _ (give_back_applies _ _ _ _ _ Hg) eq_refl). }
    pose proof (cs_fp TMut a b _ _ _ Hb) as Hb'; cbn [cv] in Hb'; rewrite El in Hb'.
    pose proof (cs_updates TMut a b _ _ _ _ Hu) as Hu'; rewrite <- (cv_ty TMut a b w) in Hu'.
    exact (ReorgEndMutBor _ _ _ fp owner l (cv TMut a b w) t' Hnbv Hna Hb'
             (cv_no_loans TMut a b _ Hnl) Hu' (cs_give_back TMut a b _ _ _ _ _ Hg) (eq_trans (cv_ty TMut a b w) Hty)).
  - unfold cs; cbn [frames anons abs]; rewrite !map_app; cbn [map].
    exact (ReorgEndAbstraction _ _ _ _ _ _ (cs_end_abs TMut a b _ _ He)).
Qed.
