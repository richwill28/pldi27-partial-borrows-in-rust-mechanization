Require Import Mechanization.semantics.views.concrete.ConcreteSemantics.
Require Import Mechanization.proofs.views.spec.FromVanilla.
Require Import Mechanization.proofs.views.concrete.Conservative.
Require Import Mechanization.semantics.common.data.Base Mechanization.proofs.common.lib Mechanization.proofs.common.operations.CommonOperations.
Require Import Mechanization.proofs.common.syntax.Syntax Mechanization.proofs.common.operations.CommonOperations.
Require Import Mechanization.proofs.views.concrete.ConcreteSemantics.
From Stdlib Require Import Relations.
From Stdlib Require Import List.
Import ListNotations.
Require Mechanization.proofs.vanilla.invariants.ConcreteTyping.
Module VT := Mechanization.proofs.vanilla.invariants.ConcreteTyping.

Require Mechanization.proofs.vanilla.concrete.BCSemantics Mechanization.proofs.vanilla.concrete.operations.ValueOperations.
Module BCLemmas := Mechanization.proofs.vanilla.concrete.BCSemantics.
Require Mechanization.proofs.vanilla.concrete.BCSemantics.
Module BCStateLemmas := Mechanization.proofs.vanilla.concrete.BCSemantics.

(** * Values, paths and updates *)

Lemma val_updates_to (dp : VPathsData.direct_path) (big w big' : BC.val) :
  BCOps.val_updates dp big w big' ->
  val_updates (dp_to dp) (val_to big) (val_to w) (val_to big').
Proof.
  induction 1 as [v w Hty | v w v' t pi H IH | v w v' t pi H IH | v0 v1 w v0' pi H IH
                  | v0 v1 w v1' pi H IH | v w v' l pi H IH | v w v' l pi H IH]; simpl.
  - constructor; rewrite !ty_of_val_to, Hty; reflexivity.
  - constructor; exact IH.
  - constructor; exact IH.
  - constructor; exact IH.
  - constructor; exact IH.
  - constructor; exact IH.
  - rewrite !ty_of_val_to, (Mechanization.proofs.vanilla.concrete.operations.ValueOperations.val_updates_ty _ _ _ _ H).
    apply (VUnbor _ _ _ VPEpsilon _ l (val_to v) _ (val_to v')); [apply EntrySingle | exact IH | apply BorrowUpdSingle].
Qed.

Lemma state_set_va_to (va : BCSemData.val_addr) (b : BC.val) (o o' : BCState.state) :
  BCSem.state_set_va va b o o' ->
  state_set_va (va_to va) (val_to b) (state_to o) (state_to o').
Proof.
  intro H; destruct H as [n v fr an an' Hlu | n x v fr fr' f an Hn Hlu]; unfold state_to; simpl.
  - constructor; apply list_update_map; exact Hlu.
  - apply (StateSetFrames _ _ _ _ _ (frame_to f)).
    + rewrite (map_nth_error _ _ _ Hn); reflexivity.
    + rewrite frame_set_to; apply list_update_map; exact Hlu.
Qed.

Lemma state_updates_to (fp : BCSemData.full_path) (o : BCState.state) (w : BC.val) (o' : BCState.state) :
  BCSem.state_updates fp o w o' ->
  state_updates (fp_to fp) (state_to o) (val_to w) (state_to o').
Proof.
  intros [big [big' [Hg [Hup Hs]]]]; exists (val_to big), (val_to big'); unfold fp_to; simpl.
  rewrite state_get_va_to, Hg; split; [reflexivity |].
  split; [exact (val_updates_to _ _ _ _ Hup) | exact (state_set_va_to _ _ _ _ Hs)].
Qed.

Lemma place_address_aux_to (o : BCState.state) (pi : BCSemData.full_path) (big : BC.val)
  (p : projection) (k : mode) (pi' : BCSemData.full_path) :
  BCSem.place_address_aux o pi big p k pi' ->
  place_address_aux (state_to o) (fp_to pi) (val_to big) p k (fp_to pi').
Proof.
  induction 1 as [o pi big k | o pi u t p k pi' H IH | o pi u t p k pi' H IH
                  | o pi v0 v1 p k pi' H IH | o pi v0 v1 p k pi' H IH | o pi u p l pi' Hne H IH
                  | o pi u p k l pi' Hk H IH | o pi pi' u t p l pi'' Happ H IH]; simpl.
  - constructor.
  - constructor; rewrite push_backf_proj; exact IH.
  - constructor; rewrite push_backf_proj; exact IH.
  - constructor; rewrite push_backf_proj; exact IH.
  - constructor; rewrite push_backf_proj; exact IH.
  - constructor; [exact Hne | rewrite push_backf_unloan; exact IH].
  - apply (PADerefMutBor _ _ _ _ VPEpsilon l (val_to u)); [apply EntrySingle | exact Hk |].
    rewrite push_backf_unbor; exact IH.
  - apply (PADerefSharedBor _ _ (fp_to pi') _ _ VPEpsilon l (ty_to t) (val_to u));
      [apply EntrySingle | exact (fp_applies_to _ _ _ Happ) | exact IH].
Qed.

Lemma place_address_to (o : BCState.state) (p : place) (k : mode) (pi : BCSemData.full_path) :
  BCSem.place_address o p k pi -> place_address (state_to o) p k (fp_to pi).
Proof.
  intros [big [Hg Haux]]; exists (val_to big); split.
  - rewrite state_get_to, Hg; reflexivity.
  - exact (place_address_aux_to _ _ _ _ _ _ Haux).
Qed.

Lemma read_at_to (o : BCState.state) (p : place) (k : mode) (pi : BCSemData.full_path) (v : BC.val) :
  BCSem.read_at o p k pi v -> read_at (state_to o) p k (fp_to pi) (val_to v).
Proof.
  intros [Hpa Hv]; split; [exact (place_address_to _ _ _ _ Hpa) | exact (fp_applies_to _ _ _ Hv)].
Qed.

Lemma read_write_to (o : BCState.state) (p : place) (k : mode) (v w : BC.val) (o' : BCState.state) :
  BCSem.read_write o p k v w o' -> read_write (state_to o) p k (val_to v) (val_to w) (state_to o').
Proof.
  intros [pi [Hra Hup]]; exists (fp_to pi); split;
    [exact (read_at_to _ _ _ _ _ Hra) | exact (state_updates_to _ _ _ _ Hup)].
Qed.

(** * Value predicates *)

Lemma no_bottoms_to (v : BC.val) : BCOps.no_bottoms v -> no_bottoms (val_to v).
Proof.
  intros H [[dp [t Hd]] | [dp [t [bc [Hd [q [k He]]]]]]].
  - apply H; destruct (dp_applies_of_to _ _ _ Hd) as [dp0 [w [_ [Ew Hw]]]].
    destruct w; simpl in Ew; try discriminate; injection Ew as ->.
    exists dp0, t0; exact Hw.
  - destruct (dp_applies_of_to _ _ _ Hd) as [dp0 [w [_ [Ew Hw]]]].
    destruct w; simpl in Ew; try discriminate; injection Ew; intros; subst; inversion He.
Qed.

Lemma no_mut_loans_to (v : BC.val) : BCOps.no_mut_loans v -> no_mut_loans (val_to v).
Proof.
  intros H [dp [l [t Hd]]]; apply H.
  destruct (dp_applies_of_to _ _ _ Hd) as [dp0 [w [_ [Ew Hw]]]].
  destruct w; simpl in Ew; try discriminate; injection Ew as -> ->.
  exists dp0, l0, t0; exact Hw.
Qed.

Lemma no_loans_to (v : BC.val) : BCOps.no_loans v -> no_loans (val_to v).
Proof.
  intros [Hm Hs]; split; [exact (no_mut_loans_to _ Hm) |].
  intros [dp [l [u Hd]]]; apply Hs.
  destruct (dp_applies_of_to _ _ _ Hd) as [dp0 [w [_ [Ew Hw]]]].
  destruct w; simpl in Ew; try discriminate; injection Ew as -> ->.
  exists dp0, l0, w; exact Hw.
Qed.

(** * Reorganisation *)

Lemma not_state_contains_shr_bor_to (l : loc) (o : BCState.state) :
  ~ BCSem.state_contains_shr_bor l o -> ~ state_contains_shr_bor l (state_to o).
Proof.
  intros Hn Hc; apply Hn; inversion Hc as [? ? fp v Happ Hs]; subst.
  destruct (fp_applies_of_to _ _ _ Happ) as [fp0 [w [_ [-> Hw]]]].
  inversion Hs as [? t bc q u He]; subst.
  match goal with E : VBorrow _ _ = val_to w |- _ =>
    destruct w; simpl in E; try discriminate; injection E; intros; subst; inversion He; subst end.
  exact (BCSem.SCSB _ _ _ _ Hw).
Qed.

Lemma not_fp_inside_borrowed_val_to (fp : BCSemData.full_path) :
  ~ BCSem.fp_inside_borrowed_val fp -> ~ fp_inside_borrowed_val (fp_to fp).
Proof.
  intros Hn H; apply Hn; unfold fp_inside_borrowed_val, fp_to, dp_to in H; simpl in H.
  destruct H as [Hu | [q Hb]].
  - apply in_map_iff in Hu; destruct Hu as [s [Es Hs]]; destruct s; simpl in Es; try discriminate.
    left; exact Hs.
  - apply in_map_iff in Hb; destruct Hb as [s [Es Hs]]; destruct s; simpl in Es; try discriminate.
    right; exact Hs.
Qed.

Lemma reorgs_eval (pr : program) (o0 o1 : state) (s : stmt) (n : nat) (r : stmt_res) :
  clos_refl_trans _ env_reorg o0 o1 -> stmt_evals pr o1 s (n + 1) r -> stmt_evals pr o0 s (n + 1) r.
Proof.
  intro Hr; revert r; induction Hr as [x y Hxy | x | x y z _ IH1 _ IH2]; intros r Hev.
  - exact (EReorg _ _ _ _ _ _ Hxy Hev).
  - exact Hev.
  - exact (IH1 _ (IH2 _ Hev)).
Qed.

(** Ending a full-view reference is two views steps: the entry dies, then
    the dead reference becomes its bottom. *)
Lemma end_full_ref (o : BCState.state) (fp : BCSemData.full_path) (k : tyref_mode) (t : Base.ty)
  (ov1 : state) (o' : BCState.state) :
  (forall om,
     state_updates (fp_to fp) ov1 (VBorrow (ty_to t) (SingleBorrow VPEpsilon (BDead k))) om ->
     env_reorg (state_to o) om) ->
  state_updates (fp_to fp) ov1 (val_to (BC.VBot (Base.TRef k t))) (state_to o') ->
  clos_refl_trans _ env_reorg (state_to o) (state_to o').
Proof.
  intros Hend Hup.
  destruct (state_updates_old _ _ _ _ Hup) as [old [Hold Hty]]; simpl in Hty.
  destruct (state_updates_exists (fp_to fp) ov1 old
              (VBorrow (ty_to t) (SingleBorrow VPEpsilon (BDead k))) Hold) as [om Hom].
  { simpl; rewrite <- Hty; reflexivity. }
  apply rt_trans with om; apply rt_step; [exact (Hend _ Hom) |].
  apply (ReorgDropDead _ _ (fp_to fp) (ty_to t) (SingleBorrow VPEpsilon (BDead k))).
  - exact (state_updates_applies _ _ _ _ Hom).
  - reflexivity.
  - simpl; exact (state_updates_overwrite _ _ _ _ _ _ Hom Hup).
Qed.

Lemma env_reorg_to (o o' : BCState.state) :
  BCSem.env_reorg o o' -> clos_refl_trans _ env_reorg (state_to o) (state_to o').
Proof.
  intro H; destruct H as [l v fp o o' Hnb Hd Hu
                          | o o' fp l t Hin Hb Hu
                          | o o1 o2 fp owner l v t Hin Hb Hnl Hu Hl Hg].
  - apply rt_step; apply (ReorgEndShrLoan l (val_to v) (fp_to fp)).
    + exact (not_state_contains_shr_bor_to _ _ Hnb).
    + exact (fp_applies_to _ _ _ Hd).
    + exact (state_updates_to _ _ _ _ Hu).
  - apply (end_full_ref o fp TShr t (state_to o)).
    + intros om Hom.
      apply (ReorgEndShrEntry _ _ (fea_of (fp_to fp) VPEpsilon) l (ty_to t));
        try rewrite fea_path_of.
      * exact (not_fp_inside_borrowed_val_to _ Hin).
      * exact (fea_applies_at _ _ _ _ _ _ (fp_applies_to _ _ _ Hb) (EntrySingle _ _)).
      * exact (state_updates_entry_at _ _ _ _ _ _ _ _ (fp_applies_to _ _ _ Hb) (BorrowUpdSingle _ _ _) Hom).
    + exact (state_updates_to _ _ _ _ Hu).
  - pose proof (state_updates_to _ _ _ _ Hu) as Hu'.
    pose proof (fp_applies_to _ _ _ Hl) as Ho; simpl in Ho.
    pose proof (bot_loan_disjoint _ _ _ _ _ _ (state_updates_applies _ _ _ _ Hu') Ho) as Hd.
    pose proof (fp_applies_to _ _ _ Hb) as Hf; simpl in Hf; rewrite ty_of_val_to in Hf.
    destruct (state_updates_exists (fp_to fp) (state_to o) _
                (VBorrow (ty_to (BCOps.ty_of v)) (SingleBorrow VPEpsilon (BDead TMut))) Hf eq_refl) as [oA HuA].
    pose proof (state_updates_overwrite _ _ _ _ _ _ HuA Hu') as HuA1.
    destruct (state_updates_comm _ _ _ _ _ _ _ Hd HuA1 (state_updates_to _ _ _ _ Hg)) as (oB & HgB & HuB).
    apply rt_trans with oB; apply rt_step.
    + apply (ReorgEndMutEntry _ oA _ (fea_of (fp_to fp) VPEpsilon) (fp_to owner)
               l (val_to v) (ty_to t)); try rewrite fea_path_of.
      * exact (not_fp_inside_borrowed_val_to _ Hin).
      * exact (fea_applies_at _ _ _ _ _ _ Hf (EntrySingle _ _)).
      * exact (no_loans_to _ Hnl).
      * exact (state_updates_entry_at _ _ _ _ _ _ _ _ Hf (BorrowUpdSingle _ _ _) HuA).
      * exact (state_updates_disjoint_back _ _ _ _ _ _ (fp_disjoint_sym _ _ Hd) HuA1 Ho).
      * exact HgB.
    + apply (ReorgDropDead _ _ (fp_to fp) (ty_to (BCOps.ty_of v)) (SingleBorrow VPEpsilon (BDead TMut))).
      * exact (state_updates_disjoint _ _ _ _ _ _ Hd HgB (state_updates_applies _ _ _ _ HuA)).
      * reflexivity.
      * exact HuB.
Qed.

Lemma read_to (o : BCState.state) (p : place) (v : BC.val) :
  BCSem.read o p MImm v -> read (state_to o) p MImm (val_to v).
Proof. intros [pi Hra]; exists (fp_to pi); exact (read_at_to _ _ _ _ _ Hra). Qed.

Lemma op_evals_to (o : BCState.state) (op : Base.op) (v : BC.val) (o' : BCState.state) :
  BCSem.op_evals o op v o' -> op_evals (state_to o) (op_to op) (val_to v) (state_to o').
Proof.
  induction 1 as [o o' p v Hrw Hnb Hnl | o0 o1 o2 op0 op1 v0 v1 H0 IH0 H1 IH1
                  | o o' op v t H IH | o o' op v t H IH | o]; simpl.
  - apply EMove; [| exact (no_bottoms_to _ Hnb) | exact (no_loans_to _ Hnl)].
    pose proof (read_write_to _ _ _ _ _ _ Hrw) as Hrw'; rewrite <- bot_of_ty_to, <- ty_of_val_to in Hrw'; exact Hrw'.
  - apply (EPair _ (state_to o1)); assumption.
  - apply ESumLeft; exact IH.
  - apply ESumRight; exact IH.
  - apply EUnit.
Qed.

Lemma is_borrow_loan_of_to (l : loc) (w : BC.val) :
  is_borrow_loan l (val_to w) -> BCOps.is_borrow_loan l w.
Proof.
  intro H; inversion H as [? ? Hm | ? ? Hs | ? t E | ? u E]; subst.
  - inversion Hm as [? t bc q u He]; subst.
    match goal with E : VBorrow _ _ = val_to w |- _ =>
      destruct w; simpl in E; try discriminate; injection E; intros; subst; inversion He; subst; constructor end.
  - inversion Hs as [? t bc q u He]; subst.
    match goal with E : VBorrow _ _ = val_to w |- _ =>
      destruct w; simpl in E; try discriminate; injection E; intros; subst; inversion He; subst; constructor end.
  - match goal with E : VMutLoan _ _ = val_to w |- _ =>
      destruct w; simpl in E; try discriminate; injection E; intros; subst; constructor end.
  - match goal with E : VShrLoan _ _ = val_to w |- _ =>
      destruct w; simpl in E; try discriminate; injection E; intros; subst; constructor end.
Qed.

Lemma not_state_contains_loc_to (l : loc) (o : BCState.state) :
  ~ BCSem.state_contains_loc l o -> ~ state_contains_loc l (state_to o).
Proof.
  intros Hn Hc; apply Hn; inversion Hc as [? fp v ? Happ Hb]; subst.
  destruct (fp_applies_of_to _ _ _ Happ) as [fp0 [w [_ [-> Hw]]]].
  exact (BCSem.SCL _ _ _ _ Hw (is_borrow_loan_of_to _ _ Hb)).
Qed.

Lemma rv_evals_to (Γ : loc -> Base.ty) (o : BCState.state) (r : Base.rv) (v : BC.val) (o' : BCState.state) :
  VTyping.labels_typed Γ o ->
  BCSem.rv_evals o r v o' -> rv_evals (state_to o) (rv_to r) (val_to v) (state_to o').
Proof.
  intros Ht H; destruct H as [oA op v oB Hop | oA oB p v l Hrw Hnb Hnl Hfresh | oA oB p v l l_v' Hrw Hnb Hnl Hfresh]; simpl.
  - constructor; exact (op_evals_to _ _ _ _ Hop).
  - apply (EBorrow _ _ _ _ _ (SingleBorrow VPEpsilon (BMut l (val_to v)))).
    + destruct Hrw as [pi [Hra _]]; rewrite (place_type_to _ _ _ _ _ _ Ht Hra), ty_of_val_to; reflexivity.
    + eexists; reflexivity.
    + apply BorrowSingle; simpl; rewrite projection_compose_nil, <- surjective_pairing.
      apply MutBorrowAt; [| exact (no_bottoms_to _ Hnb) | exact (no_loans_to _ Hnl) | exact (not_state_contains_loc_to _ _ Hfresh)].
      rewrite ty_of_val_to; exact (read_write_to _ _ _ _ _ _ Hrw).
  - subst l_v'.
    apply (EBorrow _ _ _ _ _ (SingleBorrow VPEpsilon (BShared _ (ty_to (BCOps.ty_of v))))).
    + destruct Hrw as [pi [Hra _]]; rewrite (place_type_to _ _ _ _ _ _ Ht Hra); reflexivity.
    + eexists; reflexivity.
    + apply BorrowSingle; simpl; rewrite projection_compose_nil, <- surjective_pairing.
      pose proof (SharedBorrowAt (state_to oA) (state_to oB) p (val_to v) l) as HS.
      rewrite shr_pair_to in HS; cbn [fst snd] in HS; rewrite ty_of_val_to in HS.
      apply HS; [exact (read_write_to _ _ _ _ _ _ Hrw) | exact (no_bottoms_to _ Hnb)
                 | exact (no_mut_loans_to _ Hnl) | exact (not_state_contains_loc_to _ _ Hfresh)].
Qed.

Lemma assign_val_evals_to (o : BCState.state) (p : place) (v : BC.val) (o' : BCState.state) :
  BCSem.assign_val_evals o p v o' -> assign_val_evals (state_to o) p (val_to v) (state_to o').
Proof.
  intro H; destruct H as [o v p vp o'' Hrw Hol].
  change (state_to (BCSem.push_anon vp o'')) with (push_anon (val_to vp) (state_to o'')).
  constructor; [exact (read_write_to _ _ _ _ _ _ Hrw) |].
  unfold has_outer_loan; rewrite has_outer_loan_b_to; exact Hol.
Qed.

Lemma assign_evals_to (o : BCState.state) (p : place) (r : Base.rv) (o' : BCState.state) :
  VTyping.well_typed o ->
  BCSem.assign_evals o p r o' -> assign_evals (state_to o) p (rv_to r) (state_to o').
Proof.
  intros [Γ Ht] H; destruct H as [o r v o1 p o' Hrv Hav].
  apply (AssignEvals _ _ (val_to v) (state_to o1));
    [exact (rv_evals_to _ _ _ _ _ Ht Hrv) | exact (assign_val_evals_to _ _ _ _ Hav)].
Qed.

Lemma pop_frame_to (o : BCState.state) (v : BC.val) (o' : BCState.state) :
  BCSem.pop_frame o v o' ->
  pop_frame (state_to o) (val_to v) (state_to o').
Proof.
  intro H; destruct H as [o fr v vi vl Hfr Hli Hii Hnb Hnl].
  refine (PopFrame (state_to o) (map frame_to fr) _ (val_to vi) (val_to vl) _ _ _ (no_bottoms_to _ Hnb) (no_loans_to _ Hnl)).
  - unfold state_to; simpl; rewrite Hfr; reflexivity.
  - unfold has_outer_loan; rewrite has_outer_loan_b_to; exact Hli.
  - unfold has_outer_loan; rewrite has_outer_loan_b_to; exact Hii.
Qed.

Lemma exit_fn_to (p : place) (r : BCSemData.stmt_res) (r' : BCSemData.stmt_res) :
  BCSem.exit_fn p r r' ->
  exit_fn p (res_to r) (res_to r').
Proof.
  intro H; destruct H as [| | p v o_end o' o'' Hpop Hav]; simpl; try constructor.
  apply (ExitRet _ (val_to v) _ (state_to o'));
    [exact (pop_frame_to _ _ _ Hpop) | exact (assign_val_evals_to _ _ _ _ Hav)].
Qed.

(** Backward compatibility: every vanilla run is a views run of the
    translation, same fuel, translated result.  The hypothesis: the views borrow rule types a
    reference by [place_type], which reads annotations, and vanilla by the
    value it reads; on a [well_typed] state the two agree
    (proofs/views/spec/ConcreteTyping.v). *)
Theorem backward_compatible :
  forall pr o s n r,
  VTyping.well_typed o ->
  BCSem.stmt_evals pr o s n r ->
  stmt_evals (program_to pr) (state_to o) (stmt_to s) n (res_to r).
Proof.
  intros pr o s n r Hw H; revert Hw.
  induction H; intro Hw; simpl.
  - (* EStepZero *) apply EStepZero.
  - (* EReturn *) apply EReturn.
  - (* EPanic *) apply EPanic.
  - (* EReorg *)
    apply (reorgs_eval _ _ (state_to o1)); [apply env_reorg_to; exact H |].
    apply IHstmt_evals; destruct Hw as [Γ Ht]; exists Γ; exact (VT.env_reorg_typed _ _ _ Ht H).
  - (* ESeqUnit *)
    apply (ESeqUnit _ _ _ (state_to o1)); [exact (IHstmt_evals1 Hw) |].
    apply IHstmt_evals2; exact (VT.stmt_evals_typed _ _ _ _ _ Hw H).
  - (* ESeqPropagate *)
    apply ESeqPropagate; [| exact (IHstmt_evals Hw)].
    intros o' E; destruct res as [| r0 o0]; simpl in E; [discriminate |].
    injection E as -> _; exact (H o0 eq_refl).
  - (* EMatchLeft *)
    apply (EMatchLeft _ _ _ l (val_to v) (val_to v') _ _ _ _ (ty_to t)); [apply read_to; exact H | | exact (IHstmt_evals Hw)].
    destruct H0 as [-> | ->]; [left | right]; reflexivity.
  - (* EMatchRight *)
    apply (EMatchRight _ _ _ l (val_to v) (val_to v') _ _ _ _ (ty_to t)); [apply read_to; exact H | | exact (IHstmt_evals Hw)].
    destruct H0 as [-> | ->]; [left | right]; reflexivity.
  - (* EAssign *)
    apply EAssign; apply assign_evals_to; assumption.
  - (* ECall *)
    assert (Hwb : VTyping.well_typed
      {| BCState.frames := {| BCState.inv := opv; BCState.retv := BCOps.bot_of (Base.ret fndec);
                              BCState.locv := BCOps.bot_of (Base.local fndec) |} :: BCState.frames o1;
         BCState.anons := BCState.anons o1 |}).
    { destruct Hw as [Γ Ht]; destruct (VT.op_evals_typed _ _ _ _ _ Ht H0) as [Ht1 Hv].
      exists Γ; destruct o1; apply VT.push_frame_typed; simpl;
        [exact Ht1 | exact Hv | apply VT.val_typed_bot | apply VT.val_typed_bot]. }
    specialize (IHstmt_evals Hwb).
    apply (ECall fn _ (fndecl_to fndec) (op_to op) (val_to opv) _ (state_to o1) p n (res_to body_res)).
    + apply (in_map (fun fd => (fst fd, fndecl_to (snd fd)))) in H; exact H.
    + apply op_evals_to; exact H0.
    + cbn [fndecl_to arg local ret body].
      replace {| frames := {| inv := val_to opv; retv := bot_of (ty_to (Base.ret fndec));
                              locv := bot_of (ty_to (Base.local fndec)) |} :: frames (state_to o1);
                 anons := anons (state_to o1) |}
        with (state_to {| BCState.frames := {| BCState.inv := opv; BCState.retv := BCOps.bot_of (Base.ret fndec);
                                               BCState.locv := BCOps.bot_of (Base.local fndec) |} :: BCState.frames o1;
                          BCState.anons := BCState.anons o1 |})
        by (unfold state_to; simpl; rewrite !bot_of_ty_to; reflexivity).
      exact IHstmt_evals.
    + cbn [fndecl_to arg local]; apply exit_fn_to; exact H2.
  - (* ENil *) apply ENil.
Qed.

