Require Import Mechanization.semantics.views.symbolic.SymbolicSemantics.
Require Import Mechanization.proofs.views.spec.FromVanillaSym.
Require Import Mechanization.proofs.views.symbolic.SymbolicSemantics.
Require Import Mechanization.semantics.common.data.Base Mechanization.proofs.common.lib Mechanization.proofs.common.operations.CommonOperations.
Require Import Mechanization.proofs.common.syntax.Syntax Mechanization.proofs.common.operations.CommonOperations.
Require Mechanization.proofs.views.spec.FromVanilla.
Require Mechanization.proofs.vanilla.symbolic.SymbolicSemantics.
Require Mechanization.proofs.vanilla.invariants.SymbolicTyping.
Require Mechanization.proofs.vanilla.symbolic.operations.ValueOperations.
From Stdlib Require Import List Relations Bool.
Import ListNotations.

Module SymSem := Mechanization.proofs.vanilla.symbolic.SymbolicSemantics.
Module VT := Mechanization.proofs.vanilla.invariants.SymbolicTyping.
Require Mechanization.proofs.vanilla.spec.SymbolicTyping.
Module VTyping := Mechanization.proofs.vanilla.spec.SymbolicTyping.
Module SVP := Mechanization.proofs.vanilla.symbolic.operations.ValueOperations.

(** * Results *)

Lemma res_to_app (a b : list (res * SS.state)) : res_to (a ++ b) = res_to a ++ res_to b.
Proof. apply map_app. Qed.

Lemma res_to_concat (l : list (list (res * SS.state))) :
  res_to (concat l) = concat (map res_to l).
Proof. unfold res_to; rewrite concat_map; reflexivity. Qed.

Lemma unit_states_to (r : list (res * SS.state)) :
  unit_states (res_to r) = map state_to (SSem.unit_states r).
Proof.
  induction r as [| [x o] r IH]; [reflexivity |].
  destruct x; simpl; rewrite IH; reflexivity.
Qed.

Lemma non_unit_to (r : list (res * SS.state)) :
  non_unit (res_to r) = res_to (SSem.non_unit r).
Proof.
  induction r as [| [x o] r IH]; [reflexivity |].
  destruct x; simpl; rewrite IH; reflexivity.
Qed.

Lemma forall_unit_states (P : SS.state -> Prop) (r : list (res * SS.state)) :
  Forall (fun x => P (snd x)) r -> Forall P (SSem.unit_states r).
Proof.
  induction r as [| [x o] r IH]; intro H; [constructor |].
  inversion H; subst; destruct x; simpl; try (apply IH; assumption);
    constructor; [assumption | apply IH; assumption].
Qed.

Lemma lifted_to (pr : program) (s : stmt) (os : list SS.state) (rs : list (list (res * SS.state))) :
  Forall2 (fun o r => stmt_evals pr (state_to o) s (res_to r)) os rs ->
  stmt_evals_lifted pr (map state_to os) s (map res_to rs).
Proof. induction 1; simpl; constructor; assumption. Qed.

Lemma reorgs_eval (pr : program) (o0 o1 : state) (s : stmt) (r : list (res * state)) :
  clos_refl_trans _ env_reorg o0 o1 -> stmt_evals pr o1 s r -> stmt_evals pr o0 s r.
Proof.
  intro Hr; revert r; induction Hr as [x y Hxy | x | x y z _ IH1 _ IH2]; intros r Hev.
  - exact (EReorg _ _ _ _ _ Hxy Hev).
  - exact Hev.
  - exact (IH1 _ (IH2 _ Hev)).
Qed.

(** * Types and values *)

Lemma ty_of_val_to (v : SV.val) : ty_of (val_to v) = ty_to (SP.ty_of v).
Proof. induction v; simpl; repeat match goal with H : _ = _ |- _ => rewrite H; clear H end; reflexivity. Qed.

Lemma bot_of_ty_to (t : Base.ty) : bot_of (ty_to t) = val_to (SP.bot_of t).
Proof. induction t; simpl; try reflexivity; rewrite IHt1, IHt2; reflexivity. Qed.

Lemma sym_of_to (t : Base.ty) : val_to (SP.sym_of t) = sym_of (ty_to t).
Proof. induction t; simpl; try reflexivity; rewrite IHt1, IHt2; reflexivity. Qed.

Lemma contains_ref_to (t : Base.ty) : contains_ref (ty_to t) = Mechanization.semantics.vanilla.common.operations.VanillaOperations.contains_ref t.
Proof. induction t; simpl; congruence. Qed.

Lemma val_to_shr_loan (w : SV.val) (l : loc) (v' : val) :
  val_to w = VShrLoan l v' -> exists w', w = SV.VShrLoan l w' /\ v' = val_to w'.
Proof. destruct w; simpl; intro E; try discriminate; injection E as <- <-; eauto. Qed.

(** * Direct paths *)

Lemma dp_applies_to (dp : VPathsData.direct_path) (v w : SV.val) :
  SP.dp_applies dp v w -> dp_applies (dp_to dp) (val_to v) (val_to w).
Proof.
  induction 1; simpl; try (constructor; assumption).
  econstructor; [apply EntrySingle | exact IHdp_applies].
Qed.

Lemma dp_applies_of_to (dp : direct_path) (v : SV.val) (sv : val) :
  dp_applies dp (val_to v) sv ->
  exists dp0 w, dp = dp_to dp0 /\ sv = val_to w /\ SP.dp_applies dp0 v w.
Proof.
  remember (val_to v) as vv eqn:Ev; intro H; revert v Ev.
  induction H as [u | u0 u1 u d H IH | u0 u1 u d H IH | u0 u t d H IH | u0 u t d H IH
                  | u0 u l d H IH | t bc q l u0 u d He H IH]; intros v Ev.
  - exists [], v; repeat split; [exact Ev | constructor].
  - destruct v; simpl in Ev; try discriminate; injection Ev; intros; subst.
    destruct (IH _ eq_refl) as [d0 [w [-> [-> Hd]]]].
    exists (VPathsData.PiProj 0 :: d0), w; repeat split; constructor; exact Hd.
  - destruct v; simpl in Ev; try discriminate; injection Ev; intros; subst.
    destruct (IH _ eq_refl) as [d0 [w [-> [-> Hd]]]].
    exists (VPathsData.PiProj 1 :: d0), w; repeat split; constructor; exact Hd.
  - destruct v; simpl in Ev; try discriminate; injection Ev; intros; subst.
    destruct (IH _ eq_refl) as [d0 [w [-> [-> Hd]]]].
    exists (VPathsData.PiProj 0 :: d0), w; repeat split; constructor; exact Hd.
  - destruct v; simpl in Ev; try discriminate; injection Ev; intros; subst.
    destruct (IH _ eq_refl) as [d0 [w [-> [-> Hd]]]].
    exists (VPathsData.PiProj 1 :: d0), w; repeat split; constructor; exact Hd.
  - destruct v; simpl in Ev; try discriminate; injection Ev; intros; subst.
    destruct (IH _ eq_refl) as [d0 [w [-> [-> Hd]]]].
    exists (VPathsData.PiUnloan :: d0), w; repeat split; constructor; exact Hd.
  - destruct v; simpl in Ev; try discriminate; injection Ev; intros; subst;
      inversion He; subst; try discriminate.
    try match goal with E : BMut _ _ = BMut _ _ |- _ => injection E; intros; subst end.
    destruct (IH _ eq_refl) as [d0 [w [-> [-> Hd]]]].
    exists (VPathsData.PiUnbor :: d0), w; repeat split; constructor; exact Hd.
Qed.

Lemma seg_to_inj (a b : VPathsData.dp_segment) : FromVanilla.seg_to a = FromVanilla.seg_to b -> a = b.
Proof. destruct a, b; simpl; intro E; try discriminate; try reflexivity; injection E as ->; reflexivity. Qed.

Lemma push_backf_to (s : VPathsData.dp_segment) (fp : SSemData.full_path) :
  push_backf (FromVanilla.seg_to s) (fp_to fp) = fp_to (SSem.push_backf s fp).
Proof.
  unfold push_backf, SSem.push_backf, push_back, VPaths.push_back, fp_to, dp_to, FromVanilla.dp_to; simpl.
  rewrite map_app; reflexivity.
Qed.

Lemma push_backf_proj (n : nat) (fp : SSemData.full_path) :
  push_backf (PiProj n) (fp_to fp) = fp_to (SSem.push_backf (VPathsData.PiProj n) fp).
Proof. exact (push_backf_to (VPathsData.PiProj n) fp). Qed.

Lemma push_backf_unloan (fp : SSemData.full_path) :
  push_backf PiUnloan (fp_to fp) = fp_to (SSem.push_backf VPathsData.PiUnloan fp).
Proof. exact (push_backf_to VPathsData.PiUnloan fp). Qed.

Lemma push_backf_unbor (fp : SSemData.full_path) :
  push_backf (PiUnbor VPEpsilon) (fp_to fp) = fp_to (SSem.push_backf VPathsData.PiUnbor fp).
Proof. exact (push_backf_to VPathsData.PiUnbor fp). Qed.

Lemma push_backf_unloan_to (pi : SSemData.full_path) :
  fp_to (SSem.push_backf VPathsData.PiUnloan pi) = push_backf PiUnloan (fp_to pi).
Proof. symmetry; apply push_backf_unloan. Qed.

(** * Value predicates *)

Lemma is_borrow_loan_of_to (l : loc) (w : SV.val) :
  is_borrow_loan l (val_to w) -> SP.is_borrow_loan l w.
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

Lemma val_contains_loc_of_to (l : loc) (v : SV.val) :
  val_contains_loc l (val_to v) -> SP.val_contains_loc l v.
Proof.
  intro H; inversion H as [? dp ? sv Hd Hb]; subst.
  destruct (dp_applies_of_to _ _ _ Hd) as [dp0 [w [_ [-> Hw]]]].
  exact (SP.VCL _ _ _ _ Hw (is_borrow_loan_of_to _ _ Hb)).
Qed.

Lemma no_locs_to (v : SV.val) : SP.val_has_no_locs v -> val_has_no_locs (val_to v).
Proof. intros H l C; exact (H l (val_contains_loc_of_to _ _ C)). Qed.

Lemma no_bottoms_to (v : SV.val) : SP.no_bottoms v -> no_bottoms (val_to v).
Proof.
  intros H [[dp [t Hd]] | [dp [t [bc [Hd [q [k He]]]]]]].
  - apply H; destruct (dp_applies_of_to _ _ _ Hd) as [dp0 [w [_ [Ew Hw]]]].
    destruct w; simpl in Ew; try discriminate; injection Ew as ->.
    exists dp0, t0; exact Hw.
  - destruct (dp_applies_of_to _ _ _ Hd) as [dp0 [w [_ [Ew Hw]]]].
    destruct w; simpl in Ew; try discriminate; injection Ew; intros; subst; inversion He.
Qed.

Lemma no_mut_loans_to (v : SV.val) : SP.no_mut_loans v -> no_mut_loans (val_to v).
Proof.
  intros H [dp [l [t Hd]]]; apply H.
  destruct (dp_applies_of_to _ _ _ Hd) as [dp0 [w [_ [Ew Hw]]]].
  destruct w; simpl in Ew; try discriminate; injection Ew as -> ->.
  exists dp0, l0, t0; exact Hw.
Qed.

Lemma no_loans_to (v : SV.val) : SP.no_loans v -> no_loans (val_to v).
Proof.
  intros [Hm Hs]; split; [exact (no_mut_loans_to _ Hm) |].
  intros [dp [l [u Hd]]]; apply Hs.
  destruct (dp_applies_of_to _ _ _ Hd) as [dp0 [w [_ [Ew Hw]]]].
  destruct w; simpl in Ew; try discriminate; injection Ew as -> ->.
  exists dp0, l0, w; exact Hw.
Qed.

Lemma has_outer_loan_b_to (v : SV.val) : has_outer_loan_b (val_to v) = SP.has_outer_loan_b v.
Proof. induction v; simpl; congruence. Qed.

(** * States and full paths *)

Lemma state_get_va_to (a : SSemData.val_addr) (o : SS.state) :
  state_get_va (va_to a) (state_to o) = option_map val_to (SSem.state_get_va a o).
Proof.
  destruct a as [x | n | r i]; unfold state_to; simpl.
  - destruct x; reflexivity.
  - rewrite nth_error_map; reflexivity.
  - unfold get_abs, SSem.get_abs, SS.region_abs; simpl; rewrite nth_error_map.
    destruct (@nth_error (list SV.val) (SS.abs o) r) as [ab|]; [apply nth_error_map | reflexivity].
Qed.

Lemma va_of_to (va : val_addr) : exists a, va = va_to a.
Proof.
  destruct va as [x | n | r i]; [exists (SSemData.Var x) | exists (SSemData.Anon n) | exists (SSemData.InAbs r i)]; reflexivity.
Qed.

Lemma va_to_inj (a b : SSemData.val_addr) : va_to a = va_to b -> a = b.
Proof. destruct a, b; simpl; intro E; try discriminate; injection E; intros; subst; reflexivity. Qed.

Lemma fp_applies_to (fp : SSemData.full_path) (o : SS.state) (v : SV.val) :
  SSem.fp_applies fp o v -> fp_applies (fp_to fp) (state_to o) (val_to v).
Proof.
  intros [bigv [Hget Hdp]]; exists (val_to bigv); split.
  - unfold fp_to; simpl; rewrite state_get_va_to, Hget; reflexivity.
  - exact (dp_applies_to _ _ _ Hdp).
Qed.

Lemma fp_applies_of_to (pi : full_path) (o : SS.state) (v : val) :
  fp_applies pi (state_to o) v ->
  exists pi0 w, pi = fp_to pi0 /\ v = val_to w /\ SSem.fp_applies pi0 o w.
Proof.
  intros [bigv [Hget Hdp]].
  destruct pi as [va dp]; simpl in Hget, Hdp.
  destruct (va_of_to va) as [a ->].
  rewrite state_get_va_to in Hget.
  destruct (SSem.state_get_va a o) as [b|] eqn:Hb; simpl in Hget; [| discriminate].
  injection Hget as <-.
  destruct (dp_applies_of_to _ _ _ Hdp) as [dp0 [w [-> [-> Hd]]]].
  exists (a, dp0), w; split; [reflexivity | split; [reflexivity |]].
  exists b; split; assumption.
Qed.

Lemma frame_set_to (x : var) (b : SV.val) (f : SS.frame) :
  frame_set x (val_to b) (frame_to f) = frame_to (SSem.frame_set x b f).
Proof. destruct x, f; reflexivity. Qed.

Lemma state_get_to (x : var) (o : SS.state) : state_get x (state_to o) = val_to (SSem.state_get x o).
Proof. destruct x; reflexivity. Qed.

Lemma not_fp_inside_borrowed_val_to (fp : SSemData.full_path) :
  ~ SSem.fp_inside_borrowed_val fp -> ~ fp_inside_borrowed_val (fp_to fp).
Proof.
  intros Hn H; apply Hn; unfold fp_inside_borrowed_val, fp_to, dp_to, FromVanilla.dp_to in H; simpl in H.
  destruct H as [Hu | [q Hb]].
  - apply in_map_iff in Hu; destruct Hu as [s [Es Hs]]; destruct s; simpl in Es; try discriminate.
    left; exact Hs.
  - apply in_map_iff in Hb; destruct Hb as [s [Es Hs]]; destruct s; simpl in Es; try discriminate.
    right; exact Hs.
Qed.

Lemma not_fp_inside_region_abs_to (fp : SSemData.full_path) :
  ~ SSem.fp_inside_region_abs fp -> ~ fp_inside_region_abs (fp_to fp).
Proof.
  intros Hn [r [i E]]; apply Hn; exists r, i.
  destruct fp as [va dp]; destruct va; simpl in E; try discriminate; injection E as -> ->; reflexivity.
Qed.

Lemma not_state_contains_loc_to (l : loc) (o : SS.state) :
  ~ SSem.state_contains_loc l o -> ~ state_contains_loc l (state_to o).
Proof.
  intros Hn Hc; apply Hn; inversion Hc as [? fp v ? Happ Hb]; subst.
  destruct (fp_applies_of_to _ _ _ Happ) as [fp0 [w [_ [-> Hw]]]].
  exact (SSem.SCL _ _ _ _ Hw (is_borrow_loan_of_to _ _ Hb)).
Qed.

Lemma not_state_contains_shr_bor_to (l : loc) (o : SS.state) :
  ~ SSem.state_contains_shr_bor l o -> ~ state_contains_shr_bor l (state_to o).
Proof.
  intros Hn Hc; apply Hn; inversion Hc as [? ? fp v Happ Hs]; subst.
  destruct (fp_applies_of_to _ _ _ Happ) as [fp0 [w [_ [-> Hw]]]].
  inversion Hs as [? t bc q u He]; subst.
  match goal with E : VBorrow _ _ = val_to w |- _ =>
    destruct w; simpl in E; try discriminate; injection E; intros; subst; inversion He; subst end.
  exact (SSem.SCSB _ _ _ _ Hw (SP.IsShrBor_ _ _)).
Qed.

Lemma state_contains_shr_loan_to (l : loc) (o : SS.state) :
  SSem.state_contains_shr_loan l o -> state_contains_shr_loan l (state_to o).
Proof.
  intro H; destruct H as [? ? fp v Happ Hs]; inversion Hs; subst.
  apply (SCSL _ _ (fp_to fp) (VShrLoan l (val_to v0))); [exact (fp_applies_to _ _ _ Happ) | constructor].
Qed.

(** * Writes *)

Lemma val_updates_to (dp : VPathsData.direct_path) (big w big' : SV.val) :
  vanilla.symbolic.operations.ValueOperations.val_updates dp big w big' ->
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
  - rewrite (vanilla.symbolic.operations.ValueOperations.val_updates_ty _ _ _ _ H).
    apply (VUnbor _ _ _ VPEpsilon _ l (val_to v) _ (val_to v')); [apply EntrySingle | exact IH | apply BorrowUpdSingle].
Qed.

Lemma state_set_va_to (va : SSemData.val_addr) (b : SV.val) (o o' : SS.state) :
  SSem.state_set_va va b o o' ->
  state_set_va (va_to va) (val_to b) (state_to o) (state_to o').
Proof.
  intro H; destruct H as [n v fr an an' ab Hlu | x v fr an ab | i v ahd atl a a' fr an ab0 ab1 Hlu];
    unfold state_to; simpl.
  - constructor; apply list_update_map; exact Hlu.
  - rewrite <- frame_set_to; constructor.
  - unfold ab0, ab1; rewrite !map_app; simpl.
    rewrite <- (length_map (map val_to) ahd).
    apply StateSetAbs; apply list_update_map; exact Hlu.
Qed.

Lemma state_updates_to (fp : SSemData.full_path) (o : SS.state) (w : SV.val) (o' : SS.state) :
  SSem.state_updates fp o w o' -> state_updates (fp_to fp) (state_to o) (val_to w) (state_to o').
Proof.
  intros [big [big' [Hg [Hup Hs]]]]; exists (val_to big), (val_to big'); unfold fp_to; simpl.
  rewrite state_get_va_to, Hg; split; [reflexivity |].
  split; [exact (val_updates_to _ _ _ _ Hup) | exact (state_set_va_to _ _ _ _ Hs)].
Qed.

(** * Reads *)

Lemma place_address_aux_to (o : SS.state) (pi : SSemData.full_path) (big : SV.val)
  (p : projection) (k : mode) (pi' : SSemData.full_path) :
  SSem.place_address_aux o pi big p k pi' ->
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

Lemma place_address_to (o : SS.state) (p : place) (k : mode) (pi : SSemData.full_path) :
  SSem.place_address o p k pi -> place_address (state_to o) p k (fp_to pi).
Proof.
  intros [big [Hg Haux]]; exists (val_to big); split.
  - rewrite state_get_to, Hg; reflexivity.
  - exact (place_address_aux_to _ _ _ _ _ _ Haux).
Qed.

Lemma read_at_to (o : SS.state) (p : place) (k : mode) (pi : SSemData.full_path) (v : SV.val) :
  SSem.read_at o p k pi v -> read_at (state_to o) p k (fp_to pi) (val_to v).
Proof.
  intros [Hpa Hv]; split; [exact (place_address_to _ _ _ _ Hpa) | exact (fp_applies_to _ _ _ Hv)].
Qed.

Lemma read_to (o : SS.state) (p : place) (v : SV.val) :
  SSem.read o p MImm v -> read (state_to o) p MImm (val_to v).
Proof. intros [pi Hra]; exists (fp_to pi); exact (read_at_to _ _ _ _ _ Hra). Qed.

Lemma read_write_to (o : SS.state) (p : place) (k : mode) (v w : SV.val) (o' : SS.state) :
  SSem.read_write o p k v w o' -> read_write (state_to o) p k (val_to v) (val_to w) (state_to o').
Proof.
  intros [pi [Hra Hup]]; exists (fp_to pi); split;
    [exact (read_at_to _ _ _ _ _ Hra) | exact (state_updates_to _ _ _ _ Hup)].
Qed.

(** * The borrow rules: [place_type] on a typed state *)

Lemma fp_applies_push (pi : SSemData.full_path) (o : SS.state) (big u : SV.val) (s : VPathsData.dp_segment) :
  SSem.fp_applies pi o big -> SP.dp_applies [s] big u -> SSem.fp_applies (SSem.push_backf s pi) o u.
Proof.
  intros Hb Hd; destruct pi as [va dp]; unfold SSem.push_backf, VPaths.push_back; simpl.
  apply SymSem.fp_applies_app; exists big; split; assumption.
Qed.

Lemma place_address_aux_type (Γ : loc -> Base.ty) (o : SS.state) (pi : SSemData.full_path)
  (big : SV.val) (p : projection) (k : mode) (pi' : SSemData.full_path) (v : SV.val) :
  VTyping.labels_typed Γ o ->
  SSem.place_address_aux o pi big p k pi' ->
  SSem.fp_applies pi o big -> SSem.fp_applies pi' o v ->
  projected_type (ty_to (SP.ty_of big)) p = Some (ty_to (SP.ty_of v)).
Proof.
  intros Ht H; revert v;
    induction H as [o pi big k | o pi u t p k pi' H IH | o pi u t p k pi' H IH
                    | o pi v0 v1 p k pi' H IH | o pi v0 v1 p k pi' H IH | o pi u p l pi' Hne H IH
                    | o pi u p k l pi' Hk H IH | o pi pi' u t p l pi'' Happ H IH];
    intros v Hbig Hv; cbn [projected_type SP.ty_of ty_to].
  - rewrite (SymSem.fp_applies_det _ _ _ _ Hbig Hv); reflexivity.
  - apply (IH Ht); [apply (fp_applies_push _ _ _ _ _ Hbig); constructor; constructor | exact Hv].
  - apply (IH Ht); [apply (fp_applies_push _ _ _ _ _ Hbig); constructor; constructor | exact Hv].
  - apply (IH Ht); [apply (fp_applies_push _ _ _ _ _ Hbig); constructor; constructor | exact Hv].
  - apply (IH Ht); [apply (fp_applies_push _ _ _ _ _ Hbig); constructor; constructor | exact Hv].
  - apply (IH Ht); [apply (fp_applies_push _ _ _ _ _ Hbig); constructor; constructor | exact Hv].
  - apply (IH Ht); [apply (fp_applies_push _ _ _ _ _ Hbig); constructor; constructor | exact Hv].
  - assert (E : t = SP.ty_of u).
    { pose proof (Ht _ (ex_intro _ pi Hbig)) as H1; pose proof (Ht _ (ex_intro _ pi' Happ)) as H2.
      simpl in H1, H2; congruence. }
    rewrite E; exact (IH Ht v Happ Hv).
Qed.

Lemma place_type_to (Γ : loc -> Base.ty) (o : SS.state) (p : place) (k : mode)
  (pi : SSemData.full_path) (v : SV.val) :
  VTyping.labels_typed Γ o -> SSem.read_at o p k pi v ->
  place_type (state_to o) p = Some (ty_to (SP.ty_of v)).
Proof.
  intros Ht [[big [Hget Haux]] Hv]; unfold place_type; rewrite state_get_to, Hget, ty_of_val_to.
  apply (place_address_aux_type Γ o _ big _ k pi v Ht Haux); [| exact Hv].
  exists big; split; [simpl; rewrite <- Hget; reflexivity | constructor].
Qed.

(** * Operands, borrows and assignments *)

Lemma op_evals_to (o : SS.state) (op : Base.op) (v : SV.val) (o' : SS.state) :
  SSem.op_evals o op v o' -> op_evals (state_to o) (op_to op) (val_to v) (state_to o').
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

Lemma shr_borrow_at_to (pi : SSemData.full_path) (v : SV.val) (o : SS.state) (l : loc) (o' : SS.state) :
  SSem.shr_borrow_at pi v o l o' -> shr_borrow_at (fp_to pi) (val_to v) (state_to o) l (state_to o').
Proof.
  intro H; destruct H as [pi l0 v0 o | pi v l o o' Hna Hns Hfresh Hup | pi v l o r i dp2 lk vk Hr Hns Hfresh Hsnd Happ].
  - apply ShrBorrowReuse.
  - destruct pi as [va dp]; simpl in Hna; apply ShrBorrowWrap.
    + intros r i; destruct va as [x | n | r' i']; simpl; try discriminate.
      intro E; injection E as -> ->; exact (Hna _ _ eq_refl).
    + intros l0 v0 E; destruct (val_to_shr_loan _ _ _ E) as [w' [Ew _]]; exact (Hns _ _ Ew).
    + exact (not_state_contains_loc_to _ _ Hfresh).
    + exact (state_updates_to _ _ _ _ Hup).
  - destruct pi as [va dp]; simpl in Hr, Hsnd, Happ; subst va dp.
    pose proof (ShrBorrowAbs (fp_to (SSemData.InAbs r i, VPathsData.PiUnloan :: dp2)) (val_to v) l (state_to o)
                  r i (dp_to dp2) lk (val_to vk)) as HS.
    rewrite !ty_of_val_to, <- sym_of_to in HS.
    apply HS.
    + reflexivity.
    + intros l0 v0 E; destruct (val_to_shr_loan _ _ _ E) as [w' [Ew _]]; exact (Hns _ _ Ew).
    + exact (not_state_contains_loc_to _ _ Hfresh).
    + reflexivity.
    + exact (fp_applies_to (SSemData.InAbs r i, []) _ _ Happ).
Qed.

Lemma rv_evals_to (Γ : loc -> Base.ty) (o : SS.state) (r : Base.rv) (v : SV.val) (o' : SS.state) :
  VTyping.labels_typed Γ o ->
  SSem.rv_evals o r v o' -> rv_evals (state_to o) (rv_to r) (val_to v) (state_to o').
Proof.
  intros Ht H; destruct H as [oA op v oB Hop | oA oB p v l Hrw Hnb Hnl Hfresh | oA oB p pi v l Hra Hnb Hnl Hsb]; simpl.
  - constructor; exact (op_evals_to _ _ _ _ Hop).
  - apply (EBorrow _ _ _ _ _ (SingleBorrow VPEpsilon (BMut l (val_to v)))).
    + destruct Hrw as [pi [Hra _]]; rewrite (place_type_to _ _ _ _ _ _ Ht Hra); reflexivity.
    + eexists; reflexivity.
    + apply BorrowSingle; simpl; rewrite projection_compose_nil, <- surjective_pairing.
      apply MutBorrowAt; [| exact (no_bottoms_to _ Hnb) | exact (no_loans_to _ Hnl) | exact (not_state_contains_loc_to _ _ Hfresh)].
      rewrite ty_of_val_to; exact (read_write_to _ _ _ _ _ _ Hrw).
  - apply (EBorrow _ _ _ _ _ (SingleBorrow VPEpsilon (BShared l (ty_to (SP.ty_of v))))).
    + rewrite (place_type_to _ _ _ _ _ _ Ht Hra); reflexivity.
    + eexists; reflexivity.
    + apply BorrowSingle; simpl; rewrite projection_compose_nil, <- surjective_pairing.
      pose proof (SharedBorrowAt (state_to oA) (state_to oB) p (fp_to pi) (val_to v) l) as HS.
      rewrite ty_of_val_to in HS.
      apply HS; [exact (read_at_to _ _ _ _ _ Hra) | exact (no_bottoms_to _ Hnb)
                 | exact (no_mut_loans_to _ Hnl) | exact (shr_borrow_at_to _ _ _ _ _ Hsb)].
Qed.

Lemma assign_val_evals_to (o : SS.state) (p : place) (v : SV.val) (o' : SS.state) :
  SSem.assign_val_evals o p v o' -> assign_val_evals (state_to o) p (val_to v) (state_to o').
Proof.
  intro H; destruct H as [o v p vp o'' Hrw Hol].
  change (state_to (SSem.push_anon vp o'')) with (push_anon (val_to vp) (state_to o'')).
  constructor; [exact (read_write_to _ _ _ _ _ _ Hrw) |].
  unfold has_outer_loan; rewrite has_outer_loan_b_to; exact Hol.
Qed.

Lemma assign_evals_to (o : SS.state) (p : place) (r : Base.rv) (o' : SS.state) :
  VTyping.well_typed o ->
  SSem.assign_evals o p r o' -> assign_evals (state_to o) p (rv_to r) (state_to o').
Proof.
  intros [Γ Ht] H; destruct H as [o r v o1 p o' Hrv Hav].
  apply (AssignEvals _ _ (val_to v) (state_to o1));
    [exact (rv_evals_to _ _ _ _ _ Ht Hrv) | exact (assign_val_evals_to _ _ _ _ Hav)].
Qed.

(** * Reorganisation *)

Lemma end_elem_to (e e' : SV.val) : vanilla.symbolic.operations.ValueOperations.end_elem e e' -> end_elem (val_to e) (val_to e').
Proof.
  intro H; destruct H as [l t | l v Hnl]; simpl.
  - apply EndElemBorrow, EndElemShr.
  - rewrite SVP.ty_of_sym_of, sym_of_to, <- ty_of_val_to.
    apply EndElemBorrow, EndElemMut, no_locs_to, Hnl.
Qed.

Lemma end_abstraction_to (a res : SS.region_abs) :
  SSem.end_abstraction a res -> end_abstraction (map val_to a) (map val_to res).
Proof. induction 1; simpl; constructor; [apply end_elem_to; assumption | assumption]. Qed.

Lemma give_back_abs_to (FR : SS.frame) (an : list SV.val) (abs_hd abs_tl : list SS.region_abs)
  (a_hd a_tl : list SV.val) (e v : SV.val) :
  SP.val_has_no_locs v ->
  give_back (fp_to (SSemData.InAbs (length abs_hd) (length a_hd), [])) (val_to e)
    (state_to {| SS.vars := FR; SS.anons := an; SS.abs := abs_hd ++ [a_hd ++ [e] ++ a_tl] ++ abs_tl |})
    (val_to v)
    (state_to {| SS.vars := FR; SS.anons := an; SS.abs := abs_hd ++ [a_hd ++ a_tl] ++ abs_tl |}).
Proof.
  intro Hnl.
  pose proof (GiveBackAbs (val_to v) (val_to e) (frame_to FR) (map val_to an) (map (map val_to) abs_hd)
                (map val_to a_hd) (map val_to a_tl) (map (map val_to) abs_tl) (no_locs_to _ Hnl)) as H.
  rewrite !length_map in H.
  unfold state_to, fp_to; simpl; rewrite !map_app; simpl; rewrite !map_app; exact H.
Qed.

Lemma give_back_to (fp : SSemData.full_path) (w : SV.val) (o : SS.state) (v : SV.val) (o' : SS.state) :
  SSem.give_back fp w o v o' -> give_back (fp_to fp) (val_to w) (state_to o) (val_to v) (state_to o').
Proof.
  destruct 1 as [fp w o v o' Hnabs Hw Hup | v e FR an abs_hd a_hd a_tl abs_tl Hnl].
  - exact (GiveBackInPlace _ _ _ _ _ (not_fp_inside_region_abs_to _ Hnabs) (fp_applies_to _ _ _ Hw)
             (state_updates_to _ _ _ _ Hup)).
  - exact (give_back_abs_to _ _ _ _ _ _ _ _ Hnl).
Qed.

(** Ending a full-view reference is two views steps: the entry dies, then
    the dead reference becomes its bottom. *)
Lemma end_full_ref (o : SS.state) (fp : SSemData.full_path) (k : tyref_mode) (t : Base.ty)
  (ov1 : state) (o' : SS.state) :
  (forall om,
     state_updates (fp_to fp) ov1 (VBorrow (ty_to t) (SingleBorrow VPEpsilon (BDead k))) om ->
     env_reorg (state_to o) om) ->
  state_updates (fp_to fp) ov1 (val_to (SV.VBot (Base.TRef k t))) (state_to o') ->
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

Lemma env_reorg_to (o o' : SS.state) :
  SSem.env_reorg o o' -> clos_refl_trans _ env_reorg (state_to o) (state_to o').
Proof.
  intro H; destruct H as [l v fp o o' Hnb Hg
                          | o o' fp l t Hin Hnabs Hb Hloan Hu
                          | o o1 o2 fp owner l v t Hin Hnabs Hb Hnl Hu Hg Hty
                          | a res abs_hd abs_tl an fr He].
  - (* ReorgEndShrLoan *)
    apply rt_step; apply (ReorgEndShrLoan l (val_to v) (fp_to fp)).
    + exact (not_state_contains_shr_bor_to _ _ Hnb).
    + exact (give_back_to _ _ _ _ _ Hg).
  - (* ReorgEndShrBor *)
    apply (end_full_ref o fp TShr t (state_to o)).
    + intros om Hom.
      apply (ReorgEndShrEntry _ _ (fea_of (fp_to fp) VPEpsilon) l (ty_to t));
        try rewrite fea_path_of.
      * exact (not_fp_inside_borrowed_val_to _ Hin).
      * exact (not_fp_inside_region_abs_to _ Hnabs).
      * exact (fea_applies_at _ _ _ _ _ _ (fp_applies_to _ _ _ Hb) (EntrySingle _ _)).
      * exact (state_contains_shr_loan_to _ _ Hloan).
      * exact (state_updates_entry_at _ _ _ _ _ _ _ _ (fp_applies_to _ _ _ Hb) (BorrowUpdSingle _ _ _) Hom).
    + exact (state_updates_to _ _ _ _ Hu).
  - (* ReorgEndMutBor *)
    pose proof (state_updates_to _ _ _ _ Hu) as Hu'.
    pose proof (give_back_to _ _ _ _ _ Hg) as Hg'.
    pose proof (bot_loan_disjoint _ _ _ _ _ _ (state_updates_applies _ _ _ _ Hu') (give_back_applies _ _ _ _ _ Hg')) as Hd.
    pose proof (not_fp_inside_region_abs_to _ Hnabs) as Hna.
    pose proof (fp_applies_to _ _ _ Hb) as Hf.
    destruct (state_updates_exists (fp_to fp) (state_to o) _
                (VBorrow (ty_to (SP.ty_of v)) (SingleBorrow VPEpsilon (BDead TMut))) Hf eq_refl) as [oA HuA].
    destruct (updates_give_back_comm _ _ _ _ _ _ _ _ Hd Hna (state_updates_overwrite _ _ _ _ _ _ HuA Hu') Hg')
      as (oB & HgB & HuB).
    apply rt_trans with oB; apply rt_step.
    + apply (ReorgEndMutEntry _ oA _ (fea_of (fp_to fp) VPEpsilon) (fp_to owner)
               l (val_to v) (ty_to t)); try rewrite fea_path_of.
      * exact (not_fp_inside_borrowed_val_to _ Hin).
      * exact Hna.
      * exact (fea_applies_at _ _ _ _ _ _ Hf (EntrySingle _ _)).
      * exact (no_loans_to _ Hnl).
      * exact (state_updates_entry_at _ _ _ _ _ _ _ _ Hf (BorrowUpdSingle _ _ _) HuA).
      * exact HgB.
    + apply (ReorgDropDead _ _ (fp_to fp) (ty_to (SP.ty_of v)) (SingleBorrow VPEpsilon (BDead TMut))).
      * exact (give_back_disjoint _ _ _ _ _ _ _ Hd Hna HgB (state_updates_applies _ _ _ _ HuA)).
      * reflexivity.
      * exact HuB.
  - (* ReorgEndAbstraction *)
    apply rt_step.
    pose proof (ReorgEndAbstraction (map val_to a) (map val_to res) (map (map val_to) abs_hd)
                  (map (map val_to) abs_tl) (map val_to an) (frame_to fr) (end_abstraction_to _ _ He)) as H.
    unfold state_to; simpl; rewrite !map_app; exact H.
Qed.

(** * Calls *)

Lemma proj_input_to (v : SV.val) (a : list SV.val) :
  SSem.proj_input v a -> proj_input (val_to v) (map val_to a).
Proof.
  induction 1 as [v Hn | v0 a0 v1 a1 Hc H0 IH0 H1 IH1 | l v Hn | t l Hn]; simpl.
  - apply ProjInputIgnore; rewrite ty_of_val_to, contains_ref_to; exact Hn.
  - rewrite map_app; apply ProjInputPair; [| exact IH0 | exact IH1].
    pose proof (ty_of_val_to (SV.VPair v0 v1)) as E; cbn [val_to] in E; rewrite E, contains_ref_to; exact Hc.
  - apply (ProjInputBorrow _ (SingleBorrow VPEpsilon (BMut l (val_to v)))); apply ProjInputSingle.
    rewrite <- ty_of_val_to; apply ProjInputMut; rewrite ty_of_val_to; rewrite contains_ref_to; exact Hn.
  - apply (ProjInputBorrow _ (SingleBorrow VPEpsilon (BShared l (ty_to t)))); apply ProjInputSingle.
    apply ProjInputShared; rewrite contains_ref_to; exact Hn.
Qed.

Lemma out_contains_loc_of_to (l : loc) (v : SV.val) (a : list SV.val) :
  val_contains_loc l (val_to v) \/ abs_contains_loc l (map val_to a) -> SP.val_contains_loc l v \/ SSem.abs_contains_loc l a.
Proof.
  intros [H | [e [He H]]]; [left; exact (val_contains_loc_of_to _ _ H) | right].
  apply in_map_iff in He; destruct He as [e0 [<- He0]].
  exists e0; split; [exact He0 | exact (val_contains_loc_of_to _ _ H)].
Qed.

Lemma proj_output_to (t : Base.ty) (v : SV.val) (a : list SV.val) :
  SSem.proj_output t v a -> proj_output (ty_to t) (val_to v) (map val_to a).
Proof.
  induction 1 as [t Hn | t0 t1 v0 v1 a0 a1 Hc H0 IH0 H1 IH1 Hd | t l Hn | t l Hn]; simpl.
  - rewrite sym_of_to; apply ProjOutputSymbolic; rewrite contains_ref_to; exact Hn.
  - rewrite map_app; apply ProjOutputPair; [rewrite <- contains_ref_to in Hc; exact Hc | exact IH0 | exact IH1 |].
    intros l H C; exact (Hd l (out_contains_loc_of_to _ _ _ H) (out_contains_loc_of_to _ _ _ C)).
  - rewrite sym_of_to.
    apply (ProjOutputBorrow (ty_to t) (SingleView VPEpsilon TShr) (SingleBorrow VPEpsilon (BShared l (ty_to t)))).
    apply (ProjOutputSingle _ VPEpsilon TShr (ty_to t)); [reflexivity |].
    apply ProjOutputShared; rewrite contains_ref_to; exact Hn.
  - rewrite SVP.ty_of_sym_of, sym_of_to.
    apply (ProjOutputBorrow (ty_to t) (SingleView VPEpsilon TMut) (SingleBorrow VPEpsilon (BMut l (sym_of (ty_to t))))).
    apply (ProjOutputSingle _ VPEpsilon TMut (ty_to t)); [reflexivity |].
    apply ProjOutputMut; rewrite contains_ref_to; exact Hn.
Qed.

Lemma inst_sig_to (o : SS.state) (v : SV.val) (t_out : Base.ty) (a : list SV.val) (v_out : SV.val) :
  SSem.inst_sig o v t_out a v_out ->
  inst_sig (state_to o) (val_to v) (ty_to t_out) (map val_to a) (val_to v_out).
Proof.
  intro H; destruct H as [o v t_out a_in v_out a_outs Hin Hout Hfresh]; rewrite map_app.
  apply InstSig.
  - exact (proj_input_to _ _ Hin).
  - exact (proj_output_to _ _ _ Hout).
  - intros l Hl; apply not_state_contains_loc_to, Hfresh, out_contains_loc_of_to, Hl.
Qed.

Lemma call_evals_to (pr : Base.program) (o : SS.state) (p : place) (f : fn) (op : Base.op) (o' : SS.state) :
  SSem.call_evals pr o p f op o' ->
  call_evals (program_to pr) (state_to o) p f (op_to op) (state_to o').
Proof.
  intros [t [ys [t_ret [body [Hin [op_v [o1 [Hop [Hty [a_sigs [v_out [Hsig Hav]]]]]]]]]]]].
  exists (ty_to t), (ty_to ys), (ty_to t_ret), (stmt_to body); split.
  - exact (in_map (fun fd => (fst fd, FromVanilla.fndecl_to (snd fd))) _ _ Hin).
  - exists (val_to op_v), (state_to o1); split; [exact (op_evals_to _ _ _ _ Hop) |].
    split; [unfold val_ty, SP.val_ty in *; rewrite ty_of_val_to, Hty; reflexivity |].
    exists (map val_to a_sigs), (val_to v_out); split; [exact (inst_sig_to _ _ _ _ _ Hsig) |].
    change (push_abs (map val_to a_sigs) (state_to o1)) with (state_to (SSem.push_abs a_sigs o1)).
    exact (assign_val_evals_to _ _ _ _ Hav).
Qed.

(** * The run *)

(** Backward compatibility of the symbolic semantics: every vanilla symbolic
    run from a [well_typed] state is a views run of the translation, with
    the translated results.  The hypothesis is as for the concrete
    semantics: the views borrow rule types a reference by [place_type]
    (proofs/views/spec/ConcreteTyping.v). *)
Theorem backward_compatible :
  forall pr o s res,
  VTyping.well_typed o ->
  SSem.stmt_evals pr o s res ->
  stmt_evals (program_to pr) (state_to o) (stmt_to s) (res_to res).
Proof.
  intros pr o s res Hw H.
  revert Hw.
  apply (SymSem.stmt_evals_easy_induction pr
           (fun o s res => VTyping.well_typed o ->
              stmt_evals (program_to pr) (state_to o) (stmt_to s) (res_to res)));
    try exact H; clear o s res H.
  - (* EReturn *) intros o _; apply EReturn.
  - (* EPanic *) intros o _; apply EPanic.
  - (* ESeq *)
    intros o s0 s1 s0_res sis Hs0 IH0 Hlift IHl Hw.
    simpl; rewrite res_to_app, res_to_concat, <- non_unit_to.
    apply ESeq; [exact (IH0 Hw) |].
    rewrite unit_states_to; apply lifted_to.
    pose proof (forall_unit_states _ _ (VT.stmt_evals_typed _ _ _ _ Hw Hs0)) as Hall.
    clear - IHl Hall; induction IHl as [| oi si os sis Hi _ IH]; constructor.
    + inversion Hall; subst; exact (Hi ltac:(assumption)).
    + inversion Hall; subst; apply IH; assumption.
  - (* EAssign *)
    intros o p rv o' Ha Hw; simpl; apply EAssign; exact (assign_evals_to _ _ _ _ Hw Ha).
  - (* EMatchSymbolic *)
    intros o o0 o1 p pi pi' v pr' l stm0 stm1 t0 t1 s0 s1 Hra Hv Hu0 Hu1 _ IH0 _ IH1 Hw.
    simpl; rewrite res_to_app.
    pose proof (SVP.no_locs_left_of _ t1 (SVP.sym_of_no_locs t0)) as Hn0.
    pose proof (SVP.no_locs_right_of _ t0 (SVP.sym_of_no_locs t1)) as Hn1.
    apply (EMatchSymbolic _ (state_to o0) (state_to o1) p (fp_to pi) (fp_to pi') (val_to v) _ l _ _ (ty_to t0) (ty_to t1)).
    + exact (read_at_to _ _ _ _ _ Hra).
    + destruct Hv as [[-> ->] | [-> ->]]; [left | right]; split; try reflexivity.
      rewrite push_backf_unloan_to; reflexivity.
    + pose proof (state_updates_to _ _ _ _ Hu0) as H0'; simpl in H0'; rewrite sym_of_to in H0'; exact H0'.
    + pose proof (state_updates_to _ _ _ _ Hu1) as H1'; simpl in H1'; rewrite sym_of_to in H1'; exact H1'.
    + exact (IH0 (VT.state_updates_no_locs_typed _ _ _ _ Hw Hn0 Hu0)).
    + exact (IH1 (VT.state_updates_no_locs_typed _ _ _ _ Hw Hn1 Hu1)).
  - (* EMatchLeft *)
    intros o p l v v' t s1 s2 res Hr Hv _ IH Hw; simpl.
    apply (EMatchLeft _ _ _ l (val_to v) (val_to v') _ _ _ (ty_to t)); [exact (read_to _ _ _ Hr) | | exact (IH Hw)].
    destruct Hv as [-> | ->]; [left | right]; reflexivity.
  - (* EMatchRight *)
    intros o p l v v' t s1 s2 res Hr Hv _ IH Hw; simpl.
    apply (EMatchRight _ _ _ l (val_to v) (val_to v') _ _ _ (ty_to t)); [exact (read_to _ _ _ Hr) | | exact (IH Hw)].
    destruct Hv as [-> | ->]; [left | right]; reflexivity.
  - (* EReorg *)
    intros o0 o1 s res Hre _ IH Hw.
    apply (reorgs_eval _ _ (state_to o1)); [exact (env_reorg_to _ _ Hre) |].
    exact (IH (VT.env_reorg_typed _ _ Hw Hre)).
  - (* ECall *)
    intros o p f op o' Hc _; simpl; apply ECall; exact (call_evals_to _ _ _ _ _ _ Hc).
  - (* ENil *) intros o _; apply ENil.
Qed.
