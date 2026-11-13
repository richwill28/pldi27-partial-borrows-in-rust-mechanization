(*! The symbolic steps are LLBC+ steps of [sharp_to_combined]: the two
    semantics state their reads, writes, borrows and reorganisations alike,
    over different state records. *)

From Stdlib Require Import List Relations.Relation_Operators.
Require Import Mechanization.semantics.common.data.Base Mechanization.semantics.common.operations.CommonOperations.
Require Import Mechanization.syntax.vanilla.Syntax Mechanization.semantics.common.operations.CommonOperations Mechanization.semantics.vanilla.common.operations.VanillaOperations.
Require Import Mechanization.semantics.vanilla.common.operations.VanillaOperations.
Require Import Mechanization.semantics.vanilla.combined.data.State Mechanization.semantics.vanilla.combined.PlusSemantics.
Require Import Mechanization.semantics.vanilla.symbolic.data.Values.
Require Import Mechanization.semantics.vanilla.symbolic.operations.ValueOperations.
Require Import Mechanization.semantics.vanilla.combined.PlusSemantics.
Require Import Mechanization.proofs.vanilla.spec.Translation.
Require Mechanization.semantics.vanilla.symbolic.SymbolicSemantics.
Module Sym := Mechanization.semantics.vanilla.symbolic.SymbolicSemantics.
Module SymData := Mechanization.semantics.vanilla.symbolic.data.SemanticsData.
Import ListNotations.

Definition sym_va_to_combined (va : SymData.val_addr) : val_addr :=
  match va with
  | SymData.Var x => Inframes 0 x
  | SymData.Anon n => Inanons n
  | SymData.InAbs r i => InAbs r i
  end.

Definition sym_fp_to_combined (fp : SymData.full_path) : full_path :=
  (sym_va_to_combined (fst fp), snd fp).

Lemma get_va_to va o :
  state_get_va (sym_va_to_combined va) (sharp_to_combined o) = SymStateP.state_get_va va o.
Proof. destruct va as [x | n | r i]; [destruct x | |]; reflexivity. Qed.

Lemma state_get_to x o : state_get x (sharp_to_combined o) = Some (SymStateP.state_get x o).
Proof. destruct x; reflexivity. Qed.

Lemma get_va_of va o v :
  state_get_va va (sharp_to_combined o) = Some v ->
  exists va', va = sym_va_to_combined va' /\ SymStateP.state_get_va va' o = Some v.
Proof.
  destruct va as [[|n] x | n | r i]; intro Hg.
  - exists (SymData.Var x); split; [reflexivity |].
    rewrite <- get_va_to; exact Hg.
  - destruct n; discriminate Hg.
  - exists (SymData.Anon n); split; [reflexivity | exact Hg].
  - exists (SymData.InAbs r i); split; [reflexivity | exact Hg].
Qed.

Lemma fp_applies_to pi o v :
  SymStateP.fp_applies pi o v -> fp_applies (sym_fp_to_combined pi) (sharp_to_combined o) v.
Proof. intros [bv [Hg Hd]]; exists bv; split; [exact (eq_trans (get_va_to _ _) Hg) | exact Hd]. Qed.

Lemma fp_applies_of pi o v :
  fp_applies pi (sharp_to_combined o) v -> exists pi', SymStateP.fp_applies pi' o v.
Proof.
  intros [bv [Hg Hd]]; destruct (get_va_of _ _ _ Hg) as [va' [_ Hg']].
  exists (va', snd pi), bv; split; assumption.
Qed.

Lemma state_contains_loc_of l o :
  state_contains_loc l (sharp_to_combined o) -> SymStateP.state_contains_loc l o.
Proof.
  inversion 1 as [? ? fp v Hfp Hib]; subst.
  destruct (fp_applies_of _ _ _ Hfp) as [pi' Hpi']; econstructor; eassumption.
Qed.

Lemma state_contains_shr_bor_of l o :
  state_contains_shr_bor l (sharp_to_combined o) -> SymStateP.state_contains_shr_bor l o.
Proof.
  inversion 1 as [? ? fp v Hfp Hib]; subst.
  destruct (fp_applies_of _ _ _ Hfp) as [pi' Hpi']; econstructor; eassumption.
Qed.

Lemma state_contains_shr_loan_to l o :
  SymStateP.state_contains_shr_loan l o -> state_contains_shr_loan l (sharp_to_combined o).
Proof. inversion 1; subst; econstructor; [apply fp_applies_to; eassumption | eassumption]. Qed.

Lemma fp_inside_region_abs_of fp :
  fp_inside_region_abs (sym_fp_to_combined fp) -> Sym.fp_inside_region_abs fp.
Proof.
  intros (r & i & E); exists r, i; destruct fp as [[x | n | r' i'] dp]; simpl in E;
    inversion E; reflexivity.
Qed.

Lemma state_set_va_to va v o o' :
  SymStateP.state_set_va va v o o' ->
  state_set_va (sym_va_to_combined va) v (sharp_to_combined o) (sharp_to_combined o').
Proof.
  destruct va; inversion 1; subst.
  - eapply StateSetFrames; [reflexivity |].
    eapply LUpd with (l_hd := []) (l_tl := []); [reflexivity | | reflexivity].
    destruct frame, v0; reflexivity.
  - constructor; assumption.
  - subst abs_before abs_after; constructor; assumption.
Qed.

Lemma state_updates_to pi o w o' :
  Sym.state_updates pi o w o' -> state_updates (sym_fp_to_combined pi) (sharp_to_combined o) w (sharp_to_combined o').
Proof.
  intros (bv & bv' & Hg & Hu & Hs); exists bv, bv'; split; [exact (eq_trans (get_va_to _ _) Hg) |].
  split; [exact Hu | apply state_set_va_to; exact Hs].
Qed.

Lemma place_address_aux_to o pi v p k pi' :
  Sym.place_address_aux o pi v p k pi' ->
  place_address_aux (sharp_to_combined o) (sym_fp_to_combined pi) v p k (sym_fp_to_combined pi').
Proof.
  induction 1; try solve [econstructor; eauto].
  econstructor; [| eassumption]; apply fp_applies_to; assumption.
Qed.

Lemma read_at_to o p k pi v :
  Sym.read_at o p k pi v -> read_at (sharp_to_combined o) p k (sym_fp_to_combined pi) v.
Proof.
  intros [[bv [Hg Hpa]] Hfp]; split; [| apply fp_applies_to; exact Hfp].
  exists bv; split; [rewrite state_get_to, Hg; reflexivity |].
  exact (place_address_aux_to _ _ _ _ _ _ Hpa).
Qed.

Lemma read_to o p k v : Sym.read o p k v -> read (sharp_to_combined o) p k v.
Proof. intros [pi H]; exists (sym_fp_to_combined pi); apply read_at_to; exact H. Qed.

Lemma read_write_to o p k v w o' :
  Sym.read_write o p k v w o' -> read_write (sharp_to_combined o) p k v w (sharp_to_combined o').
Proof.
  intros [pi [Hr Hu]]; exists (sym_fp_to_combined pi).
  split; [apply read_at_to; exact Hr | apply state_updates_to; exact Hu].
Qed.

Lemma op_evals_to o op v o' :
  Sym.op_evals o op v o' -> op_evals (sharp_to_combined o) op v (sharp_to_combined o').
Proof. induction 1; econstructor; eauto using read_write_to. Qed.

Lemma shr_borrow_at_to pi v o l o' :
  Sym.shr_borrow_at pi v o l o' ->
  shr_borrow_at (sym_fp_to_combined pi) v (sharp_to_combined o) l (sharp_to_combined o').
Proof.
  destruct 1 as [pi l0 v0 o | pi v l o o' Habs Hnl Hf Hup | pi v l o r i dp2 lk vk Habs Hnl Hf Hsplit Hlk].
  - apply ShrBorrowReuse.
  - apply ShrBorrowWrap.
    + intros r i E; destruct pi as [[x | n | r' i'] dp]; simpl in E; try discriminate E.
      injection E as -> ->; exact (Habs _ _ eq_refl).
    + exact Hnl.
    + intro Hc; apply Hf, state_contains_loc_of; exact Hc.
    + apply state_updates_to; exact Hup.
  - change (sharp_to_combined (SymStateP.push_abs ?a o)) with (push_abs a (sharp_to_combined o)).
    apply ShrBorrowAbs with (r := r) (i := i) (dp2 := dp2).
    + destruct pi as [[x | n | r' i'] dp]; simpl in Habs |- *; try discriminate Habs.
      injection Habs as -> ->; reflexivity.
    + exact Hnl.
    + intro Hc; apply Hf, state_contains_loc_of; exact Hc.
    + exact Hsplit.
    + exact (fp_applies_to (fst pi, []) _ _ Hlk).
Qed.

Lemma rv_evals_to o rv v o' :
  Sym.rv_evals o rv v o' -> rv_evals (sharp_to_combined o) rv v (sharp_to_combined o').
Proof.
  destruct 1.
  - apply EOp, op_evals_to; assumption.
  - apply EMutBorrow; [apply read_write_to; assumption | assumption | assumption | intro Hc; apply state_contains_loc_of in Hc; auto].
  - eapply EShrBorrow; [apply read_at_to | | | apply shr_borrow_at_to]; eassumption.
Qed.

Lemma assign_val_evals_to o p v o' :
  Sym.assign_val_evals o p v o' -> assign_val_evals (sharp_to_combined o) p v (sharp_to_combined o').
Proof.
  inversion 1; subst.
  eapply AssignValEvals; [apply read_write_to; eassumption | eassumption | reflexivity].
Qed.

Lemma assign_sym_then_plus o p rv o' :
  Sym.assign_evals o p rv o' -> assign_evals (sharp_to_combined o) p rv (sharp_to_combined o').
Proof.
  inversion 1; subst.
  eapply AssignEvals; [apply rv_evals_to; eassumption | apply assign_val_evals_to; eassumption].
Qed.

Lemma give_back_to fp w o v o' :
  Sym.give_back fp w o v o' -> give_back (sym_fp_to_combined fp) w (sharp_to_combined o) v (sharp_to_combined o').
Proof.
  destruct 1 as [fp w o v o' Hin Hw Hu | v e FR anons' abs_hd a_hd a_tl abs_tl Hv].
  - apply GiveBackInPlace; [intro Hc; apply Hin, fp_inside_region_abs_of; exact Hc | apply fp_applies_to; exact Hw
                           | apply state_updates_to; exact Hu].
  - apply GiveBackAbs; exact Hv.
Qed.

Lemma reorg_sym_then_plus o o' :
  Sym.env_reorg o o' -> env_reorg (sharp_to_combined o) (sharp_to_combined o').
Proof.
  destruct 1.
  - eapply ReorgEndShrLoan; [intro Hc; apply H, state_contains_shr_bor_of; exact Hc
                            | apply give_back_to; exact H0].
  - eapply ReorgEndShrBor with (fp := sym_fp_to_combined fp);
      [exact H | intro Hc; apply H0, fp_inside_region_abs_of; exact Hc | apply fp_applies_to; exact H1
      | apply state_contains_shr_loan_to; exact H2 | apply state_updates_to; exact H3].
  - eapply ReorgEndMutBor with (fp := sym_fp_to_combined fp) (owner := sym_fp_to_combined owner);
      [exact H | intro Hc; apply H0, fp_inside_region_abs_of; exact Hc | apply fp_applies_to; exact H1
      | exact H2
      | apply state_updates_to; exact H3 | apply give_back_to; exact H4 | exact H5].
  - apply ReorgEndAbstraction; exact H.
Qed.

Lemma match_sym_then_plus o o0 o1 p pi pi' v l t0 t1 :
  Sym.read_at o p MImm pi v ->
  (v = VSymbolic (TSum t0 t1) /\ pi' = pi \/
   v = VShrLoan l (VSymbolic (TSum t0 t1)) /\ pi' = SymStateP.push_backf PiUnloan pi) ->
  Sym.state_updates pi' o (VLeft (sym_of t0) t1) o0 ->
  Sym.state_updates pi' o (VRight t0 (sym_of t1)) o1 ->
  exists pip pip',
    read_at (sharp_to_combined o) p MImm pip v /\
    (v = VSymbolic (TSum t0 t1) /\ pip' = pip \/
     v = VShrLoan l (VSymbolic (TSum t0 t1)) /\ pip' = push_backf PiUnloan pip) /\
    state_updates pip' (sharp_to_combined o) (VLeft (sym_of t0) t1) (sharp_to_combined o0) /\
    state_updates pip' (sharp_to_combined o) (VRight t0 (sym_of t1)) (sharp_to_combined o1).
Proof.
  intros Hr Hv H0 H1; exists (sym_fp_to_combined pi), (sym_fp_to_combined pi').
  split; [apply read_at_to; exact Hr |].
  split; [destruct Hv as [[-> ->] | [-> ->]]; [left | right]; split; reflexivity |].
  split; apply state_updates_to; assumption.
Qed.

Lemma state_contains_to v o : Sym.state_contains v o -> state_contains v (sharp_to_combined o).
Proof. intros [fp H]; exists (sym_fp_to_combined fp); apply fp_applies_to; exact H. Qed.

Lemma abs_covers_to o a l : Sym.abs_covers o a l -> abs_covers (sharp_to_combined o) a l.
Proof. intros [l0 t v Hin Hc Hli]; exact (CoversUnder _ _ _ l0 t v Hin (state_contains_to _ _ Hc) Hli). Qed.

Lemma replace_values_at_to fps olds news o o' :
  Sym.replace_values_at fps olds news o o' ->
  replace_values_at (map sym_fp_to_combined fps) olds news (sharp_to_combined o) (sharp_to_combined o').
Proof.
  induction 1; simpl; econstructor;
    [exact IHreplace_values_at | apply fp_applies_to | apply state_updates_to]; eassumption.
Qed.

Lemma fp_inside_region_abs_to fp : Sym.fp_inside_region_abs fp -> fp_inside_region_abs (sym_fp_to_combined fp).
Proof. intros (r & i & E); exists r, i; destruct fp as [va dp]; simpl in *; subst; reflexivity. Qed.

Lemma le_sharp_to o o' : Sym.le_sharp o o' -> le_sharp (sharp_to_combined o) (sharp_to_combined o').
Proof.
  induction 1 as [o o' H | o | o o1 o' _ IH1 _ IH2]; [apply rt_step | apply rt_refl | exact (rt_trans _ _ _ _ _ IH1 IH2)].
  destruct H as
    [ frame v anons' abs' a Hto
    | fp v ov os Hfp Hup Hnl Hnb Hni Hnp
    | fp ov ob v Hfp Hup Hnol Hnin Hnp
    | frame anons' abs_tl a0 a1 a Hm
    | l0 l1 fp v ob0 ob1 Hfresh Hfp Hup
    | o o' fp l v Hin Hgb Hno
    | n l0 l1 v o o' Hfresh Hnb Hnml Hnbor Hc [fps Hrv]
    | frame anons' abs1 abs2 Hp
    | frame anons' a a' abs_tl Hp
    | frame anons1 anons2 abs' Hp
    | frame anons' abs_tl a l t Hcov ].
  - apply LeToAbs, Hto.
  - apply (LeToSymbolic (sym_fp_to_combined fp) v); try assumption;
      [apply fp_applies_to | apply state_updates_to]; assumption.
  - change (sharp_to_combined (Sym.push_anon v ob)) with (push_anon v (sharp_to_combined ob)).
    apply (LeMoveValue (sym_fp_to_combined fp) _ (sharp_to_combined ob) v);
      [apply fp_applies_to; exact Hfp | apply state_updates_to; exact Hup | exact Hnol | | exact Hnp | reflexivity].
    intros [Ha | Hb]; apply Hnin; [left; apply fp_inside_region_abs_of | right; destruct fp]; assumption.
  - apply LeMergeAbs, Hm.
  - change (sharp_to_combined (Sym.push_anon ?w ob1)) with (push_anon w (sharp_to_combined ob1)).
    apply (LeReborrowMutBorrow l0 l1 (sym_fp_to_combined fp) v (sharp_to_combined ob0) (sharp_to_combined ob1)).
    + intro Hc; apply Hfresh, state_contains_loc_of; exact Hc.
    + apply fp_applies_to; exact Hfp.
    + apply state_updates_to; exact Hup.
  - apply (LeEndSharedLoan _ _ (sym_fp_to_combined fp) l v).
    + destruct Hin as [Ha | Hs]; [left; exact (fp_inside_region_abs_to _ Ha) | right; exact Hs].
    + apply give_back_to; exact Hgb.
    + intro Hc; apply Hno, state_contains_loc_of; exact Hc.
  - change (sharp_to_combined (SymStateP.push_abs ?a o')) with (push_abs a (sharp_to_combined o')).
    apply (LeReborrowSharedBorrow n l0 l1 v (sharp_to_combined o) (sharp_to_combined o')); try assumption.
    + intro Hk; apply Hfresh, state_contains_loc_of; exact Hk.
    + apply state_contains_to; exact Hc.
    + exists (map sym_fp_to_combined fps); apply replace_values_at_to; exact Hrv.
  - apply LePermAbs; exact Hp.
  - apply LePermInAbs; exact Hp.
  - apply LePermAnons; exact Hp.
  - apply LeAbsDropCoveredBorrow; exact (abs_covers_to _ _ _ Hcov).
Qed.
