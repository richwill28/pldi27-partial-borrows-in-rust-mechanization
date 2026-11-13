(*! The views symbolic steps are LLBC+ steps of [sharp_to_combined]: the
    two semantics state their reads, writes, borrows and reorganisations
    alike, over different state records. *)

From Stdlib Require Import List Relations.Relation_Operators.
Require Import Mechanization.semantics.views.combined.PlusSemantics.
Require Import Mechanization.proofs.views.spec.Translation.
Require Mechanization.semantics.views.symbolic.SymbolicSemantics.
Module Sym := Mechanization.semantics.views.symbolic.SymbolicSemantics.
Module SymData := Mechanization.semantics.views.symbolic.data.SemanticsData.
Import ListNotations.

Definition sym_va_to_combined (va : SymData.val_addr) : val_addr :=
  match va with
  | SymData.Var x => Inframes 0 x
  | SymData.Anon n => Anon n
  | SymData.InAbs r i => InAbs r i
  end.

Definition sym_fp_to_combined (fp : SymData.full_path) : full_path :=
  (sym_va_to_combined (fst fp), snd fp).

Definition sym_fea_to_combined (fea : SymData.full_entry_addr) : full_entry_addr :=
  (sym_va_to_combined (fst fea), snd fea).

Lemma get_va_to va o :
  state_get_va (sym_va_to_combined va) (sharp_to_combined o) = Sym.state_get_va va o.
Proof. destruct va as [x | n | r i]; [destruct x | |]; reflexivity. Qed.

Lemma state_get_to x o : state_get x (sharp_to_combined o) = Some (Sym.state_get x o).
Proof. destruct x; reflexivity. Qed.

Lemma get_va_of va o v :
  state_get_va va (sharp_to_combined o) = Some v ->
  exists va', va = sym_va_to_combined va' /\ Sym.state_get_va va' o = Some v.
Proof.
  destruct va as [[|n] x | n | r i]; intro Hg.
  - exists (SymData.Var x); split; [reflexivity |].
    rewrite <- get_va_to; exact Hg.
  - destruct n; discriminate Hg.
  - exists (SymData.Anon n); split; [reflexivity | exact Hg].
  - exists (SymData.InAbs r i); split; [reflexivity | exact Hg].
Qed.

Lemma fp_applies_to pi o v :
  Sym.fp_applies pi o v -> fp_applies (sym_fp_to_combined pi) (sharp_to_combined o) v.
Proof. intros [bv [Hg Hd]]; exists bv; split; [exact (eq_trans (get_va_to _ _) Hg) | exact Hd]. Qed.

Lemma fp_applies_of pi o v :
  fp_applies pi (sharp_to_combined o) v -> exists pi', Sym.fp_applies pi' o v.
Proof.
  intros [bv [Hg Hd]]; destruct (get_va_of _ _ _ Hg) as [va' [_ Hg']].
  exists (va', snd pi), bv; split; assumption.
Qed.

Lemma fea_applies_to fea o b :
  Sym.fea_applies fea o b -> fea_applies (sym_fea_to_combined fea) (sharp_to_combined o) b.
Proof. intros [bv [Hg Hd]]; exists bv; split; [exact (eq_trans (get_va_to _ _) Hg) | exact Hd]. Qed.

Lemma state_contains_loc_of l o :
  state_contains_loc l (sharp_to_combined o) -> Sym.state_contains_loc l o.
Proof.
  inversion 1 as [? ? v ? Hfp Hib]; subst.
  destruct (fp_applies_of _ _ _ Hfp) as [pi' Hpi']; econstructor; eassumption.
Qed.

Lemma state_contains_shr_bor_of l o :
  state_contains_shr_bor l (sharp_to_combined o) -> Sym.state_contains_shr_bor l o.
Proof.
  inversion 1 as [? ? ? v Hfp Hib]; subst.
  destruct (fp_applies_of _ _ _ Hfp) as [pi' Hpi']; econstructor; eassumption.
Qed.

Lemma state_contains_shr_loan_to l o :
  Sym.state_contains_shr_loan l o -> state_contains_shr_loan l (sharp_to_combined o).
Proof. inversion 1; subst; econstructor; [apply fp_applies_to; eassumption | eassumption]. Qed.

Lemma fp_inside_region_abs_of fp :
  fp_inside_region_abs (sym_fp_to_combined fp) -> Sym.fp_inside_region_abs fp.
Proof.
  intros (r & i & E); exists r, i; destruct fp as [[x | n | r' i'] dp]; simpl in E;
    inversion E; reflexivity.
Qed.

Lemma state_set_va_to va v o o' :
  Sym.state_set_va va v o o' ->
  state_set_va (sym_va_to_combined va) v (sharp_to_combined o) (sharp_to_combined o').
Proof.
  destruct 1 as [n v vars anons anons' abs Hu | x v fr anons abs | i v abs_hd abs_tl a a' fr anons ab aa Hu].
  - constructor; exact Hu.
  - eapply StateSetFrames; [reflexivity |].
    apply LUpd with (l_hd := []) (vp := {| locv := SymState.locv fr; inv := SymState.inv fr; retv := SymState.retv fr |})
      (l_tl := []); [reflexivity | | reflexivity].
    destruct x; reflexivity.
  - apply StateSetAbs; exact Hu.
Qed.

Lemma state_updates_to pi o w o' :
  Sym.state_updates pi o w o' -> state_updates (sym_fp_to_combined pi) (sharp_to_combined o) w (sharp_to_combined o').
Proof.
  intros (bv & bv' & Hg & Hu & Hs); exists bv, bv'; split; [exact (eq_trans (get_va_to _ _) Hg) |].
  split; [exact Hu | apply state_set_va_to; exact Hs].
Qed.

Lemma state_updates_entry_to fea o b o' :
  Sym.state_updates_entry fea o b o' ->
  state_updates_entry (sym_fea_to_combined fea) (sharp_to_combined o) b (sharp_to_combined o').
Proof.
  intros (bv & bv' & Hg & (t & bc & bc' & Hd & Hb & Hu) & Hs); exists bv, bv'.
  split; [exact (eq_trans (get_va_to _ _) Hg) |].
  split; [exists t, bc, bc'; split; [exact Hd | split; [exact Hb | exact Hu]] |].
  apply state_set_va_to; exact Hs.
Qed.

Lemma place_address_aux_to o pi v p k pi' :
  Sym.place_address_aux o pi v p k pi' ->
  place_address_aux (sharp_to_combined o) (sym_fp_to_combined pi) v p k (sym_fp_to_combined pi').
Proof.
  induction 1.
  - apply PABase.
  - apply PAProjSumLeft; exact IHplace_address_aux.
  - apply PAProjSumRight; exact IHplace_address_aux.
  - apply PAProjPairLeft; exact IHplace_address_aux.
  - apply PAProjPairRight; exact IHplace_address_aux.
  - apply PASharedLoan; assumption.
  - eapply PADerefMutBor; eassumption.
  - eapply PADerefSharedBor; [eassumption | apply fp_applies_to; eassumption | exact IHplace_address_aux].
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
  - change (sharp_to_combined (Sym.push_abs ?a o)) with (push_abs a (sharp_to_combined o)).
    apply ShrBorrowAbs with (r := r) (i := i) (dp2 := dp2).
    + destruct pi as [[x | n | r' i'] dp]; simpl in Habs |- *; try discriminate Habs.
      injection Habs as -> ->; reflexivity.
    + exact Hnl.
    + intro Hc; apply Hf, state_contains_loc_of; exact Hc.
    + exact Hsplit.
    + exact (fp_applies_to (fst pi, []) _ _ Hlk).
Qed.

Lemma borrow_at_to o p k b o' :
  Sym.borrow_at o p k b o' -> borrow_at (sharp_to_combined o) p k b (sharp_to_combined o').
Proof.
  destruct 1.
  - apply MutBorrowAt; [apply read_write_to | | | intro Hc; apply state_contains_loc_of in Hc]; auto.
  - eapply SharedBorrowAt; [apply read_at_to | | | apply shr_borrow_at_to]; eassumption.
Qed.

Lemma borrow_evals_to o p V bc o' :
  Sym.borrow_evals o p V bc o' -> borrow_evals (sharp_to_combined o) p V bc (sharp_to_combined o').
Proof.
  destruct 1 as [o o' p q k b H | o0 o1 o2 p k0 k1 b0 b1 H0 H1].
  - apply BorrowSingle; apply borrow_at_to; exact H.
  - eapply BorrowDouble; [apply borrow_at_to; exact H0 |].
    exact (borrow_at_to _ _ _ _ _ H1).
Qed.

Lemma place_type_to o p : place_type (sharp_to_combined o) p = Sym.place_type o p.
Proof. unfold place_type, Sym.place_type; rewrite state_get_to; reflexivity. Qed.

Lemma rv_evals_to o rv v o' :
  Sym.rv_evals o rv v o' -> rv_evals (sharp_to_combined o) rv v (sharp_to_combined o').
Proof.
  destruct 1.
  - apply EOp, op_evals_to; assumption.
  - apply EBorrow; [rewrite place_type_to; assumption | assumption | apply borrow_evals_to; assumption].
Qed.

Lemma assign_val_evals_to o p v o' :
  Sym.assign_val_evals o p v o' -> assign_val_evals (sharp_to_combined o) p v (sharp_to_combined o').
Proof.
  destruct 1 as [o v p vp o'' Hrw Hol].
  exact (AssignValEvals _ _ _ _ _ (read_write_to _ _ _ _ _ _ Hrw) Hol).
Qed.

Lemma assign_sym_then_plus o p rv o' :
  Sym.assign_evals o p rv o' -> assign_evals (sharp_to_combined o) p rv (sharp_to_combined o').
Proof.
  destruct 1 as [o rv v o' p o'' Hrv Hav].
  eapply AssignEvals; [apply rv_evals_to; exact Hrv | apply assign_val_evals_to; exact Hav].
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
  destruct 1 as [l v pi o o' Hnb Hgb
                | o o' fea l u Hib Hia Hfea Hsl Hu
                | o o1 o2 fea owner l v t' Hib Hia Hfea Hnl Hu Hgb
                | o o' pi t bc Hfp Hdead Hu
                | a res abs_hd abs_tl anons' frame Hend].
  - eapply ReorgEndShrLoan; [intro Hc; apply Hnb, state_contains_shr_bor_of; exact Hc
                            | apply give_back_to; exact Hgb].
  - apply ReorgEndShrEntry with (fea := sym_fea_to_combined fea) (l := l) (u := u).
    + exact Hib.
    + intro Hc; apply Hia, (fp_inside_region_abs_of (Sym.fea_path fea)); exact Hc.
    + apply fea_applies_to; exact Hfea.
    + apply state_contains_shr_loan_to; exact Hsl.
    + apply state_updates_entry_to; exact Hu.
  - apply ReorgEndMutEntry with (o1 := sharp_to_combined o1) (fea := sym_fea_to_combined fea)
      (owner := sym_fp_to_combined owner) (l := l) (v := v) (t' := t').
    + exact Hib.
    + intro Hc; apply Hia, (fp_inside_region_abs_of (Sym.fea_path fea)); exact Hc.
    + apply fea_applies_to; exact Hfea.
    + exact Hnl.
    + apply state_updates_entry_to; exact Hu.
    + apply give_back_to; exact Hgb.
  - eapply ReorgDropDead; [apply fp_applies_to; exact Hfp | exact Hdead | apply state_updates_to; exact Hu].
  - apply ReorgEndAbstraction; exact Hend.
Qed.

Lemma match_sym_then_plus o o0 o1 p pi pi' v l t0 t1 :
  Sym.read_at o p MImm pi v ->
  (v = VSymbolic (TSum t0 t1) /\ pi' = pi \/
   v = VShrLoan l (VSymbolic (TSum t0 t1)) /\ pi' = Sym.push_backf PiUnloan pi) ->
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

Scheme sym_to_abs_mut := Induction for Sym.to_abs Sort Prop
with sym_entry_to_abs_mut := Induction for Sym.entry_to_abs Sort Prop
with sym_content_to_abs_mut := Induction for Sym.content_to_abs Sort Prop.

Lemma to_abs_sym v a : Sym.to_abs v a -> to_abs v a.
Proof.
  apply (sym_to_abs_mut (fun v a _ => to_abs v a) (fun b a _ => entry_to_abs b a)
           (fun bc a _ => content_to_abs bc a)); intros.
  - apply ToAbsEmpty; assumption.
  - eapply ToAbsSum; eassumption.
  - apply ToAbsMutLoan.
  - apply ToAbsSharedLoan; assumption.
  - apply ToAbsPair; assumption.
  - apply ToAbsBorrow; assumption.
  - apply EntryToAbsShared.
  - apply EntryToAbsMut; assumption.
  - apply EntryToAbsDead.
  - apply ContentToAbsSingle; assumption.
  - apply ContentToAbsDouble; assumption.
Qed.

Lemma merge_abs_sym a0 a1 a : Sym.merge_abs a0 a1 a -> merge_abs a0 a1 a.
Proof. induction 1; econstructor; eauto. Qed.

Lemma state_contains_to v o : Sym.state_contains v o -> state_contains v (sharp_to_combined o).
Proof. intros [fp H]; exists (sym_fp_to_combined fp); apply fp_applies_to; exact H. Qed.

Lemma abs_covers_to o a l : Sym.abs_covers o a l -> abs_covers (sharp_to_combined o) a l.
Proof. intros [l0 t v Hin Hc Hli]; exact (CoversUnder _ _ _ l0 t v Hin (state_contains_to _ _ Hc) Hli). Qed.

Lemma replace_entries_at_to feas olds news o o' :
  Sym.replace_entries_at feas olds news o o' ->
  replace_entries_at (map sym_fea_to_combined feas) olds news (sharp_to_combined o) (sharp_to_combined o').
Proof.
  induction 1; simpl; econstructor; [exact IHreplace_entries_at | apply fea_applies_to | apply state_updates_entry_to];
    eassumption.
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
    | l0 l1 fea v ob0 ob1 Hfresh Hfea Hup
    | o o' fp l v Hin Hgb Hno
    | n l0 l1 v o o' Hfresh Hnb Hnml Hnbor Hc [feas Hrv]
    | frame anons' abs1 abs2 Hp
    | frame anons' a a' abs_tl Hp
    | frame anons1 anons2 abs' Hp
    | frame anons' abs_tl a l t Hcov ].
  - apply LeToAbs, to_abs_sym, Hto.
  - apply (LeToSymbolic (sym_fp_to_combined fp) v); try assumption;
      [apply fp_applies_to | apply state_updates_to]; assumption.
  - change (sharp_to_combined (Sym.push_anon v ob)) with (push_anon v (sharp_to_combined ob)).
    apply (LeMoveValue (sym_fp_to_combined fp)); try assumption;
      [apply fp_applies_to | apply state_updates_to | ]; try assumption.
    intros [Ha | Hb]; apply Hnin; [left; apply fp_inside_region_abs_of | right]; assumption.
  - apply LeMergeAbs, merge_abs_sym, Hm.
  - change (sharp_to_combined (Sym.push_anon ?w ob1)) with (push_anon w (sharp_to_combined ob1)).
    apply (LeReborrowMutBorrow l0 l1 (sym_fea_to_combined fea) v (sharp_to_combined ob0) (sharp_to_combined ob1)).
    + intro Hc; apply Hfresh, state_contains_loc_of; exact Hc.
    + apply fea_applies_to; exact Hfea.
    + apply state_updates_entry_to; exact Hup.
  - apply (LeEndSharedLoan _ _ (sym_fp_to_combined fp) l v).
    + destruct Hin as [Ha | Hs]; [left; exact (fp_inside_region_abs_to _ Ha) | right; exact Hs].
    + apply give_back_to; exact Hgb.
    + intro Hc; apply Hno, state_contains_loc_of; exact Hc.
  - change (sharp_to_combined (Sym.push_abs ?a o')) with (push_abs a (sharp_to_combined o')).
    apply (LeReborrowSharedBorrow n l0 l1 v (sharp_to_combined o) (sharp_to_combined o')); try assumption.
    + intro Hk; apply Hfresh, state_contains_loc_of; exact Hk.
    + apply state_contains_to; exact Hc.
    + exists (map sym_fea_to_combined feas); apply replace_entries_at_to; exact Hrv.
  - apply LePermAbs; exact Hp.
  - apply LePermInAbs; exact Hp.
  - apply LePermAnons; exact Hp.
  - apply LeAbsDropCoveredBorrow; exact (abs_covers_to _ _ _ Hcov).
Qed.
