(*! Swapping two labels everywhere ([relabel_state], the substitution
    [LeRename] applies): it commutes with reads and writes, and maps runs
    to runs and refinements to refinements. *)

From Stdlib Require Import List PeanoNat Permutation Relations.Relation_Operators.
Require Import Mechanization.semantics.views.combined.PlusSemantics.
Require Import Mechanization.proofs.views.symbolic.operations.ValueOperations.
Require Import Mechanization.semantics.common.data.Base Mechanization.proofs.common.lib Mechanization.proofs.common.operations.CommonOperations.
Require Import Mechanization.proofs.views.combined.PlusSemantics.
Require Import Mechanization.proofs.views.spec.StateWF.
Require Import Mechanization.proofs.views.combined.FreshLabel.
Import ListNotations.

Definition relabel_content (l0 l1 : loc) (bc : borrow_content) : borrow_content :=
  match bc with
  | SingleBorrow q b => SingleBorrow q (relabel_entry (relabel_val l0 l1) l0 l1 b)
  | DoubleBorrow b0 b1 => DoubleBorrow (relabel_entry (relabel_val l0 l1) l0 l1 b0)
                                       (relabel_entry (relabel_val l0 l1) l0 l1 b1)
  end.

Lemma relabel_borrow l0 l1 t bc : relabel_val l0 l1 (VBorrow t bc) = VBorrow t (relabel_content l0 l1 bc).
Proof. reflexivity. Qed.

Lemma relabel_val_invol l0 l1 v : relabel_val l0 l1 (relabel_val l0 l1 v) = v.
Proof.
  revert v.
  apply (val_ind_mut (fun v => relabel_val l0 l1 (relabel_val l0 l1 v) = v)
           (fun b => relabel_entry (relabel_val l0 l1) l0 l1 (relabel_entry (relabel_val l0 l1) l0 l1 b) = b)
           (fun bc => relabel_content l0 l1 (relabel_content l0 l1 bc) = bc));
    simpl; intros; rewrite ?ren_ren; try congruence.
  - change (VBorrow t (relabel_content l0 l1 (relabel_content l0 l1 b)) = VBorrow t b); congruence.
Qed.

Lemma relabel_sym l0 l1 t : relabel_val l0 l1 (sym_of t) = sym_of t.
Proof. induction t; simpl; congruence. Qed.

Lemma relabel_bot l0 l1 t : relabel_val l0 l1 (bot_of t) = bot_of t.
Proof. induction t; simpl; congruence. Qed.

Lemma vp_relabel l0 l1 q bc b :
  vp_applies q bc b -> vp_applies q (relabel_content l0 l1 bc) (relabel_entry (relabel_val l0 l1) l0 l1 b).
Proof. destruct 1; constructor. Qed.

Lemma dp_relabel l0 l1 dp v sv :
  dp_applies dp v sv -> dp_applies dp (relabel_val l0 l1 v) (relabel_val l0 l1 sv).
Proof.
  induction 1; try (simpl; constructor; assumption).
  rewrite relabel_borrow.
  econstructor; [exact (vp_relabel l0 l1 _ _ _ H) | exact IHdp_applies].
Qed.

Lemma ibl_relabel l0 l1 y sv : is_borrow_loan y sv -> is_borrow_loan (ren l0 l1 y) (relabel_val l0 l1 sv).
Proof.
  destruct 1 as [y v Hm | y v Hs | y t | y v]; simpl.
  - destruct Hm as [y t bc q v He]; apply IsMutEntry; rewrite relabel_borrow.
    exact (HasMutEntry _ _ _ _ _ (vp_relabel l0 l1 _ _ _ He)).
  - destruct Hs as [y t bc q u He]; apply IsShrEntry; rewrite relabel_borrow.
    exact (HasShrEntry _ _ _ _ _ (vp_relabel l0 l1 _ _ _ He)).
  - apply IsMutLoan.
  - apply IsShrLoan.
Qed.

Ltac dp_sub Hd :=
  first [ eapply DPPair0; exact Hd | eapply DPPair1; exact Hd | eapply DPLeft; exact Hd
        | eapply DPRight; exact Hd | eapply DPUnloan; exact Hd ].

Ltac absent_sub H0 H1 :=
  let Hc := fresh "Hc" in
  let dp := fresh "dp" in let sv := fresh "sv" in let Hd := fresh "Hd" in
  intro Hc;
  first [ apply H0; refine (sub_contains_loc _ _ _ _ Hc); intros dp sv Hd; eexists; dp_sub Hd
        | apply H1; refine (sub_contains_loc _ _ _ _ Hc); intros dp sv Hd; eexists; dp_sub Hd
        ].

Ltac absent_here H0 H1 :=
  let E := fresh "E" in
  intro E; subst;
  first [ apply H0; exact (VCL _ _ _ _ (DPNil _) (IsMutLoan _ _))
        | apply H1; exact (VCL _ _ _ _ (DPNil _) (IsMutLoan _ _))
        | apply H0; exact (VCL _ _ _ _ (DPNil _) (IsShrLoan _ _))
        | apply H1; exact (VCL _ _ _ _ (DPNil _) (IsShrLoan _ _)) ].

Lemma relabel_val_absent l0 l1 v :
  ~ val_contains_loc l0 v -> ~ val_contains_loc l1 v -> relabel_val l0 l1 v = v.
Proof.
  revert v.
  apply (val_ind_mut
    (fun v => ~ val_contains_loc l0 v -> ~ val_contains_loc l1 v -> relabel_val l0 l1 v = v)
    (fun b => ~ entry_contains_loc l0 b -> ~ entry_contains_loc l1 b ->
              relabel_entry (relabel_val l0 l1) l0 l1 b = b)
    (fun bc => (forall q b, vp_applies q bc b -> ~ entry_contains_loc l0 b /\ ~ entry_contains_loc l1 b) ->
               match bc with
               | SingleBorrow q b => SingleBorrow q (relabel_entry (relabel_val l0 l1) l0 l1 b)
               | DoubleBorrow b0 b1 => DoubleBorrow (relabel_entry (relabel_val l0 l1) l0 l1 b0)
                                                    (relabel_entry (relabel_val l0 l1) l0 l1 b1)
               end = bc));
    simpl; try reflexivity.
  - intros a IHa b IHb H0 H1; rewrite IHa, IHb; [reflexivity | ..]; absent_sub H0 H1.
  - intros a IHa t H0 H1; rewrite IHa; [reflexivity | ..]; absent_sub H0 H1.
  - intros t a IHa H0 H1; rewrite IHa; [reflexivity | ..]; absent_sub H0 H1.
  - intros l t H0 H1; rewrite ren_absent; [reflexivity | ..]; absent_here H0 H1.
  - intros l a IHa H0 H1; rewrite ren_absent, IHa; [reflexivity | | | |];
      first [absent_sub H0 H1 | absent_here H0 H1].
  - intros t bc IHbc H0 H1; f_equal; apply IHbc; intros q b He; split; intro Hx;
      [apply H0 | apply H1]; exact (entry_contains_in t _ _ _ _ He Hx).
  - intros l a IHa H0 H1; simpl in H0, H1; rewrite ren_absent, IHa; auto.
  - intros l t H0 H1; simpl in H0, H1; rewrite ren_absent; auto.
  - intros q b IHb H; rewrite IHb; [reflexivity | ..]; apply (H q b); constructor.
  - intros b0 IH0 b1 IH1 H; rewrite IH0, IH1; [reflexivity | ..];
      first [apply (H VP0 b0); constructor | apply (H VP1 b1); constructor].
Qed.

(** * Relabelling commutes with reads and writes *)

Definition relabel_frame (l0 l1 : loc) (f : frame) : frame :=
  {| locv := relabel_val l0 l1 (locv f); inv := relabel_val l0 l1 (inv f); retv := relabel_val l0 l1 (retv f) |}.

Lemma state_get_va_relabel l0 l1 va o :
  state_get_va va (relabel_state l0 l1 o) = option_map (relabel_val l0 l1) (state_get_va va o).
Proof.
  destruct o as [fr an ab]; destruct va as [n x | n | r i]; simpl.
  - rewrite nth_error_map; destruct (nth_error fr n); simpl; [destruct x |]; reflexivity.
  - rewrite nth_error_map; reflexivity.
  - unfold get_abs; cbv [region_abs] in *; simpl; rewrite nth_error_map; destruct (nth_error ab r); simpl; [apply nth_error_map | reflexivity].
Qed.

Lemma fp_applies_relabel l0 l1 fp o v : fp_applies fp o v -> fp_applies fp (relabel_state l0 l1 o) (relabel_val l0 l1 v).
Proof.
  intros [b [Hg Hd]]; exists (relabel_val l0 l1 b); split;
    [rewrite state_get_va_relabel, Hg; reflexivity | exact (dp_relabel l0 l1 _ _ _ Hd)].
Qed.

Lemma state_set_fun_relabel l0 l1 va r o :
  relabel_state l0 l1 (state_set_fun va r o) = state_set_fun va (relabel_val l0 l1 r) (relabel_state l0 l1 o).
Proof.
  destruct o as [fr an ab]; destruct va as [n x | n | p i]; unfold state_set_fun, relabel_state; cbn [frames anons abs].
  - rewrite nth_error_map; destruct (nth_error fr n) as [f|] eqn:Hf; cbn [option_map]; [| reflexivity].
    cbn [frames anons abs]; f_equal; rewrite <- list_set_map; f_equal; destruct x; reflexivity.
  - f_equal; symmetry; apply list_set_map.
  - cbv [region_abs] in *; rewrite nth_error_map; destruct (nth_error ab p) as [a|] eqn:Ha; cbn [option_map]; [| reflexivity].
    cbn [frames anons abs]; f_equal; rewrite list_set_map, list_set_map; reflexivity.
Qed.

Lemma val_set_relabel l0 l1 d v w :
  relabel_val l0 l1 (val_set d v w) = val_set d (relabel_val l0 l1 v) (relabel_val l0 l1 w).
Proof.
  unfold val_set; revert v; induction d as [| seg d IH]; intro v; [reflexivity |].
  destruct seg as [| [| [| n]] | q], v; simpl; rewrite ?IH; try reflexivity.
  destruct b as [q0 b | b0 b1]; unfold content_map; simpl; [destruct (vp_eqb q q0) | destruct q]; simpl;
    try destruct b; try destruct b0; try destruct b1; simpl; rewrite ?IH; reflexivity.
Qed.

Lemma state_write_relabel l0 l1 fp o w :
  relabel_state l0 l1 (state_write fp o w) = state_write fp (relabel_state l0 l1 o) (relabel_val l0 l1 w).
Proof.
  destruct fp as [va d]; unfold state_write, state_map; cbn [fst snd]; rewrite state_get_va_relabel.
  destruct (state_get_va va o) as [r|]; cbn [option_map]; [| reflexivity].
  rewrite state_set_fun_relabel; fold (val_set d r w); fold (val_set d (relabel_val l0 l1 r) (relabel_val l0 l1 w)).
  rewrite val_set_relabel; reflexivity.
Qed.

Lemma has_outer_loan_relabel l0 l1 v : has_outer_loan_b (relabel_val l0 l1 v) = has_outer_loan_b v.
Proof. induction v; simpl; try congruence; reflexivity. Qed.

Lemma relabel_state_invol l0 l1 o : relabel_state l0 l1 (relabel_state l0 l1 o) = o.
Proof.
  destruct o as [fr an ab]; unfold relabel_state; simpl; f_equal.
  - rewrite map_map; rewrite <- (map_id fr) at 2; apply map_ext; intros [a b c]; simpl; rewrite !relabel_val_invol; reflexivity.
  - rewrite map_map; rewrite <- (map_id an) at 2; apply map_ext; intro; apply relabel_val_invol.
  - rewrite map_map; rewrite <- (map_id ab) at 2; apply map_ext; intro a; rewrite map_map, <- (map_id a) at 1.
    rewrite map_id; rewrite <- (map_id a) at 2; apply map_ext; intro; apply relabel_val_invol.
Qed.

Definition relabel_res (l0 l1 : loc) (r : stmt_res) : stmt_res :=
  match r with
  | NoFuel => NoFuel
  | Finished tag o => Finished tag (relabel_state l0 l1 o)
  end.

(** * Labels under a swap *)

Lemma relabel_content_invol l0 l1 bc : relabel_content l0 l1 (relabel_content l0 l1 bc) = bc.
Proof. pose proof (relabel_val_invol l0 l1 (VBorrow TUnit bc)) as E; simpl in E; injection E as E; exact E. Qed.

Lemma dp_relabel_inv l0 l1 dp v w :
  dp_applies dp (relabel_val l0 l1 v) w -> dp_applies dp v (relabel_val l0 l1 w).
Proof. intro H; rewrite <- (relabel_val_invol l0 l1 v); exact (dp_relabel l0 l1 _ _ _ H). Qed.

Lemma vcl_relabel_fwd l0 l1 y v : val_contains_loc y v -> val_contains_loc (ren l0 l1 y) (relabel_val l0 l1 v).
Proof. intros [? dp ? sv Hd Hb]; exact (VCL _ _ _ _ (dp_relabel l0 l1 _ _ _ Hd) (ibl_relabel l0 l1 _ _ Hb)). Qed.

Lemma vcl_relabel l0 l1 x v : val_contains_loc x (relabel_val l0 l1 v) <-> val_contains_loc (ren l0 l1 x) v.
Proof.
  split; intro H.
  - rewrite <- (relabel_val_invol l0 l1 v); exact (vcl_relabel_fwd l0 l1 _ _ H).
  - rewrite <- (ren_ren l0 l1 x); exact (vcl_relabel_fwd l0 l1 _ _ H).
Qed.

Lemma relabel_iff (C : loc -> state -> Prop) :
  (forall l0 l1 x o, C x o -> C (ren l0 l1 x) (relabel_state l0 l1 o)) ->
  forall l0 l1 x o, C x (relabel_state l0 l1 o) <-> C (ren l0 l1 x) o.
Proof.
  intros HC l0 l1 x o; split; intro H.
  - rewrite <- (relabel_state_invol l0 l1 o); exact (HC l0 l1 _ _ H).
  - rewrite <- (ren_ren l0 l1 x); exact (HC l0 l1 _ _ H).
Qed.

Lemma scl_relabel l0 l1 x o : state_contains_loc x (relabel_state l0 l1 o) <-> state_contains_loc (ren l0 l1 x) o.
Proof.
  revert l0 l1 x o; apply relabel_iff.
  intros l0 l1 x o [? fp ? v Hf Hb]; exact (SCL _ _ _ _ (fp_applies_relabel l0 l1 _ _ _ Hf) (ibl_relabel l0 l1 _ _ Hb)).
Qed.

Lemma has_shr_entry_relabel l0 l1 x v : has_shr_entry x v -> has_shr_entry (ren l0 l1 x) (relabel_val l0 l1 v).
Proof. destruct 1 as [x t bc q u He]; rewrite relabel_borrow; exact (HasShrEntry _ _ _ _ _ (vp_relabel l0 l1 _ _ _ He)). Qed.

Lemma has_mut_entry_relabel l0 l1 x v : has_mut_entry x v -> has_mut_entry (ren l0 l1 x) (relabel_val l0 l1 v).
Proof. destruct 1 as [x t bc q u He]; rewrite relabel_borrow; exact (HasMutEntry _ _ _ _ _ (vp_relabel l0 l1 _ _ _ He)). Qed.

Lemma shr_bor_relabel l0 l1 x o : state_contains_shr_bor x (relabel_state l0 l1 o) <-> state_contains_shr_bor (ren l0 l1 x) o.
Proof.
  revert l0 l1 x o; apply relabel_iff.
  intros l0 l1 x o [? ? fp v Hf Hb]; exact (SCSB _ _ _ _ (fp_applies_relabel l0 l1 _ _ _ Hf) (has_shr_entry_relabel l0 l1 _ _ Hb)).
Qed.

Lemma mut_bor_relabel l0 l1 x o : state_contains_mut_bor x o -> state_contains_mut_bor (ren l0 l1 x) (relabel_state l0 l1 o).
Proof. intros [? ? fp v Hf Hb]; exact (SCMB _ _ _ _ (fp_applies_relabel l0 l1 _ _ _ Hf) (has_mut_entry_relabel l0 l1 _ _ Hb)). Qed.

Lemma shr_loan_relabel l0 l1 x o : state_contains_shr_loan x o -> state_contains_shr_loan (ren l0 l1 x) (relabel_state l0 l1 o).
Proof. intros [? ? fp v Hf Hb]; destruct Hb; exact (SCSL _ _ _ _ (fp_applies_relabel l0 l1 _ _ _ Hf) (IsShrLoan_ _ _)). Qed.

Lemma mut_loan_relabel l0 l1 x o : state_contains_mut_loan x o -> state_contains_mut_loan (ren l0 l1 x) (relabel_state l0 l1 o).
Proof. intros [? ? fp t Hf]; exact (SCML _ _ _ _ (fp_applies_relabel l0 l1 _ _ _ Hf)). Qed.

Lemma contains_relabel l0 l1 v o : state_contains v o -> state_contains (relabel_val l0 l1 v) (relabel_state l0 l1 o).
Proof. intros [fp Hf]; exists fp; exact (fp_applies_relabel l0 l1 _ _ _ Hf). Qed.

(** * Value predicates *)

Lemma relabel_no_bottoms l0 l1 v : no_bottoms v -> no_bottoms (relabel_val l0 l1 v).
Proof.
  intros Hn [(dp & t & Hd) | (dp & t & bc & Hd & q & k & He)]; apply Hn.
  - left; exists dp, t; exact (dp_relabel_inv _ _ _ _ _ Hd).
  - right; exists dp, t, (relabel_content l0 l1 bc); split; [exact (dp_relabel_inv _ _ _ _ _ Hd) |].
    exists q, k; exact (vp_relabel l0 l1 _ _ _ He).
Qed.

Lemma relabel_no_ignored l0 l1 v : no_ignored v -> no_ignored (relabel_val l0 l1 v).
Proof. intros Hn (dp & t & Hd); apply Hn; exists dp, t; exact (dp_relabel_inv _ _ _ _ _ Hd). Qed.

Lemma relabel_no_mut_loans l0 l1 v : no_mut_loans v -> no_mut_loans (relabel_val l0 l1 v).
Proof. intros Hn (dp & l & t & Hd); apply Hn; exists dp, (ren l0 l1 l), t; exact (dp_relabel_inv _ _ _ _ _ Hd). Qed.

Lemma relabel_no_loans l0 l1 v : no_loans v -> no_loans (relabel_val l0 l1 v).
Proof.
  intros [Hm Hs]; split; [exact (relabel_no_mut_loans _ _ _ Hm) |].
  intros (dp & l & w & Hd); apply Hs; exists dp, (ren l0 l1 l), (relabel_val l0 l1 w); exact (dp_relabel_inv _ _ _ _ _ Hd).
Qed.

Lemma relabel_no_borrows l0 l1 v : no_borrows v -> no_borrows (relabel_val l0 l1 v).
Proof.
  intros [Hm Hs]; split; intros (dp & l & w & Hd & He); [apply Hm | apply Hs];
    exists dp, (ren l0 l1 l), (relabel_val l0 l1 w); split; [exact (dp_relabel_inv _ _ _ _ _ Hd) | | exact (dp_relabel_inv _ _ _ _ _ Hd) |];
    [exact (has_mut_entry_relabel _ _ _ _ He) | exact (has_shr_entry_relabel _ _ _ _ He)].
Qed.

Lemma relabel_no_locs l0 l1 v : val_has_no_locs v -> val_has_no_locs (relabel_val l0 l1 v).
Proof. intros Hn x Hx; apply vcl_relabel in Hx; exact (Hn _ Hx). Qed.

Lemma view_of_relabel l0 l1 bc : view_of (relabel_content l0 l1 bc) = view_of bc.
Proof. destruct bc as [q [] | [] []]; reflexivity. Qed.

Lemma all_dead_relabel l0 l1 bc : all_dead (relabel_content l0 l1 bc) = all_dead bc.
Proof. destruct bc as [q [] | [] []]; reflexivity. Qed.

Lemma entry_content_relabel l0 l1 b :
  entry_content (relabel_entry (relabel_val l0 l1) l0 l1 b) = relabel_val l0 l1 (entry_content b).
Proof. destruct b; reflexivity. Qed.

Lemma strip_outer_loans_relabel l0 l1 v : strip_outer_loans (relabel_val l0 l1 v) = relabel_val l0 l1 (strip_outer_loans v).
Proof.
  induction v as [| a IHa b IHb | a IHa t | t a IHa | t | l t | l a IHa | t bc | t | t]; simpl;
    rewrite ?IHa, ?IHb, ?relabel_sym; reflexivity.
Qed.

(** * Writes *)

Lemma borrow_updates_relabel l0 l1 q bc b bc' :
  borrow_updates q bc b bc' ->
  borrow_updates q (relabel_content l0 l1 bc) (relabel_entry (relabel_val l0 l1) l0 l1 b) (relabel_content l0 l1 bc').
Proof. destruct 1; constructor. Qed.

Lemma state_updates_relabel l0 l1 fp o w o' :
  state_updates fp o w o' -> state_updates fp (relabel_state l0 l1 o) (relabel_val l0 l1 w) (relabel_state l0 l1 o').
Proof.
  intros Hu; apply state_updates_write in Hu as [[u [Hu Ht]] ->]; apply state_updates_write.
  rewrite state_write_relabel; split; [| reflexivity].
  exists (relabel_val l0 l1 u); split; [exact (fp_applies_relabel _ _ _ _ _ Hu) | rewrite !relabel_val_ty; exact Ht].
Qed.

Lemma fea_of_path fea : fea_of (fea_path fea) (fea_vp fea) = fea.
Proof. destruct fea as [va [d q]]; reflexivity. Qed.

Lemma fea_applies_relabel l0 l1 fea o b :
  fea_applies fea o b -> fea_applies fea (relabel_state l0 l1 o) (relabel_entry (relabel_val l0 l1) l0 l1 b).
Proof.
  intro H; destruct (fea_applies_inv _ _ _ H) as (t & bc & Hp & He); rewrite <- (fea_of_path fea).
  exact (fea_applies_at _ _ _ t _ _ (fp_applies_relabel l0 l1 _ _ _ Hp) (vp_relabel l0 l1 _ _ _ He)).
Qed.

Lemma state_updates_entry_relabel l0 l1 fea o b o' :
  state_updates_entry fea o b o' ->
  state_updates_entry fea (relabel_state l0 l1 o) (relabel_entry (relabel_val l0 l1) l0 l1 b) (relabel_state l0 l1 o').
Proof.
  intro H; destruct (state_updates_entry_inv _ _ _ _ H) as (t & bc & bc' & Hp & Hb & Hu); rewrite <- (fea_of_path fea).
  exact (state_updates_entry_at _ _ _ t _ _ (relabel_content l0 l1 bc') _ (fp_applies_relabel l0 l1 _ _ _ Hp)
           (borrow_updates_relabel l0 l1 _ _ _ _ Hb) (state_updates_relabel l0 l1 _ _ _ _ Hu)).
Qed.

Lemma replace_entries_at_relabel l0 l1 feas bs bs' o o' :
  replace_entries_at feas bs bs' o o' ->
  replace_entries_at feas (map (relabel_entry (relabel_val l0 l1) l0 l1) bs)
    (map (relabel_entry (relabel_val l0 l1) l0 l1) bs') (relabel_state l0 l1 o) (relabel_state l0 l1 o').
Proof.
  induction 1; simpl; econstructor; [exact IHreplace_entries_at | exact (fea_applies_relabel l0 l1 _ _ _ H0) |].
  exact (state_updates_entry_relabel l0 l1 _ _ _ _ H1).
Qed.

Lemma push_anon_relabel l0 l1 v o :
  relabel_state l0 l1 (push_anon v o) = push_anon (relabel_val l0 l1 v) (relabel_state l0 l1 o).
Proof. reflexivity. Qed.

Lemma push_abs_relabel l0 l1 a o :
  relabel_state l0 l1 (push_abs a o) = push_abs (map (relabel_val l0 l1) a) (relabel_state l0 l1 o).
Proof. reflexivity. Qed.

Lemma give_back_relabel l0 l1 fp w o v o' :
  give_back fp w o v o' ->
  give_back fp (relabel_val l0 l1 w) (relabel_state l0 l1 o) (relabel_val l0 l1 v) (relabel_state l0 l1 o').
Proof.
  destruct 1 as [fp w o v o' Hn Hw Hu | v e FR an abs_hd a_hd a_tl abs_tl Hn].
  - exact (GiveBackInPlace _ _ _ _ _ Hn (fp_applies_relabel l0 l1 _ _ _ Hw) (state_updates_relabel l0 l1 _ _ _ _ Hu)).
  - unfold relabel_state; simpl; rewrite !map_app; simpl; rewrite !map_app.
    rewrite <- (length_map (map (relabel_val l0 l1)) abs_hd), <- (length_map (relabel_val l0 l1) a_hd).
    exact (GiveBackAbs _ _ _ _ _ _ _ _ (relabel_no_locs l0 l1 _ Hn)).
Qed.

(** * Reorganisations and refinement *)

Lemma to_abs_relabel l0 l1 v a : to_abs v a -> to_abs (relabel_val l0 l1 v) (map (map (relabel_val l0 l1)) a).
Proof.
  revert v a; apply (to_abs_mut (fun v a _ => to_abs (relabel_val l0 l1 v) (map (map (relabel_val l0 l1)) a))
    (fun b a _ => entry_to_abs (relabel_entry (relabel_val l0 l1) l0 l1 b) (map (map (relabel_val l0 l1)) a))
    (fun bc a _ => content_to_abs (relabel_content l0 l1 bc) (map (map (relabel_val l0 l1)) a)));
    simpl; intros; rewrite ?map_app.
  - exact (ToAbsEmpty _ (relabel_no_locs l0 l1 _ v0)).
  - destruct o as [-> | ->]; [apply (ToAbsSum _ (relabel_val l0 l1 v') t); [left |] | apply (ToAbsSum _ (relabel_val l0 l1 v') t); [right |]];
      first [reflexivity | exact H].
  - apply ToAbsMutLoan.
  - exact (ToAbsSharedLoan _ _ (relabel_no_locs l0 l1 _ v0)).
  - apply ToAbsPair; assumption.
  - apply ToAbsBorrow; exact H.
  - apply EntryToAbsShared.
  - rewrite concat_map; pose proof (EntryToAbsMut (ren l0 l1 l) _ _ (relabel_no_borrows l0 l1 _ n) (relabel_no_bottoms l0 l1 _ n0) H) as E.
    rewrite relabel_val_ty in E; exact E.
  - apply EntryToAbsDead.
  - apply ContentToAbsSingle; exact H.
  - apply ContentToAbsDouble; assumption.
Qed.

Lemma merge_abs_relabel l0 l1 a0 a1 a :
  merge_abs a0 a1 a -> merge_abs (map (relabel_val l0 l1) a0) (map (relabel_val l0 l1) a1) (map (relabel_val l0 l1) a).
Proof.
  induction 1; simpl.
  - rewrite map_app; apply MergeAbsUnion.
  - apply MergeAbsMut; exact IHmerge_abs.
  - apply (MergeAbsShared (ren l0 l1 l) (relabel_val l0 l1 v)); [exact (in_map (relabel_val l0 l1) _ _ H) | exact IHmerge_abs].
Qed.

Lemma end_abstraction_relabel l0 l1 a r :
  end_abstraction a r -> end_abstraction (map (relabel_val l0 l1) a) (map (relabel_val l0 l1) r).
Proof.
  induction 1 as [| e e' a r He _ IH]; simpl; constructor; [| exact IH].
  destruct He as [t b b' Hb]; destruct Hb; simpl; constructor; [| constructor].
  rewrite relabel_sym, <- (relabel_val_ty l0 l1 v); constructor; exact (relabel_no_locs l0 l1 _ H).
Qed.

Lemma abs_covers_relabel l0 l1 o a l :
  abs_covers o a l -> abs_covers (relabel_state l0 l1 o) (map (relabel_val l0 l1) a) (ren l0 l1 l).
Proof.
  intros [l2 t v Hin Hc [dp [u Hd]]]; apply (CoversUnder _ _ _ (ren l0 l1 l2) t (relabel_val l0 l1 v)).
  - exact (in_map (relabel_val l0 l1) _ _ Hin).
  - exact (contains_relabel l0 l1 _ _ Hc).
  - exists dp, (relabel_val l0 l1 u); exact (dp_relabel l0 l1 _ _ _ Hd).
Qed.

Lemma env_reorg_relabel l0 l1 o o' : env_reorg o o' -> env_reorg (relabel_state l0 l1 o) (relabel_state l0 l1 o').
Proof.
  destruct 1 as [l v pi o o' Hn Hg | o o' fea l u Hb Ha Hf Hs Hu | o o1 o2 fea owner l v t' Hb Ha Hf Hnl Hu Hg
                 | o o' pi t bc Hf Hd Hu | a r abs_hd abs_tl an fr He].
  - apply (ReorgEndShrLoan (ren l0 l1 l) (relabel_val l0 l1 v) pi); [rewrite shr_bor_relabel, ren_ren; exact Hn |].
    exact (give_back_relabel l0 l1 _ _ _ _ _ Hg).
  - exact (ReorgEndShrEntry _ _ fea (ren l0 l1 l) u Hb Ha (fea_applies_relabel l0 l1 _ _ _ Hf) (shr_loan_relabel l0 l1 _ _ Hs)
             (state_updates_entry_relabel l0 l1 _ _ _ _ Hu)).
  - exact (ReorgEndMutEntry _ _ _ fea owner (ren l0 l1 l) (relabel_val l0 l1 v) t' Hb Ha (fea_applies_relabel l0 l1 _ _ _ Hf)
             (relabel_no_loans l0 l1 _ Hnl) (state_updates_entry_relabel l0 l1 _ _ _ _ Hu)
             (give_back_relabel l0 l1 _ _ _ _ _ Hg)).
  - pose proof (state_updates_relabel l0 l1 _ _ _ _ Hu) as Hu'; rewrite relabel_bot, <- (view_of_relabel l0 l1) in Hu'.
    exact (ReorgDropDead _ _ pi t (relabel_content l0 l1 bc) (fp_applies_relabel l0 l1 _ _ _ Hf) (eq_trans (all_dead_relabel _ _ _) Hd) Hu').
  - unfold relabel_state; simpl; rewrite !map_app; simpl.
    exact (ReorgEndAbstraction _ _ _ _ _ _ (end_abstraction_relabel l0 l1 _ _ He)).
Qed.

Lemma relabel_val_conj l0 l1 a b v :
  relabel_val l0 l1 (relabel_val a b v) = relabel_val (ren l0 l1 a) (ren l0 l1 b) (relabel_val l0 l1 v).
Proof.
  set (a' := ren l0 l1 a); set (b' := ren l0 l1 b); revert v.
  apply (val_ind_mut (fun v => relabel_val l0 l1 (relabel_val a b v) = relabel_val a' b' (relabel_val l0 l1 v))
           (fun e => relabel_entry (relabel_val l0 l1) l0 l1 (relabel_entry (relabel_val a b) a b e) =
                     relabel_entry (relabel_val a' b') a' b' (relabel_entry (relabel_val l0 l1) l0 l1 e))
           (fun bc => relabel_content l0 l1 (relabel_content a b bc) = relabel_content a' b' (relabel_content l0 l1 bc)));
    simpl; intros; unfold a', b'; rewrite ?(ren_conj (ren l0 l1) a b _ (ren_inj l0 l1)); try congruence.
  all: f_equal; assumption.
Qed.

Lemma relabel_state_conj l0 l1 a b o :
  relabel_state l0 l1 (relabel_state a b o) = relabel_state (ren l0 l1 a) (ren l0 l1 b) (relabel_state l0 l1 o).
Proof.
  destruct o as [fr an ab]; unfold relabel_state; simpl; f_equal; rewrite !map_map; apply map_ext; intro x.
  - simpl; rewrite !(relabel_val_conj l0 l1 a b); reflexivity.
  - apply relabel_val_conj.
  - rewrite !map_map; apply map_ext; intro; apply relabel_val_conj.
Qed.

Lemma le1_relabel l0 l1 o o' : le1 o o' -> le1 (relabel_state l0 l1 o) (relabel_state l0 l1 o').
Proof.
  destruct 1 as [fr v an ab a Hta | fp v ov os Hv Hu Hnl Hnb Hni Hnp | fp ov ob v Hv Hu Hol Hin Hnp
                  | fea k v o o' Hna Hnbv Hb Hu | fr an abs_tl a0 a1 a Hm | k0 k1 fea v ob0 ob1 Hf Hb Hu | o o' fp l v Hin Hgb Hnc
                  | n k0 k1 v o o' Hf Hnb Hnm Hnbr Hc [feas Hrep] | fr an abs1 abs2 Hp | fr an a a' abs_tl Hp
                  | fr anons1 anons2 ab Hp | fr an abs_tl a l t Hcov | fr an ab
                  | t o | t bc o Had | o l v Hc | k0 k1 o Hpre Hf].
  - unfold relabel_state; simpl; rewrite map_app; exact (LeToAbs _ _ _ _ _ (to_abs_relabel l0 l1 _ _ Hta)).
  - pose proof (state_updates_relabel l0 l1 _ _ _ _ Hu) as Hu'; simpl in Hu'; rewrite <- (relabel_val_ty l0 l1 v) in Hu'.
    apply (LeToSymbolic fp (relabel_val l0 l1 v)); [exact (fp_applies_relabel _ _ _ _ _ Hv) | exact Hu' | exact (relabel_no_locs _ _ _ Hnl)
          | exact (relabel_no_bottoms _ _ _ Hnb) | exact (relabel_no_ignored _ _ _ Hni) | rewrite relabel_val_ty; exact Hnp].
  - pose proof (state_updates_relabel l0 l1 _ _ _ _ Hu) as Hu'; simpl in Hu'; rewrite <- (relabel_val_ty l0 l1 v) in Hu'.
    rewrite push_anon_relabel; apply (LeMoveValue fp _ _ _ (fp_applies_relabel _ _ _ _ _ Hv) Hu').
    + unfold has_outer_loan; rewrite has_outer_loan_relabel; exact Hol.
    + exact Hin.
    + rewrite relabel_val_ty; exact Hnp.
  - rewrite push_anon_relabel; simpl; rewrite <- (relabel_val_ty l0 l1 v).
    exact (LeMoveEntry fea _ _ _ _ Hna Hnbv (fea_applies_relabel l0 l1 _ _ _ Hb) (state_updates_entry_relabel l0 l1 _ _ _ _ Hu)).
  - unfold relabel_state; simpl; exact (LeMergeAbs _ _ _ _ _ _ (merge_abs_relabel l0 l1 _ _ _ Hm)).
  - rewrite push_anon_relabel; simpl; rewrite <- (relabel_val_ty l0 l1 v).
    apply (LeReborrowMutBorrow _ _ fea); [rewrite scl_relabel, ren_ren; exact Hf | exact (fea_applies_relabel l0 l1 _ _ _ Hb)
                               | exact (state_updates_entry_relabel l0 l1 _ _ _ _ Hu)].
  - apply (LeEndSharedLoan _ _ fp (ren l0 l1 l) (relabel_val l0 l1 v) Hin
             (give_back_relabel l0 l1 _ _ _ _ _ Hgb)); rewrite scl_relabel, ren_ren; exact Hnc.
  - rewrite push_abs_relabel; simpl; rewrite <- strip_outer_loans_relabel, <- (relabel_val_ty l0 l1 v).
    apply (LeReborrowSharedBorrow n); [rewrite scl_relabel, ren_ren; exact Hf | exact (relabel_no_bottoms _ _ _ Hnb)
          | exact (relabel_no_mut_loans _ _ _ Hnm) | exact (relabel_no_borrows _ _ _ Hnbr) | exact (contains_relabel l0 l1 _ _ Hc) |].
    exists feas; pose proof (replace_entries_at_relabel l0 l1 _ _ _ _ _ Hrep) as H; rewrite !map_repeat in H; simpl in H; rewrite relabel_val_ty; exact H.
  - unfold relabel_state; simpl; exact (LePermAbs _ _ _ _ (Permutation_map _ Hp)).
  - unfold relabel_state; simpl; exact (LePermInAbs _ _ _ _ _ (Permutation_map _ Hp)).
  - unfold relabel_state; simpl; exact (LePermAnons _ _ _ _ (Permutation_map _ Hp)).
  - pose proof (abs_covers_relabel l0 l1 _ _ _ Hcov) as H; unfold relabel_state in H |- *; simpl in H |- *.
    exact (LeAbsDropCoveredBorrow _ _ _ _ _ t H).
  - exact (LeEmptyAbs _ _ _).
  - rewrite push_anon_relabel, relabel_bot; apply LeAnonValue.
  - rewrite push_anon_relabel, relabel_borrow; apply LeAnonDead; rewrite all_dead_relabel; exact Had.
  - rewrite push_anon_relabel; simpl; rewrite <- (relabel_val_ty l0 l1 v); exact (LeFreshSharedBorrow _ _ _ (contains_relabel l0 l1 _ _ Hc)).
  - rewrite relabel_state_conj; apply LeRename; [| rewrite scl_relabel, ren_ren; exact Hf].
    destruct Hpre as [Hs | [Hm Hb]]; [left; exact (shr_loan_relabel l0 l1 _ _ Hs) |].
    right; split; [exact (mut_loan_relabel l0 l1 _ _ Hm) | exact (mut_bor_relabel l0 l1 _ _ Hb)].
Qed.

Lemma le_sharp_relabel l0 l1 o o' :
  le_sharp o o' -> le_sharp (relabel_state l0 l1 o) (relabel_state l0 l1 o').
Proof.
  induction 1 as [o o' H | o | o o1 o' _ IH1 _ IH2];
    [apply rt_step, le1_relabel, H | apply rt_refl | exact (rt_trans _ _ _ _ _ IH1 IH2)].
Qed.

(** * Statements *)

Lemma state_get_relabel l0 l1 x o : state_get x (relabel_state l0 l1 o) = option_map (relabel_val l0 l1) (state_get x o).
Proof. destruct o as [[| f fr] an ab]; [reflexivity |]; destruct x; reflexivity. Qed.

Lemma place_address_aux_relabel l0 l1 o pi v p k pi' :
  place_address_aux o pi v p k pi' -> place_address_aux (relabel_state l0 l1 o) pi (relabel_val l0 l1 v) p k pi'.
Proof.
  induction 1; try (simpl; econstructor; eassumption).
  - rewrite relabel_borrow; eapply PADerefMutBor; [exact (vp_relabel l0 l1 _ _ _ H) | exact H0 | exact IHplace_address_aux].
  - rewrite relabel_borrow; eapply PADerefSharedBor; [exact (vp_relabel l0 l1 _ _ _ H) | exact (fp_applies_relabel l0 l1 _ _ _ H0) |].
    exact IHplace_address_aux.
Qed.

Lemma place_address_relabel l0 l1 o p k pi : place_address o p k pi -> place_address (relabel_state l0 l1 o) p k pi.
Proof.
  intros [v [Hg Ha]]; exists (relabel_val l0 l1 v); rewrite state_get_relabel, Hg; split; [reflexivity |].
  exact (place_address_aux_relabel l0 l1 _ _ _ _ _ _ Ha).
Qed.

Lemma read_at_relabel l0 l1 o p k pi v : read_at o p k pi v -> read_at (relabel_state l0 l1 o) p k pi (relabel_val l0 l1 v).
Proof. intros [Ha Hf]; exact (conj (place_address_relabel l0 l1 _ _ _ _ Ha) (fp_applies_relabel l0 l1 _ _ _ Hf)). Qed.

Lemma read_relabel l0 l1 o p k v : read o p k v -> read (relabel_state l0 l1 o) p k (relabel_val l0 l1 v).
Proof. intros [pi H]; exists pi; exact (read_at_relabel l0 l1 _ _ _ _ _ H). Qed.

Lemma read_write_relabel l0 l1 o p k v w o' :
  read_write o p k v w o' -> read_write (relabel_state l0 l1 o) p k (relabel_val l0 l1 v) (relabel_val l0 l1 w) (relabel_state l0 l1 o').
Proof. intros [pi [Hr Hu]]; exists pi; exact (conj (read_at_relabel l0 l1 _ _ _ _ _ Hr) (state_updates_relabel l0 l1 _ _ _ _ Hu)). Qed.

Lemma op_evals_relabel l0 l1 o op v o' :
  op_evals o op v o' -> op_evals (relabel_state l0 l1 o) op (relabel_val l0 l1 v) (relabel_state l0 l1 o').
Proof.
  induction 1; simpl; try (constructor; assumption).
  - pose proof (read_write_relabel l0 l1 _ _ _ _ _ _ H) as Hr; rewrite relabel_bot, <- (relabel_val_ty l0 l1 v) in Hr.
    exact (EMove _ _ _ _ Hr (relabel_no_bottoms _ _ _ H0) (relabel_no_loans _ _ _ H1)).
  - econstructor; eassumption.
Qed.

Lemma shr_borrow_at_relabel l0 l1 pi v o l o' :
  shr_borrow_at pi v o l o' -> shr_borrow_at pi (relabel_val l0 l1 v) (relabel_state l0 l1 o) (ren l0 l1 l) (relabel_state l0 l1 o').
Proof.
  destruct 1 as [pi l2 v0 o | pi v l o o' Ha Hn Hf Hu | pi v l o r i dp2 lk vk Ha Hn Hf Hs Hk].
  - apply ShrBorrowReuse.
  - apply ShrBorrowWrap; [exact Ha | | rewrite scl_relabel, ren_ren; exact Hf | exact (state_updates_relabel l0 l1 _ _ _ _ Hu)].
    intros l2 v2 E; apply (Hn (ren l0 l1 l2) (relabel_val l0 l1 v2)); rewrite <- (relabel_val_invol l0 l1 v), E; reflexivity.
  - rewrite push_abs_relabel; simpl; rewrite relabel_sym, <- (relabel_val_ty l0 l1 vk), <- (relabel_val_ty l0 l1 v).
    apply (ShrBorrowAbs _ _ _ _ r i dp2); [exact Ha | | rewrite scl_relabel, ren_ren; exact Hf | exact Hs |].
    + intros l2 v2 E; apply (Hn (ren l0 l1 l2) (relabel_val l0 l1 v2)); rewrite <- (relabel_val_invol l0 l1 v), E; reflexivity.
    + exact (fp_applies_relabel l0 l1 _ _ _ Hk).
Qed.

Lemma borrow_at_relabel l0 l1 o p k b o' :
  borrow_at o p k b o' -> borrow_at (relabel_state l0 l1 o) p k (relabel_entry (relabel_val l0 l1) l0 l1 b) (relabel_state l0 l1 o').
Proof.
  destruct 1 as [o o' p v l Hr Hb Hl Hf | o o' p pi v l Hr Hb Hm Hs]; simpl.
  - pose proof (read_write_relabel l0 l1 _ _ _ _ _ _ Hr) as H; simpl in H; rewrite <- (relabel_val_ty l0 l1 v) in H.
    apply (MutBorrowAt _ _ _ _ _ H (relabel_no_bottoms _ _ _ Hb) (relabel_no_loans _ _ _ Hl)); rewrite scl_relabel, ren_ren; exact Hf.
  - rewrite <- (relabel_val_ty l0 l1 v).
    exact (SharedBorrowAt _ _ _ _ _ _ (read_at_relabel l0 l1 _ _ _ _ _ Hr) (relabel_no_bottoms _ _ _ Hb)
             (relabel_no_mut_loans _ _ _ Hm) (shr_borrow_at_relabel l0 l1 _ _ _ _ _ Hs)).
Qed.

Lemma borrow_evals_relabel l0 l1 o p V bc o' :
  borrow_evals o p V bc o' -> borrow_evals (relabel_state l0 l1 o) p V (relabel_content l0 l1 bc) (relabel_state l0 l1 o').
Proof.
  destruct 1 as [o o' p q k b Hb | o0 o1 o2 p k0 k1 b0 b1 H0 H1]; simpl.
  - exact (BorrowSingle _ _ _ _ _ _ (borrow_at_relabel l0 l1 _ _ _ _ _ Hb)).
  - apply (BorrowDouble _ (relabel_state l0 l1 o1)); [exact (borrow_at_relabel l0 l1 _ _ _ _ _ H0) |].
    pose proof (borrow_at_relabel l0 l1 _ _ _ _ _ H1) as H; rewrite !push_anon_relabel, <- entry_content_relabel in H; exact H.
Qed.

Lemma place_type_relabel l0 l1 o p : place_type (relabel_state l0 l1 o) p = place_type o p.
Proof. apply place_type_tys, relabel_state_tys. Qed.

Lemma rv_evals_relabel l0 l1 o r v o' :
  rv_evals o r v o' -> rv_evals (relabel_state l0 l1 o) r (relabel_val l0 l1 v) (relabel_state l0 l1 o').
Proof.
  destruct 1 as [o op v o' H | o o' p V t bc Ht Hv Hb].
  - exact (EOp _ _ _ _ (op_evals_relabel l0 l1 _ _ _ _ H)).
  - rewrite relabel_borrow; apply EBorrow; [rewrite place_type_relabel; exact Ht | exact Hv | exact (borrow_evals_relabel l0 l1 _ _ _ _ _ Hb)].
Qed.

Lemma assign_val_evals_relabel l0 l1 o p v o' :
  assign_val_evals o p v o' -> assign_val_evals (relabel_state l0 l1 o) p (relabel_val l0 l1 v) (relabel_state l0 l1 o').
Proof.
  destruct 1 as [o v p vp o'' Hr Hn]; rewrite push_anon_relabel; apply AssignValEvals; [exact (read_write_relabel l0 l1 _ _ _ _ _ _ Hr) |].
  unfold has_outer_loan; rewrite has_outer_loan_relabel; exact Hn.
Qed.

Lemma assign_evals_relabel l0 l1 o p r o' :
  assign_evals o p r o' -> assign_evals (relabel_state l0 l1 o) p r (relabel_state l0 l1 o').
Proof.
  destruct 1 as [o r v o' p o'' Hr Ha].
  exact (AssignEvals _ _ _ _ _ _ (rv_evals_relabel l0 l1 _ _ _ _ Hr) (assign_val_evals_relabel l0 l1 _ _ _ _ Ha)).
Qed.

Lemma pop_frame_relabel l0 l1 o v o' :
  pop_frame o v o' -> pop_frame (relabel_state l0 l1 o) (relabel_val l0 l1 v) (relabel_state l0 l1 o').
Proof.
  destruct 1 as [o fr v vi vl Hf Hli Hii Hb Hl].
  refine (PopFrame (relabel_state l0 l1 o) (map (relabel_frame l0 l1) fr) _
            (relabel_val l0 l1 vi) (relabel_val l0 l1 vl) _ _ _ (relabel_no_bottoms _ _ _ Hb) (relabel_no_loans _ _ _ Hl)).
  - unfold relabel_state; simpl; rewrite Hf; reflexivity.
  - unfold has_outer_loan; rewrite has_outer_loan_relabel; exact Hli.
  - unfold has_outer_loan; rewrite has_outer_loan_relabel; exact Hii.
Qed.

Lemma exit_fn_relabel l0 l1 p r r' :
  exit_fn p r r' -> exit_fn p (relabel_res l0 l1 r) (relabel_res l0 l1 r').
Proof.
  destruct 1 as [p | p o | p v o o' o'' Hp Ha]; simpl; try constructor.
  exact (ExitRet _ _ _ _ _ (pop_frame_relabel l0 l1 _ _ _ Hp) (assign_val_evals_relabel l0 l1 _ _ _ _ Ha)).
Qed.

Lemma unit_states_relabel l0 l1 R : unit_states (map (relabel_res l0 l1) R) = map (relabel_state l0 l1) (unit_states R).
Proof. induction R as [| [| [] o] R IH]; simpl; rewrite ?IH; reflexivity. Qed.

Lemma non_unit_relabel l0 l1 R : non_unit (map (relabel_res l0 l1) R) = map (relabel_res l0 l1) (non_unit R).
Proof. induction R as [| [| [] o] R IH]; simpl; rewrite ?IH; reflexivity. Qed.

Lemma stmt_evals_relabel l0 l1 pr o s n R :
  stmt_evals pr o s n R -> stmt_evals pr (relabel_state l0 l1 o) s n (map (relabel_res l0 l1) R).
Proof.
  revert o s n R; apply (stmt_evals_easy_induction (fun o s n R => stmt_evals pr (relabel_state l0 l1 o) s n (map (relabel_res l0 l1) R)));
    simpl; intros.
  - apply EStepZero.
  - apply EReturn.
  - apply EPanic.
  - exact (EReorg _ _ _ _ _ _ (env_reorg_relabel l0 l1 _ _ e) H).
  - rewrite map_app, concat_map, <- non_unit_relabel; apply (ESeq _ _ _ _ _ _ _ H).
    rewrite unit_states_relabel; clear - H0; induction H0; constructor; assumption.
  - exact (EAssign _ _ _ _ _ _ (assign_evals_relabel l0 l1 _ _ _ _ a)).
  - rewrite map_app; pose proof (read_at_relabel l0 l1 _ _ _ _ _ H) as Hr.
    pose proof (state_updates_relabel l0 l1 _ _ _ _ H1) as H1'; pose proof (state_updates_relabel l0 l1 _ _ _ _ H2) as H2'.
    simpl in H1', H2'; rewrite relabel_sym in H1', H2'.
    destruct H0 as [[-> ->] | [-> ->]].
    + exact (EMatchSymbolic _ _ _ _ _ _ _ _ 0 _ _ _ _ _ _ _ Hr (or_introl (conj eq_refl eq_refl)) H1' H2' H4 H6).
    + exact (EMatchSymbolic _ _ _ _ _ _ _ _ (ren l0 l1 l) _ _ _ _ _ _ _ Hr (or_intror (conj eq_refl eq_refl)) H1' H2' H4 H6).
  - pose proof (read_relabel l0 l1 _ _ _ _ r) as Hr; destruct o0 as [-> | ->].
    + exact (EMatchLeft _ _ _ 0 _ _ _ _ _ _ _ Hr (or_introl eq_refl) H).
    + exact (EMatchLeft _ _ _ (ren l0 l1 l) _ _ _ _ _ _ _ Hr (or_intror eq_refl) H).
  - pose proof (read_relabel l0 l1 _ _ _ _ r) as Hr; destruct o0 as [-> | ->].
    + exact (EMatchRight _ _ 0 _ _ _ _ _ _ _ _ Hr (or_introl eq_refl) H).
    + exact (EMatchRight _ _ (ren l0 l1 l) _ _ _ _ _ _ _ _ Hr (or_intror eq_refl) H).
  - apply (ECall fn0 _ fndec op (relabel_val l0 l1 opv) _ (relabel_state l0 l1 om) p n (map (relabel_res l0 l1) body_res) _ i
             (op_evals_relabel l0 l1 _ _ _ _ o)).
    + unfold val_ty; rewrite relabel_val_ty; exact v.
    + unfold relabel_state in H; cbn [frames anons abs map locv inv retv] in H; rewrite !relabel_bot in H; exact H.
    + clear - e; induction e; constructor; [exact (exit_fn_relabel l0 l1 _ _ _ H) | exact IHe].
  - apply ENil.
Qed.

(** * The swap is symmetric, and fixes a state holding neither label *)

Lemma relabel_val_sym l0 l1 v : relabel_val l1 l0 v = relabel_val l0 l1 v.
Proof.
  revert v; apply (val_ind_mut
    (fun v => relabel_val l1 l0 v = relabel_val l0 l1 v)
    (fun b => relabel_entry (relabel_val l1 l0) l1 l0 b = relabel_entry (relabel_val l0 l1) l0 l1 b)
    (fun bc => relabel_content l1 l0 bc = relabel_content l0 l1 bc)); simpl.
  - reflexivity.
  - intros a Ha b Hb; rewrite Ha, Hb; reflexivity.
  - intros a Ha t; rewrite Ha; reflexivity.
  - intros t a Ha; rewrite Ha; reflexivity.
  - reflexivity.
  - intros l t; f_equal; unfold ren; destruct (Nat.eqb_spec l l0), (Nat.eqb_spec l l1); congruence.
  - intros l a Ha; rewrite Ha; f_equal; unfold ren; destruct (Nat.eqb_spec l l0), (Nat.eqb_spec l l1); congruence.
  - intros t bc Hbc; f_equal; destruct bc; exact Hbc.
  - reflexivity.
  - reflexivity.
  - intros l a Ha; rewrite Ha; f_equal; unfold ren; destruct (Nat.eqb_spec l l0), (Nat.eqb_spec l l1); congruence.
  - intros l t; f_equal; unfold ren; destruct (Nat.eqb_spec l l0), (Nat.eqb_spec l l1); congruence.
  - reflexivity.
  - intros q b Hb; rewrite Hb; reflexivity.
  - intros b0 H0 b1 H1; rewrite H0, H1; reflexivity.
Qed.

Lemma relabel_state_sym l0 l1 o : relabel_state l1 l0 o = relabel_state l0 l1 o.
Proof.
  destruct o as [fr an ab]; unfold relabel_state; simpl; f_equal.
  - apply map_ext; intro f; rewrite !(relabel_val_sym l0 l1); reflexivity.
  - apply map_ext; intro v; apply relabel_val_sym.
  - apply map_ext; intro a; apply map_ext; intro v; apply relabel_val_sym.
Qed.

Lemma relabel_state_absent l0 l1 o :
  ~ state_contains_loc l0 o -> ~ state_contains_loc l1 o -> relabel_state l0 l1 o = o.
Proof.
  intros H0 H1.
  assert (Hv : forall w, In w (state_vals o) -> relabel_val l0 l1 w = w)
    by (intros w Hw; apply relabel_val_absent; [exact (fresh_vals _ _ _ H0 Hw) | exact (fresh_vals _ _ _ H1 Hw)]).
  destruct o as [fr an ab]; unfold relabel_state; simpl; unfold state_vals in Hv; simpl in Hv.
  f_equal.
  - rewrite <- (map_id fr) at 2; apply map_ext_in; intros [lv iv rv] Hf; simpl.
    assert (Hin : forall w, In w [lv; iv; rv] -> relabel_val l0 l1 w = w).
    { intros w Hw; apply Hv, in_or_app; left; apply in_flat_map; exists {| locv := lv; inv := iv; retv := rv |};
        split; [exact Hf | exact Hw]. }
    rewrite (Hin lv), (Hin iv), (Hin rv); simpl; auto.
  - rewrite <- (map_id an) at 2; apply map_ext_in; intros v Hin; apply Hv; apply in_or_app; right; apply in_or_app; left; exact Hin.
  - rewrite <- (map_id ab) at 2; apply map_ext_in; intros a Ha.
    rewrite <- (map_id a) at 2; apply map_ext_in; intros v Hin; apply Hv.
    apply in_or_app; right; apply in_or_app; right; apply in_concat; exists a; split; assumption.
Qed.

Lemma relabel_content_upd l0 l1 q e bc :
  relabel_content l0 l1 (content_upd q (fun _ => e) bc) =
  content_upd q (fun _ => relabel_entry (relabel_val l0 l1) l0 l1 e) (relabel_content l0 l1 bc).
Proof. destruct bc as [q' b | b0 b1]; simpl; [destruct (vp_eqb q q') | destruct q]; reflexivity. Qed.

Lemma state_vals_relabel l0 l1 o :
  state_vals (relabel_state l0 l1 o) = map (relabel_val l0 l1) (state_vals o).
Proof.
  unfold state_vals, relabel_state; simpl; rewrite !map_app; f_equal; [| f_equal].
  - induction (frames o) as [| f fr IH]; simpl; [reflexivity | rewrite IH; reflexivity].
  - rewrite concat_map; reflexivity.
Qed.
