(*! What a refinement keeps of a frame value: below a frame path without
    shared loans, a value on the right has one on the left of the same
    type, with an outer loan or a bottom or loan only where the right one
    has one. *)

From Stdlib Require Import List Bool Relations.Relation_Operators Relations.Operators_Properties.
Require Import Mechanization.semantics.views.combined.PlusSemantics.
Require Import Mechanization.semantics.common.data.Base Mechanization.proofs.common.lib Mechanization.proofs.common.operations.CommonOperations.
Require Import Mechanization.proofs.views.common.operations.ViewsOperations.
Require Import Mechanization.proofs.views.symbolic.operations.ValueOperations.
Require Import Mechanization.proofs.views.combined.PlusSemantics.
Require Import Mechanization.proofs.views.combined.Relabel.
Import ListNotations.

Definition bot_or_loan (v : val) : Prop := has_bottom v \/ has_mut_loan v \/ has_shr_loan v.

Definition vrel (vl vr : val) : Prop :=
  ty_of vl = ty_of vr /\ (has_outer_loan vl -> has_outer_loan vr) /\ (bot_or_loan vl -> bot_or_loan vr).

Lemma vrel_refl v : vrel v v.
Proof. repeat split; auto. Qed.

Lemma vrel_trans a b c : vrel a b -> vrel b c -> vrel a c.
Proof. intros (E1 & O1 & B1) (E2 & O2 & B2); repeat split; [congruence | auto | auto]. Qed.

(** A node that makes its value a [bot_or_loan]. *)
Definition bad_node (x : val) : Prop :=
  match x with
  | VBot _ | VMutLoan _ _ | VShrLoan _ _ => True
  | VBorrow _ bc => has_dead_entry bc
  | _ => False
  end.

Lemma bot_or_loan_node v : bot_or_loan v <-> exists dp x, dp_applies dp v x /\ bad_node x.
Proof.
  split.
  - intros [[(dp & t & H) | (dp & t & bc & H & Hd)] | [(dp & l & t & H) | (dp & l & w & H)]];
      eexists dp, _; split; try exact H; simpl; auto.
  - intros (dp & x & H & Hb); destruct x; simpl in Hb; try contradiction.
    + left; left; exists dp, t; exact H.
    + right; left; exists dp, l, t; exact H.
    + right; right; exists dp, l, x; exact H.
    + left; right; exists dp, t, b; split; assumption.
Qed.

Lemma bad_node_shape x x' : node_shape x' = node_shape x -> bad_node x -> bad_node x'.
Proof.
  intros E Hb; destruct x; simpl in Hb; try contradiction.
  1-3: destruct x'; simpl in E; try (destruct b; discriminate); try discriminate; simpl; exact I.
  destruct Hb as (q & k & He).
  destruct x' as [| | | | | | | t' bc' | |]; simpl in E; try (destruct b; discriminate).
  destruct b as [q0 [l0 a0 | l0 a0 | k0] | [l0 a0 | l0 a0 | k0] [l1 a1 | l1 a1 | k1]],
           bc' as [q0' [l0' a0' | l0' a0' | k0'] | [l0' a0' | l0' a0' | k0'] [l1' a1' | l1' a1' | k1']];
    simpl in E; try discriminate; injection E; intros; subst; inversion He; subst; eexists _, _; constructor.
Qed.

Lemma bot_or_loan_at dp v x : dp_applies dp v x -> bot_or_loan x -> bot_or_loan v.
Proof.
  intros H Hb; apply bot_or_loan_node in Hb as (dp' & y & Hy & Hn).
  apply bot_or_loan_node; exists (dp ++ dp'), y; split; [exact (dp_applies_app _ _ _ _ _ H Hy) | exact Hn].
Qed.

Lemma outer_set s v old w :
  dp_applies s v old -> (has_outer_loan old -> has_outer_loan w) -> has_outer_loan v -> has_outer_loan (val_set s v w).
Proof.
  unfold has_outer_loan, val_set; induction 1; simpl; intros Hw Hv; auto; try discriminate.
  all: apply orb_true_iff in Hv as [Hv | Hv]; apply orb_true_iff; auto.
Qed.

Lemma outer_unloan s v old w :
  dp_applies s v old -> In PiUnloan s -> has_outer_loan_b (val_set s v w) = has_outer_loan_b v.
Proof.
  unfold val_set; induction 1; simpl; intro Hin; try contradiction; try reflexivity.
  all: destruct Hin as [Hin | Hin]; [discriminate |]; rewrite (IHdp_applies Hin); reflexivity.
Qed.

Lemma bl_set s v old w :
  dp_applies s v old -> ty_of w = ty_of old -> (bot_or_loan old -> bot_or_loan w) ->
  bot_or_loan v -> bot_or_loan (val_set s v w).
Proof.
  intros Hs Ht Hw Hv; apply bot_or_loan_node in Hv as (dp & x & Hx & Hn).
  destruct (dp_cases dp s) as [[[| seg r] ->] | [(seg & r & ->) | Hd]].
  - rewrite app_nil_r in *.
    apply (bot_or_loan_at dp _ w); [exact (val_map_applies _ _ _ (fun _ => w) Hs) |].
    apply Hw, bot_or_loan_node; exists [], old; split; [constructor | rewrite (dp_applies_det _ _ _ _ Hs Hx); exact Hn].
  - destruct (dp_applies_split _ _ _ _ Hs) as (y & Hy & Hr); rewrite (dp_applies_det _ _ _ _ Hy Hx) in Hr.
    apply bot_or_loan_node; exists dp, (val_map (seg :: r) (fun _ => w) x); split.
    + unfold val_set; rewrite val_map_app; exact (val_map_applies _ _ _ _ Hx).
    + apply (bad_node_shape x); [exact (node_shape_map _ _ _ _ _ Hr Ht) | exact Hn].
  - destruct (dp_applies_split _ _ _ _ Hx) as (y & Hy & Hr); rewrite (dp_applies_det _ _ _ _ Hy Hs) in Hr.
    apply (bot_or_loan_at s _ w); [exact (val_map_applies _ _ _ _ Hs) |].
    apply Hw; apply bot_or_loan_node; exists (seg :: r), x; split; assumption.
  - apply bot_or_loan_node; exists dp, x; split; [| exact Hn].
    apply val_map_disjoint_applies; [intros [P | P]; apply Hd; [right | left]; exact P | exact Hx].
Qed.

(** Writing [w] over [old] keeps [vrel] at the place and at every path below it. *)
Definition vrel_below (old w : val) : Prop :=
  vrel old w /\
  forall s x, s <> [] -> ~ In PiUnloan s -> dp_applies s w x -> exists y, dp_applies s old y /\ vrel y x.

Lemma vrel_set s v old w : dp_applies s v old -> vrel old w -> vrel v (val_set s v w).
Proof.
  intros Hs (Ht & Ho & Hb); split; [symmetry; exact (val_set_ty _ _ _ _ Hs (eq_sym Ht)) |].
  split; [exact (outer_set _ _ _ _ Hs Ho) | exact (bl_set _ _ _ _ Hs (eq_sym Ht) Hb)].
Qed.

Lemma state_updates_back p o1 w o2 old : state_updates p o1 w o2 -> fp_applies p o1 old -> o1 = state_write p o2 old.
Proof.
  intros Hu Ho; apply state_updates_write in Hu as [_ ->].
  rewrite state_write_write; symmetry; exact (state_write_self _ _ _ Ho).
Qed.

Lemma update_back p o1 w o2 old n x d v :
  state_updates p o1 w o2 -> fp_applies p o1 old -> vrel_below old w -> ~ In PiUnloan d ->
  fp_applies (Inframes n x, d) o2 v -> exists v', fp_applies (Inframes n x, d) o1 v' /\ vrel v' v.
Proof.
  intros Hu Ho (Hrel & Hch) Hd Hv.
  pose proof (state_updates_back _ _ _ _ _ Hu Ho) as Eo.
  pose proof Hu as Hu'; apply state_updates_write in Hu' as [_ Eo2].
  destruct p as [va dp].
  assert (Hdis : fp_disjoint (va, dp) (Inframes n x, d) -> exists v', fp_applies (Inframes n x, d) o1 v' /\ vrel v' v).
  { intro Hj; exists v; split; [rewrite Eo; exact (state_map_disjoint_applies _ _ _ _ _ Hj Hv) | apply vrel_refl]. }
  destruct (val_addr_eq_dec va (Inframes n x)) as [-> | Hne];
    [| apply Hdis; intros [[E _] | [E _]]; simpl in E; congruence].
  destruct (dp_cases dp d) as [[[| seg r] ->] | [(seg & r & ->) | Hj]].
  - rewrite app_nil_r in Hv; rewrite (fp_applies_det _ _ _ _ Hv (state_updates_applies _ _ _ _ Hu)).
    exists old; split; [rewrite app_nil_r; exact Ho | exact Hrel].
  - rewrite Eo2 in Hv; unfold state_write in Hv.
    pose proof (state_map_below _ _ _ _ _ _ _ Ho Hv) as Hr.
    destruct (Hch (seg :: r) v ltac:(discriminate) ltac:(intro C; apply Hd; apply in_or_app; right; exact C) Hr) as (y & Hy & Hyv).
    exists y; split; [exact (fp_applies_app (Inframes n x, dp) (seg :: r) _ _ _ Ho Hy) | exact Hyv].
  - destruct Ho as [big [Hg Hb]]; destruct (dp_applies_split _ _ _ _ Hb) as (v' & Hv' & Hr).
    assert (Hq : fp_applies (Inframes n x, d) o1 v') by (exists big; split; assumption).
    exists v'; split; [exact Hq |].
    rewrite Eo2, (state_write_nest _ _ _ _ _ _ Hq) in Hv.
    rewrite (fp_applies_det _ _ _ _ Hv (state_map_applies _ _ _ _ Hq)); exact (vrel_set _ _ _ _ Hr Hrel).
  - apply Hdis; intros [[_ P] | [_ P]]; apply Hj; [left | right]; exact P.
Qed.

Lemma update_back_unloan p o1 w o2 n x d v :
  state_updates p o1 w o2 -> In PiUnloan (snd p) -> ~ In PiUnloan d ->
  fp_applies (Inframes n x, d) o2 v -> exists v', fp_applies (Inframes n x, d) o1 v' /\ vrel v' v.
Proof.
  intros Hu Hin Hd Hv.
  destruct (state_updates_old _ _ _ _ Hu) as (old & Ho & Ht).
  pose proof (state_updates_back _ _ _ _ _ Hu Ho) as Eo.
  pose proof Hu as Hu'; apply state_updates_write in Hu' as [_ Eo2].
  destruct p as [va dp]; simpl in Hin.
  assert (Hdis : fp_disjoint (va, dp) (Inframes n x, d) -> exists v', fp_applies (Inframes n x, d) o1 v' /\ vrel v' v).
  { intro Hj; exists v; split; [rewrite Eo; exact (state_map_disjoint_applies _ _ _ _ _ Hj Hv) | apply vrel_refl]. }
  destruct (val_addr_eq_dec va (Inframes n x)) as [-> | Hne];
    [| apply Hdis; intros [[E _] | [E _]]; simpl in E; congruence].
  destruct (dp_cases dp d) as [[r ->] | [(seg & r & ->) | Hj]].
  - exfalso; apply Hd; apply in_or_app; left; exact Hin.
  - destruct Ho as [big [Hg Hb]]; destruct (dp_applies_split _ _ _ _ Hb) as (v' & Hv' & Hr).
    assert (Hq : fp_applies (Inframes n x, d) o1 v') by (exists big; split; assumption).
    exists v'; split; [exact Hq |].
    rewrite Eo2, (state_write_nest _ _ _ _ _ _ Hq) in Hv.
    rewrite (fp_applies_det _ _ _ _ Hv (state_map_applies _ _ _ _ Hq)).
    assert (Hu2 : In PiUnloan (seg :: r)) by (apply in_app_or in Hin as [C | C]; [contradiction | exact C]).
    split; [symmetry; exact (val_set_ty _ _ _ _ Hr Ht) |].
    split; [unfold has_outer_loan; rewrite (outer_unloan _ _ _ _ Hr Hu2); exact (fun H => H) |].
    intros _; destruct (in_split _ _ Hu2) as (r1 & r2 & Er); rewrite Er in Hr.
    destruct (dp_applies_split _ _ _ _ Hr) as (y & Hy & Hy2); inversion Hy2 as [| | | | | ? ? l0 ? Hy3 |]; subst.
    apply bot_or_loan_node; exists r1, (val_map (PiUnloan :: r2) (fun _ => w) (VShrLoan l0 v0)); split.
    + unfold val_set; rewrite Er, val_map_app; exact (val_map_applies _ _ _ _ Hy).
    + simpl; exact I.
  - apply Hdis; intros [[_ P] | [_ P]]; apply Hj; [left | right]; exact P.
Qed.

Lemma sym_below v : val_has_no_locs v -> no_bottoms v -> vrel_below v (VSymbolic (ty_of v)).
Proof.
  intros Hn Hb; split; [split; [reflexivity | split] |].
  - intro Ho; exfalso; exact (no_locs_no_outer _ Hn Ho).
  - intros [Hbot | [(dp & l & t & H) | (dp & l & w & H)]]; exfalso; [exact (Hb Hbot) | |];
      apply (Hn l); econstructor; [exact H | apply IsMutLoan | exact H | apply IsShrLoan].
  - intros s x Hs _ H; inversion H; subst; contradiction.
Qed.

Lemma bot_below v : ~ has_outer_loan v -> vrel_below v (VBot (ty_of v)).
Proof.
  intro Hn; split; [split; [reflexivity | split] |].
  - intro Ho; exfalso; exact (Hn Ho).
  - intros _; left; left; exists [], (ty_of v); constructor.
  - intros s x Hs _ H; inversion H; subst; contradiction.
Qed.

Lemma dead_upd q l bc : has_dead_entry bc -> has_dead_entry (content_upd q (set_label l) bc).
Proof.
  intros (q' & k & He); exists q', k.
  destruct (viewpoint_eq_dec q' q) as [-> | Hne];
    [exact (content_upd_applies _ _ _ (set_label l) He) | exact (content_upd_other _ _ _ _ _ Hne He)].
Qed.

Lemma view_upd q l bc : view_of (content_upd q (set_label l) bc) = view_of bc.
Proof. destruct bc as [q0 b | b0 b1]; simpl; [destruct (vp_eqb q q0) | destruct q]; simpl; try destruct b; try destruct b0; try destruct b1; reflexivity. Qed.

Lemma relabel_below q l u : vrel_below u (relabel_node q l u).
Proof.
  split; [split; [| split] |].
  - destruct u; simpl; rewrite ?view_upd; reflexivity.
  - destruct u; simpl; auto.
  - intro Hb; apply bot_or_loan_node in Hb as (dp & x & Hx & Hn); apply bot_or_loan_node.
    destruct dp as [| seg r].
    + inversion Hx; subst; exists [], (relabel_node q l x); split; [constructor |].
      destruct x; simpl in *; auto; exact (dead_upd _ _ _ Hn).
    + exists (seg :: r), x; split; [apply relabel_node_applies_any; exact Hx | exact Hn].
  - intros [| seg r] x Hs _ H; [contradiction |]; exists x; split; [apply (relabel_node_applies_any q l); exact H | apply vrel_refl].
Qed.

Lemma entry_back fea o b l o1 n x d v :
  fea_applies fea o b -> state_updates_entry fea o (set_label l b) o1 -> ~ In PiUnloan d ->
  fp_applies (Inframes n x, d) o1 v -> exists v', fp_applies (Inframes n x, d) o v' /\ vrel v' v.
Proof.
  intros Hb Hu Hd Hv; apply (state_updates_entry_label _ _ _ _ _ Hb) in Hu.
  destruct (fea_applies_inv _ _ _ Hb) as (t & bc & Hp & _).
  rewrite (state_map_at _ _ _ _ Hp) in Hu.
  pose proof (relabel_below (fea_vp fea) l (VBorrow t bc)) as Hr.
  apply (update_back _ _ _ _ _ _ _ _ _ (proj2 (state_updates_write _ _ _ _) (conj (ex_intro _ _ (conj Hp (eq_sym (proj1 (proj1 Hr))))) Hu)) Hp Hr Hd Hv).
Qed.

Lemma kill_below t bc q b k bc' :
  vp_applies q bc b -> entry_mode b = k -> borrow_updates q bc (BDead k) bc' -> vrel_below (VBorrow t bc) (VBorrow t bc').
Proof.
  intros He Ek Hb; split; [split; [| split] |].
  - simpl; rewrite (borrow_updates_view _ _ _ _ _ Hb He (eq_sym Ek)); reflexivity.
  - intro H; exact H.
  - intros _; apply bot_or_loan_node; exists [], (VBorrow t bc'); split; [constructor |].
    exists q, k; exact (borrow_updates_new _ _ _ _ Hb).
  - intros [| seg r] y Hs _ H; [contradiction |].
    inversion H as [| | | | | | t' bc'' q' l v0 ? ? He' Hr]; subst.
    destruct (viewpoint_eq_dec q' q) as [-> | Hne];
      [pose proof (vp_applies_det _ _ _ _ He' (borrow_updates_new _ _ _ _ Hb)) as E; discriminate E |].
    exists y; split; [exact (DPUnbor _ _ _ _ _ _ _ (borrow_updates_back _ _ _ _ _ _ Hb Hne He') Hr) | apply vrel_refl].
Qed.

Lemma kill_back fea o b k o1 n x d v :
  fea_applies fea o b -> entry_mode b = k -> state_updates_entry fea o (BDead k) o1 -> ~ In PiUnloan d ->
  fp_applies (Inframes n x, d) o1 v -> exists v', fp_applies (Inframes n x, d) o v' /\ vrel v' v.
Proof.
  intros Hb Ek Hu Hd Hv; destruct (state_updates_entry_inv _ _ _ _ Hu) as (t & bc & bc' & Hp & Hbu & Hu').
  destruct (fea_applies_inv _ _ _ Hb) as (t0 & bc0 & Hp0 & He).
  injection (fp_applies_det _ _ _ _ Hp Hp0) as -> ->.
  exact (update_back _ _ _ _ _ _ _ _ _ Hu' Hp0 (kill_below t0 bc0 _ _ _ _ He Ek Hbu) Hd Hv).
Qed.

Lemma replace_back feas olds news o o' :
  replace_entries_at feas olds news o o' -> Forall2 (fun b b' => exists l, b' = set_label l b) olds news ->
  forall n x d v, ~ In PiUnloan d -> fp_applies (Inframes n x, d) o' v ->
  exists v', fp_applies (Inframes n x, d) o v' /\ vrel v' v.
Proof.
  induction 1 as [o | feas bs bs' fea b b' o o' o'' Hr IH Hfa Hup]; intros HF n x d v Hd Hv.
  - exists v; split; [exact Hv | apply vrel_refl].
  - inversion HF as [| ? ? ? ? (l & ->) HF']; subst.
    destruct (entry_back _ _ _ _ _ _ _ _ _ Hfa Hup Hd Hv) as (v1 & Hv1 & R1).
    destruct (IH HF' _ _ _ _ Hd Hv1) as (v2 & Hv2 & R2).
    exists v2; split; [exact Hv2 | exact (vrel_trans _ _ _ R2 R1)].
Qed.

Lemma bad_node_relabel l0 l1 x : bad_node x -> bad_node (relabel_val l0 l1 x).
Proof.
  destruct x; simpl; auto.
  intros (q & k & He); exists q, k; exact (vp_relabel l0 l1 _ _ _ He).
Qed.

Lemma relabel_back l0 l1 o n x d v :
  fp_applies (Inframes n x, d) (relabel_state l0 l1 o) v ->
  exists v', fp_applies (Inframes n x, d) o v' /\ vrel v' v.
Proof.
  intro Hv; exists (relabel_val l0 l1 v); split.
  - pose proof (fp_applies_relabel l0 l1 _ _ _ Hv) as H; rewrite relabel_state_invol in H; exact H.
  - split; [apply relabel_val_ty |]; split.
    + unfold has_outer_loan; rewrite has_outer_loan_relabel; exact (fun H => H).
    + intro Hb; apply bot_or_loan_node in Hb as (dp & y & Hy & Hn); apply bot_or_loan_node.
      exists dp, (relabel_val l0 l1 y); split; [| exact (bad_node_relabel _ _ _ Hn)].
      pose proof (dp_relabel l0 l1 _ _ _ Hy) as H; rewrite relabel_val_invol in H; exact H.
Qed.

Lemma frames_same o o' n x d v : frames o' = frames o -> fp_applies (Inframes n x, d) o' v -> fp_applies (Inframes n x, d) o v.
Proof. intros E [b [Hg Hd]]; exists b; split; [simpl in *; rewrite <- E; exact Hg | exact Hd]. Qed.

Lemma le1_down o1 o2 n x d v :
  le1 o1 o2 -> ~ In PiUnloan d -> fp_applies (Inframes n x, d) o2 v ->
  exists v', fp_applies (Inframes n x, d) o1 v' /\ vrel v' v.
Proof.
  intros Hle Hd Hv.
  assert (Hsame : frames o2 = frames o1 -> exists v', fp_applies (Inframes n x, d) o1 v' /\ vrel v' v)
    by (intro E; exists v; split; [exact (frames_same _ _ _ _ _ _ E Hv) | apply vrel_refl]).
  destruct Hle as [frame w anons' abs' a Hta | fp w ov os Hw Hu Hnl Hnb Hni Hnp | fp ov ob w Hw Hu Hol Hin Hnp
                  | fea l w o o' Hna Hnbv Hb Hu
                  | frame anons' abs_tl a0 a1 a Hm | l0 l1 fea w ob0 ob1 Hf Hb Hu | o o' fp l w Hin Hgb Hnc
                  | k l0 l1 w o o' Hf Hnb Hnm Hnbr Hc [feas Hrep] | frame anons' abs1 abs2 Hp | frame anons' a a' abs_tl Hp
                  | frame anons1 anons2 abs' Hp | frame anons' abs_tl a l t Hcov | frame anons' abs'
                  | t o | t bc o Had | o l w Hc | l0 l1 o Hpre Hf]; try (apply Hsame; reflexivity).
  (* LeToSymbolic *)
  - exact (update_back _ _ _ _ _ _ _ _ _ Hu Hw (sym_below _ Hnl Hnb) Hd Hv).
  (* LeMoveValue *)
  - exact (update_back _ _ _ _ _ _ _ _ _ Hu Hw (bot_below _ Hol) Hd Hv).
  (* LeMoveEntry *)
  - apply (frames_same o' _) in Hv; [| reflexivity]; exact (kill_back _ _ _ _ _ _ _ _ _ Hb eq_refl Hu Hd Hv).
  (* LeReborrowMutBorrow *)
  - exact (entry_back _ _ (BMut l0 w) l1 _ _ _ _ _ Hb Hu Hd Hv).
  (* LeEndSharedLoan *)
  - inversion Hgb as [fp' u0 o0 w0 o0' Hni Hw Hu | w0 e FR an abs_hd a_hd a_tl abs_tl Hnl]; subst; [| apply Hsame; reflexivity].
    destruct Hin as [Hab | Hun]; [contradiction | exact (update_back_unloan _ _ _ _ _ _ _ _ Hu Hun Hd Hv)].
  (* LeReborrowSharedBorrow *)
  - refine (replace_back _ _ _ _ _ Hrep _ _ _ _ _ Hd Hv).
    clear; induction k; simpl; constructor; [exists l1; reflexivity | exact IHk].
  (* LeRename *)
  - exact (relabel_back _ _ _ _ _ _ _ Hv).
Qed.

Theorem le_down o1 o2 n x d v :
  le_sharp o1 o2 -> ~ In PiUnloan d -> fp_applies (Inframes n x, d) o2 v ->
  exists v', fp_applies (Inframes n x, d) o1 v' /\ vrel v' v.
Proof.
  intro H; revert v; induction H as [o1 o2 H | o | o1 o2 o3 H12 IH12 H23 IH23]; intros v Hd Hv.
  - exact (le1_down _ _ _ _ _ _ H Hd Hv).
  - exists v; split; [exact Hv | apply vrel_refl].
  - destruct (IH23 _ Hd Hv) as (v2 & Hv2 & R2); destruct (IH12 _ Hd Hv2) as (v1 & Hv1 & R1).
    exists v1; split; [exact Hv1 | exact (vrel_trans _ _ _ R1 R2)].
Qed.

(** Outside [MImm] a place resolves by the value alone, at its root. *)
Lemma pa_shift o pi v pc k pi' :
  k <> MImm -> place_address_aux o pi v pc k pi' ->
  fst pi' = fst pi /\ forall va o2, place_address_aux o2 (va, snd pi) v pc k (va, snd pi').
Proof.
  intros Hk H; induction H; try (exfalso; exact (Hk eq_refl)).
  1: split; [reflexivity | intros; apply PABase].
  all: destruct (IHplace_address_aux Hk) as [E IH]; split; [exact E | intros va o2].
  1: apply PAProjSumLeft; exact (IH va o2).
  1: apply PAProjSumRight; exact (IH va o2).
  1: apply PAProjPairLeft; exact (IH va o2).
  1: apply PAProjPairRight; exact (IH va o2).
  eapply PADerefMutBor; [eassumption | assumption | exact (IH va o2)].
Qed.

Lemma child_down a b n x d0 seg vb cb vl :
  le_sharp a b -> ~ In PiUnloan d0 -> seg <> PiUnloan ->
  fp_applies (Inframes n x, d0) b vb -> dp_applies [seg] vb cb -> fp_applies (Inframes n x, d0) a vl ->
  exists cl, dp_applies [seg] vl cl /\ ty_of vl = ty_of vb.
Proof.
  intros Hle Hd Hs Hb Hc Ha.
  destruct (le_down _ _ _ _ _ _ Hle Hd Hb) as (vl' & Hvl' & (Ety & _)); rewrite (fp_applies_det _ _ _ _ Hvl' Ha) in Ety.
  destruct (le_down _ _ n x (d0 ++ [seg]) cb Hle) as (cl & Hcl & _).
  - intro Hin; apply in_app_or in Hin as [Hin | [Hin | []]]; [exact (Hd Hin) | exact (Hs Hin)].
  - exact (fp_applies_app _ [seg] _ _ _ Hb Hc).
  - exists cl; split; [exact (fp_applies_below _ _ _ _ _ _ Ha Hcl) | exact Ety].
Qed.

(** A place resolved without the shared-loan step resolves alike on the left. *)
Lemma pa_down a b n x d0 vb pc k pi :
  le_sharp a b -> k <> MImm -> ~ In PiUnloan d0 -> fp_applies (Inframes n x, d0) b vb ->
  place_address_aux b (Inframes n x, d0) vb pc k pi ->
  forall vl, fp_applies (Inframes n x, d0) a vl -> place_address_aux a (Inframes n x, d0) vl pc k pi.
Proof.
  intros Hle Hk Hd Hb Hpa; remember (Inframes n x, d0) as p0 eqn:Ep; revert d0 Hd Hb Ep.
  induction Hpa as [o pi0 v k0 | o pi0 v t p k0 pi' Hp IH | o pi0 v t p k0 pi' Hp IH | o pi0 v0 v1 p k0 pi' Hp IH
                   | o pi0 v0 v1 p k0 pi' Hp IH | o pi0 v p l pi' Hne Hp IH | o pi0 t bc q l v p k0 pi' He Hmv Hp IH
                   | o pi0 pi' t bc q l u v p pi'' He Hf Hp IH];
    intros d0 Hd Hb Ep vl Ha; subst pi0; try (exfalso; exact (Hk eq_refl)).
  all: assert (Hnu : forall seg, seg <> PiUnloan -> ~ In PiUnloan (d0 ++ [seg]))
         by (intros seg Hs Hin; apply in_app_or in Hin as [Hin | [Hin | []]]; [exact (Hd Hin) | exact (Hs Hin)]).
  - apply PABase.
  - destruct (child_down _ _ _ _ _ (PiProj 0) _ _ _ Hle Hd ltac:(discriminate) Hb (DPLeft _ _ _ _ (DPNil _)) Ha) as (cl & Hc & Ety).
    inversion Hc; subst; repeat match goal with H : dp_applies [] _ _ |- _ => inversion H; clear H; subst end;
    simpl in Ety; try discriminate; injection Ety as _ ->.
    apply PAProjSumLeft; apply (IH Hle Hk (d0 ++ [PiProj 0])); [exact (Hnu (PiProj 0) ltac:(discriminate)) | | reflexivity |].
    + exact (fp_applies_app _ [PiProj 0] _ _ _ Hb (DPLeft _ _ _ _ (DPNil _))).
    + exact (fp_applies_app _ [PiProj 0] _ _ _ Ha Hc).
  - destruct (child_down _ _ _ _ _ (PiProj 1) _ _ _ Hle Hd ltac:(discriminate) Hb (DPRight _ _ _ _ (DPNil _)) Ha) as (cl & Hc & Ety).
    inversion Hc; subst; repeat match goal with H : dp_applies [] _ _ |- _ => inversion H; clear H; subst end;
    simpl in Ety; try discriminate; injection Ety as -> _.
    apply PAProjSumRight; apply (IH Hle Hk (d0 ++ [PiProj 1])); [exact (Hnu (PiProj 1) ltac:(discriminate)) | | reflexivity |].
    + exact (fp_applies_app _ [PiProj 1] _ _ _ Hb (DPRight _ _ _ _ (DPNil _))).
    + exact (fp_applies_app _ [PiProj 1] _ _ _ Ha Hc).
  - destruct (child_down _ _ _ _ _ (PiProj 0) _ _ _ Hle Hd ltac:(discriminate) Hb (DPPair0 _ _ _ _ (DPNil _)) Ha) as (cl & Hc & Ety).
    inversion Hc; subst; repeat match goal with H : dp_applies [] _ _ |- _ => inversion H; clear H; subst end;
    simpl in Ety; try discriminate.
    apply PAProjPairLeft; apply (IH Hle Hk (d0 ++ [PiProj 0])); [exact (Hnu (PiProj 0) ltac:(discriminate)) | | reflexivity |].
    + exact (fp_applies_app _ [PiProj 0] _ _ _ Hb (DPPair0 _ _ _ _ (DPNil _))).
    + exact (fp_applies_app _ [PiProj 0] _ _ _ Ha Hc).
  - destruct (child_down _ _ _ _ _ (PiProj 1) _ _ _ Hle Hd ltac:(discriminate) Hb (DPPair1 _ _ _ _ (DPNil _)) Ha) as (cl & Hc & Ety).
    inversion Hc; subst; repeat match goal with H : dp_applies [] _ _ |- _ => inversion H; clear H; subst end;
    simpl in Ety; try discriminate.
    apply PAProjPairRight; apply (IH Hle Hk (d0 ++ [PiProj 1])); [exact (Hnu (PiProj 1) ltac:(discriminate)) | | reflexivity |].
    + exact (fp_applies_app _ [PiProj 1] _ _ _ Hb (DPPair1 _ _ _ _ (DPNil _))).
    + exact (fp_applies_app _ [PiProj 1] _ _ _ Ha Hc).
  - destruct (child_down _ _ _ _ _ (PiUnbor q) _ _ _ Hle Hd ltac:(discriminate) Hb (DPUnbor _ _ _ _ _ _ _ He (DPNil _)) Ha) as (cl & Hc & _).
    inversion Hc as [| | | | | | t' bc' q' l' a' ? ? He' Hn]; subst; inversion Hn; subst.
    apply (PADerefMutBor _ _ _ _ _ l' cl); [exact He' | exact Hmv |].
    apply (IH Hle Hk (d0 ++ [PiUnbor q])); [exact (Hnu (PiUnbor q) ltac:(discriminate)) | | reflexivity |].
    + exact (fp_applies_app _ [PiUnbor q] _ _ _ Hb (DPUnbor _ _ _ _ _ _ _ He (DPNil _))).
    + exact (fp_applies_app _ [PiUnbor q] _ _ _ Ha Hc).
Qed.

(** * A dead entry of a frame slot has a dead entry below it

    No refinement step revives an entry: where the right holds a reference
    with a dead entry in a frame slot, the left holds one too. *)

Definition dead_ref (q : viewpoint) (k : tyref_mode) (v : val) : Prop :=
  match v with VBorrow _ bc => vp_applies q bc (BDead k) | _ => False end.

Lemma dead_ref_upd q k q' h bc :
  (forall b, h b = BDead k -> b = BDead k) ->
  vp_applies q (content_upd q' h bc) (BDead k) -> vp_applies q bc (BDead k).
Proof.
  intros Hh He; destruct (viewpoint_eq_dec q q') as [-> | Hne].
  - destruct (content_upd_same _ _ _ _ He) as [b0 [Hb0 E]]; rewrite (Hh _ (eq_sym E)) in Hb0; exact Hb0.
  - exact (content_upd_back _ _ _ _ _ Hne He).
Qed.

Lemma dead_ref_map q k seg s f v : dead_ref q k (val_map (seg :: s) f v) -> dead_ref q k v.
Proof.
  intro H; destruct v as [| a b | a t | t a | t | l t | l a | t bc | t | t]; try exact H;
    destruct seg as [n | | q']; try exact H; try (destruct n as [| [| n]]; exact H).
  simpl in H; unfold content_map in H; revert H; apply dead_ref_upd.
  intros [l a | l u | k'] E; simpl in E; try discriminate; exact E.
Qed.

Definition is_ref (v : val) : Prop := exists t bc, v = VBorrow t bc.

Lemma is_ref_map seg s f v : is_ref (val_map (seg :: s) f v) -> is_ref v.
Proof.
  intros (t & bc & E); destruct v; destruct seg as [| [| [| m]] | q']; simpl in E; try discriminate; eexists _, _; reflexivity.
Qed.

Lemma is_ref_relabel l0 l1 v : is_ref (relabel_val l0 l1 v) -> is_ref v.
Proof. intros (t & bc & E); destruct v; simpl in E; try discriminate; eexists _, _; reflexivity. Qed.

Lemma slot_map_back o va d f n x v :
  ((forall u, is_ref (f u) -> is_ref u) \/ d <> [] \/ va <> Inframes n x) ->
  fp_applies (Inframes n x, []) (state_map (va, d) f o) v -> is_ref v ->
  exists v', fp_applies (Inframes n x, []) o v' /\ is_ref v'.
Proof.
  intros Hf Hv Hd; destruct Hv as [b [Hg Hb]]; cbn [fst snd] in Hg, Hb; inversion Hb; subst.
  destruct (val_addr_eq_dec va (Inframes n x)) as [-> | Hne].
  - destruct (state_get_va (Inframes n x) o) as [r |] eqn:Hr.
    + rewrite (state_map_get_same _ _ _ _ _ Hr) in Hg; injection Hg as <-.
      exists r; split; [exists r; split; [exact Hr | constructor] |].
      destruct d as [| seg s]; [| exact (is_ref_map _ _ _ _ Hd)].
      destruct Hf as [Hf | [Hf | Hf]]; [exact (Hf _ Hd) | exfalso; exact (Hf eq_refl) | exfalso; exact (Hf eq_refl)].
    + unfold state_map in Hg; cbn [fst snd] in Hg; rewrite Hr in Hg; rewrite Hr in Hg; discriminate.
  - rewrite (state_map_get_other (va, d) (Inframes n x) o f (fun E => Hne (eq_sym E))) in Hg.
    exists v; split; [exists v; split; [exact Hg | constructor] | exact Hd].
Qed.

Lemma slot_entry_back fea o b' o' n x v :
  state_updates_entry fea o b' o' -> fp_applies (Inframes n x, []) o' v -> is_ref v ->
  exists v', fp_applies (Inframes n x, []) o v' /\ is_ref v'.
Proof.
  intros Hu Hv Hd; destruct (state_updates_entry_inv _ _ _ _ Hu) as (t & bc & bc' & Hp & _ & Hu').
  apply state_updates_write in Hu' as [_ ->]; destruct fea as [va [d q]]; unfold fea_path in Hp, Hv; cbn [fst snd] in Hp, Hv.
  destruct d as [| s0 d]; [destruct (val_addr_eq_dec va (Inframes n x)) as [-> | Hne] |].
  - exists (VBorrow t bc); split; [exact Hp | eexists _, _; reflexivity].
  - refine (slot_map_back _ _ _ _ _ _ _ _ Hv Hd); right; right; exact Hne.
  - refine (slot_map_back _ _ _ _ _ _ _ _ Hv Hd); right; left; discriminate.
Qed.

Lemma slot_replace_back feas olds news o o' :
  replace_entries_at feas olds news o o' ->
  forall n x v, fp_applies (Inframes n x, []) o' v -> is_ref v ->
  exists v', fp_applies (Inframes n x, []) o v' /\ is_ref v'.
Proof.
  induction 1 as [o | feas bs bs' fea b b' o o' o'' Hr IH Hfa Hup]; intros n x v Hv Hd; [exists v; split; assumption |].
  destruct (slot_entry_back _ _ _ _ _ _ _ Hup Hv Hd) as (v1 & Hv1 & Hd1); exact (IH _ _ _ Hv1 Hd1).
Qed.

(** A slot holding a reference held one a step earlier. *)
Lemma slot_ref_down o1 o2 n x v :
  le1 o1 o2 -> fp_applies (Inframes n x, []) o2 v -> is_ref v ->
  exists v', fp_applies (Inframes n x, []) o1 v' /\ is_ref v'.
Proof.
  intros Hle Hv Hd.
  assert (Hsame : frames o2 = frames o1 -> exists v', fp_applies (Inframes n x, []) o1 v' /\ is_ref v')
    by (intro E; exists v; split; [exact (frames_same _ _ _ _ _ _ E Hv) | exact Hd]).
  assert (Hnr : forall t, ~ is_ref (VSymbolic t) /\ ~ is_ref (VBot t)) by (intro t; split; intros (? & ? & E); discriminate E).
  destruct Hle as [frame w anons' abs' a Hta | fp w ov os Hw Hu Hnl Hnb Hni Hnp | fp ov ob w Hw Hu Hol Hin Hnp
                  | fea l w o o' Hna Hnbv Hb Hu
                  | frame anons' abs_tl a0 a1 a Hm | l0 l1 fea w ob0 ob1 Hf Hb Hu | o o' fp l w Hin Hgb Hnc
                  | m l0 l1 w o o' Hf Hnb Hnm Hnbr Hc [feas Hrep] | frame anons' abs1 abs2 Hp | frame anons' a a' abs_tl Hp
                  | frame anons1 anons2 abs' Hp | frame anons' abs_tl a l t Hcov | frame anons' abs'
                  | t o | t bc o Had | o l w Hc | l0 l1 o Hpre Hf]; try (apply Hsame; reflexivity).
  (* LeToSymbolic *)
  - apply state_updates_write in Hu as [_ ->]; destruct fp as [va d].
    exact (slot_map_back _ _ _ _ _ _ _ (or_introl (fun u H => False_ind _ (proj1 (Hnr _) H))) Hv Hd).
  (* LeMoveValue *)
  - apply state_updates_write in Hu as [_ ->]; destruct fp as [va d].
    apply (frames_same (state_write (va, d) ov (VBot (ty_of w))) _) in Hv; [| reflexivity].
    exact (slot_map_back _ _ _ _ _ _ _ (or_introl (fun u H => False_ind _ (proj2 (Hnr _) H))) Hv Hd).
  (* LeMoveEntry *)
  - apply (frames_same o' _) in Hv; [| reflexivity]; exact (slot_entry_back _ _ _ _ _ _ _ Hu Hv Hd).
  (* LeReborrowMutBorrow *)
  - apply (frames_same ob1 _) in Hv; [| reflexivity]; exact (slot_entry_back _ _ _ _ _ _ _ Hu Hv Hd).
  (* LeEndSharedLoan *)
  - inversion Hgb as [fp' u0 o0 w0 o0' Hni Hw Hu | w0 e FR an abs_hd a_hd a_tl abs_tl Hnl]; subst; [| apply Hsame; reflexivity].
    apply state_updates_write in Hu as [_ ->]; destruct fp as [va d].
    refine (slot_map_back _ _ _ _ _ _ _ _ Hv Hd).
    destruct Hin as [[r [i E]] | Hun]; [right; right; simpl in E; subst va; discriminate | right; left].
    intros ->; exact Hun.
  (* LeReborrowSharedBorrow *)
  - apply (frames_same o' _) in Hv; [| reflexivity]; exact (slot_replace_back _ _ _ _ _ Hrep _ _ _ Hv Hd).
  (* LeRename *)
  - destruct Hv as [b [Hg Hb]]; cbn [fst snd] in Hg, Hb; inversion Hb; subst; rewrite state_get_va_relabel in Hg.
    destruct (state_get_va (Inframes n x) o) as [r |] eqn:Hr; simpl in Hg; [| discriminate Hg]; injection Hg as <-.
    exists r; split; [exists r; split; [exact Hr | constructor] | exact (is_ref_relabel _ _ _ Hd)].
Qed.

(** A dead entry of the reference a slot holds stays dead. *)
Definition slot_dead (n : nat) (x : var) (q : viewpoint) (k : tyref_mode) (o : state) : Prop :=
  forall t bc, fp_applies (Inframes n x, []) o (VBorrow t bc) -> vp_applies q bc (BDead k).

Lemma dead_map_fwd q k seg s f v t bc :
  val_map (seg :: s) f v = VBorrow t bc -> (forall t0 bc0, v = VBorrow t0 bc0 -> vp_applies q bc0 (BDead k)) -> vp_applies q bc (BDead k).
Proof.
  intros E H; destruct v; destruct seg as [| [| [| m]] | q']; simpl in E; try discriminate; injection E as -> <-;
    pose proof (H _ _ eq_refl) as Hd; try exact Hd.
  destruct (viewpoint_eq_dec q q') as [-> | Hne];
    [exact (content_upd_applies _ _ _ (entry_map (val_map s f)) Hd) | exact (content_upd_other _ _ _ _ _ Hne Hd)].
Qed.

Lemma slot_dead_map o va d f n x q k :
  slot_dead n x q k o ->
  (d = [] -> va = Inframes n x -> forall u t bc, fp_applies (va, []) o u -> f u = VBorrow t bc -> vp_applies q bc (BDead k)) ->
  slot_dead n x q k (state_map (va, d) f o).
Proof.
  intros H Hf t bc [b [Hg Hb]]; cbn [fst snd] in Hg, Hb; inversion Hb; subst.
  destruct (val_addr_eq_dec va (Inframes n x)) as [-> | Hne].
  - destruct (state_get_va (Inframes n x) o) as [r |] eqn:Hr.
    + rewrite (state_map_get_same _ _ _ _ _ Hr) in Hg; injection Hg as Hg.
      assert (Hro : fp_applies (Inframes n x, []) o r) by (exists r; split; [exact Hr | constructor]).
      destruct d as [| seg s]; [exact (Hf eq_refl eq_refl r t bc Hro Hg) |].
      exact (dead_map_fwd _ _ _ _ _ _ _ _ Hg (fun t0 bc0 E => H t0 bc0 (eq_ind _ _ Hro _ E))).
    + unfold state_map in Hg; cbn [fst snd] in Hg; rewrite Hr in Hg; rewrite Hr in Hg; discriminate.
  - rewrite (state_map_get_other (va, d) (Inframes n x) o f (fun E => Hne (eq_sym E))) in Hg.
    exact (H t bc (ex_intro _ _ (conj Hg (DPNil _)))).
Qed.

Lemma slot_dead_entry fea o b b' o' n x q k :
  fea_applies fea o b -> (forall k', b <> BDead k') -> state_updates_entry fea o b' o' ->
  slot_dead n x q k o -> slot_dead n x q k o'.
Proof.
  intros Hb Hl Hu H; destruct (state_updates_entry_inv _ _ _ _ Hu) as (t0 & bc0 & bc' & Hp & Hbu & Hu').
  destruct (fea_applies_inv _ _ _ Hb) as (t1 & bc1 & Hp1 & He); injection (fp_applies_det _ _ _ _ Hp Hp1) as <- <-.
  apply state_updates_write in Hu' as [_ ->]; destruct fea as [va [d q']]; unfold fea_path, fea_vp in *; cbn [fst snd] in *.
  apply (slot_dead_map _ _ _ _ _ _ _ _ H); intros -> -> u t bc Hu0 E.
  cbv beta in E; injection E as E1 E2; subst.
  pose proof (H _ _ Hp) as Hd.
  assert (Hne : q <> q') by (intros ->; exact (Hl k (vp_applies_det _ _ _ _ He Hd))).
  exact (borrow_updates_other _ _ _ _ _ _ Hbu Hne Hd).
Qed.

Lemma slot_dead_replace feas olds news o o' :
  replace_entries_at feas olds news o o' -> Forall (fun b => forall k', b <> BDead k') olds ->
  forall n x q k, slot_dead n x q k o -> slot_dead n x q k o'.
Proof.
  induction 1 as [o | feas bs bs' fea b b' o o' o'' Hr IH Hfa Hup]; intros Hl n x q k H; [exact H |].
  inversion Hl as [| ? ? Hb Hl']; subst.
  exact (slot_dead_entry _ _ _ _ _ _ _ _ _ Hfa Hb Hup (IH Hl' _ _ _ _ H)).
Qed.

Lemma le1_slot_dead o1 o2 n x q k : le1 o1 o2 -> slot_dead n x q k o1 -> slot_dead n x q k o2.
Proof.
  intros Hle H.
  assert (Hsame : frames o2 = frames o1 -> slot_dead n x q k o2) by (intros E t bc Hv; exact (H t bc (frames_same _ _ _ _ _ _ E Hv))).
  destruct Hle as [frame w anons' abs' a Hta | fp w ov os Hw Hu Hnl Hnb Hni Hnp | fp ov ob w Hw Hu Hol Hin Hnp
                  | fea l w o o' Hna Hnbv Hb Hu
                  | frame anons' abs_tl a0 a1 a Hm | l0 l1 fea w ob0 ob1 Hf Hb Hu | o o' fp l w Hin Hgb Hnc
                  | m l0 l1 w o o' Hf Hnb Hnm Hnbr Hc [feas Hrep] | frame anons' abs1 abs2 Hp | frame anons' a a' abs_tl Hp
                  | frame anons1 anons2 abs' Hp | frame anons' abs_tl a l t Hcov | frame anons' abs'
                  | t o | t bc o Had | o l w Hc | l0 l1 o Hpre Hf]; try (apply Hsame; reflexivity).
  (* LeToSymbolic *)
  - apply state_updates_write in Hu as [_ ->]; destruct fp as [va d].
    apply (slot_dead_map _ _ _ _ _ _ _ _ H); intros _ _ u t bc _ E; discriminate E.
  (* LeMoveValue *)
  - apply state_updates_write in Hu as [_ ->]; destruct fp as [va d].
    intros t bc Hv; apply (frames_same (state_write (va, d) ov (VBot (ty_of w))) _) in Hv; [| reflexivity]; revert t bc Hv.
    apply (slot_dead_map _ _ _ _ _ _ _ _ H); intros _ _ u t bc _ E; discriminate E.
  (* LeMoveEntry *)
  - intros t bc Hv; apply (frames_same o' _) in Hv; [| reflexivity]; revert t bc Hv.
    exact (slot_dead_entry _ _ _ _ _ _ _ _ _ Hb (fun k' E => ltac:(discriminate E)) Hu H).
  (* LeReborrowMutBorrow *)
  - intros t bc Hv; apply (frames_same ob1 _) in Hv; [| reflexivity]; revert t bc Hv.
    exact (slot_dead_entry _ _ _ _ _ _ _ _ _ Hb (fun k' E => ltac:(discriminate E)) Hu H).
  (* LeEndSharedLoan *)
  - inversion Hgb as [fp' u0 o0 w0 o0' Hni Hw Hu | w0 e FR an abs_hd a_hd a_tl abs_tl Hnl]; subst; [| apply Hsame; reflexivity].
    apply state_updates_write in Hu as [_ ->]; destruct fp as [va d].
    apply (slot_dead_map _ _ _ _ _ _ _ _ H); intros -> _; exfalso.
    destruct Hin as [Hab | Hun]; [exact (Hni Hab) | exact Hun].
  (* LeReborrowSharedBorrow *)
  - intros t bc Hv; apply (frames_same o' _) in Hv; [| reflexivity]; revert t bc Hv.
    refine (slot_dead_replace _ _ _ _ _ Hrep _ _ _ _ _ H).
    clear; induction m; simpl; constructor; [intros k' E; discriminate E | exact IHm].
  (* LeRename *)
  - intros t bc [b [Hg Hb]]; cbn [fst snd] in Hg, Hb; inversion Hb; subst; rewrite state_get_va_relabel in Hg.
    destruct (state_get_va (Inframes n x) o) as [r |] eqn:Hr; simpl in Hg; [| discriminate Hg]; injection Hg as Hg.
    destruct r; simpl in Hg; try discriminate; injection Hg as -> <-.
    exact (vp_relabel l0 l1 _ _ _ (H _ _ (ex_intro _ _ (conj Hr (DPNil _))))).
Qed.

