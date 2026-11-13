Require Import Mechanization.semantics.vanilla.combined.data.State Mechanization.semantics.vanilla.combined.PlusSemantics.
Require Import Mechanization.semantics.vanilla.symbolic.data.Values.
Require Import Mechanization.semantics.vanilla.combined.PlusSemantics.
Require Mechanization.proofs.vanilla.symbolic.operations.ValueOperations.
Module SVP := Mechanization.proofs.vanilla.symbolic.operations.ValueOperations.
Require Import Mechanization.syntax.vanilla.Syntax Mechanization.semantics.common.operations.CommonOperations Mechanization.semantics.vanilla.common.operations.VanillaOperations.
Require Import Mechanization.semantics.common.data.Base Mechanization.proofs.common.lib Mechanization.proofs.common.operations.CommonOperations.
Require Import Mechanization.proofs.vanilla.combined.PlusSemantics.

From Stdlib Require Import List Bool.
Require Import Mechanization.semantics.vanilla.common.operations.VanillaOperations.
Require Import Mechanization.proofs.vanilla.common.operations.VanillaOperations.
Require Import Mechanization.proofs.vanilla.combined.Relabel.
Import ListNotations.

(** A loan not hidden under a borrow or a shared loan is what
    [assign_val_evals] refuses to overwrite. *)
Definition no_indirection_path (dp : direct_path) : Prop := ~ In PiUnbor dp /\ ~ In PiUnloan dp.

(*@ struct *)
Lemma no_indirection_path_cons (seg : dp_segment)(dp : direct_path) :
  no_indirection_path (seg :: dp) <-> seg <> PiUnbor /\ seg <> PiUnloan /\ no_indirection_path dp.
Proof. unfold no_indirection_path; simpl; tauto. Qed.

Definition is_loan_kind (K : vanilla.symbolic.operations.ValueOperations.val_kind) : Prop := K = vanilla.symbolic.operations.ValueOperations.KMutLoan \/ K = vanilla.symbolic.operations.ValueOperations.KShrLoan.

Definition outer_loan (v : val) : Prop :=
  exists dp sv, vanilla.symbolic.operations.ValueOperations.dp_applies dp v sv /\ no_indirection_path dp /\ is_loan_kind (vanilla.symbolic.operations.ValueOperations.get_val_kind sv).

(*@ struct *)
Lemma outer_loan_here (v : val) : is_loan_kind (vanilla.symbolic.operations.ValueOperations.get_val_kind v) -> outer_loan v.
Proof. intro H; exists [], v; split; [apply vanilla.symbolic.operations.ValueOperations.DPNil | split; [split; intros [] | exact H]]. Qed.

Lemma outer_loan_child (seg : dp_segment)(v u : val) :
  seg <> PiUnbor -> seg <> PiUnloan -> vanilla.symbolic.operations.ValueOperations.dp_applies [seg] v u -> outer_loan u -> outer_loan v.
Proof.
  intros H1 H2 Hd [dp [sv [Hdp [Hop HK]]]]; exists (seg :: dp), sv; split.
  1: change (seg :: dp) with ([seg] ++ dp); apply dp_applies_concat; exists u; split; assumption.
  split; [apply no_indirection_path_cons; auto | exact HK].
Qed.

(*@ struct *)
Lemma outer_loan_inv (v : val) :
  outer_loan v ->
  is_loan_kind (vanilla.symbolic.operations.ValueOperations.get_val_kind v) \/
  exists seg u, seg <> PiUnbor /\ seg <> PiUnloan /\ vanilla.symbolic.operations.ValueOperations.dp_applies [seg] v u /\ outer_loan u.
Proof.
  intros [dp [sv [Hdp [Hop HK]]]]; destruct dp as [|seg dp]; [inversion Hdp; subst; left; exact HK|].
  right; apply no_indirection_path_cons in Hop as [H1 [H2 Hop]].
  change (seg :: dp) with ([seg] ++ dp) in Hdp; apply dp_applies_concat in Hdp as [u [Hu Hdp]].
  exists seg, u; repeat split; try assumption; exists dp, sv; split; [exact Hdp | split; assumption].
Qed.

(*@ struct *)
Lemma has_outer_loan_iff (v : val) : vanilla.symbolic.operations.ValueOperations.has_outer_loan v <-> outer_loan v.
Proof.
  unfold vanilla.symbolic.operations.ValueOperations.has_outer_loan; induction v; simpl; split; intro H.
  all: try solve
    [ discriminate | reflexivity
    | apply outer_loan_here; left; reflexivity
    | apply outer_loan_here; right; reflexivity
    | destruct (outer_loan_inv _ H) as [[Hk|Hk] | [seg [u [H1 [H2 [Hd Hu]]]]]];
      [discriminate | discriminate
      | inversion Hd; subst; first [exfalso; apply H1; reflexivity | exfalso; apply H2; reflexivity]] ].
  (* VPair *)
  1:{ apply Bool.orb_true_iff in H as [H|H];
      [ eapply outer_loan_child with (seg := PiProj 0);
        [discriminate | discriminate | apply vanilla.symbolic.operations.ValueOperations.DPPair0, vanilla.symbolic.operations.ValueOperations.DPNil | apply IHv1; exact H]
      | eapply outer_loan_child with (seg := PiProj 1);
        [discriminate | discriminate | apply vanilla.symbolic.operations.ValueOperations.DPPair1, vanilla.symbolic.operations.ValueOperations.DPNil | apply IHv2; exact H] ]. }
  1:{ destruct (outer_loan_inv _ H) as [[Hk|Hk] | [seg [u [_ [_ [Hd Hu]]]]]]; [discriminate | discriminate |].
      inversion Hd as [| ? ? ? ? Hc | ? ? ? ? Hc | ? ? ? ? Hc | ? ? ? ? Hc | ? ? ? ? Hc | ? ? ? ? Hc]; subst;
        inversion Hc; subst; apply Bool.orb_true_iff;
        [left; apply IHv1; exact Hu | right; apply IHv2; exact Hu]. }
  (* VLeft *)
  1:{ eapply outer_loan_child with (seg := PiProj 0);
      [discriminate | discriminate | apply vanilla.symbolic.operations.ValueOperations.DPLeft, vanilla.symbolic.operations.ValueOperations.DPNil | apply IHv; exact H]. }
  1:{ destruct (outer_loan_inv _ H) as [[Hk|Hk] | [seg [u [_ [_ [Hd Hu]]]]]]; [discriminate | discriminate |].
      inversion Hd as [| ? ? ? ? Hc | ? ? ? ? Hc | ? ? ? ? Hc | ? ? ? ? Hc | ? ? ? ? Hc | ? ? ? ? Hc]; subst;
        inversion Hc; subst; apply IHv; exact Hu. }
  (* VRight *)
  1:{ eapply outer_loan_child with (seg := PiProj 1);
      [discriminate | discriminate | apply vanilla.symbolic.operations.ValueOperations.DPRight, vanilla.symbolic.operations.ValueOperations.DPNil | apply IHv; exact H]. }
  destruct (outer_loan_inv _ H) as [[Hk|Hk] | [seg [u [_ [_ [Hd Hu]]]]]]; [discriminate | discriminate |].
  inversion Hd as [| ? ? ? ? Hc | ? ? ? ? Hc | ? ? ? ? Hc | ? ? ? ? Hc | ? ? ? ? Hc | ? ? ? ? Hc]; subst;
    inversion Hc; subst; apply IHv; exact Hu.
Qed.

(*@ struct *)
Lemma outer_loan_no_locs (v : val) : vanilla.symbolic.operations.ValueOperations.val_has_no_locs v -> ~ outer_loan v.
Proof.
  intros Hnl [dp [sv [Hdp [_ HK]]]]; destruct sv; try (destruct HK; discriminate).
  all: apply (Hnl l); econstructor; [eassumption | first [apply vanilla.symbolic.operations.ValueOperations.IsMutLoan | apply vanilla.symbolic.operations.ValueOperations.IsShrLoan]].
Qed.

(** [PADerefMutBor] excludes [MMove] and both shared-borrow rules fix the mode
    to [MImm], so only the projection rules are available at [MMove]. *)
Lemma pa_move_no_indirection (o : state)(pi pi' : full_path)(v : val)(pc : projection) :
  place_address_aux o pi v pc MMove pi' ->
  no_indirection_path (snd pi) -> no_indirection_path (snd pi').
Proof.
  intro H; remember MMove as k; induction H; subst; try congruence.
  all: intro Hni; apply IHplace_address_aux; [reflexivity|].
  all: unfold push_backf, push_back; simpl; destruct Hni as [Hb Hl]; split;
       intro Hin; apply in_app_or in Hin as [Hin | [Hin | []]];
       first [exact (Hb Hin) | exact (Hl Hin) | discriminate].
Qed.

(** * What a refinement keeps of a frame value

    Below a frame path without shared loans, a value on the right has one on
    the left of the same type, with an outer loan or a bottom or loan only
    where the right one has one. *)

Definition bot_or_loan (v : val) : Prop :=
  vanilla.symbolic.operations.ValueOperations.has_bottom v \/ vanilla.symbolic.operations.ValueOperations.has_mut_loan v \/ vanilla.symbolic.operations.ValueOperations.has_shr_loan v.

Definition vrel (vl vr : val) : Prop :=
  vanilla.symbolic.operations.ValueOperations.ty_of vl = vanilla.symbolic.operations.ValueOperations.ty_of vr /\
  (vanilla.symbolic.operations.ValueOperations.has_outer_loan vl -> vanilla.symbolic.operations.ValueOperations.has_outer_loan vr) /\ (bot_or_loan vl -> bot_or_loan vr).

Lemma vrel_refl v : vrel v v.
Proof. repeat split; auto. Qed.

Lemma vrel_trans a b c : vrel a b -> vrel b c -> vrel a c.
Proof. intros (E1 & O1 & B1) (E2 & O2 & B2); repeat split; [congruence | auto | auto]. Qed.

(** A node that makes its value a [bot_or_loan]. *)
Definition bad_node (x : val) : Prop :=
  match x with
  | VBot _ | VMutLoan _ _ | VShrLoan _ _ => True
  | _ => False
  end.

Lemma bot_or_loan_node v : bot_or_loan v <-> exists dp x, vanilla.symbolic.operations.ValueOperations.dp_applies dp v x /\ bad_node x.
Proof.
  split.
  - intros [(dp & t & H) | [(dp & l & t & H) | (dp & l & w & H)]]; eexists dp, _; split; try exact H; simpl; auto.
  - intros (dp & x & H & Hb); destruct x; simpl in Hb; try contradiction.
    + left; exists dp, t; exact H.
    + right; left; exists dp, l, t; exact H.
    + right; right; exists dp, l, x; exact H.
Qed.

Lemma bad_node_shape x x' : node_shape x' = node_shape x -> bad_node x -> bad_node x'.
Proof. intros E Hb; destruct x; simpl in Hb; try contradiction; destruct x'; simpl in E; try discriminate; simpl; exact I. Qed.

Lemma bot_or_loan_at dp v x : vanilla.symbolic.operations.ValueOperations.dp_applies dp v x -> bot_or_loan x -> bot_or_loan v.
Proof.
  intros H Hb; apply bot_or_loan_node in Hb as (dp' & y & Hy & Hn).
  apply bot_or_loan_node; exists (dp ++ dp'), y; split; [apply dp_applies_concat; exists x; split; assumption | exact Hn].
Qed.

Lemma outer_set s v old w :
  vanilla.symbolic.operations.ValueOperations.dp_applies s v old -> (vanilla.symbolic.operations.ValueOperations.has_outer_loan old -> vanilla.symbolic.operations.ValueOperations.has_outer_loan w) ->
  vanilla.symbolic.operations.ValueOperations.has_outer_loan v -> vanilla.symbolic.operations.ValueOperations.has_outer_loan (val_set s v w).
Proof.
  unfold vanilla.symbolic.operations.ValueOperations.has_outer_loan, val_set; induction 1; simpl; intros Hw Hv; auto; try discriminate.
  all: apply orb_true_iff in Hv as [Hv | Hv]; apply orb_true_iff; auto.
Qed.

Lemma outer_unloan s v old w :
  vanilla.symbolic.operations.ValueOperations.dp_applies s v old -> In PiUnloan s ->
  vanilla.symbolic.operations.ValueOperations.has_outer_loan_b (val_set s v w) = vanilla.symbolic.operations.ValueOperations.has_outer_loan_b v.
Proof.
  unfold val_set; induction 1; simpl; intro Hin; try contradiction; try reflexivity.
  all: destruct Hin as [Hin | Hin]; [discriminate |]; rewrite (IHdp_applies Hin); reflexivity.
Qed.

Lemma bl_set s v old w :
  vanilla.symbolic.operations.ValueOperations.dp_applies s v old -> vanilla.symbolic.operations.ValueOperations.ty_of w = vanilla.symbolic.operations.ValueOperations.ty_of old -> (bot_or_loan old -> bot_or_loan w) ->
  bot_or_loan v -> bot_or_loan (val_set s v w).
Proof.
  intros Hs Ht Hw Hv; apply bot_or_loan_node in Hv as (dp & x & Hx & Hn).
  destruct (dp_cases dp s) as [[[| seg r] ->] | [(seg & r & ->) | Hd]].
  - rewrite app_nil_r in *.
    apply (bot_or_loan_at dp _ w); [exact (val_map_applies _ _ _ (fun _ => w) Hs) |].
    apply Hw, bot_or_loan_node; exists [], old; split; [constructor | rewrite (SVP.dp_applies_det _ _ _ _ Hs Hx); exact Hn].
  - apply dp_applies_concat in Hs as (y & Hy & Hr); rewrite (SVP.dp_applies_det _ _ _ _ Hy Hx) in Hr.
    apply bot_or_loan_node; exists dp, (val_map (seg :: r) (fun _ => w) x); split.
    + unfold val_set; rewrite val_map_app; exact (val_map_applies _ _ _ _ Hx).
    + apply (bad_node_shape x); [exact (node_shape_map _ _ _ _ _ Hr Ht) | exact Hn].
  - apply dp_applies_concat in Hx as (y & Hy & Hr); rewrite (SVP.dp_applies_det _ _ _ _ Hy Hs) in Hr.
    apply (bot_or_loan_at s _ w); [exact (val_map_applies _ _ _ _ Hs) |].
    apply Hw; apply bot_or_loan_node; exists (seg :: r), x; split; assumption.
  - apply bot_or_loan_node; exists dp, x; split; [| exact Hn].
    apply val_map_disjoint_applies; [intros [P | P]; apply Hd; [right | left]; exact P | exact Hx].
Qed.

(** Writing [w] over [old] keeps [vrel] at the place and at every path below it. *)
Definition vrel_below (old w : val) : Prop :=
  vrel old w /\
  forall s x, s <> [] -> ~ In PiUnloan s -> vanilla.symbolic.operations.ValueOperations.dp_applies s w x ->
    exists y, vanilla.symbolic.operations.ValueOperations.dp_applies s old y /\ vrel y x.

Lemma vrel_set s v old w : vanilla.symbolic.operations.ValueOperations.dp_applies s v old -> vrel old w -> vrel v (val_set s v w).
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
    exists y; split; [| exact Hyv].
    destruct Ho as [b [Hg Hb]]; exists b; split; [exact Hg | apply dp_applies_concat; exists old; split; assumption].
  - destruct Ho as [big [Hg Hb]]; apply dp_applies_concat in Hb as (v' & Hv' & Hr).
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
  pose proof Hu as Hu'; apply state_updates_write in Hu' as [(old & Ho & Ht) Eo2].
  pose proof (state_updates_back _ _ _ _ _ Hu Ho) as Eo.
  destruct p as [va dp]; simpl in Hin.
  assert (Hdis : fp_disjoint (va, dp) (Inframes n x, d) -> exists v', fp_applies (Inframes n x, d) o1 v' /\ vrel v' v).
  { intro Hj; exists v; split; [rewrite Eo; exact (state_map_disjoint_applies _ _ _ _ _ Hj Hv) | apply vrel_refl]. }
  destruct (val_addr_eq_dec va (Inframes n x)) as [-> | Hne];
    [| apply Hdis; intros [[E _] | [E _]]; simpl in E; congruence].
  destruct (dp_cases dp d) as [[r ->] | [(seg & r & ->) | Hj]].
  - exfalso; apply Hd; apply in_or_app; left; exact Hin.
  - destruct Ho as [big [Hg Hb]]; apply dp_applies_concat in Hb as (v' & Hv' & Hr).
    assert (Hq : fp_applies (Inframes n x, d) o1 v') by (exists big; split; assumption).
    exists v'; split; [exact Hq |].
    rewrite Eo2, (state_write_nest _ _ _ _ _ _ Hq) in Hv.
    rewrite (fp_applies_det _ _ _ _ Hv (state_map_applies _ _ _ _ Hq)).
    assert (Hu2 : In PiUnloan (seg :: r)) by (apply in_app_or in Hin as [C | C]; [contradiction | exact C]).
    split; [symmetry; exact (val_set_ty _ _ _ _ Hr Ht) |].
    split; [unfold vanilla.symbolic.operations.ValueOperations.has_outer_loan; rewrite (outer_unloan _ _ _ _ Hr Hu2); exact (fun H => H) |].
    intros _; destruct (in_split _ _ Hu2) as (r1 & r2 & Er); rewrite Er in Hr.
    apply dp_applies_concat in Hr as (y & Hy & Hy2); inversion Hy2 as [| | | | | ? ? l0 ? Hy3 |]; subst.
    apply bot_or_loan_node; exists r1, (val_map (PiUnloan :: r2) (fun _ => w) (VShrLoan l0 v0)); split.
    + unfold val_set; rewrite Er, val_map_app; exact (val_map_applies _ _ _ _ Hy).
    + simpl; exact I.
  - apply Hdis; intros [[_ P] | [_ P]]; apply Hj; [left | right]; exact P.
Qed.

Lemma sym_below v : vanilla.symbolic.operations.ValueOperations.val_has_no_locs v -> vanilla.symbolic.operations.ValueOperations.no_bottoms v ->
  vrel_below v (VSymbolic (vanilla.symbolic.operations.ValueOperations.ty_of v)).
Proof.
  intros Hn Hb; split; [split; [reflexivity | split] |].
  - intro Ho; exfalso; exact (outer_loan_no_locs _ Hn (proj1 (has_outer_loan_iff v) Ho)).
  - intros [Hbot | [(dp & l & t & H) | (dp & l & w & H)]]; exfalso; [exact (Hb Hbot) | |];
      apply (Hn l); econstructor; [exact H | apply vanilla.symbolic.operations.ValueOperations.IsMutLoan | exact H | apply vanilla.symbolic.operations.ValueOperations.IsShrLoan].
  - intros s x Hs _ H; inversion H; subst; contradiction.
Qed.

Lemma bot_below v : ~ vanilla.symbolic.operations.ValueOperations.has_outer_loan v -> vrel_below v (VBot (vanilla.symbolic.operations.ValueOperations.ty_of v)).
Proof.
  intro Hn; split; [split; [reflexivity | split] |].
  - intro Ho; exfalso; exact (Hn Ho).
  - intros _; left; exists [], (vanilla.symbolic.operations.ValueOperations.ty_of v); constructor.
  - intros s x Hs _ H; inversion H; subst; contradiction.
Qed.

Lemma relabel_below l0 l1 v : vrel_below (VMutBor l0 v) (VMutBor l1 v).
Proof.
  split; [split; [reflexivity | split] |].
  - intro H; exact H.
  - intro Hb; apply bot_or_loan_node in Hb as (dp & x & Hx & Hn); apply bot_or_loan_node.
    inversion Hx; subst; [contradiction |]; exists (PiUnbor :: dp0), x; split; [constructor; assumption | exact Hn].
  - intros [| seg r] x Hs _ H; [contradiction |]; inversion H; subst.
    exists x; split; [constructor; assumption | apply vrel_refl].
Qed.

Lemma shr_bor_below l0 l1 t : vrel_below (VShrBor l0 t) (VShrBor l1 t).
Proof.
  split; [split; [reflexivity | split] |].
  - intro H; exact H.
  - intro Hb; apply bot_or_loan_node in Hb as (dp & x & Hx & Hn); inversion Hx; subst; contradiction.
  - intros s x Hs _ H; inversion H; subst; contradiction.
Qed.

Lemma replace_back fps olds news o o' :
  replace_values_at fps olds news o o' -> Forall2 vrel_below olds news ->
  forall n x d v, ~ In PiUnloan d -> fp_applies (Inframes n x, d) o' v ->
  exists v', fp_applies (Inframes n x, d) o v' /\ vrel v' v.
Proof.
  induction 1 as [o | fps vs vs' fp w w' o o' o'' Hr IH Hfa Hup]; intros HF n x d v Hd Hv.
  - exists v; split; [exact Hv | apply vrel_refl].
  - inversion HF as [| ? ? ? ? Hb HF']; subst.
    destruct (update_back _ _ _ _ _ _ _ _ _ Hup Hfa Hb Hd Hv) as (v1 & Hv1 & R1).
    destruct (IH HF' _ _ _ _ Hd Hv1) as (v2 & Hv2 & R2).
    exists v2; split; [exact Hv2 | exact (vrel_trans _ _ _ R2 R1)].
Qed.

Lemma bad_node_relabel l0 l1 x : bad_node x -> bad_node (vanilla.symbolic.operations.ValueOperations.relabel_val l0 l1 x).
Proof. destruct x; simpl; auto. Qed.

Lemma relabel_back l0 l1 o n x d v :
  fp_applies (Inframes n x, d) (relabel_state l0 l1 o) v ->
  exists v', fp_applies (Inframes n x, d) o v' /\ vrel v' v.
Proof.
  intro Hv; exists (vanilla.symbolic.operations.ValueOperations.relabel_val l0 l1 v); split.
  - pose proof (fp_applies_relabel l0 l1 _ _ _ Hv) as H; rewrite relabel_state_invol in H; exact H.
  - split; [apply relabel_val_ty |]; split.
    + unfold vanilla.symbolic.operations.ValueOperations.has_outer_loan; rewrite has_outer_loan_relabel; exact (fun H => H).
    + intro Hb; apply bot_or_loan_node in Hb as (dp & y & Hy & Hn); apply bot_or_loan_node.
      exists dp, (vanilla.symbolic.operations.ValueOperations.relabel_val l0 l1 y); split; [| exact (bad_node_relabel _ _ _ Hn)].
      pose proof (vanilla.symbolic.operations.ValueOperations.dp_relabel l0 l1 _ _ _ Hy) as H; rewrite relabel_val_invol in H; exact H.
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
  destruct Hle as [frame w anons' abs' a Hta | fp w ov os Hw Hu Hnl Hnb Hni Hnp | fp ov ob w o' Hw Hu Hol Hin Hnp ->
                  | frame anons' abs' | frame anons' abs_tl a0 a1 a Hm | l0 l1 fp w ob0 ob1 Hf Hb Hu | o l w o' Hc ->
                  | o o' fp l w Hin Hgb Hnc | k l0 l1 w o o' Hf Hnb Hnm Hnbr Hc [fps Hrep]
                  | frame anons' abs1 abs2 Hp | frame anons' a a' abs_tl Hp | frame anons1 anons2 abs' Hp
                  | t o | frame anons' abs_tl a l t Hcov | l0 l1 o Hpre Hf]; try (apply Hsame; reflexivity).
  (* LeToSymbolic *)
  - exact (update_back _ _ _ _ _ _ _ _ _ Hu Hw (sym_below _ Hnl Hnb) Hd Hv).
  (* LeMoveValue *)
  - apply (frames_same ob _) in Hv; [| reflexivity]; exact (update_back _ _ _ _ _ _ _ _ _ Hu Hw (bot_below _ Hol) Hd Hv).
  (* LeReborrowMutBorrow *)
  - apply (frames_same ob1 _) in Hv; [| reflexivity]; exact (update_back _ _ _ _ _ _ _ _ _ Hu Hb (relabel_below l0 l1 w) Hd Hv).
  (* LeEndSharedLoan *)
  - inversion Hgb as [fp' u0 o0 w0 o0' Hni Hw Hu | w0 e FR an abs_hd a_hd a_tl abs_tl Hnl]; subst; [| apply Hsame; reflexivity].
    destruct Hin as [Hab | Hun]; [contradiction | exact (update_back_unloan _ _ _ _ _ _ _ _ Hu Hun Hd Hv)].
  (* LeReborrowSharedBorrow *)
  - apply (frames_same o' _) in Hv; [| reflexivity].
    refine (replace_back _ _ _ _ _ Hrep _ _ _ _ _ Hd Hv).
    clear; induction k; simpl; constructor; [apply shr_bor_below | exact IHk].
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
  apply PADerefMutBor; [assumption | exact (IH va o2)].
Qed.

Lemma child_down a b n x d0 seg vb cb vl :
  le_sharp a b -> ~ In PiUnloan d0 -> seg <> PiUnloan ->
  fp_applies (Inframes n x, d0) b vb -> vanilla.symbolic.operations.ValueOperations.dp_applies [seg] vb cb -> fp_applies (Inframes n x, d0) a vl ->
  exists cl, vanilla.symbolic.operations.ValueOperations.dp_applies [seg] vl cl /\ vanilla.symbolic.operations.ValueOperations.ty_of vl = vanilla.symbolic.operations.ValueOperations.ty_of vb.
Proof.
  intros Hle Hd Hs Hb Hc Ha.
  destruct (le_down _ _ _ _ _ _ Hle Hd Hb) as (vl' & Hvl' & (Ety & _)); rewrite (fp_applies_det _ _ _ _ Hvl' Ha) in Ety.
  destruct (le_down _ _ n x (d0 ++ [seg]) cb Hle) as (cl & Hcl & _).
  - intro Hin; apply in_app_or in Hin as [Hin | [Hin | []]]; [exact (Hd Hin) | exact (Hs Hin)].
  - destruct Hb as [b0 [Hg Hd0]]; exists b0; split; [exact Hg | apply dp_applies_concat; exists vb; split; assumption].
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
                   | o pi0 v0 v1 p k0 pi' Hp IH | o pi0 v p l pi' Hne Hp IH | o pi0 v p k0 l pi' Hmv Hp IH
                   | o pi0 pi' v t p l pi'' Hf Hp IH];
    intros d0 Hd Hb Ep vl Ha; subst pi0; try (exfalso; exact (Hk eq_refl)).
  all: assert (Hnu : forall seg, seg <> PiUnloan -> ~ In PiUnloan (d0 ++ [seg]))
         by (intros seg Hs Hin; apply in_app_or in Hin as [Hin | [Hin | []]]; [exact (Hd Hin) | exact (Hs Hin)]).
  all: assert (Happ : forall seg vb cb, fp_applies (Inframes n x, d0) o vb -> vanilla.symbolic.operations.ValueOperations.dp_applies [seg] vb cb ->
                        fp_applies (Inframes n x, d0 ++ [seg]) o cb)
         by (intros seg vb' cb [b0 [Hg Hd0]] Hc; exists b0; split; [exact Hg | apply dp_applies_concat; exists vb'; split; assumption]).
  all: assert (Happ' : forall seg vb cb, fp_applies (Inframes n x, d0) a vb -> vanilla.symbolic.operations.ValueOperations.dp_applies [seg] vb cb ->
                        fp_applies (Inframes n x, d0 ++ [seg]) a cb)
         by (intros seg vb' cb [b0 [Hg Hd0]] Hc; exists b0; split; [exact Hg | apply dp_applies_concat; exists vb'; split; assumption]).
  - apply PABase.
  - destruct (child_down _ _ _ _ _ (PiProj 0) _ _ _ Hle Hd ltac:(discriminate) Hb (vanilla.symbolic.operations.ValueOperations.DPLeft _ _ _ _ (vanilla.symbolic.operations.ValueOperations.DPNil _)) Ha) as (cl & Hc & Ety).
    inversion Hc; subst; repeat match goal with H : vanilla.symbolic.operations.ValueOperations.dp_applies [] _ _ |- _ => inversion H; clear H; subst end;
    simpl in Ety; try discriminate; injection Ety as _ ->.
    apply PAProjSumLeft; apply (IH Hle Hk (d0 ++ [PiProj 0])); [exact (Hnu (PiProj 0) ltac:(discriminate)) | | reflexivity |].
    + exact (Happ _ _ _ Hb (vanilla.symbolic.operations.ValueOperations.DPLeft _ _ _ _ (vanilla.symbolic.operations.ValueOperations.DPNil _))).
    + exact (Happ' _ _ _ Ha Hc).
  - destruct (child_down _ _ _ _ _ (PiProj 1) _ _ _ Hle Hd ltac:(discriminate) Hb (vanilla.symbolic.operations.ValueOperations.DPRight _ _ _ _ (vanilla.symbolic.operations.ValueOperations.DPNil _)) Ha) as (cl & Hc & Ety).
    inversion Hc; subst; repeat match goal with H : vanilla.symbolic.operations.ValueOperations.dp_applies [] _ _ |- _ => inversion H; clear H; subst end;
    simpl in Ety; try discriminate; injection Ety as -> _.
    apply PAProjSumRight; apply (IH Hle Hk (d0 ++ [PiProj 1])); [exact (Hnu (PiProj 1) ltac:(discriminate)) | | reflexivity |].
    + exact (Happ _ _ _ Hb (vanilla.symbolic.operations.ValueOperations.DPRight _ _ _ _ (vanilla.symbolic.operations.ValueOperations.DPNil _))).
    + exact (Happ' _ _ _ Ha Hc).
  - destruct (child_down _ _ _ _ _ (PiProj 0) _ _ _ Hle Hd ltac:(discriminate) Hb (vanilla.symbolic.operations.ValueOperations.DPPair0 _ _ _ _ (vanilla.symbolic.operations.ValueOperations.DPNil _)) Ha) as (cl & Hc & Ety).
    inversion Hc; subst; repeat match goal with H : vanilla.symbolic.operations.ValueOperations.dp_applies [] _ _ |- _ => inversion H; clear H; subst end;
    simpl in Ety; try discriminate.
    apply PAProjPairLeft; apply (IH Hle Hk (d0 ++ [PiProj 0])); [exact (Hnu (PiProj 0) ltac:(discriminate)) | | reflexivity |].
    + exact (Happ _ _ _ Hb (vanilla.symbolic.operations.ValueOperations.DPPair0 _ _ _ _ (vanilla.symbolic.operations.ValueOperations.DPNil _))).
    + exact (Happ' _ _ _ Ha Hc).
  - destruct (child_down _ _ _ _ _ (PiProj 1) _ _ _ Hle Hd ltac:(discriminate) Hb (vanilla.symbolic.operations.ValueOperations.DPPair1 _ _ _ _ (vanilla.symbolic.operations.ValueOperations.DPNil _)) Ha) as (cl & Hc & Ety).
    inversion Hc; subst; repeat match goal with H : vanilla.symbolic.operations.ValueOperations.dp_applies [] _ _ |- _ => inversion H; clear H; subst end;
    simpl in Ety; try discriminate.
    apply PAProjPairRight; apply (IH Hle Hk (d0 ++ [PiProj 1])); [exact (Hnu (PiProj 1) ltac:(discriminate)) | | reflexivity |].
    + exact (Happ _ _ _ Hb (vanilla.symbolic.operations.ValueOperations.DPPair1 _ _ _ _ (vanilla.symbolic.operations.ValueOperations.DPNil _))).
    + exact (Happ' _ _ _ Ha Hc).
  - destruct (child_down _ _ _ _ _ PiUnbor _ _ _ Hle Hd ltac:(discriminate) Hb (vanilla.symbolic.operations.ValueOperations.DPUnbor _ _ _ _ (vanilla.symbolic.operations.ValueOperations.DPNil _)) Ha) as (cl & Hc & _).
    inversion Hc as [| | | | | | ? ? l' ? Hn]; subst; inversion Hn; subst.
    apply PADerefMutBor; [exact Hmv |].
    apply (IH Hle Hk (d0 ++ [PiUnbor])); [exact (Hnu PiUnbor ltac:(discriminate)) | | reflexivity |].
    + exact (Happ _ _ _ Hb (vanilla.symbolic.operations.ValueOperations.DPUnbor _ _ _ _ (vanilla.symbolic.operations.ValueOperations.DPNil _))).
    + exact (Happ' _ _ _ Ha Hc).
Qed.
