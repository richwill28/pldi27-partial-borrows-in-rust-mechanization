(*! Refinement is kept by assignment, vanilla's thesis Lemma 15
    (proofs/vanilla/simulation/AssignRefinement.v).  [p := rv] evaluates
    [rv] to a value and writes it at [p].  The value in flight sits in the
    [InVar] slot of a frame pushed on both sides, so each step is a
    rearrangement of frame slots carried by [le_sharp_reloc]: the operand
    fills the leaves of its skeleton by swaps ([op_mono_acc]), the write
    swaps the slot with the target and pops the frame.  A borrow seats its
    entry in the skeleton reference the frame holds: a mutable entry by
    pushing a fresh-label placeholder and swapping the borrowed value in,
    a shared entry by one lemma per refinement rule
    (SharedBorrowRefinement.v). *)

From Stdlib Require Import List Relations.Relation_Operators Permutation Lia.
Require Import Mechanization.semantics.views.combined.PlusSemantics.
Require Import Mechanization.semantics.common.data.Base Mechanization.proofs.common.lib Mechanization.proofs.common.operations.CommonOperations.
Require Import Mechanization.proofs.views.spec.StateWF.
Require Import Mechanization.proofs.views.common.operations.ViewsOperations.
Require Import Mechanization.proofs.views.symbolic.operations.ValueOperations.
Require Import Mechanization.proofs.views.combined.PlusSemantics.
Require Import Mechanization.proofs.views.combined.LeVarPred.
Require Import Mechanization.proofs.views.combined.Relocation.
Require Import Mechanization.proofs.views.combined.Relabel.
Require Import Mechanization.proofs.views.invariants.StateLabels.
Require Import Mechanization.proofs.views.invariants.VanillaWF.
Require Import Mechanization.proofs.views.simulation.ExitRefinement.
Require Import Mechanization.proofs.views.simulation.SymExpansion.
Require Import Mechanization.proofs.views.simulation.Mint.
Require Import Mechanization.proofs.views.simulation.SharedBorrowRefinement.
Import ListNotations.

(** * The callee's entry state

    A frame holding the operand's skeleton is pushed on both sides; each
    moved leaf then trades places with its hole in the skeleton. *)

(** The constructors an operand builds, with a bottom at every moved leaf. *)
Fixpoint skel (op : op) (v : val) : val :=
  match op with
  | OpPair a b => match v with VPair v0 v1 => VPair (skel a v0) (skel b v1) | _ => bot_of (ty_of v) end
  | OpLeft a t => match v with VLeft v0 _ => VLeft (skel a v0) t | _ => bot_of (ty_of v) end
  | OpRight t a => match v with VRight _ v0 => VRight t (skel a v0) | _ => bot_of (ty_of v) end
  | OpUnit => VUnit
  | OpMove _ => bot_of (ty_of v)
  end.

Lemma skel_no_locs op v : val_has_no_locs (skel op v).
Proof.
  revert v; induction op as [p | | a IHa b IHb | a IHa t | t a IHa]; intros v l Hc; simpl in Hc.
  - exact (bot_of_no_locs _ _ Hc).
  - inversion Hc as [? dp ? sv Hd Hb]; subst; inversion Hd; subst; inversion Hb; subst;
      match goal with H : has_mut_entry _ _ |- _ => inversion H | H : has_shr_entry _ _ |- _ => inversion H end.
  - destruct v; try exact (bot_of_no_locs _ _ Hc).
    apply vcl_pair in Hc as [Hc | Hc]; [exact (IHa _ _ Hc) | exact (IHb _ _ Hc)].
  - destruct v; try exact (bot_of_no_locs _ _ Hc).
    inversion Hc as [? dp ? sv Hd Hb]; subst; inversion Hd; subst;
      [inversion Hb; subst; match goal with H : has_mut_entry _ _ |- _ => inversion H | H : has_shr_entry _ _ |- _ => inversion H end |].
    exact (IHa _ _ (VCL _ _ _ _ ltac:(eassumption) Hb)).
  - destruct v; try exact (bot_of_no_locs _ _ Hc).
    inversion Hc as [? dp ? sv Hd Hb]; subst; inversion Hd; subst;
      [inversion Hb; subst; match goal with H : has_mut_entry _ _ |- _ => inversion H | H : has_shr_entry _ _ |- _ => inversion H end |].
    exact (IHa _ _ (VCL _ _ _ _ ltac:(eassumption) Hb)).
Qed.

Lemma pushed_write F o n x d w :
  state_write (Inframes (S n) x, d) (push_frame F o) w = push_frame F (state_write (Inframes n x, d) o w).
Proof.
  destruct o as [fr an ab]; unfold state_write, state_map, state_set_fun, push_frame; simpl.
  destruct (nth_error fr n); reflexivity.
Qed.

Lemma move_swap F o x dp d h u :
  dp_applies d (inv F) h -> fp_applies (Inframes 0 x, dp) o u -> ty_of u = ty_of h ->
  swap_st 1 x dp 0 InVar d (push_frame F o)
    (push_frame (frame_set InVar (val_set d (inv F) u) F) (state_write (Inframes 0 x, dp) o h)).
Proof.
  intros Hh Hu Ht; exists u, h; split; [exact Hu |]; split; [exists (inv F); split; [reflexivity | exact Hh] |].
  split; [exact Ht |]; rewrite pushed_write; destruct F; reflexivity.
Qed.

Lemma dp_disjoint_sibling d : dp_disjoint (d ++ [PiProj 0]) (d ++ [PiProj 1]).
Proof. intros [[s E] | [s E]]; rewrite <- app_assoc in E; apply app_inv_head in E; discriminate. Qed.

Lemma inv_set v f : inv (frame_set InVar v f) = v.
Proof. reflexivity. Qed.

Lemma val_set_pair d w a b a' b' :
  dp_applies d w (VPair a b) -> val_set (d ++ [PiProj 1]) (val_set (d ++ [PiProj 0]) w a') b' = val_set d w (VPair a' b').
Proof.
  intro H; unfold val_set; rewrite !val_map_app, (val_map_at _ _ _ (val_map [PiProj 0] (fun _ => a')) H), val_map_comp.
  apply val_map_ext; reflexivity.
Qed.

Lemma val_set_left d w a t a' : dp_applies d w (VLeft a t) -> val_set (d ++ [PiProj 0]) w a' = val_set d w (VLeft a' t).
Proof. intro H; unfold val_set; rewrite val_map_app, (val_map_at _ _ _ _ H); reflexivity. Qed.

Lemma val_set_right d w a t a' : dp_applies d w (VRight t a) -> val_set (d ++ [PiProj 1]) w a' = val_set d w (VRight t a').
Proof. intro H; unfold val_set; rewrite val_map_app, (val_map_at _ _ _ _ H); reflexivity. Qed.

Lemma op_mono_acc or op v_r o'r :
  op_evals or op v_r o'r ->
  forall ol Fl Fr dpa,
    le_sharp (push_frame Fl ol) (push_frame Fr or) -> ~ dp_inside_borrowed_val dpa ->
    dp_applies dpa (inv Fr) (skel op v_r) -> dp_applies dpa (inv Fl) (skel op v_r) ->
    exists v_l o'l, op_evals ol op v_l o'l /\ ty_of v_l = ty_of v_r /\
      le_sharp (push_frame (frame_set InVar (val_set dpa (inv Fl) v_l) Fl) o'l)
               (push_frame (frame_set InVar (val_set dpa (inv Fr) v_r) Fr) o'r).
Proof.
  induction 1 as [o o' p v Hrw Hnb Hnl | o0 o1 o2 op0 op1 v0 v1 H0 IH0 H1 IH1 | o o' op v t H IH | o o' op v t H IH | o];
    intros ol Fl Fr dpa Hle Hin Hr Hl; simpl in Hr, Hl.
  (* EMove *)
  - destruct p as [pc x]; destruct Hrw as ([va dp] & ((bigv & Hget & Hpa) & Hv) & Hup); simpl in *.
    unfold state_get in Hget; destruct (frames o) as [| f fr] eqn:EF; [discriminate |]; injection Hget as <-.
    destruct (pa_shift _ _ _ _ MMove _ ltac:(discriminate) Hpa) as [Ea Hpa']; simpl in Ea; subst va.
    pose proof (pa_move_outside _ _ _ _ _ Hpa not_inside_nil) as Hout; simpl in Hout.
    apply state_updates_write in Hup as [_ ->].
    pose proof (f_equal (@length _) (le_sharp_tys _ _ Hle)) as Hlen; unfold state_tys in Hlen; simpl in Hlen; rewrite !length_map, EF in Hlen.
    destruct (frames ol) as [| fl frl] eqn:EFl; simpl in Hlen; try discriminate.
    destruct (le_down _ _ 1 x dp v Hle (fun C => Hout (or_introl C)) Hv) as (vl & Hvl & Rv).
    pose proof (pa_down _ _ 1 x [] _ pc MMove _ Hle ltac:(discriminate) (@in_nil _ PiUnloan)
                  (frame_slot (push_frame Fr o) 1 f x ltac:(simpl; rewrite EF; reflexivity)) (Hpa' (Inframes 1 x) (push_frame Fr o))
                  _ (frame_slot (push_frame Fl ol) 1 fl x ltac:(simpl; rewrite EFl; reflexivity))) as Hpal.
    assert (Hab : fp_disjoint (Inframes 1 x, dp) (Inframes 0 InVar, dpa)) by (apply fp_disjoint_slot; discriminate).
    destruct (le_sharp_swap 1 x dp 0 InVar dpa Hab (fun C => Hout (or_introl C)) (fun C => Hin (or_introl C)) _ _ _ Hle
                (move_swap _ _ _ _ _ _ _ Hr Hv (eq_sym (ty_of_bot_of _)))) as (ols & Hsl & Hles).
    { intros ? ? _ _; split; left; assumption. }
    pose proof Rv as (Ety & _ & _).
    rewrite (swap_st_det _ _ _ _ _ _ _ _ _ Hsl (move_swap _ _ _ _ _ _ _ Hl Hvl ltac:(rewrite ty_of_bot_of; exact Ety))) in Hles.
    exists vl, (state_write (Inframes 0 x, dp) ol (bot_of (ty_of vl))); split; [| split; [exact Ety | rewrite Ety; exact Hles]].
    destruct (no_bl_down vl v Rv (conj Hnb Hnl)) as [Hnb' Hnl'].
    apply EMove; [| exact Hnb' | exact Hnl'].
    exists (Inframes 0 x, dp); split; [split |].
    + exists (frame_get x fl); split; [unfold state_get; rewrite EFl; reflexivity |].
      exact (proj2 (pa_shift _ _ _ _ MMove _ ltac:(discriminate) Hpal) (Inframes 0 x) ol).
    + exact Hvl.
    + apply state_updates_write; split; [exists vl; split; [exact Hvl | apply ty_of_bot_of] | reflexivity].
  (* EPair *)
  - destruct (IH0 ol Fl Fr (dpa ++ [PiProj 0]) Hle (not_inside_child _ _ Hin)
                (dp_applies_app _ _ _ _ _ Hr (DPPair0 _ _ _ _ (DPNil _))) (dp_applies_app _ _ _ _ _ Hl (DPPair0 _ _ _ _ (DPNil _))))
      as (v0l & o1l & Hev0 & Ety0 & Hle1).
    destruct (IH1 o1l _ _ (dpa ++ [PiProj 1]) Hle1 (not_inside_child _ _ Hin)) as (v1l & o2l & Hev1 & Ety1 & Hle2).
    { unfold val_set; simpl; apply val_map_disjoint_applies; [apply dp_disjoint_sibling | exact (dp_applies_app _ _ _ _ _ Hr (DPPair1 _ _ _ _ (DPNil _)))]. }
    { unfold val_set; simpl; apply val_map_disjoint_applies; [apply dp_disjoint_sibling | exact (dp_applies_app _ _ _ _ _ Hl (DPPair1 _ _ _ _ (DPNil _)))]. }
    exists (VPair v0l v1l), o2l; split; [exact (EPair _ _ _ _ _ _ _ Hev0 Hev1) |]; split; [simpl; congruence |].
    rewrite !inv_set, !frame_set_set_same, (val_set_pair _ _ _ _ _ _ Hr), (val_set_pair _ _ _ _ _ _ Hl) in Hle2.
    exact Hle2.
  (* ESumLeft *)
  - destruct (IH ol Fl Fr (dpa ++ [PiProj 0]) Hle (not_inside_child _ _ Hin)
                (dp_applies_app _ _ _ _ _ Hr (DPLeft _ _ _ _ (DPNil _))) (dp_applies_app _ _ _ _ _ Hl (DPLeft _ _ _ _ (DPNil _))))
      as (vl & o1l & Hev & Ety & Hle1).
    exists (VLeft vl t), o1l; split; [exact (ESumLeft _ _ _ _ _ Hev) |]; split; [simpl; congruence |].
    rewrite (val_set_left _ _ _ _ _ Hr), (val_set_left _ _ _ _ _ Hl) in Hle1; exact Hle1.
  (* ESumRight *)
  - destruct (IH ol Fl Fr (dpa ++ [PiProj 1]) Hle (not_inside_child _ _ Hin)
                (dp_applies_app _ _ _ _ _ Hr (DPRight _ _ _ _ (DPNil _))) (dp_applies_app _ _ _ _ _ Hl (DPRight _ _ _ _ (DPNil _))))
      as (vl & o1l & Hev & Ety & Hle1).
    exists (VRight t vl), o1l; split; [exact (ESumRight _ _ _ _ _ Hev) |]; split; [simpl; congruence |].
    rewrite (val_set_right _ _ _ _ _ Hr), (val_set_right _ _ _ _ _ Hl) in Hle1; exact Hle1.
  (* EUnit *)
  - exists VUnit, ol; split; [apply EUnit |]; split; [reflexivity |].
    rewrite (val_set_self _ _ _ Hl), (val_set_self _ _ _ Hr); destruct Fl, Fr; exact Hle.
Qed.

(** The callee's entry states: the left argument refines the right one. *)
Lemma op_mono_call ol or op v_r o'r tret tloc :
  le_sharp ol or -> op_evals or op v_r o'r ->
  exists v_l o'l,
    op_evals ol op v_l o'l /\ ty_of v_l = ty_of v_r /\
    le_sharp
      {| frames := {| locv := bot_of tloc; inv := v_l; retv := bot_of tret |} :: frames o'l;
         anons := anons o'l; abs := abs o'l |}
      {| frames := {| locv := bot_of tloc; inv := v_r; retv := bot_of tret |} :: frames o'r;
         anons := anons o'r; abs := abs o'r |}.
Proof.
  intros Hle Hev.
  set (Fs := {| locv := bot_of tloc; inv := skel op v_r; retv := bot_of tret |}).
  assert (HFs : forall f y, In f [Fs] -> val_has_no_locs (frame_get y f)).
  { intros f y [<- | []] l; destruct y; simpl; [apply bot_of_no_locs | apply skel_no_locs | apply bot_of_no_locs]. }
  destruct (le_sharp_restack 0 [Fs] HFs ol or (push_frame Fs or) Hle (restack_exists 0 [Fs] or (le_0_n _)))
    as (ol' & Hrl & Hle0).
  rewrite (rl_state_det _ _ _ (restack_ok 0 [Fs] HFs) _ _ _ Hrl (restack_exists 0 [Fs] ol (le_0_n _))) in Hle0.
  destruct (op_mono_acc _ _ _ _ Hev ol Fs Fs [] Hle0 (fun H => match H with or_introl C => C | or_intror (ex_intro _ _ C) => C end)
              (DPNil _) (DPNil _)) as (v_l & o'l & Hev_l & Ety & Hle').
  exists v_l, o'l; split; [exact Hev_l |]; split; [exact Ety | exact Hle'].
Qed.


(** * The value in flight *)

Lemma op_mono ol or op v_r o'r :
  le_sharp ol or -> op_evals or op v_r o'r ->
  exists v_l o'l, op_evals ol op v_l o'l /\ ty_of v_l = ty_of v_r /\
    le_sharp (push_frame (hold v_l) o'l) (push_frame (hold v_r) o'r).
Proof. exact (op_mono_call ol or op v_r o'r TUnit TUnit). Qed.

(** ** Writing it at the target: the slot and the target trade values, the
    frame is popped, and the two bottoms it leaves in the anons go. *)

Lemma push_anon_bots o v :
  le_sharp (push_anon v o) {| frames := frames o; anons := [bot_of TUnit; v; bot_of TUnit] ++ anons o; abs := abs o |}.
Proof.
  eapply rt_trans; [apply rt_step, (LeAnonValue TUnit) |].
  eapply rt_trans; [apply rt_step, (LeAnonValue TUnit) |].
  apply rt_step, LePermAnons; simpl; apply perm_skip, perm_swap.
Qed.

Lemma bots_push_anon o v :
  le_sharp {| frames := frames o; anons := [bot_of TUnit; v; bot_of TUnit] ++ anons o; abs := abs o |} (push_anon v o).
Proof.
  eapply rt_trans; [apply rt_step, LeToAbs, ToAbsEmpty; intro l0; exact (bot_of_no_locs l0 TUnit) |]; simpl.
  eapply rt_trans; [apply rt_step, LePermAnons, perm_swap |].
  eapply rt_trans; [apply rt_step, LeToAbs, ToAbsEmpty; intro l0; exact (bot_of_no_locs l0 TUnit) |]; simpl.
  destruct o; apply rt_refl.
Qed.

Lemma write_hold o v w : state_write (Inframes 0 InVar, []) (push_frame (hold v) o) w = push_frame (hold w) o.
Proof. destruct o; reflexivity. Qed.

Lemma pop_hold o w :
  rl_state (restack 1 []) (push_frame (hold w) o)
    {| frames := frames o; anons := [bot_of TUnit; w; bot_of TUnit] ++ anons o; abs := abs o |}.
Proof. exists [bot_of TUnit; w; bot_of TUnit]; destruct o; repeat split; simpl; lia || reflexivity. Qed.

Lemma hold_slot F o : fp_applies (Inframes 0 InVar, []) (push_frame F o) (inv F).
Proof. exact (frame_slot (push_frame F o) 0 F InVar eq_refl). Qed.

Lemma pushed_applies F o n x d v : fp_applies (Inframes (S n) x, d) (push_frame F o) v <-> fp_applies (Inframes n x, d) o v.
Proof. split; intros [b [Hb Hd]]; exists b; split; assumption. Qed.

Lemma assign_val_mono ol or v_l v_r p o1r :
  no_bottoms v_r -> no_loans v_r ->
  le_sharp (push_frame (hold v_l) ol) (push_frame (hold v_r) or) ->
  assign_val_evals or p v_r o1r ->
  exists o1l, assign_val_evals ol p v_l o1l /\ le_sharp o1l o1r.
Proof.
  intros Hnb Hnl Hle Hav; destruct p as [pc x].
  inversion Hav as [o' v p' vp o'' Hrw Hol]; subst; clear Hav.
  destruct Hrw as ([va dp] & ((bigv & Hget & Hpa) & Hvp) & Hup); simpl in *.
  destruct (pa_shift _ _ _ _ MMut _ ltac:(discriminate) Hpa) as [Ea Hpa']; simpl in Ea; subst va.
  pose proof (pa_no_unloan _ _ _ _ _ _ Hpa ltac:(discriminate) (@in_nil _ PiUnloan)) as Hu2; simpl in Hu2.
  set (Ol0 := push_frame (hold v_l) ol) in *; set (Or0 := push_frame (hold v_r) or) in *.
  pose proof (f_equal (@length _) (le_sharp_tys _ _ Hle)) as Hlen; unfold state_tys in Hlen; simpl in Hlen; rewrite !length_map in Hlen.
  unfold state_get in Hget; destruct (frames or) as [| f fr] eqn:EF; [discriminate |]; injection Hget as <-.
  destruct (frames ol) as [| fl frl] eqn:EFl; simpl in Hlen; try discriminate.
  (* the target on the left *)
  pose proof (pa_down _ _ 1 x [] _ pc MMut _ Hle ltac:(discriminate) (@in_nil _ PiUnloan)
                (frame_slot Or0 1 f x ltac:(simpl; rewrite EF; reflexivity)) (Hpa' (Inframes 1 x) Or0)
                _ (frame_slot Ol0 1 fl x ltac:(simpl; rewrite EFl; reflexivity))) as Hpal.
  apply pa_shift in Hpal as [_ Hpal]; [| discriminate].
  assert (Hvp' : fp_applies (Inframes 1 x, dp) Or0 vp) by (apply pushed_applies; exact Hvp).
  destruct (le_down _ _ _ _ _ _ Hle Hu2 Hvp') as (vpl & Hvpl & (Etyp & Holp & _)).
  destruct (le_down _ _ _ _ _ _ Hle (@in_nil _ PiUnloan) (hold_slot (hold v_r) or)) as (vl' & Hvl' & (Ety & _)).
  rewrite (fp_applies_det _ _ _ _ Hvl' (hold_slot (hold v_l) ol)) in Ety; simpl in Ety.
  destruct (state_updates_old _ _ _ _ Hup) as (old & Hold & Etyr); rewrite (fp_applies_det _ _ _ _ Hold Hvp) in Etyr.
  apply state_updates_write in Hup as [_ ->].
  (* the slot and the target trade values *)
  assert (Hab : fp_disjoint (Inframes 0 InVar, []) (Inframes 1 x, dp)) by (apply fp_disjoint_slot; discriminate).
  assert (Hswr : swap_st 0 InVar [] 1 x dp Or0 (state_write (Inframes 1 x, dp) (state_write (Inframes 0 InVar, []) Or0 vp) v_r))
    by (exists v_r, vp; split; [exact (hold_slot (hold v_r) or) |]; split; [exact Hvp' |]; split; [exact Etyr | reflexivity]).
  destruct (le_sharp_swap 0 InVar [] 1 x dp Hab (@in_nil _ PiUnloan) Hu2 _ _ _ Hle Hswr) as (ols & Hsl & Hles).
  { intros va vb Ha _; split; [right; right | left; intros [[] | [? []]]].
    rewrite (fp_applies_det _ _ _ _ Ha (frame_slot (fstate (frames Or0)) 0 (hold v_r) InVar eq_refl)); split; assumption. }
  assert (Hswl : swap_st 0 InVar [] 1 x dp Ol0 (state_write (Inframes 1 x, dp) (state_write (Inframes 0 InVar, []) Ol0 vpl) v_l))
    by (exists v_l, vpl; split; [exact (hold_slot (hold v_l) ol) |]; split; [exact Hvpl |]; split; [congruence | reflexivity]).
  rewrite (swap_st_det _ _ _ _ _ _ _ _ _ Hsl Hswl) in Hles.
  unfold Ol0, Or0 in Hles; rewrite !write_hold, !pushed_write in Hles.
  (* the frame is popped *)
  destruct (le_sharp_restack 1 [] (fun f x H => match H with end) _ _ _ Hles (pop_hold _ _)) as (ol2 & Hrl & Hle2).
  rewrite (rl_state_det _ _ _ restack_pop_ok _ _ _ Hrl (pop_hold _ _)) in Hle2.
  exists (push_anon vpl (state_write (Inframes 0 x, dp) ol v_l)); split.
  - apply AssignValEvals; [| intro C; exact (Hol (Holp C))].
    exists (Inframes 0 x, dp); split; [split |].
    + exists (frame_get x fl); split; [unfold state_get; rewrite EFl; reflexivity | exact (Hpal (Inframes 0 x) ol)].
    + apply (pushed_applies (hold v_l)); exact Hvpl.
    + apply state_updates_write; split; [| reflexivity].
      exists vpl; split; [apply (pushed_applies (hold v_l)); exact Hvpl | congruence].
  - eapply rt_trans; [apply push_anon_bots |]; eapply rt_trans; [exact Hle2 |]; apply bots_push_anon.
Qed.

(** * Borrows

    The frame holds a reference whose entries are dead until borrowed; a
    borrow of part [q] seats its entry there. *)

Definition entry_label (b : borrow_entry) : option loc :=
  match b with BMut l _ | BShared l _ => Some l | BDead _ => None end.

(** A label of the entry that is fresh in the state is fresh in [v] too. *)
Definition label_outside (b : borrow_entry) (o : state) (v : val) : Prop :=
  forall l, entry_label b = Some l -> ~ state_contains_loc l o -> ~ val_contains_loc l v.

Lemma write_hold_at o v d w :
  state_write (Inframes 0 InVar, d) (push_frame (hold v) o) w = push_frame (hold (val_set d v w)) o.
Proof. destruct o; reflexivity. Qed.

Lemma seat_set q l a t bc w :
  val_set [PiUnbor q] (VBorrow t (seat q (BMut l a) bc)) w = VBorrow t (seat q (BMut l w) bc).
Proof. unfold val_set, seat; simpl; unfold content_map; rewrite content_upd_comp; reflexivity. Qed.

Lemma mut_entry_mono ol or t bc_l bc_r q p b_r o'r :
  le_sharp (push_frame (hold (VBorrow t bc_l)) ol) (push_frame (hold (VBorrow t bc_r)) or) ->
  vp_applies q bc_l (BDead TMut) -> vp_applies q bc_r (BDead TMut) ->
  borrow_at or p TMut b_r o'r -> label_outside b_r or (VBorrow t bc_r) ->
  exists b_l o'l,
    borrow_at ol p TMut b_l o'l /\ label_outside b_l ol (VBorrow t bc_l) /\
    le_sharp (push_frame (hold (VBorrow t (seat q b_l bc_l))) o'l)
             (push_frame (hold (VBorrow t (seat q b_r bc_r))) o'r).
Proof.
  intros Hle Hql Hqr Hb Hout.
  inversion Hb as [o o' p0 v_r lr Hrw Hnb Hnl Hfr |]; subst; clear Hb; destruct p as [pc x].
  destruct Hrw as ([va dp] & ((bigv & Hget & Hpa) & Hv) & Hup); simpl in *.
  destruct (pa_shift _ _ _ _ MMut _ ltac:(discriminate) Hpa) as [Ea Hpa']; simpl in Ea; subst va.
  pose proof (pa_no_unloan _ _ _ _ _ _ Hpa ltac:(discriminate) (@in_nil _ PiUnloan)) as Hu2; simpl in Hu2.
  apply state_updates_write in Hup as [_ ->].
  set (T := ty_of v_r).
  set (Ol0 := push_frame (hold (VBorrow t bc_l)) ol) in *; set (Or0 := push_frame (hold (VBorrow t bc_r)) or) in *.
  (* the dead entry becomes [BMut lr (VMutLoan lr T)] on the right, a fresh label's on the left *)
  assert (Hfr0 : ~ state_contains_loc lr Or0).
  { intro Hc; destruct (proj1 (scl_push_frame _ _ _) Hc) as [C | [y C]]; [exact (Hfr C) |].
    destruct y; cbn [frame_get hold locv inv retv] in C; first [exact (bot_of_no_locs _ _ C) | exact (Hout lr eq_refl Hfr C)]. }
  assert (Hm : mint_st q T lr Or0 (push_frame (hold (VBorrow t (seat q (BMut lr (VMutLoan lr T)) bc_r))) or)).
  { exists t, bc_r; split; [exact (hold_slot _ _) | split; [exact Hqr | symmetry; apply write_hold]]. }
  assert (Hd0 : slot_dead 0 InVar q TMut Ol0)
    by (intros t0 bc0 H0; injection (fp_applies_det _ _ _ _ H0 (hold_slot _ _)) as -> ->; exact Hql).
  destruct (le_sharp_mint _ _ _ _ _ _ Hd0 Hle Hfr0 Hm) as (l & ol1 & Hfl & Hml & Hle1).
  destruct Hml as (t' & bc' & Hh & _ & ->).
  pose proof (fp_applies_det _ _ _ _ Hh (hold_slot _ _)) as Eh; injection Eh as -> ->.
  unfold Ol0 in Hle1; rewrite write_hold in Hle1.
  (* the borrowed value and the loan trade places *)
  set (Hr1 := hold (VBorrow t (seat q (BMut lr (VMutLoan lr T)) bc_r))) in Hle1.
  set (Hl1 := hold (VBorrow t (seat q (BMut l (VMutLoan l T)) bc_l))) in Hle1.
  assert (Hab : fp_disjoint (Inframes 1 x, dp) (Inframes 0 InVar, [PiUnbor q])) by (apply fp_disjoint_slot; discriminate).
  assert (Hu3 : ~ In PiUnloan [PiUnbor q]) by (intros [E | []]; discriminate E).
  assert (Hvr : fp_applies (Inframes 1 x, dp) (push_frame Hr1 or) v_r) by (apply pushed_applies; exact Hv).
  assert (Hlr : forall F l0 bc, F = hold (VBorrow t (seat q (BMut l0 (VMutLoan l0 T)) bc)) -> vp_applies q bc (BDead TMut) ->
                  forall o, fp_applies (Inframes 0 InVar, [PiUnbor q]) (push_frame F o) (VMutLoan l0 T)).
  { intros F l0 bc -> Hq o; apply (fp_applies_app (Inframes 0 InVar, []) [PiUnbor q] _ _ _ (hold_slot _ _)).
    eapply DPUnbor; [exact (content_upd_applies _ _ _ (fun _ => BMut l0 (VMutLoan l0 T)) Hq) | constructor]. }
  assert (Hswr : swap_st 1 x dp 0 InVar [PiUnbor q] (push_frame Hr1 or)
                   (state_write (Inframes 0 InVar, [PiUnbor q]) (state_write (Inframes 1 x, dp) (push_frame Hr1 or) (VMutLoan lr T)) v_r))
    by (exists v_r, (VMutLoan lr T); split; [exact Hvr |]; split; [exact (Hlr _ _ _ eq_refl Hqr or) |]; split; reflexivity).
  destruct (le_sharp_swap 1 x dp 0 InVar [PiUnbor q] Hab Hu2 Hu3 _ _ _ Hle1 Hswr) as (ol2 & Hsl & Hle2).
  { intros va vb Ha _; split; [right; right | right; left; right; exists q; left; reflexivity].
    assert (Hva : va = v_r) by exact (fp_applies_det _ _ _ _ Ha Hvr).
    rewrite Hva; split; assumption. }
  destruct Hsl as (va_l & vb_l & Ha_l & Hb_l & Ety & ->).
  pose proof (fp_applies_det _ _ _ _ Hb_l (Hlr _ _ _ eq_refl Hql ol)) as Evb; subst vb_l.
  unfold Hr1, Hl1 in Hle2; rewrite !pushed_write, !write_hold_at, !seat_set in Hle2.
  apply pushed_applies in Ha_l.
  (* the left borrow *)
  pose proof (f_equal (@length _) (le_sharp_tys _ _ Hle)) as Hlen; unfold state_tys in Hlen; simpl in Hlen; rewrite !length_map in Hlen.
  unfold state_get in Hget; destruct (frames or) as [| f fr] eqn:EF; [discriminate |]; injection Hget as <-.
  destruct (frames ol) as [| fl frl] eqn:EFl; simpl in Hlen; try discriminate.
  pose proof (pa_down _ _ 1 x [] _ pc MMut _ Hle ltac:(discriminate) (@in_nil _ PiUnloan)
                (frame_slot Or0 1 f x ltac:(simpl; rewrite EF; reflexivity)) (Hpa' (Inframes 1 x) Or0) _
                (frame_slot Ol0 1 fl x ltac:(simpl; rewrite EFl; reflexivity))) as Hpal.
  apply pa_shift in Hpal as [_ Hpal]; [| discriminate].
  destruct (le_down _ _ _ _ _ _ Hle Hu2 (proj2 (pushed_applies _ _ _ _ _ _) Hv)) as (vl & Hvl & Rv).
  rewrite (fp_applies_det _ _ _ _ Hvl (proj2 (pushed_applies _ _ _ _ _ _) Ha_l)) in Rv.
  destruct (no_bl_down _ _ Rv (conj Hnb Hnl)) as [Hnb' Hnl'].
  exists (BMut l va_l), (state_write (Inframes 0 x, dp) ol (VMutLoan l T)); split; [| split].
  - apply MutBorrowAt; [| exact Hnb' | exact Hnl' | intro C; apply Hfl; apply scl_push_frame; left; exact C].
    exists (Inframes 0 x, dp); split; [split; [exists (frame_get x fl); split; [unfold state_get; rewrite EFl; reflexivity | exact (Hpal (Inframes 0 x) ol)] |] |].
    + exact Ha_l.
    + simpl in Ety; apply state_updates_write; split; [exists va_l; split; [exact Ha_l | reflexivity] | rewrite Ety; reflexivity].
  - intros l0 E _; injection E as <-; intro C; apply Hfl; apply scl_push_frame; right; exists InVar; exact C.
  - exact Hle2.
Qed.

Lemma hold_noshr t bc : ~ has_shr_loan (VBorrow t bc) -> no_shr_frame (hold (VBorrow t bc)).
Proof. intros H [| |]; simpl; try exact H; intros (dp & l & u & Hd); inversion Hd. Qed.

Lemma shr_entry_mono ol or t bc_l bc_r q p b_r o'r :
  le_sharp (push_frame (hold (VBorrow t bc_l)) ol) (push_frame (hold (VBorrow t bc_r)) or) ->
  swf (push_frame (hold (VBorrow t bc_l)) ol) -> ~ has_shr_loan (VBorrow t bc_l) ->
  vp_applies q bc_l (BDead TShr) -> vp_applies q bc_r (BDead TShr) ->
  borrow_at or p TShr b_r o'r -> label_outside b_r or (VBorrow t bc_r) ->
  exists b_l o'l,
    borrow_at ol p TShr b_l o'l /\ label_outside b_l ol (VBorrow t bc_l) /\
    le_sharp (push_frame (hold (VBorrow t (seat q b_l bc_l))) o'l)
             (push_frame (hold (VBorrow t (seat q b_r bc_r))) o'r).
Proof.
  intros Hle Hw Hns Hql Hqr Hb Hout.
  inversion Hb as [| o o' p0 [va d] v l Hr Hnb Hnm Hs]; subst; clear Hb.
  assert (Hseat : shr_seat q p (push_frame (hold (VBorrow t bc_r)) or) l
                    (push_frame (hold (VBorrow t (seat q (BShared l (ty_of v)) bc_r))) o'r)).
  { exists (fshift va, d), v, (push_frame (hold (VBorrow t bc_r)) o'r), t, bc_r.
    split; [exact (read_read1 _ _ _ _ _ _ Hr) |]; split; [exact Hnb |]; split; [exact Hnm |].
    split; [apply shr_borrow_push; [| exact Hs] |].
    - intros Hf [| |] C; simpl in C; [exact (bot_of_no_locs l TUnit C) | exact (Hout l eq_refl Hf C) | exact (bot_of_no_locs l TUnit C)].
    - split; [exact (hold_slot _ _) | split; [exact Hqr | symmetry; apply write_hold]]. }
  destruct (le_sharp_shr_case _ _ Hle Hw _ _ _ _ Hseat) as (l' & A' & Hsa & HleA).
  destruct Hsa as (pi' & v' & om & t' & bc' & Hr1 & Hnb' & Hnm' & Hsb & Hh & _ & ->).
  destruct (read1_read _ _ _ _ _ (hold_noshr _ _ Hns) Hr1) as (va' & d' & -> & Hr').
  destruct (shr_borrow_label _ _ _ _ _ Hsb) as [Hfl | [x Ex]].
  all: destruct (shr_borrow_pop _ _ _ _ _ _ _ Hsb) as (o'' & -> & Hsb').
  all: pose proof (fp_applies_det _ _ _ _ Hh (hold_slot _ _)) as Eh; injection Eh as -> ->.
  all: exists (BShared l' (ty_of v')), o''; split; [exact (SharedBorrowAt _ _ _ _ _ _ Hr' Hnb' Hnm' Hsb') |].
  all: rewrite write_hold in HleA; split; [| exact HleA].
  - intros l0 E _; injection E as <-; intro C; apply Hfl, scl_push_frame; right; exists InVar; exact C.
  - intros l0 E Hf; injection E as <-; exfalso; apply Hf; rewrite Ex in Hr'.
    exact (SCL _ _ _ _ (proj2 Hr') (IsShrLoan _ _)).
Qed.

Lemma entry_mono ol or t bc_l bc_r q k p b_r o'r :
  le_sharp (push_frame (hold (VBorrow t bc_l)) ol) (push_frame (hold (VBorrow t bc_r)) or) ->
  swf (push_frame (hold (VBorrow t bc_l)) ol) -> ~ has_shr_loan (VBorrow t bc_l) ->
  vp_applies q bc_l (BDead k) -> vp_applies q bc_r (BDead k) ->
  borrow_at or p k b_r o'r -> label_outside b_r or (VBorrow t bc_r) ->
  exists b_l o'l,
    borrow_at ol p k b_l o'l /\ label_outside b_l ol (VBorrow t bc_l) /\
    le_sharp (push_frame (hold (VBorrow t (seat q b_l bc_l))) o'l)
             (push_frame (hold (VBorrow t (seat q b_r bc_r))) o'r).
Proof.
  intros Hle Hw Hns Hql Hqr Hb Hout; destruct k.
  - exact (mut_entry_mono _ _ _ _ _ _ _ _ _ Hle Hql Hqr Hb Hout).
  - exact (shr_entry_mono _ _ _ _ _ _ _ _ _ Hle Hw Hns Hql Hqr Hb Hout).
Qed.

(** ** The borrow of a double view

    Its second entry is taken with the first entry's content held as an
    anon; the anon is not read, written or borrowed, so the borrow is one
    on the state without it, with its label fresh in the content too. *)

Lemma push_anon_inj c o o' : push_anon c o = push_anon c o' -> o = o'.
Proof. destruct o, o'; intro E; inversion E; reflexivity. Qed.

Lemma scl_push_anon l c o : state_contains_loc l (push_anon c o) <-> state_contains_loc l o \/ val_contains_loc l c.
Proof.
  split.
  - intro H; inversion H as [? [va d] v ? Hv Hb]; subst; destruct (val_addr_eq_dec va (Anon 0)) as [-> | Hne].
    + right; apply fp_applies_anon0 in Hv; exact (VCL _ _ _ _ Hv Hb).
    + destruct (anon_shift_total _ Hne) as [va' ->]; apply fp_applies_shift in Hv; left; exact (SCL _ _ _ _ Hv Hb).
  - intros [H | Hc].
    + inversion H as [? [va d] v ? Hv Hb]; subst; exact (SCL _ (anon_shift va, d) _ _ (proj2 (fp_applies_shift _ _ _ _ _) Hv) Hb).
    + inversion Hc as [? dp ? sv Hd Hb]; subst; exact (SCL _ (Anon 0, dp) _ _ (proj2 (fp_applies_anon0 _ _ _ _) Hd) Hb).
Qed.

Lemma anon_shift_inj a b : anon_shift a = anon_shift b -> a = b.
Proof. destruct a, b; simpl; congruence. Qed.

Lemma read_at_unshift c o p k pi v :
  ~ has_shr_loan c -> read_at (push_anon c o) p k pi v ->
  exists va d, pi = (anon_shift va, d) /\ read_at o p k (va, d) v.
Proof.
  intros Hc [[bigv [Hg Hpa]] Hv].
  assert (Hloan : forall va d l u, fp_applies (va, d) (push_anon c o) (VShrLoan l u) -> va <> Anon 0)
    by (intros va d l u H ->; apply Hc; exists d, l, u; exact (proj1 (fp_applies_anon0 _ _ _ _) H)).
  destruct (pa_unmap o _ anon_shift (fun va => va <> Anon 0) anon_shift_inj anon_shift_total Hloan
              (fun va d u H => proj1 (fp_applies_shift _ _ _ _ _) H) _ _ _ _ _ Hpa ltac:(discriminate)) as [Hne Hpa'].
  destruct pi as [va d]; cbn [fst] in Hne; destruct (anon_shift_total _ Hne) as [va0 ->].
  exists va0, d; split; [reflexivity |]; split; [exists bigv; split; [exact Hg | exact (Hpa' (Inframes 0 (snd p)) va0 eq_refl eq_refl)] |].
  exact (proj1 (fp_applies_shift _ _ _ _ _) Hv).
Qed.

Lemma read_at_shift c o p k va d v :
  read_at o p k (va, d) v -> read_at (push_anon c o) p k (anon_shift va, d) v.
Proof.
  intros [[bigv [Hg Hpa]] Hv]; split; [exists bigv; split; [exact Hg | exact (pa_map o _ anon_shift (fun va0 d0 u0 H => proj2 (fp_applies_shift va0 d0 c o u0) H) _ _ _ _ _ Hpa)] |].
  apply fp_applies_shift; exact Hv.
Qed.

Lemma shift_not_abs va : (forall r i, anon_shift va <> InAbs r i) <-> (forall r i, va <> InAbs r i).
Proof. destruct va; simpl; split; intros H r i E; try discriminate E; exact (H r i E). Qed.

Lemma borrow_at_push_anon_inv c o p k b o'' :
  no_loans c -> borrow_at (push_anon c o) p k b o'' ->
  exists o', o'' = push_anon c o' /\ borrow_at o p k b o' /\ label_outside b o c.
Proof.
  intros [_ Hc] H; inversion H as [o0 o1 p0 v l Hrw Hnb Hnl Hfr | o0 o1 p0 pi v l Hr Hnb Hnm Hs]; subst.
  - destruct Hrw as (pi & Hr & Hu).
    destruct (read_at_unshift _ _ _ _ _ _ Hc Hr) as (va0 & d & -> & Hr'); simpl in Hu.
    apply state_updates_write in Hu as [[u [Hu Ht]] ->]; rewrite write_shift.
    rewrite scl_push_anon in Hfr.
    eexists; split; [reflexivity |]; split.
    + apply MutBorrowAt; [| exact Hnb | exact Hnl | intro C; apply Hfr; left; exact C].
      exists (va0, d); split; [exact Hr' |]; apply state_updates_write; split; [| reflexivity].
      exists u; split; [exact (proj1 (fp_applies_shift _ _ _ _ _) Hu) | exact Ht].
    + intros l' E _; injection E as <-; intro C; apply Hfr; right; exact C.
  - destruct (read_at_unshift _ _ _ _ _ _ Hc Hr) as (va0 & d & -> & Hr').
    inversion Hs as [pi0 l0 v0 o0 | pi0 v0 l0 o0 o1 Hna Hnl Hfr Hu | pi0 v0 l0 o0 r i dp2 lk vk Ea Hnl Hfr Ed Hlk]; subst.
    + exists o; split; [reflexivity |]; split.
      * exact (SharedBorrowAt _ _ _ _ _ _ Hr' Hnb Hnm (ShrBorrowReuse _ _ _ _)).
      * intros l' E Hf; injection E as <-; exfalso; apply Hf; destruct Hr' as [_ Hv]; exact (SCL _ _ _ _ Hv (IsShrLoan _ _)).
    + apply state_updates_write in Hu as [[u [Hu Ht]] ->]; rewrite write_shift; rewrite scl_push_anon in Hfr.
      eexists; split; [reflexivity |]; split.
      * apply (SharedBorrowAt _ _ _ _ _ _ Hr' Hnb Hnm), ShrBorrowWrap; [apply shift_not_abs; exact Hna | exact Hnl | intro C; apply Hfr; left; exact C |].
        apply state_updates_write; split; [| reflexivity]; exists u; split; [exact (proj1 (fp_applies_shift _ _ _ _ _) Hu) | exact Ht].
      * intros l' E _; injection E as <-; intro C; apply Hfr; right; exact C.
    + destruct va0 as [n x | j | r' i']; simpl in Ea; try discriminate; injection Ea as -> ->.
      rewrite scl_push_anon in Hfr; simpl in Hlk; apply (fp_applies_shift (InAbs r i)) in Hlk.
      exists (push_abs [VBorrow (ty_of vk) (SingleBorrow VPEpsilon (BShared lk (ty_of vk))); VShrLoan l (sym_of (ty_of v))] o).
      split; [reflexivity |]; split.
      * apply (SharedBorrowAt _ _ _ _ _ _ Hr' Hnb Hnm), (ShrBorrowAbs _ _ _ _ r i dp2 lk vk);
          [reflexivity | exact Hnl | intro C; apply Hfr; left; exact C | exact Ed | exact Hlk].
      * intros l' E _; injection E as <-; intro C; apply Hfr; right; exact C.
Qed.

Lemma borrow_at_push_anon_intro c o p k b o' :
  no_loans c -> borrow_at o p k b o' -> label_outside b o c ->
  borrow_at (push_anon c o) p k b (push_anon c o').
Proof.
  intros _ H Hout; destruct H as [o o' p v l Hrw Hnb Hnl Hfr | o o' p pi v l Hr Hnb Hnm Hs].
  - destruct Hrw as ([va d] & Hr & Hu); apply state_updates_write in Hu as [[u [Hu Ht]] ->].
    apply MutBorrowAt; [| exact Hnb | exact Hnl | rewrite scl_push_anon; intros [C | C]; [exact (Hfr C) | exact (Hout l eq_refl Hfr C)]].
    exists (anon_shift va, d); split; [exact (read_at_shift c _ _ _ _ _ _ Hr) |].
    rewrite <- write_shift; apply state_updates_write; split; [| reflexivity]; exists u; split; [exact (proj2 (fp_applies_shift _ _ _ _ _) Hu) | exact Ht].
  - destruct pi as [va d]; apply (SharedBorrowAt _ _ _ (anon_shift va, d) v); [exact (read_at_shift c _ _ _ _ _ _ Hr) | exact Hnb | exact Hnm |].
    inversion Hs as [pi0 l0 v0 o0 | pi0 v0 l0 o0 o1 Hna Hnl Hfr Hu | pi0 v0 l0 o0 r i dp2 lk vk Ea Hnl Hfr Ed Hlk]; subst.
    + apply ShrBorrowReuse.
    + apply state_updates_write in Hu as [[u [Hu Ht]] ->]; rewrite <- write_shift.
      apply ShrBorrowWrap; [apply shift_not_abs; exact Hna | exact Hnl | rewrite scl_push_anon; intros [C | C]; [exact (Hfr C) | exact (Hout l eq_refl Hfr C)] |].
      apply state_updates_write; split; [| reflexivity]; exists u; split; [exact (proj2 (fp_applies_shift _ _ _ _ _) Hu) | exact Ht].
    + simpl in Ea; subst va; apply (ShrBorrowAbs (anon_shift (InAbs r i), d) v l (push_anon c o) r i dp2 lk vk);
        [reflexivity | exact Hnl | rewrite scl_push_anon; intros [C | C]; [exact (Hfr C) | exact (Hout l eq_refl Hfr C)] | exact Ed |].
      exact (proj2 (fp_applies_shift (InAbs r i) _ _ _ _) Hlk).
Qed.

Lemma borrow_at_content_no_loans o p k b o' : borrow_at o p k b o' -> no_loans (entry_content b).
Proof.
  destruct 1 as [o o' p v l _ _ Hnl _ | o o' p pi v l _ _ _ _]; [exact Hnl |].
  split; intros (dp & l' & ? & Hd); inversion Hd.
Qed.

Lemma borrow_at_label_in o p k b o' : borrow_at o p k b o' -> forall l, entry_label b = Some l -> state_contains_loc l o'.
Proof.
  intros H l E; destruct H as [o o' p v l0 (pi & _ & Hu) _ _ _ | o o' p pi v l0 [_ Hv] _ _ Hs]; simpl in E; injection E as <-.
  - exact (SCL _ _ _ _ (state_updates_applies _ _ _ _ Hu) (IsMutLoan _ _)).
  - destruct Hs as [pi l0 v0 o | pi v l0 o o' _ _ _ Hu | pi v l0 o r i dp2 lk vk _ _ _ _ _].
    + exact (SCL _ _ _ _ Hv (IsShrLoan _ _)).
    + exact (SCL _ _ _ _ (state_updates_applies _ _ _ _ Hu) (IsShrLoan _ _)).
    + refine (SCL _ (InAbs 0 1, []) _ _ _ (IsShrLoan _ _)); exists (VShrLoan l0 (sym_of (ty_of v))); split; [reflexivity | constructor].
Qed.

Lemma lw_dead t bc : (forall q b, vp_applies q bc b -> exists k, b = BDead k) -> lw (VBorrow t bc).
Proof. intro Hd; apply lw_borrow; intros q l v He; destruct (Hd _ _ He) as [k E]; discriminate E. Qed.

Lemma lw_seat t q b bc :
  lw (VBorrow t bc) -> entry_lw b -> lw (VBorrow t (seat q b bc)).
Proof.
  intros Hbc Hb; apply lw_borrow; intros q' l v He.
  destruct (viewpoint_eq_dec q' q) as [-> | Hne].
  - destruct (content_upd_same _ _ _ _ He) as [b0 [_ E]]; exact (Hb _ _ (eq_sym E)).
  - exact (lw_borrow_inv _ _ _ _ _ Hbc (content_upd_back _ _ _ _ _ Hne He)).
Qed.

Lemma seat_dead_single q k b : seat q b (SingleBorrow q (BDead k)) = SingleBorrow q b.
Proof. unfold seat, content_upd; rewrite vp_eqb_refl; reflexivity. Qed.

Lemma nob_dead B (HB : forall sv, B sv -> leafy sv) t bc :
  (forall q b, vp_applies q bc b -> exists k, b = BDead k) -> nob B (VBorrow t bc).
Proof. intro Hd; apply (nob_borrow B HB); intros q b He l v E; destruct (Hd _ _ He) as [k Ek]; congruence. Qed.

Lemma nob_seat B (HB : forall sv, B sv -> leafy sv) t q b bc :
  nob B (VBorrow t bc) -> entry_nob B b -> nob B (VBorrow t (seat q b bc)).
Proof.
  intros Hbc Hb; apply (nob_borrow B HB); intros q' b' He.
  destruct (viewpoint_eq_dec q' q) as [-> | Hne].
  - destruct (content_upd_same _ _ _ _ He) as [b0 [_ ->]]; exact Hb.
  - exact (nob_borrow_inv B _ _ _ _ Hbc (content_upd_back _ _ _ _ _ Hne He)).
Qed.

Lemma noshr_seat t q b bc :
  ~ has_shr_loan (VBorrow t bc) -> (forall l v, b = BMut l v -> ~ has_shr_loan v) -> ~ has_shr_loan (VBorrow t (seat q b bc)).
Proof.
  intros Hbc Hb H; destruct (has_shr_loan_borrow _ _ H) as (q' & l & v & He & Hs).
  destruct (viewpoint_eq_dec q' q) as [-> | Hne].
  - destruct (content_upd_same _ _ _ _ He) as [b0 [_ E]]; exact (Hb _ _ (eq_sym E) Hs).
  - apply Hbc; destruct Hs as (dp & l' & u & Hd); exists (PiUnbor q' :: dp), l', u.
    exact (DPUnbor _ _ _ _ _ _ _ (content_upd_back _ _ _ _ _ Hne He) Hd).
Qed.

Lemma push_skel ol or t bc :
  le_sharp ol or -> val_has_no_locs (VBorrow t bc) ->
  le_sharp (push_frame (hold (VBorrow t bc)) ol) (push_frame (hold (VBorrow t bc)) or).
Proof.
  intros Hle Hnl; set (Fs := hold (VBorrow t bc)).
  assert (HFs : forall f y, In f [Fs] -> val_has_no_locs (frame_get y f)).
  { intros f y [<- | []] l; destruct y; simpl; [exact (bot_of_no_locs l TUnit) | apply Hnl | exact (bot_of_no_locs l TUnit)]. }
  destruct (le_sharp_restack 0 [Fs] HFs ol or (push_frame Fs or) Hle (restack_exists 0 [Fs] or (le_0_n _))) as (ol' & Hrl & Hle0).
  rewrite (rl_state_det _ _ _ (restack_ok 0 [Fs] HFs) _ _ _ Hrl (restack_exists 0 [Fs] ol (le_0_n _))) in Hle0.
  exact Hle0.
Qed.

Lemma borrow_evals_mono ol or t p V bc_r o'r :
  le_sharp ol or -> loans_wf ol -> ignored_wf ol -> sym_pair_free ol -> abs_locs_wf ol -> borrow_evals or p V bc_r o'r ->
  exists bc_l o'l, borrow_evals ol p V bc_l o'l /\
    le_sharp (push_frame (hold (VBorrow t bc_l)) o'l) (push_frame (hold (VBorrow t bc_r)) o'r).
Proof.
  intros Hle Hlw Hiw Hsp Haw Hb.
  assert (Hdead : forall bc, (forall q b, vp_applies q bc b -> exists k, b = BDead k) ->
            swf (push_frame (hold (VBorrow t bc)) ol) /\ ~ has_shr_loan (VBorrow t bc) /\
            le_sharp (push_frame (hold (VBorrow t bc)) ol) (push_frame (hold (VBorrow t bc)) or) /\
            forall b o, label_outside b o (VBorrow t bc)).
  { intros bc Hd; split; [apply swf_push_hold; [exact Hlw | exact Hiw | exact Haw | exact Hsp | apply lw_dead, Hd | apply (nob_dead ig ig_leafy), Hd | apply (nob_dead sym_pair sym_pair_leafy), Hd | exact (noshr_dead _ _ Hd)] |].
    split; [exact (noshr_dead _ _ Hd) |].
    assert (Hnl : val_has_no_locs (VBorrow t bc)).
    { intros l Hc; apply vcl_borrow in Hc as (q & b & He & Hc); destruct (Hd _ _ He) as [k ->]; exact Hc. }
    split; [exact (push_skel _ _ _ _ Hle Hnl) | intros b o l _ _; exact (Hnl l)]. }
  destruct Hb as [o o' p q k b Hb | o0 o1 o2 p k0 k1 b0 b1 Hb0 Hb1].
  - (* BorrowSingle *)
    set (SK := SingleBorrow q (BDead k)).
    destruct (Hdead SK ltac:(intros q' b' He; inversion He; subst; exists k; reflexivity)) as (Hw0 & Hns0 & Hle0 & Hout0).
    destruct (entry_mono ol o t SK SK q k _ _ _ Hle0 Hw0 Hns0 (EntrySingle _ _) (EntrySingle _ _) Hb (Hout0 _ _))
      as (b_l & o'l & Hb_l & _ & Hle').
    exists (SingleBorrow q b_l), o'l; split; [apply BorrowSingle; exact Hb_l |].
    unfold SK in Hle'; rewrite !seat_dead_single in Hle'; exact Hle'.
  - (* BorrowDouble *)
    set (DD := DoubleBorrow (BDead k0) (BDead k1)).
    destruct (Hdead DD ltac:(intros q' b' He; inversion He; subst; eexists; reflexivity)) as (Hw0 & Hns0 & Hle0 & Hout0).
    destruct (borrow_at_push_anon_inv _ _ _ _ _ _ (borrow_at_content_no_loans _ _ _ _ _ Hb0) Hb1) as (o2' & E2 & Hb1' & Hout1).
    apply push_anon_inj in E2; subst o2'.
    destruct (entry_mono ol o0 t DD DD VP0 k0 _ _ _ Hle0 Hw0 Hns0 (EntryDouble0 _ _) (EntryDouble0 _ _) Hb0 (Hout0 _ _))
      as (b0l & o1l & Hb0l & Hout0l & Hle1).
    destruct (borrow_at_lw _ _ _ _ _ Hb0l (proj1 (loans_wf_sall _) Hlw)) as [Hlw1 Hel].
    destruct (borrow_at_ig _ _ _ _ _ Hb0l (proj1 (ignored_wf_spos _) Hiw)) as [Hiw1 Hei].
    destruct (borrow_at_nob sym_pair sym_pair_leafy sp_sym (fun l t '(ex_intro _ _ (ex_intro _ _ E)) => match E with end)
                _ _ _ _ _ Hb0l (proj1 (sym_pair_free_snob _) Hsp)) as [Hsp1 Hes].
    assert (Hns1 : ~ has_shr_loan (VBorrow t (seat VP0 b0l DD))).
    { apply noshr_seat; [exact Hns0 | intros l v E; pose proof (borrow_at_content_no_loans _ _ _ _ _ Hb0l) as Hn; rewrite E in Hn; exact (proj2 Hn)]. }
    assert (Hw1 : swf (push_frame (hold (VBorrow t (seat VP0 b0l DD))) o1l)).
    { apply swf_push_hold.
      - exact (proj2 (loans_wf_sall _) Hlw1).
      - exact (proj2 (ignored_wf_spos _) Hiw1).
      - exact (proj2 (abs_locs_wf_spos _) (borrow_at_aw _ _ _ _ _ Hb0l (proj1 (abs_locs_wf_spos _) Haw))).
      - exact (proj2 (sym_pair_free_snob _) Hsp1).
      - apply lw_seat; [apply lw_dead; intros q' b' He; inversion He; subst; eexists; reflexivity | exact Hel].
      - apply (nob_seat ig ig_leafy); [apply (nob_dead ig ig_leafy); intros q' b' He; inversion He; subst; eexists; reflexivity | exact Hei].
      - apply (nob_seat sym_pair sym_pair_leafy); [apply (nob_dead sym_pair sym_pair_leafy); intros q' b' He; inversion He; subst; eexists; reflexivity | exact Hes].
      - exact Hns1. }
    assert (Hout1' : label_outside b1 o1 (VBorrow t (seat VP0 b0 DD))).
    { intros l E Hf Hc; apply vcl_borrow in Hc as (q' & b' & He & Hc); inversion He; subst b'; [| exact Hc].
      destruct b0 as [l0 a | l0 u | k]; simpl in Hc.
      - destruct Hc as [-> | Hc]; [exact (Hf (borrow_at_label_in _ _ _ _ _ Hb0 _ eq_refl)) | exact (Hout1 _ E Hf Hc)].
      - subst l0; exact (Hf (borrow_at_label_in _ _ _ _ _ Hb0 _ eq_refl)).
      - exact Hc. }
    destruct (entry_mono o1l o1 t (seat VP0 b0l DD) (seat VP0 b0 DD) VP1 k1 _ _ _ Hle1 Hw1 Hns1
                (EntryDouble1 _ _) (EntryDouble1 _ _) Hb1' Hout1') as (b1l & o2l & Hb1l & Hout1l & Hle2).
    exists (DoubleBorrow b0l b1l), o2l; split; [| exact Hle2].
    apply (BorrowDouble _ o1l _ _ _ _ _ _ Hb0l).
    apply borrow_at_push_anon_intro; [exact (borrow_at_content_no_loans _ _ _ _ _ Hb0l) | exact Hb1l |].
    intros l E Hf Hc; apply (Hout1l l E Hf), (entry_contains_in _ _ VP0 b0l); [apply EntryDouble0 | exact (content_contains _ _ Hc)].
Qed.

(** * Right-hand sides *)

Lemma rv_mono ol or r v_r o'r :
  le_sharp ol or -> loans_wf ol -> ignored_wf ol -> sym_pair_free ol -> abs_locs_wf ol -> rv_evals or r v_r o'r ->
  exists v_l o'l, rv_evals ol r v_l o'l /\
    le_sharp (push_frame (hold v_l) o'l) (push_frame (hold v_r) o'r).
Proof.
  intros Hle Hlw Hiw Hsp Haw Hev; destruct Hev as [o op v o' Hop | o o' p V t bc Hpt Hap Hb].
  - destruct (op_mono _ _ _ _ _ Hle Hop) as (v_l & o'l & Hop_l & _ & Hle').
    exists v_l, o'l; split; [apply EOp; exact Hop_l | exact Hle'].
  - destruct (borrow_evals_mono _ _ t _ _ _ _ Hle Hlw Hiw Hsp Haw Hb) as (bc_l & o'l & Hb_l & Hle').
    exists (VBorrow t bc_l), o'l; split; [| exact Hle'].
    apply EBorrow; [rewrite <- (place_type_le_sharp _ _ _ Hle); exact Hpt | exact Hap | exact Hb_l].
Qed.

Lemma no_bl_pair a b :
  no_bottoms a /\ no_loans a -> no_bottoms b /\ no_loans b -> no_bottoms (VPair a b) /\ no_loans (VPair a b).
Proof.
  intros [Ha [Hma Hsa]] [Hb [Hmb Hsb]]; split; [apply no_bottoms_clean, clean_pair; apply no_bottoms_clean; assumption |].
  split; [apply no_mut_loans_nob, (nob_pair mut_loan mut_loan_leafy); apply no_mut_loans_nob; assumption |].
  intro H; apply has_shr_loan_pair in H as [H | H]; [exact (Hsa H) | exact (Hsb H)].
Qed.

Lemma no_bl_left a t : no_bottoms a /\ no_loans a -> no_bottoms (VLeft a t) /\ no_loans (VLeft a t).
Proof.
  intros [Ha [Hma Hsa]]; split; [apply no_bottoms_clean, clean_left; apply no_bottoms_clean; assumption |].
  split; [apply no_mut_loans_nob, (nob_left mut_loan mut_loan_leafy); apply no_mut_loans_nob; assumption |].
  intro H; exact (Hsa (has_shr_loan_left _ _ H)).
Qed.

Lemma no_bl_right t a : no_bottoms a /\ no_loans a -> no_bottoms (VRight t a) /\ no_loans (VRight t a).
Proof.
  intros [Ha [Hma Hsa]]; split; [apply no_bottoms_clean, clean_right; apply no_bottoms_clean; assumption |].
  split; [apply no_mut_loans_nob, (nob_right mut_loan mut_loan_leafy); apply no_mut_loans_nob; assumption |].
  intro H; exact (Hsa (has_shr_loan_right _ _ H)).
Qed.

Lemma no_bl_borrow t bc :
  (forall q b, vp_applies q bc b -> (forall k, b <> BDead k) /\ forall l w, b = BMut l w -> no_bottoms w /\ no_loans w) ->
  no_bottoms (VBorrow t bc) /\ no_loans (VBorrow t bc).
Proof.
  intro H; split.
  - apply no_bottoms_clean, clean_borrow.
    + intros (q & k & He); exact (proj1 (H _ _ He) k eq_refl).
    + intros q l v He; apply no_bottoms_clean; exact (proj1 (proj2 (H _ _ He) l v eq_refl)).
  - split.
    + apply no_mut_loans_nob, (nob_borrow mut_loan mut_loan_leafy); intros q b He l v ->.
      apply no_mut_loans_nob; exact (proj1 (proj2 (proj2 (H _ _ He) l v eq_refl))).
    + intro Hs; apply has_shr_loan_borrow in Hs as (q & l & v & He & Hs); exact (proj2 (proj2 (proj2 (H _ _ He) l v eq_refl)) Hs).
Qed.

Lemma op_evals_no_bl o op v o' : op_evals o op v o' -> no_bottoms v /\ no_loans v.
Proof.
  induction 1 as [o o' p v _ Hnb Hnl | o0 o1 o2 op0 op1 v0 v1 _ IH0 _ IH1 | o o' op v t _ IH | o o' op v t _ IH | o].
  - split; assumption.
  - exact (no_bl_pair _ _ IH0 IH1).
  - exact (no_bl_left _ _ IH).
  - exact (no_bl_right _ _ IH).
  - split; [apply no_bottoms_clean, clean_leaf; [exact I | discriminate] |].
    split; [apply no_mut_loans_nob, (nob_leaf mut_loan); [exact I | intros (l & t & E); discriminate E] |].
    intros (dp & l & u & Hd); inversion Hd.
Qed.

Lemma borrow_at_live o p k b o' :
  borrow_at o p k b o' -> (forall k', b <> BDead k') /\ forall l w, b = BMut l w -> no_bottoms w /\ no_loans w.
Proof.
  destruct 1 as [o o' p v l _ Hnb Hnl _ | o o' p pi v l _ _ _ _]; split; try discriminate.
  intros l' w E; injection E as <- <-; split; assumption.
Qed.

Lemma rv_evals_no_bl o r v o' : rv_evals o r v o' -> no_bottoms v /\ no_loans v.
Proof.
  destruct 1 as [o op v o' Hop | o o' p V t bc _ _ Hb]; [exact (op_evals_no_bl _ _ _ _ Hop) |].
  apply no_bl_borrow; destruct Hb as [o o' p q k b Hb | o0 o1 o2 p k0 k1 b0 b1 Hb0 Hb1]; intros q' b' He; inversion He; subst.
  - exact (borrow_at_live _ _ _ _ _ Hb).
  - exact (borrow_at_live _ _ _ _ _ Hb0).
  - apply borrow_at_push_anon_inv in Hb1 as (o2' & _ & Hb1' & _); [exact (borrow_at_live _ _ _ _ _ Hb1') | exact (borrow_at_content_no_loans _ _ _ _ _ Hb0)].
Qed.

(** Thesis Lemma 15. *)
Theorem assign_evals_mono ol or p rv o1r :
  le_sharp ol or -> loans_wf ol -> ignored_wf ol -> sym_pair_free ol -> abs_locs_wf ol -> assign_evals or p rv o1r ->
  exists o1l, assign_evals ol p rv o1l /\ le_sharp o1l o1r.
Proof.
  intros Hle Hlw Hiw Hsp Haw Hasg; inversion Hasg as [o r v o' p' o'' Hrv Hav]; subst.
  destruct (rv_mono _ _ _ _ _ Hle Hlw Hiw Hsp Haw Hrv) as (v_l & o'l & Hrv_l & Hle').
  destruct (rv_evals_no_bl _ _ _ _ Hrv) as [Hnb Hnl].
  destruct (assign_val_mono _ _ _ _ _ _ Hnb Hnl Hle' Hav) as (o1l & Hav_l & Hle1).
  exists o1l; split; [exact (AssignEvals _ _ _ _ _ _ Hrv_l Hav_l) | exact Hle1].
Qed.
