(*! Refinement is kept by assignment (thesis Lemma 15).  [p := rv]
    evaluates [rv] to a value and writes it at [p].  The value in flight
    sits in the [RetVar] slot of a frame pushed on both sides, so each step
    is a rearrangement of frame slots carried by [le_sharp_reloc]: the
    operand fills the leaves of its skeleton by swaps ([op_mono_acc]), the
    write is the exit of a call whose frame is [hold]
    ([exit_refinement]).  A mutable borrow pushes a fresh-label placeholder
    and swaps the borrowed value in (Mint.v); a shared borrow writes its
    result in the slot, one lemma per refinement rule
    (SharedBorrowRefinement.v). *)

From Stdlib Require Import List Permutation Lia Arith.PeanoNat Relations.Relation_Operators.
Require Import Mechanization.syntax.vanilla.Syntax Mechanization.semantics.common.operations.CommonOperations Mechanization.semantics.vanilla.common.operations.VanillaOperations.
Require Import Mechanization.semantics.common.data.Base Mechanization.proofs.common.lib Mechanization.proofs.common.operations.CommonOperations.
Require Import Mechanization.semantics.vanilla.symbolic.data.Values.
Require Import Mechanization.proofs.vanilla.symbolic.operations.ValueOperations.
Require Import Mechanization.semantics.vanilla.combined.data.State Mechanization.semantics.vanilla.combined.PlusSemantics.
Require Import Mechanization.proofs.vanilla.combined.PlusSemantics.
Require Import Mechanization.semantics.vanilla.combined.PlusSemantics.
Require Import Mechanization.proofs.vanilla.combined.Relocation.
Require Import Mechanization.proofs.vanilla.combined.LeVarPred.
Require Import Mechanization.proofs.vanilla.invariants.StateLabels.
Require Import Mechanization.proofs.vanilla.common.operations.VanillaOperations.
Require Import Mechanization.proofs.vanilla.spec.StateWF.
Require Import Mechanization.proofs.vanilla.invariants.VanillaWF.
Require Import Mechanization.proofs.vanilla.simulation.ExitRefinement.
Require Import Mechanization.proofs.vanilla.simulation.Mint.
Require Import Mechanization.proofs.vanilla.simulation.SharedBorrowRefinement.
Import ListNotations.

(** * The callee's entry state

    A frame holding the operand's skeleton is pushed on both sides; each
    moved leaf then trades places with its hole in the skeleton. *)

(** The constructors an operand builds, with a bottom at every moved leaf. *)
Fixpoint skel (op : op)(v : val) : val :=
  match op with
  | OpPair a b => match v with VPair v0 v1 => VPair (skel a v0) (skel b v1) | _ => bot_of (ty_of v) end
  | OpLeft a t => match v with VLeft v0 _ => VLeft (skel a v0) t | _ => bot_of (ty_of v) end
  | OpRight t a => match v with VRight _ v0 => VRight t (skel a v0) | _ => bot_of (ty_of v) end
  | OpUnit => VUnit
  | OpMove _ => bot_of (ty_of v)
  end.

Lemma skel_no_locs (op : op)(v : val) : val_has_no_locs (skel op v).
Proof.
  revert v; induction op as [p | | a IHa b IHb | a IHa t | t a IHa]; intro v; simpl.
  - apply bot_of_no_locs.
  - apply unit_has_no_locs.
  - destruct v; try apply bot_of_no_locs; apply no_locs_pair_of; [apply IHa | apply IHb].
  - destruct v; try apply bot_of_no_locs; apply no_locs_left_of, IHa.
  - destruct v; try apply bot_of_no_locs; apply no_locs_right_of, IHa.
Qed.

Lemma pushed_write F o n x d w :
  state_write (Inframes (S n) x, d) (push_frame F o) w = push_frame F (state_write (Inframes n x, d) o w).
Proof.
  destruct o as [fr an ab]; unfold state_write, state_map, state_set_fun, push_frame; simpl.
  destruct (nth_error fr n); reflexivity.
Qed.

Lemma pushed_applies F o n x d v : fp_applies (Inframes (S n) x, d) (push_frame F o) v <-> fp_applies (Inframes n x, d) o v.
Proof. split; intros [b [Hb Hd]]; exists b; split; assumption. Qed.

Lemma move_swap F o x dp y d h u :
  dp_applies d (frame_get y F) h -> fp_applies (Inframes 0 x, dp) o u -> ty_of u = ty_of h ->
  swap_st 1 x dp 0 y d (push_frame F o)
    (push_frame (frame_set y (val_set d (frame_get y F) u) F) (state_write (Inframes 0 x, dp) o h)).
Proof.
  intros Hh Hu Ht; exists u, h; split; [exact Hu |]; split; [exists (frame_get y F); split; [reflexivity | exact Hh] |].
  split; [exact Ht |]; rewrite pushed_write; destruct F, y; reflexivity.
Qed.

Lemma dp_disjoint_sibling d : dp_disjoint (d ++ [PiProj 0]) (d ++ [PiProj 1]).
Proof. intros [[s E] | [s E]]; rewrite <- app_assoc in E; apply app_inv_head in E; discriminate. Qed.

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

Lemma frame_get_set_same (x : var)(v : val)(f : frame) : frame_get x (frame_set x v f) = v.
Proof. destruct x; reflexivity. Qed.

Lemma le_sharp_push (f : frame)(ol or : state) :
  (forall y, val_has_no_locs (frame_get y f)) -> le_sharp ol or -> le_sharp (push_frame f ol) (push_frame f or).
Proof.
  intros Hf Hle.
  assert (HFs : forall g y, In g [f] -> val_has_no_locs (frame_get y g)) by (intros g y [<- | []]; apply Hf).
  destruct (le_sharp_restack 0 [f] HFs ol or (push_frame f or) Hle (restack_exists 0 [f] or (Nat.le_0_l _))) as (ol' & Hrl & Hle0).
  rewrite (rl_state_det _ _ _ (restack_ok 0 [f] HFs) _ _ _ Hrl (restack_exists 0 [f] ol (Nat.le_0_l _))) in Hle0.
  exact Hle0.
Qed.

Lemma op_mono_acc or op v_r o'r :
  op_evals or op v_r o'r ->
  forall ol Fl Fr y dpa,
    le_sharp (push_frame Fl ol) (push_frame Fr or) -> ~ dp_inside_borrowed_val dpa ->
    dp_applies dpa (frame_get y Fr) (skel op v_r) -> dp_applies dpa (frame_get y Fl) (skel op v_r) ->
    exists v_l o'l, op_evals ol op v_l o'l /\ ty_of v_l = ty_of v_r /\
      le_sharp (push_frame (frame_set y (val_set dpa (frame_get y Fl) v_l) Fl) o'l)
               (push_frame (frame_set y (val_set dpa (frame_get y Fr) v_r) Fr) o'r).
Proof.
  induction 1 as [o o' p v Hrw Hnb Hnl | o0 o1 o2 op0 op1 v0 v1 H0 IH0 H1 IH1 | o o' op v t H IH | o o' op v t H IH | o];
    intros ol Fl Fr y dpa Hle Hin Hr Hl; simpl in Hr, Hl.
  (* EMove *)
  - destruct p as [pc x]; destruct Hrw as ([va dp] & ((bigv & Hget & Hpa) & Hv) & Hup); simpl in *.
    unfold state_get, frames_get in Hget; destruct (frames o) as [| f fr] eqn:EF; [discriminate |]; injection Hget as <-.
    destruct (pa_shift _ _ _ _ MMove _ ltac:(discriminate) Hpa) as [Ea Hpa']; simpl in Ea; subst va.
    pose proof (pa_move_no_indirection _ _ _ _ _ Hpa (conj (fun H => H) (fun H => H))) as [Hob Hou]; simpl in Hob, Hou.
    assert (Hout : ~ dp_inside_borrowed_val dp) by (intros [C | C]; [exact (Hou C) | exact (Hob C)]).
    apply state_updates_write in Hup as [_ ->].
    pose proof (le_preserves_frames_count _ _ Hle) as Hlen; simpl in Hlen; rewrite EF in Hlen.
    destruct (frames ol) as [| fl frl] eqn:EFl; simpl in Hlen; try discriminate.
    destruct (le_down _ _ 1 x dp v Hle Hou Hv) as (vl & Hvl & Rv).
    pose proof (pa_down _ _ 1 x [] _ pc MMove _ Hle ltac:(discriminate) (@in_nil _ PiUnloan)
                  (frame_slot (push_frame Fr o) 1 f x ltac:(simpl; rewrite EF; reflexivity)) (Hpa' (Inframes 1 x) (push_frame Fr o))
                  _ (frame_slot (push_frame Fl ol) 1 fl x ltac:(simpl; rewrite EFl; reflexivity))) as Hpal.
    assert (Hab : fp_disjoint (Inframes 1 x, dp) (Inframes 0 y, dpa)) by (apply fp_disjoint_slot; discriminate).
    destruct (le_sharp_swap 1 x dp 0 y dpa Hab Hou (fun C => Hin (or_introl C)) _ _ _ Hle
                (move_swap _ _ _ _ _ _ _ _ Hr Hv (eq_sym (ty_of_bot_of _)))) as (ols & Hsl & Hles).
    { intros ? ? _ _; split; left; assumption. }
    pose proof Rv as (Ety & _ & _).
    rewrite (swap_st_det _ _ _ _ _ _ _ _ _ Hsl (move_swap _ _ _ _ _ _ _ _ Hl Hvl ltac:(rewrite ty_of_bot_of; exact Ety))) in Hles.
    exists vl, (state_write (Inframes 0 x, dp) ol (bot_of (ty_of vl))); split; [| split; [exact Ety | rewrite Ety; exact Hles]].
    destruct (no_bl_down vl v Rv (conj Hnb Hnl)) as [Hnb' Hnl'].
    apply EMove; [| exact Hnb' | exact Hnl'].
    exists (Inframes 0 x, dp); split; [split |].
    + exists (frame_get x fl); split; [unfold state_get, frames_get; rewrite EFl; reflexivity |].
      exact (proj2 (pa_shift _ _ _ _ MMove _ ltac:(discriminate) Hpal) (Inframes 0 x) ol).
    + exact Hvl.
    + apply state_updates_write; split; [exists vl; split; [exact Hvl | apply ty_of_bot_of] | reflexivity].
  (* EPair *)
  - destruct (IH0 ol Fl Fr y (dpa ++ [PiProj 0]) Hle (not_inside_child _ _ Hin)
                (dp_applies_app _ _ _ _ _ Hr (DPPair0 _ _ _ _ (DPNil _))) (dp_applies_app _ _ _ _ _ Hl (DPPair0 _ _ _ _ (DPNil _))))
      as (v0l & o1l & Hev0 & Ety0 & Hle1).
    destruct (IH1 o1l _ _ y (dpa ++ [PiProj 1]) Hle1 (not_inside_child _ _ Hin)) as (v1l & o2l & Hev1 & Ety1 & Hle2).
    { rewrite frame_get_set_same; unfold val_set; apply val_map_disjoint_applies; [apply dp_disjoint_sibling | exact (dp_applies_app _ _ _ _ _ Hr (DPPair1 _ _ _ _ (DPNil _)))]. }
    { rewrite frame_get_set_same; unfold val_set; apply val_map_disjoint_applies; [apply dp_disjoint_sibling | exact (dp_applies_app _ _ _ _ _ Hl (DPPair1 _ _ _ _ (DPNil _)))]. }
    exists (VPair v0l v1l), o2l; split; [exact (EPair _ _ _ _ _ _ _ Hev0 Hev1) |]; split; [simpl; congruence |].
    rewrite !frame_get_set_same, !frame_set_set_same, (val_set_pair _ _ _ _ _ _ Hr), (val_set_pair _ _ _ _ _ _ Hl) in Hle2.
    exact Hle2.
  (* ESumLeft *)
  - destruct (IH ol Fl Fr y (dpa ++ [PiProj 0]) Hle (not_inside_child _ _ Hin)
                (dp_applies_app _ _ _ _ _ Hr (DPLeft _ _ _ _ (DPNil _))) (dp_applies_app _ _ _ _ _ Hl (DPLeft _ _ _ _ (DPNil _))))
      as (vl & o1l & Hev & Ety & Hle1).
    exists (VLeft vl t), o1l; split; [exact (ESumLeft _ _ _ _ _ Hev) |]; split; [simpl; congruence |].
    rewrite (val_set_left _ _ _ _ _ Hr), (val_set_left _ _ _ _ _ Hl) in Hle1; exact Hle1.
  (* ESumRight *)
  - destruct (IH ol Fl Fr y (dpa ++ [PiProj 1]) Hle (not_inside_child _ _ Hin)
                (dp_applies_app _ _ _ _ _ Hr (DPRight _ _ _ _ (DPNil _))) (dp_applies_app _ _ _ _ _ Hl (DPRight _ _ _ _ (DPNil _))))
      as (vl & o1l & Hev & Ety & Hle1).
    exists (VRight t vl), o1l; split; [exact (ESumRight _ _ _ _ _ Hev) |]; split; [simpl; congruence |].
    rewrite (val_set_right _ _ _ _ _ Hr), (val_set_right _ _ _ _ _ Hl) in Hle1; exact Hle1.
  (* EUnit *)
  - exists VUnit, ol; split; [apply EUnit |]; split; [reflexivity |].
    rewrite (val_set_self _ _ _ Hl), (val_set_self _ _ _ Hr); destruct Fl, Fr, y; exact Hle.
Qed.

Lemma skel_frame_no_locs op v t t' y : val_has_no_locs (frame_get y {| locv := bot_of t; inv := skel op v; retv := bot_of t' |}).
Proof. destruct y; simpl; [apply bot_of_no_locs | apply skel_no_locs | apply bot_of_no_locs]. Qed.

(** The callee's entry states: the left argument refines the right one. *)
Lemma op_mono_call (ol or : state)(op : op)(v_r : val)(o'r : state)(tret tloc : ty) :
  le_sharp ol or -> op_evals or op v_r o'r ->
  exists v_l o'l,
    op_evals ol op v_l o'l /\
    ty_of v_l = ty_of v_r /\
    le_sharp (push_frame {| locv := bot_of tloc; inv := v_l; retv := bot_of tret |} o'l)
             (push_frame {| locv := bot_of tloc; inv := v_r; retv := bot_of tret |} o'r).
Proof.
  intros Hle Hev.
  pose proof (le_sharp_push _ _ _ (skel_frame_no_locs op v_r tloc tret) Hle) as Hle0.
  destruct (op_mono_acc _ _ _ _ Hev ol _ _ InVar [] Hle0 (fun H => match H with or_introl C => C | or_intror C => C end)
              (DPNil _) (DPNil _)) as (v_l & o'l & Hev_l & Ety & Hle').
  exists v_l, o'l; split; [exact Hev_l |]; split; [exact Ety | exact Hle'].
Qed.

(** * The value in flight *)

Lemma op_mono (ol or : state)(op : op)(v_r : val)(o'r : state) :
  le_sharp ol or -> op_evals or op v_r o'r ->
  exists v_l o'l,
    op_evals ol op v_l o'l /\
    le_sharp (push_frame (hold v_l) o'l) (push_frame (hold v_r) o'r).
Proof.
  intros Hle Hev.
  assert (Hf : forall y, val_has_no_locs (frame_get y (hold (skel op v_r))))
    by (intros []; simpl; [apply bot_has_no_locs | apply bot_has_no_locs | apply skel_no_locs]).
  destruct (op_mono_acc _ _ _ _ Hev ol _ _ RetVar [] (le_sharp_push _ _ _ Hf Hle) (fun H => match H with or_introl C => C | or_intror C => C end)
              (DPNil _) (DPNil _)) as (v_l & o'l & Hev_l & _ & Hle').
  exists v_l, o'l; split; [exact Hev_l | exact Hle'].
Qed.

(** ** Writing it at the target: the exit of a call whose frame is
    [hold], and the two bottoms it leaves in the anons go. *)

Lemma le_anon_bot_intro (t : ty)(o : state) : le_sharp o (push_anon (bot_of t) o).
Proof. apply rt_step; apply LeAnonValue. Qed.

Lemma le_anon_bot_elim_at (t : ty)(F : list frame)(A1 A2 : list val)(B : list region_abs) :
  le_sharp {| frames := F; anons := A1 ++ bot_of t :: A2; abs := B |} {| frames := F; anons := A1 ++ A2; abs := B |}.
Proof.
  apply (le_to_abs_at (bot_of t) A1 A2 []); [reflexivity | apply SymbolicSemantics.ToAbsEmpty, bot_of_no_locs | reflexivity].
Qed.

Lemma le_anon_bot_intro_at (t : ty)(F : list frame)(A1 A2 : list val)(B : list region_abs) :
  le_sharp {| frames := F; anons := A1 ++ A2; abs := B |} {| frames := F; anons := A1 ++ bot_of t :: A2; abs := B |}.
Proof.
  eapply rt_trans; [apply (le_anon_bot_intro t {| frames := F; anons := A1 ++ A2; abs := B |}) |].
  apply rt_step; apply LePermAnons; apply Permutation_middle.
Qed.

(** Two anonymous bottoms behind the first anon, on both sides, can be dropped. *)
Lemma le_strip_bots1 (t1 t2 t1' t2' : ty)(F F' : list frame)(u u' : val)(A A' : list val)(B B' : list region_abs) :
  le_sharp {| frames := F; anons := u :: bot_of t1 :: bot_of t2 :: A; abs := B |}
           {| frames := F'; anons := u' :: bot_of t1' :: bot_of t2' :: A'; abs := B' |} ->
  le_sharp {| frames := F; anons := u :: A; abs := B |} {| frames := F'; anons := u' :: A'; abs := B' |}.
Proof.
  intro H.
  eapply rt_trans; [| eapply rt_trans; [exact H |]].
  1:{ eapply rt_trans; [apply (le_anon_bot_intro_at t2 F [u] A B) |].
      apply (le_anon_bot_intro_at t1 F [u] (bot_of t2 :: A) B). }
  eapply rt_trans; [apply (le_anon_bot_elim_at t1' F' [u'] (bot_of t2' :: A') B') |].
  apply (le_anon_bot_elim_at t2' F' [u'] A' B').
Qed.

Lemma assign_val_mono (ol or : state)(v_l v_r : val)(p : place)(o1r : state) :
  no_bottoms v_r -> no_loans v_r ->
  le_sharp (push_frame (hold v_l) ol) (push_frame (hold v_r) or) ->
  assign_val_evals or p v_r o1r ->
  exists o1l, assign_val_evals ol p v_l o1l /\ le_sharp o1l o1r.
Proof.
  intros Hnb Hnl Hle Hass.
  destruct (assign_val_inv _ _ _ _ Hass) as (fx & fr & dp & vp & EF & Hpa & Hd & Hol & Ety & ->).
  assert (Hready : exit_ready p (push_frame (hold v_r) or) (hold v_r) fx fr dp vp).
  { split; [simpl; rewrite EF; reflexivity |]; simpl.
    split; [discriminate |].
    split; [discriminate |]; split; [exact Hnb |]; split; [exact Hnl |].
    split; [exact (proj2 (pa_shift _ _ _ _ MMut _ ltac:(discriminate) Hpa) (Inframes 0 (snd p)) _) |].
    split; [exact Hd |]; split; [exact Hol | exact Ety]. }
  destruct (exit_refinement _ _ _ _ Hle (exit_intro _ _ _ _ _ _ _ Hready)) as (ol' & Hex & Hle').
  destruct (exit_inv _ _ _ Hex) as (f & fxl & frl & dpl & vpl & (EFl & _ & _ & _ & _ & Hpal & Hdl & Holl & Etyl) & ->).
  simpl in EFl; injection EFl as <- EFl.
  exists (push_anon vpl {| frames := frame_set (snd p) (val_set dpl (frame_get (snd p) fxl) v_l) fxl :: frl; anons := anons ol; abs := abs ol |}).
  split.
  - destruct p as [pc x]; apply (assign_val_intro _ _ _ _ _ _ _ _ EFl); [| exact Hdl | exact Holl | exact Etyl].
    exact (proj2 (pa_shift _ _ _ _ MMut _ ltac:(discriminate) Hpal) (Inframes 0 x) ol).
  - unfold exit_state, push_anon in Hle' |- *; simpl in Hle'.
    exact (le_strip_bots1 TUnit TUnit TUnit TUnit _ _ _ _ _ _ _ _ Hle').
Qed.

(** * Borrows *)

(** ** Mutable borrows

    A frame holding a mutable borrow of a fresh label over its own loan is
    pushed (Mint.v), then the borrowed value and the loan trade places. *)

Lemma write_ret_bor o l0 a w :
  state_write (Inframes 0 RetVar, [PiUnbor]) (push_frame (hold (VMutBor l0 a)) o) w = push_frame (hold (VMutBor l0 w)) o.
Proof. destruct o; reflexivity. Qed.

Lemma mut_borrow_mono ol or p v_r lr o'r :
  le_sharp ol or -> read_write or p MMut v_r (VMutLoan lr (ty_of v_r)) o'r ->
  no_bottoms v_r -> no_loans v_r -> ~ state_contains_loc lr or ->
  exists l v_l o'l,
    read_write ol p MMut v_l (VMutLoan l (ty_of v_l)) o'l /\
    no_bottoms v_l /\ no_loans v_l /\ ~ state_contains_loc l ol /\
    le_sharp (push_frame (hold (VMutBor l v_l)) o'l)
             (push_frame (hold (VMutBor lr v_r)) o'r).
Proof.
  intros Hle Hrw Hnb Hnl Hfr; destruct p as [pc x].
  destruct Hrw as ([va dp] & ((bigv & Hget & Hpa) & Hv) & Hup); simpl in *.
  destruct (pa_shift _ _ _ _ MMut _ ltac:(discriminate) Hpa) as [Ea Hpa']; simpl in Ea; subst va.
  pose proof (pa_no_unloan _ _ _ _ _ _ Hpa ltac:(discriminate) (@in_nil _ PiUnloan)) as Hu2; simpl in Hu2.
  apply state_updates_write in Hup as [_ ->].
  set (T := ty_of v_r).
  (* the frame holds [VMutBor lr (VMutLoan lr T)] on the right, a fresh label's on the left *)
  destruct (le_sharp_mint T _ _ _ _ Hle Hfr eq_refl) as (l & ol1 & Hfl & -> & Hle1).
  (* the borrowed value and the loan trade places *)
  set (Fr := hold (VMutBor lr (VMutLoan lr T))) in Hle1.
  set (Fl := hold (VMutBor l (VMutLoan l T))) in Hle1.
  assert (Hab : fp_disjoint (Inframes 1 x, dp) (Inframes 0 RetVar, [PiUnbor])) by (apply fp_disjoint_slot; discriminate).
  assert (Hu3 : ~ In PiUnloan [PiUnbor]) by (intros [E | []]; discriminate E).
  assert (Hvr : fp_applies (Inframes 1 x, dp) (push_frame Fr or) v_r) by (apply pushed_applies; exact Hv).
  assert (Hlr : forall l0 o, fp_applies (Inframes 0 RetVar, [PiUnbor]) (push_frame (hold (VMutBor l0 (VMutLoan l0 T))) o) (VMutLoan l0 T))
    by (intros l0 o; exists (VMutBor l0 (VMutLoan l0 T)); split; [reflexivity | apply DPUnbor; constructor]).
  assert (Hswr : swap_st 1 x dp 0 RetVar [PiUnbor] (push_frame Fr or)
                   (state_write (Inframes 0 RetVar, [PiUnbor]) (state_write (Inframes 1 x, dp) (push_frame Fr or) (VMutLoan lr T)) v_r))
    by (exists v_r, (VMutLoan lr T); split; [exact Hvr |]; split; [exact (Hlr lr or) |]; split; reflexivity).
  destruct (le_sharp_swap 1 x dp 0 RetVar [PiUnbor] Hab Hu2 Hu3 _ _ _ Hle1 Hswr) as (ol2 & Hsl & Hle2).
  { intros va vb Ha _; split; [right; right | right; left; right; left; reflexivity].
    rewrite (fp_applies_det _ _ _ _ Ha Hvr); split; assumption. }
  destruct Hsl as (va_l & vb_l & Ha_l & Hb_l & Ety & ->).
  pose proof (fp_applies_det _ _ _ _ Hb_l (Hlr l ol)) as Evb; subst vb_l.
  unfold Fr, Fl in Hle2; rewrite !pushed_write, !write_ret_bor in Hle2.
  apply pushed_applies in Ha_l.
  (* the left borrow *)
  pose proof (le_preserves_frames_count _ _ Hle) as Hlen.
  unfold state_get, frames_get in Hget; destruct (frames or) as [| f fr] eqn:EF; [discriminate |]; injection Hget as <-.
  destruct (frames ol) as [| fl frl] eqn:EFl; simpl in Hlen; try discriminate.
  pose proof (pa_down _ _ 0 x [] _ pc MMut _ Hle ltac:(discriminate) (@in_nil _ PiUnloan)
                (frame_slot or 0 f x ltac:(rewrite EF; reflexivity)) (Hpa' (Inframes 0 x) or) _
                (frame_slot ol 0 fl x ltac:(rewrite EFl; reflexivity))) as Hpal.
  destruct (le_down _ _ _ _ _ _ Hle Hu2 Hv) as (vl & Hvl & Rv).
  rewrite (fp_applies_det _ _ _ _ Hvl Ha_l) in Rv.
  destruct (no_bl_down _ _ Rv (conj Hnb Hnl)) as [Hnb' Hnl'].
  exists l, va_l, (state_write (Inframes 0 x, dp) ol (VMutLoan l T)).
  split; [| split; [exact Hnb' | split; [exact Hnl' | split; [exact Hfl | exact Hle2]]]].
  exists (Inframes 0 x, dp); split; [split; [exists (frame_get x fl); split; [unfold state_get, frames_get; rewrite EFl; reflexivity | exact Hpal] | exact Ha_l] |].
  simpl in Ety; apply state_updates_write; split; [exists va_l; split; [exact Ha_l | reflexivity] | rewrite Ety; reflexivity].
Qed.

(** ** Shared borrows

    A frame of bottoms is pushed on both sides and the borrow writes its
    result in the [RetVar] slot (SharedBorrowRefinement.v). *)

Lemma write_hold o v w : state_write hp (push_frame (hold v) o) w = push_frame (hold w) o.
Proof. destruct o; reflexivity. Qed.

Lemma ret_bots : frame_bots (hold (VBot TUnit)).
Proof. intros []; exists TUnit; reflexivity. Qed.

Lemma shr_borrow_mono ol or p pi v_r l_r o'r :
  le_sharp ol or -> loans_wf ol -> ignored_wf ol -> sym_pair_free ol -> abs_locs_wf ol ->
  read_at or p MImm pi v_r -> no_bottoms v_r -> no_mut_loans v_r -> shr_borrow_at pi v_r or l_r o'r ->
  exists pi' v_l l_l o'l,
    read_at ol p MImm pi' v_l /\ no_bottoms v_l /\ no_mut_loans v_l /\ shr_borrow_at pi' v_l ol l_l o'l /\
    le_sharp (push_frame (hold (VShrBor l_l (ty_of v_l))) o'l)
             (push_frame (hold (VShrBor l_r (ty_of v_r))) o'r).
Proof.
  intros Hle Hlw Hiw Hsf Hal Hr Hnb Hnm Hs; destruct pi as [va d].
  set (F := hold (VBot TUnit)).
  assert (Hle0 : le_sharp (push_frame F ol) (push_frame F or)) by (apply le_sharp_push; [intros []; exact (bot_of_no_locs TUnit) | exact Hle]).
  assert (Hseat : shr_seat p (push_frame F or) l_r (push_frame (hold (VShrBor l_r (ty_of v_r))) o'r)).
  { exists (fshift va, d), v_r, (push_frame F o'r).
    split; [exact (read_read1 _ _ _ _ _ _ Hr) |]; split; [exact Hnb |]; split; [exact Hnm |].
    split; [apply shr_borrow_push; [intros _ [] C; exact (bot_of_no_locs TUnit _ C) | exact Hs] | symmetry; apply write_hold]. }
  destruct (le_sharp_shr_case _ _ Hle0 (swf_push _ _ ret_bots Hlw Hiw Hal Hsf) _ _ _ Hseat) as (l' & A' & Hsa & HleA).
  destruct Hsa as (pi' & v' & om & Hr1 & Hnb' & Hnm' & Hsb & ->).
  destruct (read1_read _ _ _ _ _ ret_bots Hr1) as (va' & d' & -> & Hr').
  destruct (shr_borrow_pop _ _ _ _ _ _ _ Hsb) as (o'' & -> & Hsb').
  exists (va', d'), v', l', o''; split; [exact Hr' |]; split; [exact Hnb' |]; split; [exact Hnm' |]; split; [exact Hsb' |].
  unfold F in HleA; rewrite write_hold in HleA; exact HleA.
Qed.

(** * Right-hand sides *)

Lemma rv_mono (ol or : state)(rv : rv)(v_r : val)(o'r : state) :
  le_sharp ol or -> loans_wf ol -> ignored_wf ol -> sym_pair_free ol -> abs_locs_wf ol -> rv_evals or rv v_r o'r ->
  exists v_l o'l,
    rv_evals ol rv v_l o'l /\
    le_sharp (push_frame (hold v_l) o'l) (push_frame (hold v_r) o'r).
Proof.
  intros le Hlw Hiw Hsf Hal Hev; inversion Hev; subst.
  1:{ destruct (op_mono _ _ _ _ _ le H) as [v_l [o'l [Hev_l le']]].
      exists v_l, o'l; split; [apply EOp; exact Hev_l | exact le']. }
  (* EMutBorrow *)
  1:{ destruct (mut_borrow_mono _ _ _ _ _ _ le H H0 H1 H2)
        as [l' [v_l [o'l [Hrw_l [Hnb_l [Hnl_l [Hfr_l le']]]]]]].
      exists (VMutBor l' v_l), o'l; split;
        [exact (EMutBorrow _ _ _ _ _ Hrw_l Hnb_l Hnl_l Hfr_l) | exact le']. }
  (* EShrBorrow *)
  destruct (shr_borrow_mono _ _ _ _ _ _ _ le Hlw Hiw Hsf Hal H H0 H1 H2)
    as [pi' [v_l [l_l [o'l [Hr_l [Hnb_l [Hnml_l [Hsb_l le']]]]]]]].
  exists (VShrBor l_l (ty_of v_l)), o'l; split;
    [exact (EShrBorrow _ _ _ _ _ _ Hr_l Hnb_l Hnml_l Hsb_l) | exact le'].
Qed.

(** Thesis Lemma 15. *)
Theorem assign_evals_mono (ol or : state)(p : place)(rv : rv)(o1r : state) :
  le_sharp ol or -> loans_wf ol -> ignored_wf ol -> sym_pair_free ol -> abs_locs_wf ol -> assign_evals or p rv o1r ->
  exists o1l, assign_evals ol p rv o1l /\ le_sharp o1l o1r.
Proof.
  intros le Hlw Hiw Hsf Hal Hasg; inversion Hasg; subst.
  destruct (rv_mono _ _ _ _ _ le Hlw Hiw Hsf Hal H) as [v_l [o'l [Hev_l le']]].
  destruct (rv_val_wf _ _ _ _ H) as [Hnbv Hnlv].
  destruct (assign_val_mono _ _ _ _ _ _ Hnbv Hnlv le' H0) as [o1l [Hasg_l le1]].
  exists o1l; split; [exact (AssignEvals _ _ _ _ _ _ Hev_l Hasg_l) | exact le1].
Qed.

