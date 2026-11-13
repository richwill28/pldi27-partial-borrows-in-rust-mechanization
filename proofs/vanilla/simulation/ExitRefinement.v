(*! The exit of a call under refinement: a state that refines a returning
    one exits too, and its exit refines the other's.  The exit trades the
    returned value with the caller's place, then pops the callee's frame;
    [le_sharp_swap] and [le_sharp_restack] carry the refinement across
    both. *)

From Stdlib Require Import List Permutation Lia Relations.Relation_Operators Relations.Operators_Properties.
Require Import Mechanization.syntax.vanilla.Syntax Mechanization.semantics.common.operations.CommonOperations Mechanization.semantics.vanilla.common.operations.VanillaOperations.
Require Import Mechanization.semantics.vanilla.symbolic.data.Values.
Require Import Mechanization.semantics.vanilla.combined.data.State Mechanization.semantics.vanilla.combined.PlusSemantics.
Require Import Mechanization.semantics.vanilla.combined.PlusSemantics.
Require Import Mechanization.semantics.common.data.Base Mechanization.proofs.common.lib Mechanization.proofs.common.operations.CommonOperations.
Require Import Mechanization.proofs.vanilla.common.operations.VanillaOperations.
Require Import Mechanization.proofs.vanilla.symbolic.operations.ValueOperations.
Require Import Mechanization.proofs.vanilla.combined.PlusSemantics.
Require Import Mechanization.proofs.vanilla.combined.LeVarPred.
Require Import Mechanization.proofs.vanilla.combined.Relocation.
Require Import Mechanization.proofs.vanilla.invariants.VanillaWF.
Import ListNotations.

(** * Writes through a place resolved in mutable mode *)

Lemma write_top o f fr x d w :
  frames o = f :: fr ->
  state_write (Inframes 0 x, d) o w =
  {| frames := frame_set x (val_set d (frame_get x f) w) f :: fr; anons := anons o; abs := abs o |}.
Proof. destruct o as [F an ab]; simpl; intros ->; reflexivity. Qed.

Lemma assign_val_inv o p w o' :
  assign_val_evals o p w o' ->
  exists f fr dp vp, frames o = f :: fr /\
    place_address_aux o (Inframes 0 (snd p), []) (frame_get (snd p) f) (fst p) MMut (Inframes 0 (snd p), dp) /\
    dp_applies dp (frame_get (snd p) f) vp /\ ~ has_outer_loan vp /\ ty_of w = ty_of vp /\
    o' = push_anon vp {| frames := frame_set (snd p) (val_set dp (frame_get (snd p) f) w) f :: fr;
                          anons := anons o; abs := abs o |}.
Proof.
  destruct 1 as [o w p vp o'' o''' (pi & ((bigv & Hget & Hpa) & Hvp) & Hup) Hnl ->].
  unfold state_get, frames_get in Hget; destruct (frames o) as [| f fr] eqn:EF; [discriminate |]; injection Hget as <-.
  destruct pi as [va dp]; destruct (pa_shift _ _ _ _ MMut _ ltac:(discriminate) Hpa) as [Ea _]; simpl in Ea; subst va.
  apply state_updates_write in Hup as [[u [Hu Ht]] ->]; rewrite (fp_applies_det _ _ _ _ Hu Hvp) in Ht.
  destruct Hvp as [b [Hg Hd]]; simpl in Hg; rewrite EF in Hg; injection Hg as <-.
  exists f, fr, dp, vp; repeat split; try assumption.
  rewrite (write_top _ _ _ _ _ _ EF); reflexivity.
Qed.

Lemma assign_val_intro o pc x w f fr dp vp :
  frames o = f :: fr ->
  place_address_aux o (Inframes 0 x, []) (frame_get x f) pc MMut (Inframes 0 x, dp) ->
  dp_applies dp (frame_get x f) vp -> ~ has_outer_loan vp -> ty_of w = ty_of vp ->
  assign_val_evals o (pc, x) w
    (push_anon vp {| frames := frame_set x (val_set dp (frame_get x f) w) f :: fr; anons := anons o; abs := abs o |}).
Proof.
  intros EF Hpa Hd Hol Ht; eapply AssignValEvals; [| exact Hol | reflexivity].
  assert (Hv : fp_applies (Inframes 0 x, dp) o vp) by (exists (frame_get x f); simpl; rewrite EF; split; [reflexivity | exact Hd]).
  exists (Inframes 0 x, dp); split; [split; [exists (frame_get x f); split; [unfold state_get, frames_get; rewrite EF; reflexivity | exact Hpa] | exact Hv] |].
  apply state_updates_write; split; [exists vp; split; [exact Hv | exact Ht] | exact (eq_sym (write_top _ _ _ _ _ _ EF))].
Qed.

(** * The exit as a swap and a pop *)

Definition exit_ready (p : place) (o : state) (f fx : frame) (fr : list frame) (dp : direct_path) (vp : val) : Prop :=
  frames o = f :: fx :: fr /\
  ~ has_outer_loan (locv f) /\ ~ has_outer_loan (inv f) /\
  no_bottoms (retv f) /\ no_loans (retv f) /\
  place_address_aux o (Inframes 0 (snd p), []) (frame_get (snd p) fx) (fst p) MMut (Inframes 0 (snd p), dp) /\
  dp_applies dp (frame_get (snd p) fx) vp /\ ~ has_outer_loan vp /\ ty_of (retv f) = ty_of vp.

Definition exit_state (o : state) (f fx : frame) (fr : list frame) (x : var) (dp : direct_path) (vp : val) : state :=
  {| frames := frame_set x (val_set dp (frame_get x fx) (retv f)) fx :: fr;
     anons := vp :: inv f :: locv f :: anons o; abs := abs o |}.

Lemma exit_inv p o o'' :
  exit_fn p (Finished RRet o) (Finished RUnit o'') ->
  exists f fx fr dp vp, exit_ready p o f fx fr dp vp /\ o'' = exit_state o f fx fr (snd p) dp vp.
Proof.
  intro H; inversion H as [| | ? v o_end o1 o2 Hpop Hav]; subst.
  inversion Hpop as [o0 fr0 v' vi vl Hfr Hli Hii Hnb Hnl]; subst.
  destruct (assign_val_inv _ _ _ _ Hav) as (fx & fr & dp & vp & EF & Hpa & Hd & Hol & Ety & ->); simpl in *; subst fr0.
  exists {| locv := vl; inv := vi; retv := v |}, fx, fr, dp, vp; split; [| reflexivity].
  repeat split; simpl; try assumption; try exact (proj1 Hnl); try exact (proj2 Hnl).
  exact (proj2 (pa_shift _ _ _ _ MMut _ ltac:(discriminate) Hpa) (Inframes 0 (snd p)) o).
Qed.

Lemma exit_intro p o f fx fr dp vp :
  exit_ready p o f fx fr dp vp ->
  exit_fn p (Finished RRet o) (Finished RUnit (exit_state o f fx fr (snd p) dp vp)).
Proof.
  intros (EF & Hl & Hi & Hnb & Hnl & Hpa & Hd & Hol & Ety).
  destruct p as [pc x]; simpl in *.
  eapply ExitRet; [exact (PopFrame o (fx :: fr) (retv f) (inv f) (locv f) ltac:(rewrite EF; destruct f; reflexivity) Hl Hi Hnb Hnl) |].
  exact (assign_val_intro {| frames := fx :: fr; anons := inv f :: locv f :: anons o; abs := abs o |} pc x (retv f) fx fr dp vp eq_refl
           (proj2 (pa_shift _ _ _ _ MMut _ ltac:(discriminate) Hpa) (Inframes 0 x) _) Hd Hol Ety).
Qed.

Definition exit_swapped (o : state) (f fx : frame) (fr : list frame) (x : var) (dp : direct_path) (vp : val) : state :=
  {| frames := frame_set RetVar vp f :: frame_set x (val_set dp (frame_get x fx) (retv f)) fx :: fr;
     anons := anons o; abs := abs o |}.

Lemma exit_swap o f fx fr x dp vp :
  frames o = f :: fx :: fr -> dp_applies dp (frame_get x fx) vp -> ty_of (retv f) = ty_of vp ->
  swap_st 0 RetVar [] 1 x dp o (exit_swapped o f fx fr x dp vp).
Proof.
  intros EF Hd Ht; destruct o as [F an ab]; simpl in EF; subst F.
  exists (retv f), vp; split; [exists (retv f); split; [reflexivity | constructor] |].
  split; [exists (frame_get x fx); split; [reflexivity | exact Hd] |]; split; [exact Ht | reflexivity].
Qed.

Lemma exit_pop o f fx fr x dp vp :
  rl_state (restack 1 []) (exit_swapped o f fx fr x dp vp) (exit_state o f fx fr x dp vp).
Proof. exists [vp; inv f; locv f]; simpl; destruct f; repeat split; simpl; lia || reflexivity. Qed.

Lemma restack_pop_ok : reloc_ok (restack 1 []) [] (fun _ => True).
Proof. apply restack_ok; intros f x []. Qed.

Lemma frame_slot o n f y : nth_error (frames o) n = Some f -> fp_applies (Inframes n y, []) o (frame_get y f).
Proof. intro E; exists (frame_get y f); simpl; rewrite E; split; [reflexivity | constructor]. Qed.

Theorem exit_refinement p ol or or' :
  le_sharp ol or ->
  exit_fn p (Finished RRet or) (Finished RUnit or') ->
  exists ol', exit_fn p (Finished RRet ol) (Finished RUnit ol') /\ le_sharp ol' or'.
Proof.
  intros Hle Hex; destruct p as [pc x].
  destruct (exit_inv _ _ _ Hex) as (f & fx & fr & dp & vp & Hr & ->).
  destruct Hr as (EF & Hl & Hi & Hnb & Hnl & Hpa & Hd & Hol & Ety); simpl in *.
  pose proof (le_preserves_frames_count _ _ Hle) as Hlen; rewrite EF in Hlen.
  destruct (frames ol) as [| fl [| fxl frl]] eqn:EFl; simpl in Hlen; try discriminate.
  assert (Hslot : forall n g gl y, nth_error (frames or) n = Some g -> nth_error (frames ol) n = Some gl ->
                    vrel (frame_get y gl) (frame_get y g)).
  { intros n g gl y Eg Egl; destruct (le_down _ _ _ _ _ _ Hle (@in_nil _ PiUnloan) (frame_slot _ _ _ y Eg)) as (w & Hw & R).
    rewrite (fp_applies_det _ _ _ _ Hw (frame_slot _ _ _ y Egl)) in R; exact R. }
  pose proof (Hslot 0 f fl LocVar ltac:(rewrite EF; reflexivity) ltac:(rewrite EFl; reflexivity)) as (Elt' & Hl' & _).
  pose proof (Hslot 0 f fl InVar ltac:(rewrite EF; reflexivity) ltac:(rewrite EFl; reflexivity)) as (Eit' & Hi' & _).
  pose proof (Hslot 0 f fl RetVar ltac:(rewrite EF; reflexivity) ltac:(rewrite EFl; reflexivity)) as Rret.
  simpl in *.
  destruct (pa_shift _ _ _ _ MMut _ ltac:(discriminate) Hpa) as [_ Hpa'].
  pose proof (pa_no_unloan _ _ _ _ _ _ Hpa ltac:(discriminate) (@in_nil _ PiUnloan)) as Hu2; simpl in Hu2.
  pose proof (pa_down _ _ 1 x [] _ pc MMut _ Hle ltac:(discriminate) (@in_nil _ PiUnloan) (frame_slot or 1 fx x ltac:(rewrite EF; reflexivity))
                (Hpa' (Inframes 1 x) or) _ (frame_slot ol 1 fxl x ltac:(rewrite EFl; reflexivity))) as Hpal.
  assert (Hvp : fp_applies (Inframes 1 x, dp) or vp) by (exists (frame_get x fx); simpl; rewrite EF; split; [reflexivity | exact Hd]).
  destruct (le_down _ _ _ _ _ _ Hle Hu2 Hvp) as (vpl & Hvpl & (Etyp & Holp & _)).
  assert (Hdl : dp_applies dp (frame_get x fxl) vpl) by (destruct Hvpl as [b [Hg Hb]]; simpl in Hg; rewrite EFl in Hg; injection Hg as <-; exact Hb).
  assert (Hready : exit_ready (pc, x) ol fl fxl frl dp vpl).
  { destruct (no_bl_down _ _ Rret (conj Hnb Hnl)) as [Hnb' Hnl'].
    repeat split; simpl; try assumption; try congruence.
    - intro C; exact (Hl (Hl' C)).
    - intro C; exact (Hi (Hi' C)).
    - exact (proj1 Hnl').
    - exact (proj2 Hnl').
    - exact (proj2 (pa_shift _ _ _ _ MMut _ ltac:(discriminate) Hpal) (Inframes 0 x) ol).
    - intro C; exact (Hol (Holp C)).
    - destruct Rret as [E _]; congruence. }
  assert (Hab : fp_disjoint (Inframes 0 RetVar, []) (Inframes 1 x, dp)) by (apply fp_disjoint_slot; discriminate).
  destruct (le_sharp_swap 0 RetVar [] 1 x dp Hab (@in_nil _ PiUnloan) Hu2 _ _ _ Hle (exit_swap _ _ _ _ _ _ _ EF Hd Ety))
    as (ols & Hsl & Hles).
  { intros va vb Ha Hb; split; [right; right; rewrite (fp_applies_det _ _ _ _ Ha (frame_slot (fstate (frames or)) 0 f RetVar ltac:(simpl; rewrite EF; reflexivity))); split; assumption | left; intros [[] | []]]. }
  assert (Etyl : ty_of (retv fl) = ty_of vpl) by (destruct Rret as [E _]; congruence).
  rewrite (swap_st_det _ _ _ _ _ _ _ _ _ Hsl (exit_swap _ _ _ _ _ _ _ EFl Hdl Etyl)) in Hles.
  destruct (le_sharp_restack 1 [] (fun f x H => match H with end) _ _ _ Hles (exit_pop _ _ _ _ _ _ _)) as (ol' & Hrl & Hle').
  rewrite (rl_state_det _ _ _ restack_pop_ok _ _ _ Hrl (exit_pop _ _ _ _ _ _ _)) in Hle'.
  exists (exit_state ol fl fxl frl x dp vpl); split; [| exact Hle'].
  exact (exit_intro _ _ _ _ _ _ _ Hready).
Qed.

(** * The exit check *)

(** A returning state that refines the callee's frame with [vout] on top of
    [R] exits, and refines writing [vout] in [R]. *)
Lemma exit_check_refinement p localty inty vout ol R or' :
  no_bottoms vout /\ no_loans vout ->
  le_sharp ol {| frames := {| locv := bot_of localty; inv := bot_of inty; retv := vout |} :: frames R;
                 anons := anons R; abs := abs R |} ->
  assign_val_evals R p vout or' ->
  exists ol', exit_fn p (Finished RRet ol) (Finished RUnit ol') /\ le_sharp ol' or'.
Proof.
  intros [Hnb Hnl] Hle Hass.
  destruct (assign_val_inv _ _ _ _ Hass) as (fx & fr & dp & vp & EF & Hpa & Hd & Hol & Ety & ->).
  set (f0 := {| locv := bot_of localty; inv := bot_of inty; retv := vout |}).
  set (R' := {| frames := f0 :: frames R; anons := anons R; abs := abs R |}).
  assert (Hready : exit_ready p R' f0 fx fr dp vp).
  { split; [unfold R'; simpl; rewrite EF; reflexivity |]; simpl.
    split; [apply bot_of_no_outer_loan |].
    split; [apply bot_of_no_outer_loan |]; split; [exact Hnb |]; split; [exact Hnl |].
    split; [exact (proj2 (pa_shift _ _ _ _ MMut _ ltac:(discriminate) Hpa) (Inframes 0 (snd p)) R') |].
    split; [exact Hd |]; split; [exact Hol | exact Ety]. }
  destruct (exit_refinement _ _ _ _ Hle (exit_intro _ _ _ _ _ _ _ Hready)) as [ol' [Hexit_l Hle']].
  exists ol'; split; [exact Hexit_l |].
  eapply rt_trans; [exact Hle' |]; unfold exit_state, push_anon; simpl.
  eapply rt_trans; [apply rt_step, LePermAnons, perm_swap |].
  eapply rt_trans; [apply rt_step, (LeToAbs _ _ _ _ []), SymbolicSemantics.ToAbsEmpty, bot_of_no_locs |]; simpl.
  eapply rt_trans; [apply rt_step, LePermAnons, perm_swap |].
  eapply rt_trans; [apply rt_step, (LeToAbs _ _ _ _ []), SymbolicSemantics.ToAbsEmpty, bot_of_no_locs |]; simpl.
  apply rt_refl.
Qed.
