(*! A frame whose [RetVar] slot holds a mutable borrow of a fresh label [l]
    over its own loan, [VMutBor l (VMutLoan l T)], is pushed: a relocation
    that brings in one label ([le_sharp_mint]).  A mutable borrow is this,
    then a swap of the borrowed value with that loan (AssignRefinement.v). *)

From Stdlib Require Import List Relations.Relation_Operators PeanoNat.
Require Import Mechanization.syntax.vanilla.Syntax Mechanization.semantics.common.operations.CommonOperations Mechanization.semantics.vanilla.common.operations.VanillaOperations.
Require Import Mechanization.semantics.vanilla.common.operations.VanillaOperations.
Require Import Mechanization.semantics.vanilla.symbolic.data.Values.
Require Import Mechanization.semantics.vanilla.combined.data.State Mechanization.semantics.vanilla.combined.PlusSemantics.
Require Import Mechanization.semantics.vanilla.combined.PlusSemantics.
Require Import Mechanization.semantics.common.data.Base Mechanization.proofs.common.lib Mechanization.proofs.common.operations.CommonOperations.
Require Import Mechanization.proofs.vanilla.symbolic.operations.ValueOperations.
Require Import Mechanization.proofs.vanilla.combined.Relabel.
Require Import Mechanization.proofs.vanilla.combined.PlusSemantics.
Require Import Mechanization.proofs.vanilla.combined.Relocation.
Import ListNotations.

Definition push_frame (f : frame) (o : state) : state :=
  {| frames := f :: frames o; anons := anons o; abs := abs o |}.

(** The frame that holds a value in flight. *)
Definition hold (v : val) : frame := {| locv := VBot TUnit; inv := VBot TUnit; retv := v |}.

Section Mint.
Variables (T : ty) (l : loc).

Notation E := (VMutBor l (VMutLoan l T)).

Definition mint_st (o o' : state) : Prop := o' = push_frame (hold E) o.

Definition mint : reloc := {|
  rl_frames := fun F F' P => P = [] /\ F' = hold E :: F;
  rl_k := 0;
  rl_fp := fun n x d => (Inframes (S n) x, d);
  rl_spine := fun _ _ _ => False |}.

Lemma mint_state o o' : rl_state mint o o' <-> mint_st o o'.
Proof.
  split.
  - intros (P & (-> & EF) & Ea & Eb); unfold mint_st, push_frame; destruct o'; simpl in *; subst; reflexivity.
  - intros ->; exists []; repeat split.
Qed.

Lemma mint_get o n x d v :
  fp_applies (Inframes n x, d) o v -> fp_applies (Inframes (S n) x, d) (push_frame (hold E) o) v.
Proof. intros [b [Hb Hd]]; exists b; split; [exact Hb | exact Hd]. Qed.

Lemma mint_upd o1 o2 n x d w :
  state_updates (Inframes n x, d) o1 w o2 ->
  state_updates (Inframes (S n) x, d) (push_frame (hold E) o1) w (push_frame (hold E) o2).
Proof.
  intro Hu; apply state_updates_write in Hu as [[u [Hp Ht]] ->].
  apply state_updates_write; split; [exists u; split; [exact (mint_get _ _ _ _ _ Hp) | exact Ht] |].
  destruct o1 as [fr an ab]; unfold state_write, state_map, state_set_fun, push_frame; simpl.
  destruct (nth_error fr n); reflexivity.
Qed.

Lemma mint_locs o o' l0 : mint_st o o' -> state_contains_loc l0 o' -> state_contains_loc l0 o \/ l0 = l.
Proof.
  intros -> Hc; inversion Hc as [? [va d] v ? [b [Hg Hd]] Hb]; subst; cbn [fst snd] in Hg, Hd.
  destruct va as [[| n] y | i | r i].
  - right; destruct y; simpl in Hg; injection Hg as <-; inversion Hd; subst;
      try match goal with H : dp_applies _ (VMutLoan _ _) _ |- _ => inversion H; subst end; inversion Hb; reflexivity.
  - left; refine (SCL _ (Inframes n y, d) _ _ _ Hb); exists b; split; [exact Hg | exact Hd].
  - left; refine (SCL _ (Inanons i, d) _ _ _ Hb); exists b; split; [exact Hg | exact Hd].
  - left; refine (SCL _ (InAbs r i, d) _ _ _ Hb); exists b; split; [exact Hg | exact Hd].
Qed.

Lemma mint_rel l0 l1 : l0 <> l -> l1 <> l -> map_frame (relabel_val l0 l1) (hold E) = hold E.
Proof. intros H0 H1; unfold map_frame, hold; simpl; rewrite (ren_absent l0 l1 l) by congruence; reflexivity. Qed.

Lemma mint_ok : reloc_ok mint [l] (fun _ => True).
Proof.
  constructor; simpl.
  - intros F F1 F2 P1 P2 [-> ->] [-> ->]; split; reflexivity.
  - intros F F' P [-> _]; reflexivity.
  - intros o o' n x d v H _ Hv; apply mint_state in H; rewrite H; exact (mint_get _ _ _ _ _ Hv).
  - intros o1 o1' o2 n x d w H _ Hu; apply mint_state in H; unfold mint_st in H; subst o1'.
    exists (push_frame (hold E) o2); split; [apply mint_state; reflexivity | exact (mint_upd _ _ _ _ _ _ Hu)].
  - intros; contradiction.
  - intros; contradiction.
  - intros; right; auto.
  - intros o o' l0 H Hc; apply mint_state in H; destruct (mint_locs _ _ _ H Hc) as [C | C]; [left; exact C | right; left; symmetry; exact C].
  - intros n x d _ Hin; exact Hin.
  - intros n x d r i E; discriminate E.
  - intros o o' n x d u _ _ _ _ _ Hn; exact Hn.
  - intros l0 l1 F F' P H0 H1 [-> ->]; split; [reflexivity |]; simpl; f_equal.
    apply mint_rel; [intro C; apply H0; left; symmetry; exact C | intro C; apply H1; left; symmetry; exact C].
Qed.

End Mint.

Lemma mint_rename T l l' o o' :
  ~ state_contains_loc l o -> ~ state_contains_loc l' o -> mint_st T l o o' -> mint_st T l' o (relabel_state l l' o').
Proof.
  intros H0 H1 ->; unfold mint_st.
  replace (relabel_state l l' (push_frame (hold (VMutBor l (VMutLoan l T))) o))
    with (push_frame (map_frame (relabel_val l l') (hold (VMutBor l (VMutLoan l T)))) (relabel_state l l' o))
    by (destruct o; reflexivity).
  rewrite (relabel_state_absent _ _ _ H0 H1); unfold map_frame, hold; simpl.
  replace (ren l l' l) with l' by (unfold ren; rewrite Nat.eqb_refl; reflexivity); reflexivity.
Qed.

Lemma mint_minted T l o o' : mint_st T l o o' ->
  state_contains_shr_loan l o' \/ (state_contains_mut_loan l o' /\ state_contains_mut_bor l o').
Proof.
  intros ->; right; split.
  - refine (SCML _ _ (Inframes 0 RetVar, [PiUnbor]) _ _ (IsMutLoan_ _ _)).
    exists (VMutBor l (VMutLoan l T)); split; [reflexivity | apply DPUnbor; constructor].
  - refine (SCMB _ _ (Inframes 0 RetVar, []) _ _ (IsMutBor_ _ _)).
    exists (VMutBor l (VMutLoan l T)); split; [reflexivity | constructor].
Qed.

(** The left follows the mint with a fresh label of its own. *)
Theorem le_sharp_mint T ol or or' lr :
  le_sharp ol or -> ~ state_contains_loc lr or -> mint_st T lr or or' ->
  exists l ol', ~ state_contains_loc l ol /\ mint_st T l ol ol' /\ le_sharp ol' or'.
Proof.
  intros Hle Hf Hm.
  destruct (le_sharp_reloc_fresh (mint T) (fun _ => True) (fun _ => True) (mint_ok T) (fun _ _ _ H => H))
    with (ol := ol) (or := or) (or' := or') (lr := lr) as (l & ol' & Hfl & Hr & _ & Hle'); try exact I.
  - intros l l' o o' H0 H1 H; apply mint_state in H; apply mint_state; exact (mint_rename _ _ _ _ _ H0 H1 H).
  - intros l o o' H; apply mint_state in H; exact (mint_minted _ _ _ _ H).
  - intros l a b b' _ _ _ _ _ _; exists (push_frame (hold (VMutBor l (VMutLoan l T))) a); split; [apply mint_state; reflexivity | exact I].
  - exact Hle.
  - exact Hf.
  - apply mint_state; exact Hm.
  - exists l, ol'; split; [exact Hfl |]; split; [apply mint_state; exact Hr | exact Hle'].
Qed.
