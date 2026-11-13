(*! Swapping two labels: where the labels of a value, a state and a
    signature's projections go. *)

From Stdlib Require Import List PeanoNat Lia.
Require Import Mechanization.semantics.common.data.Base Mechanization.proofs.common.lib Mechanization.proofs.common.operations.CommonOperations.
Require Import Mechanization.semantics.vanilla.combined.data.State Mechanization.semantics.vanilla.combined.PlusSemantics.
Require Import Mechanization.semantics.vanilla.symbolic.data.Values.
Require Import Mechanization.semantics.vanilla.common.operations.VanillaOperations.
Require Import Mechanization.proofs.vanilla.symbolic.operations.ValueOperations.
Require Import Mechanization.proofs.vanilla.combined.Framing.
Require Import Mechanization.proofs.vanilla.combined.Relabel.
Require Mechanization.semantics.vanilla.symbolic.SymbolicSemantics.
Module Sym := Mechanization.semantics.vanilla.symbolic.SymbolicSemantics.
Import ListNotations.

Lemma acl_relabel l0 l1 x a :
  Sym.abs_contains_loc x (map (relabel_val l0 l1) a) <-> Sym.abs_contains_loc (ren l0 l1 x) a.
Proof.
  split.
  - intros [e [He Hc]]; apply in_map_iff in He as [e' [<- He']]; exists e'; split; [exact He' | apply vcl_relabel; exact Hc].
  - intros [e [He Hc]]; exists (relabel_val l0 l1 e); split; [apply in_map; exact He | apply vcl_relabel; exact Hc].
Qed.

Lemma relabel_absent labels o :
  Forall (fun p => ~ state_contains_loc (fst p) o /\ ~ state_contains_loc (snd p) o) labels ->
  relabel labels o = o.
Proof.
  induction 1 as [| [l l'] labels [H0 H1] _ IH]; [reflexivity |].
  simpl; rewrite IH; exact (relabel_state_absent _ _ _ H0 H1).
Qed.

(** * Projections *)

Lemma val_abs_disjoint_relabel l0 l1 v0 a0 v1 a1 :
  Sym.val_abs_disjoint v0 a0 v1 a1 ->
  Sym.val_abs_disjoint (relabel_val l0 l1 v0) (map (relabel_val l0 l1) a0) (relabel_val l0 l1 v1) (map (relabel_val l0 l1) a1).
Proof. intros Hd x; rewrite !vcl_relabel, !acl_relabel; apply Hd. Qed.

Lemma abs_disjoint_relabel l0 l1 a0 a1 :
  Sym.abs_disjoint a0 a1 -> Sym.abs_disjoint (map (relabel_val l0 l1) a0) (map (relabel_val l0 l1) a1).
Proof. intros Hd x; rewrite !acl_relabel; apply Hd. Qed.

Lemma proj_output_relabel l0 l1 t v a :
  Sym.proj_output t v a -> Sym.proj_output t (relabel_val l0 l1 v) (map (relabel_val l0 l1) a).
Proof.
  induction 1 as [t Hc | t0 t1 v0 v1 a0 a1 Hc H0 IH0 H1 IH1 Hd | t l Hc | t l Hc]; simpl; rewrite ?relabel_sym.
  - apply Sym.ProjOutputSymbolic; exact Hc.
  - rewrite map_app; apply Sym.ProjOutputPair; try assumption; apply val_abs_disjoint_relabel; exact Hd.
  - apply Sym.ProjOutputShared; exact Hc.
  - apply Sym.ProjOutputMut; exact Hc.
Qed.

Lemma init_extern_relabel l0 l1 t a : Sym.init_extern t a -> Sym.init_extern t (map (relabel_val l0 l1) a).
Proof.
  induction 1; simpl; try (constructor; assumption).
  rewrite map_app; econstructor; try eassumption; apply abs_disjoint_relabel; assumption.
Qed.

Lemma inst_arg_relabel l0 l1 t a_ext v a :
  Sym.inst_arg t a_ext v a ->
  Sym.inst_arg t (map (relabel_val l0 l1) a_ext) (relabel_val l0 l1 v) (map (relabel_val l0 l1) a).
Proof.
  intros (a_out & Hpo & Hfr & ->); exists (map (relabel_val l0 l1) a_out).
  split; [exact (proj_output_relabel _ _ _ _ _ Hpo) |].
  split; [| apply map_app].
  intros x; rewrite acl_relabel, vcl_relabel, acl_relabel; apply Hfr.
Qed.

(** * Aligning two projections *)

Fixpoint relabel_vals (Sw : list (loc * loc)) (v : val) : val :=
  match Sw with
  | [] => v
  | (l, l') :: Sw => relabel_val l l' (relabel_vals Sw v)
  end.

Lemma relabel_vals_app S1 S2 v : relabel_vals (S1 ++ S2) v = relabel_vals S1 (relabel_vals S2 v).
Proof. induction S1 as [| [l l'] S1 IH]; simpl; [reflexivity | rewrite IH; reflexivity]. Qed.

Lemma relabel_vals_pair Sw v0 v1 : relabel_vals Sw (VPair v0 v1) = VPair (relabel_vals Sw v0) (relabel_vals Sw v1).
Proof. induction Sw as [| [l l'] Sw IH]; simpl; [reflexivity | rewrite IH; reflexivity]. Qed.

Lemma relabel_vals_absent Sw v :
  Forall (fun p => ~ val_contains_loc (fst p) v /\ ~ val_contains_loc (snd p) v) Sw -> relabel_vals Sw v = v.
Proof.
  induction Sw as [| [l l'] Sw IH]; simpl; intro H; [reflexivity |].
  inversion H as [| ? ? [H1 H2] HS]; subst.
  rewrite (IH HS); apply relabel_val_absent; assumption.
Qed.

Definition out_loc (l : loc) (v : val) (a : list val) : Prop := val_contains_loc l v \/ Sym.abs_contains_loc l a.

Lemma out_pair_l l v0 v1 a0 a1 : out_loc l v0 a0 -> out_loc l (VPair v0 v1) (a0 ++ a1).
Proof.
  intros [[? dp ? sv Hd Hb] | (w & Hw & Hc)]; [left; exact (VCL _ _ _ _ (DPPair0 _ _ _ _ Hd) Hb) |].
  right; exists w; split; [apply in_or_app; left; exact Hw | exact Hc].
Qed.

Lemma out_pair_r l v0 v1 a0 a1 : out_loc l v1 a1 -> out_loc l (VPair v0 v1) (a0 ++ a1).
Proof.
  intros [[? dp ? sv Hd Hb] | (w & Hw & Hc)]; [left; exact (VCL _ _ _ _ (DPPair1 _ _ _ _ Hd) Hb) |].
  right; exists w; split; [apply in_or_app; right; exact Hw | exact Hc].
Qed.

Lemma proj_output_align t :
  forall v0 v1 a0 a1, Sym.proj_output t v0 a0 -> Sym.proj_output t v1 a1 ->
    (forall l, out_loc l v1 a1 -> ~ out_loc l v0 a0) ->
    exists Sw, relabel_vals Sw v0 = v1 /\ Forall (fun p => out_loc (fst p) v0 a0 /\ out_loc (snd p) v1 a1) Sw.
Proof.
  intros v0 v1 a0 a1 H0; revert v1 a1.
  induction H0 as [t Hc | t0 t1 v00 v01 a00 a01 Hc P0 IH0 P1 IH1 Hd | t l0 Hc | t l0 Hc];
    intros v1 a1 H1 Hsep; inversion H1 as [t' Hc' | t0' t1' v10 v11 a10 a11 Hc' P10 P11 Hd' | t' l1 Hc' | t' l1 Hc']; subst;
    try (simpl in *; congruence).
  - exists []; split; [reflexivity | constructor].
  - destruct (IH0 v10 a10 P10) as [S0 [E0 F0]].
    { intros l Hl Hl'; apply (Hsep l); [apply out_pair_l | apply out_pair_l]; assumption. }
    destruct (IH1 v11 a11 P11) as [S1 [E1 F1]].
    { intros l Hl Hl'; apply (Hsep l); [apply out_pair_r | apply out_pair_r]; assumption. }
    exists (S1 ++ S0); split.
    + rewrite relabel_vals_app, !relabel_vals_pair, E0.
      rewrite (relabel_vals_absent S0 v01).
      2:{ eapply Forall_impl; [| exact F0]; intros [l l'] [Hl Hl']; simpl in *; split; intro Hc0.
          - exact (Hd l Hl (or_introl Hc0)).
          - apply (Hsep l'); [apply out_pair_l; exact Hl' | apply out_pair_r; left; exact Hc0]. }
      rewrite E1, (relabel_vals_absent S1 v10); [reflexivity |].
      eapply Forall_impl; [| exact F1]; intros [l l'] [Hl Hl']; simpl in *; split; intro Hc0.
      * apply (Hsep l); [apply out_pair_l; left; exact Hc0 | apply out_pair_r; exact Hl].
      * exact (Hd' l' (or_introl Hc0) Hl').
    + apply Forall_app; split.
      * eapply Forall_impl; [| exact F1]; intros [l l'] [Hl Hl']; split; apply out_pair_r; assumption.
      * eapply Forall_impl; [| exact F0]; intros [l l'] [Hl Hl']; split; apply out_pair_l; assumption.
  - exists [(l0, l1)]; split; [simpl; rewrite ren_source; try rewrite relabel_sym; reflexivity |].
    constructor; [| constructor]; simpl; split; left; apply vcl_here; constructor.
  - exists [(l0, l1)]; split; [simpl; rewrite ren_source; try rewrite relabel_sym; reflexivity |].
    constructor; [| constructor]; simpl; split; left; apply vcl_here; constructor.
Qed.
