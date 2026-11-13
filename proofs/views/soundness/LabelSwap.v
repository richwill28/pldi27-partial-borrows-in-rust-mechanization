(*! Swapping two labels: where the labels of a value, a state and a
    signature's projections go, and a label above every label of a state. *)

From Stdlib Require Import List PeanoNat Lia.
Require Import Mechanization.semantics.views.combined.PlusSemantics.
Require Import Mechanization.proofs.views.symbolic.operations.ValueOperations.
Require Import Mechanization.semantics.common.data.Base Mechanization.proofs.common.lib Mechanization.proofs.common.operations.CommonOperations.
Require Import Mechanization.proofs.views.spec.StateWF.
Require Import Mechanization.proofs.views.invariants.RefsFit.
Require Import Mechanization.proofs.views.invariants.LabelsTyped.
Require Import Mechanization.proofs.views.invariants.TypingEval.
Require Import Mechanization.proofs.views.invariants.StateLabels.
Require Import Mechanization.proofs.views.combined.Framing.
Require Import Mechanization.proofs.views.soundness.CheckEntry.
Require Mechanization.semantics.views.symbolic.SymbolicSemantics.
Require Import Mechanization.proofs.views.combined.FreshLabel.
Module Sym := Mechanization.semantics.views.symbolic.SymbolicSemantics.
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
  induction 1 as [t Hc | t0 t1 v0 v1 a0 a1 Hc H0 IH0 H1 IH1 Hd | t V bc a Hpc].
  - rewrite relabel_sym; apply Sym.ProjOutputSymbolic; exact Hc.
  - rewrite map_app; simpl; apply Sym.ProjOutputPair; try assumption; apply val_abs_disjoint_relabel; exact Hd.
  - rewrite relabel_borrow; apply Sym.ProjOutputBorrow.
    destruct Hpc as [t q k u b loan Hq Hb | t0 t1 k0 k1 b0 b1 loan0 loan1 Hb0 Hb1 Hd].
    + eapply Sym.ProjOutputSingle; [exact Hq |].
      destruct Hb; simpl; rewrite ?relabel_sym; constructor; assumption.
    + simpl; apply Sym.ProjOutputDouble;
        [destruct Hb0; simpl; rewrite ?relabel_sym; constructor; assumption
        | destruct Hb1; simpl; rewrite ?relabel_sym; constructor; assumption
        | exact (abs_disjoint_relabel l0 l1 [loan0] [loan1] Hd)].
Qed.

Lemma init_extern_relabel l0 l1 t a : Sym.init_extern t a -> Sym.init_extern t (map (relabel_val l0 l1) a).
Proof.
  induction 1 as [t Hc | t0 t1 a0 a1 Hc H0 IH0 H1 IH1 Hd | t V a Hc].
  - apply Sym.InitExternSymbolic; exact Hc.
  - rewrite map_app; apply Sym.InitExternPair; try assumption; apply abs_disjoint_relabel; exact Hd.
  - apply Sym.InitExternBorrow.
    destruct Hc as [t q k u b Hq Hb | t0 t1 k0 k1 b0 b1 Hb0 Hb1 Hd].
    + simpl; eapply Sym.InitExternSingle; [exact Hq | destruct Hb; constructor; assumption].
    + simpl; apply Sym.InitExternDouble;
        [destruct Hb0; constructor; assumption | destruct Hb1; constructor; assumption |].
      exact (abs_disjoint_relabel l0 l1 [_] [_] Hd).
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

Definition kbind (k : tyref_mode) (u : ty) (l : loc) : borrow_entry :=
  match k with TMut => BMut l (sym_of u) | TShr => BShared l u end.

Lemma kbind_relabel k u l l' : relabel_entry (relabel_val l l') l l' (kbind k u l) = kbind k u l'.
Proof. destruct k; simpl; unfold ren; rewrite Nat.eqb_refl, ?relabel_sym; reflexivity. Qed.

Lemma kbind_fixed k u l x y : l <> x -> l <> y -> relabel_entry (relabel_val x y) x y (kbind k u l) = kbind k u l.
Proof. intros H0 H1; destruct k; simpl; rewrite ren_absent, ?relabel_sym; auto. Qed.

Lemma kbind_label k u l : entry_contains_loc l (kbind k u l).
Proof. destruct k; simpl; auto. Qed.

Lemma out_pair_l l v0 v1 a0 a1 : out_loc l v0 a0 -> out_loc l (VPair v0 v1) (a0 ++ a1).
Proof. intros [H | H]; [left; apply vcl_pair; left | right; apply acl_app; left]; exact H. Qed.

Lemma out_pair_r l v0 v1 a0 a1 : out_loc l v1 a1 -> out_loc l (VPair v0 v1) (a0 ++ a1).
Proof. intros [H | H]; [left; apply vcl_pair; right | right; apply acl_app; right]; exact H. Qed.

Lemma proj_output_align t :
  forall v0 v1 a0 a1, Sym.proj_output t v0 a0 -> Sym.proj_output t v1 a1 ->
    (forall l, out_loc l v1 a1 -> ~ out_loc l v0 a0) ->
    exists Sw, relabel_vals Sw v0 = v1 /\ Forall (fun p => out_loc (fst p) v0 a0 /\ out_loc (snd p) v1 a1) Sw.
Proof.
  intros v0 v1 a0 a1 H0; revert v1 a1.
  induction H0 as [t Hc | t0 t1 v00 v01 a00 a01 Hc P0 IH0 P1 IH1 Hd | t V bc a Hpc];
    intros v1 a1 H1 Hsep; inversion H1 as [t' Hc' | t0' t1' v10 v11 a10 a11 Hc' P10 P11 Hd' | t' V' bc' a' Hpc']; subst;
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
  - destruct Hpc as [t q k u b loan Hq Hb | t0 t1 k0 k1 b0 b1 loan0 loan1 Hb0 Hb1 Hd];
      inversion Hpc' as [t2 q' k' u' b' loan' Hq' Hb' | t2 t3 k2 k3 b2 b3 loan2 loan3 Hb2 Hb3 Hd2]; subst;
      try discriminate.
    + rewrite Hq in Hq'; injection Hq' as <-.
      destruct (entry_binds _ _ _ _ Hb) as [l [Eb El]]; destruct (entry_binds _ _ _ _ Hb') as [l' [Eb' El']].
      fold (kbind k u l) in Eb; fold (kbind k u l') in Eb'; subst b b'.
      exists [(l, l')]; split.
      * simpl; rewrite kbind_relabel; reflexivity.
      * constructor; [| constructor]; simpl; split; left; apply vcl_single, kbind_label.
    + destruct (entry_binds _ _ _ _ Hb0) as [l0 [E0 L0]]; destruct (entry_binds _ _ _ _ Hb1) as [l1 [E1 L1]].
      destruct (entry_binds _ _ _ _ Hb2) as [l2 [E2 L2]]; destruct (entry_binds _ _ _ _ Hb3) as [l3 [E3 L3]].
      fold (kbind k0 t0 l0) in E0; fold (kbind k1 t1 l1) in E1; fold (kbind k0 t0 l2) in E2; fold (kbind k1 t1 l3) in E3.
      subst b0 b1 b2 b3.
      assert (In0 : forall l, l = l0 \/ l = l1 -> out_loc l (VBorrow (TPair t0 t1) (DoubleBorrow (kbind k0 t0 l0) (kbind k1 t1 l1))) [loan0; loan1]).
      { intros l [-> | ->]; left; apply vcl_double; [left | right]; apply kbind_label. }
      assert (In1 : forall l, l = l2 \/ l = l3 -> out_loc l (VBorrow (TPair t0 t1) (DoubleBorrow (kbind k0 t0 l2) (kbind k1 t1 l3))) [loan2; loan3]).
      { intros l [-> | ->]; left; apply vcl_double; [left | right]; apply kbind_label. }
      assert (N01 : l1 <> l0)
        by (intros ->; apply (Hd l0); apply acl_single; [rewrite L0 | rewrite L1]; apply loan_labels_bind; reflexivity).
      assert (N12 : l1 <> l2) by (intros ->; exact (Hsep l2 (In1 l2 (or_introl eq_refl)) (In0 l2 (or_intror eq_refl)))).
      assert (N23 : l2 <> l3)
        by (intros ->; apply (Hd2 l3); apply acl_single; [rewrite L2 | rewrite L3]; apply loan_labels_bind; reflexivity).
      exists [(l1, l3); (l0, l2)]; split.
      * simpl; rewrite kbind_relabel, (kbind_fixed _ _ l1 l0 l2), kbind_relabel, (kbind_fixed _ _ l2 l1 l3); auto.
      * constructor; [| constructor; [| constructor]]; simpl; split;
          first [apply In0; auto | apply In1; auto].
Qed.
