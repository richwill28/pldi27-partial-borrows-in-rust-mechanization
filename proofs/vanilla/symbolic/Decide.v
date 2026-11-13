Require Import Mechanization.semantics.vanilla.symbolic.data.State.
Require Import Mechanization.semantics.vanilla.symbolic.data.Values.
Require Import Mechanization.proofs.vanilla.symbolic.operations.ValueOperations.
Require Import Mechanization.semantics.vanilla.symbolic.SymbolicSemantics.
Require Import Mechanization.syntax.vanilla.Syntax Mechanization.semantics.common.operations.CommonOperations Mechanization.semantics.vanilla.common.operations.VanillaOperations.
Require Import Mechanization.semantics.common.data.Base Mechanization.proofs.common.lib Mechanization.proofs.common.operations.CommonOperations.

From Stdlib Require Import List Bool Arith Lia Permutation Btauto.
Require Import Mechanization.semantics.vanilla.common.operations.VanillaOperations.
Require Import Mechanization.proofs.vanilla.symbolic.SymbolicSemantics.
Require Import Mechanization.proofs.vanilla.spec.SymbolicStateContents.
Import ListNotations.

(** * Decidable side conditions *)

Fixpoint val_locs (v : val) : list loc :=
  match v with
  | VMutLoan l _  => [l]
  | VShrBor  l _  => [l]
  | VShrLoan l v' => l :: val_locs v'
  | VMutBor  l v' => l :: val_locs v'
  | VPair v1 v2   => val_locs v1 ++ val_locs v2
  | VLeft v' _ | VRight _ v' => val_locs v'
  | VUnit | VSymbolic _ | VBot _ | VIgnored _ => []
  end.

Definition abs_locs (a : region_abs) : list loc := flat_map val_locs a.
Definition out_locs (v : val)(a : region_abs) : list loc := val_locs v ++ abs_locs a.
Definition state_locs (o : state) : list loc := flat_map val_locs (state_vals o).

Definition disjointb (xs ys : list loc) : bool :=
  forallb (fun l => negb (existsb (Nat.eqb l) ys)) xs.

Lemma val_loc_b_locs (l : loc)(v : val) : val_loc_b l v = @existsb loc (Nat.eqb l) (val_locs v).
Proof.
  unfold val_loc_b; induction v; simpl;
    repeat rewrite existsb_app; try rewrite <- IHv; try rewrite <- IHv1; try rewrite <- IHv2;
    repeat rewrite (Nat.eqb_sym _ l); btauto.
Qed.

Lemma val_locs_spec (l : loc)(v : val) : val_contains_loc l v <-> In l (val_locs v).
Proof.
  split; intro H.
  1:{ apply val_contains_loc_b in H; rewrite val_loc_b_locs in H.
      apply existsb_exists in H as [x [Hx E]]; apply Nat.eqb_eq in E; subst; exact Hx. }
  apply val_contains_loc_b; rewrite val_loc_b_locs; apply existsb_exists.
  exists l; split; [exact H | apply Nat.eqb_refl].
Qed.

Lemma abs_locs_spec (l : loc)(a : region_abs) : abs_contains_loc l a <-> In l (abs_locs a).
Proof.
  unfold abs_contains_loc, abs_locs; rewrite in_flat_map.
  split; intros [v [Hin Hc]]; exists v; split; auto; apply val_locs_spec; auto.
Qed.

Lemma out_locs_spec (l : loc)(v : val)(a : region_abs) :
  val_contains_loc l v \/ abs_contains_loc l a <-> In l (out_locs v a).
Proof.
  unfold out_locs; rewrite in_app_iff, <- val_locs_spec, <- abs_locs_spec.
  reflexivity.
Qed.

Lemma state_vals_complete (va : val_addr)(o : state)(w : val) :
  state_get_va va o = Some w -> In w (state_vals o).
Proof.
  destruct o as [[lv iv rv] an ab]; unfold state_vals; simpl.
  destruct va as [x | n | r i]; simpl; intro H.
  1: destruct x; injection H as <-; simpl; auto.
  1: do 3 right; apply in_or_app; left; eapply nth_error_In; eassumption.
  unfold get_abs in H; simpl in H.
  destruct (nth_error ab r) as [a|] eqn:Hr; [|discriminate].
  do 3 right; apply in_or_app; right; apply in_concat.
  exists a; split; [eapply nth_error_In; eassumption | eapply nth_error_In; eassumption].
Qed.

Lemma state_vals_addr (o : state)(w : val) :
  In w (state_vals o) -> exists va, state_get_va va o = Some w.
Proof.
  destruct o as [[lv iv rv] an ab]; unfold state_vals; simpl.
  intros [<- | [<- | [<- | H]]].
  1: exists (Var LocVar); reflexivity.
  1: exists (Var InVar); reflexivity.
  1: exists (Var RetVar); reflexivity.
  apply in_app_or in H; destruct H as [H | H].
  1:{ apply In_nth_error in H as [n Hn]; exists (Anon n); exact Hn. }
  apply in_concat in H as [a [Ha Hw]].
  apply In_nth_error in Ha as [r Hr]; apply In_nth_error in Hw as [i Hi].
  exists (InAbs r i); unfold state_get_va, get_abs; simpl.
  assert (Hr' : @nth_error region_abs ab r = Some a) by exact Hr.
  rewrite Hr'; exact Hi.
Qed.

Lemma state_locs_spec (l : loc)(o : state) : state_contains_loc l o <-> In l (state_locs o).
Proof.
  unfold state_locs; rewrite in_flat_map; split.
  1:{ intros [l0 [va dp] v o0 [bigv [Hget Hdp]] Hbl].
      exists bigv; split; [eapply state_vals_complete; eassumption|].
      apply val_locs_spec; econstructor; eassumption. }
  intros [w [Hin Hl]]; apply val_locs_spec in Hl.
  destruct (state_vals_addr _ _ Hin) as [va Hva].
  destruct Hl as [l0 dp w0 sv Hdp Hbl].
  eapply SCL with (fp := (va, dp)); [exists w0; split; eassumption | eassumption].
Qed.

Lemma disjointb_spec (xs ys : list loc) :
  disjointb xs ys = true <-> (forall l, In l xs -> ~ In l ys).
Proof.
  unfold disjointb; rewrite forallb_forall; split.
  1:{ intros H l Hin Hy; specialize (H l Hin); apply negb_true_iff in H.
      assert (E : existsb (Nat.eqb l) ys = true)
        by (apply existsb_exists; exists l; split; [assumption | apply Nat.eqb_refl]).
      rewrite H in E; discriminate. }
  intros H l Hin; apply negb_true_iff.
  destruct (existsb (Nat.eqb l) ys) eqn:E; [|reflexivity].
  apply existsb_exists in E as [m [Hm Em]]; apply Nat.eqb_eq in Em; subst.
  exfalso; exact (H _ Hin Hm).
Qed.

Lemma abs_disjoint_dec (a0 a1 : region_abs) :
  disjointb (abs_locs a0) (abs_locs a1) = true -> abs_disjoint a0 a1.
Proof.
  intros H l H0 H1; apply abs_locs_spec in H0, H1.
  exact (proj1 (disjointb_spec _ _) H _ H0 H1).
Qed.

Lemma val_abs_disjoint_dec (v0 : val)(a0 : region_abs)(v1 : val)(a1 : region_abs) :
  disjointb (out_locs v0 a0) (out_locs v1 a1) = true -> val_abs_disjoint v0 a0 v1 a1.
Proof.
  intros H l H0 H1; apply out_locs_spec in H0, H1.
  exact (proj1 (disjointb_spec _ _) H _ H0 H1).
Qed.

Lemma ext_fresh_dec (a_ext : region_abs)(v : val)(a : region_abs) :
  disjointb (abs_locs a_ext) (out_locs v a) = true ->
  forall l, abs_contains_loc l a_ext -> ~ (val_contains_loc l v \/ abs_contains_loc l a).
Proof.
  intros H l H0 H1; apply abs_locs_spec in H0; apply out_locs_spec in H1.
  exact (proj1 (disjointb_spec _ _) H _ H0 H1).
Qed.

Lemma fresh_dec (l : loc)(o : state) :
  existsb (Nat.eqb l) (state_locs o) = false -> ~ state_contains_loc l o.
Proof.
  intros H C; apply state_locs_spec in C.
  assert (E : existsb (Nat.eqb l) (state_locs o) = true)
    by (apply existsb_exists; exists l; split; [assumption | apply Nat.eqb_refl]).
  rewrite H in E; discriminate.
Qed.

Lemma no_locs_dec (v : val) : val_locs v = [] -> val_has_no_locs v.
Proof. intros H l C; apply val_locs_spec in C; rewrite H in C; destruct C. Qed.

(** Every value [dp_applies] can reach inside [v], [v] included. *)
Fixpoint val_subs (v : val) : list val :=
  v :: match v with
       | VPair a b => val_subs a ++ val_subs b
       | VLeft a _ | VRight _ a | VShrLoan _ a | VMutBor _ a => val_subs a
       | _ => []
       end.

Lemma dp_applies_subs (dp : direct_path)(v sv : val) :
  dp_applies dp v sv -> In sv (val_subs v).
Proof.
  intro H; induction H; simpl.
  1: destruct v; left; reflexivity.
  1: right; apply in_or_app; left; assumption.
  1: right; apply in_or_app; right; assumption.
  all: right; assumption.
Qed.

Definition not_bot (w : val) : bool := match w with VBot _ => false | _ => true end.
Definition not_mut_loan (w : val) : bool := match w with VMutLoan _ _ => false | _ => true end.
Definition not_shr_loan (w : val) : bool := match w with VShrLoan _ _ => false | _ => true end.
Definition not_mut_bor (w : val) : bool := match w with VMutBor _ _ => false | _ => true end.
Definition not_shr_bor (w : val) : bool := match w with VShrBor _ _ => false | _ => true end.

Lemma no_bottoms_dec (v : val) : forallb not_bot (val_subs v) = true -> no_bottoms v.
Proof.
  intros H [dp [t Hdp]]; apply dp_applies_subs in Hdp.
  rewrite forallb_forall in H; specialize (H _ Hdp); discriminate.
Qed.

Definition not_ignored (v : val) : bool := match v with VIgnored _ => false | _ => true end.

Lemma no_ignored_dec (v : val) : forallb not_ignored (val_subs v) = true -> no_ignored v.
Proof.
  intros H [dp [t Hdp]]; apply dp_applies_subs in Hdp.
  rewrite forallb_forall in H; specialize (H _ Hdp); discriminate.
Qed.

Lemma no_loans_dec (v : val) :
  forallb (fun w => not_mut_loan w && not_shr_loan w) (val_subs v) = true -> no_loans v.
Proof.
  intros H; rewrite forallb_forall in H; split.
  1:{ intros [dp [m [u Hdp]]]; apply dp_applies_subs in Hdp; specialize (H _ Hdp); discriminate. }
  intros [dp [m [u Hdp]]]; apply dp_applies_subs in Hdp; specialize (H _ Hdp); discriminate.
Qed.

Lemma no_mut_loans_dec (v : val) : forallb not_mut_loan (val_subs v) = true -> no_mut_loans v.
Proof.
  intros H [dp [m [u Hdp]]]; apply dp_applies_subs in Hdp.
  rewrite forallb_forall in H; specialize (H _ Hdp); discriminate.
Qed.

Lemma no_borrows_dec (v : val) :
  forallb (fun w => not_mut_bor w && not_shr_bor w) (val_subs v) = true -> no_borrows v.
Proof.
  intros H; rewrite forallb_forall in H; split.
  1:{ intros [dp [m [u Hdp]]]; apply dp_applies_subs in Hdp; specialize (H _ Hdp); discriminate. }
  intros [dp [m [u Hdp]]]; apply dp_applies_subs in Hdp; specialize (H _ Hdp); discriminate.
Qed.

Fixpoint val_bors (v : val) : list loc :=
  match v with
  | VMutBor l v' => l :: val_bors v'
  | VShrBor l _  => [l]
  | VShrLoan _ v' | VLeft v' _ | VRight _ v' => val_bors v'
  | VPair a b    => val_bors a ++ val_bors b
  | VUnit | VSymbolic _ | VBot _ | VMutLoan _ _ | VIgnored _ => []
  end.

Definition state_bors (o : state) : list loc := flat_map val_bors (state_vals o).

Lemma val_bors_spec (l : loc)(dp : direct_path)(v sv : val) :
  dp_applies dp v sv -> is_mut_bor l sv \/ is_shr_bor l sv -> In l (val_bors v).
Proof.
  intro H; induction H; simpl; intro Hb.
  1: destruct Hb as [Hb|Hb]; inversion Hb; subst; simpl; left; reflexivity.
  1: apply in_or_app; left; auto.
  1: apply in_or_app; right; auto.
  1,2,3: auto.
  right; auto.
Qed.

Lemma no_borrow_dec (l : loc)(o : state) :
  existsb (Nat.eqb l) (state_bors o) = false -> ~ state_has_borrow l o.
Proof.
  intros H C.
  assert (Hin : In l (state_bors o)).
  1:{ unfold state_bors; apply in_flat_map.
      destruct C as [C|C];
        (destruct C as [l0 o0 [va dp] w [bigv [Hg Hd]] Hb];
         exists bigv; split; [eapply state_vals_complete; eassumption | eapply val_bors_spec; eauto]). }
  assert (E : existsb (Nat.eqb l) (state_bors o) = true)
    by (apply existsb_exists; exists l; split; [assumption | apply Nat.eqb_refl]).
  rewrite H in E; discriminate.
Qed.

Lemma no_shr_bor_dec (l : loc)(o : state) :
  existsb (Nat.eqb l) (state_bors o) = false -> ~ state_contains_shr_bor l o.
Proof. intros H C; apply (no_borrow_dec l o H); right; exact C. Qed.

(** * Value facts *)


