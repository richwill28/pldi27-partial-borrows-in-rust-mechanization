(*! The exit check of [borrow_checks] decided by computation.

    A [step] is one refinement the exits of the examples take: move a leaf of
    a frame variable into an anon, symbolize a leaf, turn the anons into
    abstractions, bring an abstraction to the front, merge an abstraction
    into the front one (cancelling loans against their borrows), drop a
    shared loan of the front abstraction that has no borrower.  [run] applies
    a list of steps and fails when a step's condition does not hold;
    [run_sound] makes every successful run a refinement.

    [plan] reads the steps off the final state and the target [o1].  It is
    not proved: a wrong plan only makes [run] fail or end elsewhere than
    [o1], and [exit_by_run] asks for [o1] exactly. *)

From Stdlib Require Import Relations.Relation_Operators.
Require Import Mechanization.semantics.vanilla.symbolic.data.State.
Require Import Mechanization.semantics.vanilla.symbolic.data.Values.
Require Import Mechanization.proofs.vanilla.symbolic.operations.ValueOperations.
Require Import Mechanization.semantics.vanilla.symbolic.SymbolicSemantics.
Require Import Mechanization.examples.vanilla.kit.CheckKit.
Require Import Mechanization.proofs.vanilla.symbolic.PathAccess.
Require Import Mechanization.syntax.vanilla.Syntax Mechanization.semantics.common.operations.CommonOperations Mechanization.semantics.vanilla.common.operations.VanillaOperations.
Require Import Mechanization.semantics.common.data.Base Mechanization.proofs.common.lib Mechanization.proofs.common.operations.CommonOperations.

From Stdlib Require Import List Bool Arith Permutation.
Require Import Mechanization.semantics.vanilla.common.operations.VanillaOperations.
Import ListNotations.

Fixpoint pick {A : Type} (j : nat)(l : list A) : option (list A * A * list A) :=
  match j, l with
  | 0, x :: t => Some ([], x, t)
  | S j', x :: t => option_map (fun '(h, y, r) => (x :: h, y, r)) (pick j' t)
  | _, [] => None
  end.

Lemma pick_spec {A : Type} (j : nat)(l h t : list A)(x : A) :
  pick j l = Some (h, x, t) -> l = h ++ x :: t.
Proof.
  revert l h; induction j; intros [|y l] h H; simpl in H; try discriminate.
  1: injection H as <- <- <-; reflexivity.
  destruct (pick j l) as [[[h' y'] r']|] eqn:E; [|discriminate].
  simpl in H; injection H as <- <- <-; simpl; f_equal; apply IHj; exact E.
Qed.

Definition not_pair_b (t : ty) : bool := match t with TPair _ _ => false | _ => true end.

Lemma not_pair_spec (t : ty) : not_pair_b t = true -> forall ta tb, t <> TPair ta tb.
Proof. destruct t; simpl; congruence. Qed.

Definition inside_b (dp : direct_path) : bool :=
  existsb (fun s => match s with PiUnloan | PiUnbor => true | _ => false end) dp.

Lemma inside_spec (dp : direct_path) : inside_b dp = false -> ~ dp_inside_borrowed_val dp.
Proof.
  intros H [C|C]; unfold inside_b in H;
    assert (E : existsb (fun s => match s with PiUnloan | PiUnbor => true | _ => false end) dp = true)
      by (apply existsb_exists; eexists; split; [exact C | reflexivity]);
    rewrite H in E; discriminate.
Qed.

(** * Merging an abstraction into another *)

Fixpoint find_mut_loan (l : loc)(a : region_abs) : option (region_abs * ty * region_abs) :=
  match a with
  | [] => None
  | VMutLoan l' t :: r =>
      if Nat.eqb l l' then Some ([], t, r)
      else option_map (fun '(h, t', r') => (VMutLoan l' t :: h, t', r')) (find_mut_loan l r)
  | e :: r => option_map (fun '(h, t', r') => (e :: h, t', r')) (find_mut_loan l r)
  end.

Lemma find_mut_loan_spec (l : loc)(a h r : region_abs)(t : ty) :
  find_mut_loan l a = Some (h, t, r) -> a = h ++ VMutLoan l t :: r.
Proof.
  revert h; induction a as [|e a IH]; intros h H; simpl in H; [discriminate|].
  assert (Hrec : forall e', option_map (fun '(h, t', r') => (e' :: h, t', r')) (find_mut_loan l a)
                            = Some (h, t, r) -> e' :: a = h ++ VMutLoan l t :: r).
  1:{ intros e' H'; destruct (find_mut_loan l a) as [[[h' t'] r']|] eqn:E; [|discriminate].
      simpl in H'; injection H' as <- <- <-; simpl; f_equal; apply IH; first [exact E | reflexivity]. }
  destruct e; try (apply Hrec; exact H).
  destruct (Nat.eqb l l0) eqn:El; [|apply Hrec; exact H].
  apply Nat.eqb_eq in El; subst; injection H as <- <- <-; reflexivity.
Qed.

Fixpoint find_shr_loan (l : loc)(a : region_abs) : bool :=
  match a with
  | [] => false
  | VShrLoan l' _ :: r => Nat.eqb l l' || find_shr_loan l r
  | _ :: r => find_shr_loan l r
  end.

Lemma find_shr_loan_spec (l : loc)(a : region_abs) :
  find_shr_loan l a = true -> exists h v r, a = h ++ VShrLoan l v :: r.
Proof.
  induction a as [|e a IH]; simpl; [discriminate|].
  assert (Hrec : find_shr_loan l a = true -> exists h v r, e :: a = h ++ VShrLoan l v :: r).
  1:{ intro H; destruct (IH H) as [h [v [r E]]]; exists (e :: h), v, r; rewrite E; reflexivity. }
  destruct e as [| | | | | | |l' u| | |]; try exact Hrec.
  intro H; apply orb_true_iff in H as [H|H]; [|exact (Hrec H)].
  apply Nat.eqb_eq in H; subst; exists [], u, a; reflexivity.
Qed.

(* [e] cancels against the abstraction [a]. *)
Definition cancels (a : region_abs)(e : val) : bool :=
  match e with
  | VMutBor l (VIgnored t) =>
      match find_mut_loan l a with Some (_, t', _) => ty_eqb t t' | None => false end
  | VShrBor l _ => find_shr_loan l a
  | _ => false
  end.

Fixpoint first_cancel (a b : region_abs) : option (region_abs * val * region_abs) :=
  match b with
  | [] => None
  | e :: r =>
      if cancels a e then Some ([], e, r)
      else option_map (fun '(h, e', r') => (e :: h, e', r')) (first_cancel a r)
  end.

Lemma first_cancel_spec (a b h r : region_abs)(e : val) :
  first_cancel a b = Some (h, e, r) -> b = h ++ e :: r /\ cancels a e = true.
Proof.
  revert h; induction b as [|x b IH]; intros h H; simpl in H; [discriminate|].
  destruct (cancels a x) eqn:C.
  1: injection H as <- <- <-; split; [reflexivity | exact C].
  destruct (first_cancel a b) as [[[h' e'] r']|] eqn:E; [|discriminate].
  simpl in H; injection H as <- <- <-.
  destruct (IH _ (eq_refl _)) as [-> C']; split; [reflexivity | exact C'].
Qed.

Fixpoint merge_fn (fuel : nat)(a b : region_abs) : option region_abs :=
  match fuel with
  | 0 => Some (a ++ b)
  | S f =>
      match first_cancel a b with
      | None => Some (a ++ b)
      | Some (bh, e, bt) =>
          match e with
          | VMutBor l (VIgnored t) =>
              match find_mut_loan l a with
              | Some (ah, _, at') => merge_fn f (ah ++ at') (bh ++ bt)
              | None => None
              end
          | VShrBor _ _ => merge_fn f a (bh ++ bt)
          | _ => None
          end
      end
  end.

Lemma merge_fn_spec (fuel : nat)(a b r : region_abs) :
  merge_fn fuel a b = Some r ->
  exists a' b', Permutation a a' /\ Permutation b b' /\ merge_abs a' b' r.
Proof.
  revert a b r; induction fuel; intros a b r H; simpl in H.
  1: injection H as <-; exists a, b; split; [reflexivity | split; [reflexivity | apply MergeAbsUnion]].
  destruct (first_cancel a b) as [[[bh e] bt]|] eqn:F.
  2: injection H as <-; exists a, b; split; [reflexivity | split; [reflexivity | apply MergeAbsUnion]].
  apply first_cancel_spec in F as [-> C].
  destruct e; try discriminate.
  1:{ destruct e; try discriminate.
      unfold cancels in C; destruct (find_mut_loan l a) as [[[ah t'] at']|] eqn:Fl; [|discriminate].
      apply ty_eqb_spec in C; subst t'.
      apply find_mut_loan_spec in Fl; subst a.
      destruct (IHfuel _ _ _ H) as [a' [b' [Pa [Pb Hm]]]].
      exists (VMutLoan l t :: a'), (VMutBor l (VIgnored t) :: b'); split; [| split].
      - eapply perm_trans; [apply Permutation_sym, Permutation_middle | apply perm_skip; exact Pa].
      - eapply perm_trans; [apply Permutation_sym, Permutation_middle | apply perm_skip; exact Pb].
      - apply MergeAbsMut; exact Hm. }
  unfold cancels in C; apply find_shr_loan_spec in C as [ah [v [at' Ea]]].
  destruct (IHfuel _ _ _ H) as [a' [b' [Pa [Pb Hm]]]].
  exists a', (VShrBor l t :: b'); split; [exact Pa | split].
  - eapply perm_trans; [apply Permutation_sym, Permutation_middle | apply perm_skip; exact Pb].
  - apply MergeAbsShared with (v := v); [| exact Hm].
    apply (Permutation_in _ Pa); rewrite Ea; apply in_or_app; right; left; reflexivity.
Qed.

Fixpoint val_eqb (a b : val) : bool :=
  match a, b with
  | VUnit, VUnit => true
  | VSymbolic t, VSymbolic u | VBot t, VBot u | VIgnored t, VIgnored u => ty_eqb t u
  | VPair a0 a1, VPair b0 b1 => val_eqb a0 b0 && val_eqb a1 b1
  | VLeft a0 t, VLeft b0 u => val_eqb a0 b0 && ty_eqb t u
  | VRight t a0, VRight u b0 => ty_eqb t u && val_eqb a0 b0
  | VMutLoan l t, VMutLoan m u => Nat.eqb l m && ty_eqb t u
  | VShrLoan l a0, VShrLoan m b0 => Nat.eqb l m && val_eqb a0 b0
  | VMutBor l a0, VMutBor m b0 => Nat.eqb l m && val_eqb a0 b0
  | VShrBor l t, VShrBor m u => Nat.eqb l m && ty_eqb t u
  | _, _ => false
  end.

Lemma val_eqb_spec (a b : val) : val_eqb a b = true -> a = b.
Proof.
  revert b; induction a; intros []; simpl; intro H; try discriminate.
  all: repeat match goal with
         | H : _ && _ = true |- _ => apply andb_true_iff in H as [? ?]
         | H : ty_eqb _ _ = true |- _ => apply ty_eqb_spec in H
         | H : Nat.eqb _ _ = true |- _ => apply Nat.eqb_eq in H
         end; subst; f_equal; auto.
Qed.

Fixpoint remove_first (x : val)(l : list val) : option (list val) :=
  match l with
  | [] => None
  | y :: r => if val_eqb x y then Some r else option_map (cons y) (remove_first x r)
  end.

Lemma remove_first_spec (x : val)(l r : list val) :
  remove_first x l = Some r -> Permutation l (x :: r).
Proof.
  revert r; induction l as [|y l IH]; intros r H; simpl in H; [discriminate|].
  destruct (val_eqb x y) eqn:E.
  1: apply val_eqb_spec in E; subst; injection H as <-; reflexivity.
  destruct (remove_first x l) as [r'|] eqn:R; [|discriminate].
  simpl in H; injection H as <-.
  eapply perm_trans; [apply perm_skip; exact (IH _ eq_refl) | apply perm_swap].
Qed.

Fixpoint perm_b (l1 l2 : list val) : bool :=
  match l1 with
  | [] => match l2 with [] => true | _ => false end
  | x :: r => match remove_first x l2 with Some l2' => perm_b r l2' | None => false end
  end.

Lemma perm_b_spec (l1 l2 : list val) : perm_b l1 l2 = true -> Permutation l1 l2.
Proof.
  revert l2; induction l1 as [|x l1 IH]; intros l2 H; simpl in H.
  1: destruct l2; [constructor | discriminate].
  destruct (remove_first x l2) as [r|] eqn:R; [|discriminate].
  eapply perm_trans; [apply perm_skip; exact (IH _ H) | apply Permutation_sym; exact (remove_first_spec _ _ _ R)].
Qed.

(** * Steps *)

Inductive step : Type :=
| SMove (x : var)(dp : direct_path)
| SSym (x : var)(dp : direct_path)
| SAnons
| SFront (i : nat)
| SMerge (j : nat)
| SDrop (k : nat)
| SPerm (a : region_abs)
| SRenameMut (k : nat)(l' : loc)
| SRenameShr (k : nat)(l' : loc).

Definition exec (s : step)(o : state) : option state :=
  let '{| vars := fr; anons := an; abs := ab |} := o in
  match s with
  | SMove x dp =>
      match dp_get dp (frame_get x fr) with
      | Some v =>
          if negb (has_outer_loan_b v) && negb (inside_b dp) && not_pair_b (ty_of v) then
            match dp_set dp (frame_get x fr) (VBot (ty_of v)) with
            | Some big' => Some (push_anon v {| vars := frame_set x big' fr; anons := an; abs := ab |})
            | None => None
            end
          else None
      | None => None
      end
  | SSym x dp =>
      match dp_get dp (frame_get x fr) with
      | Some v =>
          if no_locs_b v && forallb not_bot (val_subs v) && forallb not_ignored (val_subs v)
             && not_pair_b (ty_of v) then
            match dp_set dp (frame_get x fr) (VSymbolic (ty_of v)) with
            | Some big' => Some {| vars := frame_set x big' fr; anons := an; abs := ab |}
            | None => None
            end
          else None
      | None => None
      end
  | SAnons =>
      if forallb to_abs_ok an
      then Some {| vars := fr; anons := []; abs := fold_left (fun acc v => to_abs_fn v ++ acc) an ab |}
      else None
  | SFront i =>
      match pick i ab with
      | Some (h, a, t) => Some {| vars := fr; anons := an; abs := a :: h ++ t |}
      | None => None
      end
  | SMerge j =>
      match ab with
      | a0 :: rest =>
          match pick j rest with
          | Some (md, a1, tl) =>
              match merge_fn (length a1) a0 a1 with
              | Some a => Some {| vars := fr; anons := an; abs := a :: md ++ tl |}
              | None => None
              end
          | None => None
          end
      | [] => None
      end
  | SDrop k =>
      match ab with
      | a0 :: rest =>
          match pick k a0 with
          | Some (ah, VShrLoan l v, at') =>
              let o' := {| vars := fr; anons := an; abs := (ah ++ at') :: rest |} in
              if no_locs_b v && negb (existsb (Nat.eqb l) (state_locs o')) then Some o' else None
          | _ => None
          end
      | [] => None
      end
  | SPerm a =>
      match ab with
      | a0 :: rest => if perm_b a0 a then Some {| vars := fr; anons := an; abs := a :: rest |} else None
      | [] => None
      end
  | SRenameMut k l' =>
      match retv fr, ab with
      | VMutBor l v, a0 :: rest =>
          match pick k a0 with
          | Some (ah, VMutLoan l0 t, at') =>
              if Nat.eqb l l0 && ty_eqb (ty_of v) t
                 && negb (existsb (Nat.eqb l') (state_locs {| vars := fr; anons := an; abs := ab |}))
              then Some {| vars := frame_set RetVar (VMutBor l' v) fr; anons := an;
                           abs := (ah ++ VMutLoan l' t :: at') :: rest |}
              else None
          | _ => None
          end
      | _, _ => None
      end
  | SRenameShr k l' =>
      match retv fr, ab with
      | VShrBor l t, [a0] =>
          match pick k a0 with
          | Some (ah, VShrLoan l0 (VSymbolic t0), at') =>
              let o' := {| vars := frame_set RetVar (VShrBor l' t) fr; anons := an;
                           abs := [ah ++ VShrLoan l' (VSymbolic t) :: at'] |} in
              if Nat.eqb l l0 && ty_eqb t0 t
                 && negb (existsb (Nat.eqb l') (state_locs {| vars := fr; anons := an; abs := ab |}))
                 && negb (existsb (Nat.eqb l) (state_locs o'))
              then Some o' else None
          | _ => None
          end
      | _, _ => None
      end
  end.

Lemma frame_get_va (x : var)(fr : frame)(an : list val)(ab : list region_abs) :
  state_get_va (Var x) {| vars := fr; anons := an; abs := ab |} = Some (frame_get x fr).
Proof. reflexivity. Qed.

Lemma exec_sound (s : step)(o o' : state) : exec s o = Some o' -> le_sharp o o'.
Proof.
  destruct o as [fr an ab]; destruct s; simpl.
  (* SMove *)
  1:{ destruct (dp_get dp (frame_get x fr)) as [v|] eqn:G; [|discriminate].
      destruct (negb (has_outer_loan_b v) && negb (inside_b dp) && not_pair_b (ty_of v)) eqn:C; [|discriminate].
      destruct (dp_set dp (frame_get x fr) (VBot (ty_of v))) as [big'|] eqn:S; [|discriminate].
      intro H; injection H as <-.
      apply andb_true_iff in C as [C Hnp]; apply andb_true_iff in C as [Hol Hin].
      apply negb_true_iff in Hol, Hin.
      apply le_move_at with (fp := (Var x, dp)).
      1: exact (fp_applies_intro (Var x, dp) _ _ _ (frame_get_va x fr an ab) (proj2 (dp_get_applies _ _ _) G)).
      1: exact (state_updates_intro (Var x, dp) _ _ _ _ _ (frame_get_va x fr an ab) (proj2 (dp_set_updates _ _ _ _) S) (StateSetFrames _ _ _ _ _)).
      1: unfold has_outer_loan; rewrite Hol; discriminate.
      1: exact (inside_spec _ Hin).
      1: intros r i E; discriminate E.
      exact (not_pair_spec _ Hnp). }
  (* SSym *)
  1:{ destruct (dp_get dp (frame_get x fr)) as [v|] eqn:G; [|discriminate].
      destruct (no_locs_b v && forallb not_bot (val_subs v) && forallb not_ignored (val_subs v)
                && not_pair_b (ty_of v)) eqn:C; [|discriminate].
      destruct (dp_set dp (frame_get x fr) (VSymbolic (ty_of v))) as [big'|] eqn:S; [|discriminate].
      intro H; injection H as <-.
      apply andb_true_iff in C as [C Hnp]; apply andb_true_iff in C as [C Hni];
        apply andb_true_iff in C as [Hnl Hnb].
      apply le_symbolize_at with (fp := (Var x, dp)) (v := v).
      1: exact (fp_applies_intro (Var x, dp) _ _ _ (frame_get_va x fr an ab) (proj2 (dp_get_applies _ _ _) G)).
      1: exact (state_updates_intro (Var x, dp) _ _ _ _ _ (frame_get_va x fr an ab) (proj2 (dp_set_updates _ _ _ _) S) (StateSetFrames _ _ _ _ _)).
      1: exact (no_locs_b_spec _ Hnl).
      1: exact (no_bottoms_dec _ Hnb).
      1: exact (no_ignored_dec _ Hni).
      exact (not_pair_spec _ Hnp). }
  (* SAnons *)
  1:{ destruct (forallb to_abs_ok an) eqn:C; [|discriminate].
      intro H; injection H as <-; apply le_anons_abs_all; exact C. }
  (* SFront *)
  1:{ destruct (pick i ab) as [[[h a] t]|] eqn:P; [|discriminate].
      intro H; injection H as <-.
      apply pick_spec in P; subst ab.
      apply rt_step; apply LePermAbs; apply Permutation_sym; apply Permutation_middle. }
  (* SMerge *)
  1:{ destruct ab as [|a0 rest]; [discriminate|].
      destruct (pick j rest) as [[[md a1] tl]|] eqn:P; [|discriminate].
      destruct (merge_fn (length a1) a0 a1) as [a|] eqn:M; [|discriminate].
      intro H; injection H as <-.
      apply pick_spec in P; subst rest.
      eapply rt_trans; [apply rt_step; apply LePermAbs; apply perm_skip; apply Permutation_sym; apply Permutation_middle|].
      destruct (merge_fn_spec _ _ _ _ M) as [a0' [a1' [P0 [P1 Hm]]]].
      eapply rt_trans; [apply le_perm_two_heads; [exact P0 | exact P1] |].
      apply rt_step; exact (LeMergeAbs fr an (md ++ tl) a0' a1' a Hm). }
  (* SDrop *)
  1:{ destruct ab as [|a0 rest]; [discriminate|].
  destruct (pick k a0) as [[[ah e] at']|] eqn:P; [|discriminate].
  destruct e; try discriminate.
  destruct (no_locs_b e && negb (existsb (Nat.eqb l) (state_locs
              {| vars := fr; anons := an; abs := (ah ++ at') :: rest |}))) eqn:C; [|discriminate].
  intro H; injection H as <-.
  apply andb_true_iff in C as [Hnl Hf]; apply negb_true_iff in Hf.
  apply pick_spec in P; subst a0.
  exact (le_end_abs_loan fr an [] rest ah at' l e (no_locs_b_spec _ Hnl) (fresh_dec _ _ Hf)). }
  (* SPerm *)
  destruct ab as [|a0 rest]; [discriminate|].
  destruct (perm_b a0 a) eqn:P; [|discriminate].
  intro H; injection H as <-.
  1: apply rt_step; exact (LePermInAbs fr an a0 a rest (perm_b_spec _ _ P)).
  (* SRenameMut *)
  1:{ destruct (retv fr) eqn:R; try discriminate; destruct ab as [|a0 rest]; try discriminate.
      destruct (pick k a0) as [[[ah e] at']|] eqn:P; [|discriminate].
      destruct e; try discriminate.
      match goal with |- context [Nat.eqb ?l ?l0 && ty_eqb (ty_of ?v) ?t && _] =>
        destruct (Nat.eqb l l0 && ty_eqb (ty_of v) t && _) eqn:C; [|discriminate] end.
      intro H; injection H as <-.
      apply andb_true_iff in C as [C Hf]; apply andb_true_iff in C as [El Et].
      apply Nat.eqb_eq in El; apply ty_eqb_spec in Et; apply negb_true_iff in Hf; subst.
      apply pick_spec in P; subst a0.
      exact (le_rename_ret_mut fr an [] rest ah at' _ l' _ _ R eq_refl (fresh_dec _ _ Hf)). }
  (* SRenameShr *)
  destruct (retv fr) eqn:R; try discriminate; destruct ab as [|a0 [|? ?]]; try discriminate.
  destruct (pick k a0) as [[[ah e] at']|] eqn:P; [|discriminate].
  destruct e; try discriminate; destruct e; try discriminate.
  match goal with |- context [Nat.eqb ?l ?l0 && ty_eqb ?t0 ?t && _ && _] =>
    destruct (Nat.eqb l l0 && ty_eqb t0 t && _ && _) eqn:C; [|discriminate] end.
  intro H; injection H as <-.
  apply andb_true_iff in C as [C Hb]; apply andb_true_iff in C as [C Hf];
    apply andb_true_iff in C as [El Et].
  apply Nat.eqb_eq in El; apply ty_eqb_spec in Et; apply negb_true_iff in Hf, Hb; subst.
  apply pick_spec in P; subst a0.
  apply (le_rename_ret_shr fr an ah at' _ l' _ R (fresh_dec _ _ Hf)).
  rewrite <- app_assoc; exact (fresh_dec _ _ Hb).
Qed.

Fixpoint run (ss : list step)(o : state) : option state :=
  match ss with
  | [] => Some o
  | s :: ss' => match exec s o with Some o' => run ss' o' | None => None end
  end.

Lemma run_sound (ss : list step)(o o' : state) : run ss o = Some o' -> le_sharp o o'.
Proof.
  revert o; induction ss as [|s ss IH]; intros o H; simpl in H.
  1: injection H as <-; apply rt_refl.
  destruct (exec s o) as [o1|] eqn:E; [|discriminate].
  eapply rt_trans; [exact (exec_sound _ _ _ E) | exact (IH _ H)].
Qed.

Lemma exit_by_run (ss : list step)(o o1 : state) :
  run ss o = Some o1 -> exit_obligation o1 (RRet, o).
Proof. intro H; right; split; [reflexivity | exact (run_sound _ _ _ H)]. Qed.

(** * The planner *)

(* Leaves of [cur] that differ from [tgt]: a bottom in [tgt] is a move, a
   symbolic value a symbolization. *)
Fixpoint plan_leaves (x : var)(dp : direct_path)(cur tgt : val) : list step :=
  match cur, tgt with
  | VPair c0 c1, VPair t0 t1 =>
      plan_leaves x (dp ++ [PiProj 0]) c0 t0 ++ plan_leaves x (dp ++ [PiProj 1]) c1 t1
  | VMutBor _ c, VMutBor _ t => plan_leaves x (dp ++ [PiUnbor]) c t
  | _, _ =>
      if val_eqb cur tgt then []
      else match tgt with
           | VBot _ => [SMove x dp]
           | VSymbolic _ => [SSym x dp]
           | _ => []
           end
  end.

Definition bor_label (e : val) : option loc :=
  match e with VMutBor l _ | VShrBor l _ => Some l | _ => None end.

(* An abstraction whose borrows all cancel against the front one, or that
   has no borrow of a loan in the state. *)
Definition ready (o : state)(a0 a : region_abs) : bool :=
  forallb (fun e => match bor_label e with
                    | Some l => cancels a0 e || negb (existsb (Nat.eqb l) (state_locs
                                  {| vars := vars o; anons := anons o; abs := [a0] |}))
                    | None => true
                    end) a.

Fixpoint find_index {A : Type} (f : A -> bool)(l : list A) : option nat :=
  match l with
  | [] => None
  | x :: r => if f x then Some 0 else option_map S (find_index f r)
  end.

Fixpoint plan_merges (fuel : nat)(o : state) : list step :=
  match fuel, abs o with
  | S f, a0 :: (_ :: _) as rest =>
      let j := match find_index (ready o a0) rest with Some j => j | None => 0 end in
      match exec (SMerge j) o with
      | Some o' => SMerge j :: plan_merges f o'
      | None => []
      end
  | _, _ => []
  end.

(* A shared loan of the front abstraction that nothing borrows. *)
Fixpoint plan_drops (fuel : nat)(o : state) : list step :=
  match fuel, abs o with
  | S f, a0 :: _ =>
      let stale k := match exec (SDrop k) o with Some _ => true | None => false end in
      match find_index (fun '(k, _) => stale k) (combine (seq 0 (length a0)) a0) with
      | Some k =>
          match exec (SDrop k) o with
          | Some o' => SDrop k :: plan_drops f o'
          | None => []
          end
      | None => []
      end
  | _, _ => []
  end.

Fixpoint run_plan (ss : list step)(o : state) : state :=
  match ss with
  | [] => o
  | s :: ss' => match exec s o with Some o' => run_plan ss' o' | None => o end
  end.

Definition plan (o o1 : state) : list step :=
  let fr := vars o in
  let fr1 := vars o1 in
  let moves := plan_leaves InVar [] (inv fr) (inv fr1)
               ++ plan_leaves LocVar [] (locv fr) (locv fr1)
               ++ plan_leaves RetVar [] (retv fr) (retv fr1) in
  let o_a := run_plan (moves ++ [SAnons]) o in
  let front := [SFront (length (abs o_a) - 1)] in
  let o_f := run_plan front o_a in
  let merges := plan_merges (length (abs o_f)) o_f in
  let o_m := run_plan merges o_f in
  let drops := plan_drops (length (concat (abs o_m))) o_m in
  let o_r0 := run_plan drops o_m in
  let rename :=
    match retv (vars o_r0), retv fr1, abs o_r0 with
    | VMutBor l _, VMutBor l' _, a0 :: _ =>
        if Nat.eqb l l' then [] else
        match find_index (fun e => match e with VMutLoan m _ => Nat.eqb l m | _ => false end) a0 with
        | Some k => [SRenameMut k l'] | None => [] end
    | VShrBor l _, VShrBor l' _, a0 :: _ =>
        if Nat.eqb l l' then [] else
        match find_index (fun e => match e with VShrLoan m _ => Nat.eqb l m | _ => false end) a0 with
        | Some k => [SRenameShr k l'] | None => [] end
    | _, _, _ => []
    end in
  let o_d := run_plan rename o_r0 in
  let perm := match abs o_d, abs o1 with
              | a0 :: _, a1 :: _ => if perm_b a0 a1 then [SPerm a1] else []
              | _, _ => []
              end in
  moves ++ [SAnons] ++ front ++ merges ++ drops ++ rename ++ perm.

(** An exit closes when the planned steps reach the signature's state.
    [vm_compute] shares subterms, so the literal states the [k_] tactics
    build do not blow up. *)
(* The step of [ss] that [run] stops at, its index and the state before it. *)
Fixpoint first_failing (ss : list step)(o : state)(i : nat) : option (nat * step * state) :=
  match ss with
  | [] => None
  | s :: r => match exec s o with Some o' => first_failing r o' (S i) | None => Some (i, s, o) end
  end.

Ltac exit_solve :=
  lazymatch goal with
  | |- exit_obligation ?o1 (RRet, ?o) =>
      let ss := eval vm_compute in (plan o o1) in
      let r := eval vm_compute in (run ss o) in
      lazymatch r with
      | None =>
          let k := eval vm_compute in (first_failing ss o 0) in
          lazymatch k with
          | Some (?i, ?st, ?ob) =>
              fail "exit_solve: exec of step" i "of plan" ss ", namely" st ", is None on the state" ob
          end
      | Some ?o' =>
          tryif (apply (exit_by_run ss); vm_compute; reflexivity) then idtac
          else let o1' := eval vm_compute in o1 in
               fail "exit_solve: run of plan" ss "is Some" o' "and exit_by_run needs Some" o1'
      end
  | |- exit_obligation _ (RPanic, _) => apply exit_panic
  end.
