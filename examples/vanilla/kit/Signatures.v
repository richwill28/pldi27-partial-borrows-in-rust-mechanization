(*! The signature part of [borrow_checks] decided by computation.

    [init_extern_b] and [proj_output_b] check the abstraction and value a
    signature gives to a type; [ext_gen] and [out_gen] build the canonical
    ones, numbering labels from a start.  The intro tactics come in three
    strengths, each proving the signature facts by computation:

      check_intro                          every value computed from the types
      check_intro_ret vo ao                the return value and its loans given
      check_intro_using ae v ao vo ao      every value given

    and likewise [stub_intro], [stub_intro_ret], [stub_intro_using] for a
    function whose body only panics.  [borrow_checks_intro] stays the fully
    manual way in. *)

Require Import Mechanization.semantics.vanilla.symbolic.data.State.
Require Import Mechanization.semantics.vanilla.symbolic.data.Values.
Require Import Mechanization.proofs.vanilla.symbolic.operations.ValueOperations.
Require Import Mechanization.semantics.vanilla.symbolic.SymbolicSemantics.
Require Import Mechanization.examples.vanilla.kit.CheckKit.
Require Import Mechanization.proofs.vanilla.symbolic.PathAccess.
Require Import Mechanization.examples.vanilla.kit.ExitSolver.
Require Import Mechanization.syntax.vanilla.Syntax Mechanization.semantics.common.operations.CommonOperations Mechanization.semantics.vanilla.common.operations.VanillaOperations.
Require Import Mechanization.semantics.common.data.Base Mechanization.proofs.common.lib Mechanization.proofs.common.operations.CommonOperations.

From Stdlib Require Import List Bool Arith.
Import ListNotations.

Fixpoint count_refs (t : ty) : nat :=
  match t with
  | TRef _ _ => 1
  | TPair t0 t1 => count_refs t0 + count_refs t1
  | _ => 0
  end.

Fixpoint init_extern_b (t : ty)(a : region_abs) : bool :=
  if negb (contains_ref t) then match a with [] => true | _ => false end else
  match t with
  | TRef TMut t' =>
      negb (contains_ref t') &&
      match a with [VMutBor _ (VIgnored t'')] => ty_eqb t' t'' | _ => false end
  | TRef TShr t' =>
      negb (contains_ref t') &&
      match a with [VShrBor _ t''] => ty_eqb t' t'' | _ => false end
  | TPair t0 t1 =>
      let k := count_refs t0 in
      init_extern_b t0 (firstn k a) && init_extern_b t1 (skipn k a)
      && disjointb (abs_locs (firstn k a)) (abs_locs (skipn k a))
  | _ => false
  end.

Lemma not_ref_spec (t : ty) : negb (contains_ref t) = true -> contains_ref t = false.
Proof. apply negb_true_iff. Qed.

Lemma init_extern_b_spec (t : ty)(a : region_abs) : init_extern_b t a = true -> init_extern t a.
Proof.
  revert a; induction t; intros a H; simpl in H.
  2: destruct a; [|discriminate]; apply InitExternSymbolic; apply not_ref_spec; reflexivity.
  2,3: destruct (contains_ref t1 || contains_ref t2) eqn:N0; simpl in H;
         [| destruct a; [|discriminate]; apply InitExternSymbolic; apply not_ref_spec; simpl; rewrite N0; reflexivity].
  1:{ destruct t.
      1: apply andb_true_iff in H as [N' H];
           destruct a as [|[] [|]]; try discriminate; destruct v; try discriminate;
           apply ty_eqb_spec in H; subst; apply InitExternMut; exact (not_ref_spec _ N').
      apply andb_true_iff in H as [N' H];
        destruct a as [|[] [|]]; try discriminate;
        apply ty_eqb_spec in H; subst; apply InitExternShared; exact (not_ref_spec _ N'). }
  1:{ apply andb_true_iff in H as [H Hd]; apply andb_true_iff in H as [H0 H1].
      rewrite <- (firstn_skipn (count_refs t1) a).
      apply InitExternPair.
      1: exact N0.
      1: exact (IHt1 _ H0).
      1: exact (IHt2 _ H1).
      apply abs_disjoint_dec; exact Hd. }
  discriminate.
Qed.

Fixpoint proj_output_b (t : ty)(v : val)(a : region_abs) : bool :=
  if negb (contains_ref t) then
    match a with [] => val_eqb v (sym_of t) | _ => false end
  else
  match t, v with
  | TRef TMut t', VMutBor l w =>
      negb (contains_ref t') && val_eqb w (sym_of t') &&
      match a with [VMutLoan l' t''] => Nat.eqb l l' && ty_eqb t' t'' | _ => false end
  | TRef TShr t', VShrBor l t'' =>
      negb (contains_ref t') && ty_eqb t' t'' &&
      match a with [VShrLoan l' w] => Nat.eqb l l' && val_eqb w (sym_of t') | _ => false end
  | TPair t0 t1, VPair v0 v1 =>
      let k := count_refs t0 in
      proj_output_b t0 v0 (firstn k a) && proj_output_b t1 v1 (skipn k a)
      && disjointb (out_locs v0 (firstn k a)) (out_locs v1 (skipn k a))
  | _, _ => false
  end.

Lemma proj_output_b_spec (t : ty)(v : val)(a : region_abs) :
  proj_output_b t v a = true -> proj_output t v a.
Proof.
  revert v a; induction t; intros v a H; simpl in H.
  2: destruct a; [|discriminate]; apply val_eqb_spec in H; subst;
       apply ProjOutputSymbolic; apply not_ref_spec; reflexivity.
  2,3: destruct (contains_ref t1 || contains_ref t2) eqn:N0; simpl in H;
         [| destruct a; [|discriminate]; apply val_eqb_spec in H; subst;
            apply ProjOutputSymbolic; apply not_ref_spec; simpl; rewrite N0; reflexivity].
  1:{ destruct t.
      1:{ destruct v; try discriminate.
          apply andb_true_iff in H as [H Ha]; apply andb_true_iff in H as [N' Hw].
          apply val_eqb_spec in Hw; subst.
          destruct a as [|[] [|]]; try discriminate.
          apply andb_true_iff in Ha as [El Et]; apply Nat.eqb_eq in El; apply ty_eqb_spec in Et; subst.
          apply ProjOutputMut; exact (not_ref_spec _ N'). }
      destruct v; try discriminate.
      apply andb_true_iff in H as [H Ha]; apply andb_true_iff in H as [N' Et].
      apply ty_eqb_spec in Et; subst.
      destruct a as [|[] [|]]; try discriminate.
      apply andb_true_iff in Ha as [El Hw]; apply Nat.eqb_eq in El; apply val_eqb_spec in Hw; subst.
      apply ProjOutputShared; exact (not_ref_spec _ N'). }
  1:{ destruct v; try discriminate.
      apply andb_true_iff in H as [H Hd]; apply andb_true_iff in H as [H0 H1].
      rewrite <- (firstn_skipn (count_refs t1) a).
      apply ProjOutputPair.
      1: exact N0.
      1: exact (IHt1 _ _ H0).
      1: exact (IHt2 _ _ H1).
      apply val_abs_disjoint_dec; exact Hd. }
  discriminate.
Qed.

Definition sig_ok (f : fndecl)(a_ext a_out a_out' : region_abs)(v v_out : val) : bool :=
  init_extern_b (arg f) a_ext && proj_output_b (arg f) v a_out
  && disjointb (abs_locs a_ext) (out_locs v a_out)
  && proj_output_b (ret f) v_out a_out' && disjointb (abs_locs a_ext) (out_locs v_out a_out').

Lemma borrow_checks_by (pr : program)(f : fndecl)
  (a_ext a_out a_out' : region_abs)(v v_out : val)(R : list (res * state)) :
  sig_ok f a_ext a_out a_out' v v_out = true ->
  stmt_evals pr
    {| vars := {| inv := v; locv := bot_of (local f); retv := bot_of (ret f) |};
       anons := []; abs := [a_ext ++ a_out] |}
    (body f) R ->
  Forall (exit_obligation
           {| vars := {| inv := bot_of (arg f); locv := bot_of (local f); retv := v_out |};
              anons := []; abs := [a_ext ++ a_out'] |}) R ->
  borrow_checks pr f.
Proof.
  unfold sig_ok; intros H Hev HF.
  apply andb_true_iff in H as [H Hd'];
  apply andb_true_iff in H as [H Hp'];
  apply andb_true_iff in H as [H Hd];
  apply andb_true_iff in H as [He Hp].
  exact (borrow_checks_intro pr f a_ext a_out a_out' v v_out R (init_extern_b_spec _ _ He)
           (proj_output_b_spec _ _ _ Hp) Hd (proj_output_b_spec _ _ _ Hp') Hd' Hev HF).
Qed.

Lemma stub_checks_by (pr : program)(f : fndecl)(a_ext a_out a_out' : region_abs)(v v_out : val) :
  body f = SPanic -> sig_ok f a_ext a_out a_out' v v_out = true -> borrow_checks pr f.
Proof.
  intros Hb H; eapply borrow_checks_by; [exact H | rewrite Hb; apply EPanic |].
  apply Forall_cons; [apply exit_panic | apply Forall_nil].
Qed.

(** * Canonical signature values *)

Fixpoint ext_gen (t : ty)(n : nat) : region_abs * nat :=
  if negb (contains_ref t) then ([], n) else
  match t with
  | TRef TMut t' => ([VMutBor n (VIgnored t')], S n)
  | TRef TShr t' => ([VShrBor n t'], S n)
  | TPair t0 t1 =>
      let '(a0, n0) := ext_gen t0 n in
      let '(a1, n1) := ext_gen t1 n0 in
      (a0 ++ a1, n1)
  | _ => ([], n)
  end.

Fixpoint out_gen (t : ty)(n : nat) : val * region_abs * nat :=
  if negb (contains_ref t) then (sym_of t, [], n) else
  match t with
  | TRef TMut t' => (VMutBor n (sym_of t'), [VMutLoan n t'], S n)
  | TRef TShr t' => (VShrBor n t', [VShrLoan n (sym_of t')], S n)
  | TPair t0 t1 =>
      let '(v0, a0, n0) := out_gen t0 n in
      let '(v1, a1, n1) := out_gen t1 n0 in
      (VPair v0 v1, a0 ++ a1, n1)
  | _ => (sym_of t, [], n)
  end.

(* Labels: the caller's borrows first, then the argument's loans, then the
   returned ones. *)
Definition sig_default (f : fndecl) : region_abs * val * region_abs * val * region_abs :=
  let '(ae, n0) := ext_gen (arg f) 0 in
  let '(v, ao, n1) := out_gen (arg f) n0 in
  let '(vo, ao', _) := out_gen (ret f) n1 in
  (ae, v, ao, vo, ao').

Ltac sig_report f ae v ao vo ao' :=
  let n := eval vm_compute in (name f) in
  let ta := eval vm_compute in (arg f) in
  let tr := eval vm_compute in (ret f) in
  let b := eval vm_compute in
    (init_extern_b (arg f) ae, proj_output_b (arg f) v ao,
     disjointb (abs_locs ae) (out_locs v ao),
     proj_output_b (ret f) vo ao', disjointb (abs_locs ae) (out_locs vo ao')) in
  lazymatch b with
  | (false, _, _, _, _) => fail "sig_ok" n ": init_extern_b" ta ae "= false"
  | (_, false, _, _, _) => fail "sig_ok" n ": proj_output_b" ta v ao "= false"
  | (_, _, false, _, _) => fail "sig_ok" n ": disjointb (abs_locs" ae ") (out_locs" v ao ") = false"
  | (_, _, _, false, _) => fail "sig_ok" n ": proj_output_b" tr vo ao' "= false"
  | (_, _, _, _, false) => fail "sig_ok" n ": disjointb (abs_locs" ae ") (out_locs" vo ao' ") = false"
  end.

Ltac check_intro_using ae v ao vo ao' :=
  lazymatch goal with
  | |- borrow_checks _ ?f =>
      eapply (borrow_checks_by _ _ ae ao ao' v vo);
      [tryif (vm_compute; reflexivity) then idtac else sig_report f ae v ao vo ao' | |]
  end.

Ltac check_intro_ret vo ao' :=
  match goal with
  | |- borrow_checks _ ?f =>
      let d := eval vm_compute in (sig_default f) in
      match d with (?ae, ?v, ?ao, _, _) => check_intro_using ae v ao vo ao' end
  end.

Ltac check_intro :=
  lazymatch goal with
  | |- borrow_checks _ ?f =>
      let d := eval vm_compute in (sig_default f) in
      match d with (?ae, ?v, ?ao, ?vo, ?ao') => check_intro_using ae v ao vo ao' end
  end.

Ltac stub_intro_using ae v ao vo ao' :=
  apply (stub_checks_by _ _ ae ao ao' v vo); [reflexivity | vm_compute; reflexivity].

Ltac stub_intro :=
  match goal with
  | |- borrow_checks _ ?f =>
      let d := eval vm_compute in (sig_default f) in
      match d with (?ae, ?v, ?ao, ?vo, ?ao') => stub_intro_using ae v ao vo ao' end
  end.
