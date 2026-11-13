(*! Building blocks for borrow checking a concrete program.

    [borrow_checks pr f] is a chain of existentials over derivations.  The
    lemmas here package the shapes those derivations take on a state written
    as a literal record, so that a check is a sequence of block applications:

      borrow_checks_intro          the signature and the body run
        eval_seq_unit / eval_assign_var / eval_match_sym_var ...
      exit_ret                     the two drops and the bound
        le_anon_to_abs, le_cancel_mut, le_symbolize_var, le_rename_ret_mut ...

    Freshness and disjointness conditions are decided by computation:
    [val_locs] lists the locations of a value, and each side condition
    reduces to [disjointb _ _ = true] or [existsb _ _ = false].

    The [k_] tactics at the end run one statement each on a literal state
    and take only what cannot be read off it: fresh labels, the value a call
    returns, the places of a reorganisation.  A check is then

      borrow_checks_intro ...; k_assign_lit; k_borrow_mut 1; k_call Hf v_out;
      k_end_abs 0; k_end_mut_bor (at_ (Var RetVar)) (at_ (Anon 0)); ...; k_ret;
      exits; exit_std; ...; apply rt_refl.

    See [examples/CallChoose.v]. *)

From Stdlib Require Import Relations.Relation_Operators.
Require Import Mechanization.semantics.vanilla.symbolic.data.State.
Require Import Mechanization.semantics.vanilla.symbolic.data.Values.
Require Import Mechanization.proofs.vanilla.symbolic.operations.ValueOperations.
Require Import Mechanization.semantics.vanilla.symbolic.SymbolicSemantics.
Require Import Mechanization.syntax.vanilla.Syntax Mechanization.semantics.common.operations.CommonOperations Mechanization.semantics.vanilla.common.operations.VanillaOperations.
Require Import Mechanization.semantics.common.data.Base Mechanization.proofs.common.lib Mechanization.proofs.common.operations.CommonOperations.

Require Export Mechanization.proofs.vanilla.symbolic.Decide.
From Stdlib Require Import List Bool Arith Lia Permutation Btauto.
Require Import Mechanization.semantics.vanilla.common.operations.VanillaOperations.
Require Import Mechanization.proofs.vanilla.symbolic.SymbolicSemantics.
Require Mechanization.proofs.vanilla.symbolic.SymbolicSemantics.
Import ListNotations.

Ltac side :=
  solve [ discriminate | reflexivity
        | apply no_locs_dec; reflexivity
        | apply no_bottoms_dec; reflexivity
        | apply no_ignored_dec; reflexivity
        | apply no_loans_dec; reflexivity
        | apply no_mut_loans_dec; reflexivity
        | apply no_borrows_dec; reflexivity
        | apply fresh_dec; reflexivity
        | apply no_shr_bor_dec; reflexivity
        | repeat constructor ].

(** * Places in a literal state *)

Lemma place_address_var (o : state)(x : var)(k : mode) :
  place_address o (PNil, x) k (Var x, []).
Proof. exists (state_get x o); split; [reflexivity | constructor]. Qed.

Lemma place_address_var_proj0 (o : state)(x : var)(k : mode)(v0 v1 : val) :
  state_get x o = VPair v0 v1 ->
  place_address o (PProj 0 PNil, x) k (Var x, [PiProj 0]).
Proof.
  intro H; exists (VPair v0 v1); split; [exact H|].
  apply PAProjPairLeft; constructor.
Qed.

Lemma place_address_var_proj1 (o : state)(x : var)(k : mode)(v0 v1 : val) :
  state_get x o = VPair v0 v1 ->
  place_address o (PProj 1 PNil, x) k (Var x, [PiProj 1]).
Proof.
  intro H; exists (VPair v0 v1); split; [exact H|].
  apply PAProjPairRight; constructor.
Qed.

Lemma state_set_va_var (o : state)(x : var)(w : val) :
  state_set_va (Var x) w o (state_set x w o).
Proof. destruct o; apply StateSetFrames. Qed.

Lemma state_updates_var (o : state)(x : var)(w : val)(t : ty) :
  val_ty (state_get x o) t -> val_ty w t ->
  state_updates (Var x, []) o w (state_set x w o).
Proof.
  intros H0 H1; exists (state_get x o), w; split; [reflexivity|]; split.
  1: apply VBase; unfold val_ty in *; congruence.
  apply state_set_va_var.
Qed.

Lemma state_updates_var_proj0 (o : state)(x : var)(v0 v1 w : val)(t : ty) :
  state_get x o = VPair v0 v1 -> val_ty v0 t -> val_ty w t ->
  state_updates (Var x, [PiProj 0]) o w (state_set x (VPair w v1) o).
Proof.
  intros H H0 H1; exists (VPair v0 v1), (VPair w v1); split.
  1: simpl; rewrite <- H; reflexivity.
  split; [apply VPairLeft; apply VBase; unfold val_ty in *; congruence | apply state_set_va_var].
Qed.

Lemma state_updates_var_proj1 (o : state)(x : var)(v0 v1 w : val)(t : ty) :
  state_get x o = VPair v0 v1 -> val_ty v1 t -> val_ty w t ->
  state_updates (Var x, [PiProj 1]) o w (state_set x (VPair v0 w) o).
Proof.
  intros H H0 H1; exists (VPair v0 v1), (VPair v0 w); split.
  1: simpl; rewrite <- H; reflexivity.
  split; [apply VPairRight; apply VBase; unfold val_ty in *; congruence | apply state_set_va_var].
Qed.

Lemma place_address_var_deref (o : state)(x : var)(k : mode)(l : loc)(v : val) :
  k <> MMove ->
  state_get x o = VMutBor l v ->
  place_address o (PDeref PNil, x) k (Var x, [PiUnbor]).
Proof.
  intros Hk H; exists (VMutBor l v); split; [exact H|].
  apply PADerefMutBor; [exact Hk | constructor].
Qed.

Lemma state_updates_var_deref (o : state)(x : var)(l : loc)(v w : val)(t : ty) :
  state_get x o = VMutBor l v -> val_ty v t -> val_ty w t ->
  state_updates (Var x, [PiUnbor]) o w (state_set x (VMutBor l w) o).
Proof.
  intros H H0 H1; exists (VMutBor l v), (VMutBor l w); split.
  1: simpl; rewrite <- H; reflexivity.
  split; [apply VUnbor; apply VBase; unfold val_ty in *; congruence | apply state_set_va_var].
Qed.

Lemma fp_applies_var (o : state)(x : var) : fp_applies (Var x, []) o (state_get x o).
Proof. exists (state_get x o); split; [reflexivity | constructor]. Qed.

Lemma read_write_at (o o' : state)(p : place)(k : mode)(pi : full_path)(v w : val) :
  place_address o p k pi -> fp_applies pi o v -> state_updates pi o w o' ->
  read_write o p k v w o'.
Proof. intros; exists pi; split; [split|]; assumption. Qed.

Lemma place_address_intro (o : state)(p : place)(k : mode)(pi : full_path) :
  place_address_aux o (Var (snd p), []) (state_get (snd p) o) (fst p) k pi ->
  place_address o p k pi.
Proof. intro H; exists (state_get (snd p) o); split; [reflexivity | exact H]. Qed.

Lemma fp_applies_intro (fp : full_path)(o : state)(bigv v : val) :
  state_get_va (fst fp) o = Some bigv -> dp_applies (snd fp) bigv v -> fp_applies fp o v.
Proof. intros; exists bigv; split; assumption. Qed.

Lemma state_updates_intro (fp : full_path)(o o' : state)(w bigv bigv' : val) :
  state_get_va (fst fp) o = Some bigv ->
  val_updates (snd fp) bigv w bigv' ->
  state_set_va (fst fp) bigv' o o' ->
  state_updates fp o w o'.
Proof. intros; exists bigv, bigv'; split; [|split]; assumption. Qed.

Lemma state_get_set_other (o : state)(x y : var)(w : val) :
  x <> y -> state_get x (state_set y w o) = state_get x o.
Proof. destruct x, y; simpl; congruence. Qed.

(** * Statements *)

Lemma eval_seq_unit (pr : program)(o o' : state)(s0 s1 : stmt)(R : list (res * state)) :
  stmt_evals pr o s0 [(RUnit, o')] ->
  stmt_evals pr o' s1 R ->
  stmt_evals pr o (SSeq s0 s1) R.
Proof.
  intros H0 H1.
  replace R with (concat [R] ++ non_unit [(RUnit, o')])
    by (simpl; rewrite !app_nil_r; reflexivity).
  eapply ESeq; [exact H0 | econstructor; [econstructor | exact H1]].
Qed.

Lemma eval_seq_stop (pr : program)(o o' : state)(s0 s1 : stmt)(tag : res) :
  tag <> RUnit ->
  stmt_evals pr o s0 [(tag, o')] ->
  stmt_evals pr o (SSeq s0 s1) [(tag, o')].
Proof.
  intros Hne H.
  replace [(tag, o')] with (concat [] ++ non_unit [(tag, o')]).
  2: destruct tag; [reflexivity | reflexivity | exfalso; apply Hne; reflexivity].
  eapply ESeq; [exact H|].
  destruct tag; [constructor | constructor | exfalso; apply Hne; reflexivity].
Qed.

Lemma assign_var (o : state)(x : var)(v : val)(t : ty) :
  val_ty (state_get x o) t -> val_ty v t ->
  ~ has_outer_loan (state_get x o) ->
  assign_val_evals o (PNil, x) v (push_anon (state_get x o) (state_set x v o)).
Proof.
  intros; apply AssignValEvals; [|assumption].
  eapply read_write_at; [apply place_address_var | apply fp_applies_var |].
  apply state_updates_var with (t := t); assumption.
Qed.

Lemma eval_assign_unit (pr : program)(o : state)(x : var) :
  val_ty (state_get x o) TUnit ->
  ~ has_outer_loan (state_get x o) ->
  stmt_evals pr o (SAssign (PNil, x) (RvOp OpUnit))
    [(RUnit, push_anon (state_get x o) (state_set x VUnit o))].
Proof.
  intros; apply EAssign; eapply AssignEvals; [apply EOp; apply EUnit|].
  apply assign_var with (t := TUnit); [assumption | constructor | assumption].
Qed.

Lemma eval_assign_unit_deref (pr : program)(o : state)(x : var)(l : loc)(v : val) :
  state_get x o = VMutBor l v -> val_ty v TUnit -> ~ has_outer_loan v ->
  stmt_evals pr o (SAssign (PDeref PNil, x) (RvOp OpUnit))
    [(RUnit, push_anon v (state_set x (VMutBor l VUnit) o))].
Proof.
  intros H Hty Hol; apply EAssign; eapply AssignEvals; [apply EOp; apply EUnit|].
  apply AssignValEvals; [|exact Hol].
  eapply read_write_at; [eapply place_address_var_deref; [discriminate | exact H] | |].
  1: exists (VMutBor l v); split; [simpl; rewrite <- H; reflexivity | apply DPUnbor; constructor].
  apply state_updates_var_deref with (t := TUnit) (v := v); [exact H | exact Hty | constructor].
Qed.

Lemma move_var (o : state)(y : var)(t : ty) :
  val_ty (state_get y o) t -> no_bottoms (state_get y o) -> no_loans (state_get y o) ->
  op_evals o (OpMove (PNil, y)) (state_get y o) (state_set y (bot_of t) o).
Proof.
  intros Hty Hb Hl; unfold val_ty in Hty; subst t.
  eapply EMove; [| assumption | assumption].
  eapply read_write_at; [apply place_address_var | apply fp_applies_var |].
  apply state_updates_var with (t := ty_of (state_get y o)); [reflexivity | apply ty_of_bot_of].
Qed.

Lemma eval_assign_move_var (pr : program)(o : state)(x y : var)(t : ty) :
  x <> y ->
  val_ty (state_get y o) t -> no_bottoms (state_get y o) -> no_loans (state_get y o) ->
  val_ty (state_get x o) t -> ~ has_outer_loan (state_get x o) ->
  stmt_evals pr o (SAssign (PNil, x) (RvOp (OpMove (PNil, y))))
    [(RUnit, push_anon (state_get x o) (state_set x (state_get y o) (state_set y (bot_of t) o)))].
Proof.
  intros Hne Hty Hb Hl Htx Hol.
  apply EAssign; eapply AssignEvals; [apply EOp; apply move_var with (t := t); assumption|].
  rewrite <- (state_get_set_other o x y (bot_of t) Hne) in Htx, Hol.
  rewrite <- (state_get_set_other o x y (bot_of t) Hne).
  apply assign_var with (t := t); assumption.
Qed.

(** A move out of an arbitrary place into a variable. *)
Lemma eval_assign_move_at (pr : program)(o o' : state)(x : var)(p : place)
  (pi : full_path)(v : val)(t : ty) :
  place_address o p MMove pi -> fp_applies pi o v -> state_updates pi o (bot_of t) o' ->
  val_ty v t -> no_bottoms v -> no_loans v ->
  val_ty (state_get x o') t -> ~ has_outer_loan (state_get x o') ->
  stmt_evals pr o (SAssign (PNil, x) (RvOp (OpMove p)))
    [(RUnit, push_anon (state_get x o') (state_set x v o'))].
Proof.
  intros Hpa Hfp Hup Hty Hb Hl Htx Hol.
  apply EAssign; eapply AssignEvals.
  1:{ apply EOp; unfold val_ty in Hty; subst t.
      eapply EMove; [eapply read_write_at; eassumption | assumption | assumption]. }
  apply assign_var with (t := t); assumption.
Qed.

(** [x := &mut *y], a reborrow through the mutable borrow held by [y]. *)
Lemma eval_assign_refmut_deref (pr : program)(o : state)(x y : var)(l0 l : loc)(v : val)(t : ty) :
  x <> y ->
  state_get y o = VMutBor l0 v ->
  val_ty v t -> no_bottoms v -> no_loans v ->
  ~ state_contains_loc l o ->
  val_ty (state_get x o) (TRef TMut t) -> ~ has_outer_loan (state_get x o) ->
  stmt_evals pr o (SAssign (PNil, x) (RvRefMut (PDeref PNil, y)))
    [(RUnit, push_anon (state_get x o)
               (state_set x (VMutBor l v) (state_set y (VMutBor l0 (VMutLoan l t)) o)))].
Proof.
  intros Hne Hy Hty Hb Hl Hf Htx Hol; unfold val_ty in Hty; subst t.
  apply EAssign; eapply AssignEvals.
  1:{ apply EMutBorrow with (v := v) (l := l).
      1:{ eapply read_write_at; [eapply place_address_var_deref; [discriminate | exact Hy] | |].
          1: eapply fp_applies_intro with (bigv := VMutBor l0 v);
               [simpl; rewrite <- Hy; reflexivity | apply DPUnbor; constructor].
          apply state_updates_var_deref with (t := ty_of v) (v := v); [exact Hy | reflexivity | reflexivity]. }
      1: exact Hb.
      1: exact Hl.
      exact Hf. }
  rewrite <- (state_get_set_other o x y (VMutBor l0 (VMutLoan l (ty_of v))) Hne) in Htx, Hol.
  rewrite <- (state_get_set_other o x y (VMutBor l0 (VMutLoan l (ty_of v))) Hne).
  apply assign_var with (t := TRef TMut (ty_of v)); [assumption | reflexivity | assumption].
Qed.

(** [x := &y], a shared borrow of the owned symbolic value held by [y]. *)
Lemma eval_assign_refshr_var_sym (pr : program)(o : state)(x y : var)(l : loc)(t : ty) :
  x <> y ->
  state_get y o = VSymbolic t ->
  ~ state_contains_loc l o ->
  val_ty (state_get x o) (TRef TShr t) -> ~ has_outer_loan (state_get x o) ->
  stmt_evals pr o (SAssign (PNil, x) (RvRefShr (PNil, y)))
    [(RUnit, push_anon (state_get x o)
               (state_set x (VShrBor l t) (state_set y (VShrLoan l (VSymbolic t)) o)))].
Proof.
  intros Hne Hy Hf Htx Hol.
  apply EAssign; eapply AssignEvals.
  1:{ change (VShrBor l t) with (VShrBor l (ty_of (VSymbolic t))).
      apply EShrBorrow with (v := VSymbolic t) (l := l) (pi := (Var y, [])); simpl.
      1: split; [apply place_address_var | rewrite <- Hy; apply fp_applies_var].
      1: apply no_bottoms_dec; reflexivity.
      1: apply no_mut_loans_dec; reflexivity.
      apply ShrBorrowWrap; [intros ? ?; discriminate | intros ? ?; discriminate | exact Hf |].
      apply state_updates_var with (t := t); [rewrite Hy; constructor | constructor; constructor]. }
  rewrite <- (state_get_set_other o x y (VShrLoan l (VSymbolic t)) Hne) in Htx, Hol.
  rewrite <- (state_get_set_other o x y (VShrLoan l (VSymbolic t)) Hne).
  apply assign_var with (t := TRef TShr t); [assumption | constructor | assumption].
Qed.

(** [x := fname(move y)].  Only [fd]'s signature is used. *)
Lemma eval_call_move_var (pr : program)(o : state)(x y : var)(fname : fn)(fd : fndecl)
  (a_in a_outs : region_abs)(v_out : val) :
  x <> y ->
  In (fname, fd) pr -> name fd = fname ->
  val_ty (state_get y o) (arg fd) -> no_bottoms (state_get y o) -> no_loans (state_get y o) ->
  proj_input (state_get y o) a_in ->
  proj_output (ret fd) v_out a_outs ->
  disjointb (out_locs v_out a_outs) (state_locs o) = true ->
  val_ty (state_get x o) (ret fd) -> ~ has_outer_loan (state_get x o) ->
  stmt_evals pr o (SCall (PNil, x) fname (OpMove (PNil, y)))
    [(RUnit, push_anon (state_get x o)
               (state_set x v_out (push_abs (a_in ++ a_outs) (state_set y (bot_of (arg fd)) o))))].
Proof.
  intros Hne Hin Hname Hty Hb Hl Hpi Hpo Hfr Htx Hol.
  apply ECall; unfold call_evals.
  exists (arg fd), (local fd), (ret fd), (body fd); split.
  1: destruct fd; simpl in *; subst; exact Hin.
  exists (state_get y o), (state_set y (bot_of (arg fd)) o); split.
  1: apply move_var with (t := arg fd); assumption.
  split; [exact Hty|].
  exists (a_in ++ a_outs), v_out; split.
  1:{ apply InstSig; [exact Hpi | exact Hpo |].
      intros l Ho Hs; apply out_locs_spec in Ho; apply state_locs_spec in Hs.
      exact (proj1 (disjointb_spec _ _) Hfr _ Ho Hs). }
  rewrite <- (state_get_set_other o x y (bot_of (arg fd)) Hne) in Htx, Hol.
  rewrite <- (state_get_set_other o x y (bot_of (arg fd)) Hne).
  change (state_get x (state_set y (bot_of (arg fd)) o))
    with (state_get x (push_abs (a_in ++ a_outs) (state_set y (bot_of (arg fd)) o))).
  apply assign_var with (t := ret fd);
    [assumption | apply Mechanization.proofs.vanilla.symbolic.SymbolicSemantics.proj_output_ty with (a := a_outs); exact Hpo | assumption].
Qed.

(** * Reorganisation steps on a literal state *)

Lemma shr_loan_at_var (o : state)(y : var)(l : loc)(v : val) :
  state_get y o = VShrLoan l v -> state_contains_shr_loan l o.
Proof.
  intro H; eapply SCSL with (fp := (Var y, [])); [apply fp_applies_var | rewrite H; constructor].
Qed.

Lemma reorg_end_shr_bor_var (o : state)(x : var)(l : loc)(t : ty) :
  state_get x o = VShrBor l t ->
  state_contains_shr_loan l o ->
  env_reorg o (state_set x (VBot (TRef TShr t)) o).
Proof.
  intros H Hloan.
  eapply ReorgEndShrBor with (fp := (Var x, [])) (l := l) (t := t).
  1: intros [[]|[]].
  1: intros [r [i E]]; discriminate E.
  1: rewrite <- H; apply fp_applies_var.
  1: exact Hloan.
  apply state_updates_var with (t := TRef TShr t); [rewrite H; constructor | constructor].
Qed.

Lemma reorg_end_shr_loan_var (o : state)(x : var)(l : loc)(v : val)(t : ty) :
  state_get x o = VShrLoan l v -> val_ty v t ->
  ~ state_contains_shr_bor l o ->
  env_reorg o (state_set x v o).
Proof.
  intros H Hty Hnb.
  eapply ReorgEndShrLoan with (pi := (Var x, [])) (l := l) (v := v).
  1: exact Hnb.
  apply GiveBackInPlace; [intros [r [i E]]; discriminate E | rewrite <- H; apply fp_applies_var |].
  apply state_updates_var with (t := t); [rewrite H; apply val_ty_shrloan; exact Hty | exact Hty].
Qed.

Lemma eval_match_sym_var (pr : program)(o : state)(x : var)(t0 t1 : ty)
  (s0 s1 : stmt)(R0 R1 : list (res * state)) :
  state_get x o = VSymbolic (TSum t0 t1) ->
  stmt_evals pr (state_set x (VLeft (sym_of t0) t1) o) s0 R0 ->
  stmt_evals pr (state_set x (VRight t0 (sym_of t1)) o) s1 R1 ->
  stmt_evals pr o (SMatch (PNil, x) s0 s1) (R0 ++ R1).
Proof.
  intros H H0 H1.
  eapply EMatchSymbolic with (pi := (Var x, [])) (pi' := (Var x, [])) (v := VSymbolic (TSum t0 t1)) (l := 0).
  1: split; [apply place_address_var | rewrite <- H; apply fp_applies_var].
  1: left; split; reflexivity.
  1,2: eapply state_updates_var with (t := TSum t0 t1); [rewrite H; reflexivity | unfold val_ty; simpl; rewrite ty_of_sym_of; reflexivity].
  1: exact H0.
  exact H1.
Qed.

Lemma eval_match_sym_var_proj0 (pr : program)(o : state)(x : var)(t0 t1 : ty)(v1 : val)
  (s0 s1 : stmt)(R0 R1 : list (res * state)) :
  state_get x o = VPair (VSymbolic (TSum t0 t1)) v1 ->
  stmt_evals pr (state_set x (VPair (VLeft (sym_of t0) t1) v1) o) s0 R0 ->
  stmt_evals pr (state_set x (VPair (VRight t0 (sym_of t1)) v1) o) s1 R1 ->
  stmt_evals pr o (SMatch (PProj 0 PNil, x) s0 s1) (R0 ++ R1).
Proof.
  intros H H0 H1.
  eapply EMatchSymbolic with (pi := (Var x, [PiProj 0])) (pi' := (Var x, [PiProj 0]))
                             (v := VSymbolic (TSum t0 t1)) (l := 0).
  1:{ split; [eapply place_address_var_proj0; exact H|].
      exists (VPair (VSymbolic (TSum t0 t1)) v1); split; [simpl; rewrite <- H; reflexivity|].
      apply DPPair0; constructor. }
  1: left; split; reflexivity.
  1,2: eapply state_updates_var_proj0 with (t := TSum t0 t1); [exact H | constructor | unfold val_ty; simpl; rewrite ty_of_sym_of; reflexivity].
  1: exact H0.
  exact H1.
Qed.

(** * Refinement steps on a literal state *)

Lemma le_anon_drop (fr : frame)(a1 a2 : list val)(ab : list region_abs)(v : val) :
  val_has_no_locs v ->
  le_sharp {| vars := fr; anons := a1 ++ v :: a2; abs := ab |}
           {| vars := fr; anons := a1 ++ a2; abs := ab |}.
Proof.
  intro H.
  eapply rt_trans; [apply rt_step; apply LePermAnons; apply Permutation_sym, Permutation_middle |].
  apply rt_step; apply LeToAbs with (a := []); apply ToAbsEmpty; assumption.
Qed.

Lemma le_anon_to_abs (fr : frame)(a1 a2 : list val)(ab A : list region_abs)(v : val) :
  to_abs v A ->
  le_sharp {| vars := fr; anons := a1 ++ v :: a2; abs := ab |}
           {| vars := fr; anons := a1 ++ a2; abs := A ++ ab |}.
Proof.
  intro H.
  eapply rt_trans; [apply rt_step; apply LePermAnons; apply Permutation_sym, Permutation_middle |].
  apply rt_step; apply LeToAbs; assumption.
Qed.

Lemma le_abs_perm (fr : frame)(an : list val)(ab ab' : list region_abs) :
  Permutation ab ab' ->
  le_sharp {| vars := fr; anons := an; abs := ab |} {| vars := fr; anons := an; abs := ab' |}.
Proof. intro Hp; apply rt_step; apply LePermAbs; exact Hp. Qed.

Lemma le_abs_perm_in (fr : frame)(an : list val)(hd tl : list region_abs)(a a' : region_abs) :
  Permutation a a' ->
  le_sharp {| vars := fr; anons := an; abs := hd ++ a :: tl |}
           {| vars := fr; anons := an; abs := hd ++ a' :: tl |}.
Proof.
  intro Hp.
  eapply rt_trans; [apply rt_step; apply LePermAbs; apply Permutation_sym, Permutation_middle |].
  eapply rt_trans; [apply rt_step; apply LePermInAbs; exact Hp |].
  apply rt_step; apply LePermAbs; apply Permutation_middle.
Qed.

Lemma le_perm_two_heads (fr : frame)(an : list val)(A A' B B' : region_abs)(tl : list region_abs) :
  Permutation A A' -> Permutation B B' ->
  le_sharp {| vars := fr; anons := an; abs := A :: B :: tl |}
           {| vars := fr; anons := an; abs := A' :: B' :: tl |}.
Proof.
  intros HA HB.
  eapply rt_trans; [apply rt_step; apply LePermInAbs; exact HA |].
  eapply rt_trans; [apply rt_step; apply LePermAbs; apply perm_swap |].
  eapply rt_trans; [apply rt_step; apply LePermInAbs; exact HB |].
  apply rt_step; apply LePermAbs; apply perm_swap.
Qed.

(** A mutable pair split across two abstractions, in either order, cancels;
    the two abstractions merge. *)
Lemma le_cancel_mut (fr : frame)(an : list val)(hd md tl : list region_abs)
  (a_hd a_tl b_hd b_tl : region_abs)(l : loc)(t : ty) :
  le_sharp {| vars := fr; anons := an;
              abs := hd ++ (a_hd ++ VMutLoan l t :: a_tl) :: md ++ (b_hd ++ VMutBor l (VIgnored t) :: b_tl) :: tl |}
           {| vars := fr; anons := an;
              abs := (a_hd ++ a_tl ++ b_hd ++ b_tl) :: hd ++ md ++ tl |}.
Proof.
  apply rt_trans with (y := {| vars := fr; anons := an;
    abs := (a_hd ++ VMutLoan l t :: a_tl) :: (b_hd ++ VMutBor l (VIgnored t) :: b_tl) :: hd ++ md ++ tl |}).
  1: apply rt_step; apply LePermAbs; apply perm_two_front.
  eapply rt_trans.
  1: apply le_perm_two_heads with (A' := VMutLoan l t :: a_hd ++ a_tl) (B' := VMutBor l (VIgnored t) :: b_hd ++ b_tl);
       apply Permutation_sym, Permutation_middle.
  apply rt_step; apply LeMergeAbs.
  rewrite app_assoc.
  apply MergeAbsMut, MergeAbsUnion.
Qed.

Lemma le_cancel_shr (fr : frame)(an : list val)(hd md tl : list region_abs)
  (a_hd a_tl b_hd b_tl : region_abs)(l : loc)(v : val)(t : ty) :
  le_sharp {| vars := fr; anons := an;
              abs := hd ++ (a_hd ++ VShrLoan l v :: a_tl) :: md ++ (b_hd ++ VShrBor l t :: b_tl) :: tl |}
           {| vars := fr; anons := an;
              abs := ((a_hd ++ VShrLoan l v :: a_tl) ++ b_hd ++ b_tl) :: hd ++ md ++ tl |}.
Proof.
  apply rt_trans with (y := {| vars := fr; anons := an;
    abs := (a_hd ++ VShrLoan l v :: a_tl) :: (b_hd ++ VShrBor l t :: b_tl) :: hd ++ md ++ tl |}).
  1: apply rt_step; apply LePermAbs; apply perm_two_front.
  eapply rt_trans.
  1: apply le_perm_two_heads with (A' := a_hd ++ VShrLoan l v :: a_tl) (B' := VShrBor l t :: b_hd ++ b_tl);
       [reflexivity | apply Permutation_sym, Permutation_middle].
  apply rt_step; apply LeMergeAbs.
  apply MergeAbsShared with (v := v); [apply in_or_app; right; left; reflexivity | apply MergeAbsUnion].
Qed.

Lemma le_cancel_mut_rev (fr : frame)(an : list val)(hd md tl : list region_abs)
  (a_hd a_tl b_hd b_tl : region_abs)(l : loc)(t : ty) :
  le_sharp {| vars := fr; anons := an;
              abs := hd ++ (b_hd ++ VMutBor l (VIgnored t) :: b_tl) :: md ++ (a_hd ++ VMutLoan l t :: a_tl) :: tl |}
           {| vars := fr; anons := an;
              abs := (a_hd ++ a_tl ++ b_hd ++ b_tl) :: hd ++ md ++ tl |}.
Proof.
  eapply rt_trans; [|apply le_cancel_mut with (l := l) (t := t)].
  apply rt_step; apply LePermAbs; apply Permutation_app_head.
  eapply perm_trans; [apply perm_skip; apply Permutation_sym; apply Permutation_middle|].
  eapply perm_trans; [apply perm_swap|].
  apply perm_skip; apply Permutation_middle.
Qed.

Lemma le_symbolize_var (o : state)(x : var)(t : ty) :
  (forall ta tb, t <> TPair ta tb) ->
  val_ty (state_get x o) t -> val_has_no_locs (state_get x o) -> no_bottoms (state_get x o) ->
  no_ignored (state_get x o) ->
  le_sharp o (state_set x (VSymbolic t) o).
Proof.
  intros Hnp Hty Hnl Hb Hi; pose proof Hty as Hty'; unfold val_ty in Hty'; rewrite <- Hty'.
  eapply rt_step; eapply LeToSymbolic with (fp := (Var x, [])) (v := state_get x o);
    [apply fp_applies_var | | assumption | assumption | assumption | rewrite Hty'; exact Hnp].
  apply state_updates_var with (t := t); [assumption | rewrite <- Hty'; reflexivity].
Qed.

(** Renames a location whose borrow sits in [retv] and whose loan sits in a
    region abstraction. *)
Lemma le_rename_ret_mut (fr : frame)(an : list val)(hd tl : list region_abs)
  (a_hd a_tl : region_abs)(l l' : loc)(v : val)(t : ty) :
  retv fr = VMutBor l v ->
  val_ty v t ->
  ~ state_contains_loc l' {| vars := fr; anons := an; abs := hd ++ (a_hd ++ VMutLoan l t :: a_tl) :: tl |} ->
  le_sharp {| vars := fr; anons := an; abs := hd ++ (a_hd ++ VMutLoan l t :: a_tl) :: tl |}
           {| vars := frame_set RetVar (VMutBor l' v) fr; anons := an;
              abs := hd ++ (a_hd ++ VMutLoan l' t :: a_tl) :: tl |}.
Proof.
  intros Hret Hty Hfresh.
  pose proof Hty as Hty'; unfold val_ty in Hty'; subst t.
  set (bor := VMutBor l (VIgnored (ty_of v))).
  eapply rt_trans.
  1:{ eapply rt_step; eapply LeReborrowMutBorrow with (fp := (Var RetVar, [])) (l0 := l) (l1 := l') (v := v)
        (ob1 := state_set RetVar (VMutBor l' v)
                  {| vars := fr; anons := an; abs := hd ++ (a_hd ++ VMutLoan l (ty_of v) :: a_tl) :: tl |}).
      1: exact Hfresh.
      1: rewrite <- Hret; apply fp_applies_var.
      apply state_updates_var with (t := TRef TMut (ty_of v)); simpl; [rewrite Hret|];
        apply val_ty_mutbor; reflexivity. }
  unfold state_set, push_anon; simpl.
  eapply rt_trans.
  1:{ apply rt_step; apply LeToAbs with (a := [[bor; VMutLoan l' (ty_of v)]]).
      eapply ToAbsMutBorrow with (va := [[VMutLoan l' (ty_of v)]]).
      1: apply mut_loan_no_borrows.
      1: apply mut_loan_no_bottoms.
      apply ToAbsMutLoan. }
  simpl.
  eapply rt_trans.
  1:{ apply rt_step; apply LePermAbs.
      eapply perm_trans; [apply perm_skip; apply Permutation_sym; apply Permutation_middle|].
      apply perm_swap. }
  eapply rt_trans.
  1:{ apply rt_step; apply LePermInAbs with (a' := VMutLoan l (ty_of v) :: a_hd ++ a_tl).
      apply Permutation_sym, Permutation_middle. }
  eapply rt_trans.
  1:{ apply rt_step; apply LeMergeAbs with (a0 := VMutLoan l (ty_of v) :: a_hd ++ a_tl)
                            (a1 := [bor; VMutLoan l' (ty_of v)]) (abs_tl := hd ++ tl)
                            (a := (a_hd ++ a_tl) ++ [VMutLoan l' (ty_of v)]).
      apply MergeAbsMut, MergeAbsUnion. }
  eapply rt_trans.
  1:{ apply rt_step; apply LePermInAbs with (a' := a_hd ++ VMutLoan l' (ty_of v) :: a_tl).
      rewrite <- app_assoc; apply Permutation_app_head; symmetry; apply Permutation_cons_append. }
  apply rt_step; apply LePermAbs; simpl.
  apply Permutation_middle.
Qed.

(** Ends a shared loan held by a region abstraction and clears its content. *)
Lemma le_end_abs_loan (fr : frame)(an : list val)(hd tl : list region_abs)
  (a_hd a_tl : region_abs)(l : loc)(v : val) :
  val_has_no_locs v ->
  ~ state_contains_loc l {| vars := fr; anons := an; abs := hd ++ (a_hd ++ a_tl) :: tl |} ->
  le_sharp {| vars := fr; anons := an; abs := hd ++ (a_hd ++ VShrLoan l v :: a_tl) :: tl |}
           {| vars := fr; anons := an; abs := hd ++ (a_hd ++ a_tl) :: tl |}.
Proof.
  intros Hnl Hnb.
  apply rt_step; apply LeEndSharedLoan with (fp := (InAbs (length hd) (length a_hd), [])) (l := l) (v := v).
  1: left; exists (length hd), (length a_hd); reflexivity.
  2: exact Hnb.
  change (hd ++ (a_hd ++ VShrLoan l v :: a_tl) :: tl) with (hd ++ [a_hd ++ [VShrLoan l v] ++ a_tl] ++ tl).
  change (hd ++ (a_hd ++ a_tl) :: tl) with (hd ++ [a_hd ++ a_tl] ++ tl).
  apply GiveBackAbs; exact Hnl.
Qed.

(** Renames a location whose borrow sits in [retv] and whose loan, with
    symbolic content, sits in the only region abstraction. *)
Lemma le_rename_ret_shr (fr : frame)(an : list val)(a_hd a_tl : region_abs)(l l' : loc)(t : ty) :
  retv fr = VShrBor l t ->
  ~ state_contains_loc l' {| vars := fr; anons := an; abs := [a_hd ++ VShrLoan l (VSymbolic t) :: a_tl] |} ->
  ~ state_contains_loc l {| vars := frame_set RetVar (VShrBor l' t) fr; anons := an;
                            abs := [(a_hd ++ [VShrLoan l' (VSymbolic t)]) ++ a_tl] |} ->
  le_sharp {| vars := fr; anons := an; abs := [a_hd ++ VShrLoan l (VSymbolic t) :: a_tl] |}
           {| vars := frame_set RetVar (VShrBor l' t) fr; anons := an;
              abs := [a_hd ++ VShrLoan l' (VSymbolic t) :: a_tl] |}.
Proof.
  intros Hret Hfresh Hnb.
  eapply rt_trans.
  1:{ apply rt_step; apply LeReborrowSharedBorrow with (n := 1) (l0 := l) (l1 := l') (v := VSymbolic t)
        (o' := state_set RetVar (VShrBor l' t)
                 {| vars := fr; anons := an; abs := [a_hd ++ VShrLoan l (VSymbolic t) :: a_tl] |}).
      - exact Hfresh.
      - apply no_bottoms_dec; reflexivity.
      - apply no_mut_loans_dec; reflexivity.
      - apply no_borrows_dec; reflexivity.
      - exists (InAbs 0 (length a_hd), []).
        apply fp_applies_intro with (bigv := VShrLoan l (VSymbolic t)); [|constructor].
        simpl; unfold get_abs; simpl; rewrite nth_error_app2, Nat.sub_diag by apply Nat.le_refl; reflexivity.
      - exists [(Var RetVar, [])]; simpl.
        eapply ReplaceValsAtCons; [apply ReplaceValsAtNil | |].
        + rewrite <- Hret; apply fp_applies_var.
        + apply state_updates_var with (t := TRef TShr t); simpl; [rewrite Hret|]; reflexivity. }
  unfold state_set, push_abs; simpl.
  eapply rt_trans; [apply rt_step; apply LePermAbs; apply perm_swap|].
  eapply rt_trans.
  1:{ apply rt_step; apply LeMergeAbs with (abs_tl := [])
        (a0 := a_hd ++ VShrLoan l (VSymbolic t) :: a_tl) (a1 := [VShrBor l t; VShrLoan l' (VSymbolic t)])
        (a := (a_hd ++ VShrLoan l (VSymbolic t) :: a_tl) ++ [VShrLoan l' (VSymbolic t)]).
      apply MergeAbsShared with (v := VSymbolic t); [apply in_or_app; right; left; reflexivity | apply MergeAbsUnion]. }
  eapply rt_trans.
  1:{ apply rt_step; apply LePermInAbs with (a' := a_hd ++ VShrLoan l' (VSymbolic t) :: VShrLoan l (VSymbolic t) :: a_tl).
      rewrite <- app_assoc; apply Permutation_app_head; symmetry; apply (Permutation_cons_append (_ :: a_tl)). }
  simpl.
  replace (a_hd ++ VShrLoan l' (VSymbolic t) :: VShrLoan l (VSymbolic t) :: a_tl)
    with ((a_hd ++ [VShrLoan l' (VSymbolic t)]) ++ VShrLoan l (VSymbolic t) :: a_tl)
    by (rewrite <- app_assoc; reflexivity).
  eapply rt_trans.
  1: exact (le_end_abs_loan (frame_set RetVar (VShrBor l' t) fr) an [] []
              (a_hd ++ [VShrLoan l' (VSymbolic t)]) a_tl l (VSymbolic t)
              (no_locs_dec (VSymbolic t) eq_refl) Hnb).
  rewrite <- app_assoc; apply rt_refl.
Qed.

(** * The check itself *)

Definition exit_obligation (o1 : state)(r : res * state) : Prop :=
  let '(tag, o') := r in
  tag = RPanic \/ tag = RRet /\ le_sharp o' o1.

(* Moves the value of a frame variable into a fresh anonymous slot. *)
Lemma bot_of_nonpair (t : ty) : (forall ta tb, t <> TPair ta tb) -> bot_of t = VBot t.
Proof. destruct t; try reflexivity; intro H; exfalso; exact (H _ _ eq_refl). Qed.

Lemma le_move_var (o : state)(x : var)(t : ty) :
  (forall ta tb, t <> TPair ta tb) ->
  val_ty (state_get x o) t -> ~ has_outer_loan (state_get x o) ->
  le_sharp o (push_anon (state_get x o) (state_set x (bot_of t) o)).
Proof.
  intros Hnp Hty Hnl; pose proof Hty as Hty'; unfold val_ty in Hty'.
  rewrite (bot_of_nonpair _ Hnp), <- Hty'.
  eapply rt_step; eapply LeMoveValue with (fp := (Var x, [])) (v := state_get x o);
    [apply fp_applies_var | | exact Hnl | | rewrite Hty'; exact Hnp].
  1: apply state_updates_var with (t := t); [exact Hty | rewrite <- Hty'; reflexivity].
  intros [[r [i E]] | [E | E]]; [discriminate E | exact E | exact E].
Qed.

(* The exit state carries the two types in its [VBot] slots, which is where
   [apply] reads them off. *)
Lemma exit_ret (local t : ty)(o' : state)(v_out : val)(an : list val)(ab : list region_abs) :
  (forall ta tb, local <> TPair ta tb) -> (forall ta tb, t <> TPair ta tb) ->
  val_ty (state_get LocVar o') local -> ~ has_outer_loan (state_get LocVar o') ->
  val_ty (state_get InVar o') t -> ~ has_outer_loan (state_get InVar o') ->
  le_sharp
    (push_anon (state_get InVar o')
      (state_set InVar (bot_of t)
        (push_anon (state_get LocVar o') (state_set LocVar (bot_of local) o'))))
    {| vars := {| inv := bot_of t; locv := bot_of local; retv := v_out |}; anons := an; abs := ab |} ->
  exit_obligation
    {| vars := {| inv := bot_of t; locv := bot_of local; retv := v_out |}; anons := an; abs := ab |}
    (RRet, o').
Proof.
  intros Hnpl Hnpt Hl Hlo Hi Hio Hle; right; split; [reflexivity|].
  eapply rt_trans; [apply le_move_var with (x := LocVar) (t := local); [exact Hnpl | exact Hl | exact Hlo]|].
  eapply rt_trans; [apply le_move_var with (x := InVar) (t := t); [exact Hnpt | exact Hi | exact Hio]|].
  exact Hle.
Qed.

Lemma exit_panic (o' o1 : state) : exit_obligation o1 (RPanic, o').
Proof. left; reflexivity. Qed.

Lemma borrow_checks_intro (pr : program)(f : fndecl)
  (a_ext a_out a_out' : region_abs)(v v_out : val)(R : list (res * state)) :
  init_extern (arg f) a_ext ->
  proj_output (arg f) v a_out ->
  disjointb (abs_locs a_ext) (out_locs v a_out) = true ->
  proj_output (ret f) v_out a_out' ->
  disjointb (abs_locs a_ext) (out_locs v_out a_out') = true ->
  stmt_evals pr
    {| vars := {| inv := v; locv := bot_of (local f); retv := bot_of (ret f) |};
       anons := []; abs := [a_ext ++ a_out] |}
    (body f) R ->
  Forall (exit_obligation
           {| vars := {| inv := bot_of (arg f); locv := bot_of (local f); retv := v_out |};
              anons := []; abs := [a_ext ++ a_out'] |}) R ->
  borrow_checks pr f.
Proof.
  intros Hext Hpo Hfr Hpo' Hfr' Hev HF.
  eexists _, _, R; split; [| split; [exact Hev |]].
  1:{ apply (FnInitEndStates f a_ext v (a_ext ++ a_out) v_out (a_ext ++ a_out')); [exact Hext | |].
      1: exists a_out; split; [exact Hpo|]; split; [apply ext_fresh_dec; exact Hfr | reflexivity].
      exists a_out'; split; [exact Hpo'|]; split; [apply ext_fresh_dec; exact Hfr' | reflexivity]. }
  intros [tag o'] Hin.
  rewrite Forall_forall in HF; exact (HF _ Hin).
Qed.

(** A function whose body only panics checks against any signature the
    projections accept: its one run panics, and the exit check asks nothing of
    a panicked run.  Library functions known by their signature alone are
    written this way. *)
Lemma stub_checks (pr : program)(f : fndecl)
  (a_ext a_out a_out' : region_abs)(v v_out : val) :
  body f = SPanic ->
  init_extern (arg f) a_ext ->
  proj_output (arg f) v a_out ->
  disjointb (abs_locs a_ext) (out_locs v a_out) = true ->
  proj_output (ret f) v_out a_out' ->
  disjointb (abs_locs a_ext) (out_locs v_out a_out') = true ->
  borrow_checks pr f.
Proof.
  intros Hb Hext Hpo Hfr Hpo' Hfr'.
  eapply borrow_checks_intro; try eassumption.
  1: rewrite Hb; apply EPanic.
  apply Forall_cons; [apply exit_panic | apply Forall_nil].
Qed.

(** * Places given by paths

    The blocks above address a whole variable.  These take the place as a
    [place_address], an [fp_applies] and a [state_updates] premise; on a
    literal state the tactics [addr], [applies] and [updates] discharge
    them by computation, and the written state comes out as a term that
    [simpl] turns back into a literal. *)

Lemma val_updates_self (dp : direct_path)(b u : val) :
  dp_applies dp b u -> val_updates dp b u b.
Proof. induction 1; constructor; auto. Qed.

Lemma frame_set_get (x : var)(f : frame) : frame_set x (frame_get x f) f = f.
Proof. destruct x, f; reflexivity. Qed.

Lemma list_update_set {A : Type} (i : nat)(v : A)(l : list A) :
  i < length l -> list_update i v l (list_set i v l).
Proof.
  intro Hi.
  destruct (nth_error l i) as [x|] eqn:Hx; [| apply nth_error_None in Hx; lia].
  destruct (nth_error_split _ _ Hx) as [hd [tl [-> <-]]].
  rewrite list_set_app.
  exact (LUpd _ _ _ _ hd x tl eq_refl eq_refl eq_refl).
Qed.

Lemma state_set_va_anon (fr : frame)(an : list val)(ab : list region_abs)(i : nat)(v : val) :
  i < length an ->
  state_set_va (Anon i) v {| vars := fr; anons := an; abs := ab |}
               {| vars := fr; anons := list_set i v an; abs := ab |}.
Proof. intro H; apply StateSetAnon; apply list_update_set; exact H. Qed.

Lemma state_set_va_abs (fr : frame)(an : list val)(ab : list region_abs)(r i : nat)
  (a : region_abs)(v : val) :
  nth_error ab r = Some a -> i < length a ->
  state_set_va (InAbs r i) v {| vars := fr; anons := an; abs := ab |}
               {| vars := fr; anons := an; abs := list_set r (list_set i v a) ab |}.
Proof.
  intros Hr Hi.
  destruct (nth_error_split _ _ Hr) as [hd [tl [-> <-]]].
  rewrite list_set_app.
  exact (StateSetAbs i v hd tl a (list_set i v a) fr an (list_update_set i v a Hi)).
Qed.

Lemma state_updates_self (fp : full_path)(o : state)(u : val) :
  fp_applies fp o u -> state_updates fp o u o.
Proof.
  intros [bigv [Hget Hd]]; exists bigv, bigv; split; [exact Hget|].
  split; [exact (val_updates_self _ _ _ Hd)|].
  destruct fp as [va dp]; destruct o as [fr an ab].
  destruct va as [x | n | r i]; simpl in Hget.
  - injection Hget as <-.
    pose proof (StateSetFrames x (frame_get x fr) fr an ab) as H.
    rewrite frame_set_get in H; exact H.
  - destruct (nth_error_split _ _ Hget) as [hd [tl [-> <-]]].
    apply StateSetAnon; exact (LUpd _ _ _ _ hd bigv tl eq_refl eq_refl eq_refl).
  - unfold get_abs in Hget; simpl in Hget.
    destruct (nth_error ab r) as [a|] eqn:Ha; [| discriminate Hget].
    destruct (nth_error_split _ _ Ha) as [hd [tl [-> <-]]].
    destruct (nth_error_split _ _ Hget) as [ahd [atl [-> <-]]].
    exact (StateSetAbs _ _ hd tl _ _ fr an (LUpd _ _ _ _ ahd bigv atl eq_refl eq_refl eq_refl)).
Qed.

Lemma assign_at (o o' : state)(p : place)(pi : full_path)(vp v : val) :
  place_address o p MMut pi -> fp_applies pi o vp -> state_updates pi o v o' ->
  ~ has_outer_loan vp ->
  assign_val_evals o p v (push_anon vp o').
Proof. intros; apply AssignValEvals; [eapply read_write_at; eassumption | assumption]. Qed.

Lemma eval_assign_at (pr : program)(o o' o'' : state)(p : place)(rv : rv)(v : val) :
  rv_evals o rv v o' -> assign_val_evals o' p v o'' ->
  stmt_evals pr o (SAssign p rv) [(RUnit, o'')].
Proof. intros; apply EAssign; eapply AssignEvals; eassumption. Qed.

Lemma refmut_at (o o' : state)(p : place)(pi : full_path)(v : val)(l : loc) :
  place_address o p MMut pi -> fp_applies pi o v -> state_updates pi o (VMutLoan l (ty_of v)) o' ->
  no_bottoms v -> no_loans v -> ~ state_contains_loc l o ->
  rv_evals o (RvRefMut p) (VMutBor l v) o'.
Proof.
  intros; eapply EMutBorrow; [eapply read_write_at; eassumption | assumption | assumption | assumption].
Qed.

Lemma refshr_wrap_at (o o' : state)(p : place)(pi : full_path)(v : val)(l : loc) :
  place_address o p MImm pi -> fp_applies pi o v -> (forall r i, fst pi <> InAbs r i) ->
  (forall l0 v0, v <> VShrLoan l0 v0) -> ~ state_contains_loc l o ->
  state_updates pi o (VShrLoan l v) o' -> no_bottoms v -> no_mut_loans v ->
  rv_evals o (RvRefShr p) (VShrBor l (ty_of v)) o'.
Proof. intros; eapply EShrBorrow; [split; eassumption | assumption | assumption | apply ShrBorrowWrap; assumption]. Qed.

Lemma refshr_reuse_at (o : state)(p : place)(pi : full_path)(v : val)(l : loc) :
  place_address o p MImm pi -> fp_applies pi o (VShrLoan l v) ->
  no_bottoms (VShrLoan l v) -> no_mut_loans (VShrLoan l v) ->
  rv_evals o (RvRefShr p) (VShrBor l (ty_of (VShrLoan l v))) o.
Proof. intros; eapply EShrBorrow; [split; eassumption | assumption | assumption | apply ShrBorrowReuse]. Qed.

Lemma refshr_abs_at (o : state)(p : place)(pi : full_path)(v : val)(l lk : loc)(r i : nat)
    (dp2 : direct_path)(vk : val) :
  place_address o p MImm pi -> fp_applies pi o v -> fst pi = InAbs r i ->
  (forall l0 v0, v <> VShrLoan l0 v0) -> ~ state_contains_loc l o ->
  snd pi = PiUnloan :: dp2 ->
  fp_applies (fst pi, []) o (VShrLoan lk vk) -> no_bottoms v -> no_mut_loans v ->
  rv_evals o (RvRefShr p) (VShrBor l (ty_of v)) (push_abs [VShrBor lk (ty_of vk); VShrLoan l (sym_of (ty_of v))] o).
Proof. intros; eapply EShrBorrow; [split; eassumption | assumption | assumption | eapply ShrBorrowAbs; eassumption]. Qed.

Lemma move_at (o o' : state)(p : place)(pi : full_path)(v : val) :
  place_address o p MMove pi -> fp_applies pi o v -> state_updates pi o (bot_of (ty_of v)) o' ->
  no_bottoms v -> no_loans v ->
  op_evals o (OpMove p) v o'.
Proof. intros; eapply EMove; [eapply read_write_at; eassumption | assumption | assumption]. Qed.

Lemma eval_call_at (pr : program)(o o1 o'' : state)(p : place)(fname : fn)(fd : fndecl)
  (op : op)(opv : val)(a_in a_outs : region_abs)(v_out : val) :
  In (fname, fd) pr -> name fd = fname ->
  op_evals o op opv o1 -> val_ty opv (arg fd) ->
  proj_input opv a_in -> proj_output (ret fd) v_out a_outs ->
  disjointb (out_locs v_out a_outs) (state_locs o) = true ->
  assign_val_evals (push_abs (a_in ++ a_outs) o1) p v_out o'' ->
  stmt_evals pr o (SCall p fname op) [(RUnit, o'')].
Proof.
  intros Hin Hname Hop Hty Hpi Hpo Hfr Has.
  apply ECall; unfold call_evals.
  exists (arg fd), (local fd), (ret fd), (body fd); split.
  1: destruct fd; simpl in *; subst; exact Hin.
  exists opv, o1; split; [exact Hop|]; split; [exact Hty|].
  exists (a_in ++ a_outs), v_out; split; [| exact Has].
  apply InstSig; [exact Hpi | exact Hpo |].
  intros l Ho Hs; apply out_locs_spec in Ho; apply state_locs_spec in Hs.
  exact (proj1 (disjointb_spec _ _) Hfr _ Ho Hs).
Qed.

Lemma eval_read_left (pr : program)(o : state)(p : place)(pi : full_path)(v v' : val)(t : ty)(l : loc) :
  read_at o p MImm pi v -> v = VLeft v' t \/ v = VShrLoan l (VLeft v' t) ->
  stmt_evals pr o (SMatch p SNil SNil) [(RUnit, o)].
Proof. intros H Hv; eapply EMatchLeft; [exists pi; exact H | exact Hv | apply ENil]. Qed.

Lemma eval_read_right (pr : program)(o : state)(p : place)(pi : full_path)(v v' : val)(t : ty)(l : loc) :
  read_at o p MImm pi v -> v = VRight t v' \/ v = VShrLoan l (VRight t v') ->
  stmt_evals pr o (SMatch p SNil SNil) [(RUnit, o)].
Proof. intros H Hv; eapply EMatchRight; [exists pi; exact H | exact Hv | apply ENil]. Qed.

Lemma eval_read_sym (pr : program)(o o0 o1 : state)(p : place)(pi : full_path)(t0 t1 : ty) :
  read_at o p MImm pi (VSymbolic (TSum t0 t1)) ->
  state_updates pi o (VLeft (sym_of t0) t1) o0 ->
  state_updates pi o (VRight t0 (sym_of t1)) o1 ->
  stmt_evals pr o (SMatch p SNil SNil) [(RUnit, o0); (RUnit, o1)].
Proof.
  intros H H0 H1.
  change [(RUnit, o0); (RUnit, o1)] with ([(RUnit, o0)] ++ [(RUnit, o1)]).
  eapply EMatchSymbolic with (pi := pi) (pi' := pi) (l := 0);
    [exact H | left; split; reflexivity | exact H0 | exact H1 | apply ENil | apply ENil].
Qed.

Lemma eval_match_sym_at (pr : program)(o o0 o1 : state)(p : place)(pi : full_path)(t0 t1 : ty)
    (s0 s1 : stmt)(R0 R1 : list (res * state)) :
  read_at o p MImm pi (VSymbolic (TSum t0 t1)) ->
  state_updates pi o (VLeft (sym_of t0) t1) o0 ->
  state_updates pi o (VRight t0 (sym_of t1)) o1 ->
  stmt_evals pr o0 s0 R0 -> stmt_evals pr o1 s1 R1 ->
  stmt_evals pr o (SMatch p s0 s1) (R0 ++ R1).
Proof. intros H H0 H1 E0 E1; eapply EMatchSymbolic with (l := 0); [exact H | left; split; reflexivity | exact H0 | exact H1 | exact E0 | exact E1]. Qed.

Lemma eval_match_sym_loan_at (pr : program)(o o0 o1 : state)(p : place)(pi : full_path)(l : loc)(t0 t1 : ty)
    (s0 s1 : stmt)(R0 R1 : list (res * state)) :
  read_at o p MImm pi (VShrLoan l (VSymbolic (TSum t0 t1))) ->
  state_updates (push_backf PiUnloan pi) o (VLeft (sym_of t0) t1) o0 ->
  state_updates (push_backf PiUnloan pi) o (VRight t0 (sym_of t1)) o1 ->
  stmt_evals pr o0 s0 R0 -> stmt_evals pr o1 s1 R1 ->
  stmt_evals pr o (SMatch p s0 s1) (R0 ++ R1).
Proof. intros H H0 H1 E0 E1; eapply EMatchSymbolic with (l := l); [exact H | right; split; reflexivity | exact H0 | exact H1 | exact E0 | exact E1]. Qed.

Lemma eval_seq_unit_panic (pr : program)(o o0 o1 : state)(s0 s1 : stmt)(R0 : list (res * state)) :
  stmt_evals pr o s0 [(RUnit, o0); (RPanic, o1)] ->
  stmt_evals pr o0 s1 R0 ->
  stmt_evals pr o (SSeq s0 s1) (R0 ++ [(RPanic, o1)]).
Proof.
  intros H H0.
  replace (R0 ++ [(RPanic, o1)]) with (concat [R0] ++ non_unit [(RUnit, o0); (RPanic, o1)])
    by (simpl; rewrite !app_nil_r; reflexivity).
  eapply ESeq; [exact H | econstructor; [econstructor | exact H0]].
Qed.

Lemma eval_seq_units2 (pr : program)(o o0 o1 : state)(s0 s1 : stmt)(R0 R1 : list (res * state)) :
  stmt_evals pr o s0 [(RUnit, o0); (RUnit, o1)] ->
  stmt_evals pr o0 s1 R0 -> stmt_evals pr o1 s1 R1 ->
  stmt_evals pr o (SSeq s0 s1) (R0 ++ R1).
Proof.
  intros H H0 H1.
  replace (R0 ++ R1) with (concat [R0; R1] ++ non_unit [(RUnit, o0); (RUnit, o1)])
    by (simpl; rewrite !app_nil_r; reflexivity).
  eapply ESeq; [exact H|]; simpl.
  eapply ELiftedCons; [eapply ELiftedCons; [apply ELiftedNil | exact H1] | exact H0].
Qed.

(* [ESeq] with the result list of [s0] left open: [s0] is run first, then
   [s1] from each of its unit results. *)
Lemma eval_seq_split (pr : program)(o : state)(s0 s1 : stmt)(R0 R : list (res * state))
    (Rs : list (list (res * state))) :
  stmt_evals pr o s0 R0 ->
  stmt_evals_lifted pr (unit_states R0) s1 Rs ->
  R = concat Rs ++ non_unit R0 ->
  stmt_evals pr o (SSeq s0 s1) R.
Proof. intros H0 H1 ->; eapply ESeq; eassumption. Qed.

(** ** Reorganisation steps at a place *)

Lemma reorg_end_mut_bor_at (o o1 o2 : state)(fpl fpb : full_path)(l : loc)(t : ty)(v : val) :
  fp_applies fpb o (VMutBor l v) ->
  ~ dp_inside_borrowed_val (snd fpb) -> (forall r i, fst fpb <> InAbs r i) ->
  (forall r i, fst fpl <> InAbs r i) ->
  no_loans v ->
  state_updates fpb o (VBot (TRef TMut (ty_of v))) o1 ->
  fp_applies fpl o1 (VMutLoan l t) -> state_updates fpl o1 v o2 ->
  val_ty v t ->
  env_reorg o o2.
Proof.
  intros Hb Hin Habs Habsl Hnol H1 Hl H2 Hty.
  eapply ReorgEndMutBor with (fp := fpb) (owner := fpl) (o1 := o1) (l := l) (v := v) (t := t).
  1: exact Hin.
  1: intros [r [i E]]; exact (Habs r i E).
  1: exact Hb.
  1: exact Hnol.
  1: exact H1.
  1: apply GiveBackInPlace; [intros [r [i E]]; exact (Habsl r i E) | exact Hl | exact H2].
  exact Hty.
Qed.

(** The state after an abstraction forgets element [i] of abstraction [r]. *)
Definition del_abs_elem (r i : nat)(o : state) : state :=
  let a := nth r (abs o) [] in
  {| vars := vars o; anons := anons o;
     abs := firstn r (abs o) ++ [firstn i a ++ skipn (S i) a] ++ skipn (S r) (abs o) |}.

Lemma firstn_exact {A : Type} (l1 l2 : list A) : firstn (length l1) (l1 ++ l2) = l1.
Proof. induction l1; simpl; [reflexivity | rewrite IHl1; reflexivity]. Qed.

Lemma skipn_exact {A : Type} (l1 l2 : list A)(a : A) : skipn (S (length l1)) (l1 ++ a :: l2) = l2.
Proof. induction l1; simpl; [reflexivity | exact IHl1]. Qed.

Lemma give_back_abs_at (o : state)(r i : nat)(u v : val) :
  state_get_va (InAbs r i) o = Some u -> val_has_no_locs v ->
  give_back (InAbs r i, []) u o v (del_abs_elem r i o).
Proof.
  intros Hg Hnl; destruct o as [fr an ab]; unfold state_get_va, get_abs in Hg; simpl in Hg.
  destruct (nth_error ab r) as [a|] eqn:Ea; [|discriminate].
  destruct (nth_error_split _ _ Ea) as [l1 [l2 [-> <-]]].
  destruct (nth_error_split _ _ Hg) as [a1 [a2 [-> <-]]].
  unfold del_abs_elem; cbn [vars anons abs].
  rewrite nth_middle, firstn_exact, skipn_exact, firstn_exact, skipn_exact.
  apply GiveBackAbs; exact Hnl.
Qed.

Lemma reorg_end_mut_bor_abs_at (o o1 : state)(r i : nat)(fpb : full_path)(l : loc)(t : ty)(v : val) :
  fp_applies fpb o (VMutBor l v) ->
  ~ dp_inside_borrowed_val (snd fpb) -> (forall r i, fst fpb <> InAbs r i) ->
  no_loans v ->
  val_has_no_locs v ->
  state_updates fpb o (VBot (TRef TMut (ty_of v))) o1 ->
  state_get_va (InAbs r i) o1 = Some (VMutLoan l t) ->
  val_ty v t ->
  env_reorg o (del_abs_elem r i o1).
Proof.
  intros Hb Hin Habs Hnol Hnl H1 Hl Hty.
  eapply ReorgEndMutBor with (fp := fpb) (owner := (InAbs r i, [])) (o1 := o1)
    (l := l) (v := v) (t := t).
  1: exact Hin.
  1: intros [r' [i' E]]; exact (Habs r' i' E).
  1: exact Hb.
  1: exact Hnol.
  1: exact H1.
  1: exact (give_back_abs_at _ _ _ _ _ Hl Hnl).
  exact Hty.
Qed.

Lemma reorg_end_shr_bor_at (o o' : state)(fp : full_path)(l : loc)(t : ty) :
  fp_applies fp o (VShrBor l t) ->
  ~ dp_inside_borrowed_val (snd fp) -> (forall r i, fst fp <> InAbs r i) ->
  state_contains_shr_loan l o ->
  state_updates fp o (VBot (TRef TShr t)) o' ->
  env_reorg o o'.
Proof.
  intros Hb Hin Habs Hloan H'.
  eapply ReorgEndShrBor with (fp := fp) (l := l) (t := t).
  1: exact Hin.
  1: intros [r [i E]]; exact (Habs r i E).
  1: exact Hb.
  1: exact Hloan.
  exact H'.
Qed.

Lemma reorg_end_shr_loan_at (o o' : state)(fp : full_path)(l : loc)(v : val) :
  ~ state_contains_shr_bor l o ->
  fp_applies fp o (VShrLoan l v) ->
  (forall r i, fst fp <> InAbs r i) ->
  state_updates fp o v o' ->
  env_reorg o o'.
Proof.
  intros Hnb Hl Habs H'.
  eapply ReorgEndShrLoan with (pi := fp) (l := l) (v := v); [exact Hnb |].
  apply GiveBackInPlace; [intros [r [i E]]; exact (Habs r i E) | exact Hl | exact H'].
Qed.

Lemma reorg_end_shr_loan_abs_at (o : state)(r i : nat)(l : loc)(v : val) :
  ~ state_contains_shr_bor l o ->
  state_get_va (InAbs r i) o = Some (VShrLoan l v) ->
  val_has_no_locs v ->
  env_reorg o (del_abs_elem r i o).
Proof.
  intros Hnb Hl Hnl.
  eapply ReorgEndShrLoan with (pi := (InAbs r i, [])) (l := l) (v := v); [exact Hnb |].
  exact (give_back_abs_at _ _ _ _ _ Hl Hnl).
Qed.

(** ** Ending an abstraction, decided by computation *)

Definition no_locs_b (v : val) : bool := match val_locs v with [] => true | _ => false end.

Lemma no_locs_b_spec (v : val) : no_locs_b v = true -> val_has_no_locs v.
Proof.
  unfold no_locs_b; destruct (val_locs v) eqn:E; [intros _; apply no_locs_dec; exact E | discriminate].
Qed.

Definition end_abs_ok (a : region_abs) : bool :=
  forallb (fun v => match v with
                    | VMutBor _ u => no_locs_b u
                    | VShrBor _ _ => true
                    | _ => false
                    end) a.

Definition end_abs_result (a : region_abs) : list val :=
  map (fun v => match v with VMutBor l u => VMutBor l (sym_of (ty_of u)) | _ => v end) a.

Lemma end_abstraction_compute (a : region_abs) :
  end_abs_ok a = true -> end_abstraction a (end_abs_result a).
Proof.
  unfold end_abs_ok, end_abs_result; induction a as [|v a IH]; intro H; [constructor |].
  simpl in H; apply Bool.andb_true_iff in H as [Hv Ha]; constructor; [| exact (IH Ha)].
  destruct v; try discriminate Hv; constructor; apply no_locs_b_spec; exact Hv.
Qed.

Lemma reorg_end_abs (fr : frame)(an : list val)(hd tl : list region_abs)(a : region_abs) :
  end_abs_ok a = true ->
  env_reorg {| vars := fr; anons := an; abs := hd ++ a :: tl |}
            {| vars := fr; anons := end_abs_result a ++ an; abs := hd ++ tl |}.
Proof.
  intro H; change (hd ++ a :: tl) with (hd ++ [a] ++ tl).
  apply ReorgEndAbstraction; exact (end_abstraction_compute a H).
Qed.

Lemma reorg_end_abs_at (fr : frame)(an : list val)(ab : list region_abs)(r : nat)(a : region_abs) :
  nth_error ab r = Some a -> end_abs_ok a = true ->
  env_reorg {| vars := fr; anons := an; abs := ab |}
            {| vars := fr; anons := end_abs_result a ++ an; abs := remove_nth r ab |}.
Proof.
  intros Hr Hok; destruct (nth_error_split _ _ Hr) as [hd [tl [-> <-]]].
  rewrite remove_nth_mid; apply reorg_end_abs; exact Hok.
Qed.

(** ** Exit *)

Lemma le_symbolize_at (o o' : state)(fp : full_path)(v : val) :
  fp_applies fp o v -> state_updates fp o (VSymbolic (ty_of v)) o' ->
  val_has_no_locs v -> no_bottoms v -> no_ignored v ->
  (forall ta tb, ty_of v <> TPair ta tb) ->
  le_sharp o o'.
Proof. intros; eapply rt_step; eapply LeToSymbolic; eassumption. Qed.

Fixpoint to_abs_fn (v : val) : list region_abs :=
  match v with
  | VMutLoan l t => [[VMutLoan l t]]
  | VShrLoan l u => [[VShrLoan l u]]
  | VShrBor l t => [[VShrBor l t]]
  | VPair a b => to_abs_fn a ++ to_abs_fn b
  | VLeft a _ | VRight _ a => to_abs_fn a
  | VMutBor l u => [VMutBor l (VIgnored (ty_of u)) :: concat (to_abs_fn u)]
  | VUnit | VSymbolic _ | VBot _ | VIgnored _ => []
  end.

(* Every mutable borrow inside holds a borrow-free, bottom-free value, and
   every shared loan a location-free one. *)
Fixpoint to_abs_ok (v : val) : bool :=
  match v with
  | VPair a b => to_abs_ok a && to_abs_ok b
  | VLeft a _ | VRight _ a => to_abs_ok a
  | VShrLoan _ u => no_locs_b u
  | VMutBor _ u =>
      forallb (fun w => not_mut_bor w && not_shr_bor w) (val_subs u) &&
      forallb not_bot (val_subs u) && to_abs_ok u
  | _ => true
  end.

Lemma to_abs_compute (v : val) : to_abs_ok v = true -> to_abs v (to_abs_fn v).
Proof.
  induction v; simpl; intro H.
  all: try (apply ToAbsEmpty; apply no_locs_dec; reflexivity).
  - apply andb_true_iff in H as [Ha Hb]; apply ToAbsPair; auto.
  - eapply ToAbsSum; [left; reflexivity | auto].
  - eapply ToAbsSum; [right; reflexivity | auto].
  - apply ToAbsMutLoan.
  - apply ToAbsSharedLoan; apply no_locs_b_spec; exact H.
  - apply andb_true_iff in H as [H Hu]; apply andb_true_iff in H as [Hnb Hbot].
    eapply ToAbsMutBorrow; [apply no_borrows_dec; exact Hnb | apply no_bottoms_dec; exact Hbot
                           | exact (IHv Hu)].
  - apply ToAbsSharedBorrow.
Qed.

(** Every anon goes: location-free ones vanish, the others become
    abstractions. *)
Lemma le_anons_abs_all (fr : frame)(an : list val)(ab : list region_abs) :
  forallb to_abs_ok an = true ->
  le_sharp {| vars := fr; anons := an; abs := ab |}
           {| vars := fr; anons := []; abs := fold_left (fun acc v => to_abs_fn v ++ acc) an ab |}.
Proof.
  revert ab; induction an as [|v an IH]; intros ab H; [apply rt_refl|].
  simpl in H; apply andb_true_iff in H as [Hv Han]; simpl.
  eapply rt_trans; [exact (le_anon_to_abs fr [] an ab (to_abs_fn v) v (to_abs_compute v Hv))|].
  exact (IH _ Han).
Qed.

Lemma le_anons_drop_all (fr : frame)(an : list val)(ab : list region_abs) :
  forallb no_locs_b an = true ->
  le_sharp {| vars := fr; anons := an; abs := ab |} {| vars := fr; anons := []; abs := ab |}.
Proof.
  induction an as [|v an IH]; intro H; [apply rt_refl|].
  simpl in H; apply andb_true_iff in H as [Hv Han].
  eapply rt_trans; [exact (le_anon_drop fr [] an ab v (no_locs_b_spec v Hv)) | exact (IH Han)].
Qed.

(** ** Tactics for the premises on a literal state *)

Ltac addr :=
  apply place_address_intro; simpl;
  repeat first [ apply PABase
               | apply PAProjPairLeft | apply PAProjPairRight
               | apply PAProjSumLeft | apply PAProjSumRight
               | apply PADerefMutBor; [discriminate|] ].

Ltac applies := solve [eexists; split; [reflexivity | simpl; repeat constructor]].

(* [addr] through a shared borrow whose loan sits at [pl]. *)
Ltac addr_via pl :=
  apply place_address_intro; simpl;
  repeat first [ apply PABase
               | apply PAProjPairLeft | apply PAProjPairRight
               | apply PAProjSumLeft | apply PAProjSumRight
               | apply PADerefMutBor; [discriminate|]
               | eapply PADerefSharedBor with (pi' := pl); [applies|]
               | apply PASharedLoan; [discriminate|] ].

Ltac reads := split; [addr | applies].

Ltac updates :=
  solve [eexists; eexists; split;
    [reflexivity
    | split;
      [simpl; repeat constructor
      | first [ apply state_set_va_var
              | apply state_set_va_anon; simpl; lia
              | eapply state_set_va_abs; [reflexivity | simpl; lia] ]]]].

Ltac not_inside :=
  let H := fresh "H" in
  intros [H|H]; simpl in H; repeat (destruct H as [H|H]; [discriminate H|]); exact H.

Ltac not_abs := let E := fresh "E" in intros ? ? E; simpl in E; discriminate E.

(* [tac] on subgoal [n] of [eapply L], or a failure that prints that
   subgoal.  [once]: backtracking into [tac] when a later subgoal fails would
   replace that subgoal's report with an unrelated failure. *)
Ltac need L n tac :=
  tryif once tac then idtac
  else lazymatch goal with |- ?G => fail "subgoal" n "of" L "not proved:" G end.

Ltac op_lit := apply EOp; repeat econstructor.

(** ** One statement per tactic

    Each [k_] tactic runs one statement of a sequence on the current literal
    state, discharges the side conditions by computation, and leaves the
    continuation on the written state.  The fresh labels and the returned
    value of a call are the only arguments: everything else is read off the
    state.  A side condition that does not go through fails with [need]'s
    report; of several rules tried in turn, the report is the last rule's. *)

(* The place of a whole slot.  A bare [(va, [])] passed to a tactic leaves
   the type of [[]] undetermined. *)
Definition at_ (va : val_addr) : full_path := (va, []).

Ltac k_seq tac := eapply eval_seq_unit; [tac |]; simpl.

Ltac assign_into :=
  eapply assign_at;
  [ need assign_at 1 addr | need assign_at 2 applies | need assign_at 3 updates | need assign_at 4 side ].

Ltac s_assign_lit :=
  eapply eval_assign_at; [need eval_assign_at 1 op_lit | assign_into].
Ltac k_assign_lit := k_seq ltac:(s_assign_lit).

(* By the operand's head constructor, so that a [move_at] side condition
   that does not hold is the failure. *)
Ltac op_eval :=
  lazymatch goal with
  | |- op_evals _ ?op _ _ =>
      let op' := eval hnf in op in
      lazymatch op' with
      | OpUnit => apply EUnit
      | OpPair _ _ => eapply EPair; [op_eval | op_eval]
      | OpLeft _ _ => eapply ESumLeft; op_eval
      | OpRight _ _ => eapply ESumRight; op_eval
      | OpMove _ =>
          eapply move_at;
          [ need move_at 1 addr | need move_at 2 applies | need move_at 3 updates
          | need move_at 4 side | need move_at 5 side ]
      end
  end.

Ltac s_assign_op :=
  eapply eval_assign_at; [apply EOp; op_eval | assign_into].
Ltac k_assign_op := k_seq ltac:(s_assign_op).

Ltac s_borrow_mut lab :=
  eapply eval_assign_at;
  [ eapply refmut_at with (l := lab);
    [ need refmut_at 1 addr | need refmut_at 2 applies | need refmut_at 3 updates
    | need refmut_at 4 side | need refmut_at 5 side | need refmut_at 6 side ]
  | assign_into ].
Ltac k_borrow_mut lab := k_seq ltac:(s_borrow_mut lab).

(* [p := &q].  A place that already holds a shared loan is borrowed under its
   label; a place inside an abstraction element that is a shared loan gets a
   fresh abstraction with a new loan [lab]; any other place is wrapped in a
   fresh loan [lab]. *)
Ltac s_borrow_shr_with tac lab :=
  eapply eval_assign_at;
  [ tryif (eapply refshr_reuse_at; [tac | applies | side | side]) then idtac
    else tryif (eapply refshr_abs_at with (l := lab);
                [tac | applies | reflexivity | not_abs | side | reflexivity
                | applies | side | side]) then idtac
    else (eapply refshr_wrap_at with (l := lab);
          [ need refshr_wrap_at 1 tac | need refshr_wrap_at 2 applies | need refshr_wrap_at 3 not_abs
          | need refshr_wrap_at 4 not_abs | need refshr_wrap_at 5 side | need refshr_wrap_at 6 updates
          | need refshr_wrap_at 7 side | need refshr_wrap_at 8 side ])
  | assign_into ].
Ltac borrow_shr_with tac lab := k_seq ltac:(s_borrow_shr_with tac lab).

Ltac k_borrow_shr lab := borrow_shr_with addr lab.
Ltac s_borrow_shr lab := s_borrow_shr_with addr lab.
Ltac k_borrow_shr_via lab pl := borrow_shr_with ltac:(addr_via pl) lab.

Ltac proj_in :=
  first [ apply ProjInputIgnore; side
        | apply ProjInputMutBor; side
        | apply ProjInputShrBor; side
        | apply ProjInputPair; [side | proj_in | proj_in] ].

Ltac proj_out :=
  first [ apply ProjOutputSymbolic; side
        | apply ProjOutputMut; side
        | apply ProjOutputShared; side
        | apply ProjOutputPair; [side | proj_out | proj_out | apply val_abs_disjoint_dec; reflexivity] ].

Ltac s_call Hf vout :=
  eapply eval_call_at with (v_out := vout);
  [ need eval_call_at 1 ltac:(exact Hf) | need eval_call_at 2 reflexivity
  | op_eval | need eval_call_at 4 side | need eval_call_at 5 proj_in
  | need eval_call_at 6 proj_out | need eval_call_at 7 reflexivity | assign_into ].
Ltac k_call Hf vout := k_seq ltac:(s_call Hf vout).

Ltac s_read :=
  tryif (eapply eval_read_left with (l := 0); [reads | first [left; reflexivity | right; reflexivity]]) then idtac
  else tryif (eapply eval_read_right with (l := 0); [reads | first [left; reflexivity | right; reflexivity]]) then idtac
  else tryif (eapply eval_read_left; [reads | right; reflexivity]) then idtac
  else (eapply eval_read_right; [need eval_read_right 1 reads | need eval_read_right 2 ltac:(right; reflexivity)]).
Ltac k_read := k_seq ltac:(s_read).

(* A read through a shared borrow whose loan sits at [pl]; the value read may
   be a shared loan of any label. *)
Ltac s_read_via pl :=
  tryif (eapply eval_read_left with (l := 0); [split; [addr_via pl | applies] | left; reflexivity]) then idtac
  else tryif (eapply eval_read_right with (l := 0); [split; [addr_via pl | applies] | left; reflexivity]) then idtac
  else tryif (eapply eval_read_left; [split; [addr_via pl | applies] | right; reflexivity]) then idtac
  else (eapply eval_read_right;
        [ need eval_read_right 1 ltac:(split; [addr_via pl | applies])
        | need eval_read_right 2 ltac:(right; reflexivity) ]).
Ltac k_read_via pl := k_seq ltac:(s_read_via pl).

(* A read of a symbolic sum forks the run; the two continuations are left as
   two goals. *)
Ltac k_read_sym :=
  eapply eval_seq_units2;
  [ eapply eval_read_sym;
    [ need eval_read_sym 1 reads | need eval_read_sym 2 updates | need eval_read_sym 3 updates ]
  | |]; simpl.

Ltac k_end_mut_bor pl pb :=
  eapply EReorg;
  [ lazymatch pl with
    | at_ (InAbs ?rr ?ii) =>
        eapply reorg_end_mut_bor_abs_at with (r := rr) (i := ii) (fpb := pb);
        [ need reorg_end_mut_bor_abs_at 1 applies | need reorg_end_mut_bor_abs_at 2 not_inside
        | need reorg_end_mut_bor_abs_at 3 not_abs | need reorg_end_mut_bor_abs_at 4 side
        | need reorg_end_mut_bor_abs_at 5 side | need reorg_end_mut_bor_abs_at 6 updates
        | need reorg_end_mut_bor_abs_at 7 reflexivity | need reorg_end_mut_bor_abs_at 8 reflexivity ]
    | _ =>
        eapply reorg_end_mut_bor_at with (fpl := pl) (fpb := pb);
        [ need reorg_end_mut_bor_at 1 applies | need reorg_end_mut_bor_at 2 not_inside
        | need reorg_end_mut_bor_at 3 not_abs | need reorg_end_mut_bor_at 4 not_abs
        | need reorg_end_mut_bor_at 5 side | need reorg_end_mut_bor_at 6 updates
        | need reorg_end_mut_bor_at 7 applies | need reorg_end_mut_bor_at 8 updates
        | need reorg_end_mut_bor_at 9 reflexivity ]
    end |];
  try unfold del_abs_elem; simpl.

Ltac k_end_shr_bor pl pb :=
  eapply EReorg;
  [ eapply reorg_end_shr_bor_at with (fp := pb);
    [ need reorg_end_shr_bor_at 1 applies | need reorg_end_shr_bor_at 2 not_inside
    | need reorg_end_shr_bor_at 3 not_abs
    | need reorg_end_shr_bor_at 4 ltac:(eapply SCSL with (fp := pl); [applies | constructor])
    | need reorg_end_shr_bor_at 5 updates ] |];
  simpl.

(* The first subgoal is left for last: it is decided once [applies] has
   fixed the loan's label. *)
Ltac k_end_shr_loan pl :=
  eapply EReorg;
  [ lazymatch pl with
    | at_ (InAbs ?rr ?ii) =>
        eapply reorg_end_shr_loan_abs_at with (r := rr) (i := ii);
        [ | need reorg_end_shr_loan_abs_at 2 reflexivity | ];
        [ need reorg_end_shr_loan_abs_at 1 side | need reorg_end_shr_loan_abs_at 3 side ]
    | _ =>
        eapply reorg_end_shr_loan_at with (fp := pl);
        [ idtac | need reorg_end_shr_loan_at 2 applies | need reorg_end_shr_loan_at 3 not_abs
        | need reorg_end_shr_loan_at 4 updates ];
        need reorg_end_shr_loan_at 1 side
    end |];
  simpl.

Ltac k_end_abs idx :=
  eapply EReorg;
  [ eapply reorg_end_abs_at with (r := idx);
    [ need reorg_end_abs_at 1 reflexivity | need reorg_end_abs_at 2 reflexivity ] |];
  simpl.

Ltac k_ret := apply EReturn.

(* One goal per result of the body. *)
Ltac exits := repeat (apply Forall_cons; [|]); try apply Forall_nil.

(* The two drops of the exit, then every anon turned into abstractions,
   the location-free ones into none. *)
Ltac exit_std :=
  apply exit_ret; [not_abs | not_abs | side | side | side | side |]; simpl;
  eapply rt_trans; [apply le_anons_abs_all; reflexivity |]; simpl.

(** Moving one leaf out of a place: the exit's component-wise version of
    [le_move_var], for locals and arguments of pair type. *)
Lemma le_move_at (o o' : state)(fp : full_path)(v : val) :
  fp_applies fp o v -> state_updates fp o (VBot (ty_of v)) o' ->
  ~ has_outer_loan v -> ~ dp_inside_borrowed_val (snd fp) -> (forall r i, fst fp <> InAbs r i) ->
  (forall ta tb, ty_of v <> TPair ta tb) ->
  le_sharp o (push_anon v o').
Proof.
  intros Hfp Hup Hnl Hin Habs Hnp; eapply rt_step; eapply LeMoveValue; try eassumption.
  intros [[r [i E]] | E]; [exact (Habs r i E) | exact (Hin E)].
Qed.

Ltac k_move_out px :=
  eapply rt_trans;
    [eapply le_move_at with (fp := px);
       [applies | updates | side | not_inside | not_abs | not_abs] |];
    simpl.

Ltac k_symbolize px :=
  eapply rt_trans;
    [eapply le_symbolize_at with (fp := px);
       [applies | updates | side | side | side | not_abs] |];
    simpl.
