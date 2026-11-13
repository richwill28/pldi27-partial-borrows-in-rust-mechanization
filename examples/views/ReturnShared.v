(*! The checked function, in Rust with view types:

      fn get0(inv: &{0, mut 1} (bool, bool)) -> &bool {
          inv.1 = true;
          &inv.0
      }

    A double view: writes through its mutable part, returns a shared
    reference to its shared part.  The returned reference reuses the shared
    loan the entry abstraction holds; at the exit the view's mutable borrow
    cancels its loan and its shared borrow is dropped, the loan staying with
    the returned reference. *)

Require Import Mechanization.semantics.views.symbolic.SymbolicSemantics.
Require Import Mechanization.proofs.views.symbolic.SymbolicSemantics.
Require Import Mechanization.examples.views.kit.CheckKit.
Require Import Mechanization.examples.views.Prelude.
From Stdlib Require Import List String Relations.
Import ListNotations.
Open Scope string_scope.

Definition tdouble : ty := TRef (DoubleView TShr TMut) tpair.
Definition tret : ty := TRef (SingleView VPEpsilon TShr) tbool.

Definition get0 : fndecl := {|
  name := "get0";
  arg := tdouble; local := TUnit; ret := tret;
  body := block [$( [*inv] . 1 ) ::= RvOp op_true;
                 $( retv ) ::= RvBorrow (SingleView VPEpsilon TShr) $( [*inv] . 0 );
                 SRet]
|}.

(** The caller's borrows of the two parts, held by its region: shared [0]
    of [.0], mutable [1] of [.1]. *)
Definition e0 : val := VBorrow tbool (SingleBorrow VPEpsilon (BShared 0 tbool)).
Definition e1 : val := VBorrow tbool (SingleBorrow VPEpsilon (BMut 1 (VIgnored tbool))).
(** The loans of the argument view [z]: shared [2], mutable [3]. *)
Definition l2 : val := VShrLoan 2 sb.
Definition l3 : val := VMutLoan 3 tbool.
Definition z (v : val) : val := VBorrow tpair (DoubleBorrow (BShared 2 tbool) (BMut 3 v)).

(** The returned reference: a shared borrow of the loan [2]. *)
Definition r2 : val := VBorrow tbool (SingleBorrow VPEpsilon (BShared 2 tbool)).

(** The abstraction [z] becomes at the exit: one per entry. *)
Definition z_shr : val := VBorrow tbool (SingleBorrow VPEpsilon (BShared 2 tbool)).
Definition z_mut : val := VBorrow tbool (SingleBorrow VPEpsilon (BMut 3 (VIgnored tbool))).

Definition h0 : state := {|
  vars := {| inv := z sb; locv := VBot TUnit; retv := VBot tret |};
  anons := []; abs := [[e0; e1; l2; l3]] |}.

Definition h1 : state := {|
  vars := {| inv := z vtrue; locv := VBot TUnit; retv := VBot tret |};
  anons := [sb]; abs := [[e0; e1; l2; l3]] |}.

Definition h2 : state := {|
  vars := {| inv := z vtrue; locv := VBot TUnit; retv := r2 |};
  anons := [VBot tret; sb]; abs := [[e0; e1; l2; l3]] |}.

(** The output signature: the caller's borrows, and the shared loan of the
    returned reference. *)
Definition h_out : state := {|
  vars := {| inv := bot_of tdouble; locv := bot_of TUnit; retv := r2 |};
  anons := []; abs := [[e0; e1; l2]] |}.

Lemma step1 (pr : program) : stmt_evals pr h0 ($( [*inv] . 1 ) ::= RvOp op_true) [(RUnit, h1)].
Proof. v_assign_op. Qed.

Lemma step2 (pr : program) :
  stmt_evals pr h1 ($( retv ) ::= RvBorrow (SingleView VPEpsilon TShr) $( [*inv] . 0 )) [(RUnit, h2)].
Proof. v_assign_borrow r2. Qed.

Lemma exit : le_sharp h2 h_out.
Proof.
  v_le_move (Var InVar, @nil dp_segment).
  v_le_to_abs.
  v_le_perm_abs [[e0; e1; l2; l3]; [z_mut]; [z_shr]].
  v_le_perm_in_abs [l3; e0; e1; l2].
  v_le_merge.
  v_le_merge.
  v_le_drop_anons.
  apply rt_refl.
Qed.

Lemma get0_checks (pr : program) : borrow_checks pr get0.
Proof.
  exists h0, h_out, [(RRet, h2)].
  split; [| split].
  - apply (FnInitEndStates get0 [e0; e1] (z (sym_of tbool)) [e0; e1; l2; l3] r2 [e0; e1; l2]).
    + apply InitExternBorrow; apply InitExternDouble;
        [apply InitExternShared; reflexivity | apply InitExternMut; reflexivity | v_abs_disjoint].
    + exists [l2; l3]; split; [| split; [v_ext_fresh | reflexivity]].
      apply ProjOutputBorrow; apply ProjOutputDouble;
        [apply ProjOutputShared; reflexivity | apply ProjOutputMut; reflexivity | v_abs_disjoint].
    + exists [l2]; split; [| split; [v_ext_fresh | reflexivity]].
      apply ProjOutputBorrow; apply (ProjOutputSingle tbool VPEpsilon TShr tbool); [reflexivity |].
      apply ProjOutputShared; reflexivity.
  - cbn [body get0].
    eapply seq_unit; [apply step1 |].
    eapply seq_unit; [apply step2 | constructor].
  - intros [r o] [E | []]; injection E as <- <-; right; split; [reflexivity | exact exit].
Qed.
