(*! The checked function, in Rust with view types:

      fn get1(inv: &{mut 1} (bool, bool)) -> &mut bool {
          &mut inv.1
      }

    Returns a reference into the part its view covers.  At the exit the
    view still holds the loan of the returned reference; the view becomes
    an abstraction that passes that loan on to the caller. *)

Require Import Mechanization.semantics.views.symbolic.SymbolicSemantics.
Require Import Mechanization.proofs.views.symbolic.SymbolicSemantics.
Require Import Mechanization.examples.views.kit.CheckKit.
Require Import Mechanization.examples.views.Prelude.
From Stdlib Require Import List String Relations.
Import ListNotations.
Open Scope string_scope.

Definition tref1 : ty := TRef (SingleView VP1 TMut) tpair.
Definition tret : ty := TRef (SingleView VPEpsilon TMut) tbool.

Definition get1 : fndecl := {|
  name := "get1";
  arg := tref1; local := TUnit; ret := tret;
  body := block [$( retv ) ::= RvBorrow (SingleView VPEpsilon TMut) $( [*inv] . 1 );
                 SRet]
|}.

(** The caller's borrow [0] of the part, held by its region, and the loan
    [1] of the argument view [y]. *)
Definition e0 : val := VBorrow tbool (SingleBorrow VPEpsilon (BMut 0 (VIgnored tbool))).
Definition l1 : val := VMutLoan 1 tbool.
Definition y (v : val) : val := VBorrow tpair (SingleBorrow VP1 (BMut 1 v)).

(** The returned reference and its loan. *)
Definition r2 : val := VBorrow tbool (SingleBorrow VPEpsilon (BMut 2 sb)).
Definition l2 : val := VMutLoan 2 tbool.

Definition g0 : state := {|
  vars := {| inv := y sb; locv := VBot TUnit; retv := VBot tret |};
  anons := []; abs := [[e0; l1]] |}.

(** The part behind the view is lent to the returned reference. *)
Definition g1 : state := {|
  vars := {| inv := y l2; locv := VBot TUnit; retv := r2 |};
  anons := [VBot tret]; abs := [[e0; l1]] |}.

(** The output signature: the caller's borrow, and the loan of the
    returned reference. *)
Definition g_out : state := {|
  vars := {| inv := bot_of tref1; locv := bot_of TUnit; retv := r2 |};
  anons := []; abs := [[e0; l2]] |}.

Lemma step1 (pr : program) :
  stmt_evals pr g0 ($( retv ) ::= RvBorrow (SingleView VPEpsilon TMut) $( [*inv] . 1 )) [(RUnit, g1)].
Proof. v_assign_borrow r2. Qed.

(** [y] becomes the abstraction [[borrow 1; l2]]; merged after [[l1; e0]],
    borrow [1] cancels [l1] and leaves [[e0; l2]]. *)
Lemma exit : le_sharp g1 g_out.
Proof.
  v_le_move (Var InVar, @nil dp_segment).
  v_le_to_abs.
  v_le_perm_abs [[e0; l1]; [VBorrow tbool (SingleBorrow VPEpsilon (BMut 1 (VIgnored tbool))); l2]].
  v_le_perm_in_abs [l1; e0].
  v_le_merge.
  v_le_drop_anons.
  apply rt_refl.
Qed.

Lemma get1_checks (pr : program) : borrow_checks pr get1.
Proof.
  exists g0, g_out, [(RRet, g1)].
  split; [| split].
  - apply (FnInitEndStates get1 [e0] (y (sym_of tbool)) [e0; l1] r2 [e0; l2]).
    + apply InitExternBorrow; apply (InitExternSingle tpair VP1 TMut tbool); [reflexivity |].
      apply InitExternMut; reflexivity.
    + exists [l1]; split; [| split; [v_ext_fresh | reflexivity]].
      apply ProjOutputBorrow; apply (ProjOutputSingle tpair VP1 TMut tbool); [reflexivity |].
      apply ProjOutputMut; reflexivity.
    + exists [l2]; split; [| split; [v_ext_fresh | reflexivity]].
      apply ProjOutputBorrow; apply (ProjOutputSingle tbool VPEpsilon TMut tbool); [reflexivity |].
      apply ProjOutputMut; reflexivity.
  - cbn [body get1].
    eapply seq_unit; [apply step1 | constructor].
  - intros [r o] [E | []]; injection E as <- <-; right; split; [reflexivity | exact exit].
Qed.
