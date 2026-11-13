(*! The checked functions, in Rust with view types:

      fn get1(inv: &{mut 1} (bool, bool)) -> &mut bool {
          &mut inv.1
      }

      fn caller(mut inv: (bool, bool)) {
          let locv0 = &{mut 1} inv;
          let locv1 = get1(locv0);
          *locv1 = true;
          inv.1 = false;
      }

    [get1] is the function of [ReturnRef.v].  [caller] gets back a
    reference into [inv.1] through it, writes through that reference, then
    writes [inv.1] itself.  Before the last write the returned reference
    ends, then the call's abstraction, then the view [locv0], which gives
    [inv.1] back.  [locv0] and [locv1] are the two parts of the local slot
    [locv]. *)

Require Import Mechanization.semantics.views.symbolic.SymbolicSemantics.
Require Import Mechanization.proofs.views.symbolic.SymbolicSemantics.
Require Import Mechanization.examples.views.kit.CheckKit.
Require Import Mechanization.examples.views.Prelude.
Require Mechanization.examples.views.ReturnRef.
From Stdlib Require Import List String Relations.
Import ListNotations.
Open Scope string_scope.

Module RR := Mechanization.examples.views.ReturnRef.

Definition tref1 : ty := TRef (SingleView VP1 TMut) tpair.
Definition tret : ty := TRef (SingleView VPEpsilon TMut) tbool.

Definition caller : fndecl := {|
  name := "caller";
  arg := tpair; local := TPair tref1 tret; ret := TUnit;
  body := block [$( locv . 0 ) ::= RvBorrow (SingleView VP1 TMut) $( inv );
                 SCall $( locv . 1 ) "get1" (OpMove $( locv . 0 ));
                 $( *[locv . 1] ) ::= RvOp op_true;
                 $( inv . 1 ) ::= RvOp op_false;
                 $( retv ) ::= RvOp OpUnit;
                 SRet]
|}.

Definition pr : program := [("get1", RR.get1); ("caller", caller)].

Definition m1 (v : val) : val := VBorrow tpair (SingleBorrow VP1 (BMut 0 v)).

(** The call's abstraction: the view's entry, its content left to the
    callee, and the loan of the returned reference [r1]. *)
Definition e0 : val := VBorrow tbool (SingleBorrow VPEpsilon (BMut 0 (VIgnored tbool))).
Definition l1 : val := VMutLoan 1 tbool.
Definition r1 (v : val) : val := VBorrow tbool (SingleBorrow VPEpsilon (BMut 1 v)).

Definition c0 : state := {|
  vars := {| inv := VPair sb sb; locv := VPair (VBot tref1) (VBot tret); retv := VBot TUnit |};
  anons := []; abs := [[]] |}.

Definition c1 : state := {|
  vars := {| inv := VPair sb (VMutLoan 0 tbool); locv := VPair (m1 sb) (VBot tret); retv := VBot TUnit |};
  anons := [VBot tref1]; abs := [[]] |}.

Definition c2 : state := {|
  vars := {| inv := VPair sb (VMutLoan 0 tbool); locv := VPair (VBot tref1) (r1 sb); retv := VBot TUnit |};
  anons := [VBot tret; VBot tref1]; abs := [[e0; l1]; []] |}.

Definition c3 : state := {|
  vars := {| inv := VPair sb (VMutLoan 0 tbool); locv := VPair (VBot tref1) (r1 vtrue); retv := VBot TUnit |};
  anons := [sb; VBot tret; VBot tref1]; abs := [[e0; l1]; []] |}.

(** [inv.1] back: a fresh symbolic, as the call's abstraction hides what
    happened to it. *)
Definition c4 : state := {|
  vars := {| inv := VPair sb sb; locv := VPair (VBot tref1) (VBot tret); retv := VBot TUnit |};
  anons := [VBot tret; sb; VBot tret; VBot tref1]; abs := [[]] |}.

Definition c5 : state := {|
  vars := {| inv := VPair sb vfalse; locv := VPair (VBot tref1) (VBot tret); retv := VBot TUnit |};
  anons := [sb; VBot tret; sb; VBot tret; VBot tref1]; abs := [[]] |}.

Definition c6 : state := {|
  vars := {| inv := VPair sb vfalse; locv := VPair (VBot tref1) (VBot tret); retv := VUnit |};
  anons := [VBot TUnit; sb; VBot tret; sb; VBot tret; VBot tref1]; abs := [[]] |}.

Definition c_out : state := {|
  vars := {| inv := bot_of tpair; locv := bot_of (TPair tref1 tret); retv := VSymbolic TUnit |};
  anons := []; abs := [[]] |}.

Lemma step1 : stmt_evals pr c0 ($( locv . 0 ) ::= RvBorrow (SingleView VP1 TMut) $( inv )) [(RUnit, c1)].
Proof. v_assign_borrow (m1 sb). Qed.

Lemma step2 : stmt_evals pr c1 (SCall $( locv . 1 ) "get1" (OpMove $( locv . 0 ))) [(RUnit, c2)].
Proof. v_call_ret (r1 sb). Qed.

Lemma step3 : stmt_evals pr c2 ($( *[locv . 1] ) ::= RvOp op_true) [(RUnit, c3)].
Proof. v_assign_op. Qed.

(** The returned reference gives [true] to its loan in the call's
    abstraction, which drops it; the abstraction then holds only the
    view's entry and ends; that entry gives [inv.1] back. *)
Lemma give_back_inv1 : clos_refl_trans _ env_reorg c3 c4.
Proof.
  eapply rt_trans; [v_end_mut_abs (Var LocVar, [PiProj 1]) 0 1 |].
  eapply rt_trans; [v_drop_dead (Var LocVar, [PiProj 1]) |].
  eapply rt_trans; [v_end_abs |].
  eapply rt_trans; [v_end_mut (Anon 0, @nil dp_segment) (Var InVar, [PiProj 1]) |].
  v_drop_dead (Anon 0, @nil dp_segment).
Qed.

Lemma step4 : stmt_evals pr c4 ($( inv . 1 ) ::= RvOp op_false) [(RUnit, c5)].
Proof. v_assign_op. Qed.

Lemma step5 : stmt_evals pr c5 ($( retv ) ::= RvOp OpUnit) [(RUnit, c6)].
Proof. v_assign_op. Qed.

Lemma exit : le_sharp c6 c_out.
Proof.
  v_le_move (Var InVar, [PiProj 0]).
  v_le_move (Var InVar, [PiProj 1]).
  v_le_symbolic (Var RetVar, @nil dp_segment).
  v_le_drop_anons.
  apply rt_refl.
Qed.

Lemma caller_checks : borrow_checks pr caller.
Proof.
  exists c0, c_out, [(RRet, c6)].
  split; [| split].
  - apply (FnInitEndStates caller [] (sym_of tpair) [] (VSymbolic TUnit) []).
    + constructor; reflexivity.
    + exists []; split; [constructor; reflexivity | split; [v_ext_fresh | reflexivity]].
    + exists []; split; [apply (ProjOutputSymbolic TUnit); reflexivity | split; [v_ext_fresh | reflexivity]].
  - cbn [body caller].
    eapply seq_unit; [apply step1 |].
    eapply seq_unit; [apply step2 |].
    eapply seq_unit; [apply step3 |].
    eapply reorgs_by; [exact give_back_inv1 |].
    eapply seq_unit; [apply step4 |].
    eapply seq_unit; [apply step5 | constructor].
  - intros [r o] [E | []]; injection E as <- <-; right; split; [reflexivity | exact exit].
Qed.

Lemma pr_checks : forall f d, In (f, d) pr -> borrow_checks pr d.
Proof.
  intros f d [E | [E | []]]; injection E as <- <-; [apply RR.get1_checks | apply caller_checks].
Qed.
