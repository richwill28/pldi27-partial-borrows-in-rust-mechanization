(*! The checked functions, in Rust with view types:

      fn write0(inv: &{mut 0} (bool, bool)) {
          inv.0 = true;
      }

      fn caller(mut inv: (bool, bool)) {
          let locv0 = &{mut 1} inv;
          let locv1 = &{mut 0} inv;
          write0(locv1);
          locv0.1 = true;
      }

    [write0] writes through the one part its view covers.  [caller] passes
    a view of [inv.0] to it while its own view of [inv.1] stays alive, and
    writes through that view after the call.  [locv0] and [locv1] are the
    two parts of the local slot [locv]; the call's unit result goes to
    [retv]. *)

Require Import Mechanization.semantics.views.symbolic.SymbolicSemantics.
Require Import Mechanization.proofs.views.symbolic.SymbolicSemantics.
Require Import Mechanization.examples.views.kit.CheckKit.
Require Import Mechanization.examples.views.Prelude.
From Stdlib Require Import List String Relations.
Import ListNotations.
Open Scope string_scope.

Definition tref0 : ty := TRef (SingleView VP0 TMut) tpair.
Definition tref1 : ty := TRef (SingleView VP1 TMut) tpair.

Definition write0 : fndecl := {|
  name := "write0";
  arg := tref0; local := TUnit; ret := TUnit;
  body := block [$( [*inv] . 0 ) ::= RvOp op_true;
                 $( retv ) ::= RvOp OpUnit;
                 SRet]
|}.

Definition caller : fndecl := {|
  name := "caller";
  arg := tpair; local := TPair tref1 tref0; ret := TUnit;
  body := block [$( locv . 0 ) ::= RvBorrow (SingleView VP1 TMut) $( inv );
                 $( locv . 1 ) ::= RvBorrow (SingleView VP0 TMut) $( inv );
                 SCall $( retv ) "write0" (OpMove $( locv . 1 ));
                 $( [*[locv . 0]] . 1 ) ::= RvOp op_true;
                 SRet]
|}.

Definition pr : program := [("write0", write0); ("caller", caller)].

(** * [write0] *)

(** The caller's borrow [0] of the part, held by its region, and the loan
    [1] of the argument view [y]. *)
Definition w_e0 : val := VBorrow tbool (SingleBorrow VPEpsilon (BMut 0 (VIgnored tbool))).
Definition w_l1 : val := VMutLoan 1 tbool.
Definition y (v : val) : val := VBorrow tpair (SingleBorrow VP0 (BMut 1 v)).

Definition w0 : state := {|
  vars := {| inv := y sb; locv := VBot TUnit; retv := VBot TUnit |};
  anons := []; abs := [[w_e0; w_l1]] |}.

Definition w1 : state := {|
  vars := {| inv := y vtrue; locv := VBot TUnit; retv := VBot TUnit |};
  anons := [sb]; abs := [[w_e0; w_l1]] |}.

Definition w2 : state := {|
  vars := {| inv := y vtrue; locv := VBot TUnit; retv := VUnit |};
  anons := [VBot TUnit; sb]; abs := [[w_e0; w_l1]] |}.

Definition w_out : state := {|
  vars := {| inv := bot_of tref0; locv := bot_of TUnit; retv := VSymbolic TUnit |};
  anons := []; abs := [[w_e0]] |}.

Lemma w_step1 : stmt_evals pr w0 ($( [*inv] . 0 ) ::= RvOp op_true) [(RUnit, w1)].
Proof. v_assign_op. Qed.

Lemma w_step2 : stmt_evals pr w1 ($( retv ) ::= RvOp OpUnit) [(RUnit, w2)].
Proof. v_assign_op. Qed.

Lemma w_exit : le_sharp w2 w_out.
Proof.
  v_le_symbolic (Var RetVar, @nil dp_segment).
  v_le_move (Var InVar, @nil dp_segment).
  v_le_to_abs.
  v_le_perm_abs [[w_e0; w_l1]; [VBorrow tbool (SingleBorrow VPEpsilon (BMut 1 (VIgnored tbool)))]].
  v_le_perm_in_abs [w_l1; w_e0].
  v_le_merge.
  v_le_drop_anons.
  apply rt_refl.
Qed.

Lemma write0_checks : borrow_checks pr write0.
Proof.
  exists w0, w_out, [(RRet, w2)].
  split; [| split].
  - apply (FnInitEndStates write0 [w_e0] (y (sym_of tbool)) [w_e0; w_l1] (VSymbolic TUnit) [w_e0]).
    + apply InitExternBorrow; apply (InitExternSingle tpair VP0 TMut tbool); [reflexivity |].
      apply InitExternMut; reflexivity.
    + exists [w_l1]; split; [| split; [v_ext_fresh | reflexivity]].
      apply ProjOutputBorrow; apply (ProjOutputSingle tpair VP0 TMut tbool); [reflexivity |].
      apply ProjOutputMut; reflexivity.
    + exists []; split; [apply (ProjOutputSymbolic TUnit); reflexivity | split; [v_ext_fresh | reflexivity]].
  - cbn [body write0].
    eapply seq_unit; [apply w_step1 |].
    eapply seq_unit; [apply w_step2 |].
    constructor.
  - intros [r o] [E | []]; injection E as <- <-; right; split; [reflexivity | exact w_exit].
Qed.

(** * [caller] *)

Definition m1 (v : val) : val := VBorrow tpair (SingleBorrow VP1 (BMut 0 v)).
Definition m0 (v : val) : val := VBorrow tpair (SingleBorrow VP0 (BMut 1 v)).

(** The abstraction of the call: the view of [inv.0], its content left to
    the callee. *)
Definition e1 : val := VBorrow tbool (SingleBorrow VPEpsilon (BMut 1 (VIgnored tbool))).

Definition c0 : state := {|
  vars := {| inv := VPair sb sb; locv := VPair (VBot tref1) (VBot tref0); retv := VBot TUnit |};
  anons := []; abs := [[]] |}.

Definition c1 : state := {|
  vars := {| inv := VPair sb (VMutLoan 0 tbool); locv := VPair (m1 sb) (VBot tref0); retv := VBot TUnit |};
  anons := [VBot tref1]; abs := [[]] |}.

Definition c2 : state := {|
  vars := {| inv := VPair (VMutLoan 1 tbool) (VMutLoan 0 tbool); locv := VPair (m1 sb) (m0 sb);
             retv := VBot TUnit |};
  anons := [VBot tref0; VBot tref1]; abs := [[]] |}.

(** After the call: the view of [inv.0] is in the call's abstraction. *)
Definition c3 : state := {|
  vars := {| inv := VPair (VMutLoan 1 tbool) (VMutLoan 0 tbool); locv := VPair (m1 sb) (VBot tref0);
             retv := VSymbolic TUnit |};
  anons := [VBot TUnit; VBot tref0; VBot tref1]; abs := [[e1]; []] |}.

(** The call's abstraction ended: [inv.0] is back, a fresh symbolic. *)
Definition c4 : state := {|
  vars := {| inv := VPair sb (VMutLoan 0 tbool); locv := VPair (m1 sb) (VBot tref0);
             retv := VSymbolic TUnit |};
  anons := [VBot (TRef (SingleView VPEpsilon TMut) tbool); VBot TUnit; VBot tref0; VBot tref1];
  abs := [[]] |}.

Definition c5 : state := {|
  vars := {| inv := VPair sb (VMutLoan 0 tbool); locv := VPair (m1 vtrue) (VBot tref0);
             retv := VSymbolic TUnit |};
  anons := [sb; VBot (TRef (SingleView VPEpsilon TMut) tbool); VBot TUnit; VBot tref0; VBot tref1];
  abs := [[]] |}.

Definition c_end : state := {|
  vars := {| inv := VPair sb vtrue; locv := VPair (VBot tref1) (VBot tref0); retv := VSymbolic TUnit |};
  anons := [sb; VBot (TRef (SingleView VPEpsilon TMut) tbool); VBot TUnit; VBot tref0; VBot tref1];
  abs := [[]] |}.

Definition c_out : state := {|
  vars := {| inv := bot_of tpair; locv := bot_of (TPair tref1 tref0); retv := VSymbolic TUnit |};
  anons := []; abs := [[]] |}.

Lemma c_step1 : stmt_evals pr c0 ($( locv . 0 ) ::= RvBorrow (SingleView VP1 TMut) $( inv )) [(RUnit, c1)].
Proof. v_assign_borrow (m1 sb). Qed.

Lemma c_step2 : stmt_evals pr c1 ($( locv . 1 ) ::= RvBorrow (SingleView VP0 TMut) $( inv )) [(RUnit, c2)].
Proof. v_assign_borrow (m0 sb). Qed.

Lemma c_step3 : stmt_evals pr c2 (SCall $( retv ) "write0" (OpMove $( locv . 1 ))) [(RUnit, c3)].
Proof. v_call. Qed.

Lemma end_call : clos_refl_trans _ env_reorg c3 c4.
Proof.
  eapply rt_trans; [v_end_abs |].
  eapply rt_trans; [v_end_mut (Anon 0, @nil dp_segment) (Var InVar, [PiProj 0]) |].
  v_drop_dead (Anon 0, @nil dp_segment).
Qed.

Lemma c_step4 : stmt_evals pr c4 ($( [*[locv . 0]] . 1 ) ::= RvOp op_true) [(RUnit, c5)].
Proof. v_assign_op. Qed.

Lemma end_view : clos_refl_trans _ env_reorg c5 c_end.
Proof.
  eapply rt_trans; [v_end_mut (Var LocVar, [PiProj 0]) (Var InVar, [PiProj 1]) |].
  v_drop_dead (Var LocVar, [PiProj 0]).
Qed.

Lemma c_exit : le_sharp c_end c_out.
Proof.
  v_le_move (Var InVar, [PiProj 0]).
  v_le_move (Var InVar, [PiProj 1]).
  v_le_drop_anons.
  apply rt_refl.
Qed.

Lemma caller_checks : borrow_checks pr caller.
Proof.
  exists c0, c_out, [(RRet, c_end)].
  split; [| split].
  - apply (FnInitEndStates caller [] (sym_of tpair) [] (VSymbolic TUnit) []).
    + constructor; reflexivity.
    + exists []; split; [constructor; reflexivity | split; [v_ext_fresh | reflexivity]].
    + exists []; split; [apply (ProjOutputSymbolic TUnit); reflexivity | split; [v_ext_fresh | reflexivity]].
  - cbn [body caller].
    eapply seq_unit; [apply c_step1 |].
    eapply seq_unit; [apply c_step2 |].
    eapply seq_unit; [apply c_step3 |].
    eapply reorgs_by; [exact end_call |].
    eapply seq_unit; [apply c_step4 |].
    eapply reorgs_by; [exact end_view | constructor].
  - intros [r o] [E | []]; injection E as <- <-; right; split; [reflexivity | exact c_exit].
Qed.
