(*! The checked function, in Rust with view types:

      fn shared(mut inv: (bool, bool)) {
          let locv0 = &{0} inv;
          let locv1 = &{0, mut 1} inv;
          locv1.1 = true;
          if locv0.0 {}
      }

    A shared view of [inv.0] next to a double view that shares [inv.0]
    again and lends [inv.1] mutably: both views read [inv.0] through one
    shared loan, the double view writes [inv.1].  [locv0] and [locv1] are
    the two parts of the local slot [locv]. *)

Require Import Mechanization.semantics.views.symbolic.SymbolicSemantics.
Require Import Mechanization.proofs.views.symbolic.SymbolicSemantics.
Require Import Mechanization.examples.views.kit.CheckKit.
Require Import Mechanization.examples.views.Prelude.
From Stdlib Require Import List String Relations.
Import ListNotations.
Open Scope string_scope.

Definition tshr0 : ty := TRef (SingleView VP0 TShr) tpair.
Definition tdouble : ty := TRef (DoubleView TShr TMut) tpair.

Definition shared : fndecl := {|
  name := "shared";
  arg := tpair; local := TPair tshr0 tdouble; ret := TUnit;
  body := block [$( locv . 0 ) ::= RvBorrow (SingleView VP0 TShr) $( inv );
                 $( locv . 1 ) ::= RvBorrow (DoubleView TShr TMut) $( inv );
                 $( [*[locv . 1]] . 1 ) ::= RvOp op_true;
                 read $( [*[locv . 0]] . 0 );
                 $( retv ) ::= RvOp OpUnit;
                 SRet]
|}.

Definition r0 : val := VBorrow tpair (SingleBorrow VP0 (BShared 0 tbool)).
Definition d (v : val) : val := VBorrow tpair (DoubleBorrow (BShared 0 tbool) (BMut 1 v)).

(** The two values the read of the symbolic [inv.0] splits into. *)
Definition cl : val := VLeft (VSymbolic TUnit) TUnit.
Definition cr : val := VRight TUnit (VSymbolic TUnit).

Definition s0 : state := {|
  vars := {| inv := VPair sb sb; locv := VPair (VBot tshr0) (VBot tdouble); retv := VBot TUnit |};
  anons := []; abs := [[]] |}.

Definition s1 : state := {|
  vars := {| inv := VPair (VShrLoan 0 sb) sb; locv := VPair r0 (VBot tdouble); retv := VBot TUnit |};
  anons := [VBot tshr0]; abs := [[]] |}.

(** The double view reuses the shared loan of [inv.0]. *)
Definition s2 : state := {|
  vars := {| inv := VPair (VShrLoan 0 sb) (VMutLoan 1 tbool); locv := VPair r0 (d sb); retv := VBot TUnit |};
  anons := [VBot tdouble; VBot tshr0]; abs := [[]] |}.

Definition s3 : state := {|
  vars := {| inv := VPair (VShrLoan 0 sb) (VMutLoan 1 tbool); locv := VPair r0 (d vtrue); retv := VBot TUnit |};
  anons := [sb; VBot tdouble; VBot tshr0]; abs := [[]] |}.

Definition s4 (c : val) : state := {|
  vars := {| inv := VPair (VShrLoan 0 c) (VMutLoan 1 tbool); locv := VPair r0 (d vtrue); retv := VBot TUnit |};
  anons := [sb; VBot tdouble; VBot tshr0]; abs := [[]] |}.

Definition s_end (c : val) : state := {|
  vars := {| inv := VPair c vtrue; locv := VPair (VBot tshr0) (VBot tdouble); retv := VUnit |};
  anons := [VBot TUnit; sb; VBot tdouble; VBot tshr0]; abs := [[]] |}.

Definition o1 : state := {|
  vars := {| inv := bot_of tpair; locv := bot_of (TPair tshr0 tdouble); retv := VSymbolic TUnit |};
  anons := []; abs := [[]] |}.

Lemma step1 (pr : program) :
  stmt_evals pr s0 ($( locv . 0 ) ::= RvBorrow (SingleView VP0 TShr) $( inv )) [(RUnit, s1)].
Proof. v_assign_borrow r0. Qed.

Lemma step2 (pr : program) :
  stmt_evals pr s1 ($( locv . 1 ) ::= RvBorrow (DoubleView TShr TMut) $( inv )) [(RUnit, s2)].
Proof. v_assign_borrow (d sb). Qed.

Lemma step3 (pr : program) : stmt_evals pr s2 ($( [*[locv . 1]] . 1 ) ::= RvOp op_true) [(RUnit, s3)].
Proof. v_assign_op. Qed.

Lemma step4 (pr : program) :
  stmt_evals pr s3 (read $( [*[locv . 0]] . 0 )) [(RUnit, s4 cl); (RUnit, s4 cr)].
Proof. v_read. Qed.

Lemma tail (pr : program) (c : val) :
  c = cl \/ c = cr ->
  stmt_evals pr (s4 c) (SSeq ($( retv ) ::= RvOp OpUnit) SRet) [(RRet, s_end c)].
Proof.
  intros [-> | ->];
    (eapply seq_unit; [v_assign_op |];
     eapply reorgs_by; [| constructor];
     eapply rt_trans; [v_end_shr (Var LocVar, [PiProj 0]) |];
     eapply rt_trans; [v_drop_dead (Var LocVar, [PiProj 0]) |];
     eapply rt_trans; [v_end_shr (Var LocVar, [PiProj 1]) |];
     eapply rt_trans; [v_end_mut (Var LocVar, [PiProj 1]) (Var InVar, [PiProj 1]) |];
     eapply rt_trans; [v_drop_dead (Var LocVar, [PiProj 1]) |];
     v_end_shr_loan (Var InVar, [PiProj 0])).
Qed.

Lemma exit (c : val) : c = cl \/ c = cr -> le_sharp (s_end c) o1.
Proof.
  intros [-> | ->];
    (v_le_move (Var InVar, [PiProj 0]);
     v_le_move (Var InVar, [PiProj 1]);
     v_le_symbolic (Var RetVar, @nil dp_segment);
     v_le_drop_anons;
     apply rt_refl).
Qed.

Lemma shared_checks (pr : program) : borrow_checks pr shared.
Proof.
  exists s0, o1, [(RRet, s_end cl); (RRet, s_end cr)].
  split; [| split].
  - apply (FnInitEndStates shared [] (sym_of tpair) [] (VSymbolic TUnit) []).
    + constructor; reflexivity.
    + exists []; split; [constructor; reflexivity | split; [intros ? [? [[] _]] | reflexivity]].
    + exists []; split; [apply (ProjOutputSymbolic TUnit); reflexivity | split; [intros ? [? [[] _]] | reflexivity]].
  - cbn [body shared].
    eapply seq_unit; [apply step1 |].
    eapply seq_unit; [apply step2 |].
    eapply seq_unit; [apply step3 |].
    change [(RRet, s_end cl); (RRet, s_end cr)] with ([(RRet, s_end cl)] ++ [(RRet, s_end cr)])%list.
    eapply seq_two; [apply step4 | apply tail; left | apply tail; right]; reflexivity.
  - intros [r o] [E | [E | []]]; injection E as <- <-; right; split; try reflexivity;
      apply exit; [left | right]; reflexivity.
Qed.
