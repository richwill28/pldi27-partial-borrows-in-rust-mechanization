(*! The checked function, in Rust with view types:

      fn outside(mut inv: (bool, bool)) {
          let locv0 = &{mut 1} inv;
          let locv1 = inv.0;
          inv.0 = false;
          locv0.1 = true;
      }

    A view of [inv.1] leaves [inv.0] to its owner: while the view is alive,
    [inv.0] is moved out and written again.  [locv0] and [locv1] are the two
    parts of the local slot [locv]. *)

Require Import Mechanization.semantics.views.symbolic.SymbolicSemantics.
Require Import Mechanization.proofs.views.symbolic.SymbolicSemantics.
Require Import Mechanization.examples.views.kit.CheckKit.
Require Import Mechanization.examples.views.Prelude.
From Stdlib Require Import List String Relations.
Import ListNotations.
Open Scope string_scope.

Definition tref1 : ty := TRef (SingleView VP1 TMut) tpair.

Definition outside : fndecl := {|
  name := "outside";
  arg := tpair; local := TPair tref1 tbool; ret := TUnit;
  body := block [$( locv . 0 ) ::= RvBorrow (SingleView VP1 TMut) $( inv );
                 $( locv . 1 ) ::= RvOp (OpMove $( inv . 0 ));
                 $( inv . 0 ) ::= RvOp op_false;
                 $( [*[locv . 0]] . 1 ) ::= RvOp op_true;
                 $( retv ) ::= RvOp OpUnit;
                 SRet]
|}.

Definition b1 (v : val) : val := VBorrow tpair (SingleBorrow VP1 (BMut 0 v)).

Definition s0 : state := {|
  vars := {| inv := VPair sb sb; locv := VPair (VBot tref1) (VBot tbool); retv := VBot TUnit |};
  anons := []; abs := [[]] |}.

Definition s1 : state := {|
  vars := {| inv := VPair sb (VMutLoan 0 tbool); locv := VPair (b1 sb) (VBot tbool); retv := VBot TUnit |};
  anons := [VBot tref1]; abs := [[]] |}.

(** [inv.0] moved out next to the loan of [inv.1]. *)
Definition s2 : state := {|
  vars := {| inv := VPair (VBot tbool) (VMutLoan 0 tbool); locv := VPair (b1 sb) sb; retv := VBot TUnit |};
  anons := [VBot tbool; VBot tref1]; abs := [[]] |}.

Definition s3 : state := {|
  vars := {| inv := VPair vfalse (VMutLoan 0 tbool); locv := VPair (b1 sb) sb; retv := VBot TUnit |};
  anons := [VBot tbool; VBot tbool; VBot tref1]; abs := [[]] |}.

Definition s4 : state := {|
  vars := {| inv := VPair vfalse (VMutLoan 0 tbool); locv := VPair (b1 vtrue) sb; retv := VBot TUnit |};
  anons := [sb; VBot tbool; VBot tbool; VBot tref1]; abs := [[]] |}.

Definition s5 : state := {|
  vars := {| inv := VPair vfalse (VMutLoan 0 tbool); locv := VPair (b1 vtrue) sb; retv := VUnit |};
  anons := [VBot TUnit; sb; VBot tbool; VBot tbool; VBot tref1]; abs := [[]] |}.

Definition s_end : state := {|
  vars := {| inv := VPair vfalse vtrue; locv := VPair (VBot tref1) sb; retv := VUnit |};
  anons := [VBot TUnit; sb; VBot tbool; VBot tbool; VBot tref1]; abs := [[]] |}.

Lemma step1 (pr : program) :
  stmt_evals pr s0 ($( locv . 0 ) ::= RvBorrow (SingleView VP1 TMut) $( inv )) [(RUnit, s1)].
Proof. v_assign_borrow (b1 sb). Qed.

Lemma step2 (pr : program) : stmt_evals pr s1 ($( locv . 1 ) ::= RvOp (OpMove $( inv . 0 ))) [(RUnit, s2)].
Proof. v_assign_op. Qed.

Lemma step3 (pr : program) : stmt_evals pr s2 ($( inv . 0 ) ::= RvOp op_false) [(RUnit, s3)].
Proof. v_assign_op. Qed.

Lemma step4 (pr : program) : stmt_evals pr s3 ($( [*[locv . 0]] . 1 ) ::= RvOp op_true) [(RUnit, s4)].
Proof. v_assign_op. Qed.

Lemma step5 (pr : program) : stmt_evals pr s4 ($( retv ) ::= RvOp OpUnit) [(RUnit, s5)].
Proof. v_assign_op. Qed.

Lemma end_view : clos_refl_trans _ env_reorg s5 s_end.
Proof.
  eapply rt_trans; [v_end_mut (Var LocVar, [PiProj 0]) (Var InVar, [PiProj 1]) |].
  v_drop_dead (Var LocVar, [PiProj 0]).
Qed.

Lemma outside_checks (pr : program) : borrow_checks pr outside.
Proof.
  exists s0, {| vars := {| inv := bot_of tpair; locv := bot_of (TPair tref1 tbool); retv := VSymbolic TUnit |};
                anons := []; abs := [[]] |}, [(RRet, s_end)].
  split; [| split].
  - apply (FnInitEndStates outside [] (sym_of tpair) [] (VSymbolic TUnit) []).
    + constructor; reflexivity.
    + exists []; split; [constructor; reflexivity | split; [intros ? [? [[] _]] | reflexivity]].
    + exists []; split; [apply (ProjOutputSymbolic TUnit); reflexivity | split; [intros ? [? [[] _]] | reflexivity]].
  - cbn [body outside].
    eapply seq_unit; [apply step1 |].
    eapply seq_unit; [apply step2 |].
    eapply seq_unit; [apply step3 |].
    eapply seq_unit; [apply step4 |].
    eapply seq_unit; [apply step5 |].
    eapply reorgs_by; [exact end_view | constructor].
  - intros [r o] [E | []]; injection E as <- <-; right; split; [reflexivity |].
    v_le_move (Var InVar, [PiProj 0]).
    v_le_move (Var InVar, [PiProj 1]).
    v_le_move (Var LocVar, [PiProj 1]).
    v_le_symbolic (Var RetVar, @nil dp_segment).
    v_le_drop_anons.
    apply rt_refl.
Qed.
