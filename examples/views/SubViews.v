(*! The checked function, in Rust with view types:

      fn sub(inv: &mut (bool, bool)) {
          let locv0 = &{mut 0} *inv;
          let locv1 = &{mut 1} *inv;
          locv0.0 = true;
          locv1.1 = true;
      }

    Two mutable views of the two halves of the pair behind a mutable
    reference, both alive, both written through; the reference goes back
    to the caller at the exit.  [locv0] and [locv1] are the two parts of
    the local slot [locv]. *)

Require Import Mechanization.semantics.views.symbolic.SymbolicSemantics.
Require Import Mechanization.proofs.views.symbolic.SymbolicSemantics.
Require Import Mechanization.examples.views.kit.CheckKit.
Require Import Mechanization.examples.views.Prelude.
From Stdlib Require Import List String Relations.
Import ListNotations.
Open Scope string_scope.

Definition tfull : ty := TRef (SingleView VPEpsilon TMut) tpair.
Definition tref0 : ty := TRef (SingleView VP0 TMut) tpair.
Definition tref1 : ty := TRef (SingleView VP1 TMut) tpair.

Definition sub : fndecl := {|
  name := "sub";
  arg := tfull; local := TPair tref0 tref1; ret := TUnit;
  body := block [$( locv . 0 ) ::= RvBorrow (SingleView VP0 TMut) $( *inv );
                 $( locv . 1 ) ::= RvBorrow (SingleView VP1 TMut) $( *inv );
                 $( [*[locv . 0]] . 0 ) ::= RvOp op_true;
                 $( [*[locv . 1]] . 1 ) ::= RvOp op_true;
                 $( retv ) ::= RvOp OpUnit;
                 SRet]
|}.

(** The caller's borrow [0], held by its region, and the loan [1] of the
    argument reference [x]. *)
Definition e0 : val := VBorrow tpair (SingleBorrow VPEpsilon (BMut 0 (VIgnored tpair))).
Definition l1 : val := VMutLoan 1 tpair.
Definition x (v : val) : val := VBorrow tpair (SingleBorrow VPEpsilon (BMut 1 v)).

Definition b0 (v : val) : val := VBorrow tpair (SingleBorrow VP0 (BMut 2 v)).
Definition b1 (v : val) : val := VBorrow tpair (SingleBorrow VP1 (BMut 3 v)).

Definition s0 : state := {|
  vars := {| inv := x (VPair sb sb); locv := VPair (VBot tref0) (VBot tref1); retv := VBot TUnit |};
  anons := []; abs := [[e0; l1]] |}.

Definition s1 : state := {|
  vars := {| inv := x (VPair (VMutLoan 2 tbool) sb); locv := VPair (b0 sb) (VBot tref1); retv := VBot TUnit |};
  anons := [VBot tref0]; abs := [[e0; l1]] |}.

(** Both halves of [*inv] lent, each to one view. *)
Definition s2 : state := {|
  vars := {| inv := x (VPair (VMutLoan 2 tbool) (VMutLoan 3 tbool)); locv := VPair (b0 sb) (b1 sb);
             retv := VBot TUnit |};
  anons := [VBot tref1; VBot tref0]; abs := [[e0; l1]] |}.

Definition s3 : state := {|
  vars := {| inv := x (VPair (VMutLoan 2 tbool) (VMutLoan 3 tbool)); locv := VPair (b0 vtrue) (b1 sb);
             retv := VBot TUnit |};
  anons := [sb; VBot tref1; VBot tref0]; abs := [[e0; l1]] |}.

Definition s4 : state := {|
  vars := {| inv := x (VPair (VMutLoan 2 tbool) (VMutLoan 3 tbool)); locv := VPair (b0 vtrue) (b1 vtrue);
             retv := VBot TUnit |};
  anons := [sb; sb; VBot tref1; VBot tref0]; abs := [[e0; l1]] |}.

Definition s5 : state := {|
  vars := {| inv := x (VPair (VMutLoan 2 tbool) (VMutLoan 3 tbool)); locv := VPair (b0 vtrue) (b1 vtrue);
             retv := VUnit |};
  anons := [VBot TUnit; sb; sb; VBot tref1; VBot tref0]; abs := [[e0; l1]] |}.

Definition s_end : state := {|
  vars := {| inv := x (VPair vtrue vtrue); locv := VPair (VBot tref0) (VBot tref1); retv := VUnit |};
  anons := [VBot TUnit; sb; sb; VBot tref1; VBot tref0]; abs := [[e0; l1]] |}.

Definition o1 : state := {|
  vars := {| inv := bot_of tfull; locv := bot_of (TPair tref0 tref1); retv := VSymbolic TUnit |};
  anons := []; abs := [[e0]] |}.

Lemma step1 (pr : program) :
  stmt_evals pr s0 ($( locv . 0 ) ::= RvBorrow (SingleView VP0 TMut) $( *inv )) [(RUnit, s1)].
Proof. v_assign_borrow (b0 sb). Qed.

Lemma step2 (pr : program) :
  stmt_evals pr s1 ($( locv . 1 ) ::= RvBorrow (SingleView VP1 TMut) $( *inv )) [(RUnit, s2)].
Proof. v_assign_borrow (b1 sb). Qed.

Lemma step3 (pr : program) : stmt_evals pr s2 ($( [*[locv . 0]] . 0 ) ::= RvOp op_true) [(RUnit, s3)].
Proof. v_assign_op. Qed.

Lemma step4 (pr : program) : stmt_evals pr s3 ($( [*[locv . 1]] . 1 ) ::= RvOp op_true) [(RUnit, s4)].
Proof. v_assign_op. Qed.

Lemma step5 (pr : program) : stmt_evals pr s4 ($( retv ) ::= RvOp OpUnit) [(RUnit, s5)].
Proof. v_assign_op. Qed.

Lemma end_views : clos_refl_trans _ env_reorg s5 s_end.
Proof.
  eapply rt_trans; [v_end_mut (Var LocVar, [PiProj 0]) (Var InVar, [PiUnbor VPEpsilon; PiProj 0]) |].
  eapply rt_trans; [v_drop_dead (Var LocVar, [PiProj 0]) |].
  eapply rt_trans; [v_end_mut (Var LocVar, [PiProj 1]) (Var InVar, [PiUnbor VPEpsilon; PiProj 1]) |].
  v_drop_dead (Var LocVar, [PiProj 1]).
Qed.

(** [x] goes into its own abstraction, which cancels against the loan [l1]. *)
Lemma exit : le_sharp s_end o1.
Proof.
  v_le_symbolic (Var RetVar, @nil dp_segment).
  v_le_move (Var InVar, @nil dp_segment).
  v_le_to_abs.
  v_le_perm_abs [[e0; l1]; [VBorrow tpair (SingleBorrow VPEpsilon (BMut 1 (VIgnored tpair)))]].
  v_le_perm_in_abs [l1; e0].
  v_le_merge.
  v_le_drop_anons.
  apply rt_refl.
Qed.

Lemma sub_checks (pr : program) : borrow_checks pr sub.
Proof.
  exists s0, o1, [(RRet, s_end)].
  split; [| split].
  - apply (FnInitEndStates sub [e0] (x (sym_of tpair)) [e0; l1] (VSymbolic TUnit) [e0]).
    + apply InitExternBorrow; apply (InitExternSingle tpair VPEpsilon TMut tpair); [reflexivity |].
      apply InitExternMut; reflexivity.
    + exists [l1]; split; [| split; [v_ext_fresh | reflexivity]].
      apply ProjOutputBorrow; apply (ProjOutputSingle tpair VPEpsilon TMut tpair); [reflexivity |].
      apply ProjOutputMut; reflexivity.
    + exists []; split; [apply (ProjOutputSymbolic TUnit); reflexivity | split; [v_ext_fresh | reflexivity]].
  - cbn [body sub].
    eapply seq_unit; [apply step1 |].
    eapply seq_unit; [apply step2 |].
    eapply seq_unit; [apply step3 |].
    eapply seq_unit; [apply step4 |].
    eapply seq_unit; [apply step5 |].
    eapply reorgs_by; [exact end_views | constructor].
  - intros [r o] [E | []]; injection E as <- <-; right; split; [reflexivity | exact exit].
Qed.
