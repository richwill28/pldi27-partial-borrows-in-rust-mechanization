(*! The checked function, in Rust with view types:

      fn clear0(inv: &{mut 0} (bool, bool)) {
          if inv.0 {
              inv.0 = false;
          }
      }

    Matches on the part behind a mutable view and writes it in one branch.
    The symbolic [inv.0] splits into [false] and [true]; both runs pass
    the exit check. *)

Require Import Mechanization.semantics.views.symbolic.SymbolicSemantics.
Require Import Mechanization.proofs.views.symbolic.SymbolicSemantics.
Require Import Mechanization.examples.views.kit.CheckKit.
Require Import Mechanization.examples.views.Prelude.
From Stdlib Require Import List String Relations.
Import ListNotations.
Open Scope string_scope.

Definition tref0 : ty := TRef (SingleView VP0 TMut) tpair.

Definition clear0 : fndecl := {|
  name := "clear0";
  arg := tref0; local := TUnit; ret := TUnit;
  body := block [IF $( [*inv] . 0 ) THEN $( [*inv] . 0 ) ::= RvOp op_false ELSE SNil;
                 $( retv ) ::= RvOp OpUnit;
                 SRet]
|}.

(** The caller's borrow [0] of the part, held by its region, and the loan
    [1] of the argument view [y]. *)
Definition e0 : val := VBorrow tbool (SingleBorrow VPEpsilon (BMut 0 (VIgnored tbool))).
Definition l1 : val := VMutLoan 1 tbool.
Definition y (v : val) : val := VBorrow tpair (SingleBorrow VP0 (BMut 1 v)).

(** The two values the match splits [inv.0] into. *)
Definition cl : val := VLeft (VSymbolic TUnit) TUnit.
Definition cr : val := VRight TUnit (VSymbolic TUnit).

Definition m0 : state := {|
  vars := {| inv := y sb; locv := VBot TUnit; retv := VBot TUnit |};
  anons := []; abs := [[e0; l1]] |}.

(** After the match: [c] is what the view holds, [an] the anonymous values. *)
Definition m1 (c : val) (an : list val) : state := {|
  vars := {| inv := y c; locv := VBot TUnit; retv := VBot TUnit |};
  anons := an; abs := [[e0; l1]] |}.

Definition m_end (c : val) (an : list val) : state := {|
  vars := {| inv := y c; locv := VBot TUnit; retv := VUnit |};
  anons := VBot TUnit :: an; abs := [[e0; l1]] |}.

Definition m_out : state := {|
  vars := {| inv := bot_of tref0; locv := bot_of TUnit; retv := VSymbolic TUnit |};
  anons := []; abs := [[e0]] |}.

(** [false]: nothing written.  [true]: [false] written over it. *)
Lemma step1 (pr : program) :
  stmt_evals pr m0 (IF $( [*inv] . 0 ) THEN $( [*inv] . 0 ) ::= RvOp op_false ELSE SNil)
    [(RUnit, m1 cl []); (RUnit, m1 vfalse [cr])].
Proof. v_match; [apply ENil | v_assign_op]. Qed.

Lemma tail (pr : program) (c : val) (an : list val) :
  (c, an) = (cl, []) \/ (c, an) = (vfalse, [cr]) ->
  stmt_evals pr (m1 c an) (SSeq ($( retv ) ::= RvOp OpUnit) SRet) [(RRet, m_end c an)].
Proof. intros [E | E]; injection E as -> ->; (eapply seq_unit; [v_assign_op | constructor]). Qed.

Lemma exit (c : val) (an : list val) :
  (c, an) = (cl, []) \/ (c, an) = (vfalse, [cr]) -> le_sharp (m_end c an) m_out.
Proof.
  intros [E | E]; injection E as -> ->;
    (v_le_symbolic (Var RetVar, @nil dp_segment);
     v_le_move (Var InVar, @nil dp_segment);
     v_le_to_abs;
     v_le_perm_abs [[e0; l1]; [VBorrow tbool (SingleBorrow VPEpsilon (BMut 1 (VIgnored tbool)))]];
     v_le_perm_in_abs [l1; e0];
     v_le_merge;
     v_le_drop_anons;
     apply rt_refl).
Qed.

Lemma clear0_checks (pr : program) : borrow_checks pr clear0.
Proof.
  exists m0, m_out, [(RRet, m_end cl []); (RRet, m_end vfalse [cr])].
  split; [| split].
  - apply (FnInitEndStates clear0 [e0] (y (sym_of tbool)) [e0; l1] (VSymbolic TUnit) [e0]).
    + apply InitExternBorrow; apply (InitExternSingle tpair VP0 TMut tbool); [reflexivity |].
      apply InitExternMut; reflexivity.
    + exists [l1]; split; [| split; [v_ext_fresh | reflexivity]].
      apply ProjOutputBorrow; apply (ProjOutputSingle tpair VP0 TMut tbool); [reflexivity |].
      apply ProjOutputMut; reflexivity.
    + exists []; split; [apply (ProjOutputSymbolic TUnit); reflexivity | split; [v_ext_fresh | reflexivity]].
  - cbn [body clear0].
    change [(RRet, m_end cl []); (RRet, m_end vfalse [cr])]
      with ([(RRet, m_end cl [])] ++ [(RRet, m_end vfalse [cr])])%list.
    eapply seq_two; [apply step1 | apply tail; left | apply tail; right]; reflexivity.
  - intros [r o] [E | [E | []]]; injection E as <- <-; right; split; try reflexivity;
      apply exit; [left | right]; reflexivity.
Qed.
