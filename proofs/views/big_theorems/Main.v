(** The results about the views semantics, on vanilla programs: [program_to],
    [stmt_to], [state_to], [fndecl_to] translate them with every reference
    taking the full view ([proofs/views/spec/FromVanilla.v]). *)

Require Import Mechanization.semantics.common.data.Base Mechanization.semantics.common.operations.CommonOperations.
Require Mechanization.semantics.views.concrete.ConcreteSemantics.
Require Mechanization.semantics.views.concrete.data.State Mechanization.semantics.views.concrete.ConcreteSemantics.
Require Mechanization.semantics.views.symbolic.SymbolicSemantics.
Require Mechanization.semantics.vanilla.symbolic.SymbolicSemantics.
Require Mechanization.proofs.views.spec.FromVanilla.
Require Mechanization.proofs.vanilla.spec.ConcreteTyping.
Require Mechanization.proofs.views.concrete.Compatible.
Require Mechanization.proofs.views.concrete.Conservative.
Require Mechanization.proofs.views.symbolic.CheckCompatible.
Require Mechanization.proofs.views.symbolic.CheckConservative.
Require Mechanization.proofs.views.spec.Soundness.
Require Mechanization.proofs.views.soundness.VanillaPrograms.
Require Mechanization.proofs.views.soundness.Soundness.
Require Mechanization.semantics.views.combined.PlusSemantics.
Require Mechanization.proofs.views.spec.StateWF.
Require Mechanization.proofs.views.spec.Translation.
Require Mechanization.semantics.views.common.operations.ViewsOperations.
From Stdlib Require Import List String.

Module VC := Mechanization.semantics.views.concrete.ConcreteSemantics.
Module VCData := Mechanization.semantics.views.concrete.data.SemanticsData.
Module VCState := Mechanization.semantics.views.concrete.data.State.
Module VS := Mechanization.semantics.views.symbolic.SymbolicSemantics.
Module SSem := Mechanization.semantics.vanilla.symbolic.SymbolicSemantics.
Module FV := Mechanization.proofs.views.spec.FromVanilla.
Module CTyping := Mechanization.proofs.vanilla.spec.ConcreteTyping.
Module VSpec := Mechanization.proofs.views.spec.Soundness.
Module VSyn := Mechanization.syntax.views.Syntax.
Module VPlus := Mechanization.semantics.views.combined.PlusSemantics.
Module VWF := Mechanization.proofs.views.spec.StateWF.
Module VT := Mechanization.proofs.views.spec.Translation.

(** Every vanilla run from a [well_typed] state is a views run of the
    translated program from the translated state, same fuel, translated
    result. *)
Theorem concrete_backward_compatible
  (pr : FV.Base.program) (o : FV.BCState.state) (s : FV.Base.stmt) (n : nat) (r : FV.BCSemData.stmt_res) :
  CTyping.well_typed o ->
  FV.BCSem.stmt_evals pr o s n r ->
  VC.stmt_evals (FV.program_to pr) (FV.state_to o) (FV.stmt_to s) n (FV.res_to r).
Proof. exact (Mechanization.proofs.views.concrete.Compatible.backward_compatible pr o s n r). Qed.

(** Every views run of a translated program from a translated [well_typed]
    state that ends with no dead entry is a vanilla run with the same fuel. *)
Theorem concrete_conservative
  (pr : FV.Base.program) (o : FV.BCState.state) (s : FV.Base.stmt) (n : nat) (x : res) (o' : VCState.state) :
  CTyping.well_typed o ->
  VC.stmt_evals (FV.program_to pr) (FV.state_to o) (FV.stmt_to s) n (VCData.Finished x o') ->
  FV.state_no_dead o' ->
  exists o1, o' = FV.state_to o1 /\ FV.BCSem.stmt_evals pr o s n (FV.BCSemData.Finished x o1).
Proof. exact (Mechanization.proofs.views.concrete.Conservative.conservative pr o s n x o'). Qed.

(** A function that passes the vanilla borrow check passes the views one. *)
Theorem borrow_checks_backward_compatible (pr : FV.Base.program) (f : FV.Base.fndecl) :
  SSem.borrow_checks pr f -> VS.borrow_checks (FV.program_to pr) (FV.fndecl_to f).
Proof. exact (Mechanization.proofs.views.symbolic.CheckCompatible.borrow_checks_backward_compatible pr f). Qed.

(** A translated function that passes the views borrow check passes the
    vanilla one. *)
Theorem borrow_checks_conservative (pr : FV.Base.program) (f : FV.Base.fndecl) :
  VS.borrow_checks (FV.program_to pr) (FV.fndecl_to f) -> SSem.borrow_checks pr f.
Proof. exact (Mechanization.proofs.views.symbolic.CheckConservative.borrow_checks_conservative pr f). Qed.

(** The vanilla and views borrow checks accept the same vanilla functions. *)
Theorem borrow_checks_agree (pr : FV.Base.program) (f : FV.Base.fndecl) :
  SSem.borrow_checks pr f <-> VS.borrow_checks (FV.program_to pr) (FV.fndecl_to f).
Proof. exact (Mechanization.proofs.views.symbolic.CheckConservative.borrow_checks_agree pr f). Qed.

Local Open Scope string.

(** The views [main_runs] on a translated vanilla program: when every
    function passes the views borrow check, [main] does not get stuck. *)
Theorem main_runs_on_vanilla (pr : FV.Base.program) (localty : FV.Base.ty) (body : FV.Base.stmt) (n : nat) :
  In ("main", {| FV.Base.name := "main"; FV.Base.arg := FV.Base.TUnit; FV.Base.local := localty;
                 FV.Base.ret := FV.Base.TUnit; FV.Base.body := body |}) pr ->
  (forall f fdecl, In (f, fdecl) (FV.program_to pr) -> VS.borrow_checks (FV.program_to pr) fdecl) ->
  exists r,
    VC.stmt_evals (FV.program_to pr) (VSpec.main_init (FV.ty_to localty)) (FV.stmt_to body) n r /\
    (r = VCData.NoFuel \/
     exists res o1, (res = RPanic \/ res = RRet) /\ r = VCData.Finished res o1).
Proof. exact (Mechanization.proofs.views.soundness.VanillaPrograms.main_runs_on_vanilla pr localty body n). Qed.

Close Scope string.

(** A concrete run from a state the symbolic state refines does not get
    stuck, and its result is refined by one of the symbolic results. *)
Theorem borrow_check_soundness (p : VSyn.program) (o : VT.BCState.state) (n : nat) (osharp : VT.SymState.state)
  (s : VSyn.stmt) (ssharp : list (res * VT.SymState.state)) :
  VPlus.le_sharp (VT.to_combined o) (VT.sharp_to_combined osharp) ->
  VWF.state_wf (VT.to_combined o) ->
  (forall f fdecl, In (f, fdecl) p -> VS.borrow_checks p fdecl) ->
  VS.stmt_evals p osharp s ssharp ->
  exists r, VC.stmt_evals p o s n r /\
    (r = VCData.NoFuel \/
     (exists o1, r = VCData.Finished RPanic o1) \/
     exists rt o1 o1sharp,
       r = VCData.Finished rt o1 /\ (rt = RUnit \/ rt = RRet) /\
       VPlus.le_sharp (VT.to_combined o1) (VT.sharp_to_combined o1sharp) /\ In (rt, o1sharp) ssharp).
Proof. exact (Mechanization.proofs.views.soundness.Soundness.borrow_check_soundness p o n osharp s ssharp). Qed.

Local Open Scope string.

(** A program whose functions all pass the views borrow check does not get
    stuck from [main_init]. *)
Theorem main_runs (p : VSyn.program) (localty : VSyn.ty) (body : VSyn.stmt) (n : nat) :
  In ("main", {| VSyn.name := "main"; VSyn.arg := VSyn.TUnit; VSyn.local := localty; VSyn.ret := VSyn.TUnit; VSyn.body := body |}) p ->
  (forall f fdecl, In (f, fdecl) p -> VS.borrow_checks p fdecl) ->
  exists r,
    VC.stmt_evals p (VSpec.main_init localty) body n r /\
    (r = VCData.NoFuel \/
     exists res o1, (res = RPanic \/ res = RRet) /\ r = VCData.Finished res o1).
Proof. exact (Mechanization.proofs.views.soundness.Soundness.main_runs p localty body n). Qed.

Close Scope string.
