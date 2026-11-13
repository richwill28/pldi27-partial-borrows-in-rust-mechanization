(*! The concrete and the symbolic views states inside views LLBC+, as
    proofs/vanilla/spec/Translation.v for vanilla: [le_sharp] is defined on
    LLBC+ states, so a concrete and a symbolic state are compared through
    these. *)

Require Import Mechanization.semantics.views.combined.PlusSemantics.
Require Mechanization.semantics.views.concrete.data.Values Mechanization.semantics.views.concrete.operations.ValueOperations.
Require Mechanization.semantics.views.concrete.data.State Mechanization.semantics.views.concrete.ConcreteSemantics.
Require Mechanization.semantics.views.symbolic.data.State Mechanization.semantics.views.symbolic.SymbolicSemantics.
Module BCV := Mechanization.semantics.views.concrete.data.Values.
Module BCState := Mechanization.semantics.views.concrete.data.State.
Module SymState := Mechanization.semantics.views.symbolic.data.State.

From Stdlib Require Import List.

Fixpoint to_combined_v (v : BCV.val) : val :=
  match v with
  | BCV.VUnit => VUnit
  | BCV.VPair a b => VPair (to_combined_v a) (to_combined_v b)
  | BCV.VLeft a t => VLeft (to_combined_v a) t
  | BCV.VRight t a => VRight t (to_combined_v a)
  | BCV.VBot t => VBot t
  | BCV.VMutLoan l t => VMutLoan l t
  | BCV.VShrLoan l a => VShrLoan l (to_combined_v a)
  | BCV.VBorrow t bc => VBorrow t (to_combined_c bc)
  end
with to_combined_e (b : BCV.borrow_entry) : borrow_entry :=
  match b with
  | BCV.BMut l a => BMut l (to_combined_v a)
  | BCV.BShared l u => BShared l u
  | BCV.BDead k => BDead k
  end
with to_combined_c (bc : BCV.borrow_content) : borrow_content :=
  match bc with
  | BCV.SingleBorrow q b => SingleBorrow q (to_combined_e b)
  | BCV.DoubleBorrow b0 b1 => DoubleBorrow (to_combined_e b0) (to_combined_e b1)
  end.

Definition to_combined_frame (f : BCState.frame) : frame :=
  {| locv := to_combined_v (BCState.locv f);
     inv := to_combined_v (BCState.inv f);
     retv := to_combined_v (BCState.retv f) |}.

Definition to_combined (o : BCState.state) : state :=
  {| frames := map to_combined_frame (BCState.frames o);
     anons := map to_combined_v (BCState.anons o);
     abs := nil |}.

Definition sharp_to_combined (o : SymState.state) : state :=
  {| frames := {| locv := SymState.locv (SymState.vars o);
                  inv := SymState.inv (SymState.vars o);
                  retv := SymState.retv (SymState.vars o) |} :: nil;
     anons := SymState.anons o;
     abs := SymState.abs o |}.

(** LLBC+ results that refine symbolic ones: each one ran out of fuel,
    panicked, or ended refining a symbolic result with the same tag. *)
Definition res_plus_refines_res_sharp (rplus : list stmt_res) (rsharp : list (res * SymState.state)) : Prop :=
  forall s_res, In s_res rplus ->
    s_res = NoFuel \/
    (exists o1, s_res = Finished RPanic o1) \/
    exists r o1 o1sharp,
      s_res = Finished r o1 /\ (r = RUnit \/ r = RRet) /\
      le_sharp o1 (sharp_to_combined o1sharp) /\ In (r, o1sharp) rsharp.
