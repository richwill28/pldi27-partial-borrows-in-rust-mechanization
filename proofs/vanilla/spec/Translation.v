(* Common definitions used in theorems *)


Require Import Mechanization.semantics.vanilla.combined.data.State Mechanization.semantics.vanilla.combined.PlusSemantics.
Require Import Mechanization.semantics.vanilla.combined.PlusSemantics.
Require Import Mechanization.semantics.vanilla.symbolic.data.Values.
Require Mechanization.semantics.vanilla.concrete.data.Values Mechanization.semantics.vanilla.concrete.operations.ValueOperations.
Require Import Mechanization.syntax.vanilla.Syntax Mechanization.semantics.common.operations.CommonOperations Mechanization.semantics.vanilla.common.operations.VanillaOperations.
Require Import Mechanization.semantics.common.data.Base Mechanization.semantics.common.operations.CommonOperations.

Require Mechanization.semantics.vanilla.concrete.data.State Mechanization.semantics.vanilla.concrete.BCSemantics.
Require Mechanization.semantics.vanilla.symbolic.data.Values.
Require Mechanization.semantics.vanilla.symbolic.data.State.
Require Mechanization.semantics.vanilla.symbolic.SymbolicSemantics.
Module SymState := Mechanization.semantics.vanilla.symbolic.data.State.
Module SymStateP := Mechanization.semantics.vanilla.symbolic.SymbolicSemantics.
Module BCState := Mechanization.semantics.vanilla.concrete.data.State.
Module BCValues := Mechanization.semantics.vanilla.concrete.data.Values.

From Stdlib Require Import List.


Fixpoint to_combined_v(v : BCValues.val) : val :=
  match v with
  | BCValues.VUnit => VUnit
  | BCValues.VPair v1 v2 => VPair (to_combined_v v1) (to_combined_v v2)
  | BCValues.VBot t => VBot t
  | BCValues.VMutLoan l t => VMutLoan l t
  | BCValues.VShrLoan l v => VShrLoan l (to_combined_v v)
  | BCValues.VLeft v t => VLeft (to_combined_v v) t
  | BCValues.VRight t v => VRight t (to_combined_v v)
  | BCValues.VMutBor l v => VMutBor l (to_combined_v v)
  | BCValues.VShrBor l t => VShrBor l t
  end.

Definition to_combined_frame(o : BCState.frame) : frame :=
  {| inv := to_combined_v (BCState.inv o); locv := to_combined_v (BCState.locv o); retv := to_combined_v (BCState.retv o) |}.

Definition to_combined(o : BCState.state) : state :=
  let frames := map to_combined_frame (BCState.frames o) in
  let ans := map to_combined_v (BCState.anons o) in
  {| frames := frames; anons := ans; abs := nil |}.

Definition sharp_to_combined(o : SymState.state) : state :=
  let old_fr := SymState.vars o in
  let fr := {| locv := (SymState.locv old_fr);
    inv := (SymState.inv old_fr);
    retv := (SymState.retv old_fr);
  |} in
  let ans := (SymState.anons o) in
  {| frames := fr :: nil;  anons := ans; abs := SymState.abs o |}.

(** LLBC+ results that refine symbolic ones: each one ran out of fuel,
    panicked, or ended refining a symbolic result with the same tag. *)
Definition res_plus_refines_res_sharp (rplus : list stmt_res) (rsharp : list (res * SymState.state)) : Prop :=
  forall s_res, In s_res rplus ->
    s_res = NoFuel \/
    (exists o1, s_res = Finished RPanic o1) \/
    exists r o1 o1sharp,
      s_res = Finished r o1 /\ (r = RUnit \/ r = RRet) /\
      le_sharp o1 (sharp_to_combined o1sharp) /\ In (r, o1sharp) rsharp.
