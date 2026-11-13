(** Vanilla symbolic states into views symbolic states, every reference
    with the full view.  The syntax translation is [FromVanilla]'s. *)

From Stdlib Require Import List.
Require Import Mechanization.semantics.views.symbolic.SymbolicSemantics.
Require Mechanization.proofs.views.spec.FromVanilla.
Require Mechanization.semantics.vanilla.symbolic.data.Values.
Require Mechanization.semantics.vanilla.symbolic.operations.ValueOperations.
Require Mechanization.semantics.vanilla.symbolic.data.State.
Require Mechanization.semantics.vanilla.symbolic.SymbolicSemantics.

Import ListNotations.

Module Base := FromVanilla.Base.
Module VPaths := FromVanilla.VPaths.
Module VPathsData := FromVanilla.VPathsData.
Module SV := Mechanization.semantics.vanilla.symbolic.data.Values.
Module SP := Mechanization.semantics.vanilla.symbolic.operations.ValueOperations.
Module SS := Mechanization.semantics.vanilla.symbolic.data.State.
Module SSem := Mechanization.semantics.vanilla.symbolic.SymbolicSemantics.
Module SSemData := Mechanization.semantics.vanilla.symbolic.data.SemanticsData.

Definition ty_to := FromVanilla.ty_to.
Definition op_to := FromVanilla.op_to.
Definition rv_to := FromVanilla.rv_to.
Definition stmt_to := FromVanilla.stmt_to.
Definition program_to := FromVanilla.program_to.

Fixpoint val_to (v : SV.val) : val :=
  match v with
  | SV.VUnit => VUnit
  | SV.VPair a b => VPair (val_to a) (val_to b)
  | SV.VBot t => VBot (ty_to t)
  | SV.VMutLoan l t => VMutLoan l (ty_to t)
  | SV.VShrLoan l w => VShrLoan l (val_to w)
  | SV.VLeft w t => VLeft (val_to w) (ty_to t)
  | SV.VRight t w => VRight (ty_to t) (val_to w)
  | SV.VMutBor l w =>
      VBorrow (ty_to (SP.ty_of w)) (SingleBorrow VPEpsilon (BMut l (val_to w)))
  | SV.VShrBor l t =>
      VBorrow (ty_to t) (SingleBorrow VPEpsilon (BShared l (ty_to t)))
  | SV.VSymbolic t => VSymbolic (ty_to t)
  | SV.VIgnored t => VIgnored (ty_to t)
  end.

Definition frame_to (f : SS.frame) : frame :=
  {| locv := val_to (SS.locv f);
     inv := val_to (SS.inv f);
     retv := val_to (SS.retv f) |}.

Definition state_to (o : SS.state) : state :=
  {| vars := frame_to (SS.vars o);
     anons := map val_to (SS.anons o);
     abs := map (map val_to) (SS.abs o) |}.

Definition res_to (r : list (res * SS.state)) : list (res * state) :=
  map (fun x => (fst x, state_to (snd x))) r.

Definition dp_to := FromVanilla.dp_to.

Definition va_to (a : SSemData.val_addr) : val_addr :=
  match a with
  | SSemData.Var x => Var x
  | SSemData.Anon n => Anon n
  | SSemData.InAbs r i => InAbs r i
  end.

Definition fp_to (fp : SSemData.full_path) : full_path :=
  (va_to (fst fp), dp_to (snd fp)).

(** A views run of a translated program ends a reference in two steps where
    vanilla takes one: the entry dies, then the dead reference becomes its
    bottom.  [val_rel w v]: [v] is [val_to w] except that a dead reference
    may stand where [w] has the bottom of a reference type. *)
Inductive val_rel : SV.val -> val -> Prop :=
  | RelUnit :
    val_rel SV.VUnit VUnit

  | RelPair :
    forall a a' b b',
      val_rel a a' -> val_rel b b' ->
      val_rel (SV.VPair a b) (VPair a' b')

  | RelBot :
    forall t,
      val_rel (SV.VBot t) (VBot (ty_to t))

  | RelDead :
    forall k t,
      val_rel (SV.VBot (Base.TRef k t))
        (VBorrow (ty_to t) (SingleBorrow VPEpsilon (BDead k)))

  | RelMutLoan :
    forall l t,
      val_rel (SV.VMutLoan l t) (VMutLoan l (ty_to t))

  | RelShrLoan :
    forall l w w',
      val_rel w w' ->
      val_rel (SV.VShrLoan l w) (VShrLoan l w')

  | RelLeft :
    forall w w' t,
      val_rel w w' ->
      val_rel (SV.VLeft w t) (VLeft w' (ty_to t))

  | RelRight :
    forall w w' t,
      val_rel w w' ->
      val_rel (SV.VRight t w) (VRight (ty_to t) w')

  | RelMutBor :
    forall l w w',
      val_rel w w' ->
      val_rel (SV.VMutBor l w)
        (VBorrow (ty_to (SP.ty_of w)) (SingleBorrow VPEpsilon (BMut l w')))

  | RelShrBor :
    forall l t,
      val_rel (SV.VShrBor l t)
        (VBorrow (ty_to t) (SingleBorrow VPEpsilon (BShared l (ty_to t))))

  | RelSymbolic :
    forall t,
      val_rel (SV.VSymbolic t) (VSymbolic (ty_to t))

  | RelIgnored :
    forall t,
      val_rel (SV.VIgnored t) (VIgnored (ty_to t)).

Definition frame_rel (f : SS.frame) (f' : frame) : Prop :=
  val_rel (SS.locv f) (locv f') /\
  val_rel (SS.inv f) (inv f') /\
  val_rel (SS.retv f) (retv f').

Definition state_rel (o : SS.state) (o' : state) : Prop :=
  frame_rel (SS.vars o) (vars o') /\
  Forall2 val_rel (SS.anons o) (anons o') /\
  Forall2 (Forall2 val_rel) (SS.abs o) (abs o').

Definition res_rel (r : res * SS.state) (r' : res * state) : Prop :=
  fst r = fst r' /\ state_rel (snd r) (snd r').
