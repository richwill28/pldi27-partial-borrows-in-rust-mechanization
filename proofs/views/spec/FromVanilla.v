From Stdlib Require Import List.
Require Import Mechanization.semantics.views.concrete.ConcreteSemantics.
Require Mechanization.semantics.vanilla.common.operations.VanillaOperations.
Require Mechanization.syntax.vanilla.Syntax Mechanization.semantics.common.operations.CommonOperations Mechanization.semantics.vanilla.common.operations.VanillaOperations.
Require Mechanization.semantics.vanilla.concrete.data.Values Mechanization.semantics.vanilla.concrete.operations.ValueOperations.
Require Mechanization.semantics.vanilla.concrete.data.State Mechanization.semantics.vanilla.concrete.BCSemantics.
Require Mechanization.semantics.vanilla.concrete.BCSemantics Mechanization.semantics.vanilla.concrete.operations.ValueOperations.

Import ListNotations.

Module Base := Mechanization.syntax.vanilla.Syntax.
Module VPaths := Mechanization.semantics.vanilla.common.operations.VanillaOperations.
Module VPathsData := Mechanization.semantics.vanilla.common.data.OperationsData.
Module BC := Mechanization.semantics.vanilla.concrete.data.Values.
Module BCState := Mechanization.semantics.vanilla.concrete.data.State.
Module BCSem := Mechanization.semantics.vanilla.concrete.BCSemantics.
Module BCSemData := Mechanization.semantics.vanilla.concrete.data.SemanticsData.
Module BCOps := Mechanization.semantics.vanilla.concrete.operations.ValueOperations.

(** A vanilla reference is a reference with the full view. *)

Fixpoint ty_to (t : Base.ty) : ty :=
  match t with
  | Base.TRef k u => TRef (SingleView VPEpsilon k) (ty_to u)
  | Base.TUnit => TUnit
  | Base.TPair a b => TPair (ty_to a) (ty_to b)
  | Base.TSum a b => TSum (ty_to a) (ty_to b)
  end.

Fixpoint val_to (v : BC.val) : val :=
  match v with
  | BC.VUnit => VUnit
  | BC.VPair a b => VPair (val_to a) (val_to b)
  | BC.VBot t => VBot (ty_to t)
  | BC.VMutLoan l t => VMutLoan l (ty_to t)
  | BC.VShrLoan l w => VShrLoan l (val_to w)
  | BC.VLeft w t => VLeft (val_to w) (ty_to t)
  | BC.VRight t w => VRight (ty_to t) (val_to w)
  | BC.VMutBor l w =>
      VBorrow (ty_of (val_to w)) (SingleBorrow VPEpsilon (BMut l (val_to w)))
  | BC.VShrBor l t =>
      VBorrow (ty_to t) (SingleBorrow VPEpsilon (BShared l (ty_to t)))
  end.

Definition seg_to (s : VPathsData.dp_segment) : dp_segment :=
  match s with
  | VPathsData.PiUnloan => PiUnloan
  | VPathsData.PiProj n => PiProj n
  | VPathsData.PiUnbor => PiUnbor VPEpsilon
  end.

Definition dp_to (dp : VPathsData.direct_path) : direct_path := map seg_to dp.

Definition va_to (a : BCSemData.val_addr) : val_addr :=
  match a with
  | BCSemData.Inframes n x => Inframes n x
  | BCSemData.Inanons n => Inanons n
  end.

Definition fp_to (fp : BCSemData.full_path) : full_path :=
  (va_to (fst fp), dp_to (snd fp)).

Fixpoint op_to (o : Base.op) : op :=
  match o with
  | Base.OpMove p => OpMove p
  | Base.OpUnit => OpUnit
  | Base.OpPair a b => OpPair (op_to a) (op_to b)
  | Base.OpLeft a t => OpLeft (op_to a) (ty_to t)
  | Base.OpRight t a => OpRight (ty_to t) (op_to a)
  end.

Definition rv_to (r : Base.rv) : rv :=
  match r with
  | Base.RvOp o => RvOp (op_to o)
  | Base.RvRefMut p => RvBorrow (SingleView VPEpsilon TMut) p
  | Base.RvRefShr p => RvBorrow (SingleView VPEpsilon TShr) p
  end.

Fixpoint stmt_to (s : Base.stmt) : stmt :=
  match s with
  | Base.SNil => SNil
  | Base.SSeq a b => SSeq (stmt_to a) (stmt_to b)
  | Base.SAssign p r => SAssign p (rv_to r)
  | Base.SMatch p a b => SMatch p (stmt_to a) (stmt_to b)
  | Base.SRet => SRet
  | Base.SPanic => SPanic
  | Base.SCall p f o => SCall p f (op_to o)
  end.

Definition fndecl_to (d : Base.fndecl) : fndecl :=
  {| name := Base.name d;
     arg := ty_to (Base.arg d);
     local := ty_to (Base.local d);
     ret := ty_to (Base.ret d);
     body := stmt_to (Base.body d) |}.

Definition program_to (pr : Base.program) : program :=
  map (fun fd => (fst fd, fndecl_to (snd fd))) pr.

Definition frame_to (f : BCState.frame) : frame :=
  {| locv := val_to (BCState.locv f);
     inv := val_to (BCState.inv f);
     retv := val_to (BCState.retv f) |}.

Definition state_to (o : BCState.state) : state :=
  {| frames := map frame_to (BCState.frames o);
     anons := map val_to (BCState.anons o) |}.

Definition res_to (r : BCSemData.stmt_res) : stmt_res :=
  match r with
  | BCSemData.NoFuel => NoFuel
  | BCSemData.Finished x o => Finished x (state_to o)
  end.

(** A views run of a translated program ends a reference in two steps where
    vanilla takes one: the entry dies, then the dead reference becomes its
    bottom.  Between the two the views state is the translation of the
    vanilla state except that a dead reference stands where vanilla has the
    bottom of its type.  [val_rel w v]: [v] is [val_to w] up to that. *)
Inductive val_rel : BC.val -> val -> Prop :=
  | RelUnit :
    val_rel BC.VUnit VUnit

  | RelPair :
    forall a a' b b',
      val_rel a a' -> val_rel b b' ->
      val_rel (BC.VPair a b) (VPair a' b')

  | RelBot :
    forall t,
      val_rel (BC.VBot t) (VBot (ty_to t))

  | RelDead :
    forall k t,
      val_rel (BC.VBot (Base.TRef k t))
        (VBorrow (ty_to t) (SingleBorrow VPEpsilon (BDead k)))

  | RelMutLoan :
    forall l t,
      val_rel (BC.VMutLoan l t) (VMutLoan l (ty_to t))

  | RelShrLoan :
    forall l w w',
      val_rel w w' ->
      val_rel (BC.VShrLoan l w) (VShrLoan l w')

  | RelLeft :
    forall w w' t,
      val_rel w w' ->
      val_rel (BC.VLeft w t) (VLeft w' (ty_to t))

  | RelRight :
    forall w w' t,
      val_rel w w' ->
      val_rel (BC.VRight t w) (VRight (ty_to t) w')

  | RelMutBor :
    forall l w w',
      val_rel w w' ->
      val_rel (BC.VMutBor l w)
        (VBorrow (ty_to (BCOps.ty_of w)) (SingleBorrow VPEpsilon (BMut l w')))

  | RelShrBor :
    forall l t,
      val_rel (BC.VShrBor l t)
        (VBorrow (ty_to t) (SingleBorrow VPEpsilon (BShared l (ty_to t)))).

Definition frame_rel (f : BCState.frame) (f' : frame) : Prop :=
  val_rel (BCState.locv f) (locv f') /\
  val_rel (BCState.inv f) (inv f') /\
  val_rel (BCState.retv f) (retv f').

Definition state_rel (o : BCState.state) (o' : state) : Prop :=
  Forall2 frame_rel (BCState.frames o) (frames o') /\
  Forall2 val_rel (BCState.anons o) (anons o').

Definition res_rel (r : BCSemData.stmt_res) (r' : stmt_res) : Prop :=
  match r, r' with
  | BCSemData.NoFuel, NoFuel => True
  | BCSemData.Finished x o, Finished x' o' => x = x' /\ state_rel o o'
  | _, _ => False
  end.

(** No reference of the value, or of the state, has a dead entry. *)
Definition val_no_dead (v : val) : Prop :=
  forall dp t bc, dp_applies dp v (VBorrow t bc) -> ~ has_dead_entry bc.

Definition frame_no_dead (f : frame) : Prop :=
  val_no_dead (locv f) /\ val_no_dead (inv f) /\ val_no_dead (retv f).

Definition state_no_dead (o : state) : Prop :=
  Forall frame_no_dead (frames o) /\ Forall val_no_dead (anons o).
