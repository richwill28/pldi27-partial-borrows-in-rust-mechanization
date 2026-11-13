Require Import Mechanization.semantics.vanilla.concrete.data.State.
Require Export Mechanization.semantics.vanilla.concrete.data.SemanticsData.
Require Import Mechanization.semantics.vanilla.concrete.data.Values Mechanization.semantics.vanilla.concrete.operations.ValueOperations.
Require Import Mechanization.syntax.vanilla.Syntax Mechanization.semantics.common.operations.CommonOperations Mechanization.semantics.vanilla.common.operations.VanillaOperations.
Require Import Mechanization.semantics.common.data.Base Mechanization.semantics.common.operations.CommonOperations.

From Stdlib Require Import List.
Require Import Mechanization.semantics.vanilla.common.operations.VanillaOperations.
Import ListNotations.

Definition push_backf(seg : dp_segment)(fp : full_path) : full_path :=
  (fst fp, push_back seg (snd fp)).

Definition frame_get(x : var)(f : frame) : val :=
  match x with
  | InVar  => (inv f)
  | LocVar => (locv f)
  | RetVar => (retv f)
  end.

Definition frames_get(x : var)(frames : list frame) : option val :=
  match frames with
  | nil => None
  | f :: _ => Some (frame_get x f)
  end.

(* Gets the value stored at the top frame of the state *)
Definition state_get(x : var)(o : state) : option val :=
  frames_get x (frames o).

Definition frame_set(x : var)(v : val)(f : frame) : frame :=
  match x with
  | InVar => {| inv := v; locv := locv f; retv := retv f |}
  | LocVar => {| inv := inv f; locv := v; retv := retv f |}
  | RetVar => {| inv := inv f; locv := locv f; retv := v |}
  end.

Definition state_get_va(x : val_addr)(o : state) : option val :=
  match x with
  | Inframes n x => option_map (frame_get x) (nth_error (frames o) n)
  | Inanons n => nth_error (anons o) n
  end.

Inductive state_set_va : val_addr -> val -> state -> state -> Prop :=
| StateSetAnon :
  forall n v frames anons anons',
    list_update n v anons anons' ->
    state_set_va (Inanons n) v
      {| frames := frames; anons := anons |}
      {| frames := frames; anons := anons' |}
| StateSetFrames :
  forall n x v frames frames' frame anons,
    nth_error frames n = Some frame ->
    list_update n (frame_set x v frame) frames frames' ->
    state_set_va (Inframes n x) v
      {| frames := frames; anons := anons |}
      {| frames := frames'; anons := anons |}.

Definition fp_applies(fp : full_path)(o : state)(v : val) : Prop :=
  exists bigv,
    state_get_va (fst fp) o = Some bigv /\ dp_applies (snd fp) bigv v.

Definition state_updates(fp : full_path)(s : state)(w : val)(s' : state) : Prop :=
  exists bigv bigv',
    state_get_va (fst fp) s = Some bigv /\
    val_updates (snd fp) bigv w bigv' /\
    state_set_va (fst fp) bigv' s s'.

Inductive state_contains_loc : loc -> state -> Prop :=
| SCL :
  forall l fp v o,
    fp_applies fp o v ->
    is_borrow_loan l v ->
    state_contains_loc l o.

Inductive state_contains_shr_bor : loc -> state -> Prop :=
| SCSB :
  forall l t o fp,
    fp_applies fp o (VShrBor l t) ->
    state_contains_shr_bor l o.

Inductive place_address_aux : state -> full_path -> val -> projection -> mode -> full_path -> Prop :=
| PABase :
  forall o pi v k,
    place_address_aux o pi v PNil k pi
| PAProjSumLeft :
  forall o pi v t p k pi',
    place_address_aux o (push_backf (PiProj 0) pi) v p k pi' ->
    place_address_aux o pi (VLeft v t) (PProj 0 p) k pi'
| PAProjSumRight :
  forall o pi v t p k pi',
    place_address_aux o (push_backf (PiProj 1) pi) v p k pi' ->
    place_address_aux o pi (VRight t v) (PProj 1 p) k pi'
| PAProjPairLeft :
  forall o pi v0 v1 p k pi',
    place_address_aux o (push_backf (PiProj 0) pi) v0 p k pi' ->
    place_address_aux o pi (VPair v0 v1) (PProj 0 p) k pi'
| PAProjPairRight :
  forall o pi v0 v1 p k pi',
    place_address_aux o (push_backf (PiProj 1) pi) v1 p k pi' ->
    place_address_aux o pi (VPair v0 v1) (PProj 1 p) k pi'
| PASharedLoan :
  forall o pi v p l pi',
    p <> PNil ->
    place_address_aux o (push_backf PiUnloan pi) v p MImm pi' ->
    place_address_aux o pi (VShrLoan l v) p MImm pi'
| PADerefMutBor :
  forall o pi v p k l pi',
    k <> MMove ->
    place_address_aux o (push_backf (PiUnbor) pi) v p k pi' ->
    place_address_aux o pi (VMutBor l v) (PDeref p) k pi'
| PADerefSharedBor :
  forall o pi pi' v t p l pi'',
    fp_applies pi' o (VShrLoan l v) ->
    place_address_aux o pi' (VShrLoan l v) p MImm pi'' ->
    place_address_aux o pi (VShrBor l t) (PDeref p) MImm pi''.

Definition place_address (o : state)(p : place)(k : mode)(pi : full_path) : Prop :=
  exists bigv,
    state_get (snd p) o = Some bigv /\ place_address_aux o (Inframes 0 (snd p), []) bigv (fst p) k pi.

Definition read_at(o : state)(p : place)(k : mode)(pi : full_path)(v : val) : Prop :=
  place_address o p k pi /\ fp_applies pi o v.

Definition read(o : state)(p : place)(k : mode)(v : val) : Prop :=
  exists pi, read_at o p k pi v.

Definition read_write(o : state)(p : place)(k : mode)(v w : val)(o' : state) : Prop :=
  exists pi, read_at o p k pi v /\ state_updates pi o w o'.

Inductive op_evals : state -> op -> val -> state -> Prop :=
| EMove :
  forall (o o' : state)(p : place)(v : val),
    read_write o p MMove v (bot_of (ty_of v)) o' ->
    no_bottoms v ->
    no_loans v ->
    op_evals o (OpMove p) v o'
| EPair :
  forall (o0 o1 o2 : state)(op0 op1 : op)(v0 v1 : val),
    op_evals o0 op0 v0 o1 ->
    op_evals o1 op1 v1 o2 ->
    op_evals o0 (OpPair op0 op1) (VPair v0 v1) o2
| ESumLeft :
  forall (o o' : state)(op : op)(v : val)(t : ty),
    op_evals o op v o' ->
    op_evals o (OpLeft op t) (VLeft v t) o'
| ESumRight :
    forall (o o' : state)(op : op)(v : val)(t : ty),
      op_evals o op v o' ->
      op_evals o (OpRight t op) (VRight t v) o'
| EUnit :
  forall o, op_evals o (OpUnit) VUnit o.

Inductive rv_evals : state -> rv -> val -> state -> Prop :=
| EOp :
  forall o op v o',
    op_evals o op v o' ->
    rv_evals o (RvOp op) v o'
| EMutBorrow :
  forall o o' p v l,
    read_write o p MMut v (VMutLoan l (ty_of v)) o' ->
    no_bottoms v ->
    no_loans v ->
    ~ (state_contains_loc l o) ->
    rv_evals o (RvRefMut p) (VMutBor l v) o'
| EShrBorrow :
  forall o o' p v l,
    let l_v' :=
      match v with
      | (VShrLoan l_old v'') => (l_old, VShrLoan l_old v'')
      | _ => (l, VShrLoan l v)
      end in
    read_write o p MImm v (snd l_v') o' ->
    no_bottoms v ->
    no_mut_loans v ->
    ~ (state_contains_loc l o) ->
    rv_evals o (RvRefShr p) (VShrBor (fst l_v') (ty_of v)) o'.

Definition fp_inside_borrowed_val(fp : full_path) : Prop :=
  dp_inside_borrowed_val (snd fp).

Inductive env_reorg : state -> state -> Prop :=
| ReorgEndShrLoan :
  forall l v pi o o',
    (* A shared loan may be released once no shared borrow of it is left. *)
    ~ state_contains_shr_bor l o ->
    fp_applies pi o (VShrLoan l v) ->
    state_updates pi o v o' ->
    env_reorg o o'
| ReorgEndShrBor :
  forall o o' fp l t,
    ~ fp_inside_borrowed_val fp ->
    fp_applies fp o (VShrBor l t) ->
    state_updates fp o (VBot (TRef TShr t)) o' ->
    env_reorg o o'
| ReorgEndMutBor :
  forall o o1 o2 fp owner l v t,
    ~ fp_inside_borrowed_val fp ->
    fp_applies fp o (VMutBor l v) ->
    (* The borrow gives back only a value it owns (thesis p. 170). *)
    no_loans v ->
    state_updates fp o (VBot (TRef TMut (ty_of v))) o1 ->
    fp_applies owner o1 (VMutLoan l t) ->
    state_updates owner o1 v o2 ->
    env_reorg o o2.

Definition push_anon(v : val)(o : state) : state :=
  {| frames := frames o; anons := (v :: anons o) |}.

Inductive assign_evals : state -> place -> rv -> state -> Prop :=
| AssignEvals :
  forall o rv v o' p o'',
    rv_evals o rv v o' ->
    assign_val_evals o' p v o'' ->
    assign_evals o p rv o''
with
  assign_val_evals : state -> place -> val -> state -> Prop :=
  | AssignValEvals :
    forall o' v p vp o'',
      read_write o' p MMut vp v o'' ->
      not (has_outer_loan vp) ->
      assign_val_evals o' p v (push_anon vp o'').

(** Popping the top frame moves its local and input values to the anons,
    so the borrows they hold survive in the caller's state. *)
Inductive pop_frame : state -> val -> state -> Prop :=
| PopFrame :
  forall o fr v vi vl,
    frames o = {| locv := vl; inv := vi; retv := v |} :: fr ->
    ~ has_outer_loan vl ->
    ~ has_outer_loan vi ->
    no_bottoms v ->
    no_loans v ->
    pop_frame o v {| frames := fr; anons := vi :: vl :: anons o |}.

(*
Based on the rule E-Call:

                    path    (r, o_end)    (r',  o_f)
 *)
Inductive exit_fn : place -> stmt_res -> stmt_res -> Prop :=
| ExitNoFuel :
  forall p,
    exit_fn p NoFuel NoFuel
| ExitPanic :
  forall p o_end,
    exit_fn p (Finished RPanic o_end) (Finished RPanic o_end)
| ExitRet :
  forall p v o_end o' o'',
    pop_frame o_end v o' ->
    assign_val_evals o' p v o'' ->
    exit_fn p (Finished RRet o_end) (Finished RUnit o'').

(* Step-indexed semantics *)
Inductive stmt_evals : program -> state -> stmt -> nat -> stmt_res -> Prop :=
  | EStepZero :
    forall p o s, stmt_evals p o s 0 NoFuel
  | EReturn :
    forall p o n,
      stmt_evals p o SRet (n + 1) (Finished RRet o)
  | EPanic :
    forall p o n,
      stmt_evals p o SPanic (n + 1) (Finished RPanic o)
  | EReorg :
    forall p o0 o1 s res n,
      env_reorg o0 o1 ->
      stmt_evals p o1 s (n + 1) res ->
      stmt_evals p o0 s (n + 1) res
  | ESeqUnit :
    forall p o0 s0 o1 s1 res n,
      stmt_evals p o0 s0 (n + 1) (Finished RUnit o1) ->
      stmt_evals p o1 s1 (n + 1) res ->
      stmt_evals p o0 (SSeq s0 s1) (n + 1) res
  | ESeqPropagate :
    forall o p s0 s1 n res,
      (forall o', res <> Finished RUnit o') ->
      stmt_evals p o s0 (n + 1) res ->
      stmt_evals p o (SSeq s0 s1) (n + 1) res
  | EMatchLeft :
    forall pr o p l v v' s1 s2 n res t,
      read o p MImm v ->
      v = (VLeft v' t) \/ v = (VShrLoan l (VLeft v' t)) ->
      stmt_evals pr o s1 (n + 1) res ->
      stmt_evals pr o (SMatch p s1 s2) (n + 1) res
  | EMatchRight :
    forall o p pr l v v' s1 s2 res n t,
      read o p MImm v ->
      v = (VRight t v') \/ v = (VShrLoan l (VRight t v')) ->
      stmt_evals pr o s2 (n + 1) res ->
      stmt_evals pr o (SMatch p s1 s2) (n + 1) res
  | EAssign :
    forall o pr p rv o' n,
      assign_evals o p rv o' ->
      stmt_evals pr o (SAssign p rv) (n + 1) (Finished RUnit o')
  | ECall :
    forall
    (fn : fn)(pr : program)(fndec : fndecl)(op : op)(opv : val)
    (o0 o1 : state)(p : place)(n : nat) body_res fn_res,
    In (fn, fndec) pr ->
    op_evals o0 op opv o1 ->
    let o_begin :=
      {|
        frames := {| inv := opv; retv := bot_of (ret fndec); locv := bot_of (local fndec) |} :: frames o1;
        anons := anons o1;
      |} in
    stmt_evals pr o_begin (body fndec) n body_res ->
    exit_fn p body_res fn_res ->
    stmt_evals pr o0 (SCall p fn op) (n + 1) fn_res
  | ENil :
    forall p o n,
      stmt_evals p o SNil (n + 1) (Finished RUnit o).
