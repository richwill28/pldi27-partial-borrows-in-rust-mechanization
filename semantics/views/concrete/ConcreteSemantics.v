From Stdlib Require Import String Bool Relations.Relation_Operators List.
Require Export Mechanization.semantics.views.concrete.operations.ValueOperations.
Require Export Mechanization.semantics.views.concrete.data.State.
Require Export Mechanization.semantics.views.concrete.data.SemanticsData.

Import ListNotations.

Definition push_backf (seg : dp_segment) (fp : full_path) : full_path :=
  (fst fp, push_back seg (snd fp)).

Definition frame_get (x : var) (f : frame) : val :=
  match x with
  | InVar  => (inv f)
  | LocVar => (locv f)
  | RetVar => (retv f)
  end.

Definition frames_get (x : var) (frames : list frame) : option val :=
  match frames with
  | nil => None
  | f :: _ => Some (frame_get x f)
  end.

Definition state_get (x : var) (o : state) : option val :=
  frames_get x (frames o).

Definition frame_set (x : var) (v : val) (f : frame) : frame :=
  match x with
  | InVar => {| inv := v; locv := locv f; retv := retv f |}
  | LocVar => {| inv := inv f; locv := v; retv := retv f |}
  | RetVar => {| inv := inv f; locv := locv f; retv := v |}
  end.

Definition state_get_va (x : val_addr) (o : state) : option val :=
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

Definition fp_applies (fp : full_path) (o : state) (v : val) : Prop :=
  exists bigv,
    state_get_va (fst fp) o = Some bigv /\
    dp_applies (snd fp) bigv v.

(** The path of the reference that holds the entry. *)
Definition fea_path (fea : full_entry_addr) : full_path :=
  (fst fea, fst (snd fea)).

Definition fea_applies (fea : full_entry_addr) (o : state) (b : borrow_entry) : Prop :=
  exists bigv,
    state_get_va (fst fea) o = Some bigv /\
    dea_applies (snd fea) bigv b.

Inductive state_contains_loc : loc -> state -> Prop :=
  | SCL :
    forall l fp v o,
      fp_applies fp o v ->
      is_borrow_loan l v ->
      state_contains_loc l o.

Inductive state_contains_shr_bor : loc -> state -> Prop :=
  | SCSB :
    forall l o fp v,
      fp_applies fp o v ->
      has_shr_entry l v ->
      state_contains_shr_bor l o.

Definition state_updates
  (fp : full_path) (s : state) (w : val) (s' : state) : Prop :=
  exists bigv bigv',
    state_get_va (fst fp) s = Some bigv /\
    val_updates (snd fp) bigv w bigv' /\
    state_set_va (fst fp) bigv' s s'.

Definition state_updates_entry
  (fea : full_entry_addr) (s : state) (b' : borrow_entry) (s' : state) : Prop :=
  exists bigv bigv',
    state_get_va (fst fea) s = Some bigv /\
    val_updates_entry (snd fea) bigv b' bigv' /\
    state_set_va (fst fea) bigv' s s'.

Inductive place_address_aux :
  state -> full_path -> val -> projection -> mode -> full_path -> Prop :=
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

  (* through the mutable entry covering part [q], see [vp_to_projection] *)
  | PADerefMutBor :
    forall o pi t bc q l v p k pi',
      vp_applies q bc (BMut l v) ->
      k <> MMove ->
      place_address_aux o (push_backf (PiUnbor q) pi) v p k pi' ->
      place_address_aux o pi (VBorrow t bc)
        (PDeref (projection_compose (vp_to_projection q) p)) k pi'

  (* through the shared entry covering part [q], continuing at its loan *)
  | PADerefSharedBor :
    forall o pi pi' t bc q l u v p pi'',
      vp_applies q bc (BShared l u) ->
      fp_applies pi' o (VShrLoan l v) ->
      place_address_aux o pi' (VShrLoan l v) p MImm pi'' ->
      place_address_aux o pi (VBorrow t bc)
        (PDeref (projection_compose (vp_to_projection q) p)) MImm pi''.

Definition place_address
  (o : state) (p : place) (k : mode) (pi : full_path) : Prop :=
  exists bigv,
    state_get (snd p) o = Some bigv /\
    place_address_aux o (Inframes 0 (snd p), []) bigv (fst p) k pi.

Definition read_at
  (o : state) (p : place) (k : mode) (pi : full_path) (v : val) : Prop :=
  place_address o p k pi /\ fp_applies pi o v.

Definition read (o : state) (p : place) (k : mode) (v : val) : Prop :=
  exists pi,
    read_at o p k pi v.

Definition read_write
  (o : state) (p : place) (k : mode) (v w : val) (o' : state) : Prop :=
  exists pi,
    read_at o p k pi v /\ state_updates pi o w o'.

(* The type a new reference records: the place's type, walked from the root
   slot's type along the path, reading the annotation of each reference it
   dereferences.  The value does not give it: for [&{.0} *r] with
   [r : &{.0} (A, B)], the field [B] is in no value [r] reaches, only in its
   annotation.  rustc types [Rvalue::Ref] the same way, by [Place::ty] from
   the local's declared type. *)

Definition place_type (o : state) (p : place) : option ty :=
  match state_get (snd p) o with
  | Some v => projected_type (ty_of v) (fst p)
  | None => None
  end.

(* Baseline operand rules: moves require no bottoms and no loans. *)

Inductive op_evals : state -> op -> val -> state -> Prop :=
  | EMove :
    forall (o o' : state) (p : place) (v : val),
      read_write o p MMove v (bot_of (ty_of v)) o' ->
      no_bottoms v ->
      no_loans v ->
      op_evals o (OpMove p) v o'

  | EPair :
    forall (o0 o1 o2 : state) (op0 op1 : op) (v0 v1 : val),
      op_evals o0 op0 v0 o1 ->
      op_evals o1 op1 v1 o2 ->
      op_evals o0 (OpPair op0 op1) (VPair v0 v1) o2

  | ESumLeft :
    forall (o o' : state) (op : op) (v : val) (t : ty),
      op_evals o op v o' ->
      op_evals o (OpLeft op t) (VLeft v t) o'

  | ESumRight :
    forall (o o' : state) (op : op) (v : val) (t : ty),
      op_evals o op v o' ->
      op_evals o (OpRight t op) (VRight t v) o'

  | EUnit :
    forall o,
      op_evals o (OpUnit) VUnit o.

(** One entry: the vanilla mutable and shared borrow rules at place [p]. *)
Inductive borrow_at :
  state -> place -> tyref_mode -> borrow_entry -> state -> Prop :=
  | MutBorrowAt :
    forall o o' p v l,
      read_write o p MMut v (VMutLoan l (ty_of v)) o' ->
      no_bottoms v ->
      no_loans v ->
      ~ state_contains_loc l o ->
      borrow_at o p TMut (BMut l v) o'

  | SharedBorrowAt :
    forall o o' p v l,
      let l_v' :=
        match v with
        | VShrLoan l_old v' => (l_old, VShrLoan l_old v')
        | _ => (l, VShrLoan l v)
        end in
      read_write o p MImm v (snd l_v') o' ->
      no_bottoms v ->
      no_mut_loans v ->
      ~ state_contains_loc l o ->
      borrow_at o p TShr (BShared (fst l_v') (ty_of v)) o'.

Definition push_anon (v : val) (o : state) : state :=
  {| frames := frames o; anons := (v :: anons o) |}.

(* View-specific grouping of one or two ordinary component borrows. *)

Inductive borrow_evals :
  state -> place -> view -> borrow_content -> state -> Prop :=
  | BorrowSingle :
    forall o o' p q k b,
      borrow_at o (projection_compose (fst p) (vp_to_projection q), snd p) k b o' ->
      borrow_evals o p (SingleView q k)
        (SingleBorrow q b) o'

  | BorrowDouble :
    forall o0 o1 o2 p k0 k1 b0 b1,
      borrow_at o0 (projection_compose (fst p) (vp_to_projection VP0), snd p) k0 b0 o1 ->
      (* a mutable first entry's content has left [o1]; held here, its labels are not fresh for the second borrow *)
      borrow_at (push_anon (entry_content b0) o1)
        (projection_compose (fst p) (vp_to_projection VP1), snd p) k1 b1
        (push_anon (entry_content b0) o2) ->
      borrow_evals o0 p (DoubleView k0 k1)
        (DoubleBorrow b0 b1) o2.

Inductive rv_evals : state -> rv -> val -> state -> Prop :=
  | EOp :
    forall o op v o',
      op_evals o op v o' ->
      rv_evals o (RvOp op) v o'

  | EBorrow :
    forall o o' p V t bc,
      place_type o p = Some t ->
      (* Keeps views off sum values: [borrow_evals] reaches part [q] of a sum through [PAProjSum*]. *)
      view_applicable t V ->
      borrow_evals o p V bc o' ->
      rv_evals o (RvBorrow V p) (VBorrow t bc) o'.

Inductive assign_evals : state -> place -> rv -> state -> Prop :=
  | AssignEvals :
    forall o rv v o' p o'',
      rv_evals o rv v o' ->
      assign_val_evals o' p v o'' ->
      assign_evals o p rv o''

with assign_val_evals : state -> place -> val -> state -> Prop :=
  | AssignValEvals :
    forall o' v p vp o'',
      read_write o' p MMut vp v o'' ->
      not (has_outer_loan vp) ->
      assign_val_evals o' p v (push_anon vp o'').

Definition fp_inside_borrowed_val (fp : full_path) :=
  dp_inside_borrowed_val (snd fp).

Inductive env_reorg : state -> state -> Prop :=
  | ReorgEndShrLoan :
    forall l v pi o o',
      ~ state_contains_shr_bor l o ->
      fp_applies pi o (VShrLoan l v) ->
      state_updates pi o v o' ->
      env_reorg o o'

  (* A reference ends one entry at a time.  Each entry has its own loan in
     the owner, so each part goes back alone: ending entry 0 returns [x.0]
     while entry 1 still guards [x.1].  The ended entry becomes [BDead] and
     the reference stays, with its type, until [ReorgDropDead]; a dead entry
     has no path rule and counts as a bottom ([has_bottom]), so a half-dead
     reference is not read through its dead part, moved, borrowed or
     returned.  The simulation needs this granularity: a reference moved
     into a region abstraction is split into one element per entry, and
     after the abstraction ends those come back as anons that end one by
     one.  Vanilla ends a full-view reference in one step and views in two;
     in between views holds a dead reference where vanilla holds a bottom
     ([val_rel], proofs/views/spec/FromVanilla.v).
     [ReorgEndShrEntry] is vanilla's [ReorgEndShrBor] on one entry. *)
  | ReorgEndShrEntry :
    forall o o' fea l u,
      ~ fp_inside_borrowed_val (fea_path fea) ->
      fea_applies fea o (BShared l u) ->
      state_updates_entry fea o (BDead TShr) o' ->
      env_reorg o o'

  (* Vanilla's [ReorgEndMutBor] on one entry. *)
  | ReorgEndMutEntry :
    forall o o1 o2 fea owner l v t',
      ~ fp_inside_borrowed_val (fea_path fea) ->
      fea_applies fea o (BMut l v) ->
      no_loans v ->
      state_updates_entry fea o (BDead TMut) o1 ->
      fp_applies owner o1 (VMutLoan l t') ->
      state_updates owner o1 v o2 ->
      env_reorg o o2

  | ReorgDropDead :
    forall o o' pi t bc,
      fp_applies pi o (VBorrow t bc) ->
      all_dead bc = true ->
      state_updates pi o (bot_of (TRef (view_of bc) t)) o' ->
      env_reorg o o'.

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

(* Baseline statement rules and call structure, over the extended values. *)

Inductive stmt_evals : program -> state -> stmt -> nat -> stmt_res -> Prop :=
  | EStepZero :
    forall p o s,
      stmt_evals p o s 0 NoFuel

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
      (fn : fn) (pr : program) (fndec : fndecl) (op : op) (opv : val)
      (o0 o1 : state) (p : place) (n : nat) body_res fn_res,
      In (fn, fndec) pr ->
      op_evals o0 op opv o1 ->
      let o_begin :=
        {|
          frames :=
            {|
              inv := opv;
              retv := bot_of (ret fndec);
              locv := bot_of (local fndec)
            |} :: frames o1;
          anons := anons o1;
        |} in
      stmt_evals pr o_begin (body fndec) n body_res ->
      exit_fn p body_res fn_res ->
      stmt_evals pr o0 (SCall p fn op) (n + 1) fn_res

  | ENil :
    forall p o n,
      stmt_evals p o SNil (n + 1) (Finished RUnit o).
