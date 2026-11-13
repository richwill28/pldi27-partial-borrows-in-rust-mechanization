(*! LLBC+ for the views calculus: the views symbolic values, paths, writes,
    reorganisations and refinement over a frame stack (data/State.v), with the
    concrete statement rules (fuel, calls that run the callee's body) and
    the symbolic match.  The device of the soundness proof: a concrete run
    embeds into it, and a symbolic run bounds it through [le_sharp]. *)

From Stdlib Require Import String Bool Relations.Relation_Operators List Permutation.
Require Export Mechanization.semantics.views.combined.operations.ValueOperations.
Require Export Mechanization.semantics.views.combined.data.State.
Require Export Mechanization.semantics.views.combined.data.SemanticsData.

Import ListNotations.

Definition push_backf (seg : dp_segment) (dp : full_path) : full_path :=
  (fst dp, push_back seg (snd dp)).

Definition frame_get (x : var) (f : frame) : val :=
  match x with
  | InVar  => (inv f)
  | LocVar => (locv f)
  | RetVar => (retv f)
  end.

Definition frame_set (x : var) (v : val) (f : frame) : frame :=
  match x with
  | InVar => {| inv := v; locv := locv f; retv := retv f |}
  | LocVar => {| inv := inv f; locv := v; retv := retv f |}
  | RetVar => {| inv := inv f; locv := locv f; retv := v |}
  end.

Definition get_abs (r : nat) (o : state) : option region_abs :=
  nth_error (abs o) r.

Definition push_abs (a : region_abs) (o : state) : state :=
  {|
    frames := frames o;
    anons := anons o;
    abs := a :: (abs o);
  |}.

Definition state_get (x : var) (o : state) : option val :=
  match frames o with
  | [] => None
  | f :: _ => Some (frame_get x f)
  end.

Definition state_get_va (x : val_addr) (s : state) : option val :=
  match x with
  | Inframes n x => option_map (frame_get x) (nth_error (frames s) n)
  | Anon n => nth_error (anons s) n
  | InAbs r i =>
      match get_abs r s with
      | None => None
      | Some abs => nth_error abs i
      end
  end.

Inductive state_set_va : val_addr -> val -> state -> state -> Prop :=
  | StateSetAnon :
    forall n v frames anons anons' abs,
      list_update n v anons anons' ->
      state_set_va (Anon n) v
        {| frames := frames; anons := anons; abs := abs |}
        {| frames := frames; anons := anons'; abs := abs |}

  | StateSetFrames :
    forall n x v frames frames' frame anons abs,
      nth_error frames n = Some frame ->
      list_update n (frame_set x v frame) frames frames' ->
      state_set_va (Inframes n x) v
        {| frames := frames; anons := anons; abs := abs |}
        {| frames := frames'; anons := anons; abs := abs |}

  | StateSetAbs :
    forall i v abs_hd abs_tl reg_abs reg_abs' frames anons,
      let abs_before := abs_hd ++ [reg_abs] ++ abs_tl in
      let abs_after := abs_hd ++ [reg_abs'] ++ abs_tl in
      list_update i v reg_abs reg_abs' ->
      state_set_va (InAbs (List.length abs_hd) i) v
        {| frames := frames; anons := anons; abs := abs_before |}
        {| frames := frames; anons := anons; abs := abs_after |}.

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

Inductive state_contains_shr_loan : loc -> state -> Prop :=
  | SCSL :
    forall l o fp v,
      fp_applies fp o v ->
      is_shr_loan l v ->
      state_contains_shr_loan l o.

Inductive state_contains_mut_loan : loc -> state -> Prop :=
  | SCML :
    forall l o fp t,
      fp_applies fp o (VMutLoan l t) ->
      state_contains_mut_loan l o.

Inductive state_contains_mut_bor : loc -> state -> Prop :=
  | SCMB :
    forall l o fp v,
      fp_applies fp o v ->
      has_mut_entry l v ->
      state_contains_mut_bor l o.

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

(** [olds] at [feas] replaced by [news], one entry after another. *)
Inductive replace_entries_at :
  list full_entry_addr -> list borrow_entry -> list borrow_entry -> state -> state -> Prop :=
  | ReplaceEntriesAtNil :
    forall o,
      replace_entries_at [] [] [] o o

  | ReplaceEntriesAtCons :
    forall feas bs bs' fea b b' o o' o'',
      replace_entries_at feas bs bs' o o' ->
      fea_applies fea o' b ->
      state_updates_entry fea o' b' o'' ->
      replace_entries_at (fea :: feas) (b :: bs) (b' :: bs') o o''.

Definition replace_entries
  (olds news : list borrow_entry) (o o' : state) : Prop :=
  exists feas,
    replace_entries_at feas olds news o o'.

(* Program-place access; shared dereference uses the baseline owner relation. *)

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

  | PADerefMutBor :
    forall o pi t bc q l v p k pi',
      vp_applies q bc (BMut l v) ->
      k <> MMove ->
      place_address_aux o (push_backf (PiUnbor q) pi) v p k pi' ->
      place_address_aux o pi (VBorrow t bc)
        (PDeref (projection_compose (vp_to_projection q) p)) k pi'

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

Inductive shr_borrow_at : full_path -> val -> state -> loc -> state -> Prop :=
  | ShrBorrowReuse :
    forall pi l0 v0 o,
      shr_borrow_at pi (VShrLoan l0 v0) o l0 o

  | ShrBorrowWrap :
    forall pi v l o o',
      (forall r i, fst pi <> InAbs r i) ->
      (forall l0 v0, v <> VShrLoan l0 v0) ->
      ~ state_contains_loc l o ->
      state_updates pi o (VShrLoan l v) o' ->
      shr_borrow_at pi v o l o'

  | ShrBorrowAbs :
    forall pi v l o r i dp2 lk vk,
      fst pi = InAbs r i ->
      (forall l0 v0, v <> VShrLoan l0 v0) ->
      ~ state_contains_loc l o ->
      snd pi = PiUnloan :: dp2 ->
      fp_applies (fst pi, []) o (VShrLoan lk vk) ->
      shr_borrow_at pi v o l
        (push_abs
          [VBorrow (ty_of vk)
             (SingleBorrow VPEpsilon (BShared lk (ty_of vk)));
           VShrLoan l (sym_of (ty_of v))]
          o).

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
    forall o o' p pi v l,
      read_at o p MImm pi v ->
      no_bottoms v ->
      no_mut_loans v ->
      shr_borrow_at pi v o l o' ->
      borrow_at o p TShr (BShared l (ty_of v)) o'.

Definition push_anon (v : val) (o : state) : state :=
  {| frames := frames o;
     abs := abs o;
     anons := v :: (anons o) |}.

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
      (not (has_outer_loan vp)) ->
      assign_val_evals o' p v (push_anon vp o'').

Definition fp_inside_borrowed_val (fp : full_path) : Prop :=
  dp_inside_borrowed_val (snd fp).

Definition fp_inside_region_abs (fp : full_path) : Prop :=
  exists r i,
    fst fp = InAbs r i.

Definition end_abstraction (a result : list val) :=
  Forall2 end_elem a result.

Inductive give_back : full_path -> val -> state -> val -> state -> Prop :=
  | GiveBackInPlace :
    forall fp w o v o',
      not (fp_inside_region_abs fp) ->
      fp_applies fp o w ->
      state_updates fp o v o' ->
      give_back fp w o v o'

  | GiveBackAbs :
    forall v e FR anons' abs_hd a_hd a_tl abs_tl,
      val_has_no_locs v ->
      give_back (InAbs (length abs_hd) (length a_hd), []) e
        {| frames := FR;
           anons := anons';
           abs := abs_hd ++ [a_hd ++ [e] ++ a_tl] ++ abs_tl |}
        v
        {| frames := FR;
           anons := anons';
           abs := abs_hd ++ [a_hd ++ a_tl] ++ abs_tl |}.

Inductive env_reorg : state -> state -> Prop :=
  | ReorgEndShrLoan :
    forall l v pi o o',
      ~ state_contains_shr_bor l o ->
      give_back pi (VShrLoan l v) o v o' ->
      env_reorg o o'

  (* A borrow held by a region abstraction ends only with the abstraction,
     through [ReorgEndAbstraction] (thesis Fig. 10.2, p. 179).  A borrow
     whose loan is absent belongs to a state outside this one. *)
  | ReorgEndShrEntry :
    forall o o' fea l u,
      ~ fp_inside_borrowed_val (fea_path fea) ->
      ~ fp_inside_region_abs (fea_path fea) ->
      fea_applies fea o (BShared l u) ->
      state_contains_shr_loan l o ->
      state_updates_entry fea o (BDead TShr) o' ->
      env_reorg o o'

  (* Vanilla's [ReorgEndMutBor] on one entry; the content goes back by
     [give_back]. *)
  | ReorgEndMutEntry :
    forall o o1 o2 fea owner l v t',
      ~ fp_inside_borrowed_val (fea_path fea) ->
      ~ fp_inside_region_abs (fea_path fea) ->
      fea_applies fea o (BMut l v) ->
      no_loans v ->
      state_updates_entry fea o (BDead TMut) o1 ->
      give_back owner (VMutLoan l t') o1 v o2 ->
      env_reorg o o2

  | ReorgDropDead :
    forall o o' pi t bc,
      fp_applies pi o (VBorrow t bc) ->
      all_dead bc = true ->
      state_updates pi o (bot_of (TRef (view_of bc) t)) o' ->
      env_reorg o o'

  | ReorgEndAbstraction :
    forall a result_bors abs_hd abs_tl anons' frame,
      end_abstraction a result_bors ->
      env_reorg
        {| frames := frame;
           abs := abs_hd ++ [a] ++ abs_tl;
           anons := anons' |}
        {| frames := frame;
           abs := abs_hd ++ abs_tl;
           anons := result_bors ++ anons' |}.

Definition relabel_state (l0 l1 : loc) (o : state) : state :=
  {| frames := map (fun f => {| locv := relabel_val l0 l1 (locv f);
                                inv := relabel_val l0 l1 (inv f);
                                retv := relabel_val l0 l1 (retv f) |}) (frames o);
     anons := map (relabel_val l0 l1) (anons o);
     abs := map (map (relabel_val l0 l1)) (abs o) |}.

Definition state_contains (v : val) (o : state) : Prop :=
  exists fp, fp_applies fp o v.

Definition fp_inside_shared_loan (fp : full_path) : Prop :=
  dp_inside_shared_loan (snd fp).

(** A value moves into abstractions; a reference goes in split on entry,
    one abstraction per live entry.  A mutable entry's abstraction holds
    the loans its content held and the entry with the content ignored. *)
Inductive to_abs : val -> list region_abs -> Prop :=
  | ToAbsEmpty :
    forall v,
      val_has_no_locs v ->
      to_abs v []

  | ToAbsSum :
    forall v v' t a,
      (v = VLeft v' t \/ v = VRight t v') ->
      to_abs v' a ->
      to_abs v a

  | ToAbsMutLoan :
    forall l t,
      to_abs (VMutLoan l t) [[VMutLoan l t]]

  | ToAbsSharedLoan :
    forall l v,
      val_has_no_locs v ->
      to_abs (VShrLoan l v) [[VShrLoan l v]]

  | ToAbsPair :
    forall vl al vr ar,
      to_abs vl al ->
      to_abs vr ar ->
      to_abs (VPair vl vr) (al ++ ar)

  | ToAbsBorrow :
    forall t bc a,
      content_to_abs bc a ->
      to_abs (VBorrow t bc) a

with entry_to_abs : borrow_entry -> list region_abs -> Prop :=
  | EntryToAbsShared :
    forall l t,
      entry_to_abs (BShared l t) [[VBorrow t (SingleBorrow VPEpsilon (BShared l t))]]

  | EntryToAbsMut :
    forall l v va,
      no_borrows v ->
      no_bottoms v ->
      to_abs v va ->
      entry_to_abs (BMut l v)
        [VBorrow (ty_of v) (SingleBorrow VPEpsilon (BMut l (VIgnored (ty_of v)))) :: concat va]

  | EntryToAbsDead :
    forall k,
      entry_to_abs (BDead k) []

with content_to_abs : borrow_content -> list region_abs -> Prop :=
  | ContentToAbsSingle :
    forall q b a,
      entry_to_abs b a ->
      content_to_abs (SingleBorrow q b) a

  | ContentToAbsDouble :
    forall b0 b1 a0 a1,
      entry_to_abs b0 a0 ->
      entry_to_abs b1 a1 ->
      content_to_abs (DoubleBorrow b0 b1) (a0 ++ a1).

Inductive merge_abs : region_abs -> region_abs -> region_abs -> Prop :=
  | MergeAbsUnion :
    forall a0 a1,
      merge_abs a0 a1 (a0 ++ a1)

  | MergeAbsMut :
    forall l t a0 a1 a,
      merge_abs a0 a1 a ->
      merge_abs (VMutLoan l t :: a0)
        (VBorrow t (SingleBorrow VPEpsilon (BMut l (VIgnored t))) :: a1) a

  | MergeAbsShared :
    forall l v t a0 a1 a,
      In (VShrLoan l v) a0 ->
      merge_abs a0 a1 a ->
      merge_abs a0 (VBorrow t (SingleBorrow VPEpsilon (BShared l t)) :: a1) a.

(* When [a] may drop its borrow of loan [l]: [l] is frozen for as long as
   [a] lives anyway.  That holds when [a] holds a borrow of another loan
   [l0] whose content holds [l]:

     a = [...; shr_bor l0; ...]      in o: shr_loan l0 (... shr_loan l ...)

   [l] does not end before [l0], and [l0] does not end before [a].  The
   borrow of [l] in [a] then forbids nothing, so deleting it loses nothing.

   [l] being an element of [a] itself is not such a case: an abstraction
   holding a loan and a borrow of that loan could drop the borrow and
   dissolve on the right, while the left side of the simulation keeps the
   borrow and never ends the abstraction. *)
Inductive abs_covers (o : state) (a : region_abs) (l : loc) : Prop :=
  | CoversUnder :
    forall l0 t v,
      In (VBorrow t (SingleBorrow VPEpsilon (BShared l0 t))) a ->
      state_contains (VShrLoan l0 v) o ->
      loan_inside l v ->
      abs_covers o a l.

Inductive le1 : state -> state -> Prop :=
  | LeToAbs :
    forall frame v anons' abs' (a : list region_abs),
      to_abs v a ->
      le1
        {| frames := frame; anons := v :: anons'; abs := abs' |}
        {| frames := frame; anons := anons'; abs := a ++ abs' |}

  (* Departs from the thesis as vanilla's [LeToSymbolic]
     (semantics/vanilla/combined/PlusSemantics.v). *)
  | LeToSymbolic :
    forall fp v ov os,
      fp_applies fp ov v ->
      state_updates fp ov (VSymbolic (ty_of v)) os ->
      val_has_no_locs v ->
      no_bottoms v ->
      no_ignored v ->
      (forall ta tb, ty_of v <> TPair ta tb) ->
      le1 ov os

  (* Departs from the thesis as vanilla's [LeMoveValue]. *)
  | LeMoveValue :
    forall fp ov ob v,
      fp_applies fp ov v ->
      state_updates fp ov (VBot (ty_of v)) ob ->
      (not (has_outer_loan v)) ->
      not (fp_inside_region_abs fp \/ fp_inside_borrowed_val fp) ->
      (forall ta tb, ty_of v <> TPair ta tb) ->
      le1 ov (push_anon v ob)

  (* [LeMoveValue] for one mutable entry: the entry is left dead, and an
     anon holds it as a full-view reference to its part. *)
  | LeMoveEntry :
    forall fea l v o o',
      ~ fp_inside_region_abs (fea_path fea) ->
      ~ fp_inside_borrowed_val (fea_path fea) ->
      fea_applies fea o (BMut l v) ->
      state_updates_entry fea o (BDead TMut) o' ->
      le1 o (push_anon (VBorrow (ty_of v) (SingleBorrow VPEpsilon (BMut l v))) o')

  (* [LePermAbs] brings the two abstractions to the front. *)
  | LeMergeAbs :
    forall frame anons' abs_tl a0 a1 a,
      merge_abs a0 a1 a ->
      le1
        {| frames := frame; anons := anons'; abs := a0 :: a1 :: abs_tl |}
        {| frames := frame; anons := anons'; abs := a :: abs_tl |}

  (* One mutable entry is reborrowed: the entry carries the fresh label, and
     an anon holds the old entry as a full-view reference to its part, with
     a loan of the fresh one. *)
  | LeReborrowMutBorrow :
    forall l0 l1 fea v ob0 ob1,
      not (state_contains_loc l1 ob0) ->
      fea_applies fea ob0 (BMut l0 v) ->
      state_updates_entry fea ob0 (BMut l1 v) ob1 ->
      le1 ob0
        (push_anon
          (VBorrow (ty_of v) (SingleBorrow VPEpsilon (BMut l0 (VMutLoan l1 (ty_of v))))) ob1)

  | LeEndSharedLoan :
    forall o o' fp l v,
      fp_inside_region_abs fp \/ fp_inside_shared_loan fp ->
      give_back fp (VShrLoan l v) o v o' ->
      not (state_contains_loc l o') ->
      le1 o o'

  (* Shared entries of [l0] are relabeled [l1]; the abstraction keeps a full
     borrow of [l0] and the loan [l1] with a copy of the content as a reader
     sees it (see the note at [SymbolicSemantics.LeReborrowSharedBorrow] of
     the vanilla calculus). *)
  | LeReborrowSharedBorrow :
    forall n l0 l1 v o o',
      not (state_contains_loc l1 o) ->
      no_bottoms v ->
      no_mut_loans v ->
      no_borrows v ->
      state_contains (VShrLoan l0 v) o ->
      replace_entries
        (repeat (BShared l0 (ty_of v)) n)
        (repeat (BShared l1 (ty_of v)) n)
        o o' ->
      le1 o
        (push_abs
          [VBorrow (ty_of v) (SingleBorrow VPEpsilon (BShared l0 (ty_of v)));
           VShrLoan l1 (strip_outer_loans v)]
          o')

  | LePermAbs :
    forall frame anons' abs1 abs2,
      Permutation abs1 abs2 ->
      le1
        {| frames := frame; anons := anons'; abs := abs1 |}
        {| frames := frame; anons := anons'; abs := abs2 |}

  | LePermInAbs :
    forall frame anons' a a' abs_tl,
      Permutation a a' ->
      le1
        {| frames := frame; anons := anons'; abs := a :: abs_tl |}
        {| frames := frame; anons := anons'; abs := a' :: abs_tl |}

  | LePermAnons :
    forall frame anons1 anons2 abs',
      Permutation anons1 anons2 ->
      le1
        {| frames := frame; anons := anons1; abs := abs' |}
        {| frames := frame; anons := anons2; abs := abs' |}

  (* An abstraction drops a shared borrow of a loan it already covers. *)
  | LeAbsDropCoveredBorrow :
    forall frame anons' abs_tl a l t,
      abs_covers {| frames := frame; anons := anons'; abs := a :: abs_tl |} a l ->
      le1
        {| frames := frame; anons := anons';
           abs := (VBorrow t (SingleBorrow VPEpsilon (BShared l t)) :: a) :: abs_tl |}
        {| frames := frame; anons := anons'; abs := a :: abs_tl |}
  (* The rules below have no counterpart in the symbolic refinement: the
     simulation builds them, the exit check does not need them. *)
  | LeEmptyAbs :
    forall frame anons' abs',
      le1
        {| frames := frame; anons := anons'; abs := abs' |}
        {| frames := frame; anons := anons'; abs := [] :: abs' |}

  | LeAnonValue :
    forall t o, le1 o (push_anon (bot_of t) o)

  (* A reference with every entry dead: what [ReorgDropDead] turns into a
     bottom. *)
  | LeAnonDead :
    forall t bc o, all_dead bc = true -> le1 o (push_anon (VBorrow t bc) o)

  (* The borrow an abstraction element releases when its abstraction ends: a
     full-view shared reference to the loaned part. *)
  | LeFreshSharedBorrow :
    forall o l v,
      state_contains (VShrLoan l v) o ->
      le1 o (push_anon (VBorrow (ty_of v) (SingleBorrow VPEpsilon (BShared l (ty_of v)))) o)

  (* Le-Subst of HLPL, for a label whose loan is present, and on the mutable
     side whose borrow is present too; the label invariants keep it of one
     kind, with one loan and one mutable entry. *)
  | LeRename :
    forall l0 l1 o,
      state_contains_shr_loan l0 o \/
      (state_contains_mut_loan l0 o /\ state_contains_mut_bor l0 o) ->
      ~ state_contains_loc l1 o ->
      le1 o (relabel_state l0 l1 o).

Definition le_sharp : state -> state -> Prop :=
  clos_refl_trans state le1.

(* Statements: the concrete rules over a frame stack, with fuel, and the
   symbolic match.  A run has a list of results, one per symbolic branch. *)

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
      pop_frame o v {| frames := fr; anons := vi :: vl :: anons o; abs := abs o |}.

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

Definition exit_fn_lifted (p : place) (body_res : list stmt_res) (final_res : list stmt_res) : Prop :=
  Forall2 (fun body_r final_r => exit_fn p body_r final_r) body_res final_res.

Definition unit_states (R : list stmt_res) : list state :=
  flat_map (fun r => match r with Finished RUnit o => [o] | _ => [] end) R.

Definition non_unit (R : list stmt_res) : list stmt_res :=
  filter (fun r => match r with Finished RUnit _ => false | _ => true end) R.

Inductive stmt_evals : program -> state -> stmt -> nat -> list stmt_res -> Prop :=
  | EStepZero :
    forall o pr s, stmt_evals pr o s 0 [NoFuel]

  | EReturn :
    forall o pr n,
      stmt_evals pr o SRet (n + 1) [Finished RRet o]

  | EPanic :
    forall o pr n,
      stmt_evals pr o SPanic (n + 1) [Finished RPanic o]

  | EReorg :
    forall o0 pr o1 s res n,
      env_reorg o0 o1 ->
      stmt_evals pr o1 s (n + 1) res ->
      stmt_evals pr o0 s (n + 1) res

  | ESeq :
    forall (pr : program) (n : nat) (o : state) (s0 s1 : stmt) (s0_res : list stmt_res)
      (s_sharp_is : list (list stmt_res)),
      stmt_evals pr o s0 (n + 1) s0_res ->
      stmt_evals_lifted pr (unit_states s0_res) s1 (n + 1) s_sharp_is ->
      stmt_evals pr o (SSeq s0 s1) (n + 1) (concat s_sharp_is ++ non_unit s0_res)

  | EAssign :
    forall o pr p rv o' n,
      assign_evals o p rv o' ->
      stmt_evals pr o (SAssign p rv) (n + 1) [Finished RUnit o']

  | EMatchSymbolic :
    forall o o0 o1 p pi pi' v pr l stm0 stm1 t0 t1 s0_sharp s1_sharp n,
      read_at o p MImm pi v ->
      v = VSymbolic (TSum t0 t1) /\ pi' = pi \/
      v = VShrLoan l (VSymbolic (TSum t0 t1)) /\ pi' = push_backf PiUnloan pi ->
      state_updates pi' o (VLeft (sym_of t0) t1) o0 ->
      state_updates pi' o (VRight t0 (sym_of t1)) o1 ->
      stmt_evals pr o0 stm0 (n + 1) s0_sharp ->
      stmt_evals pr o1 stm1 (n + 1) s1_sharp ->
      stmt_evals pr o (SMatch p stm0 stm1) (n + 1) (s0_sharp ++ s1_sharp)

  | EMatchLeft :
    forall o p pr l v v' s1 s2 n res t,
      read o p MImm v ->
      v = (VLeft v' t) \/ v = (VShrLoan l (VLeft v' t)) ->
      stmt_evals pr o s1 (n + 1) res ->
      stmt_evals pr o (SMatch p s1 s2) (n + 1) res

  | EMatchRight :
    forall o p l pr v v' s1 s2 res n t,
      read o p MImm v ->
      v = (VRight t v') \/ v = (VShrLoan l (VRight t v')) ->
      stmt_evals pr o s2 (n + 1) res ->
      stmt_evals pr o (SMatch p s1 s2) (n + 1) res

  | ECall :
    forall (fn : fn) (pr : program) (fndec : fndecl) (op : op) (opv : val)
      (o0 o1 : state) (p : place) (n : nat) (body_res fn_res : list stmt_res),
      In (fn, fndec) pr ->
      op_evals o0 op opv o1 ->
      val_ty opv (arg fndec) ->
      let o_begin :=
        {| frames := {| inv := opv; retv := bot_of (ret fndec); locv := bot_of (local fndec) |}
                       :: frames o1;
           abs := abs o1;
           anons := anons o1 |} in
      stmt_evals pr o_begin (body fndec) n body_res ->
      exit_fn_lifted p body_res fn_res ->
      stmt_evals pr o0 (SCall p fn op) (n + 1) fn_res

  | ENil :
    forall o pr n, stmt_evals pr o SNil (n + 1) [Finished RUnit o]

with stmt_evals_lifted :
  program -> list state -> stmt -> nat -> list (list stmt_res) -> Prop :=
  | ELiftedNil :
    forall p n s, stmt_evals_lifted p [] s n []
  | ELiftedCons :
    forall p n o0 os s o0r osr,
      stmt_evals_lifted p os s n osr ->
      stmt_evals p o0 s n o0r ->
      stmt_evals_lifted p (o0 :: os) s n (o0r :: osr).
