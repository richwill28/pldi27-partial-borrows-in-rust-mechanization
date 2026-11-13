
Require Import Mechanization.semantics.vanilla.symbolic.data.State.
Require Export Mechanization.semantics.vanilla.symbolic.data.SemanticsData.
Require Import Mechanization.semantics.vanilla.symbolic.data.Values.
Require Import Mechanization.semantics.vanilla.symbolic.operations.ValueOperations.
Require Import Mechanization.syntax.vanilla.Syntax Mechanization.semantics.common.operations.CommonOperations Mechanization.semantics.vanilla.common.operations.VanillaOperations.
Require Import Mechanization.semantics.common.data.Base Mechanization.semantics.common.operations.CommonOperations.

From Stdlib Require Import List PeanoNat Lia.
From Stdlib Require Import Basics.
From Stdlib Require Import Permutation.
From Stdlib Require Import Relations.Relation_Operators.
Require Import Mechanization.semantics.vanilla.common.operations.VanillaOperations.
Import ListNotations.

Definition push_backf(seg : dp_segment)(dp : full_path) : full_path :=
  (fst dp, push_back seg (snd dp)).

Definition frame_get(x : var)(f : frame) : val :=
  match x with
  | InVar  => (inv f)
  | LocVar => (locv f)
  | RetVar => (retv f)
  end.

Definition frame_set(x : var)(v : val)(f : frame) : frame :=
  match x with
  | InVar => {| inv := v; locv := locv f; retv := retv f |}
  | LocVar => {| inv := inv f; locv := v; retv := retv f |}
  | RetVar => {| inv := inv f; locv := locv f; retv := v |}
  end.

Definition get_abs(r : nat)(o : state) : option region_abs :=
  nth_error (abs o) r.

Definition push_abs(a : region_abs)(o : state) : state :=
  {|
    vars := vars o;
    anons := anons o;
    abs := a :: (abs o);
  |}.

Definition state_get(x : var)(o : state) : val :=
  frame_get x (vars o).

Definition state_get_va(x : val_addr)(s : state) : option val :=
  match x with
  | Var x => Some (frame_get x (vars s))
  | Anon n => nth_error (anons s) n
  | InAbs r i =>
    match get_abs r s with
    | None => None
    | Some abs => nth_error abs i
    end
  end.

(* We can't define it as a function because we don't want to create new region abstraction
if one with given region doesn't exist
 *)
Inductive state_set_va : val_addr -> val -> state -> state -> Prop :=
| StateSetAnon :
  forall n v vars anons anons' abs,
    list_update n v anons anons' ->
    state_set_va (Anon n) v
      {| vars := vars; anons := anons; abs := abs |}
      {| vars := vars; anons := anons'; abs := abs |}
| StateSetFrames :
  forall x v frame anons abs,
    state_set_va (Var x) v
      {| vars := frame; anons := anons; abs := abs |}
      {| vars := frame_set x v frame; anons := anons; abs := abs |}
| StateSetAbs :
  forall i v abs_hd abs_tl reg_abs reg_abs' frame anons,
    let abs_before := abs_hd ++ [reg_abs] ++ abs_tl in
    let abs_after := abs_hd ++ [reg_abs'] ++ abs_tl in
    list_update i v reg_abs reg_abs' ->
    state_set_va (InAbs (List.length abs_hd) i) v
      {| vars := frame; anons := anons; abs := abs_before |}
      {| vars := frame; anons := anons; abs := abs_after |}.

Definition fp_applies(fp : full_path)(o : state)(v : val) : Prop :=
  exists bigv,
    state_get_va (fst fp) o = Some bigv /\ dp_applies (snd fp) bigv v.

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
    is_shr_bor l v ->
    state_contains_shr_bor l o.

Inductive state_contains_shr_loan : loc -> state -> Prop :=
| SCSL :
  forall l o fp v,
    fp_applies fp o v ->
    is_shr_loan l v ->
    state_contains_shr_loan l o.

Definition state_contains(v : val)(o : state) := exists fp, fp_applies fp o v.

Definition state_updates(fp : full_path)(s : state)(w : val)(s' : state) : Prop :=
  exists bigv bigv',
    state_get_va (fst fp) s = Some bigv /\
    val_updates (snd fp) bigv w bigv' /\
    state_set_va (fst fp) bigv' s s'.

(* A way to replace many values in a state at specified locations *)
Inductive replace_values_at : list full_path -> list val -> list val -> state -> state -> Prop :=
| ReplaceValsAtNil :
  forall o, replace_values_at [] [] [] o o
| ReplaceValsAtCons :
  forall fps vals vals' fp val val' o o' o'',
    replace_values_at fps vals vals' o o' ->
    fp_applies fp o' val ->
    state_updates fp o' val' o'' ->
    replace_values_at (fp :: fps) (val :: vals) (val' :: vals') o o''.

(* A way to replace many values in a state, handy in refinement rules:

O[a, b, c, ..] <= O[a', b', c', ..]
 *)
Definition replace_values(old_vals new_vals : list val)(o o' : state) : Prop :=
  exists fps, replace_values_at fps old_vals new_vals o o'.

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
    state_get (snd p) o = bigv /\ place_address_aux o (Var (snd p), []) bigv (fst p) k pi.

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
  forall o,
    op_evals o (OpUnit) VUnit o.

(* What borrowing the value [v] found at address [pi] does to the state, and
   which loan the borrow points at.  A value inside an abstraction is not
   touched: a fresh abstraction takes a loan of the value's type with unknown
   content, and a borrow of the innermost shared loan the address passes
   through, so the abstraction holding the value outlives the new loan's
   borrowers.  Which part of the content the borrow looks at is forgotten.
   Every address inside an abstraction that a read produces passes a shared
   loan: a path enters an abstraction only by [PADerefSharedBor] followed by
   [PASharedLoan].  Departs from the thesis (W-Deref-SharedBorrow, Fig. 9.4),
   which writes the new loan into the content. *)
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
      shr_borrow_at pi v o l (push_abs [VShrBor lk (ty_of vk); VShrLoan l (sym_of (ty_of v))] o).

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
  forall o o' p pi v l,
    read_at o p MImm pi v ->
    no_bottoms v ->
    no_mut_loans v ->
    shr_borrow_at pi v o l o' ->
    rv_evals o (RvRefShr p) (VShrBor l (ty_of v)) o'.

Definition push_anon(v : val)(o : state) : state :=
  {| vars := vars o; abs := abs o; anons := v :: (anons o) |}.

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
      (not (has_outer_loan vp)) ->
      assign_val_evals o' p v (push_anon vp o'').

(* as per page 170 of Son's thesis, fp cannot go through mutable borrow or shared loan.
Basically it means the given value is not borrowed
 *)

Definition fp_inside_borrowed_val(fp : full_path) : Prop :=
  dp_inside_borrowed_val (snd fp).

Definition fp_inside_region_abs(fp : full_path) : Prop :=
  exists r i, fst fp = InAbs r i.

Definition end_abstraction (a result : list val) : Prop := Forall2 end_elem a result.

(** The value a loan takes back.  In a frame or an anon it is written in
    place.  A loan held by an abstraction is a whole element, and the
    abstraction forgets the value: it keeps only loans and borrows
    ([abs_locs_wf], proofs/vanilla/spec/StateWF.v).  The thesis writes the value in
    (Reorg-End-MutBorrow#, Fig. 10.2 p. 179), and Le-ToAbs then has no way to
    rebuild the state (LEMMA16_COUNTEREXAMPLES.md, counterexample 3). *)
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
      {| vars := FR; anons := anons'; abs := abs_hd ++ [a_hd ++ [e] ++ a_tl] ++ abs_tl |}
      v
      {| vars := FR; anons := anons'; abs := abs_hd ++ [a_hd ++ a_tl] ++ abs_tl |}.

(* One step.  A run of reorganisations is a chain of [EReorg] steps. *)
Inductive env_reorg : state -> state -> Prop :=
| ReorgEndShrLoan :
  forall l v pi o o',
    (* A shared loan may be released once no shared borrow of it is left. *)
    ~ state_contains_shr_bor l o ->
    give_back pi (VShrLoan l v) o v o' ->
    env_reorg o o'
| ReorgEndShrBor :
  forall o o' fp l t,
    ~ fp_inside_borrowed_val fp ->
    (* A borrow held by a region abstraction ends only with the abstraction,
       through [ReorgEndAbstraction] (thesis Fig. 10.2, p. 179). *)
    ~ fp_inside_region_abs fp ->
    fp_applies fp o (VShrBor l t) ->
    (* A borrow whose loan is absent belongs to a state outside this one. *)
    state_contains_shr_loan l o ->
    state_updates fp o (VBot (TRef TShr t)) o' ->
    env_reorg o o'
| ReorgEndMutBor :
  forall o o1 o2 fp owner l v t,
    ~ fp_inside_borrowed_val fp ->
    (* A borrow held by a region abstraction ends only with the abstraction,
       through [ReorgEndAbstraction] (thesis Fig. 10.2, p. 179). *)
    ~ fp_inside_region_abs fp ->
    fp_applies fp o (VMutBor l v) ->
    (* The borrow gives back only a value it owns (thesis p. 170): a reborrow
       of a part of it keeps the whole loan alive, as NLL does. *)
    no_loans v ->
    state_updates fp o (VBot (TRef TMut (ty_of v))) o1 ->
    give_back owner (VMutLoan l t) o1 v o2 ->
    (* [GiveBackAbs] does not compare the loan's type with [v]'s. *)
    val_ty v t ->
    env_reorg o o2
| ReorgEndAbstraction :
  forall (a : region_abs)(result_bors : list (val)) abs_hd abs_tl anons' frame,
    (* We end the abstraction and produce resulting borrows *)
    end_abstraction a result_bors ->
    (* We remove the abstraction, and put the resulting borrows back into the state *)
    env_reorg
      {| vars := frame; abs := abs_hd ++ [a] ++ abs_tl; anons := anons' |}
      {| vars := frame; abs := abs_hd ++ abs_tl; anons := result_bors ++ anons' |}.

Definition fp_inside_shared_loan(fp : full_path) : Prop :=
  dp_inside_shared_loan (snd fp).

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
(* Departs from the thesis (ToAbs-SharedLoan, Fig. 11.10 p. 206), which moves
   the loan in with any content.  An abstraction element holds no location
   below its root ([abs_locs_wf], proofs/vanilla/spec/StateWF.v), so a content holding a
   borrow or a loan waits until that one is ended. *)
| ToAbsSharedLoan :
  forall l v,
    val_has_no_locs v ->
    to_abs (VShrLoan l v) [[VShrLoan l v]]
| ToAbsPair :
  forall vl al vr ar,
    to_abs vl al ->
    to_abs vr ar ->
    to_abs (VPair vl vr) (al ++ ar)
| ToAbsSharedBorrow :
  forall l t,
    to_abs (VShrBor l t) [[VShrBor l t]]
| ToAbsMutBorrow :
  forall l v va,
    no_borrows v ->
    no_bottoms v ->
    to_abs v va ->
    to_abs (VMutBor l v) [VMutBor l (VIgnored (ty_of v)) :: concat va].

Inductive merge_abs : region_abs -> region_abs -> region_abs -> Prop :=
| MergeAbsUnion :
  forall a0 a1,
    merge_abs a0 a1 (a0 ++ a1)
| MergeAbsMut :
  forall l t a0 a1 a,
    merge_abs a0 a1 a ->
    merge_abs (VMutLoan l t :: a0) (VMutBor l (VIgnored t) :: a1) a
(* The loan stays: other borrows of [l] in [a1] cancel against it too. *)
| MergeAbsShared :
  forall l v t a0 a1 a,
    In (VShrLoan l v) a0 ->
    merge_abs a0 a1 a ->
    merge_abs a0 (VShrBor l t :: a1) a.

(* Loan [l] cannot end while abstraction [a] lives: it sits under a loan
   whose borrow [a] holds.  A loan that is itself an element of [a] does not
   count: with it an abstraction holding a loan and a borrow of that loan
   could dissolve on the abstract side and never on the concrete side. *)
Inductive abs_covers (o : state)(a : region_abs)(l : loc) : Prop :=
| CoversUnder :
    forall l0 t v,
      In (VShrBor l0 t) a ->
      state_contains (VShrLoan l0 v) o ->
      loan_inside l v ->
      abs_covers o a l.

(* Refinement relation *)
Inductive le1 : state -> state -> Prop :=
| LeToAbs :
  forall frame v anons' abs' (a : list region_abs),
    to_abs v a ->
    le1
      {| vars := frame; anons := v :: anons'; abs := abs' |}
      {| vars := frame; anons := anons'; abs := a ++ abs' |}
(* [VIgnored] stands only under a mutable borrow inside an abstraction.  A
   symbolic value over a stray one could be matched on the right while the
   left, holding [VIgnored], has no match rule.
   Departs from the thesis in the last premise: a value is abstracted to a
   symbolic only at non-pair type, since a pair-typed symbolic is a tree
   ([sym_of]) and no rule expands a pair-typed leaf. *)
| LeToSymbolic :
  forall fp v ov os,
    fp_applies fp ov v ->
    state_updates fp ov (VSymbolic (ty_of v)) os ->
    val_has_no_locs v ->
    no_bottoms v ->
    no_ignored v ->
    (forall ta tb, ty_of v <> TPair ta tb) ->
    le1 ov os
(* Departs from the thesis, whose Le-MoveValue lets the path pass a mutable
   borrow.  The end-borrow reorganisations forbid that position, so a borrow
   moved from under a live mutable borrow into an anon could be ended there
   with no counterpart on the concrete side (LEMMA16_COUNTEREXAMPLES.md, counterexample 1).  [EMove]
   addresses satisfy the condition: [MMove] admits only the projection
   rules.
   Also departs in the type premise: only a non-pair-typed value moves into
   an anon, so a pair is moved leaf by leaf.  A whole-pair move followed by a
   component write on both sides leaves anons no rule relates: from
   [x ↦ (c, d)] on the left and [x ↦ (⊥, ⊥)], anon [(c, d)] on the right,
   [x.0 := v] leaves the left with anon [c] and [d] in [x.1], the right with
   anons [⊥] and [(c, d)], and no rule joins two anons into a pair. *)
| LeMoveValue :
  forall fp ov ob v,
    fp_applies fp ov v ->
    state_updates fp ov (VBot (ty_of v)) ob ->
    (not (has_outer_loan v)) ->
    not (fp_inside_region_abs fp \/ fp_inside_borrowed_val fp) ->
    (forall ta tb, ty_of v <> TPair ta tb) ->
    le1 ov (push_anon v ob)
(* No rule adds an empty abstraction: the exit check keeps the entry
   abstraction and merges the others into it. *)
(* [LePermAbs] brings the two abstractions to the front. *)
| LeMergeAbs :
  forall frame anons' abs_tl a0 a1 a,
    merge_abs a0 a1 a ->
    le1
      {| vars := frame; anons := anons'; abs := a0 :: a1 :: abs_tl |}
      {| vars := frame; anons := anons'; abs := a :: abs_tl |}
(* No Le-Fresh-MutLoan nor Le-Fresh-SharedLoan; see the note in
   [PlusSemantics.le1]. *)
| LeReborrowMutBorrow :
  forall l0 l1 fp v ob0 ob1,
    not (state_contains_loc l1 ob0) ->
    fp_applies fp ob0 (VMutBor l0 v) ->
    state_updates fp ob0 (VMutBor l1 v) ob1 ->
    le1 ob0 (push_anon (VMutBor l0 (VMutLoan l1 (ty_of v))) ob1)
(* No rule adds a shared borrow of an existing loan: [o1] has no place to
   hold it. *)
(* The two positions are those no statement writes: abstraction elements are
   never assigned, and a write through a shared borrow is refused.  Reads see
   through a loan, so once it has no borrower it is unobservable there and
   the right may drop it alone.  In a frame, an anon or under a mutable
   borrow the loan blocks a write, so dropping it on the right alone would
   let the right accept an assignment the left is stuck on; such a loan ends
   by [ReorgEndShrLoan] on both sides.  The abstraction case is the thesis's
   Le-Abs-End-SharedLoan.  The under-loan case: a shared reborrow passed
   through a call leaves the left a borrowerless loan under the original
   loan that the right never minted (commit 3895666).
   The label must be gone entirely, not only its borrows (the thesis asks for
   no borrow): a label names one loan, so the two agree, and the stronger form
   lets a reused label be renamed to a freshly minted one.
   The content is placed by [give_back]: a loan that is an abstraction element
   is dropped with its content, where the thesis's Le-Abs-End-SharedLoan keeps
   the content as an element (Le-Abs-ClearValue then removes it). *)
| LeEndSharedLoan :
  forall o o' fp l v,
    fp_inside_region_abs fp \/ fp_inside_shared_loan fp ->
    give_back fp (VShrLoan l v) o v o' ->
    not (state_contains_loc l o') ->
    le1 o o'
(* See the note at [PlusSemantics.LeReborrowSharedBorrow]. *)
(* The loan minted inside the abstraction holds [strip_outer_loans v], the value as a
   reader sees it through its shared loans, where the thesis (Figure 11.8,
   p. 205) holds a bare symbolic [σ].  The bare symbolic is one [LeToSymbolic]
   away, so nothing is lost; what is gained is that the copy refines like the
   original.  With [σ] the copy can only be refined on the right, by
   [EMatchSymbolic] writing an injection into it, and the concrete left state
   has no [le_sharp] path to the result.  [x] is [inv], [y] is [locv], [bool]
   is [() + ()]:

     ol:  x ↦ shr_loan 0 (Left ())   y ↦ shr_bor 0
     or:  x ↦ shr_loan 0 (Left ())   y ↦ shr_bor 1   A = [shr_bor 0; shr_loan 1 σ]
     o1:  x ↦ shr_loan 0 (Left ())   y ↦ shr_bor 1   A = [shr_bor 0; shr_loan 1 (Left σ0)]

   With [σ] in this rule, [ol ≤ or] by one application with [n = 1], and a
   match on [*y] writes [Left σ0] into the copy, taking [or] to [o1] in its
   first branch.  The left, which reads [Left ()], needs [ol ≤ o1], and no
   [le_sharp] rule turns a symbolic into an injection.  With [strip_outer_loans v] the
   copy is [Left ()] and one [LeToSymbolic] reaches [Left σ0].  Nested
   shared loans are dropped from the copy, not symbolised, or the same
   failure returns one loan deeper: for
   [x ↦ shr_loan 0 (shr_loan 2 (a, b), c)] the copy must be [((a, b), c)]. *)
| LeReborrowSharedBorrow :
  forall n l0 l1 v o o',
    not (state_contains_loc l1 o)->
    no_bottoms v ->
    no_mut_loans v ->
    no_borrows v ->
    state_contains (VShrLoan l0 v) o ->
    replace_values
      (repeat (VShrBor l0 (ty_of v)) n)
      (repeat (VShrBor l1 (ty_of v)) n)
      o o' ->
    le1 o (push_abs [VShrBor l0 (ty_of v); VShrLoan l1 (strip_outer_loans v)] o')
| LePermAbs :
  forall frame anons' abs1 abs2,
    Permutation abs1 abs2 ->
    le1
      {| vars := frame; anons := anons'; abs := abs1 |}
      {| vars := frame; anons := anons'; abs := abs2 |}
(* A region abstraction is a set; its list order carries no information. *)
| LePermInAbs :
  forall frame anons' a a' abs_tl,
    Permutation a a' ->
    le1
      {| vars := frame; anons := anons'; abs := a :: abs_tl |}
      {| vars := frame; anons := anons'; abs := a' :: abs_tl |}
(* Anonymous values are reached only through borrows, never by their index,
   so their order carries no information.  The thesis keeps them as a set. *)
| LePermAnons :
  forall frame anons1 anons2 abs',
    Permutation anons1 anons2 ->
    le1
      {| vars := frame; anons := anons1; abs := abs' |}
      {| vars := frame; anons := anons2; abs := abs' |}
(* No rule adds a bottom anon: the exit check could only drop it again. *)
(* An abstraction drops a borrow of a loan it already covers: the loan sits
   under a loan whose borrow it holds.  The place the loan guards is then
   frozen for as long as the abstraction lives whether or not the loan is, and
   after the abstraction ends the borrow would be an anon nothing reads
   through.  A borrow of a loan the abstraction holds itself is cancelled
   when the two meet, by [MergeAbsShared]. *)
| LeAbsDropCoveredBorrow :
  forall frame anons' abs_tl a l t,
    abs_covers {| vars := frame; anons := anons'; abs := a :: abs_tl |} a l ->
    le1
      {| vars := frame; anons := anons'; abs := (VShrBor l t :: a) :: abs_tl |}
      {| vars := frame; anons := anons'; abs := a :: abs_tl |}.

Definition le_sharp : state -> state -> Prop :=
  clos_refl_trans state le1.

(* Departs from the thesis, whose Proj-Input yields one value per argument:
   here a pair yields one element per reference inside it, the flat form
   [end_abstraction] reads.  No sum case: Aeneas has no references under an
   enum, so an argument type cannot be a sum containing references. *)
Inductive proj_input : val -> list val -> Prop :=
| ProjInputIgnore :
  forall v,
    contains_ref (ty_of v) = false ->
    proj_input v []
| ProjInputPair :
  forall v0 v0s v1 v1s,
    contains_ref (ty_of (VPair v0 v1)) = true -> (* to make disjoint iwth projinputignore *)
    proj_input v0 v0s ->
    proj_input v1 v1s ->
    proj_input (VPair v0 v1) (v0s ++ v1s)
| ProjInputMutBor :
  forall l v,
    contains_ref (ty_of v) = false ->
    proj_input (VMutBor l v) [VMutBor l (VIgnored (ty_of v))]
| ProjInputShrBor :
  forall t l,
    contains_ref t = false ->
    proj_input (VShrBor l t) [VShrBor l t].

Definition abs_contains_loc (l : loc)(a : region_abs) : Prop :=
  exists v, In v a /\ val_contains_loc l v.

(** A projection mints borrows in a value and their loans in an
    abstraction; two projections are disjoint when no label is in both
    outputs. *)
Definition val_abs_disjoint
  (v0 : val) (a0 : region_abs) (v1 : val) (a1 : region_abs) : Prop :=
  forall l,
    val_contains_loc l v0 \/ abs_contains_loc l a0 ->
    ~ (val_contains_loc l v1 \/ abs_contains_loc l a1).

Definition abs_disjoint (a0 a1 : region_abs) : Prop :=
  forall l, abs_contains_loc l a0 -> ~ abs_contains_loc l a1.

Inductive proj_output :
  ty -> val -> region_abs -> Prop :=
| ProjOutputSymbolic :
  forall t,
    contains_ref t = false ->
    proj_output t (sym_of t) []
| ProjOutputPair :
  forall t0 t1 v0 v1 a1s a2s,
    contains_ref (TPair t0 t1) = true -> (* to make disjoint with projoutput-symbolic *)
    proj_output t0 v0 a1s ->
    proj_output t1 v1 a2s ->
    val_abs_disjoint v0 a1s v1 a2s ->
    proj_output (TPair t0 t1) (VPair v0 v1) (a1s ++ a2s)
| ProjOutputShared :
  forall t l,
    contains_ref t = false ->
    proj_output (TRef TShr t) (VShrBor l t) [VShrLoan l (sym_of t)]
| ProjOutputMut :
  forall t l,
    contains_ref t = false ->
    proj_output (TRef TMut t) (VMutBor l (sym_of t)) [VMutLoan l t].

Inductive inst_sig :
  state ->  (* the caller's state before the argument is evaluated: the minted
              locations avoid the argument's own borrows, which the move takes
              out of the state *)
  val ->  (* input argument value *)
  ty ->  (* return type *)
  region_abs ->  (* produced region abstraction *)
  val ->  (* produced returned value *)
  Prop :=
| InstSig :
  forall o v t_out a_in v_out a_outs,
    (* We call project_input to create input abstractions *)
    proj_input v a_in ->
    (* We call project_output to create out abstractions *)
    proj_output t_out v_out a_outs ->
    (* The generated locations are fresh for the calling state *)
    (forall l, val_contains_loc l v_out \/ abs_contains_loc l a_outs -> ~ state_contains_loc l o) ->
    inst_sig o v t_out (a_in ++ a_outs) v_out.

Definition call_evals
  (pr : program)(o : state)(p : place)(f : fn)(op : op)(o'' : state) : Prop :=
  (* program contains the function declaration *)
  exists t ys t_ret body,
    In (f, {|
      name := f;
      arg := t;
      local := ys;
      ret := t_ret;
      body := body;
    |}) pr /\
  exists op_v o',
    op_evals o op op_v o' /\
  (* The callee is borrow-checked against its declared argument type: its
     entry abstractions come from [init_extern t].  The caller's come from
     the argument value ([inst_sig]), so the two agree only when the value
     has that type ([entry_reborrow], proofs/vanilla/soundness/CallReborrows.v). *)
    val_ty op_v t /\
  (* we produce abstractions and produce return value *)
  exists a_sigs v_out,
    inst_sig o op_v t_ret a_sigs v_out /\
    (* we evaluate assignment in the updated state *)
    assign_val_evals (push_abs a_sigs o') p v_out o''.

Definition unit_states (R : list (res * state)) : list state :=
  flat_map (fun r => match r with (RUnit, o) => [o] | _ => [] end) R.

Definition non_unit (R : list (res * state)) : list (res * state) :=
  filter (fun r => match r with (RUnit, _) => false | _ => true end) R.

Inductive stmt_evals : program -> state -> stmt -> list (res * state) -> Prop :=
| EReturn :
    forall o pr, stmt_evals pr o SRet [(RRet, o)]
| EPanic :
    forall o pr, stmt_evals pr o SPanic [(RPanic, o)]
| ESeq :
  forall
    (pr : program)
    (o : state)(s0 s1 : stmt)(s0_res : list (res * state))
    (s_sharp_is : list (list (res * state))),
    stmt_evals pr o s0 s0_res ->
    stmt_evals_lifted pr (unit_states s0_res) s1 s_sharp_is ->
    stmt_evals pr o (SSeq s0 s1) (concat s_sharp_is ++ non_unit s0_res)
| EAssign :
  forall o p rv o' pr,
    assign_evals o p rv o' ->
    stmt_evals pr o (SAssign p rv) [(RUnit, o')]
(* Match symbolic. It is not enough and we do need a normal E-Match rule, because
not always the matched values is of shape (VSymbolic s).

For example: match once, and then match again on the same path
 *)
| EMatchSymbolic :
  forall o o0 o1 p pi pi' v pr l stm0 stm1 t0 t1 s0_sharp s1_sharp,
    read_at o p MImm pi v ->
    v = VSymbolic (TSum t0 t1) /\ pi' = pi \/ v = VShrLoan l (VSymbolic (TSum t0 t1)) /\ pi' = push_backf PiUnloan pi ->
    state_updates pi' o (VLeft (sym_of t0) t1) o0 ->
    state_updates pi' o (VRight t0 (sym_of t1)) o1 ->
    stmt_evals pr o0 stm0 s0_sharp ->
    stmt_evals pr o1 stm1 s1_sharp ->
    stmt_evals pr o (SMatch p stm0 stm1) (s0_sharp ++ s1_sharp)
| EMatchLeft :
    forall o p pr l v v' s1 s2 res t,
      read o p MImm v ->
      v = (VLeft v' t) \/ v = (VShrLoan l (VLeft v' t)) ->
      stmt_evals pr o s1 res ->
      stmt_evals pr o (SMatch p s1 s2) res
| EMatchRight :
  forall o pr p l v v' s1 s2 res t,
    read o p MImm v ->
    v = (VRight t v') \/ v = (VShrLoan l (VRight t v')) ->
    stmt_evals pr o s2 res ->
    stmt_evals pr o (SMatch p s1 s2) res
(* Note how EReorg is the only source of nondeterminism in symbolic semantics.
 *)
| EReorg :
  forall pr o0 o1 s res,
    env_reorg o0 o1 ->
    stmt_evals pr o1 s res ->
    stmt_evals pr o0 s res
| ECall :
  forall o pr p f op o',
    call_evals pr o p f op o' ->
    stmt_evals pr o (SCall p f op) [(RUnit, o')]
| ENil :
    forall o pr, stmt_evals pr o SNil [(RUnit, o)]
with
  stmt_evals_lifted :
    program -> list state -> stmt -> list (list (res * state)) -> Prop :=
  | ELiftedNil :
    forall p s, stmt_evals_lifted p [] s []
  | ELiftedCons :
    forall p o0 os s o0r osr,
      stmt_evals_lifted p os s osr ->
      stmt_evals p o0 s o0r ->
      stmt_evals_lifted p (o0 :: os) s (o0r :: osr).

Inductive init_extern :
  ty ->  (* input type *)
  region_abs ->  (* result region abstraction *)
  Prop :=
| InitExternSymbolic :
  forall t,
    contains_ref t = false ->
    init_extern t []
| InitExternPair :
  forall t0 a0s t1 a1s,
    contains_ref (TPair t0 t1) = true -> (* to make disjoint with projoutput-symbolic *)
    init_extern t0 a0s ->
    init_extern t1 a1s ->
    (* the two components pick distinct locations *)
    abs_disjoint a0s a1s ->
    init_extern (TPair t0 t1) (a0s ++ a1s)
| InitExternMut :
  forall l t,
    contains_ref t = false ->
    init_extern (TRef TMut t) [VMutBor l (VIgnored t)]
| InitExternShared :
  forall l t,
    contains_ref t = false ->
    init_extern (TRef TShr t) [VShrBor l t].

(* Instantiates one argument of a signature as a fresh symbolic value [v] of
   type [t].  The return slot counts as an argument: borrow checking uses this
   at entry for the parameter and at exit for the returned value.  [a_ext]
   holds the borrows of the caller's loans, from [init_extern], and is the
   same at both ends; [reas] is the callee's abstraction, [a_ext] plus the
   loans minted for [v].

   Where this departs from the thesis.  The thesis has two predicates, [init]
   for the entry state and [final] for the exit state, and this file had them
   until 2026-09-09.  Both took the one [a_ext] that [init_extern] computes,
   both projected the value with [proj_output], both required the minted
   locations to avoid [a_ext], and they differed only in the type they were
   given and in the order the merge [abs_union] took its two abstractions:
   [abs_union a_ext a_out] at entry, [abs_union a_out a_ext] at exit.  Once the
   merge became the concatenation [a_ext ++ a_out] on both sides, in the
   commit that dropped [LeSubst] (2026-09-08), the two bodies were identical
   up to the type argument, and [final]'s extra argument-type parameter was
   never used.  The order inside one region abstraction carries no
   information, since [LePermInAbs] reorders it, so nothing is lost.  The entry/exit asymmetry lives in [fn_init_end_states], which
   feeds the argument type and value at entry and the return type and value
   at exit. *)
Definition inst_arg
  (t : ty)(a_ext : region_abs)(v : val)(reas : region_abs) : Prop :=
  exists a_out,
    proj_output t v a_out /\
    (forall l, abs_contains_loc l a_ext -> ~ (val_contains_loc l v \/ abs_contains_loc l a_out)) /\
  reas = a_ext ++ a_out.

(** The entry and exit states a signature prescribes, up to the choice of
    labels and symbolics: the body is executed from the first, and each of
    its results must refine the second.  The second holds [VBot] in [inv]
    and [locv], so the refinement itself moves the callee's argument and
    local out, by [LeMoveValue]: that is the rule's purpose in the thesis. *)
Inductive fn_init_end_states : fndecl -> state -> state -> Prop :=
  | FnInitEndStates :
    forall fd ext vin ain vout aout,
      init_extern (arg fd) ext ->
      inst_arg (arg fd) ext vin ain ->
      inst_arg (ret fd) ext vout aout ->
      fn_init_end_states fd
        {| vars :=
             {| inv := vin;
                locv := bot_of (local fd);
                retv := bot_of (ret fd) |};
           anons := [];
           abs := [ain] |}
        {| vars :=
             {| inv := bot_of (arg fd);
                locv := bot_of (local fd);
                retv := vout |};
           anons := [];
           abs := [aout] |}.

Definition fn_res_refines_state (s_sharp : list (res * state)) (o1 : state) : Prop :=
  forall '(res, o),
    In (res, o) s_sharp ->
    res = RPanic \/ res = RRet /\ le_sharp o o1.

Definition borrow_checks (pr : program) (f : fndecl) : Prop :=
  exists o0 o1 s_sharp,
    fn_init_end_states f o0 o1 /\
    stmt_evals pr o0 (body f) s_sharp /\
    fn_res_refines_state s_sharp o1.
