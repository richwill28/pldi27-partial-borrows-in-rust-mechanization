Require Import Mechanization.semantics.vanilla.combined.data.State.
Require Export Mechanization.semantics.vanilla.combined.data.SemanticsData.
Require Import Mechanization.semantics.vanilla.symbolic.data.Values.
Require Import Mechanization.semantics.vanilla.symbolic.operations.ValueOperations.
Require Mechanization.semantics.vanilla.symbolic.SymbolicSemantics.
Module SymState := Mechanization.semantics.vanilla.symbolic.data.State.
Require Import Mechanization.syntax.vanilla.Syntax Mechanization.semantics.common.operations.CommonOperations Mechanization.semantics.vanilla.common.operations.VanillaOperations.
Require Import Mechanization.semantics.common.data.Base Mechanization.semantics.common.operations.CommonOperations.

From Stdlib Require Import List PeanoNat Lia.
From Stdlib Require Import Basics.
From Stdlib Require Import Permutation.
From Stdlib Require Import Relations.Relation_Operators.
Require Import Mechanization.semantics.vanilla.common.operations.VanillaOperations.
Import ListNotations.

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

Definition frame_set(x : var)(v : val)(f : frame) : frame :=
  match x with
  | InVar => {| inv := v; locv := locv f; retv := retv f |}
  | LocVar => {| inv := inv f; locv := v; retv := retv f |}
  | RetVar => {| inv := inv f; locv := locv f; retv := v |}
  end.

Definition push_backf(seg : dp_segment)(dp : full_path) : full_path :=
  (fst dp, push_back seg (snd dp)).

Definition get_abs(r : nat)(o : state) : option region_abs :=
  nth_error (abs o) r.

Definition push_abs(a : region_abs)(o : state) : state :=
  {|
    frames := frames o;
    anons := anons o;
    abs := a :: (abs o);
  |}.

(* Gets the value stored at the top frame of the state *)
Definition state_get(x : var)(o : state) : option val :=
  frames_get x (frames o).

Definition state_get_va(x : val_addr)(s : state) : option val :=
  match x with
  | Inframes n x => option_map (frame_get x) (nth_error (frames s) n)
  | Inanons n => nth_error (anons s) n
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
  forall n v frames anons anons' abs,
    list_update n v anons anons' ->
    state_set_va (Inanons n) v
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
  forall i v abs_hd abs_tl reg_abs reg_abs' frame anons,
    let abs_before := abs_hd ++ [reg_abs] ++ abs_tl in
    let abs_after := abs_hd ++ [reg_abs'] ++ abs_tl in
    list_update i v reg_abs reg_abs' ->
    state_set_va (InAbs (List.length abs_hd) i) v
      {| frames := frame; anons := anons; abs := abs_before |}
      {| frames := frame; anons := anons; abs := abs_after |}.

Definition fp_applies(fp : full_path)(o : state)(v : val) : Prop :=
  exists bigv,
    state_get_va (fst fp) o = Some bigv /\ dp_applies (snd fp) bigv v.

Inductive state_contains_loc : loc -> state -> Prop :=
| SCL :
  forall l fp v o,
    fp_applies fp o v ->
    is_borrow_loan l v ->
    state_contains_loc l o.

Definition map_frame (f : val -> val) (fr : frame) : frame :=
  {| locv := f (locv fr); inv := f (inv fr); retv := f (retv fr) |}.

Definition map_state (f : val -> val) (o : state) : state :=
  {| frames := map (map_frame f) (frames o);
     anons  := map f (anons o);
     abs    := map (map f) (abs o) |}.

Inductive state_contains_mut_bor : loc -> state -> Prop :=
| SCMB :
  forall l o fp v,
    fp_applies fp o v ->
    is_mut_bor l v ->
    state_contains_mut_bor l o.

Inductive state_contains_shr_bor : loc -> state -> Prop :=
| SCSB :
  forall l o fp v,
    fp_applies fp o v ->
    is_shr_bor l v ->
    state_contains_shr_bor l o.

Inductive state_contains_mut_loan : loc -> state -> Prop :=
| SCML :
  forall l o fp v,
    fp_applies fp o v ->
    is_mut_loan l v ->
    state_contains_mut_loan l o.

Inductive state_contains_shr_loan : loc -> state -> Prop :=
| SCSL :
  forall l o fp v,
    fp_applies fp o v ->
    is_shr_loan l v ->
    state_contains_shr_loan l o.

Definition relabel_state (l l' : loc) : state -> state :=
  map_state (relabel_val l l').

Definition state_contains(v : val)(o : state) := exists fp, fp_applies fp o v.

Definition state_updates(fp : full_path)(s : state)(w : val)(s' : state) : Prop :=
  exists bigv bigv',
    state_get_va (fst fp) s = Some bigv /\
    ValueOperations.val_updates (snd fp) bigv w bigv' /\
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
(* These rules use LLBC semantics instead of LLBC# *)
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
  {| frames := frames o; anons := (v :: anons o); abs := abs o |}.

Inductive assign_evals : state -> place -> rv -> state -> Prop :=
| AssignEvals :
  forall o rv v o' p o'',
    rv_evals o rv v o' ->
    assign_val_evals o' p v o'' ->
    assign_evals o p rv o''
with
  assign_val_evals : state -> place -> val -> state -> Prop :=
  | AssignValEvals :
    forall o' v p vp o'' o''',
      read_write o' p MMut vp v o'' ->
      (not (has_outer_loan vp)) ->
      o''' = push_anon vp o'' ->
      assign_val_evals o' p v o'''.

(* as per page 170 of Son's thesis, fp cannot go through mutable borrow or shared loan.
Basically it means the given value is not borrowed
 *)
Definition fp_inside_borrowed_val(fp : full_path) : Prop :=
  dp_inside_borrowed_val (snd fp).

Definition fp_inside_region_abs(fp : full_path) : Prop :=
  exists r i, fst fp = InAbs r i.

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
      {| frames := FR; anons := anons'; abs := abs_hd ++ [a_hd ++ [e] ++ a_tl] ++ abs_tl |}
      v
      {| frames := FR; anons := anons'; abs := abs_hd ++ [a_hd ++ a_tl] ++ abs_tl |}.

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
    SymbolicSemantics.end_abstraction a result_bors ->
    (* We remove the abstraction, and put the resulting borrows back into the state *)
    env_reorg
      {| frames := frame; abs := abs_hd ++ [a] ++ abs_tl; anons := anons' |}
      {| frames := frame; abs := abs_hd ++ abs_tl; anons := result_bors ++ anons' |}.

Definition fp_inside_shared_loan(fp : full_path) : Prop :=
  dp_inside_shared_loan (snd fp).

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
    SymbolicSemantics.to_abs v a ->
    le1
      {| frames := frame; anons := v :: anons'; abs := abs' |}
      {| frames := frame; anons := anons'; abs := a ++ abs' |}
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
  forall fp ov ob v o',
    fp_applies fp ov v ->
    state_updates fp ov (VBot (ty_of v)) ob ->
    (not (has_outer_loan v)) ->
    not (fp_inside_region_abs fp \/ fp_inside_borrowed_val fp) ->
    (forall ta tb, ty_of v <> TPair ta tb) ->
    o' = push_anon v ob ->
    le1 ov o'
(* [borrow_checks] starts a callee with [abs := [a_in]] also when [a_in] is
   empty, and the call case of the soundness proof builds that abstraction
   from a caller state that holds none. *)
| LeEmptyAbs :
  forall frame anons' abs',
    le1
      {| frames := frame; anons := anons'; abs := abs' |}
      {| frames := frame; anons := anons'; abs := [] :: abs' |}
(* [LePermAbs] brings the two abstractions to the front. *)
| LeMergeAbs :
  forall frame anons' abs_tl a0 a1 a,
    SymbolicSemantics.merge_abs a0 a1 a ->
    le1
      {| frames := frame; anons := anons'; abs := a0 :: a1 :: abs_tl |}
      {| frames := frame; anons := anons'; abs := a :: abs_tl |}
(* Le-Abs-End-DupSharedBorrow (thesis Fig. 11.8, p. 205) is left out: the
   soundness proof does not need it (Lemma 16, p. 372, uses it where the right
   ends a retargeted shared borrow, which [LeReborrowSharedBorrow] with [n = 0]
   answers here), and no example needs it.  A duplicate shared borrow inside an
   abstraction stays until the abstraction ends.
   Le-Fresh-MutLoan and Le-Fresh-SharedLoan (thesis Fig. 11.8, p. 205) are
   left out.  The thesis uses them only to relate each branch to the join of
   two branches at a loop (Lemma 24, p. 389, cases Join-MutLoan-Other,
   Join-Other-MutLoan through the derived Le-Fresh-MutLoan-Abs of Fig. 11.9,
   p. 206, and Join-SharedLoan-Other, Join-Other-SharedLoan), and loops are
   not formalized. *)
| LeReborrowMutBorrow :
  forall l0 l1 fp v ob0 ob1,
    not (state_contains_loc l1 ob0) ->
    fp_applies fp ob0 (VMutBor l0 v) ->
    state_updates fp ob0 (VMutBor l1 v) ob1 ->
    le1 ob0 (push_anon (VMutBor l0 (VMutLoan l1 (ty_of v))) ob1)
| LeFreshSharedBorrow :
  forall o l v o',
    state_contains (VShrLoan l v) o ->
    o' = push_anon (VShrBor l (ty_of v)) o ->
    le1 o o'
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
(* The rule retargets [n] of the shared borrows of [l0], the ones
   [replace_values] picks; the other borrows keep pointing at the loan.  Read
   an arrow from a borrow to its loan.  A loan ends only when no arrow reaches
   it; an abstraction ends only when its loans have no incoming arrow, and its
   own arrows then disappear.

     before                  n = 1 (x only)                n = 2 (x and z)

     y: loan¹ [v]            y: loan¹ [v]                  y: loan¹ [v]
      ▲        ▲              ▲           ▲                      ▲
   x: bor¹   z: bor¹       z: bor¹   A: [bor¹, loan² σ]    A: [bor¹, loan² σ]
                                            ▲                ▲          ▲
                                         x: bor²          x: bor²    z: bor²

   In each picture [y] unfreezes exactly when [x] and [z] are both dead: a
   dead [x] frees [loan²], [A] can then end and its [bor¹] goes, and [loan¹]
   still waits for [z].  Reading through a retargeted borrow yields [σ] in
   place of [v], and the premises on [v] make [σ] an abstraction of it.  So
   retargeting some of the borrows is as sound as retargeting all of them,
   and it keeps [v] readable through the borrows left alone.  The call case
   of the soundness proof needs the partial form: it retargets the argument's
   borrow while the caller keeps its other borrows of the same loan. *)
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
(* [v] holds no borrows, as in the thesis.  The shared-borrow case of the
   simulation retargets through a loan held by an abstraction, whose content
   is location-free by [abs_locs_wf] (proofs/vanilla/spec/StateWF.v). *)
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
      {| frames := frame; anons := anons'; abs := abs1 |}
      {| frames := frame; anons := anons'; abs := abs2 |}
| LePermInAbs :
  forall frame anons' a a' abs_tl,
    Permutation a a' ->
    le1
      {| frames := frame; anons := anons'; abs := a :: abs_tl |}
      {| frames := frame; anons := anons'; abs := a' :: abs_tl |}
(* Anonymous values are reached only through borrows, never by their index,
   so their order carries no information.  The thesis keeps them as a set. *)
| LePermAnons :
  forall frame anons1 anons2 abs',
    Permutation anons1 anons2 ->
    le1
      {| frames := frame; anons := anons1; abs := abs' |}
      {| frames := frame; anons := anons2; abs := abs' |}
(* Le-AnonValue, thesis p. 205.  The thesis rule's premise names a value that
   its conclusion does not mention; the conclusion is transcribed as it
   stands, since it is what ending a fresh borrow needs. *)
| LeAnonValue :
  forall t o, le1 o (push_anon (bot_of t) o)
(* An abstraction drops a borrow of a loan it already covers: the loan sits
   under a loan whose borrow it holds.  The place the loan guards is then
   frozen for as long as the abstraction lives whether or not the loan is, and
   after the abstraction ends the borrow would be an anon nothing reads
   through.  A borrow of a loan the abstraction holds itself is cancelled
   when the two meet, by [MergeAbsShared]. *)
| LeAbsDropCoveredBorrow :
  forall frame anons' abs_tl a l t,
    abs_covers {| frames := frame; anons := anons'; abs := a :: abs_tl |} a l ->
    le1
      {| frames := frame; anons := anons'; abs := (VShrBor l t :: a) :: abs_tl |}
      {| frames := frame; anons := anons'; abs := a :: abs_tl |}
(* Le-Subst of HLPL, for a label whose loan is present, and on the mutable
   side whose borrow is present too.  The loan premise keeps the label local:
   an orphan borrow's label belongs to the state this one is framed into.  The
   label invariants of [state_wf] keep the label of one kind, with one loan and
   one mutable borrow; every lemma that analyses a refinement step assumes
   them of its left state.  No thesis counterpart. *)
| LeRename :
  forall l0 l1 o,
    state_contains_shr_loan l0 o \/
    (state_contains_mut_loan l0 o /\ state_contains_mut_bor l0 o) ->
    ~ state_contains_loc l1 o ->
    le1 o (relabel_state l0 l1 o).

Definition le_sharp : state -> state -> Prop :=
  clos_refl_trans state le1.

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

Definition exit_fn_lifted(p : place)(body_res : list stmt_res)(final_res : list stmt_res) : Prop :=
  Forall2
    (fun body_r final_r => exit_fn p body_r final_r)
    body_res
    final_res.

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
  forall o n pr,
    stmt_evals pr o SPanic (n + 1) [Finished RPanic o]
| EReorg :
    forall o0 pr o1 s res n,
      env_reorg o0 o1 ->
      stmt_evals pr o1 s (n + 1) res ->
      stmt_evals pr o0 s (n + 1) res
| ESeq :
  forall
    (pr : program)
    (n : nat)
    (o : state)(s0 s1 : stmt)(s0_res : list stmt_res)
    (s_sharp_is : list (list stmt_res)),
    stmt_evals pr o s0 (n + 1) s0_res ->
    stmt_evals_lifted pr (unit_states s0_res) s1 (n + 1) s_sharp_is ->
    stmt_evals pr o (SSeq s0 s1) (n + 1) (concat s_sharp_is ++ non_unit s0_res)
| EAssign :
    forall o pr p rv o' n,
      assign_evals o p rv o' ->
      stmt_evals pr o (SAssign p rv) (n + 1) [Finished RUnit o']
(* Match symbolic. It is not enough and we do need a normal E-Match rule, because
not always the matched values is of shape (VSymbolic s).

For example: match once, and then match again on the same path
 *)
| EMatchSymbolic :
  forall o o0 o1 p pi pi' v pr l stm0 stm1 t0 t1 s0_sharp s1_sharp n,
    read_at o p MImm pi v ->
    v = VSymbolic (TSum t0 t1) /\ pi' = pi \/ v = VShrLoan l (VSymbolic (TSum t0 t1)) /\ pi' = push_backf PiUnloan pi ->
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
  forall
    (fn : fn)(pr : program)(fndec : fndecl)(op : op)(opv : val)
    (o0 o1 : state)(p : place)(n : nat)(body_res fn_res: list stmt_res),
    In (fn, fndec) pr ->
    op_evals o0 op opv o1 ->
    val_ty opv (arg fndec) ->
    let o_begin :=
      {|
        frames := {| inv := opv; retv := bot_of (ret fndec); locv := bot_of (local fndec) |} :: frames o1;
        abs := abs o1;
        anons := anons o1;
      |} in
    stmt_evals pr o_begin (body fndec) n body_res ->
    exit_fn_lifted p body_res fn_res ->
    stmt_evals pr o0 (SCall p fn op) (n + 1) fn_res
| ENil :
    forall o pr n, stmt_evals pr o SNil (n + 1) [Finished RUnit o]
with
  stmt_evals_lifted :
    program -> list state -> stmt -> nat -> list (list stmt_res) -> Prop :=
  | ELiftedNil :
    forall p n s, stmt_evals_lifted p [] s n []
  | ELiftedCons :
    forall p n o0 os s o0r osr,
      stmt_evals_lifted p os s n osr ->
      stmt_evals p o0 s n o0r ->
      stmt_evals_lifted p (o0 :: os) s n (o0r :: osr).
