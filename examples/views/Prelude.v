(*! Shared encodings for the views example programs, as in
    [examples/vanilla/Prelude.v]: [bool] is [() + ()] with
    [false = Left ()] and [true = Right ()]; places are written [$( p )]
    with [p] built from [inv], [locv], [retv], [*p] and [p . n], steps
    applied left to right. *)

Require Import Mechanization.semantics.views.common.operations.ViewsOperations.
Require Import Mechanization.semantics.views.symbolic.data.Values Mechanization.semantics.views.symbolic.operations.ValueOperations.
From Stdlib Require Import List String.
Import ListNotations.
Open Scope string_scope.

Definition tbool : ty := TSum TUnit TUnit.
Definition op_false : op := OpLeft OpUnit TUnit.
Definition op_true : op := OpRight TUnit OpUnit.
Definition vfalse : val := VLeft VUnit TUnit.
Definition vtrue : val := VRight TUnit VUnit.
(** An unknown boolean, as an argument holds on entry. *)
Definition sb : val := VSymbolic tbool.

(** A pair of booleans, the struct the examples borrow parts of. *)
Definition tpair : ty := TPair tbool tbool.

(** Reading a place, [assert!] in Rust: a match with empty branches. *)
Definition read (p : place) : stmt := SMatch p SNil SNil.

(** [IF p THEN a ELSE b] runs [a] when [p] is [true]: the second branch of
    [SMatch]. *)
Definition if_ (p : place) (s_then s_else : stmt) : stmt := SMatch p s_else s_then.
Notation "'IF' p 'THEN' a 'ELSE' b" := (if_ p a b) (at level 200, right associativity).

(* [p ::= r] is [SAssign p r]. *)
Notation "p ::= r" := (SAssign p r) (at level 70, no associativity).

Declare Custom Entry place.
Notation "$( p )" := p (at level 0, p custom place at level 99).
Notation "[ p ]" := p (in custom place, p at level 99).
Notation "'inv'" := (PNil, InVar) (in custom place at level 0).
Notation "'locv'" := (PNil, LocVar) (in custom place at level 0).
Notation "'retv'" := (PNil, RetVar) (in custom place at level 0).
Notation "p . n" := (let '(c, x) := p in (projection_compose c (PProj n PNil), x))
  (in custom place at level 1, left associativity, n constr at level 0).
Notation "* p" := (let '(c, x) := p in (projection_compose c (PDeref PNil), x))
  (in custom place at level 2, p custom place at level 2).

(* [block [s0; s1; ...; sn]] is [SSeq s0 (SSeq s1 (... sn))]. *)
Fixpoint block (l : list stmt) : stmt :=
  match l with
  | [] => SNil
  | [s] => s
  | s :: r => SSeq s (block r)
  end.
