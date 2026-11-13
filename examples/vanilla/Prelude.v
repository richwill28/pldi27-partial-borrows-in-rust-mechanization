(*! Shared encodings for the example programs.

    [bool] is [() + ()] with [false = Left ()] and [true = Right ()].  A
    read of a place, [assert!] in the Rust sources, is a match with empty
    branches: [EMatchLeft]/[EMatchRight] read the place with [MImm], so a
    place holding [⊥] or a mutable loan is stuck, and a symbolic place is
    expanded by [EMatchSymbolic].

    The callees are given bodies so the programs read as whole crates, but
    a caller's check uses only their signatures. *)

Require Import Mechanization.syntax.vanilla.Syntax Mechanization.semantics.common.operations.CommonOperations Mechanization.semantics.vanilla.common.operations.VanillaOperations.

From Stdlib Require Import List String.
Import ListNotations.
Open Scope string_scope.

Definition tbool : ty := TSum TUnit TUnit.
Definition op_false : op := OpLeft OpUnit TUnit.
Definition op_true : op := OpRight TUnit OpUnit.
Definition tref_b : ty := TRef TMut tbool.

Definition read (p : place) : stmt := SMatch p SNil SNil.

(* [if p { s_then } else { s_else }] on a [bool] place: [true] is [Right],
   the second branch of [SMatch]. *)
Definition if_ (p : place)(s_then s_else : stmt) : stmt := SMatch p s_else s_then.

Notation "'IF' p 'THEN' a 'ELSE' b" := (if_ p a b) (at level 200, right associativity).

(* [p ::= r] is [SAssign p r]. *)
Notation "p ::= r" := (SAssign p r) (at level 70, no associativity).

(* Places: [$( p )] with [p] built from [inv], [locv], [retv], [*p]
   (dereference) and [p . n] (component or variant payload [n]), grouped
   by [[ ]].  Steps apply left to right: [$( [*locv] . 1 )] is
   [(PDeref (PProj 1 PNil), LocVar)]; [. n] binds tighter than [*]. *)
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

(* A library function known by its signature alone ([CheckKit.stub_checks]). *)
Definition stub (n : string)(a r : ty) : fndecl := {|
  name := n; arg := a; local := TUnit; ret := r; body := SPanic
|}.

(* fn incr(x : &mut u32) { *x += 1 }, with [u32] as [bool] and [+= 1] a read
   then a write of [true]. *)
Definition incr : fndecl := {|
  name := "incr";
  arg := tref_b; local := TUnit; ret := TUnit;
  body := block [read $( *inv );
               $( *inv ) ::= RvOp op_true;
               $( retv ) ::= RvOp OpUnit;
               SRet]
|}.

(* fn choose(b : bool, x : &mut T, y : &mut T) -> &mut T { if b { x } else { y } },
   with the arguments as one pair [(b, (x, y))] and [T] as [bool]. *)
Definition choose : fndecl := {|
  name := "choose";
  arg := TPair tbool (TPair tref_b tref_b); local := TUnit; ret := tref_b;
  body := IF $( inv . 0 )
          THEN (block [$( retv ) ::= RvOp (OpMove $( inv . 1 . 0 )); SRet])
          ELSE (block [$( retv ) ::= RvOp (OpMove $( inv . 1 . 1 )); SRet])
|}.

(* fn id_mut(x : &mut bool) -> &mut bool { x }  *)
Definition id_mut : fndecl := {|
  name := "id_mut";
  arg := tref_b; local := TUnit; ret := tref_b;
  body := block [$( retv ) ::= RvOp (OpMove $( inv )); SRet]
|}.

Definition tpair_b : ty := TPair tbool tbool.

(* fn id_shr_pair(x : &(bool, bool)) -> &(bool, bool) { x }  *)
Definition id_shr_pair : fndecl := {|
  name := "id_shr_pair";
  arg := TRef TShr tpair_b; local := TUnit; ret := TRef TShr tpair_b;
  body := block [$( retv ) ::= RvOp (OpMove $( inv )); SRet]
|}.

Definition tpair_ref_b : ty := TPair tref_b tref_b.

(* fn id_mut_pair(p : (&mut bool, &mut bool)) -> (&mut bool, &mut bool) { p }  *)
Definition id_mut_pair : fndecl := {|
  name := "id_mut_pair";
  arg := tpair_ref_b; local := TUnit; ret := tpair_ref_b;
  body := block [$( retv ) ::= RvOp (OpMove $( inv )); SRet]
|}.

(* A copy of a scalar, written out: the calculus has no copy operand, so
   [let y = x] for a [Copy] scalar [x] used again is [y = copy_b(&x)].
   The body rebuilds the value by a match, so the result holds no borrow of
   [x].  [copy_u] is the same at unit, whose only value needs no match. *)
Definition copy_b : fndecl := {|
  name := "copy_b";
  arg := TRef TShr tbool; local := TUnit; ret := tbool;
  body := block [
    SMatch $( *inv )
      ($( retv ) ::= RvOp op_false)
      ($( retv ) ::= RvOp op_true);
    SRet]
|}.

Definition copy_u : fndecl := {|
  name := "copy_u";
  arg := TRef TShr TUnit; local := TUnit; ret := TUnit;
  body := block [$( retv ) ::= RvOp OpUnit; SRet]
|}.

(* Overflow-checked integer arithmetic, Rust's [+], [-], [*], unary [-], [/]
   and [%] in debug mode, on integers encoded as [tbool]: the one-bit
   integers, unsigned [{0, 1}] ([false], [true]) or signed [{0, -1}].  Each
   reads its operands by matching on them and panics exactly when the
   one-bit operation overflows or divides by zero; otherwise it writes the
   result to [dst].  The panic branch is the one Rust's checked operation
   has. *)
Definition checked_add (dst a b : place) : stmt :=
  IF a THEN (IF b THEN SPanic ELSE (dst ::= RvOp op_true))
  ELSE (IF b THEN (dst ::= RvOp op_true) ELSE (dst ::= RvOp op_false)).

Definition checked_sub (dst a b : place) : stmt :=
  IF a THEN (IF b THEN (dst ::= RvOp op_false) ELSE (dst ::= RvOp op_true))
  ELSE (IF b THEN SPanic ELSE (dst ::= RvOp op_false)).

(* Unsigned: [1 * 1 = 1]. *)
Definition checked_mul_u (dst a b : place) : stmt :=
  IF a THEN (IF b THEN (dst ::= RvOp op_true) ELSE (dst ::= RvOp op_false))
  ELSE (IF b THEN (dst ::= RvOp op_false) ELSE (dst ::= RvOp op_false)).

(* Signed: [-1 * -1 = 1] overflows. *)
Definition checked_mul_i (dst a b : place) : stmt :=
  IF a THEN (IF b THEN SPanic ELSE (dst ::= RvOp op_false))
  ELSE (IF b THEN (dst ::= RvOp op_false) ELSE (dst ::= RvOp op_false)).

(* Signed: [-(-1) = 1] overflows. *)
Definition checked_neg (dst a : place) : stmt :=
  IF a THEN SPanic ELSE (dst ::= RvOp op_false).

Definition checked_div (dst a b : place) : stmt :=
  IF b THEN (IF a THEN (dst ::= RvOp op_true) ELSE (dst ::= RvOp op_false))
  ELSE SPanic.

Definition checked_rem (dst a b : place) : stmt :=
  IF b THEN (IF a THEN (dst ::= RvOp op_false) ELSE (dst ::= RvOp op_false))
  ELSE SPanic.

(* Rust core library methods on concrete scalar types, by their signatures,
   integers as [tbool]. *)
(* pub const fn wrapping_add(self, rhs: u32) -> u32 *)
Definition u32_wrapping_add : fndecl := stub "u32_wrapping_add" (TPair tbool tbool) tbool.
(* pub const fn wrapping_sub(self, rhs: u32) -> u32 *)
Definition u32_wrapping_sub : fndecl := stub "u32_wrapping_sub" (TPair tbool tbool) tbool.
(* pub const fn rotate_right(self, n: u32) -> u32 *)
Definition u32_rotate_right : fndecl := stub "u32_rotate_right" (TPair tbool tbool) tbool.
(* <u32 as Default>::default() -> u32 *)
Definition u32_default : fndecl := stub "u32_default" TUnit tbool.
(* <bool as Clone>::clone(&self) -> bool *)
Definition bool_clone : fndecl := stub "bool_clone" (TRef TShr tbool) tbool.
