(*! Aeneas tests/src/no_nested_borrows.rs, commit 88e5db37: choose, with
    [&'a T] in place of [&'a mut T].

    Types, Rust -> LLBC:
    - [T] -> [TUnit];
    - [bool] -> [tbool = TSum TUnit TUnit]: [false] is [Left], [true] is
      [Right];
    - [&'a T] -> [TRef TShr TUnit].
*)

Require Import Mechanization.semantics.vanilla.symbolic.data.State.
Require Import Mechanization.semantics.vanilla.symbolic.data.Values.
Require Import Mechanization.proofs.vanilla.symbolic.operations.ValueOperations.
Require Import Mechanization.semantics.vanilla.symbolic.SymbolicSemantics.
Require Import Mechanization.examples.vanilla.kit.CheckKit.
Require Import Mechanization.examples.vanilla.kit.ExitSolver.
Require Import Mechanization.examples.vanilla.kit.Signatures.
Require Import Mechanization.examples.vanilla.kit.BodyKit.
Require Import Mechanization.examples.vanilla.Prelude.
Require Import Mechanization.syntax.vanilla.Syntax Mechanization.semantics.common.operations.CommonOperations Mechanization.semantics.vanilla.common.operations.VanillaOperations.
Require Import Mechanization.semantics.common.data.Base Mechanization.proofs.common.lib Mechanization.proofs.common.operations.CommonOperations.

From Stdlib Require Import List String.
Import ListNotations.
Open Scope string_scope.

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/no_nested_borrows.rs#L191-L197, with every [&'a mut T] changed to [&'a T]:

     pub fn choose<'a, T>(b: bool, x: &'a mut T, y: &'a mut T) -> &'a mut T {
         if b {
             x
         } else {
             y
         }
     }

   Variables, Rust -> LLBC: the arguments [(b, x, y)] are [InVar], one
   pair: [b] is projection 0, [x] is projection 0 of projection 1, [y] is
   projection 1 of projection 1; the result is [RetVar]; [LocVar] is
   unused. *)
Definition choose : fndecl := {|
  name := "choose";
  arg := TPair tbool (TPair (TRef TShr TUnit) (TRef TShr TUnit));
  local := TUnit;
  ret := TRef TShr TUnit;
  body :=
    (* if b *)
    IF $( inv . 0 )
    (* { x } *)
    THEN (block [$( retv ) ::= RvOp (OpMove $( inv . 1 . 0 )); SRet])
    (* else { y } *)
    ELSE (block [$( retv ) ::= RvOp (OpMove $( inv . 1 . 1 )); SRet])
|}.

Lemma choose_checks (pr : program) : borrow_checks pr choose.
Proof.
  borrow_check.
Qed.
