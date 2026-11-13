(*! Aeneas tests/src/no_nested_borrows.rs, commit 88e5db37: module
    ExpandSimpliy, check_expand_simplify_symb1 and check_expand_simplify_symb2.

    https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/no_nested_borrows.rs#L527

    pub struct Wrapper<T>(T, T);

    https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/no_nested_borrows.rs#L537-L540

    pub struct Wrapper2 {
        b: bool,
        x: u32,
    }

    Types, Rust -> LLBC:
    - [Wrapper<bool>] -> [tpair_b = TPair tbool tbool]: field [0] is
      projection 0, field [1] is projection 1;
    - [Wrapper2] -> [tpair_b = TPair tbool tbool]: field [b] is projection 0,
      field [x] is projection 1;
    - [bool] -> [tbool = TSum TUnit TUnit]: [false] is [Left], [true] is
      [Right];
    - [u32] -> [tbool].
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

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/no_nested_borrows.rs#L529-L535

     pub fn check_expand_simplify_symb1(x: Wrapper<bool>) -> Wrapper<bool> {
         if x.0 {
             x
         } else {
             x
         }
     }

   Variables, Rust -> LLBC: [x] is [InVar]; the result is [RetVar]. *)
Definition check_expand_simplify_symb1 : fndecl := {|
  name := "check_expand_simplify_symb1";
  arg := tpair_b; local := TUnit; ret := tpair_b;
  body :=
    (* if x.0 *)
    IF $( inv . 0 )
    (* { x } *)
    THEN (block [$( retv ) ::= RvOp (OpMove $( inv )); SRet])
    (* else { x } *)
    ELSE (block [$( retv ) ::= RvOp (OpMove $( inv )); SRet])
|}.

Lemma check_expand_simplify_symb1_checks (pr : program) : borrow_checks pr check_expand_simplify_symb1.
Proof.
  borrow_check.
Qed.

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/no_nested_borrows.rs#L542-L548

     pub fn check_expand_simplify_symb2(x: Wrapper2) -> Wrapper2 {
         if x.b {
             x
         } else {
             x
         }
     }

   Variables, Rust -> LLBC: [x] is [InVar]; the result is [RetVar]. *)
Definition check_expand_simplify_symb2 : fndecl := {|
  name := "check_expand_simplify_symb2";
  arg := tpair_b; local := TUnit; ret := tpair_b;
  body :=
    (* if x.b *)
    IF $( inv . 0 )
    (* { x } *)
    THEN (block [$( retv ) ::= RvOp (OpMove $( inv )); SRet])
    (* else { x } *)
    ELSE (block [$( retv ) ::= RvOp (OpMove $( inv )); SRet])
|}.

Lemma check_expand_simplify_symb2_checks (pr : program) : borrow_checks pr check_expand_simplify_symb2.
Proof.
  borrow_check.
Qed.
