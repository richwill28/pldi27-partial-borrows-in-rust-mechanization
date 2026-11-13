(*! Aeneas tests/src/bitwise.rs, commit 88e5db37: shift_u32 and xor_u32;
    tests/src/scalars.rs: u32_use_wrapping_add, u32_use_shift_right,
    add_and, u32_use_rotate_right and u32_default;
    tests/src/switch_test.rs: match_u32; tests/src/builtin.rs: clone_bool.

    Types, Rust -> LLBC:
    - [u32], [usize] -> [tbool]: an integer is its lowest bit, an even
      constant ([0], [2], [16]) is [false], an odd one ([1]) is [true];
    - [bool] -> [tbool = TSum TUnit TUnit]: [false] is [Left], [true] is
      [Right];
    - two arguments [(a, b)] are one pair: [a] is projection 0, [b]
      projection 1 of [InVar].
    A bitwise operation or a shift by a constant reads its operands, then
    writes [false]: the encoding does not track its result.  The library
    methods are [Prelude]'s stubs.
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

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/bitwise.rs#L5-L10

     pub fn shift_u32(a: u32) -> u32 {
         let i: usize = 16;
         let mut t = a >> i;
         t <<= i;
         t
     }

   Variables, Rust -> LLBC: [a] is [InVar]; [i] is projection 0, [t]
   projection 1 of [LocVar]; the result is [RetVar]. *)
Definition shift_u32 : fndecl := {|
  name := "shift_u32";
  arg := tbool; local := TPair tbool tbool; ret := tbool;
  body := block [
    (* let i: usize = 16; *)
    $( locv . 0 ) ::= RvOp op_false;
    (* let mut t = a >> i; *)
    read $( inv );
    read $( locv . 0 );
    $( locv . 1 ) ::= RvOp op_false;
    (* t <<= i; *)
    read $( locv . 1 );
    read $( locv . 0 );
    $( locv . 1 ) ::= RvOp op_false;
    (* t *)
    $( retv ) ::= RvOp (OpMove $( locv . 1 ));
    SRet]
|}.

Lemma shift_u32_checks (pr : program) : borrow_checks pr shift_u32.
Proof.
  borrow_check.
Qed.

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/bitwise.rs#L19-L21

     pub fn xor_u32(a: u32, b: u32) -> u32 {
         a ^ b
     }

   Variables, Rust -> LLBC: [a] is projection 0, [b] projection 1 of
   [InVar]; the result is [RetVar]. *)
Definition xor_u32 : fndecl := {|
  name := "xor_u32";
  arg := TPair tbool tbool; local := TUnit; ret := tbool;
  body := block [
    (* a ^ b *)
    read $( inv . 0 );
    read $( inv . 1 );
    $( retv ) ::= RvOp op_false;
    SRet]
|}.

Lemma xor_u32_checks (pr : program) : borrow_checks pr xor_u32.
Proof.
  borrow_check.
Qed.

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/scalars.rs#L3-L5

     fn u32_use_wrapping_add(x: u32, y: u32) -> u32 {
         x.wrapping_add(y)
     }

   Variables, Rust -> LLBC: [x] is projection 0, [y] projection 1 of
   [InVar]; the result is [RetVar].  [wrapping_add] takes [self] by value,
   so [x] and [y] are moved into its argument pair. *)
Definition u32_use_wrapping_add : fndecl := {|
  name := "u32_use_wrapping_add";
  arg := TPair tbool tbool; local := TUnit; ret := tbool;
  body := block [
    (* x.wrapping_add(y) *)
    SCall $( retv ) "u32_wrapping_add"
          (OpPair (OpMove $( inv . 0 )) (OpMove $( inv . 1 )));
    SRet]
|}.

Lemma u32_use_wrapping_add_checks (pr : program)
  (Hw : In ("u32_wrapping_add", u32_wrapping_add) pr) :
  borrow_checks pr u32_use_wrapping_add.
Proof.
  borrow_check.
Qed.

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/scalars.rs#L19-L21

     fn u32_use_shift_right(x: u32) -> u32 {
         x >> 2
     }

   Variables, Rust -> LLBC: [x] is [InVar]; the result is [RetVar]. *)
Definition u32_use_shift_right : fndecl := {|
  name := "u32_use_shift_right";
  arg := tbool; local := TUnit; ret := tbool;
  body := block [
    (* x >> 2 *)
    read $( inv );
    $( retv ) ::= RvOp op_false;
    SRet]
|}.

Lemma u32_use_shift_right_checks (pr : program) : borrow_checks pr u32_use_shift_right.
Proof.
  borrow_check.
Qed.

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/scalars.rs#L35-L37

     fn add_and(a: u32, b: u32) -> u32 {
         (b & a) + (b & a)
     }

   Variables, Rust -> LLBC: [a] is projection 0, [b] projection 1 of
   [InVar]; the first [b & a] is projection 0, the second projection 1 of
   [LocVar]; the result is [RetVar].  [+] is [Prelude.checked_add]. *)
Definition add_and : fndecl := {|
  name := "add_and";
  arg := TPair tbool tbool; local := TPair tbool tbool; ret := tbool;
  body := block [
    (* (b & a) + (b & a) *)
    read $( inv . 1 );
    read $( inv . 0 );
    $( locv . 0 ) ::= RvOp op_false;
    read $( inv . 1 );
    read $( inv . 0 );
    $( locv . 1 ) ::= RvOp op_false;
    checked_add $( retv ) $( locv . 0 ) $( locv . 1 );
    SRet]
|}.

Lemma add_and_checks (pr : program) : borrow_checks pr add_and.
Proof.
  borrow_check.
Qed.

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/scalars.rs#L39-L41

     fn u32_use_rotate_right(x: u32) -> u32 {
         x.rotate_right(2)
     }

   Variables, Rust -> LLBC: [x] is [InVar]; the result is [RetVar].  The
   argument pair is [(x, 2)], [x] moved. *)
Definition u32_use_rotate_right : fndecl := {|
  name := "u32_use_rotate_right";
  arg := tbool; local := TUnit; ret := tbool;
  body := block [
    (* x.rotate_right(2) *)
    SCall $( retv ) "u32_rotate_right" (OpPair (OpMove $( inv )) op_false);
    SRet]
|}.

Lemma u32_use_rotate_right_checks (pr : program)
  (Hr : In ("u32_rotate_right", u32_rotate_right) pr) :
  borrow_checks pr u32_use_rotate_right.
Proof.
  borrow_check.
Qed.

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/scalars.rs#L55-L57

     fn u32_default() -> u32 {
         Default::default()
     }

   The result is [RetVar]; [Default::default] is [<u32 as Default>::default],
   [Prelude.u32_default]. *)
Definition u32_default_fn : fndecl := {|
  name := "scalars::u32_default";
  arg := TUnit; local := TUnit; ret := tbool;
  body := block [
    (* Default::default() *)
    SCall $( retv ) "u32_default" OpUnit;
    SRet]
|}.

Lemma u32_default_fn_checks (pr : program)
  (Hd : In ("u32_default", u32_default) pr) :
  borrow_checks pr u32_default_fn.
Proof.
  borrow_check.
Qed.

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/switch_test.rs#L4-L10

     fn match_u32(x: u32) -> u32 {
         match x {
             0 => 0,
             1 => 1,
             _ => 2,
         }
     }

   Variables, Rust -> LLBC: [x] is [InVar]; the result is [RetVar].  The
   three-way switch on [x] is two nested two-way matches on [x]: the outer
   match's [Left] branch is the arm [0], its [Right] branch a second match
   on [x], whose [Left] branch is the arm [1] and [Right] branch the arm
   [_].  [2] is [false]. *)
Definition match_u32 : fndecl := {|
  name := "match_u32";
  arg := tbool; local := TUnit; ret := tbool;
  body := block [
    (* match x { *)
    SMatch $( inv )
      (* 0 => 0, *)
      ($( retv ) ::= RvOp op_false)
      (SMatch $( inv )
         (* 1 => 1, *)
         ($( retv ) ::= RvOp op_true)
         (* _ => 2, *)
         ($( retv ) ::= RvOp op_false));
    SRet]
|}.

Lemma match_u32_checks (pr : program) : borrow_checks pr match_u32.
Proof.
  borrow_check.
Qed.

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/builtin.rs#L6-L8

     fn clone_bool(x: bool) -> bool {
         x.clone()
     }

   Variables, Rust -> LLBC: [x] is [InVar]; the temporary [&x], the
   receiver of [clone(&self)], is [LocVar]; the result is [RetVar]. *)
Definition clone_bool : fndecl := {|
  name := "clone_bool";
  arg := tbool; local := TRef TShr tbool; ret := tbool;
  body := block [
    (* x.clone() *)
    $( locv ) ::= RvRefShr $( inv );
    SCall $( retv ) "bool_clone" (OpMove $( locv ));
    SRet]
|}.

Lemma clone_bool_checks (pr : program)
  (Hc : In ("bool_clone", bool_clone) pr) :
  borrow_checks pr clone_bool.
Proof.
  borrow_check.
Qed.
