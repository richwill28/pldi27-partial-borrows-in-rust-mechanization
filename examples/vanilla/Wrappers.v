(*! Aeneas tests/src/adt-borrows.rs, commit 88e5db37: the methods of
    SharedWrapper, SharedWrapper1, MutWrapper and MutWrapper1, and their
    callers use_shared_wrapper1, use_mut_wrapper_id, use_mut_wrapper1 and
    use_mut_wrapper1_id.

    https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/adt-borrows.rs#L7

    struct SharedWrapper<'a, T>(&'a T);

    https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/adt-borrows.rs#L26-L28

    struct SharedWrapper1<'a, T> {
        x: &'a T,
    }

    https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/adt-borrows.rs#L71

    struct MutWrapper<'a, T>(&'a mut T);

    https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/adt-borrows.rs#L99-L101

    struct MutWrapper1<'a, T> {
        x: &'a mut T,
    }

    The generic [T] is instantiated at [i32] everywhere.

    Types, Rust -> LLBC:
    - [i32] -> [tbool]: [0] is [false], [1] is [true];
    - [bool] -> [tbool = TSum TUnit TUnit]: [false] is [Left], [true] is
      [Right];
    - [&'a i32] -> [tshr_b = TRef TShr tbool];
    - [&'a mut i32] -> [tref_b = TRef TMut tbool];
    - [SharedWrapper<'a, i32>], [SharedWrapper1<'a, i32>] -> [tshr_b], the
      one field ([.0], [x]) itself;
    - [MutWrapper<'a, i32>], [MutWrapper1<'a, i32>] -> [tref_b], the one
      field ([.0], [x]) itself.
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

Definition tshr_b : ty := TRef TShr tbool.

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/adt-borrows.rs#L10-L12

     fn create(x: &'a T) -> Self {
         SharedWrapper(x)
     }

   Variables, Rust -> LLBC: [x] is [InVar]; the result is [RetVar]. *)
Definition shared_wrapper_create : fndecl := {|
  name := "SharedWrapper::create";
  arg := tshr_b; local := TUnit; ret := tshr_b;
  body := block [
    (* SharedWrapper(x) *)
    $( retv ) ::= RvOp (OpMove $( inv ));
    SRet]
|}.

Lemma shared_wrapper_create_checks (pr : program) :
  borrow_checks pr shared_wrapper_create.
Proof.
  borrow_check.
Qed.

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/adt-borrows.rs#L14-L16

     fn unwrap(self: Self) -> &'a T {
         self.0
     }

   Variables, Rust -> LLBC: [self] is [InVar], [self.0] is [InVar] itself;
   the result is [RetVar]. *)
Definition shared_wrapper_unwrap : fndecl := {|
  name := "SharedWrapper::unwrap";
  arg := tshr_b; local := TUnit; ret := tshr_b;
  body := block [
    (* self.0 *)
    $( retv ) ::= RvOp (OpMove $( inv ));
    SRet]
|}.

Lemma shared_wrapper_unwrap_checks (pr : program) :
  borrow_checks pr shared_wrapper_unwrap.
Proof.
  borrow_check.
Qed.

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/adt-borrows.rs#L31-L33

     fn create(x: &'a T) -> Self {
         SharedWrapper1 { x }
     }

   Variables, Rust -> LLBC: [x] is [InVar]; the result is [RetVar]. *)
Definition shared_wrapper1_create : fndecl := {|
  name := "SharedWrapper1::create";
  arg := tshr_b; local := TUnit; ret := tshr_b;
  body := block [
    (* SharedWrapper1 { x } *)
    $( retv ) ::= RvOp (OpMove $( inv ));
    SRet]
|}.

Lemma shared_wrapper1_create_checks (pr : program) :
  borrow_checks pr shared_wrapper1_create.
Proof.
  borrow_check.
Qed.

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/adt-borrows.rs#L35-L37

     fn unwrap(self: Self) -> &'a T {
         self.x
     }

   Variables, Rust -> LLBC: [self] is [InVar], [self.x] is [InVar] itself;
   the result is [RetVar]. *)
Definition shared_wrapper1_unwrap : fndecl := {|
  name := "SharedWrapper1::unwrap";
  arg := tshr_b; local := TUnit; ret := tshr_b;
  body := block [
    (* self.x *)
    $( retv ) ::= RvOp (OpMove $( inv ));
    SRet]
|}.

Lemma shared_wrapper1_unwrap_checks (pr : program) :
  borrow_checks pr shared_wrapper1_unwrap.
Proof.
  borrow_check.
Qed.

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/adt-borrows.rs#L40-L45

     fn use_shared_wrapper1() {
         let x: i32 = 0;
         let w = SharedWrapper1::create(&x);
         let p = w.unwrap();
         assert!(x == *p);
     }

   Variables, Rust -> LLBC: [x] is projection 0 of [LocVar]; the temporary
   [&x] passed to [create] is [locv.1.0]; [w] is [locv.1.1.0]; [p] is
   [locv.1.1.1.0]; the [bool] [x == *p] is [locv.1.1.1.1]; the unit result
   is [RetVar].  [x == *p] is a read of [x], then of [ *p], then a write of
   [true]; [assert!] is a read of that [bool]. *)
Definition use_shared_wrapper1 : fndecl := {|
  name := "use_shared_wrapper1";
  arg := TUnit;
  local := TPair tbool (TPair tshr_b (TPair tshr_b (TPair tshr_b tbool)));
  ret := TUnit;
  body := block [
    (* let x: i32 = 0; *)
    $( locv . 0 ) ::= RvOp op_false;
    (* let w = SharedWrapper1::create(&x); *)
    $( locv . 1 . 0 ) ::= RvRefShr $( locv . 0 );
    SCall $( locv . 1 . 1 . 0 ) "SharedWrapper1::create" (OpMove $( locv . 1 . 0 ));
    (* let p = w.unwrap(); *)
    SCall $( locv . 1 . 1 . 1 . 0 ) "SharedWrapper1::unwrap" (OpMove $( locv . 1 . 1 . 0 ));
    (* assert!(x == *p); *)
    read $( locv . 0 );
    read $( *[locv . 1 . 1 . 1 . 0] );
    $( locv . 1 . 1 . 1 . 1 ) ::= RvOp op_true;
    read $( locv . 1 . 1 . 1 . 1 );
    (* the unit result *)
    $( retv ) ::= RvOp OpUnit;
    SRet]
|}.

Lemma use_shared_wrapper1_checks (pr : program)
    (Hc : In ("SharedWrapper1::create", shared_wrapper1_create) pr)
    (Hu : In ("SharedWrapper1::unwrap", shared_wrapper1_unwrap) pr) :
  borrow_checks pr use_shared_wrapper1.
Proof.
  borrow_check.
Qed.

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/adt-borrows.rs#L74-L76

     fn create(x: &'a mut T) -> Self {
         MutWrapper(x)
     }

   Variables, Rust -> LLBC: [x] is [InVar]; the result is [RetVar]. *)
Definition mut_wrapper_create : fndecl := {|
  name := "MutWrapper::create";
  arg := tref_b; local := TUnit; ret := tref_b;
  body := block [
    (* MutWrapper(x) *)
    $( retv ) ::= RvOp (OpMove $( inv ));
    SRet]
|}.

Lemma mut_wrapper_create_checks (pr : program) :
  borrow_checks pr mut_wrapper_create.
Proof.
  borrow_check.
Qed.

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/adt-borrows.rs#L78-L80

     fn unwrap(self: Self) -> &'a mut T {
         self.0
     }

   Variables, Rust -> LLBC: [self] is [InVar], [self.0] is [InVar] itself;
   the result is [RetVar]. *)
Definition mut_wrapper_unwrap : fndecl := {|
  name := "MutWrapper::unwrap";
  arg := tref_b; local := TUnit; ret := tref_b;
  body := block [
    (* self.0 *)
    $( retv ) ::= RvOp (OpMove $( inv ));
    SRet]
|}.

Lemma mut_wrapper_unwrap_checks (pr : program) :
  borrow_checks pr mut_wrapper_unwrap.
Proof.
  borrow_check.
Qed.

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/adt-borrows.rs#L82-L84

     fn id(self) -> Self {
         self
     }

   Variables, Rust -> LLBC: [self] is [InVar]; the result is [RetVar]. *)
Definition mut_wrapper_id : fndecl := {|
  name := "MutWrapper::id";
  arg := tref_b; local := TUnit; ret := tref_b;
  body := block [
    (* self *)
    $( retv ) ::= RvOp (OpMove $( inv ));
    SRet]
|}.

Lemma mut_wrapper_id_checks (pr : program) :
  borrow_checks pr mut_wrapper_id.
Proof.
  borrow_check.
Qed.

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/adt-borrows.rs#L95-L97

     fn use_mut_wrapper_id<'a, T>(x: MutWrapper<'a, T>) -> MutWrapper<'a, T> {
         x.id()
     }

   Variables, Rust -> LLBC: [x] is [InVar]; the result is [RetVar].  [id]
   takes [self] by value, so the call moves [x]. *)
Definition use_mut_wrapper_id : fndecl := {|
  name := "use_mut_wrapper_id";
  arg := tref_b; local := TUnit; ret := tref_b;
  body := block [
    (* x.id() *)
    SCall $( retv ) "MutWrapper::id" (OpMove $( inv ));
    SRet]
|}.

Lemma use_mut_wrapper_id_checks (pr : program)
    (Hid : In ("MutWrapper::id", mut_wrapper_id) pr) :
  borrow_checks pr use_mut_wrapper_id.
Proof.
  borrow_check.
Qed.

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/adt-borrows.rs#L104-L106

     fn create(x: &'a mut T) -> Self {
         MutWrapper1 { x }
     }

   Variables, Rust -> LLBC: [x] is [InVar]; the result is [RetVar]. *)
Definition mut_wrapper1_create : fndecl := {|
  name := "MutWrapper1::create";
  arg := tref_b; local := TUnit; ret := tref_b;
  body := block [
    (* MutWrapper1 { x } *)
    $( retv ) ::= RvOp (OpMove $( inv ));
    SRet]
|}.

Lemma mut_wrapper1_create_checks (pr : program) :
  borrow_checks pr mut_wrapper1_create.
Proof.
  borrow_check.
Qed.

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/adt-borrows.rs#L108-L110

     fn unwrap(self: Self) -> &'a mut T {
         self.x
     }

   Variables, Rust -> LLBC: [self] is [InVar], [self.x] is [InVar] itself;
   the result is [RetVar]. *)
Definition mut_wrapper1_unwrap : fndecl := {|
  name := "MutWrapper1::unwrap";
  arg := tref_b; local := TUnit; ret := tref_b;
  body := block [
    (* self.x *)
    $( retv ) ::= RvOp (OpMove $( inv ));
    SRet]
|}.

Lemma mut_wrapper1_unwrap_checks (pr : program) :
  borrow_checks pr mut_wrapper1_unwrap.
Proof.
  borrow_check.
Qed.

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/adt-borrows.rs#L112-L114

     fn id(self) -> Self {
         self
     }

   Variables, Rust -> LLBC: [self] is [InVar]; the result is [RetVar]. *)
Definition mut_wrapper1_id : fndecl := {|
  name := "MutWrapper1::id";
  arg := tref_b; local := TUnit; ret := tref_b;
  body := block [
    (* self *)
    $( retv ) ::= RvOp (OpMove $( inv ));
    SRet]
|}.

Lemma mut_wrapper1_id_checks (pr : program) :
  borrow_checks pr mut_wrapper1_id.
Proof.
  borrow_check.
Qed.

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/adt-borrows.rs#L117-L123

     fn use_mut_wrapper1() {
         let mut x: i32 = 0;
         let w = MutWrapper1::create(&mut x);
         let p = w.unwrap();
         *p += 1;
         assert!(x == 1);
     }

   Variables, Rust -> LLBC: [x] is projection 0 of [LocVar]; the temporary
   [&mut x] passed to [create] is [locv.1.0]; [w] is [locv.1.1.0]; [p] is
   [locv.1.1.1.0]; the constant [1] of [ *p += 1] is [locv.1.1.1.1.0]; the
   [bool] [x == 1] is [locv.1.1.1.1.1]; the unit result is [RetVar].
   [ *p += 1] is [checked_add] on [ *p] and the constant.  [x == 1] is a
   read of [x], then a write of [true]; [assert!] is a read of that
   [bool]. *)
Definition use_mut_wrapper1 : fndecl := {|
  name := "use_mut_wrapper1";
  arg := TUnit;
  local := TPair tbool (TPair tref_b (TPair tref_b (TPair tref_b (TPair tbool tbool))));
  ret := TUnit;
  body := block [
    (* let mut x: i32 = 0; *)
    $( locv . 0 ) ::= RvOp op_false;
    (* let w = MutWrapper1::create(&mut x); *)
    $( locv . 1 . 0 ) ::= RvRefMut $( locv . 0 );
    SCall $( locv . 1 . 1 . 0 ) "MutWrapper1::create" (OpMove $( locv . 1 . 0 ));
    (* let p = w.unwrap(); *)
    SCall $( locv . 1 . 1 . 1 . 0 ) "MutWrapper1::unwrap" (OpMove $( locv . 1 . 1 . 0 ));
    (* *p += 1; *)
    $( locv . 1 . 1 . 1 . 1 . 0 ) ::= RvOp op_true;
    checked_add $( *[locv . 1 . 1 . 1 . 0] ) $( *[locv . 1 . 1 . 1 . 0] )
                $( locv . 1 . 1 . 1 . 1 . 0 );
    (* assert!(x == 1); *)
    read $( locv . 0 );
    $( locv . 1 . 1 . 1 . 1 . 1 ) ::= RvOp op_true;
    read $( locv . 1 . 1 . 1 . 1 . 1 );
    (* the unit result *)
    $( retv ) ::= RvOp OpUnit;
    SRet]
|}.

Lemma use_mut_wrapper1_checks (pr : program)
    (Hc : In ("MutWrapper1::create", mut_wrapper1_create) pr)
    (Hu : In ("MutWrapper1::unwrap", mut_wrapper1_unwrap) pr) :
  borrow_checks pr use_mut_wrapper1.
Proof.
  borrow_check.
Qed.

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/adt-borrows.rs#L125-L127

     fn use_mut_wrapper1_id<'a, T>(x: MutWrapper1<'a, T>) -> MutWrapper1<'a, T> {
         x.id()
     }

   Variables, Rust -> LLBC: [x] is [InVar]; the result is [RetVar].  [id]
   takes [self] by value, so the call moves [x]. *)
Definition use_mut_wrapper1_id : fndecl := {|
  name := "use_mut_wrapper1_id";
  arg := tref_b; local := TUnit; ret := tref_b;
  body := block [
    (* x.id() *)
    SCall $( retv ) "MutWrapper1::id" (OpMove $( inv ));
    SRet]
|}.

Lemma use_mut_wrapper1_id_checks (pr : program)
    (Hid : In ("MutWrapper1::id", mut_wrapper1_id) pr) :
  borrow_checks pr use_mut_wrapper1_id.
Proof.
  borrow_check.
Qed.
