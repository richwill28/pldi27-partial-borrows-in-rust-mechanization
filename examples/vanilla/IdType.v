(*! Aeneas tests/src/no_nested_borrows.rs, commit 88e5db37: use_id_type,
    create_id_type and test2.

    https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/no_nested_borrows.rs#L7-L10

    pub struct Pair<T1, T2> {
        pub x: T1,
        pub y: T2,
    }

    https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/no_nested_borrows.rs#L23-L38

    pub enum One<T1> {
        One(T1),
    }

    /// Truely degenerate case
    /// Instantiations of this are encoded as constant values by rust.
    pub enum EmptyEnum {
        Empty,
    }

    /// Enumeration (several variants with no parameters)
    pub enum Enum {
        Variant1,
        Variant2,
    }

    https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/no_nested_borrows.rs#L44-L47

    pub enum Sum<T1, T2> {
        Left(T1),
        Right(T2),
    }

    https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/no_nested_borrows.rs#L499

    pub struct IdType<T>(T);

    Types, Rust -> LLBC:
    - [T] -> [tbool];
    - [IdType<T>] -> [tbool], its field [0] itself;
    - [u32], [u64] -> [tbool];
    - [Pair<u32, u32>] -> [tpair_b = TPair tbool tbool]: field [x] is
      projection 0, field [y] is projection 1;
    - [Sum<u32, bool>] -> [TSum tbool tbool]: [Left] is [Left], [Right] is
      [Right];
    - [One<u64>] -> [tbool], the payload of its one variant;
    - [EmptyEnum] -> [TUnit];
    - [Enum] -> [tbool]: [Variant1] is [Left], [Variant2] is [Right];
    - [bool] -> [tbool = TSum TUnit TUnit]: [false] is [Left], [true] is
      [Right].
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

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/no_nested_borrows.rs#L501-L503

     pub fn use_id_type<T>(x: IdType<T>) -> T {
         x.0
     }

   Variables, Rust -> LLBC: [x], and its field [0], is [InVar]; the result
   is [RetVar]. *)
Definition use_id_type : fndecl := {|
  name := "use_id_type";
  arg := tbool; local := TUnit; ret := tbool;
  body := block [
    (* x.0 *)
    $( retv ) ::= RvOp (OpMove $( inv ));
    SRet]
|}.

Lemma use_id_type_checks (pr : program) : borrow_checks pr use_id_type.
Proof.
  borrow_check.
Qed.

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/no_nested_borrows.rs#L505-L507

     pub fn create_id_type<T>(x: T) -> IdType<T> {
         IdType(x)
     }

   Variables, Rust -> LLBC: [x] is [InVar]; the result is [RetVar]. *)
Definition create_id_type : fndecl := {|
  name := "create_id_type";
  arg := tbool; local := TUnit; ret := tbool;
  body := block [
    (* IdType(x) *)
    $( retv ) ::= RvOp (OpMove $( inv ));
    SRet]
|}.

Lemma create_id_type_checks (pr : program) : borrow_checks pr create_id_type.
Proof.
  borrow_check.
Qed.

Definition tsum_b : ty := TSum tbool tbool.

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/no_nested_borrows.rs#L62-L73

     #[allow(unused_variables)]
     pub fn test2() {
         let x: u32 = 23;
         let y: u32 = 44;
         let z = x + y;
         let p: Pair<u32, u32> = Pair { x, y: z };
         let s: Sum<u32, bool> = Sum::Right(true);
         let o: One<u64> = One::One(3);
         let e0 = EmptyEnum::Empty;
         let e1 = e0;
         let enum0 = Enum::Variant1;
     }

   Variables, Rust -> LLBC: [x] is projection 0 of [LocVar], [y]
   projection 0 of projection 1, [z] projection 0 of projection 1 of
   projection 1, [p] projection 0 of projection 1 of projection 1 of
   projection 1, [s] projection 0 of projection 1 of projection 1 of
   projection 1 of projection 1, [o] projection 0 of projection 1 of
   projection 1 of projection 1 of projection 1 of projection 1, [e0]
   projection 0 of projection 1 of projection 1 of projection 1 of
   projection 1 of projection 1 of projection 1, [e1] projection 0 of
   projection 1 of projection 1 of projection 1 of projection 1 of
   projection 1 of projection 1 of projection 1, [enum0] projection 1 of
   projection 1 of projection 1 of projection 1 of projection 1 of
   projection 1 of projection 1 of projection 1 of [LocVar]; the result
   [()] is [RetVar].  [23] and [3] are [true], [44] is [false]; [x + y]
   reads [x] and [y], then writes [true].  The copies of [x] and [z] into
   [p] are moves. *)
Definition test2 : fndecl := {|
  name := "test2";
  arg := TUnit;
  local := TPair tbool (TPair tbool (TPair tbool (TPair tpair_b (TPair tsum_b
             (TPair tbool (TPair TUnit (TPair TUnit tbool)))))));
  ret := TUnit;
  body := block [
    (* let x: u32 = 23; *)
    $( locv . 0 ) ::= RvOp op_true;
    (* let y: u32 = 44; *)
    $( locv . 1 . 0 ) ::= RvOp op_false;
    (* let z = x + y; *)
    read $( locv . 0 );
    read $( locv . 1 . 0 );
    $( locv . 1 . 1 . 0 ) ::= RvOp op_true;
    (* let p: Pair<u32, u32> = Pair { x, y: z }; *)
    $( locv . 1 . 1 . 1 . 0 ) ::=
      RvOp (OpPair (OpMove $( locv . 0 )) (OpMove $( locv . 1 . 1 . 0 )));
    (* let s: Sum<u32, bool> = Sum::Right(true); *)
    $( locv . 1 . 1 . 1 . 1 . 0 ) ::= RvOp (OpRight tbool op_true);
    (* let o: One<u64> = One::One(3); *)
    $( locv . 1 . 1 . 1 . 1 . 1 . 0 ) ::= RvOp op_true;
    (* let e0 = EmptyEnum::Empty; *)
    $( locv . 1 . 1 . 1 . 1 . 1 . 1 . 0 ) ::= RvOp OpUnit;
    (* let e1 = e0; *)
    $( locv . 1 . 1 . 1 . 1 . 1 . 1 . 1 . 0 ) ::=
      RvOp (OpMove $( locv . 1 . 1 . 1 . 1 . 1 . 1 . 0 ));
    (* let enum0 = Enum::Variant1; *)
    $( locv . 1 . 1 . 1 . 1 . 1 . 1 . 1 . 1 ) ::= RvOp op_false;
    $( retv ) ::= RvOp OpUnit;
    SRet]
|}.

Lemma test2_checks (pr : program) : borrow_checks pr test2.
Proof.
  borrow_check.
Qed.
