(*! Aeneas tests/src/adt-borrows.rs, commit 88e5db37: use_shared_wrapper2;
    statements that differ from the source are marked [changed] in the body.

    https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/adt-borrows.rs#L47-L60

    struct SharedWrapper2<'a, 'b, T> {
        x: &'a T,
        y: &'b T,
    }

    impl<'a, 'b, T> SharedWrapper2<'a, 'b, T> {
        fn create(x: &'a T, y: &'b T) -> Self {
            SharedWrapper2 { x, y }
        }

        fn unwrap(self: Self) -> (&'a T, &'b T) {
            (self.x, self.y)
        }
    }

    Types, Rust -> LLBC:
    - [i32] -> [tbool]: [0] is [false], [1] is [true];
    - [&'a i32] -> [tshr_b = TRef TShr tbool];
    - [SharedWrapper2<'a, 'b, i32>] and [(&'a i32, &'b i32)] ->
      [tpair_shr_b = TPair tshr_b tshr_b]: field [x] is projection 0, field
      [y] is projection 1; the lifetimes ['a] and ['b] are one region;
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

Definition tshr_b : ty := TRef TShr tbool.
Definition tpair_shr_b : ty := TPair tshr_b tshr_b.

(* [SharedWrapper2::create] then [SharedWrapper2::unwrap], one identity on
   the pair of shared borrows:

     fn id_shr_pair2(p: (&'a i32, &'a i32)) -> (&'a i32, &'a i32) { p } *)
Definition id_shr_pair2 : fndecl := {|
  name := "id_shr_pair2";
  arg := tpair_shr_b; local := TUnit; ret := tpair_shr_b;
  body := block [$( retv ) ::= RvOp (OpMove $( inv )); SRet]
|}.

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/adt-borrows.rs#L62-L69

     fn use_shared_wrapper2() {
         let x: i32 = 0;
         let y: i32 = 1;
         let w = SharedWrapper2::create(&x, &y);
         let (px, py) = w.unwrap();
         assert!(x == *px);
         assert!(y == *py);
     }

   with [SharedWrapper2::create] then [unwrap] as one call to
   [id_shr_pair2].

   Variables, Rust -> LLBC: [x] is projection 0 of [RetVar], [y] is
   projection 1 of [RetVar], and the function returns them (Rust returns
   [()]); [w] is [LocVar]; [px] is projection 0 of [LocVar], [py] is
   projection 1 of [LocVar].  Each [assert!(a == *b)] is a read of [a],
   then of [*b]. *)
Definition use_shared_wrapper2 : fndecl := {|
  name := "use_shared_wrapper2";
  arg := TUnit; local := tpair_shr_b; ret := TPair tbool tbool;
  body := block [
    (* let x: i32 = 0; let y: i32 = 1; *)
    $( retv ) ::= RvOp (OpPair op_false op_true);
    (* let w = SharedWrapper2::create(&x, &y); let (px, py) = w.unwrap(); *)
    $( locv . 0 ) ::= RvRefShr $( retv . 0 );
    $( locv . 1 ) ::= RvRefShr $( retv . 1 );
    SCall $( locv ) "id_shr_pair2" (OpMove $( locv ));
    (* changed: assert!(x == *px); is a read of x, then of *px *)
    read $( retv . 0 );
    read $( *[locv . 0] );
    (* changed: assert!(y == *py); is a read of y, then of *py *)
    read $( retv . 1 );
    read $( *[locv . 1] );
    SRet]
|}.

Lemma use_shared_wrapper2_checks (pr : program)(Hid : In ("id_shr_pair2", id_shr_pair2) pr) :
  borrow_checks pr use_shared_wrapper2.
Proof.
  borrow_check.
Qed.
