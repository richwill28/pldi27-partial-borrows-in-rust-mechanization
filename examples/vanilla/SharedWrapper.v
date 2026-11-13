(*! Aeneas tests/src/adt-borrows.rs, commit 88e5db37: use_shared_wrapper,
    with a borrow of a component through the result added; statements that
    are not in the source, or differ from it, are marked [added] or
    [changed] in the body.

    https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/adt-borrows.rs#L7-L17

    struct SharedWrapper<'a, T>(&'a T);

    impl<'a, T> SharedWrapper<'a, T> {
        fn create(x: &'a T) -> Self {
            SharedWrapper(x)
        }

        fn unwrap(self: Self) -> &'a T {
            self.0
        }
    }

    Types, Rust -> LLBC:
    - [i32] -> [tpair_b = TPair tbool tbool];
    - [SharedWrapper<'a, i32>] -> [TRef TShr tpair_b], its field [0] itself;
    - [&'a i32] -> [TRef TShr tpair_b];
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

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/adt-borrows.rs#L19-L24

     fn use_shared_wrapper() {
         let x: i32 = 0;
         let w = SharedWrapper::create(&x);
         let p = w.unwrap();
         assert!(x == *p);
     }

   with [SharedWrapper::create] then [unwrap] as one call to the Prelude
   identity [id_shr_pair].

   Variables, Rust -> LLBC: [x] is [RetVar]; [w] and [p] are projection 0
   of [LocVar]; the added [q] is projection 1 of [LocVar].  [0] is
   [(true, false)]. *)
Definition use_shared_wrapper : fndecl := {|
  name := "use_shared_wrapper";
  arg := TUnit; local := TPair (TRef TShr tpair_b) (TRef TShr tbool); ret := tpair_b;
  body := block [
    (* let x: i32 = 0; *)
    $( retv ) ::= RvOp (OpPair op_true op_false);
    (* let w = SharedWrapper::create(&x); let p = w.unwrap(); *)
    $( locv . 0 ) ::= RvRefShr $( retv );
    SCall $( locv . 0 ) "id_shr_pair" (OpMove $( locv . 0 ));
    (* added: let q = &( *p).0; *)
    $( locv . 1 ) ::= RvRefShr $( [*[locv . 0]] . 0 );
    (* changed: assert!(x == *p); is a read of *q, then of x.0 *)
    read $( *[locv . 1] );
    read $( retv . 0 );
    SRet]
|}.

Lemma use_shared_wrapper_checks (pr : program)(Hid : In ("id_shr_pair", id_shr_pair) pr) :
  borrow_checks pr use_shared_wrapper.
Proof.
  borrow_check.
Qed.
