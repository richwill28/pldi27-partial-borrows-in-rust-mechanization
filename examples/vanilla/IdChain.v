(*! Aeneas tests/src/adt-borrows.rs, commit 88e5db37: use_mut_wrapper; and
    tests/src/nested_borrows.rs, test_borrows1, which is the same body
    without the write of line 91.

    https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/adt-borrows.rs#L71

    struct MutWrapper<'a, T>(&'a mut T);

    https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/adt-borrows.rs#L74-L80

        fn create(x: &'a mut T) -> Self {
            MutWrapper(x)
        }

        fn unwrap(self: Self) -> &'a mut T {
            self.0
        }

    https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/nested_borrows.rs#L113-L115

    fn id<'a, T>(x: &'a mut T) -> &'a mut T {
        x
    }

    Types, Rust -> LLBC:
    - [i32] -> [tbool]: [false] is [0], [true] is [1];
    - [&mut i32] -> [tref_b = TRef TMut tbool];
    - [MutWrapper<'a, i32>] -> [tref_b], its field [.0] itself; so
      [MutWrapper::create], [MutWrapper::unwrap] and [id] are each
      [Prelude.id_mut].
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

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/adt-borrows.rs#L87-L93

     fn use_mut_wrapper() {
         let mut x: i32 = 0;
         let w = MutWrapper::create(&mut x);
         let p = w.unwrap();
         *p += 1;
         assert!(x == 1);
     }

   https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/nested_borrows.rs#L118-L126

     pub fn test_borrows1() {
         let mut x = 3;
         let y = id(&mut x);
         let z = id(y);
         // We do not write a statement which would expand `z` on purpose:
         // we want to test that the handling of non-expanded symbolic values
         // is correct
         assert!(x == 3);
     }

   Variables, Rust -> LLBC: [x] is [RetVar], and the function returns it
   (Rust returns [()]); the temporary [&mut x], then [w] (or [y]), then [p]
   (or [z]) are [LocVar].  [ *p += 1] is a read of [ *p], then a write of
   [true]. *)
Definition use_mut_wrapper : fndecl := {|
  name := "use_mut_wrapper";
  arg := TUnit; local := tref_b; ret := tbool;
  body := block [
    (* let mut x: i32 = 0; *)
    $( retv ) ::= RvOp op_false;
    (* let w = MutWrapper::create(&mut x); *)
    $( locv ) ::= RvRefMut $( retv );
    SCall $( locv ) "id_mut" (OpMove $( locv ));
    (* let p = w.unwrap(); *)
    SCall $( locv ) "id_mut" (OpMove $( locv ));
    (* *p += 1; *)
    read $( *locv );
    $( *locv ) ::= RvOp op_true;
    (* assert!(x == 1); *)
    read $( retv );
    SRet]
|}.

Lemma use_mut_wrapper_checks (pr : program)(Hid : In ("id_mut", id_mut) pr) :
  borrow_checks pr use_mut_wrapper.
Proof.
  borrow_check.
Qed.
