(*! Aeneas tests/src/no_nested_borrows.rs, id_mut_pair1 and id_mut_pair2,
    and tests/src/adt-borrows.rs, use_mut_wrapper2, commit 88e5db37.

    https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/adt-borrows.rs#L129-L141

    struct MutWrapper2<'a, 'b, T> {
        x: &'a mut T,
        y: &'b mut T,
    }

    impl<'a, 'b, T> MutWrapper2<'a, 'b, T> {
        fn create(x: &'a mut T, y: &'b mut T) -> Self {
            MutWrapper2 { x, y }
        }

        fn unwrap(self: Self) -> (&'a mut T, &'b mut T) {
            (self.x, self.y)
        }
        ...
    }

    Types, Rust -> LLBC:
    - [T1], [T2], [T], [i32] -> [tbool];
    - [&'a mut T] -> [tref_b = TRef TMut tbool];
    - [(&'a mut T1, &'a mut T2)] -> [tpair_ref_b = TPair tref_b tref_b];
    - [MutWrapper2<'a, 'b, i32>] -> [tpair_ref_b]: field [x] is projection 0,
      field [y] is projection 1; the lifetimes ['a] and ['b] are one region;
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

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/no_nested_borrows.rs#L336-L342

     pub fn id_mut_pair1<'a, T1, T2>(x: &'a mut T1, y: &'a mut T2) -> (&'a mut T1, &'a mut T2) {
         (x, y)
     }

     pub fn id_mut_pair2<'a, T1, T2>(p: (&'a mut T1, &'a mut T2)) -> (&'a mut T1, &'a mut T2) {
         p
     }

   Both are the Prelude's [id_mut_pair]: [id_mut_pair1]'s two arguments are
   one pair.  Variables, Rust -> LLBC: [p], or [(x, y)], is [InVar]; the
   result is [RetVar]. *)
Lemma id_mut_pair_checks (pr : program) : borrow_checks pr id_mut_pair.
Proof.
  borrow_check_ret (VPair (VMutBor 2 (VSymbolic tbool)) (VMutBor 3 (VSymbolic tbool)))
                   [VMutLoan 2 tbool; VMutLoan 3 tbool].
Qed.

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/adt-borrows.rs#L148-L157

     fn use_mut_wrapper2() {
         let mut x: i32 = 0;
         let mut y: i32 = 10;
         let w = MutWrapper2::create(&mut x, &mut y);
         let (px, py) = w.unwrap();
         *px += 1;
         *py += 1;
         assert!(x == 1);
         assert!(y == 11);
     }

   with [MutWrapper2::create] then [unwrap] as one call to the Prelude
   identity [id_mut_pair].

   Variables, Rust -> LLBC: [x] is projection 0 of [RetVar], [y] is
   projection 1 of [RetVar], and the function returns them; [w] is
   [LocVar]; [px] is projection 0 of [LocVar], [py] is projection 1 of
   [LocVar].  [0] and [10] are [false]; [+= 1] is a read, then a write of
   [true]; each [assert!] is a read of the variable it tests. *)
Definition use_mut_wrapper2 : fndecl := {|
  name := "use_mut_wrapper2";
  arg := TUnit; local := tpair_ref_b; ret := TPair tbool tbool;
  body := block [
    (* let mut x: i32 = 0; let mut y: i32 = 10; *)
    $( retv ) ::= RvOp (OpPair op_false op_false);
    (* let w = MutWrapper2::create(&mut x, &mut y); let (px, py) = w.unwrap(); *)
    $( locv . 0 ) ::= RvRefMut $( retv . 0 );
    $( locv . 1 ) ::= RvRefMut $( retv . 1 );
    SCall $( locv ) "id_mut_pair" (OpMove $( locv ));
    (* *px += 1; *)
    read $( *[locv . 0] );
    $( *[locv . 0] ) ::= RvOp op_true;
    (* *py += 1; *)
    read $( *[locv . 1] );
    $( *[locv . 1] ) ::= RvOp op_true;
    (* assert!(x == 1); *)
    read $( retv . 0 );
    (* assert!(y == 11); *)
    read $( retv . 1 );
    SRet]
|}.

Lemma use_mut_wrapper2_checks (pr : program)(Hid : In ("id_mut_pair", id_mut_pair) pr) :
  borrow_checks pr use_mut_wrapper2.
Proof.
  borrow_check.
Qed.
