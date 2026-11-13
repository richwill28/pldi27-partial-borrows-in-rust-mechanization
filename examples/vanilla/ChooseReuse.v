(*! Not an Aeneas function: Aeneas tests/src/no_nested_borrows.rs, commit
    88e5db37, choose_test, with [y] the argument, followed by a write to [x]
    and a second borrow of [x] through [id_mut].  The callees are choose
    ([Prelude.choose]) and id_mut ([Prelude.id_mut], nested_borrows.rs's
    [id]).

    https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/no_nested_borrows.rs#L191-L197

    pub fn choose<'a, T>(b: bool, x: &'a mut T, y: &'a mut T) -> &'a mut T {
        if b {
            x
        } else {
            y
        }
    }

    https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/nested_borrows.rs#L113-L115

    fn id<'a, T>(x: &'a mut T) -> &'a mut T {
        x
    }

    Types, Rust -> LLBC:
    - [i32] -> [tbool]: [false] is [0], [true] is [1]; a value written by
      [+= 1] is [true];
    - [&mut i32] -> [tref_b = TRef TMut tbool];
    - [choose]'s three arguments are one pair [(b, (x, y))], [T] is [i32].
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

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/no_nested_borrows.rs#L199-L208, adapted:

     pub fn choose_test() {
         let mut x = 0;
         let mut y = 0;
         let z = choose(true, &mut x, &mut y);
         *z += 1;
         assert!( *z == 1);
         // drop(z)
         assert!(x == 1);
         assert!(y == 0);
     }

   Encoded: [fn choose_reuse(y : &mut i32) -> i32]; line 201 dropped;
   [choose(false, &mut x, y)] in place of line 202; after line 203,
   [assert!(x == 0); x = 1; let w = id_mut(&mut x); *w = 0; assert!(x == 0)]
   in place of lines 204-207; [x] returned.

   Variables, Rust -> LLBC: [y] is [InVar]; [x] is [RetVar]; the
   temporary [&mut x], then [z], then the second [&mut x], then [w] are
   [LocVar].  [ *z += 1] is a read of [ *z], then a write of [true]. *)
Definition choose_reuse : fndecl := {|
  name := "choose_reuse";
  arg := tref_b; local := tref_b; ret := tbool;
  body := block [
    (* let mut x = 0; *)
    $( retv ) ::= RvOp op_false;
    (* let z = choose(false, &mut x, y); *)
    $( locv ) ::= RvRefMut $( retv );
    SCall $( locv ) "choose" (OpPair op_false (OpPair (OpMove $( locv )) (OpMove $( inv ))));
    (* *z += 1; *)
    read $( *locv );
    $( *locv ) ::= RvOp op_true;
    (* assert!(x == 0); *)
    read $( retv );
    (* x = 1; *)
    $( retv ) ::= RvOp op_true;
    (* let w = id_mut(&mut x); *)
    $( locv ) ::= RvRefMut $( retv );
    SCall $( locv ) "id_mut" (OpMove $( locv ));
    (* *w = 0; *)
    $( *locv ) ::= RvOp op_false;
    (* assert!(x == 0); *)
    read $( retv );
    SRet]
|}.

Lemma choose_reuse_checks (pr : program)
  (Hchoose : In ("choose", choose) pr)(Hid : In ("id_mut", id_mut) pr) :
  borrow_checks pr choose_reuse.
Proof.
  borrow_check.
Qed.
