(*! Not an Aeneas function: Aeneas tests/src/paper.rs, commit 88e5db37,
    call_choose, with [p] behind [&mut], two reads of [p] added after the
    write, and [&mut p.0] returned.  The callee is choose
    ([Prelude.choose]).

    https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/paper.rs#L18-L24

    pub fn choose<'a, T>(b: bool, x: &'a mut T, y: &'a mut T) -> &'a mut T {
        if b {
            return x;
        } else {
            return y;
        }
    }

    Types, Rust -> LLBC:
    - [u32] -> [tbool]: [false] is [0]; a value written by [+ 1] is [true];
    - [(u32, u32)] -> [TPair tbool tbool]: [.0] is projection 0, [.1] is
      projection 1;
    - [&mut u32] -> [tref_b = TRef TMut tbool];
    - [choose]'s three arguments are one pair [(b, (x, y))], [T] is [u32].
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

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/paper.rs#L79-L85, adapted:

     pub fn call_choose(mut p: (u32, u32)) -> u32 {
         let px = &mut p.0;
         let py = &mut p.1;
         let pz = choose(true, px, py);
         *pz = *pz + 1;
         return p.0;
     }

   Encoded: [p : &mut (u32, u32)], the result [&mut u32]; after line 83,
   [assert!(p.0 == 1); assert!(p.1 == 0); &mut p.0] in place of line 84.

   Variables, Rust -> LLBC: [p] is [InVar]; [px] is [LocVar]; [py], then
   [pz], then the returned borrow are [RetVar].  [ *pz = *pz + 1] is a read
   of [ *pz], then a write of [true]. *)
Definition call_choose_ref : fndecl := {|
  name := "call_choose_ref";
  arg := TRef TMut (TPair tbool tbool); local := tref_b; ret := tref_b;
  body := block [
    (* let px = &mut p.0; *)
    $( locv ) ::= RvRefMut $( [*inv] . 0 );
    (* let py = &mut p.1; *)
    $( retv ) ::= RvRefMut $( [*inv] . 1 );
    (* let pz = choose(true, px, py); *)
    SCall $( retv ) "choose"
      (OpPair op_true (OpPair (OpMove $( locv )) (OpMove $( retv ))));
    (* *pz = *pz + 1; *)
    read $( *retv );
    $( *retv ) ::= RvOp op_true;
    (* added: assert!(p.0 == 1); *)
    read $( [*inv] . 0 );
    (* added: assert!(p.1 == 0); *)
    read $( [*inv] . 1 );
    (* added: &mut p.0 *)
    $( retv ) ::= RvRefMut $( [*inv] . 0 );
    SRet]
|}.

Lemma call_choose_ref_checks (pr : program)(Hchoose : In ("choose", choose) pr) :
  borrow_checks pr call_choose_ref.
Proof.
  borrow_check.
Qed.
