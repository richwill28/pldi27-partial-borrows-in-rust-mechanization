(*! Aeneas tests/src/paper.rs, commit 88e5db37: call_choose (section 4.3),
    and the callee choose ([Prelude.choose]).

    https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/paper.rs#L18-L24

    pub fn choose<'a, T>(b: bool, x: &'a mut T, y: &'a mut T) -> &'a mut T {
        if b {
            return x;
        } else {
            return y;
        }
    }

    Types, Rust -> LLBC:
    - [u32] -> [tbool]: a value written by [+ 1] is [true];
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

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/paper.rs#L79-L85

     pub fn call_choose(mut p: (u32, u32)) -> u32 {
         let px = &mut p.0;
         let py = &mut p.1;
         let pz = choose(true, px, py);
         *pz = *pz + 1;
         return p.0;
     }

   Variables, Rust -> LLBC: [p] is [InVar]; [px] is projection 0 of
   projection 0 of [LocVar], [py] projection 1 of projection 0, [pz]
   projection 0 of projection 1 of [LocVar], the temporary [&p.0]
   projection 1 of projection 1; the returned [p.0] is [RetVar].
   [ *pz = *pz + 1] is a read of [ *pz], then a write of [true].  The copy
   of [p.0] in [return p.0] is [Prelude.copy_b(&p.0)]. *)
Definition call_choose : fndecl := {|
  name := "call_choose";
  arg := TPair tbool tbool; local := TPair (TPair tref_b tref_b) (TPair tref_b (TRef TShr tbool)); ret := tbool;
  body := block [
    (* let px = &mut p.0; *)
    $( locv . 0 . 0 ) ::= RvRefMut $( inv . 0 );
    (* let py = &mut p.1; *)
    $( locv . 0 . 1 ) ::= RvRefMut $( inv . 1 );
    (* let pz = choose(true, px, py); *)
    SCall $( locv . 1 . 0 ) "choose"
      (OpPair op_true (OpPair (OpMove $( locv . 0 . 0 ))
                              (OpMove $( locv . 0 . 1 ))));
    (* *pz = *pz + 1; *)
    read $( *[locv . 1 . 0] );
    $( *[locv . 1 . 0] ) ::= RvOp op_true;
    (* return p.0; *)
    $( locv . 1 . 1 ) ::= RvRefShr $( inv . 0 );
    SCall $( retv ) "copy_b" (OpMove $( locv . 1 . 1 ));
    SRet]
|}.

Lemma call_choose_checks (pr : program)(Hchoose : In ("choose", choose) pr)
    (Hcopy : In ("copy_b", copy_b) pr) :
  borrow_checks pr call_choose.
Proof.
  borrow_check.
Qed.
