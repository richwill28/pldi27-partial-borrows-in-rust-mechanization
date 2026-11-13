(*! Aeneas tests/src/betree/src/betree.rs, commit 88e5db37: fresh_node_id
    and upsert_update.

    https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/betree/src/betree.rs#L10-L12

    pub type NodeId = u64;
    pub type Key = u64;
    pub type Value = u64;

    https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/betree/src/betree.rs#L63-L66

    pub enum UpsertFunState {
        Add(u64),
        Sub(u64),
    }

    Types, Rust -> LLBC:
    - [u64], [NodeId], [Value] -> [tbool]: an integer is its lowest bit,
      [0] is [false], [1] and [u64::MAX] are [true];
    - [&mut NodeId] -> [tref_b = TRef TMut tbool];
    - [Option<Value>] -> [TSum TUnit tbool]: [None] is [Left], [Some] is
      [Right];
    - [UpsertFunState] -> [TSum tbool tbool]: [Add] is [Left], [Sub] is
      [Right].
    [+] and [-] are [Prelude]'s [checked_add] and [checked_sub], a constant
    operand computed into a temporary first.  A comparison reads its
    operands, then writes its [bool] by a match on its first operand:
    [margin >= v] and [prev >= v] are [false] when the first operand is [0]
    and [true] when it is [1].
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

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/betree/src/betree.rs#L55-L59

   fn fresh_node_id(counter: &mut NodeId) -> NodeId {
       let id = *counter;
       *counter += 1;
       id
   }

   Variables, Rust -> LLBC: [counter] is [InVar]; the temporary [&*counter]
   is projection 0 of [LocVar], the constant [1] projection 1; [id], and
   the result, is [RetVar].  The copy [let id = *counter] is
   [Prelude.copy_b(&*counter)]. *)
Definition fresh_node_id : fndecl := {|
  name := "fresh_node_id";
  arg := tref_b; local := TPair (TRef TShr tbool) tbool; ret := tbool;
  body := block [
    (* let id = *counter; *)
    $( locv . 0 ) ::= RvRefShr $( *inv );
    SCall $( retv ) "copy_b" (OpMove $( locv . 0 ));
    (* *counter += 1; *)
    $( locv . 1 ) ::= RvOp op_true;
    checked_add $( *inv ) $( *inv ) $( locv . 1 );
    (* id *)
    SRet]
|}.

Lemma fresh_node_id_checks (pr : program)(Hc : In ("copy_b", copy_b) pr) :
  borrow_checks pr fresh_node_id.
Proof.
  borrow_check.
Qed.

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/betree/src/betree.rs#L234-L273

   pub fn upsert_update(prev: Option<Value>, st: UpsertFunState) -> Value {
       // We just compute the sum, until it saturates
       match prev {
           Option::None => {
               match st {
                   UpsertFunState::Add(v) => {
                       // We consider the default value is 0, so we return 0 + v
                       // (or we could fail - it doesn't really matter)
                       v
                   }
                   UpsertFunState::Sub(_) => {
                       // Same logic as for [sub], but this time we saturate at 0
                       0
                   }
               }
           }
           Option::Some(prev) => {
               match st {
                   UpsertFunState::Add(v) => {
                       // Note that Aeneas is a bit conservative about the max_usize
                       let margin = u64::MAX - prev;
                       // Check if we saturate
                       if margin >= v {
                           prev + v
                       } else {
                           u64::MAX
                       }
                   }
                   UpsertFunState::Sub(v) => {
                       // Check if we saturate
                       if prev >= v {
                           prev - v
                       } else {
                           0
                       }
                   }
               }
           }
       }
   }

   Variables, Rust -> LLBC: [prev] is projection 0, [st] projection 1 of
   [InVar]; the pattern variables are the payloads they bind: [prev] of
   [Some(prev)] is projection 1 of projection 0 of [InVar], [v] of
   [Add(v)] projection 0 of projection 1, [v] of [Sub(v)] projection 1 of
   projection 1.  [margin] is projection 0 of [LocVar], the [bool]
   [margin >= v] projection 0 of projection 1, the constant [u64::MAX] of
   [u64::MAX - prev] projection 0 of projection 1 of projection 1, the
   [bool] [prev >= v] projection 1 of projection 1 of projection 1; the
   result is [RetVar].  The [v] of [None]'s [Add(v)] is moved at its only
   use. *)
Definition upsert_update : fndecl := {|
  name := "upsert_update";
  arg := TPair (TSum TUnit tbool) (TSum tbool tbool);
  local := TPair tbool (TPair tbool (TPair tbool tbool));
  ret := tbool;
  body := block [
    (* match prev { *)
    SMatch $( inv . 0 )
      (* Option::None => { *)
      (* match st { *)
      (SMatch $( inv . 1 )
         (* UpsertFunState::Add(v) => { *)
         (* v *)
         ($( retv ) ::= RvOp (OpMove $( inv . 1 . 0 )))
         (* UpsertFunState::Sub(_) => { *)
         (* 0 *)
         ($( retv ) ::= RvOp op_false))
      (* Option::Some(prev) => { *)
      (* match st { *)
      (SMatch $( inv . 1 )
         (* UpsertFunState::Add(v) => { *)
         (block [
           (* let margin = u64::MAX - prev; *)
           $( locv . 1 . 1 . 0 ) ::= RvOp op_true;
           checked_sub $( locv . 0 ) $( locv . 1 . 1 . 0 ) $( inv . 0 . 1 );
           (* if margin >= v { *)
           read $( locv . 0 );
           read $( inv . 1 . 0 );
           SMatch $( locv . 0 ) ($( locv . 1 . 0 ) ::= RvOp op_false) ($( locv . 1 . 0 ) ::= RvOp op_true);
           IF $( locv . 1 . 0 )
           THEN
             (* prev + v *)
             (checked_add $( retv ) $( inv . 0 . 1 ) $( inv . 1 . 0 ))
           ELSE
             (* u64::MAX *)
             ($( retv ) ::= RvOp op_true)])
         (* UpsertFunState::Sub(v) => { *)
         (block [
           (* if prev >= v { *)
           read $( inv . 0 . 1 );
           read $( inv . 1 . 1 );
           SMatch $( inv . 0 . 1 ) ($( locv . 1 . 1 . 1 ) ::= RvOp op_false) ($( locv . 1 . 1 . 1 ) ::= RvOp op_true);
           IF $( locv . 1 . 1 . 1 )
           THEN
             (* prev - v *)
             (checked_sub $( retv ) $( inv . 0 . 1 ) $( inv . 1 . 1 ))
           ELSE
             (* 0 *)
             ($( retv ) ::= RvOp op_false)]));
    SRet]
|}.

Lemma upsert_update_checks (pr : program) : borrow_checks pr upsert_update.
Proof.
  borrow_check.
Qed.
