(*! Aeneas tests/src/hashmap.rs, commit 88e5db37: hash_key.

    https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/hashmap.rs#L25-L26

    pub type Key = usize; // TODO: make this generic
    pub type Hash = usize;

    Types, Rust -> LLBC:
    - [usize], [Key], [Hash] -> [tbool];
    - [&Key] -> [TRef TShr tbool].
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

(* https://github.com/AeneasVerif/aeneas/blob/88e5db37eae06ec9b052f551376b0879ee0c9bc1/tests/src/hashmap.rs#L37-L42

     pub fn hash_key(k: &Key) -> Hash {
         // Do nothing for now, we might want to implement something smarter
         // in the future, or to call an external function (which will be
         // abstract): we don't need to reason about the hash function.
         *k
     }

   Variables, Rust -> LLBC: [k] is [InVar]; the temporary [&*k] is
   [LocVar]; the result is [RetVar].  The copy out of the reference [*k]
   is [Prelude.copy_b(&*k)]. *)
Definition hash_key : fndecl := {|
  name := "hash_key";
  arg := TRef TShr tbool; local := TRef TShr tbool; ret := tbool;
  body := block [
    (* *k *)
    $( locv ) ::= RvRefShr $( *inv );
    SCall $( retv ) "copy_b" (OpMove $( locv ));
    SRet]
|}.

Lemma hash_key_checks (pr : program)(Hc : In ("copy_b", copy_b) pr) :
  borrow_checks pr hash_key.
Proof.
  borrow_check.
Qed.
