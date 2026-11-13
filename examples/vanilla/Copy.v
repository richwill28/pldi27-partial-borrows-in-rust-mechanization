(*! Not taken from an Aeneas test: [Prelude.copy_b] and [Prelude.copy_u],
    the written-out copies of a scalar, check.

    fn copy_b(x: &bool) -> bool { match *x { false => false, true => true } }
    fn copy_u(x: &()) -> () { () }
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

Lemma copy_b_checks (pr : program) : borrow_checks pr copy_b.
Proof.
  borrow_check.
Qed.

Lemma copy_u_checks (pr : program) : borrow_checks pr copy_u.
Proof.
  borrow_check.
Qed.
