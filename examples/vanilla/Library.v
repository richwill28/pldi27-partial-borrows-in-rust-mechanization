(*! Not taken from an Aeneas test: the library stubs of [Prelude.v] check
    ([stub_intro]); a stub's body is [panic!()]. *)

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

Lemma u32_wrapping_add_checks (pr : program) : borrow_checks pr u32_wrapping_add.
Proof. stub_intro. Qed.

Lemma u32_wrapping_sub_checks (pr : program) : borrow_checks pr u32_wrapping_sub.
Proof. stub_intro. Qed.

Lemma u32_rotate_right_checks (pr : program) : borrow_checks pr u32_rotate_right.
Proof. stub_intro. Qed.

Lemma u32_default_checks (pr : program) : borrow_checks pr u32_default.
Proof. stub_intro. Qed.

Lemma bool_clone_checks (pr : program) : borrow_checks pr bool_clone.
Proof. stub_intro. Qed.
