Require Export Mechanization.semantics.views.combined.operations.ValueOperations.
Require Import Mechanization.semantics.common.data.Base Mechanization.proofs.common.lib Mechanization.proofs.common.operations.CommonOperations.
Require Import Mechanization.proofs.views.common.operations.ViewsOperations.
Require Import Mechanization.proofs.views.symbolic.operations.ValueOperations.
From Stdlib Require Import List Arith Lia Relations.Relation_Operators.
Import ListNotations.

Lemma relabel_val_ty l0 l1 v : ty_of (relabel_val l0 l1 v) = ty_of v.
Proof.
  induction v; simpl; try congruence.
  destruct b as [q [? ?|? ?|?] | [? ?|? ?|?] [? ?|? ?|?]]; reflexivity.
Qed.
