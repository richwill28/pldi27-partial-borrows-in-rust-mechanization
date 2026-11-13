From Stdlib Require Import PeanoNat.
Require Import Mechanization.syntax.common.Syntax.

Lemma var_eq_dec (x y : var) : {x = y} + {x <> y}.
Proof. decide equality. Qed.

Lemma slot_eq_dec (a b : nat * var) : {a = b} + {a <> b}.
Proof. decide equality; [apply var_eq_dec | apply Nat.eq_dec]. Qed.
