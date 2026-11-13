Require Export Mechanization.syntax.views.Syntax.

Lemma viewpoint_eq_dec (a b : viewpoint) : {a = b} + {a <> b}.
Proof. decide equality. Qed.
