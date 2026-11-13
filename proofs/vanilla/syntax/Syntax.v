Require Export Mechanization.syntax.vanilla.Syntax.

(*@ struct *)
Lemma ty_eq_dec(t0 t1 :ty) : {t0 = t1} + {t0 <> t1}.
Proof.
  revert t1; induction t0; intros.
  all: destruct t1; try solve [right; congruence].
  all: try solve [left; auto].
  2:{
    specialize (IHt0_1 t1_1).
    specialize (IHt0_2 t1_2).
    destruct IHt0_1; subst; [|right; congruence].
    destruct IHt0_2; subst; [|right; congruence].
    auto.
  }
  2:{
     specialize (IHt0_1 t1_1).
    specialize (IHt0_2 t1_2).
    destruct IHt0_1; subst; [|right; congruence].
    destruct IHt0_2; subst; [|right; congruence].
    auto.
  }
  specialize (IHt0 t2).
  destruct IHt0; subst; [|right; congruence].
  enough ({t = t1} + {t <> t1}) as [eq | neq]; subst.
  1: left; auto.
  1: right; congruence.
    destruct t; destruct t1; try solve [auto].
    all: try solve [right; congruence].
Defined.
(* Transparent so [vm_compute] decides it (PathAccess.v); [simpl] leaves it
   folded. *)
Arguments ty_eq_dec : simpl never.
