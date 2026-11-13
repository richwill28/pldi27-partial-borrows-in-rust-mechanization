Require Import Mechanization.semantics.common.data.Base Mechanization.semantics.common.operations.CommonOperations.
Require Mechanization.semantics.views.concrete.ConcreteSemantics.
Require Mechanization.semantics.vanilla.concrete.BCSemantics Mechanization.semantics.vanilla.concrete.operations.ValueOperations.
Require Mechanization.semantics.vanilla.symbolic.SymbolicSemantics.
Require Mechanization.proofs.views.spec.FromVanilla.
Require Mechanization.proofs.views.spec.Soundness.
Require Mechanization.proofs.vanilla.spec.ConcreteTyping.
Require Mechanization.proofs.vanilla.spec.Soundness.
Require Mechanization.proofs.vanilla.soundness.Soundness.
Require Mechanization.proofs.views.concrete.Compatible.
Require Mechanization.proofs.views.concrete.Conservative.
Require Mechanization.proofs.views.symbolic.CheckConservative.
From Stdlib Require Import List String.
Import ListNotations.

Module VC := Mechanization.semantics.views.concrete.ConcreteSemantics.
Module VCData := Mechanization.semantics.views.concrete.data.SemanticsData.
Require Mechanization.semantics.views.symbolic.SymbolicSemantics.
Module VS := Mechanization.semantics.views.symbolic.SymbolicSemantics.
Module FV := Mechanization.proofs.views.spec.FromVanilla.
Module VSpec := Mechanization.proofs.views.spec.Soundness.
Module CTyping := Mechanization.proofs.vanilla.spec.ConcreteTyping.
Module BSpec := Mechanization.proofs.vanilla.spec.Soundness.

Lemma bot_of_label_typed (Γ : loc -> FV.Base.ty) (t : FV.Base.ty) (dp : FV.VPathsData.direct_path) (v : FV.BC.val) :
  FV.BCOps.dp_applies dp (FV.BCOps.bot_of t) v -> CTyping.label_typed Γ v.
Proof.
  revert dp; induction t; intros dp H; simpl in H; inversion H; subst; simpl; try exact I; eauto.
Qed.

Lemma main_init_typed (localty : FV.Base.ty) : CTyping.well_typed (BSpec.main_init localty).
Proof.
  exists (fun _ => FV.Base.TUnit); intros v [[va dp] [b [Hb Hd]]]; simpl in Hb, Hd; destruct va as [n x | n]; simpl in Hb.
  - destruct n as [| [| n]]; simpl in Hb; try discriminate; injection Hb as <-.
    destruct x; simpl in Hd; [exact (bot_of_label_typed _ _ _ _ Hd) | inversion Hd; subst; exact I | inversion Hd; subst; exact I].
  - destruct n; discriminate.
Qed.

Lemma main_init_to (localty : FV.Base.ty) :
  FV.state_to (BSpec.main_init localty) = VSpec.main_init (FV.ty_to localty).
Proof.
  unfold FV.state_to, BSpec.main_init, VSpec.main_init, FV.frame_to; simpl.
  rewrite Mechanization.proofs.views.concrete.Conservative.bot_of_ty_to; reflexivity.
Qed.

Local Open Scope string.

(** The views [main_runs] on a translated vanilla program: when every
    function passes the views borrow check, [main] does not get stuck. *)
Theorem main_runs_on_vanilla (pr : FV.Base.program) (localty : FV.Base.ty) (body : FV.Base.stmt) (n : nat) :
  In ("main", {| FV.Base.name := "main"; FV.Base.arg := FV.Base.TUnit; FV.Base.local := localty;
                 FV.Base.ret := FV.Base.TUnit; FV.Base.body := body |}) pr ->
  (forall f fdecl, In (f, fdecl) (FV.program_to pr) -> VS.borrow_checks (FV.program_to pr) fdecl) ->
  exists r,
    VC.stmt_evals (FV.program_to pr) (VSpec.main_init (FV.ty_to localty)) (FV.stmt_to body) n r /\
    (r = VCData.NoFuel \/
     exists res o1, (res = RPanic \/ res = RRet) /\ r = VCData.Finished res o1).
Proof.
  intros Hmain Hall.
  assert (Hall0 : forall f fd, In (f, fd) pr -> Mechanization.semantics.vanilla.symbolic.SymbolicSemantics.borrow_checks pr fd).
  { intros f fd Hin; apply Mechanization.proofs.views.symbolic.CheckConservative.borrow_checks_conservative.
    apply (Hall f (FV.fndecl_to fd)); unfold FV.program_to.
    exact (in_map (fun fd => (fst fd, FV.fndecl_to (snd fd))) _ _ Hin). }
  destruct (Mechanization.proofs.vanilla.soundness.Soundness.main_runs pr localty body n Hmain Hall0) as [r [Hev Hr]].
  exists (FV.res_to r); split.
  - rewrite <- main_init_to.
    exact (Mechanization.proofs.views.concrete.Compatible.backward_compatible _ _ _ _ _ (main_init_typed localty) Hev).
  - destruct Hr as [-> | [res [o1 [Hres ->]]]]; [left; reflexivity |].
    right; exists res, (FV.state_to o1); split; [exact Hres | reflexivity].
Qed.

Close Scope string.
