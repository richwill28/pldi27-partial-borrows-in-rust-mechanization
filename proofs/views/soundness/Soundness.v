(*! Views borrow-check soundness, as vanilla's
    (proofs/vanilla/soundness/Soundness.v): a concrete run refines the
    symbolic one ([borrow_check_soundness]), and a program whose functions
    all check does not get stuck from [main_init] ([main_runs]). *)

From Stdlib Require Import List String Relations.Relation_Operators.
Require Import Mechanization.semantics.views.combined.PlusSemantics.
Require Import Mechanization.proofs.views.symbolic.operations.ValueOperations.
Require Import Mechanization.proofs.views.spec.StateWF.
Require Import Mechanization.proofs.views.spec.Translation.
Require Import Mechanization.proofs.views.invariants.RefsFit.
Require Import Mechanization.proofs.views.invariants.LabelsTyped.
Require Import Mechanization.proofs.views.soundness.SoundnessPlus.
Require Import Mechanization.proofs.views.soundness.CheckEntry.
Require Import Mechanization.proofs.views.stability.Stability.
Require Mechanization.semantics.views.concrete.ConcreteSemantics.
Require Mechanization.semantics.views.symbolic.SymbolicSemantics.
Require Mechanization.proofs.views.spec.Soundness.
Require Import Mechanization.proofs.views.combined.FreshLabel.
Module Sym := Mechanization.semantics.views.symbolic.SymbolicSemantics.
Module VSpec := Mechanization.proofs.views.spec.Soundness.
Import ListNotations.

Theorem borrow_check_soundness (p : program) (o : BCState.state) (n : nat) (osharp : SymState.state)
  (s : stmt) (ssharp : list (res * SymState.state)) :
  le_sharp (to_combined o) (sharp_to_combined osharp) ->
  state_wf (to_combined o) ->
  (forall f fdecl, In (f, fdecl) p -> Sym.borrow_checks p fdecl) ->
  Sym.stmt_evals p osharp s ssharp ->
  exists r, BCSem.stmt_evals p o s n r /\
    (r = BCSemData.NoFuel \/
     (exists o1, r = BCSemData.Finished RPanic o1) \/
     exists rt o1 o1sharp,
       r = BCSemData.Finished rt o1 /\ (rt = RUnit \/ rt = RRet) /\
       le_sharp (to_combined o1) (sharp_to_combined o1sharp) /\ In (rt, o1sharp) ssharp).
Proof.
  intros Hle Hw Hc Hev.
  destruct (borrow_check_soundness_plus p _ n _ _ _ Hle Hw Hc Hev) as [rplus [Hplus Href]].
  destruct (llbc_stability _ _ _ _ _ Hplus) as [r [-> Hr]].
  destruct Hr as [[-> Hbc] | (rt & o'plus & -> & o' & <- & Hbc)].
  - exists BCSemData.NoFuel; split; [exact Hbc | left; reflexivity].
  - exists (BCSemData.Finished rt o'); split; [exact Hbc | right].
    destruct (Href _ (or_introl eq_refl)) as [E | [[o1 E] | (r & o1 & o1sharp & E & Hr & Hle1 & Hin)]];
      [discriminate | injection E as -> _; left; eexists; reflexivity |].
    injection E as -> <-; right; exists r, o', o1sharp; tauto.
Qed.

(** * The start state *)

(** The values of [main]'s start states, and every value inside them. *)
Definition plain (x : val) : Prop := x = VUnit \/ x = VSymbolic TUnit \/ exists t, x = bot_of t.

Lemma plain_dp dp w x : dp_applies dp w x -> plain w -> plain x /\ ~ dp_inside_borrowed_val dp.
Proof.
  unfold dp_inside_borrowed_val.
  induction 1 as [w | v0 v1 x dp H IH | v0 v1 x dp H IH | v0 x t dp H IH | v0 x t dp H IH
                  | v0 x l dp H IH | t bc q l v0 x dp He H IH]; intro Hp.
  - split; [exact Hp | simpl; intros [[] | [q []]]].
  - destruct Hp as [E | [E | [t E]]]; try discriminate.
    destruct (bot_of_pair _ _ _ (eq_sym E)) as (ta & tb & -> & -> & ->).
    destruct (IH (or_intror (or_intror (ex_intro _ ta eq_refl)))) as [Hx Hn]; split; [exact Hx |].
    simpl; intros [[E' | Hi] | [q [E' | Hi]]]; try discriminate; apply Hn; eauto.
  - destruct Hp as [E | [E | [t E]]]; try discriminate.
    destruct (bot_of_pair _ _ _ (eq_sym E)) as (ta & tb & -> & -> & ->).
    destruct (IH (or_intror (or_intror (ex_intro _ tb eq_refl)))) as [Hx Hn]; split; [exact Hx |].
    simpl; intros [[E' | Hi] | [q [E' | Hi]]]; try discriminate; apply Hn; eauto.
  - destruct Hp as [E | [E | [t' E]]]; try discriminate; destruct t'; discriminate.
  - destruct Hp as [E | [E | [t' E]]]; try discriminate; destruct t'; discriminate.
  - destruct Hp as [E | [E | [t' E]]]; try discriminate; destruct t'; discriminate.
  - destruct Hp as [E | [E | [t' E]]]; try discriminate; destruct t'; discriminate.
Qed.

Ltac not_plain H := destruct H as [E | [E | [? E]]]; try discriminate;
  match goal with t : ty |- _ => destruct t; discriminate end.

Lemma plain_fp o fp x : (forall w, In w (state_vals o) -> plain w) -> fp_applies fp o x -> plain x.
Proof. intros Hp [w [Hg Hd]]; exact (proj1 (plain_dp _ _ _ Hd (Hp _ (state_get_va_in _ _ _ Hg)))). Qed.

Lemma plain_loans_wf o : (forall w, In w (state_vals o) -> plain w) -> loans_wf o.
Proof.
  intros Hp; split; intros w dp l u Hw Hd; exfalso;
    pose proof (proj1 (plain_dp _ _ _ Hd (Hp _ Hw))) as H; not_plain H.
Qed.

Lemma main_init_vals localty w :
  In w (state_vals (to_combined (VSpec.main_init localty))) -> plain w.
Proof.
  assert (Eb : forall t, to_combined_v (CVP.bot_of t) = bot_of t) by (induction t; simpl; congruence).
  unfold state_vals, to_combined, VSpec.main_init, to_combined_frame; simpl; rewrite Eb.
  intros [<- | [<- | [<- | []]]]; unfold plain; eauto.
  right; right; exists TUnit; reflexivity.
Qed.

Lemma main_init_wf localty : state_wf (to_combined (VSpec.main_init localty)).
Proof.
  pose proof (main_init_vals localty) as Hp.
  assert (Eb : forall t, to_combined_v (CVP.bot_of t) = bot_of t) by (induction t; simpl; congruence).
  set (o := to_combined (VSpec.main_init localty)) in *.
  assert (Habs : abs o = []) by reflexivity.
  assert (Hfr : frame_vals o ++ anons o = state_vals o)
    by (unfold state_vals, frame_vals; rewrite Habs, app_nil_r; reflexivity).
  constructor.
  - exact (plain_loans_wf _ Hp).
  - split; [| intros a y Ha; rewrite Habs in Ha; destruct Ha].
    rewrite Hfr; intros y Hy [dp [t Hd]]; pose proof (proj1 (plain_dp _ _ _ Hd (Hp _ Hy))) as H; not_plain H.
  - intros a e Ha; rewrite Habs in Ha; destruct Ha.
  - intros x Hx; pose proof (Hp _ Hx) as Hpx; split.
    + intros dp t Hd; exact (proj2 (plain_dp _ _ _ Hd Hpx)).
    + intros dp t bc Hd _; pose proof (proj1 (plain_dp _ _ _ Hd Hpx)) as H; not_plain H.
  - intros y Hy [dq [ta [tb Hd]]]; pose proof (proj1 (plain_dp _ _ _ Hd (Hp _ Hy))) as H; not_plain H.
  - subst o; unfold unique_loans, state_vals, to_combined, VSpec.main_init, to_combined_frame; simpl.
    rewrite Eb, loan_labels_bot; constructor.
  - intros l [H | H]; exfalso.
    + destruct H as [l o' fp v Hf Hs]; destruct Hs; pose proof (plain_fp _ _ _ Hp Hf) as Hq; not_plain Hq.
    + destruct H as [l o' fp v Hf Hs]; destruct Hs; pose proof (plain_fp _ _ _ Hp Hf) as Hq; not_plain Hq.
  - subst o; unfold unique_mut_borrows, state_vals, to_combined, VSpec.main_init, to_combined_frame; simpl.
    rewrite Eb, mut_labels_bot; constructor.
  - intros w dp t bc l Hw Hd _; pose proof (proj1 (plain_dp _ _ _ Hd (Hp _ Hw))) as H; not_plain H.
  - intros x Hx; destruct (Hp _ Hx) as [-> | [-> | [t ->]]]; [exact I | exact I | apply bot_of_fit].
  - exists (fun _ => TUnit); intros x Hx; destruct (Hp _ Hx) as [-> | [-> | [t ->]]];
      [exact I | exact I | apply bot_of_typed].
Qed.

(** [main]'s entry state for its borrow check. *)
Definition main_entry (localty : ty) : SymState.state :=
  {| SymState.vars := {| SymState.inv := VSymbolic TUnit; SymState.locv := bot_of localty;
                         SymState.retv := bot_of TUnit |};
     SymState.anons := []; SymState.abs := [[]] |}.

Lemma main_init_le localty :
  le_sharp (to_combined (VSpec.main_init localty)) (sharp_to_combined (main_entry localty)).
Proof.
  assert (Eb : forall t, to_combined_v (CVP.bot_of t) = bot_of t) by (induction t; simpl; congruence).
  unfold to_combined, VSpec.main_init, to_combined_frame; simpl; rewrite Eb.
  eapply rt_trans; apply rt_step.
  - eapply LeToSymbolic with (fp := (Inframes 0 InVar, [])) (v := VUnit).
    + exists VUnit; split; [reflexivity | constructor].
    + exists VUnit, (VSymbolic TUnit); split; [reflexivity |]; split; [constructor; reflexivity |].
      eapply StateSetFrames with (n := 0); [reflexivity |].
      eapply LUpd with (l_hd := []); reflexivity.
    + intros l Q; inversion Q as [? dp ? sv Hd Hb]; subst; inversion Hd; subst; inversion Hb;
        match goal with Hm : has_mut_entry _ _ |- _ => inversion Hm | Hm : has_shr_entry _ _ |- _ => inversion Hm end.
    + intros [[dp [t Q]] | [dp [t [bc [Q _]]]]]; inversion Q.
    + intros [dp [t Q]]; inversion Q.
    + intros ? ? E; discriminate E.
  - exact (LeEmptyAbs _ _ _).
Qed.

Local Open Scope string.

(** A program whose functions all pass the borrow check does not get stuck
    from [main_init]. *)
Theorem main_runs (p : program) (localty : ty) (body : stmt) (n : nat)
  (main_in : In ("main",
                 {| name := "main"; arg := TUnit; local := localty;
                    ret := TUnit; body := body |}) p)
  (all_check : forall f fdecl, In (f, fdecl) p -> Sym.borrow_checks p fdecl) :
  exists r,
    BCSem.stmt_evals p (VSpec.main_init localty) body n r /\
    (r = BCSemData.NoFuel \/
     exists res o1, (res = RPanic \/ res = RRet) /\ r = BCSemData.Finished res o1).
Proof.
  destruct (all_check _ _ main_in) as (o0 & o1 & s_sharp & Hinit & Hev & Href).
  inversion Hinit as [fd ext vin ain vout aout Hie Hia Hio E0 E1]; subst.
  assert (ext = []) as -> by (inversion Hie; reflexivity).
  destruct Hia as (a_out & Hpo & _ & ->).
  assert (vin = VSymbolic TUnit /\ a_out = []) as [-> ->]
    by (inversion Hpo; split; reflexivity).
  destruct (borrow_check_soundness p _ n (main_entry localty) _ _ (main_init_le localty)
              (main_init_wf localty) all_check Hev)
    as [r [Hbc outcome]].
  exists r; split; [exact Hbc |].
  destruct outcome as [-> | [[o2 ->] | (rt & o2 & o2sharp & -> & _ & _ & Hin)]].
  - left; reflexivity.
  - right; exists RPanic, o2; split; [left | ]; reflexivity.
  - right; exists rt, o2; split; [| reflexivity].
    specialize (Href (rt, o2sharp) Hin); simpl in Href.
    destruct Href as [-> | [-> _]]; [left | right]; reflexivity.
Qed.

Close Scope string.
