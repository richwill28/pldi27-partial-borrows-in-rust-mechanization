(*! [eval_preserves_leq]: a state that refines the right one runs the
    same statement, with results that refine the right ones.  Thesis
    Theorem 11 (p. 376) relates a left state to one right state; without
    joins the right side is a set of results, and a right result no left one
    matches is a case the check covers needlessly. *)

From Stdlib Require Import List Relations.Relation_Operators.
Require Import Mechanization.syntax.vanilla.Syntax Mechanization.semantics.common.operations.CommonOperations Mechanization.semantics.vanilla.common.operations.VanillaOperations.
Require Import Mechanization.semantics.vanilla.symbolic.data.Values.
Require Import Mechanization.semantics.vanilla.combined.data.State Mechanization.semantics.vanilla.combined.PlusSemantics.
Require Import Mechanization.semantics.vanilla.combined.PlusSemantics.
Require Import Mechanization.semantics.common.data.Base Mechanization.proofs.common.lib Mechanization.proofs.common.operations.CommonOperations.
Require Import Mechanization.proofs.vanilla.symbolic.operations.ValueOperations.
Require Import Mechanization.proofs.vanilla.spec.StateWF.
Require Import Mechanization.proofs.vanilla.combined.PlusSemantics.
Require Import Mechanization.proofs.vanilla.invariants.StateWFPreservation.
Require Import Mechanization.proofs.vanilla.simulation.ResultRefinement.
Require Import Mechanization.proofs.vanilla.simulation.Monotonicity.
Import ListNotations.

Theorem eval_preserves_leq pr ol or res_r s n :
  le_sharp ol or -> state_wf ol -> stmt_evals pr or s n res_r ->
  exists l_res, stmt_evals pr ol s n l_res /\ res_state_refines l_res res_r.
Proof.
  intros Hle Hsw evals; revert ol Hle Hsw.
  set (P := fun (o : state) (s : stmt) (n : nat) (res : list stmt_res) =>
    forall ol, le_sharp ol o -> state_wf ol ->
      exists l_res, stmt_evals pr ol s n l_res /\ res_state_refines l_res res).
  change (P or s n res_r).
  eapply (stmt_evals_easy_induction P pr).
  12: exact evals.
  all: clear evals or s n res_r; unfold P.
  (* EStepZero *)
  - intros o s ol _ _; exists [NoFuel]; split; [apply EStepZero | apply singleton_nofuel_le].
  (* EReturn *)
  - intros o n ol Hle _; exists [Finished RRet ol]; split; [apply EReturn | apply singleton_le_state_res; exact Hle].
  (* EPanic *)
  - intros o n ol Hle _; exists [Finished RPanic ol]; split; [apply EPanic | apply singleton_le_state_res; exact Hle].
  (* EReorg *)
  - intros o0 o1 s res n Hreorg _ IH ol Hle Hsw.
    destruct (env_reorg_mono _ _ _ Hsw Hle Hreorg) as [ol1 [Hreorg_l Hle1]].
    destruct (IH ol1 Hle1 (reorg_star_state_wf _ _ Hreorg_l Hsw)) as [l_res [Hev Hdom]].
    exists l_res; split; [exact (stmt_evals_reorg_star _ _ _ _ _ _ Hreorg_l Hev) | exact Hdom].
  (* ESeq *)
  - intros o s0 s1 n s0_res s_sharp_is _ IH0 _ IHs ol Hle Hsw.
    destruct (IH0 ol Hle Hsw) as [l_s0_res [Hev_s0 Hdom_s0]].
    exact (seq_mono_aux pr ol _ s_sharp_is s0 s1 n l_s0_res Hev_s0 Hsw Hdom_s0 IHs).
  (* EAssign *)
  - intros o p rv o' n Hasgn ol Hle Hsw.
    destruct (assign_evals_mono _ _ _ _ _ Hle (wf_loans _ Hsw) (wf_ignored _ Hsw) (wf_sym _ Hsw) (wf_abs _ Hsw) Hasgn) as [o1l [Hasgn_l Hle1]].
    exists [Finished RUnit o1l]; split; [apply EAssign; exact Hasgn_l | apply singleton_le_state_res; exact Hle1].
  (* EMatchSymbolic *)
  - intros o o0 o1 p pi pi' v pr0 l stm0 stm1 t0 t1 s0_sharp s1_sharp n Hread Hshape Hup0 Hup1 _ IH0 _ IH1 ol Hle Hsw.
    destruct (match_symbolic_mono _ _ _ _ _ _ _ _ _ _ _ Hle (wf_loans _ Hsw) (wf_sym _ Hsw) Hread Hshape Hup0 Hup1)
      as [[pil [pil' [vl [ll [o0l [o1l [Hread_l [Hshape_l [Hup0_l [Hle0 [Hup1_l Hle1]]]]]]]]]]]
         | [[wl [Hread_l [Hbr Hle0]]] | [wl [Hread_l [Hbr Hle1]]]]].
    + destruct (IH0 _ Hle0 (match_write_state_wf _ _ _ _ _ _ _ _ _ _ Hread_l Hshape_l (or_introl eq_refl) Hup0_l Hsw))
        as [l0 [Hev0 Href0]].
      destruct (IH1 _ Hle1 (match_write_state_wf _ _ _ _ _ _ _ _ _ _ Hread_l Hshape_l (or_intror eq_refl) Hup1_l Hsw))
        as [l1 [Hev1 Href1]].
      exists (l0 ++ l1); split; [| apply union_mono; assumption].
      eapply EMatchSymbolic; [exact Hread_l | exact Hshape_l | exact Hup0_l | exact Hup1_l | exact Hev0 | exact Hev1].
    + destruct (IH0 _ Hle0 Hsw) as [l0 [Hev0 Href0]].
      exists l0; split; [| eapply res_state_refines_incl; [exact Href0 | apply incl_appl, incl_refl]].
      destruct Hbr as [[u ->] | [l' [x [-> [u ->]]]]].
      * eapply EMatchLeft with (l := 0); [exact Hread_l | left; reflexivity | exact Hev0].
      * eapply EMatchLeft with (l := l'); [exact Hread_l | right; reflexivity | exact Hev0].
    + destruct (IH1 _ Hle1 Hsw) as [l1 [Hev1 Href1]].
      exists l1; split; [| eapply res_state_refines_incl; [exact Href1 | apply incl_appr, incl_refl]].
      destruct Hbr as [[u ->] | [l' [x [-> [u ->]]]]].
      * eapply EMatchRight with (l := 0); [exact Hread_l | left; reflexivity | exact Hev1].
      * eapply EMatchRight with (l := l'); [exact Hread_l | right; reflexivity | exact Hev1].
  (* EMatchLeft *)
  - intros o p l v v' t s1 s2 n res H_read H_vc _ IH ol Hle Hsw.
    assert (Hbr : match_branch (fun u => VLeft u t) v)
      by (destruct H_vc as [-> | ->]; [left; exists v' | right; exists l, (VLeft v' t); split; [| exists v']]; reflexivity).
    destruct (match_read_mono ol _ _ _ _ (or_introl (ex_intro _ t eq_refl)) Hle (wf_loans _ Hsw) H_read Hbr) as [wl [Hread_l Hbr_l]].
    destruct (IH ol Hle Hsw) as [l_res [Hev Hdom]].
    exists l_res; split; [| exact Hdom].
    destruct Hbr_l as [[u ->] | [l' [x [-> [u ->]]]]].
    + eapply EMatchLeft with (l := 0); [exact Hread_l | left; reflexivity | exact Hev].
    + eapply EMatchLeft with (l := l'); [exact Hread_l | right; reflexivity | exact Hev].
  (* EMatchRight *)
  - intros o p l v v' t s1 s2 res n H_read H_vc _ IH ol Hle Hsw.
    assert (Hbr : match_branch (VRight t) v)
      by (destruct H_vc as [-> | ->]; [left; exists v' | right; exists l, (VRight t v'); split; [| exists v']]; reflexivity).
    destruct (match_read_mono ol _ _ _ _ (or_intror (ex_intro _ t eq_refl)) Hle (wf_loans _ Hsw) H_read Hbr) as [wl [Hread_l Hbr_l]].
    destruct (IH ol Hle Hsw) as [l_res [Hev Hdom]].
    exists l_res; split; [| exact Hdom].
    destruct Hbr_l as [[u ->] | [l' [x [-> [u ->]]]]].
    + eapply EMatchRight with (l := 0); [exact Hread_l | left; reflexivity | exact Hev].
    + eapply EMatchRight with (l := l'); [exact Hread_l | right; reflexivity | exact Hev].
  (* ECall *)
  - intros fn0 fndec op opv o0 om p n body_res fn_res H_fn_in H_op H_vty _ IH_body H_exit ol Hle Hsw.
    destruct (op_mono_call ol _ _ _ _ (ret fndec) (local fndec) Hle H_op) as [vl [oml [H_op_l [Hty_eq Hle_begin]]]].
    assert (H_vty_l : val_ty vl (arg fndec)) by (unfold val_ty in *; congruence).
    pose proof (call_entry_state_wf _ _ _ _ (local fndec) (ret fndec) H_op_l Hsw) as Hsw_begin.
    destruct (IH_body _ Hle_begin Hsw_begin) as [l_body [Hev_body Hdom_body]].
    destruct (leq_preserves_exit_lifted _ _ _ _ H_exit Hdom_body) as [fn_l [exits_l refines_l]].
    exists fn_l; split; [| exact refines_l].
    eapply ECall; [exact H_fn_in | exact H_op_l | exact H_vty_l | exact Hev_body | exact exits_l].
  (* ENil *)
  - intros o n ol Hle _; exists [Finished RUnit ol]; split; [apply ENil | apply singleton_le_state_res; exact Hle].
Qed.
