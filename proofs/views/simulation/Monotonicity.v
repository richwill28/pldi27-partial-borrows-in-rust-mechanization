(*! The per-statement steps of [eval_preserves_leq] for views LLBC+:
    whatever the right state does, a state that refines it can follow.
    The reorganisation step is assumed; the assignment step comes from
    AssignRefinement.v, the match steps from MatchRefinement.v and
    SymExpansion.v, the rest is proved here. *)

From Stdlib Require Import List Relations.Relation_Operators.
Require Import Mechanization.semantics.views.combined.PlusSemantics.
Require Import Mechanization.semantics.common.data.Base Mechanization.proofs.common.lib Mechanization.proofs.common.operations.CommonOperations.
Require Import Mechanization.proofs.views.spec.StateWF.
Require Import Mechanization.proofs.views.invariants.StateWFPreservation.
Require Import Mechanization.proofs.views.simulation.ResultRefinement.
Require Import Mechanization.proofs.views.simulation.reorg.ReorgRefinement.
Require Export Mechanization.proofs.views.simulation.ExitRefinement.
Require Export Mechanization.proofs.views.simulation.AssignRefinement.
Require Export Mechanization.proofs.views.simulation.MatchRefinement.
Require Export Mechanization.proofs.views.simulation.SymExpansion.
Require Import Mechanization.proofs.views.common.operations.ViewsOperations.
Require Import Mechanization.proofs.views.symbolic.operations.ValueOperations.
Require Import Mechanization.proofs.views.combined.PlusSemantics.
Require Import Mechanization.proofs.views.combined.LeVarPred.
Require Import Mechanization.proofs.views.combined.Relocation.
Require Import Mechanization.proofs.views.invariants.StateLabels.
Require Import Mechanization.proofs.views.invariants.VanillaWF.
Import ListNotations.

(** * Assumed: the reorganisation step *)

(** A right reorganisation is answered by zero or more left ones. *)
Lemma env_reorg_mono ol or o1 :
  state_wf ol -> le_sharp ol or -> env_reorg or o1 ->
  exists ol1, clos_refl_trans state env_reorg ol ol1 /\ le_sharp ol1 o1.
Proof. intros Hw Hle Hr; exact (le_sharp_answers _ _ Hw Hle _ (rt_step _ _ _ _ Hr)). Qed.

Lemma match_read_mono ol or p C w :
  (exists t, C = (fun u => VLeft u t)) \/ (exists t, C = VRight t) ->
  le_sharp ol or -> loans_wf ol ->
  read or p MImm w -> match_branch C w ->
  exists wl, read ol p MImm wl /\ match_branch C wl.
Proof.
  intro HC; refine (read_shape_mono ol or (fun w => exists u, w = C u) p w _ _ _).
  - intros u [u0 ->]; destruct HC as [[t ->] | [t ->]]; exact I.
  - intros vl u [Hty Hh] [u0 ->]; destruct HC as [[t ->] | [t ->]]; destruct vl; simpl in Hh; try contradiction;
      simpl in Hty; injection Hty; intros; subst; eexists; reflexivity.
  - intros v [u0 E]; destruct HC as [[t ->] | [t ->]]; discriminate E.
Qed.

Lemma leq_preserves_exit_lifted p R Rl R' :
  exit_fn_lifted p R R' ->
  res_state_refines Rl R ->
  exists Rl', exit_fn_lifted p Rl Rl' /\ res_state_refines Rl' R'.
Proof.
  intros Hex; induction Rl as [| a Rl IH]; intros Href.
  { exists []; split; [constructor | intros r []]. }
  destruct (IH (fun r Hr => Href r (or_intror Hr)))
    as [Rl' [Hex' Href']].
  assert (Hcons : forall r', exit_fn p a r' -> res_state_refines [r'] R' ->
                    exists Rl'', exit_fn_lifted p (a :: Rl) Rl'' /\ res_state_refines Rl'' R').
  { intros r' He Hr; exists (r' :: Rl'); split; [constructor; assumption |].
    intros x [<- | Hx]; [exact (Hr r' (or_introl eq_refl)) | exact (Href' x Hx)]. }
  destruct a as [| [] s].
  - apply (Hcons NoFuel); [constructor | intros x [<- | []]; exact I].
  - destruct (Href _ (or_introl eq_refl)) as [or [Hin Hle]].
    destruct (Forall2_forall _ _ _ Hex _ Hin) as [t [Ht Hext]].
    inversion Hext as [| | ? v o_end o' o'' Hpop Hav]; subst.
    destruct (exit_refinement p s or o'' Hle Hext) as [ol' [Hexl Hle']].
    apply (Hcons (Finished RUnit ol')); [exact Hexl |].
    intros x [<- | []]; exists o''; split; [exact Ht | exact Hle'].
  - apply (Hcons (Finished RPanic s)); [constructor | intros x [<- | []]; exact I].
  - destruct (Href _ (or_introl eq_refl)) as [or [Hin _]].
    destruct (Forall2_forall _ _ _ Hex _ Hin) as [t [_ Ht]]; inversion Ht.
Qed.

(** * Sequencing *)

Lemma stmt_evals_reorg_star pr ol ol' s n res :
  clos_refl_trans state env_reorg ol ol' -> stmt_evals pr ol' s (n + 1) res -> stmt_evals pr ol s (n + 1) res.
Proof. induction 1; intro H'; eauto using EReorg. Qed.

Lemma In_unit_states (R : list stmt_res) (o : state) :
  In o (unit_states R) <-> In (Finished RUnit o) R.
Proof.
  unfold unit_states; rewrite in_flat_map; split.
  - intros [[| [] o'] [Hin Ho]]; simpl in Ho; try contradiction.
    destruct Ho as [<- | []]; exact Hin.
  - intro Hin; exists (Finished RUnit o); split; [exact Hin | left; reflexivity].
Qed.

Lemma In_non_unit (R : list stmt_res) (r : stmt_res) :
  In r (non_unit R) <-> In r R /\ (forall o, r <> Finished RUnit o).
Proof.
  unfold non_unit; rewrite filter_In; split.
  - intros [Hin Hb]; split; [exact Hin |].
    intros o ->; discriminate Hb.
  - intros [Hin Hne]; split; [exact Hin |].
    destruct r as [| [] o]; try reflexivity.
    exfalso; exact (Hne o eq_refl).
Qed.

Lemma lifted_of_pointwise pr s n (Q : list stmt_res -> Prop) (os : list state) :
  (forall o, In o os -> exists R, stmt_evals pr o s n R /\ Q R) ->
  exists Rs, stmt_evals_lifted pr os s n Rs /\ Forall Q Rs.
Proof.
  induction os as [| o os IH]; intro H.
  - exists []; split; constructor.
  - destruct (H o (or_introl eq_refl)) as [R [HR HQ]].
    destruct IH as [Rs [HRs HQs]]; [intros o' Hin; apply H; right; exact Hin |].
    exists (R :: Rs); split; constructor; assumption.
Qed.

Lemma seq_mono_aux pr ol s0_res_r s_sharp_is s0 s1 n l_s0_res :
  stmt_evals pr ol s0 (n + 1) l_s0_res ->
  state_wf ol ->
  res_state_refines l_s0_res s0_res_r ->
  Forall2 (fun oi si =>
    forall ol_i, le_sharp ol_i oi -> state_wf ol_i ->
      exists l_si, stmt_evals pr ol_i s1 (n + 1) l_si /\ res_state_refines l_si si)
    (unit_states s0_res_r) s_sharp_is ->
  exists l_final,
    stmt_evals pr ol (SSeq s0 s1) (n + 1) l_final /\
    res_state_refines l_final (concat s_sharp_is ++ non_unit s0_res_r).
Proof.
  intros Hev0 Hsw Href HIH.
  destruct (lifted_of_pointwise pr s1 (n + 1) (fun R => res_state_refines R (concat s_sharp_is))
              (unit_states l_s0_res)) as [Rs [Hlift HRs]].
  1:{ intros oi_l Hin.
      apply In_unit_states in Hin.
      destruct (Href _ Hin) as [or_i [Hor_i Hle_i]].
      apply In_unit_states in Hor_i.
      destruct (Forall2_forall _ _ _ HIH _ Hor_i) as [si [Hsi IH]].
      destruct (IH _ Hle_i (stmt_evals_state_wf _ _ _ _ _ Hev0 Hsw RUnit oi_l Hin)) as [l_si [Hev_i Href_i]].
      exists l_si; split; [exact Hev_i |].
      eapply res_state_refines_incl; [exact Href_i |].
      intros r Hr; apply in_concat; exists si; auto. }
  exists (concat Rs ++ non_unit l_s0_res); split.
  - apply ESeq; assumption.
  - apply union_mono; [apply res_state_refines_concat; exact HRs |].
    intros res Hin.
    apply In_non_unit in Hin; destruct Hin as [Hin Hne].
    specialize (Href res Hin).
    destruct res as [| [] o]; try exact I; try (exfalso; exact (Hne o eq_refl)).
    destruct Href as [or [Hor Hle]]; exists or; split; [| exact Hle].
    apply In_non_unit; split; [exact Hor | discriminate].
Qed.
