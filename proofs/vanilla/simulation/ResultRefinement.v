Require Import Mechanization.semantics.vanilla.combined.data.State Mechanization.semantics.vanilla.combined.PlusSemantics.
Require Import Mechanization.semantics.vanilla.combined.PlusSemantics.
Require Import Mechanization.semantics.common.data.Base Mechanization.proofs.common.lib Mechanization.proofs.common.operations.CommonOperations.

From Stdlib Require Import List.
Import ListNotations.

Definition res_state_refines(sl sr : list stmt_res) : Prop :=
  forall res,
    In res sl ->
    match res with
    | NoFuel => True
    | Finished tag ol =>
      match tag with
      | RPanic => True
      | RRet | RUnit =>
        exists or,
          In (Finished tag or) sr /\
          le_sharp ol or
      end
    end.

(*@ struct refine *)
Lemma res_state_refines_incl (l A B : list stmt_res) :
  res_state_refines l A -> incl A B -> res_state_refines l B.
Proof.
  intros H Hincl res Hin; specialize (H res Hin).
  destruct res as [| [] o]; try exact I; destruct H as [or [Hor Hle]]; exists or; auto.
Qed.

(*@ struct refine *)
Lemma res_state_refines_concat (Rs : list (list stmt_res))(T : list stmt_res) :
  Forall (fun R => res_state_refines R T) Rs -> res_state_refines (concat Rs) T.
Proof.
  intros H res Hin; apply in_concat in Hin; destruct Hin as [R [HR Hres]].
  rewrite Forall_forall in H; exact (H R HR res Hres).
Qed.

(*@ struct refine *)
Lemma union_mono :
  forall (l_res_l l_res_r t_res_l t_res_r : list stmt_res),
    res_state_refines l_res_l l_res_r ->
    res_state_refines t_res_l t_res_r ->
    res_state_refines (l_res_l ++ t_res_l) (l_res_r ++ t_res_r).
Proof.
  intros l_res_l l_res_r t_res_l t_res_r Hl Hr.
  unfold res_state_refines in *.
  intros res Hin.
  apply in_app_iff in Hin.
  destruct Hin as [Hinl | Hinr].
  - specialize (Hl res Hinl).
    destruct res as [| tag o]; [exact I|].
    destruct tag; try exact I.
    + destruct Hl as [or' [Hinr' Hle]].
      exists or'. split. apply in_app_iff. left. exact Hinr'. exact Hle.
    + destruct Hl as [or' [Hinr' Hle]].
      exists or'. split. apply in_app_iff. left. exact Hinr'. exact Hle.
  - specialize (Hr res Hinr).
    destruct res as [| tag o]; [exact I|].
    destruct tag; try exact I.
    + destruct Hr as [or' [Hinr' Hle]].
      exists or'. split. apply in_app_iff. right. exact Hinr'. exact Hle.
    + destruct Hr as [or' [Hinr' Hle]].
      exists or'. split. apply in_app_iff. right. exact Hinr'. exact Hle.
Qed.

(*@ struct refine *)
Lemma singleton_le_state_res :
  forall (r : res)(ol or : state),
    le_sharp ol or ->
    res_state_refines [Finished r ol] [Finished r or].
Proof.
  intros r ol or Hle.
  unfold res_state_refines.
  intros res Hin.
  simpl in Hin. destruct Hin as [Heq | Hf]; [| contradiction].
  subst res. destruct r; try exact I.
  - exists or. split. left. reflexivity. exact Hle.
  - exists or. split. left. reflexivity. exact Hle.
Qed.

(*@ struct refine *)
Lemma singleton_nofuel_le :
  res_state_refines [NoFuel] [NoFuel].
Proof.
  unfold res_state_refines. intros res Hin.
  simpl in Hin. destruct Hin as [Heq | Hf]; [| contradiction].
  subst res. exact I.
Qed.
