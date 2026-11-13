Require Mechanization.proofs.vanilla.symbolic.SymbolicSemantics.
Require Import Mechanization.syntax.vanilla.Syntax Mechanization.semantics.common.operations.CommonOperations Mechanization.semantics.vanilla.common.operations.VanillaOperations.
Require Import Mechanization.semantics.common.data.Base Mechanization.proofs.common.lib Mechanization.proofs.common.operations.CommonOperations.
Require Import Mechanization.semantics.vanilla.symbolic.data.Values.
Require Import Mechanization.proofs.vanilla.symbolic.operations.ValueOperations.
Require Import Mechanization.semantics.vanilla.combined.data.State Mechanization.semantics.vanilla.combined.PlusSemantics.
Require Import Mechanization.semantics.vanilla.combined.PlusSemantics.
Require Import Mechanization.proofs.vanilla.symbolic.PathAccess.
Require Mechanization.semantics.vanilla.symbolic.data.State.
Require Mechanization.semantics.vanilla.symbolic.SymbolicSemantics.
Module sym_theory := Mechanization.proofs.vanilla.symbolic.SymbolicSemantics.
Module SymState := Mechanization.semantics.vanilla.symbolic.data.State.
From Stdlib Require Import List Relations Permutation Lia Arith.
Require Import Mechanization.semantics.vanilla.common.operations.VanillaOperations.
Require Import Mechanization.proofs.vanilla.common.operations.VanillaOperations.
Require Import Mechanization.proofs.vanilla.spec.StateWF.
Require Import Stdlib.Lists.List.
Import ListNotations.

Definition fp_is_prefix(pref pi : full_path) : Prop :=
  fst pref = fst pi /\ dp_is_prefix (snd pref) (snd pi).

Definition fp_nested(pi1 pi2 : full_path) : Prop :=
  fp_is_prefix pi1 pi2 \/ fp_is_prefix pi2 pi1.

Definition fp_disjoint(pi1 pi2 : full_path) : Prop := ~ (fp_nested pi1 pi2).

Definition push_abs_all(a : list region_abs)(o : state) : state :=
  {| frames := frames o; anons := anons o; abs := a ++ abs o |}.

(*@ congr relabel *)
Lemma state_get_va_map (f : val -> val) (va : val_addr) (o : state) :
  state_get_va va (map_state f o) = option_map f (state_get_va va o).
Proof.
  destruct o as [frs ans abss].
  destruct va; simpl; unfold get_abs; simpl.
  - rewrite nth_error_map.
    destruct (nth_error frs n) as [fr|]; simpl; [destruct fr, v|]; reflexivity.
  - apply nth_error_map.
  - unfold region_abs in *.
    rewrite nth_error_map.
    destruct (nth_error abss n) as [r|]; simpl; [apply nth_error_map | reflexivity].
Qed.

(*@ congr relabel *)
Lemma fp_applies_relabel (l l' : loc) (fp : full_path) (o : state) (v : val) :
  fp_applies fp o v -> fp_applies fp (relabel_state l l' o) (relabel_val l l' v).
Proof.
  intros [bigv [Hva Hdp]]; exists (relabel_val l l' bigv); split.
  - unfold relabel_state; rewrite state_get_va_map, Hva; reflexivity.
  - apply dp_relabel; assumption.
Qed.

(*@ struct *)
Lemma state_vals_addr (v : val) (o : state) :
  In v (state_vals o) -> exists va, state_get_va va o = Some v.
Proof.
  destruct o as [frs ans abss]; unfold state_vals; simpl; intro Hin.
  apply in_app_or in Hin as [Hin | Hin].
  - apply in_flat_map in Hin as [fr [Hfr Hv]].
    apply In_nth_error in Hfr as [n Hn].
    destruct Hv as [Hv | [Hv | [Hv | []]]]; subst.
    + exists (Inframes n LocVar); simpl; rewrite Hn; reflexivity.
    + exists (Inframes n InVar);  simpl; rewrite Hn; reflexivity.
    + exists (Inframes n RetVar); simpl; rewrite Hn; reflexivity.
  - apply in_app_or in Hin as [Hin | Hin].
    + apply In_nth_error in Hin as [n Hn]; exists (Inanons n); simpl; assumption.
    + apply in_concat in Hin as [a [Ha Hv]].
      apply In_nth_error in Ha as [r Hr].
      apply In_nth_error in Hv as [i Hi].
      exists (InAbs r i); simpl; unfold get_abs; simpl;
        unfold region_abs in *; rewrite Hr; assumption.
Qed.

Lemma state_vals_complete (va : val_addr)(o : state)(v : val) :
  state_get_va va o = Some v -> In v (state_vals o).
Proof.
  destruct o as [frs ans abss]; destruct va; simpl; unfold get_abs; simpl; intro H.
  1:{ destruct (nth_error frs n) as [fr|] eqn:E; simpl in H; [|discriminate].
      injection H as H; subst.
      apply in_or_app; left; apply in_flat_map; exists fr; split;
        [eapply nth_error_In; eassumption|].
      destruct v0; simpl; auto. }
  1:{ apply in_or_app; right; apply in_or_app; left; eapply nth_error_In; eassumption. }
  unfold region_abs in *.
  destruct (nth_error abss n) as [r|] eqn:E; [|discriminate].
  apply in_or_app; right; apply in_or_app; right; apply in_concat.
  exists r; split; eapply nth_error_In; eassumption.
Qed.

Lemma map_state_id (f : val -> val) (o : state) :
  (forall v, In v (state_vals o) -> f v = v) -> map_state f o = o.
Proof.
  destruct o as [frs ans abss]; unfold state_vals, map_state; simpl; intro H.
  f_equal.
  - erewrite map_ext_in; [ apply map_id |].
    intros fr Hfr; destruct fr as [lv iv rv]; unfold map_frame; simpl.
    assert (forall w, In w [lv; iv; rv] -> f w = w) as Hf.
    { intros w Hw; apply H; apply in_or_app; left;
        apply in_flat_map; exists {| locv := lv; inv := iv; retv := rv |};
        split; [assumption | exact Hw]. }
    rewrite (Hf lv), (Hf iv), (Hf rv); simpl; auto.
  - erewrite map_ext_in; [ apply map_id |].
    intros x Hx; apply H; apply in_or_app; right; apply in_or_app; left; assumption.
  - erewrite map_ext_in; [ apply map_id |].
    intros a Ha; erewrite map_ext_in; [ apply map_id |].
    intros x Hx; apply H; apply in_or_app; right; apply in_or_app; right;
      apply in_concat; exists a; split; assumption.
Qed.

(** * Reads and writes *)

(*@ access *)
Lemma state_get_va_after_set
  (va : val_addr)(v : val)(o o' : state)
  (seta : state_set_va va v o o') :
  state_get_va va o' = Some v.
Proof.
inversion seta; subst; clear seta.
1:{
  simpl in *.
  inversion H; subst.
  clear.
  induction l_hd; simpl; [reflexivity|].
  auto.
}
1:{
  inversion H0; subst.
  simpl.
  clear.
  induction l_hd; simpl.
  1:{
    unfold frame_get; unfold frame_set; destruct x; simpl; auto.
  }
  auto.
}
simpl.
inversion H; subst.
subst abs_before.
subst abs_after.
unfold get_abs; simpl.
clear.
induction abs_hd; auto; simpl.
induction l_hd; simpl; auto.
Qed.

(*@ struct *)
Lemma val_addr_eq_dec (a b : val_addr) : {a = b} + {a <> b}.
Proof. decide equality; try apply Nat.eq_dec; decide equality. Qed.

(*@ struct *)
Lemma fp_applies_det (fp : full_path)(o : state)(v1 v2 : val) :
  fp_applies fp o v1 -> fp_applies fp o v2 -> v1 = v2.
Proof.
  intros [b1 [H1 D1]] [b2 [H2 D2]].
  rewrite H1 in H2; injection H2 as H2; subst b2.
  eapply dp_applies_det; eassumption.
Qed.

(*@ access *)
Lemma state_set_va_other (va va' : val_addr)(v : val)(o o' : state) :
  state_set_va va v o o' -> va' <> va -> state_get_va va' o' = state_get_va va' o.
Proof.
  intros H Hne; destruct H; destruct va' as [n' x' | n' | r' i']; simpl; try reflexivity.
  1:{ destruct (Nat.eq_dec n' n) as [->|Hn]; [exfalso; apply Hne; reflexivity|].
      eapply list_update_other; eassumption. }
  1:{ destruct (Nat.eq_dec n' n) as [->|Hn].
      2: rewrite (list_update_other _ _ _ _ _ H0 Hn); reflexivity.
      rewrite (list_update_at _ _ _ _ H0), H; simpl.
      destruct x, x'; try (exfalso; apply Hne; reflexivity); reflexivity. }
  unfold get_abs.
  change abs_after with (abs_hd ++ [reg_abs'] ++ abs_tl).
  change abs_before with (abs_hd ++ [reg_abs] ++ abs_tl).
  simpl.
  destruct (Nat.eq_dec r' (length abs_hd)) as [->|Hr].
  2:{ destruct (Nat.lt_ge_cases r' (length abs_hd)) as [Hlt|Hge].
      1: rewrite !nth_error_app1 by assumption; reflexivity.
      rewrite !nth_error_app2 by lia.
      destruct (r' - length abs_hd) as [|k] eqn:E; [lia | reflexivity]. }
  rewrite !nth_error_app2 by lia; rewrite Nat.sub_diag; simpl.
  destruct (Nat.eq_dec i' i) as [->|Hi]; [exfalso; apply Hne; reflexivity|].
  eapply list_update_other; eassumption.
Qed.

(*@ access *)
Lemma val_updates_disjoint (dp dp' : direct_path)(bigv v w bigv' : val) :
  vanilla.symbolic.operations.ValueOperations.val_updates dp' bigv w bigv' -> dp_applies dp bigv v -> dp_disjoint dp dp' ->
  dp_applies dp bigv' v.
Proof.
  intro Hup; revert dp v; induction Hup; intros dpx vx Happ Hd.
  1: exfalso; exact (dp_disjoint_nil_r _ Hd).
  all: inversion Happ; subst; try (exfalso; exact (dp_disjoint_nil_l _ Hd)).
  all: try (constructor; assumption).
  all: constructor; eapply IHHup; [eassumption | eapply dp_disjoint_cons; eassumption].
Qed.

(*@ access *)
Lemma state_updates_disjoint fp1 fp2 o w o' u :
  fp_disjoint fp1 fp2 -> state_updates fp2 o w o' -> fp_applies fp1 o u -> fp_applies fp1 o' u.
Proof.
  destruct fp1 as [va dp], fp2 as [va' dp'].
  intros disj up app.
  destruct app as [bigv [Hget Hdp]]; destruct up as [bigv0 [bigv' [Hget' [Hup Hset]]]]; simpl in *.
  destruct (val_addr_eq_dec va va') as [<-|Hne].
  1:{ rewrite Hget in Hget'; injection Hget' as <-.
      exists bigv'; split; [eapply state_get_va_after_set; eassumption|].
      eapply val_updates_disjoint; [exact Hup | exact Hdp |].
      unfold dp_disjoint, dp_nested; simpl; intros [Hp|Hp]; apply disj;
        [left|right]; (split; [reflexivity|exact Hp]). }
  exists bigv; split; [|exact Hdp].
  simpl; rewrite (state_set_va_other _ _ _ _ _ Hset Hne); exact Hget.
Qed.

(*@ struct *)
Lemma fp_disjoint_sym : forall (fp1 fp2 : full_path),
  fp_disjoint fp1 fp2 -> fp_disjoint fp2 fp1.
Proof.
  intros fp1 fp2 H.
  unfold fp_disjoint, fp_nested in *.
  tauto.
Qed.

(*@ access *)
Lemma state_updates_applies(fp : full_path)(o o' : state)(v : val)
  (up : state_updates fp o v o') :
  fp_applies fp o' v.
Proof.
  destruct up as [bigv [bigv' [geta [vup seta]]]].
  destruct fp; simpl in *.
  exists bigv'.
  simpl.
  split; [auto|].
  2:{
    eapply vanilla.symbolic.operations.ValueOperations.val_updates_applies; eauto.
  }
  eapply state_get_va_after_set; eauto.
Qed.

(*@ access *)
Lemma state_updates_then_applies2(fp : full_path)(o o' : state)(v : val)
  (up : state_updates fp o v o') :
  exists vp, fp_applies fp o vp.
Proof.
  destruct up as [bigv [bigv' [geta [vup seta]]]].
  destruct fp; simpl in *.
  apply vanilla.symbolic.operations.ValueOperations.val_updates_then_applies2 in vup as [vp app].
  exists vp.
  exists bigv; simpl.
  split; [assumption|].
  auto.
Qed.

(*@ access *)
Lemma dp_applies_concat(dp_out dp_in : direct_path)(v sv : val) :
  dp_applies (dp_out ++ dp_in) v sv <->
  exists vm,
    dp_applies dp_out v vm /\ dp_applies dp_in vm sv.
Proof.
  split; intros.
  1:{
    rename H into app.

    revert app.
  generalize dependent v.
  induction dp_out; simpl; intros.
  1:{
    eexists; split; [econstructor|]; auto.
  }
  inversion app; subst; clear app;
    specialize (IHdp_out _ H3) as [vm [app1 app2]]; eexists; split; try solve [eassumption]; econstructor; auto.
  }
  destruct H as [vm [app1 app2]].
  revert app2.
  induction app1; intros; simpl in *.
  1: auto.
  all: econstructor; auto.
Qed.

(** * Give-back and the abstraction rules *)

(*@ give_back *)
(*@ give_back *)
(*@ give_back *)
Lemma give_back_applies (fp : full_path)(w : val)(o : state)(v : val)(o' : state) :
  give_back fp w o v o' -> fp_applies fp o w.
Proof.
  destruct 1 as [fp w o v o' _ Hw _ | v e FR an abs_hd a_hd a_tl abs_tl _]; [exact Hw |].
  exists e; split; [| constructor]; simpl; unfold get_abs; simpl.
  rewrite nth_error_app2, Nat.sub_diag by lia; simpl.
  rewrite nth_error_app2, Nat.sub_diag by lia; reflexivity.
Qed.

(*@ give_back *)
Lemma le_to_abs_at (v : val)(anons1 anons2 : list val)(a : list region_abs)(o o' : state) :
  anons o = anons1 ++ [v] ++ anons2 ->
  SymbolicSemantics.to_abs v a ->
  o' = push_abs_all a {| frames := frames o; abs := abs o; anons := anons1 ++ anons2 |} ->
  le_sharp o o'.
Proof.
  intros Han Hto ->; destruct o as [fr an ab]; simpl in Han; subst an.
  eapply rt_trans; [apply rt_step; apply LePermAnons; apply Permutation.Permutation_sym, Permutation.Permutation_middle |].
  apply rt_step; apply LeToAbs; exact Hto.
Qed.

(*@ access *)
Lemma dp_applies_unloan (dp : direct_path)(bigv v : val)(l : loc) :
  dp_applies dp bigv (VShrLoan l v) -> dp_applies (push_back PiUnloan dp) bigv v.
Proof.
  revert bigv; induction dp as [|seg dp IH]; intros bigv H.
  1:{ inversion H; subst; unfold push_back; simpl; apply DPUnloan, DPNil. }
  unfold push_back in *; simpl.
  inversion H; subst;
    [ apply DPPair0 | apply DPPair1 | apply DPLeft | apply DPRight
    | apply (DPUnloan _ _ l0) | apply (DPUnbor _ _ l0) ];
    apply IH; assumption.
Qed.

(*@ access *)
Lemma fp_applies_unloan (fp : full_path)(o : state)(l : loc)(v : val) :
  fp_applies fp o (VShrLoan l v) -> fp_applies (push_backf PiUnloan fp) o v.
Proof.
  intros [bigv [Hva Hdp]]; exists bigv; split;
    [assumption | apply (dp_applies_unloan _ _ _ l); assumption].
Qed.

(*@ access *)
Lemma frame_set_fields (x : var)(v : val)(fr : frame)(y : val) :
  In y [locv (frame_set x v fr); inv (frame_set x v fr); retv (frame_set x v fr)] ->
  y = v \/ In y [locv fr; inv fr; retv fr].
Proof. destruct fr, x; simpl; intros [H|[H|[H|[]]]]; subst; auto. Qed.

Lemma state_set_va_vals (va : val_addr)(v : val)(o o1 : state)(x : val) :
  state_set_va va v o o1 -> In x (state_vals o1) -> x = v \/ In x (state_vals o).
Proof.
  induction 1; unfold state_vals; simpl; intro Hin.
  1:{ apply in_app_or in Hin as [Hin|Hin].
      1: right; apply in_or_app; left; assumption.
      apply in_app_or in Hin as [Hin|Hin].
      1:{ apply (list_update_In _ _ _ _ _ H) in Hin as [Heq|Hin]; [left; assumption|].
          right; apply in_or_app; right; apply in_or_app; left; assumption. }
      right; apply in_or_app; right; apply in_or_app; right; assumption. }
  1:{ apply in_app_or in Hin as [Hin|Hin].
      2:{ right; apply in_or_app; right; assumption. }
      apply in_flat_map in Hin as [fr [Hfr Hy]].
      apply (list_update_In _ _ _ _ _ H0) in Hfr as [Heq|Hfr].
      1:{ subst fr; apply frame_set_fields in Hy as [Heq|Hy]; [left; assumption|].
          right; apply in_or_app; left; apply in_flat_map; exists frame; split;
            [eapply nth_error_In; eassumption | assumption]. }
      right; apply in_or_app; left; apply in_flat_map; exists fr; split; assumption. }
  subst abs_before abs_after.
  apply in_app_or in Hin as [Hin|Hin].
  1: right; apply in_or_app; left; assumption.
  apply in_app_or in Hin as [Hin|Hin].
  1: right; apply in_or_app; right; apply in_or_app; left; assumption.
  apply in_concat in Hin as [a [Ha Hx]].
  apply in_app_or in Ha as [Ha | Ha].
  1:{ right; apply in_or_app; right; apply in_or_app; right; apply in_concat;
      exists a; split; [apply in_or_app; left; assumption | assumption]. }
  destruct Ha as [Heq | Ha].
  1:{ subst a; apply (list_update_In _ _ _ _ _ H) in Hx as [Heq|Hx];
      [left; assumption|].
      right; apply in_or_app; right; apply in_or_app; right; apply in_concat;
        exists reg_abs; split; [apply in_or_app; right; left; reflexivity | assumption]. }
  right; apply in_or_app; right; apply in_or_app; right; apply in_concat;
    exists a; split; [apply in_or_app; right; right; assumption | assumption].
Qed.

(*@ access *)
Lemma fp_applies_app (fp : full_path)(suf : direct_path)(o : state)(w sv : val) :
  fp_applies fp o w -> dp_applies suf w sv -> fp_applies (fst fp, snd fp ++ suf) o sv.
Proof.
  intros [bigv [Hget Hdp]] Hsuf; exists bigv; split; [exact Hget|].
  apply dp_applies_concat; exists w; split; assumption.
Qed.

(** A value of the written state: inside the written value, untouched by the
    write, or a node above it. *)
Lemma state_updates_applies_inv (fp : full_path)(o o' : state)(w : val)(fp0 : full_path)(sv : val) :
  state_updates fp o w o' -> fp_applies fp0 o' sv ->
  (fst fp0 = fst fp /\ exists dq', snd fp0 = snd fp ++ dq' /\ dp_applies dq' w sv) \/
  (fp_applies fp0 o sv /\ (fst fp0 <> fst fp \/ (~ dp_is_prefix (snd fp) (snd fp0) /\ ~ dp_is_prefix (snd fp0) (snd fp)))) \/
  (fst fp0 = fst fp /\ exists dp' sv0, snd fp = snd fp0 ++ dp' /\ dp' <> [] /\ fp_applies fp0 o sv0 /\
     vanilla.symbolic.operations.ValueOperations.val_updates dp' sv0 w sv).
Proof.
  intros [bigv [bigv' [Hget [Hup Hset]]]] [x [Hva Hd]].
  destruct (val_addr_eq_dec (fst fp0) (fst fp)) as [E | Hne].
  2:{ right; left; split; [|left; exact Hne].
      exists x; split; [rewrite <- (state_set_va_other _ _ _ _ _ Hset Hne); exact Hva | exact Hd]. }
  rewrite E, (state_get_va_after_set _ _ _ _ Hset) in Hva; injection Hva as <-.
  destruct (Mechanization.proofs.vanilla.symbolic.operations.ValueOperations.val_updates_sub _ _ _ _ Hup _ _ Hd)
    as [[dq' [Edq Hw']] | [[Hv [Hp1 Hp2]] | [dp' [sv0 [E' [Hne' [Hv Hup']]]]]]].
  1: left; split; [exact E | exists dq'; split; [exact Edq | exact Hw']].
  1: right; left; split; [exists bigv; split; [rewrite E; exact Hget | exact Hv] | right; split; assumption].
  right; right; split; [exact E | exists dp', sv0; split; [exact E'|]; split; [exact Hne'|]; split;
    [exists bigv; split; [rewrite E; exact Hget | exact Hv] | exact Hup']].
Qed.

(** A value of the state before the write, not below it: still there, or a
    node above the write. *)
Lemma state_vals_parts (fr : list frame)(an : list val)(ab : list region_abs)(x : val) :
  In x (state_vals {| frames := fr; anons := an; abs := ab |}) <->
  (exists f, In f fr /\ (locv f = x \/ inv f = x \/ retv f = x)) \/ In x an \/ exists a, In a ab /\ In x a.
Proof.
  unfold state_vals; simpl; rewrite !in_app_iff, in_concat, in_flat_map.
  split; intro H.
  - destruct H as [[f [Hf Hx]] | [H | H]]; [left; exists f; split; [exact Hf | simpl in Hx; tauto] | tauto | tauto].
  - destruct H as [[f [Hf Hx]] | [H | H]]; [left; exists f; split; [exact Hf | simpl; tauto] | tauto | tauto].
Qed.

Lemma push_anon_vals (o : state)(w x : val) :
  In x (state_vals (push_anon w o)) -> In x (state_vals o) \/ In x [w].
Proof.
  destruct o as [fr an ab]; unfold push_anon; rewrite !state_vals_parts; simpl; intros [H|[[H|H]|H]]; tauto.
Qed.

Lemma merge_abs_In (a0 a1 a : region_abs)(x : val) :
  SymbolicSemantics.merge_abs a0 a1 a -> In x a -> In x a0 \/ In x a1.
Proof.
  induction 1 as [a0 a1 | l t a0 a1 a _ IH | l v t a0 a1 a _ _ IH]; intro H.
  - exact (in_app_or _ _ _ H).
  - destruct (IH H); [left | right]; right; assumption.
  - destruct (IH H); [left | right; right]; assumption.
Qed.

Lemma to_abs_In (v : val)(a : list region_abs)(x : val) :
  SymbolicSemantics.to_abs v a -> In x (concat a) ->
  (exists dq, dp_applies dq v x) \/ (exists l t, x = VMutBor l (VIgnored t)).
Proof.
  induction 1 as [v _ | v v' t a HC _ IH | l t | l v | vl al vr ar _ IHl _ IHr | l t | l v va _ _ _ IH];
    intro Hin; simpl in Hin.
  - destruct Hin.
  - destruct (IH Hin) as [[dq Hd] | Hx]; [| right; exact Hx].
    left; destruct HC as [-> | ->]; [exists (PiProj 0 :: dq); apply DPLeft; exact Hd | exists (PiProj 1 :: dq); apply DPRight; exact Hd].
  - destruct Hin as [<- | []]; left; exists []; constructor.
  - destruct Hin as [<- | []]; left; exists []; constructor.
  - rewrite concat_app in Hin; apply in_app_or in Hin as [Hin | Hin].
    + destruct (IHl Hin) as [[dq Hd] | Hx]; [left; exists (PiProj 0 :: dq); apply DPPair0; exact Hd | right; exact Hx].
    + destruct (IHr Hin) as [[dq Hd] | Hx]; [left; exists (PiProj 1 :: dq); apply DPPair1; exact Hd | right; exact Hx].
  - destruct Hin as [<- | []]; left; exists []; constructor.
  - rewrite app_nil_r in Hin; destruct Hin as [<- | Hin]; [right; eexists _, _; reflexivity |].
    destruct (IH Hin) as [[dq Hd] | Hx]; [| right; exact Hx].
    left; exists (PiUnbor :: dq); apply DPUnbor; exact Hd.
Qed.

Lemma op_val_wf (o o' : state)(op0 : op)(v : val) :
  op_evals o op0 v o' -> no_bottoms v /\ no_loans v.
Proof.
  induction 1.
  - exact (conj H0 H1).
  - destruct IHop_evals1 as [Hb0 [Hm0 Hs0]]; destruct IHop_evals2 as [Hb1 [Hm1 Hs1]].
    split; [|split].
    + intros (dp & t & Hd); inversion Hd; subst; [apply Hb0 | apply Hb1]; do 2 eexists; eassumption.
    + intros (dp & l & t & Hd); inversion Hd; subst; [apply Hm0 | apply Hm1]; do 3 eexists; eassumption.
    + intros (dp & l & u & Hd); inversion Hd; subst; [apply Hs0 | apply Hs1]; do 3 eexists; eassumption.
  - destruct IHop_evals as [Hb [Hm Hs]]; split; [|split].
    + intros (dp & t0 & Hd); inversion Hd; subst; apply Hb; do 2 eexists; eassumption.
    + intros (dp & l & t0 & Hd); inversion Hd; subst; apply Hm; do 3 eexists; eassumption.
    + intros (dp & l & u & Hd); inversion Hd; subst; apply Hs; do 3 eexists; eassumption.
  - destruct IHop_evals as [Hb [Hm Hs]]; split; [|split].
    + intros (dp & t0 & Hd); inversion Hd; subst; apply Hb; do 2 eexists; eassumption.
    + intros (dp & l & t0 & Hd); inversion Hd; subst; apply Hm; do 3 eexists; eassumption.
    + intros (dp & l & u & Hd); inversion Hd; subst; apply Hs; do 3 eexists; eassumption.
  - split; [|split].
    + intros (dp & t & Hd); inversion Hd.
    + intros (dp & l & t & Hd); inversion Hd.
    + intros (dp & l & u & Hd); inversion Hd.
Qed.

Lemma rv_val_wf (o o' : state)(r : rv)(v : val) :
  rv_evals o r v o' -> no_bottoms v /\ no_loans v.
Proof.
  intro H; destruct H as [o1 op1 v1 o2 Hop | o1 o2 p v1 l Hrw Hnb2 Hnl2 Hfr | o1 o2 p pi v1 l Hread Hnb2 Hnml Hsb].
  - exact (op_val_wf _ _ _ _ Hop).
  - split; [|split].
    + intros (dp & t & Hd); inversion Hd; subst; apply Hnb2; do 2 eexists; eassumption.
    + intros (dp & l0 & t & Hd); inversion Hd; subst; apply (proj1 Hnl2); do 3 eexists; eassumption.
    + intros (dp & l0 & u & Hd); inversion Hd; subst; apply (proj2 Hnl2); do 3 eexists; eassumption.
  - split; [|split].
    + intros (dp & t & Hd); inversion Hd.
    + intros (dp & l0 & t & Hd); inversion Hd.
    + intros (dp & l0 & u & Hd); inversion Hd.
Qed.

Definition state_set_fun (va : val_addr)(v : val)(o : state) : state :=
  match va with
  | Inframes n x =>
    match nth_error (frames o) n with
    | Some f => {| frames := list_set n (frame_set x v f) (frames o); anons := anons o; abs := abs o |}
    | None => o
    end
  | Inanons n => {| frames := frames o; anons := list_set n v (anons o); abs := abs o |}
  | InAbs r i =>
    match nth_error (abs o) r with
    | Some a => {| frames := frames o; anons := anons o; abs := list_set r (list_set i v a) (abs o) |}
    | None => o
    end
  end.

(*@ struct *)
Lemma state_set_va_fun (va : val_addr)(v : val)(o o' : state) :
  state_set_va va v o o' -> o' = state_set_fun va v o.
Proof.
  intro H; inversion H; subst; simpl.
  - rewrite (list_update_list_set _ _ _ _ H0); reflexivity.
  - match goal with Hn : nth_error _ _ = Some _ |- _ => rewrite Hn end.
    rewrite (list_update_list_set _ _ _ _ H1); reflexivity.
  - match goal with x := _ |- _ => unfold x in *; clear x end.
    match goal with x := _ |- _ => unfold x in *; clear x end.
    rewrite nth_error_app2, Nat.sub_diag by lia; simpl.
    rewrite (list_update_list_set _ _ _ _ H0), list_set_app; reflexivity.
Qed.

(*@ struct *)
Lemma state_set_fun_va (va : val_addr)(v : val)(o : state) :
  state_get_va va o <> None -> state_set_va va v o (state_set_fun va v o).
Proof.
  destruct o as [fr an ab]; destruct va as [n x | n | r i]; simpl; intro Hd.
  - destruct (nth_error fr n) as [f|] eqn:Hf; [| exfalso; exact (Hd eq_refl)].
    eapply StateSetFrames; [exact Hf | exact (list_set_update _ _ _ _ Hf)].
  - destruct (nth_error an n) as [a0|] eqn:E; [| exfalso; exact (Hd eq_refl)].
    apply StateSetAnon; exact (list_set_update _ _ _ _ E).
  - unfold get_abs in Hd; simpl in Hd.
    destruct (nth_error ab r) as [a|] eqn:Ha; [| exfalso; exact (Hd eq_refl)].
    destruct (nth_error_split _ _ Ha) as [hd [tl [-> Hlen]]].
    rewrite <- Hlen, list_set_app.
    change (hd ++ a :: tl) with (hd ++ [a] ++ tl); change (hd ++ list_set i v a :: tl) with (hd ++ [list_set i v a] ++ tl).
    destruct (nth_error a i) as [a0|] eqn:E; [| exfalso; exact (Hd eq_refl)].
    apply StateSetAbs; exact (list_set_update _ _ _ _ E).
Qed.

(*@ struct *)
Lemma frame_set_set_same (x : var)(a b : val)(f : frame) : frame_set x a (frame_set x b f) = frame_set x a f.
Proof. destruct x; reflexivity. Qed.

(*@ struct *)
Lemma state_set_fun_same (va : val_addr)(a b : val)(o : state) :
  state_get_va va o <> None -> state_set_fun va a (state_set_fun va b o) = state_set_fun va a o.
Proof.
  destruct o as [fr an ab]; destruct va as [n x | n | r i]; simpl; intro Hd.
  - destruct (nth_error fr n) as [f|] eqn:Hf; [| exfalso; exact (Hd eq_refl)]; cbn [frames anons abs].
    rewrite (nth_error_list_set n _ fr ltac:(rewrite Hf; discriminate)).
    rewrite list_set_set_same, frame_set_set_same; reflexivity.
  - rewrite list_set_set_same; reflexivity.
  - unfold get_abs in Hd; simpl in Hd.
    destruct (nth_error ab r) as [a0|] eqn:Ha; [| exfalso; exact (Hd eq_refl)]; cbn [frames anons abs].
    rewrite (nth_error_list_set r _ ab ltac:(rewrite Ha; discriminate)).
    rewrite !list_set_set_same; reflexivity.
Qed.

(*@ access *)
Lemma frame_set_comm (x y : var)(v w : val)(f : frame) :
  y <> x -> frame_set x v (frame_set y w f) = frame_set y w (frame_set x v f).
Proof. destruct x, y; simpl; congruence. Qed.

(*@ struct *)
Lemma state_set_fun_comm (va1 va2 : val_addr)(b1 b2 : val)(o : state) :
  va1 <> va2 -> state_get_va va1 o <> None -> state_get_va va2 o <> None ->
  state_set_fun va1 b1 (state_set_fun va2 b2 o) = state_set_fun va2 b2 (state_set_fun va1 b1 o).
Proof.
  destruct o as [fr an ab]; destruct va1 as [n1 x1 | n1 | r1 i1], va2 as [n2 x2 | n2 | r2 i2];
    intros Hne Hd1 Hd2; simpl in *; unfold get_abs in *; simpl in *;
    repeat match goal with H : nth_error _ _ = Some _ |- _ => idtac end.
  - destruct (nth_error fr n1) as [f1|] eqn:Hf1; [| exfalso; exact (Hd1 eq_refl)].
    destruct (nth_error fr n2) as [f2|] eqn:Hf2; [| exfalso; exact (Hd2 eq_refl)].
    destruct (Nat.eq_dec n1 n2) as [<- | Hn]; cbn [frames anons abs].
    + rewrite Hf1 in Hf2; injection Hf2 as <-.
      rewrite !(nth_error_list_set n1 _ fr ltac:(rewrite Hf1; discriminate)).
      rewrite !list_set_set_same, frame_set_comm; [reflexivity | congruence].
    + rewrite (nth_error_list_set_other _ _ _ _ Hn), Hf1,
        (nth_error_list_set_other _ _ _ _ (fun E => Hn (eq_sym E))), Hf2.
      rewrite (list_set_comm _ _ _ _ _ (fun E => Hn (eq_sym E))); reflexivity.
  - destruct (nth_error fr n1) as [f1|] eqn:Hf1; [| exfalso; exact (Hd1 eq_refl)]; cbn [frames anons abs];
    repeat match goal with H : nth_error _ _ = Some _ |- _ => rewrite H end; reflexivity.
  - destruct (nth_error fr n1) as [f1|] eqn:Hf1; [| exfalso; exact (Hd1 eq_refl)].
    destruct (nth_error ab r2) as [a2|] eqn:Ha2; [| exfalso; exact (Hd2 eq_refl)]; cbn [frames anons abs];
    repeat match goal with H : nth_error _ _ = Some _ |- _ => rewrite H end; reflexivity.
  - destruct (nth_error fr n2) as [f2|] eqn:Hf2; [| exfalso; exact (Hd2 eq_refl)]; cbn [frames anons abs];
    repeat match goal with H : nth_error _ _ = Some _ |- _ => rewrite H end; reflexivity.
  - cbn [frames anons abs]; rewrite (list_set_comm _ _ _ _ _ (fun E => Hne (f_equal Inanons (eq_sym E)))); reflexivity.
  - destruct (nth_error ab r2) as [a2|] eqn:Ha2; [| exfalso; exact (Hd2 eq_refl)]; cbn [frames anons abs];
    repeat match goal with H : nth_error _ _ = Some _ |- _ => rewrite H end; reflexivity.
  - destruct (nth_error ab r1) as [a1|] eqn:Ha1; [| exfalso; exact (Hd1 eq_refl)].
    destruct (nth_error fr n2) as [f2|] eqn:Hf2; [| exfalso; exact (Hd2 eq_refl)]; cbn [frames anons abs];
    repeat match goal with H : nth_error _ _ = Some _ |- _ => rewrite H end; reflexivity.
  - destruct (nth_error ab r1) as [a1|] eqn:Ha1; [| exfalso; exact (Hd1 eq_refl)]; cbn [frames anons abs];
    repeat match goal with H : nth_error _ _ = Some _ |- _ => rewrite H end; reflexivity.
  - destruct (nth_error ab r1) as [a1|] eqn:Ha1; [| exfalso; exact (Hd1 eq_refl)].
    destruct (nth_error ab r2) as [a2|] eqn:Ha2; [| exfalso; exact (Hd2 eq_refl)].
    destruct (Nat.eq_dec r1 r2) as [<- | Hr]; cbn [frames anons abs].
    + rewrite Ha1 in Ha2; injection Ha2 as <-.
      rewrite !(nth_error_list_set r1 _ ab ltac:(rewrite Ha1; discriminate)).
      rewrite !list_set_set_same, list_set_comm; [reflexivity | congruence].
    + rewrite (nth_error_list_set_other _ _ _ _ Hr), Ha1,
        (nth_error_list_set_other _ _ _ _ (fun E => Hr (eq_sym E))), Ha2.
      rewrite (list_set_comm _ _ _ _ _ (fun E => Hr (eq_sym E))); reflexivity.
Qed.

Definition end_mut_bor (o o2 : state) : Prop :=
  exists o1 fp owner l v t, ~ fp_inside_borrowed_val fp /\ ~ fp_inside_region_abs fp /\
    fp_applies fp o (VMutBor l v) /\ no_loans v /\
    state_updates fp o (VBot (TRef TMut (ty_of v))) o1 /\ give_back owner (VMutLoan l t) o1 v o2 /\ val_ty v t.

(** An address map [h] on value addresses, extended to full paths. *)
Definition afp (h : val_addr -> val_addr)(fp : full_path) : full_path := (h (fst fp), snd fp).

(** ** Pushing onto a state *)
Section Shift.
Variable push : state -> state.
Variable h : val_addr -> val_addr.
Hypothesis sh_get : forall va o, state_get_va (h va) (push o) = state_get_va va o.
Hypothesis sh_set : forall va w o o', state_set_va va w o o' -> state_set_va (h va) w (push o) (push o').
Hypothesis sh_inj : forall a b, h a = h b -> a = b.

(*@ congr push *)
Lemma shift_applies (fp : full_path)(o : state)(v : val) :
  fp_applies fp o v -> fp_applies (afp h fp) (push o) v.
Proof. intros [b [Hb Hd]]; exists b; split; [simpl; rewrite sh_get; exact Hb | exact Hd]. Qed.

End Shift.

Definition abs_shift (va : val_addr) : val_addr :=
  match va with InAbs r i => InAbs (S r) i | _ => va end.

(*@ congr push *)
Lemma push_abs_get (C : region_abs)(va : val_addr)(o : state) :
  state_get_va (abs_shift va) (push_abs C o) = state_get_va va o.
Proof. destruct va; reflexivity. Qed.

(*@ congr push *)
Lemma push_abs_applies (C : region_abs)(fp : full_path)(o : state)(u : val) :
  fp_applies fp o u -> fp_applies (afp abs_shift fp) (push_abs C o) u.
Proof. exact (shift_applies _ _ (push_abs_get C) fp o u). Qed.

(*@ struct *)
Lemma state_set_fun_self (va : val_addr)(b : val)(o : state) :
  state_get_va va o = Some b -> state_set_fun va b o = o.
Proof.
  destruct o as [fr an ab]; destruct va as [n x | n | r i]; simpl; unfold get_abs; simpl; intro Hb.
  - destruct (nth_error fr n) as [f|] eqn:Hf; [| discriminate].
    injection Hb as <-; destruct f; destruct x; simpl; rewrite (list_set_self _ _ _ Hf); reflexivity.
  - rewrite (list_set_self _ _ _ Hb); reflexivity.
  - destruct (nth_error ab r) as [a|] eqn:Ha; [| discriminate].
    rewrite (list_set_self i b a Hb).
    exact (f_equal (fun l => {| frames := fr; anons := an; abs := l |}) (list_set_self r a ab Ha)).
Qed.

(** * Writes as functions *)

(** The node at [d] becomes [f] of itself. *)
Fixpoint val_map (d : direct_path) (f : val -> val) (v : val) : val :=
  match d with
  | [] => f v
  | seg :: d' =>
      match seg, v with
      | PiProj 0, VPair a b => VPair (val_map d' f a) b
      | PiProj 1, VPair a b => VPair a (val_map d' f b)
      | PiProj 0, VLeft a t => VLeft (val_map d' f a) t
      | PiProj 1, VRight t a => VRight t (val_map d' f a)
      | PiUnloan, VShrLoan l a => VShrLoan l (val_map d' f a)
      | PiUnbor, VMutBor l a => VMutBor l (val_map d' f a)
      | _, _ => v
      end
  end.

Definition val_set (d : direct_path) (v w : val) : val := val_map d (fun _ => w) v.

Lemma val_map_applies d v u f : dp_applies d v u -> dp_applies d (val_map d f v) (f u).
Proof. induction 1; simpl; constructor; assumption. Qed.

Lemma val_map_ext d f g v : (forall x, f x = g x) -> val_map d f v = val_map d g v.
Proof.
  revert v; induction d as [| seg d IH]; intros v E; simpl; [apply E |].
  destruct seg as [| [| [| n]] |], v; try reflexivity; f_equal; apply IH; exact E.
Qed.

Lemma val_map_at d v u f : dp_applies d v u -> val_map d f v = val_map d (fun _ => f u) v.
Proof. induction 1; simpl; try reflexivity; f_equal; exact IHdp_applies. Qed.

Lemma val_map_app d s f v : val_map (d ++ s) f v = val_map d (val_map s f) v.
Proof.
  revert v; induction d as [| seg d IH]; intro v; [reflexivity |].
  destruct seg as [| [| [| n]] |], v; simpl; try reflexivity; f_equal; apply IH.
Qed.

Lemma val_map_comp d f g v : val_map d f (val_map d g v) = val_map d (fun x => f (g x)) v.
Proof.
  revert v; induction d as [| seg d IH]; intro v; [reflexivity |].
  destruct seg as [| [| [| n]] |], v; simpl; try reflexivity; f_equal; apply IH.
Qed.

Lemma val_map_disjoint_applies d d' f v u :
  dp_disjoint d d' -> dp_applies d' v u -> dp_applies d' (val_map d f v) u.
Proof.
  intros Hd H; revert d Hd; induction H as [v | v0 v1 v dp Hv IH | v0 v1 v dp Hv IH | v0 v t dp Hv IH
                                         | v0 v t dp Hv IH | v0 v l dp Hv IH | v0 v l dp Hv IH];
    intros d Hd; [exfalso; exact (dp_disjoint_nil_r _ Hd) | ..].
  all: destruct d as [| s d]; [exfalso; exact (dp_disjoint_nil_l _ Hd) |].
  all: destruct (dp_segment_eq_dec s (PiProj 0)) as [-> | Hs0];
    [| destruct (dp_segment_eq_dec s (PiProj 1)) as [-> | Hs1];
       [| destruct (dp_segment_eq_dec s PiUnloan) as [-> | Hs2];
          [| destruct (dp_segment_eq_dec s PiUnbor) as [-> | Hs3]]]].
  all: try (simpl; constructor; apply IH; exact (dp_disjoint_cons _ _ _ Hd)).
  all: try (simpl; econstructor; eassumption).
  all: destruct s as [| [| [| n]] |]; try congruence; simpl; econstructor; eassumption.
Qed.

Lemma val_map_comm d1 d2 f g v :
  dp_disjoint d1 d2 -> val_map d1 f (val_map d2 g v) = val_map d2 g (val_map d1 f v).
Proof.
  revert d2 v; induction d1 as [| s1 d1 IH]; intros d2 v Hd; [exfalso; exact (dp_disjoint_nil_l _ Hd) |].
  destruct d2 as [| s2 d2]; [exfalso; exact (dp_disjoint_nil_r _ Hd) |].
  destruct (dp_segment_eq_dec s1 s2) as [<- | Hs].
  - pose proof (dp_disjoint_cons _ _ _ Hd) as Hd'.
    destruct s1 as [| [| [| n]] |], v; simpl; try reflexivity; f_equal; apply IH; exact Hd'.
  - destruct s1 as [| [| [| n]] |], s2 as [| [| [| n']] |], v; simpl; try reflexivity; congruence.
Qed.

Lemma val_map_below d s v u f x :
  dp_applies d v u -> dp_applies (d ++ s) (val_map d f v) x -> dp_applies s (f u) x.
Proof.
  intros H Hx; apply dp_applies_concat in Hx as (y & Hy & Hs).
  rewrite (dp_applies_det _ _ _ _ Hy (val_map_applies _ _ _ f H)) in Hs; exact Hs.
Qed.

Lemma val_updates_set d v w v' :
  vanilla.symbolic.operations.ValueOperations.val_updates d v w v' <-> (exists u, dp_applies d v u /\ ty_of w = ty_of u) /\ v' = val_set d v w.
Proof.
  unfold val_set; split.
  - induction 1; simpl.
    1: split; [exists v; split; [constructor | exact H] | reflexivity].
    all: destruct IHval_updates as [[u [Hd Ht]] E]; split; [exists u; split; [| exact Ht] | subst; reflexivity].
    all: constructor; exact Hd.
  - intros [[u [Hd Ht]] ->]; revert w Ht; induction Hd; intros w Ht; simpl.
    1: constructor; exact Ht.
    all: constructor; apply IHHd; exact Ht.
Qed.

Lemma val_set_ty d v u w : dp_applies d v u -> ty_of w = ty_of u -> ty_of (val_set d v w) = ty_of v.
Proof.
  intros Hd Ht; apply (vanilla.symbolic.operations.ValueOperations.val_updates_ty d v w).
  apply val_updates_set; split; [exists u; split; assumption | reflexivity].
Qed.

(** What a node is apart from its children. *)
Definition node_shape (v : val) : val :=
  match v with
  | VPair _ _ => VPair VUnit VUnit
  | VLeft _ t => VLeft VUnit t
  | VRight t _ => VRight t VUnit
  | VShrLoan l _ => VShrLoan l VUnit
  | VMutBor l a => VMutBor l (VBot (ty_of a))
  | _ => v
  end.

Lemma val_map_ty d v u f : dp_applies d v u -> ty_of (f u) = ty_of u -> ty_of (val_map d f v) = ty_of v.
Proof. intros H E; rewrite (val_map_at _ _ _ f H); exact (val_set_ty _ _ _ _ H E). Qed.

Lemma node_shape_map seg s f v u :
  dp_applies (seg :: s) v u -> ty_of (f u) = ty_of u -> node_shape (val_map (seg :: s) f v) = node_shape v.
Proof.
  intros H E; inversion H as [| ? ? ? ? Hd | ? ? ? ? Hd | ? ? ? ? Hd | ? ? ? ? Hd | ? ? ? ? Hd | ? ? l ? Hd]; subst; try reflexivity.
  simpl; rewrite (val_map_ty _ _ _ _ Hd E); reflexivity.
Qed.

Lemma val_map_id d v : val_map d (fun x => x) v = v.
Proof.
  revert v; induction d as [| seg d IH]; intro v; [reflexivity |].
  destruct seg as [| [| [| n]] |], v; simpl; rewrite ?IH; reflexivity.
Qed.

Lemma val_set_self d v u : dp_applies d v u -> val_set d v u = v.
Proof. intro H; unfold val_set; rewrite <- (val_map_at _ _ _ (fun x => x) H); apply val_map_id. Qed.

(** ** On states *)

Definition state_map (fp : full_path) (f : val -> val) (o : state) : state :=
  match state_get_va (fst fp) o with
  | Some r => state_set_fun (fst fp) (val_map (snd fp) f r) o
  | None => o
  end.

Definition state_write (fp : full_path) (o : state) (w : val) : state := state_map fp (fun _ => w) o.

Lemma state_set_fun_get va r o : state_get_va va o <> None -> state_get_va va (state_set_fun va r o) = Some r.
Proof. intro H; exact (state_get_va_after_set _ _ _ _ (state_set_fun_va _ r _ H)). Qed.

Lemma state_set_fun_get_other va va' r o :
  state_get_va va o <> None -> va' <> va -> state_get_va va' (state_set_fun va r o) = state_get_va va' o.
Proof. intros H Hne; exact (state_set_va_other _ _ _ _ _ (state_set_fun_va _ r _ H) Hne). Qed.

Lemma state_updates_write fp o w o' :
  state_updates fp o w o' <-> (exists u, fp_applies fp o u /\ ty_of w = ty_of u) /\ o' = state_write fp o w.
Proof.
  unfold state_write, state_map; split.
  - intros (r & r' & Hg & Hv & Hs); apply val_updates_set in Hv as [[u [Hd Ht]] ->].
    split; [exists u; split; [exists r; split; assumption | exact Ht] |].
    rewrite Hg; exact (state_set_va_fun _ _ _ _ Hs).
  - intros [[u [[r [Hg Hd]] Ht]] ->]; rewrite Hg.
    exists r, (val_set (snd fp) r w); split; [exact Hg |]; split.
    + apply val_updates_set; split; [exists u; split; assumption | reflexivity].
    + apply state_set_fun_va; rewrite Hg; discriminate.
Qed.

Lemma state_write_root va d o r w :
  state_get_va va o = Some r -> state_write (va, d) o w = state_set_fun va (val_set d r w) o.
Proof. intro Hg; unfold state_write, state_map; cbn [fst snd]; rewrite Hg; reflexivity. Qed.

Lemma state_map_get_same va d o r f :
  state_get_va va o = Some r -> state_get_va va (state_map (va, d) f o) = Some (val_map d f r).
Proof. intro Hg; unfold state_map; simpl; rewrite Hg; apply state_set_fun_get; rewrite Hg; discriminate. Qed.

Lemma state_map_get_other fp va o f : va <> fst fp -> state_get_va va (state_map fp f o) = state_get_va va o.
Proof.
  intro Hne; unfold state_map; destruct (state_get_va (fst fp) o) eqn:Hg; [| reflexivity].
  apply state_set_fun_get_other; [rewrite Hg; discriminate | exact Hne].
Qed.

Lemma state_map_applies fp o u f : fp_applies fp o u -> fp_applies fp (state_map fp f o) (f u).
Proof.
  destruct fp as [va d]; intros [r [Hg Hd]]; exists (val_map d f r); split;
    [exact (state_map_get_same _ _ _ _ _ Hg) | exact (val_map_applies _ _ _ _ Hd)].
Qed.

Lemma state_write_applies fp o u w : fp_applies fp o u -> fp_applies fp (state_write fp o w) w.
Proof. exact (state_map_applies fp o u (fun _ => w)). Qed.

Lemma state_map_at fp o u f : fp_applies fp o u -> state_map fp f o = state_write fp o (f u).
Proof.
  destruct fp as [va d]; intros [r [Hg Hd]]; unfold state_write, state_map; simpl in *; rewrite Hg.
  rewrite (val_map_at _ _ _ f Hd); reflexivity.
Qed.

Lemma state_write_self fp o u : fp_applies fp o u -> state_write fp o u = o.
Proof.
  destruct fp as [va d]; intros [r [Hg Hd]]; simpl in *.
  rewrite (state_write_root _ _ _ _ _ Hg), (val_set_self _ _ _ Hd); exact (state_set_fun_self _ _ _ Hg).
Qed.

Lemma fp_disjoint_dp va a b : fp_disjoint (va, a) (va, b) -> dp_disjoint a b.
Proof. intros H [Hp|Hp]; apply H; [left|right]; split; [reflexivity | exact Hp | reflexivity | exact Hp]. Qed.

Lemma state_map_disjoint_applies p q o u f :
  fp_disjoint p q -> fp_applies q o u -> fp_applies q (state_map p f o) u.
Proof.
  destruct p as [va d], q as [va' d']; intros Hd [r [Hg Hr]]; simpl in *.
  destruct (val_addr_eq_dec va' va) as [-> | Hne].
  - exists (val_map d f r); split; [exact (state_map_get_same _ _ _ _ _ Hg) |].
    exact (val_map_disjoint_applies _ _ _ _ _ (fp_disjoint_dp _ _ _ Hd) Hr).
  - exists r; split; [| exact Hr]; cbn [fst]; rewrite (state_map_get_other (va, d) va' o f Hne); exact Hg.
Qed.

Lemma state_map_comm p q o f g :
  fp_disjoint p q -> state_map p f (state_map q g o) = state_map q g (state_map p f o).
Proof.
  destruct p as [va d], q as [va' d']; intro Hd; unfold state_map; simpl.
  destruct (val_addr_eq_dec va va') as [<- | Hne].
  - destruct (state_get_va va o) as [r|] eqn:Hg; [| rewrite Hg; reflexivity].
    rewrite !state_set_fun_get by (rewrite Hg; discriminate).
    rewrite !state_set_fun_same by (rewrite Hg; discriminate).
    rewrite val_map_comm by exact (fp_disjoint_dp _ _ _ Hd); reflexivity.
  - destruct (state_get_va va o) as [r|] eqn:Hg, (state_get_va va' o) as [r'|] eqn:Hg';
      rewrite ?state_set_fun_get_other by (try rewrite Hg; try rewrite Hg'; congruence);
      rewrite ?Hg, ?Hg'; try reflexivity.
    apply state_set_fun_comm; [exact Hne | rewrite Hg; discriminate | rewrite Hg'; discriminate].
Qed.

Lemma state_map_app va d s f o : state_map (va, d ++ s) f o = state_map (va, d) (val_map s f) o.
Proof. unfold state_map; simpl; destruct (state_get_va va o); [rewrite val_map_app |]; reflexivity. Qed.

Lemma state_map_comp fp f g o : state_map fp f (state_map fp g o) = state_map fp (fun x => f (g x)) o.
Proof.
  unfold state_map; destruct (state_get_va (fst fp) o) as [r|] eqn:Hg; [| rewrite Hg; reflexivity].
  rewrite state_set_fun_get by (rewrite Hg; discriminate).
  rewrite state_set_fun_same by (rewrite Hg; discriminate); rewrite val_map_comp; reflexivity.
Qed.

Lemma state_map_below va d s o r f x :
  fp_applies (va, d) o r -> fp_applies (va, d ++ s) (state_map (va, d) f o) x -> dp_applies s (f r) x.
Proof.
  intros [big [Hg Hd]] [big' [Hg' Hd']]; simpl in *.
  rewrite (state_map_get_same _ _ _ _ _ Hg) in Hg'; injection Hg' as <-.
  exact (val_map_below _ _ _ _ _ _ Hd Hd').
Qed.

Lemma state_map_node va p seg s o n u f :
  fp_applies (va, p) o n -> dp_applies (seg :: s) n u -> ty_of (f u) = ty_of u ->
  exists n', fp_applies (va, p) (state_map (va, p ++ seg :: s) f o) n' /\ node_shape n' = node_shape n.
Proof.
  intros H Hu E; rewrite state_map_app; exists (val_map (seg :: s) f n); split;
    [exact (state_map_applies _ _ _ _ H) | exact (node_shape_map _ _ _ _ _ Hu E)].
Qed.

Lemma state_map_parts fp o f :
  (forall n x, fst fp <> Inframes n x) -> frames (state_map fp f o) = frames o.
Proof.
  intro H; unfold state_map; destruct (state_get_va (fst fp) o); [| reflexivity].
  destruct (fst fp) as [n x | n | r i]; simpl; [exfalso; exact (H n x eq_refl) | reflexivity |].
  destruct (nth_error (abs o) r); reflexivity.
Qed.

Lemma state_map_frames_parts n x d o f :
  anons (state_map (Inframes n x, d) f o) = anons o /\ abs (state_map (Inframes n x, d) f o) = abs o.
Proof.
  unfold state_map; simpl; destruct (option_map (frame_get x) (nth_error (frames o) n)); [| split; reflexivity].
  destruct (nth_error (frames o) n); split; reflexivity.
Qed.

Lemma state_write_write fp o w1 w2 : state_write fp (state_write fp o w1) w2 = state_write fp o w2.
Proof. unfold state_write; rewrite state_map_comp; reflexivity. Qed.

Lemma state_write_comm p q o w1 w2 :
  fp_disjoint p q -> state_write p (state_write q o w2) w1 = state_write q (state_write p o w1) w2.
Proof. intro H; unfold state_write; apply state_map_comm, H. Qed.

Lemma state_write_nest va d s o r w :
  fp_applies (va, d) o r -> state_write (va, d ++ s) o w = state_write (va, d) o (val_set s r w).
Proof. intro H; unfold state_write at 1; rewrite state_map_app, (state_map_at _ _ _ _ H); reflexivity. Qed.

Lemma fp_applies_below va d s o r v : fp_applies (va, d) o r -> fp_applies (va, d ++ s) o v -> dp_applies s r v.
Proof.
  intros [b [Hg Hd]] [b' [Hg' Hd']]; simpl in *; rewrite Hg in Hg'; injection Hg' as <-.
  apply dp_applies_concat in Hd' as (w & Hw & Hs); rewrite (dp_applies_det _ _ _ _ Hw Hd) in Hs; exact Hs.
Qed.

Lemma state_map_ext fp f g o : (forall x, f x = g x) -> state_map fp f o = state_map fp g o.
Proof. intro E; unfold state_map; destruct (state_get_va (fst fp) o); [rewrite (val_map_ext _ _ _ _ E) |]; reflexivity. Qed.

Lemma fp_disjoint_push pi seg fq : fp_disjoint pi fq -> fp_disjoint (push_backf seg pi) fq.
Proof.
  intros H [[E [s Es]] | [E [s Es]]]; apply H; unfold push_backf, push_back in E, Es; cbn [fst snd] in E, Es.
  - left; split; [exact E | exists ([seg] ++ s); rewrite app_assoc; exact Es].
  - induction s as [| x s _] using rev_ind.
    + left; split; [symmetry; exact E | exists [seg]; rewrite app_nil_r in Es; symmetry; exact Es].
    + rewrite app_assoc in Es; apply app_inj_tail in Es as [Es _]; right; split; [exact E | exists s; exact Es].
Qed.

Lemma fp_sibling_disjoint va' d' seg s0 dq : seg <> s0 -> fp_disjoint (va', d' ++ [seg]) (va', d' ++ s0 :: dq).
Proof.
  intros Hne [[_ [s Es]] | [_ [s Es]]]; cbn [snd] in Es; rewrite <- app_assoc in Es; apply app_inv_head in Es; simpl in Es;
    injection Es; intros; congruence.
Qed.

Lemma val_updates_nil u w x : vanilla.symbolic.operations.ValueOperations.val_updates [] u w x -> x = w.
Proof. intro H; inversion H; reflexivity. Qed.

Lemma val_updates_loan_in s dq vl w k u : vanilla.symbolic.operations.ValueOperations.val_updates (s :: dq) vl w (VShrLoan k u) -> exists u', vl = VShrLoan k u'.
Proof. intro H; inversion H; subst; eexists; reflexivity. Qed.

Lemma val_updates_loan_out s dq k u w vr : vanilla.symbolic.operations.ValueOperations.val_updates (s :: dq) (VShrLoan k u) w vr -> exists u', vr = VShrLoan k u'.
Proof. intro H; inversion H; subst; eexists; reflexivity. Qed.

(** * Frame counts along [le_sharp] *)

Lemma state_set_va_frames_length (va : val_addr)(v : val)(o o' : state) :
  state_set_va va v o o' -> List.length (frames o') = List.length (frames o).
Proof.
  intro H; rewrite (state_set_va_fun _ _ _ _ H); destruct o as [fr an ab], va as [n x | n | r i]; simpl;
    [destruct (nth_error fr n); simpl; [apply length_list_set | reflexivity] | reflexivity |].
  destruct (nth_error ab r); reflexivity.
Qed.

Lemma state_updates_frames_length (fp : full_path)(o : state)(w : val)(o' : state) :
  state_updates fp o w o' -> List.length (frames o') = List.length (frames o).
Proof. intros [bigv [bigv' [_ [_ Hset]]]]; eapply state_set_va_frames_length; exact Hset. Qed.

Lemma replace_values_at_frames_length (fps : list full_path)(vs vs' : list val)(o o' : state) :
  replace_values_at fps vs vs' o o' -> List.length (frames o') = List.length (frames o).
Proof.
  induction 1 as [|fps vals vals' fp val val' o o' o'' Hrep IH Happ Hup]; [reflexivity|].
  rewrite (state_updates_frames_length _ _ _ _ Hup); exact IH.
Qed.

Lemma give_back_frames_length (fp : full_path)(w : val)(o : state)(v : val)(o' : state) :
  give_back fp w o v o' -> List.length (frames o') = List.length (frames o).
Proof.
  intro H; inversion H; subst; [eapply state_updates_frames_length; eassumption | reflexivity].
Qed.

Lemma le1_preserves_frames_count (ol or : state)(le : le1 ol or) :
  List.length (frames ol) = List.length (frames or).
Proof.
  destruct le; simpl; subst; simpl; try reflexivity.
  all: try (symmetry; eapply state_updates_frames_length; eassumption).
  all: try (symmetry; eapply give_back_frames_length; eassumption).
  all: try (match goal with H : replace_values _ _ _ _ |- _ =>
              destruct H as [fps H]; symmetry; eapply replace_values_at_frames_length; exact H end).
  all: unfold relabel_state, map_state; simpl; rewrite length_map; reflexivity.
Qed.

Lemma le_preserves_frames_count (ol or : state)(le : le_sharp ol or) :
  List.length (frames ol) = List.length (frames or).
Proof.
  induction le; [apply le1_preserves_frames_count; assumption | reflexivity | etransitivity; eassumption].
Qed.

Lemma relabel_val_ty (l l' : loc)(v : val) : ty_of (relabel_val l l' v) = ty_of v.
Proof. induction v; simpl; congruence. Qed.

Definition relabel_node (l : loc) (u : val) : val :=
  match u with
  | VMutBor _ a => VMutBor l a
  | _ => u
  end.

Lemma relabel_node_map l seg s f u :
  val_map (seg :: s) f (relabel_node l u) = relabel_node l (val_map (seg :: s) f u).
Proof. destruct u; destruct seg as [| [| [| n]] |]; reflexivity. Qed.

Lemma relabel_node_applies_any l seg s u w :
  dp_applies (seg :: s) (relabel_node l u) w <-> dp_applies (seg :: s) u w.
Proof.
  destruct u; simpl; try reflexivity.
  split; intro H; inversion H; subst; constructor; assumption.
Qed.

Lemma unit_states_in o R : In o (unit_states R) -> In (Finished RUnit o) R.
Proof.
  unfold unit_states; rewrite in_flat_map; intros [[| [] o'] [Hin Ho]]; simpl in Ho; try contradiction.
  destruct Ho as [<- | []]; exact Hin.
Qed.

(** * Runs *)

Scheme stmt_evals_mut := Induction for stmt_evals Sort Prop
  with stmt_evals_lifted_mut := Induction for stmt_evals_lifted Sort Prop.

(** Induction on [stmt_evals] for a fixed program, one case per rule.  The
    [ESeq] case receives the induction hypothesis of every continuation
    derivation as a [Forall2], which the generated scheme keeps inside
    [stmt_evals_lifted]. *)
(*@ struct *)
Theorem stmt_evals_easy_induction
  (P : forall (s : state) (s0 : stmt) (n : nat) (s1 : list stmt_res), Prop)
  (pr : program)
  (f : forall (o : state)  (s : stmt),
  P o s 0 ([NoFuel]))
  (f0 : forall (o : state)  (n : nat),
  P o SRet (n + 1) ([(Finished RRet o)]))
  (f1 : forall (o : state) (n : nat) ,
  P o SPanic (n + 1) ([(Finished RPanic o)]))
  (f2 : forall (o0 : state)  (o1 : state) (s : stmt) (res : list stmt_res)
  (n : nat) (e : env_reorg o0 o1) (s0 : stmt_evals pr o1 s (n + 1) res),
  P o1 s (n + 1) res -> P o0 s (n + 1) res)
  (f3 : forall  (o : state) (s0 s1 : stmt) (n : nat)
  (s0_res : list stmt_res)(s_sharp_is : list (list stmt_res)),
  forall s : stmt_evals pr o s0 (n + 1) s0_res,
  P o s0 (n + 1) s0_res ->
  forall (s2 : stmt_evals_lifted pr (unit_states s0_res) s1 (n + 1) s_sharp_is),
  Forall2 (fun oi s_sharp_i => P oi s1 (n + 1) s_sharp_i) (unit_states s0_res) s_sharp_is ->
  P o (SSeq s0 s1) (n + 1) (concat s_sharp_is ++ non_unit s0_res))
  (f4 : forall (o : state)  (p : place) (rv : rv) (o' : state) (n : nat)
  (a : assign_evals o p rv o'),
  P o (SAssign p rv) (n + 1) ([(Finished RUnit o')]))
 (f8 : forall (o o0 o1 : state) (p : place) (pi pi' : full_path) (v : val)
(pr : program) (l : loc) (stm0 stm1 : stmt) (t0 t1 : ty)
(s0_sharp s1_sharp : list stmt_res) (n : nat),
read_at o p MImm pi v ->
v = VSymbolic (TSum t0 t1) /\ pi' = pi \/
v = VShrLoan l (VSymbolic (TSum t0 t1)) /\ pi' = push_backf PiUnloan pi ->
state_updates pi' o (VLeft (sym_of t0) t1) o0 ->
state_updates pi' o (VRight t0 (sym_of t1)) o1 ->
stmt_evals pr o0 stm0 (n + 1) s0_sharp ->
P o0 stm0 (n + 1) s0_sharp ->
stmt_evals pr o1 stm1 (n + 1) s1_sharp ->
P o1 stm1 (n + 1) s1_sharp ->
P o (SMatch p stm0 stm1) (n + 1) (s0_sharp ++ s1_sharp))
  (f9 : forall (o : state) (p : place)  (l : loc) (v v' : val) (t : ty)
  (s1 s2 : stmt) (n : nat) (res : list stmt_res) (r : read o p MImm v)
  (o0 : v = VLeft v' t \/ v = VShrLoan l (VLeft v' t))
  (s : stmt_evals pr o s1 (n + 1) res),
  P o s1 (n + 1) res ->
  P o (SMatch p s1 s2) (n + 1) res)
  (f10 : forall (o : state) (p : place) (l : loc)  (v v' : val) (t : ty)
  (s1 s2 : stmt) (res : list stmt_res) (n : nat) (r : read o p MImm v)
  (o0 : v = VRight t v' \/ v = VShrLoan l (VRight t v'))
  (s : stmt_evals pr o s2 (n + 1) res),
  P o s2 (n + 1) res ->
  P o (SMatch p s1 s2) (n + 1) res)
  (f11 : forall (fn0 : fn)  (fndec : fndecl) (op : op) (opv : val)
  (o0 om : state) (p : place) (n : nat) (body_res fn_res : list stmt_res)
  (i : In (fn0, fndec) pr) (o : op_evals o0 op opv om)
  (v : val_ty opv (arg fndec)),
  let o_begin :=
    {|
      frames := {| inv := opv; retv := bot_of (ret fndec); locv := bot_of (local fndec) |} :: frames om;
      abs := abs om;
      anons := anons om;
    |} in
  forall s : stmt_evals pr o_begin (body fndec) n body_res,
  P o_begin (body fndec) n body_res ->
  forall e : exit_fn_lifted p body_res fn_res,
  P o0 (SCall p fn0 op) (n + 1) fn_res)
  (f12 : forall (o : state) (n : nat), P o SNil (n + 1) [Finished RUnit o])
  (o : state)(s : stmt)(n : nat)(r : list stmt_res)
  (evals : stmt_evals pr o s n r)
    : P o s n r.
Proof.
set (P' := fun p o s n r (evals : stmt_evals p o s n r) => p = pr -> P o s n r).
set (P0' := fun p os s n rs (evals : stmt_evals_lifted p os s n rs) =>
  p = pr ->
  Forall2 (fun oi s_sharp_i => P oi s n s_sharp_i) os rs
).
eapply (stmt_evals_mut P' P0').
Unshelve.
14: eassumption.
14: reflexivity.
all: unfold P0' in *; unfold P' in *; intros; subst.
all: solve [eauto].
Qed.
