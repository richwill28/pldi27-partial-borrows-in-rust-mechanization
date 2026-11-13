Require Export Mechanization.semantics.vanilla.symbolic.SymbolicSemantics.
Require Import Mechanization.semantics.vanilla.symbolic.data.Values.
Require Import Mechanization.proofs.vanilla.symbolic.operations.ValueOperations.
Require Import Mechanization.syntax.vanilla.Syntax Mechanization.semantics.common.operations.CommonOperations Mechanization.semantics.vanilla.common.operations.VanillaOperations.
Require Import Mechanization.semantics.common.data.Base Mechanization.semantics.common.operations.CommonOperations.
Require Import Mechanization.semantics.common.data.Base Mechanization.proofs.common.lib Mechanization.proofs.common.operations.CommonOperations.
Require Import Mechanization.proofs.vanilla.common.operations.VanillaOperations.
From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Export Mechanization.semantics.vanilla.symbolic.data.State.
Require Import Mechanization.semantics.vanilla.symbolic.operations.ValueOperations.
Require Import Mechanization.semantics.vanilla.common.operations.VanillaOperations.

Definition fp_is_prefix(pref pi : full_path) : Prop :=
  (fst pref) = fst pi /\ (dp_is_prefix (snd pref) (snd pi)).

Definition fp_nested(pi1 pi2 : full_path) : Prop :=
  fp_is_prefix pi1 pi2 \/ fp_is_prefix pi2 pi1.

Definition fp_disjoint(pi1 pi2 : full_path) : Prop := ~ (fp_nested pi1 pi2).
Import ListNotations.

Definition push_abs_all(a : list region_abs)(o : state) : state :=
  {| vars := vars o; anons := anons o; abs := a ++ abs o |}.

Definition state_set (x : var) (v : val) (o : state) : state :=
  {| vars := frame_set x v (vars o); anons := anons o; abs := abs o |}.

Inductive state_contains_mut_bor : loc -> state -> Prop :=
| SCMB :
  forall l o fp v,
    fp_applies fp o v ->
    is_mut_bor l v ->
    state_contains_mut_bor l o.

(** * Addresses *)

Lemma state_get_va_after_set (va : val_addr) (v : val) (o o' : state) :
  state_set_va va v o o' -> state_get_va va o' = Some v.
Proof.
  intro H; destruct H as [n v fr an an' ab Hlu | x v fr an ab | i v ahd atl a a' fr an ab0 ab1 Hlu]; simpl.
  - exact (list_update_at _ _ _ _ Hlu).
  - destruct x; reflexivity.
  - unfold ab1; unfold get_abs; simpl; rewrite nth_error_length; exact (list_update_at _ _ _ _ Hlu).
Qed.

Lemma state_set_va_other (va va' : val_addr) (v : val) (o o' : state) :
  state_set_va va v o o' -> va' <> va -> state_get_va va' o' = state_get_va va' o.
Proof.
  intros H Hne; destruct H as [n v fr an an' ab Hlu | x v fr an ab | i v ahd atl a a' fr an ab0 ab1 Hlu];
    try (unfold ab0, ab1); destruct va' as [x' | n' | r' i']; simpl; try reflexivity.
  - destruct (Nat.eq_dec n' n) as [->|Hn']; [exfalso; apply Hne; reflexivity |].
    exact (list_update_other _ _ _ _ _ Hlu Hn').
  - destruct x, x'; try (exfalso; apply Hne; reflexivity); reflexivity.
  - unfold get_abs; simpl.
    destruct (Nat.eq_dec r' (length ahd)) as [->|Hr].
    + rewrite !nth_error_length.
      destruct (Nat.eq_dec i' i) as [->|Hi]; [exfalso; apply Hne; reflexivity |].
      exact (list_update_other _ _ _ _ _ Hlu Hi).
    + destruct (Nat.lt_ge_cases r' (length ahd)) as [Hlt|Hge].
      * rewrite !nth_error_app1 by assumption; reflexivity.
      * rewrite !nth_error_app2 by lia.
        destruct (r' - length ahd) as [|k] eqn:E; [lia | reflexivity].
Qed.

(** The functional form of [state_set_va]. *)
Definition sset (va : val_addr) (u : val) (o : state) : state :=
  match va with
  | Var x => {| vars := frame_set x u (vars o); anons := anons o; abs := abs o |}
  | Anon n => {| vars := vars o; anons := list_set n u (anons o); abs := abs o |}
  | InAbs r i =>
      match nth_error (abs o) r with
      | Some a => {| vars := vars o; anons := anons o; abs := list_set r (list_set i u a) (abs o) |}
      | None => o
      end
  end.

Lemma state_set_va_sset (va : val_addr) (u : val) (o o' : state) :
  state_set_va va u o o' -> o' = sset va u o.
Proof.
  intro H; destruct H as [n w fr an an' ab Hlu | x w fr an ab | i w ahd atl a a' fr an ab0 ab1 Hlu]; simpl.
  - rewrite (list_update_list_set _ _ _ _ Hlu); reflexivity.
  - reflexivity.
  - unfold ab0, ab1; simpl; rewrite nth_error_length, (list_update_list_set _ _ _ _ Hlu), list_set_app; reflexivity.
Qed.

Lemma sset_state_set_va (va : val_addr) (u : val) (o : state) :
  (exists b, state_get_va va o = Some b) -> state_set_va va u o (sset va u o).
Proof.
  destruct o as [fr an ab]; destruct va as [x | n | r i]; simpl; intros [b Hb].
  - constructor.
  - constructor; apply (list_set_update _ _ b); exact Hb.
  - unfold get_abs in Hb; simpl in Hb.
    destruct (nth_error ab r) as [a|] eqn:Ha; simpl in Hb; [| discriminate].
    destruct (nth_error_split _ _ Ha) as [hd [tl [-> Hlen]]]; subst r.
    rewrite list_set_app.
    apply (StateSetAbs _ _ hd tl a); apply (list_set_update _ _ b); exact Hb.
Qed.

Lemma sset_self (va : val_addr) (b : val) (o : state) :
  state_get_va va o = Some b -> sset va b o = o.
Proof.
  destruct o as [fr an ab]; destruct va as [x | n | r i]; simpl; intro Hb.
  - injection Hb as <-; destruct x, fr; reflexivity.
  - rewrite (list_set_self _ _ _ Hb); reflexivity.
  - unfold get_abs in Hb; simpl in Hb.
    destruct (nth_error ab r) as [a|] eqn:Ha; simpl in Hb; [| discriminate].
    rewrite (list_set_self _ _ _ Hb).
    unfold region_abs in *; rewrite (list_set_self _ _ _ Ha); reflexivity.
Qed.

Lemma state_set_va_exists (va : val_addr) (b : val) (o : state) :
  (exists u, state_get_va va o = Some u) -> exists o', state_set_va va b o o'.
Proof. intro H; exists (sset va b o); apply sset_state_set_va; exact H. Qed.

(** * Paths *)

Lemma val_addr_eq_dec (a b : val_addr) : {a = b} + {a <> b}.
Proof. decide equality; try apply Nat.eq_dec; decide equality. Qed.

Lemma fp_disjoint_sym (a b : full_path) : fp_disjoint a b -> fp_disjoint b a.
Proof. intros H [Hp|Hp]; apply H; [right|left]; exact Hp. Qed.

Lemma fp_disjoint_dp (va : val_addr) (a b : direct_path) :
  fp_disjoint (va, a) (va, b) -> dp_disjoint a b.
Proof. intros H [Hp|Hp]; apply H; [left|right]; split; [reflexivity | exact Hp | reflexivity | exact Hp]. Qed.

Lemma fp_applies_app (va : val_addr) (dp1 dp2 : direct_path) (o : state) (u : val) :
  fp_applies (va, dp1 ++ dp2) o u <->
  exists w, fp_applies (va, dp1) o w /\ dp_applies dp2 w u.
Proof.
  split.
  - intros [big [Hg Hd]]; simpl in *.
    destruct (dp_applies_split _ _ _ _ Hd) as [w [H1 H2]].
    exists w; split; [exists big; split; assumption | exact H2].
  - intros [w [[big [Hg H1]] H2]]; exists big; split; [exact Hg | apply dp_applies_app with w; assumption].
Qed.

Lemma fp_applies_det (fp : full_path) (o : state) (u u' : val) :
  fp_applies fp o u -> fp_applies fp o u' -> u = u'.
Proof.
  intros [b [Hg Hd]] [b' [Hg' Hd']]; rewrite Hg in Hg'; injection Hg' as <-.
  apply dp_applies_det with (snd fp) b; assumption.
Qed.

Lemma mut_bor_loan_disjoint (fp owner : full_path) (o : state) (l : loc) (v : val) (t : ty) :
  fp_applies fp o (VMutBor l v) -> fp_applies owner o (VMutLoan l t) -> no_loans v ->
  fp_disjoint fp owner.
Proof.
  intros [b [Gb Db]] [b' [Gl Dl]] [Hnl _] Hn.
  destruct fp as [va d], owner as [va' d']; simpl in *.
  destruct Hn as [[Hva [s Hs]]|[Hva [s Hs]]]; simpl in *; subst; rewrite Gb in Gl; injection Gl as <-.
  - destruct (dp_applies_split _ _ _ _ Dl) as [w [Hw Hs]].
    rewrite (dp_applies_det _ _ _ _ Hw Db) in Hs.
    inversion Hs; subst. apply Hnl; do 3 eexists; eassumption.
  - destruct (dp_applies_split _ _ _ _ Db) as [w [Hw Hs]].
    rewrite (dp_applies_det _ _ _ _ Hw Dl) in Hs. inversion Hs.
Qed.

Definition state_has_borrow (l : loc)(o : state) : Prop :=
  state_contains_mut_bor l o \/ state_contains_shr_bor l o.

(** * States *)

Lemma state_updates_applies (fp : full_path) (o : state) (w : val) (o' : state) :
  state_updates fp o w o' -> fp_applies fp o' w.
Proof.
  intros [big [big' [Hg [Hup Hs]]]]; exists big'; split.
  - exact (state_get_va_after_set _ _ _ _ Hs).
  - exact (val_updates_applies _ _ _ _ Hup).
Qed.

Lemma state_updates_det (fp : full_path) (o : state) (w : val) (o1 o2 : state) :
  state_updates fp o w o1 -> state_updates fp o w o2 -> o1 = o2.
Proof.
  intros [b [b1 [Hg [Hv1 Hs1]]]] [b' [b2 [Hg' [Hv2 Hs2]]]].
  rewrite Hg in Hg'; injection Hg' as <-.
  rewrite (val_updates_det _ _ _ _ _ Hv1 Hv2) in Hs1.
  rewrite (state_set_va_sset _ _ _ _ Hs1), (state_set_va_sset _ _ _ _ Hs2); reflexivity.
Qed.

Lemma state_updates_disjoint (fp1 fp2 : full_path) (o : state) (w : val) (o' : state) (u : val) :
  fp_disjoint fp1 fp2 -> state_updates fp2 o w o' -> fp_applies fp1 o u -> fp_applies fp1 o' u.
Proof.
  destruct fp1 as [va1 dp1], fp2 as [va2 dp2].
  intros Hd [b [b' [Hg [Hv Hs]]]] [c [Hc Hdc]]; simpl in *.
  destruct (val_addr_eq_dec va1 va2) as [->|Hne].
  - rewrite Hg in Hc; injection Hc as <-.
    exists b'; split; [exact (state_get_va_after_set _ _ _ _ Hs) |].
    apply (val_updates_disjoint dp2 dp1 b w); [| exact Hv | exact Hdc].
    apply (fp_disjoint_dp va2); exact (fp_disjoint_sym _ _ Hd).
  - exists c; split; [simpl; rewrite (state_set_va_other _ _ _ _ _ Hs Hne); exact Hc | exact Hdc].
Qed.

Lemma give_back_applies (fp : full_path) (w : val) (o : state) (v : val) (o' : state) :
  give_back fp w o v o' -> fp_applies fp o w.
Proof.
  destruct 1 as [fp w o v o' _ Hw _ | v e FR an abs_hd a_hd a_tl abs_tl _]; [exact Hw |].
  exists e; split; [| constructor]; simpl; unfold get_abs; simpl.
  rewrite nth_error_app2, Nat.sub_diag by lia; simpl.
  rewrite nth_error_app2, Nat.sub_diag by lia; reflexivity.
Qed.

(** * Calls *)

(*@ struct *)
Lemma proj_output_no_kind (t : ty)(v : val)(a : region_abs) :
  proj_output t v a ->
  forall K, In K [KBot; KMutLoan; KShrLoan] -> ~ has_kind K v.
Proof.
  induction 1 as [t Hnr | t0 t1 v0 v1 a1 a2 Hcr H0 IH0 H1 IH1 Hd | t l Hnr | t l Hnr];
    intros K HK [dp [sv [Hdp E]]].
  1:{ destruct (sym_of_sub _ _ _ Hdp) as [t' ->]; destruct t';
      destruct HK as [HK|[HK|[HK|[]]]]; simpl in *; congruence. }
  all: (destruct dp as [|seg dp]; [inversion Hdp; subst; destruct HK as [HK|[HK|[HK|[]]]]; simpl in *; congruence|]);
    inversion Hdp as [| ? ? ? ? Hc | ? ? ? ? Hc | ? ? ? Hc | ? ? ? Hc | ? ? ? ? Hc | ? ? ? ? Hc]; subst.
  all: try (solve [ apply (IH0 _ HK); exists dp, sv; split; [exact Hc | first [exact E | reflexivity]]
                  | apply (IH1 _ HK); exists dp, sv; split; [exact Hc | first [exact E | reflexivity]] ]).
  all: try (destruct (sym_of_sub _ _ _ Hc) as [t' ->]; destruct t';
            destruct HK as [HK|[HK|[HK|[]]]]; simpl in *; congruence).
  all: inversion Hc.
Qed.

Lemma inst_sig_vout_constraints
  (o : state)(opv vout : val)(retty : ty)(a_sigs : region_abs)
  (inst_sigs : inst_sig o opv retty a_sigs vout) :
  no_bottoms vout /\
  no_loans vout.
Proof.
  inversion inst_sigs as [? ? ? ? ? ? Hin Hout Hfresh]; subst.
  pose proof (proj_output_no_kind _ _ _ Hout) as Hk.
  split; [|split]; intro H.
  1: apply has_bottom_kind in H; exact (Hk KBot (or_introl eq_refl) H).
  1: apply has_mut_loan_kind in H; exact (Hk KMutLoan (or_intror (or_introl eq_refl)) H).
  apply has_shr_loan_kind in H; exact (Hk KShrLoan (or_intror (or_intror (or_introl eq_refl))) H).
Qed.

Lemma proj_output_ty (t : ty)(v : val)(a : region_abs) : proj_output t v a -> val_ty v t.
Proof.
  intro H; induction H; unfold val_ty in *; simpl; try rewrite ty_of_sym_of; congruence.
Qed.

(** * Runs *)

Scheme stmt_evals_mut := Induction for stmt_evals Sort Prop
with stmt_evals_lifted_mut := Induction for stmt_evals_lifted Sort Prop.

(*@ struct *)
Theorem stmt_evals_easy_induction
  (pr : program)
  (P : forall (s : state) (s0 : stmt) (s1 : list (res * state)), Prop)
  (f : forall (o : state) , P o SRet [(RRet, o)])
  (f0 : forall (o : state) , P o SPanic [(RPanic, o)])
  (f1 : forall  (o : state) (s0 s1 : stmt)
  (s0_res : list (res * state)) (s_sharp_is : list (list (res * state))),
  forall s : stmt_evals pr o s0 s0_res,
  P o s0 s0_res ->
  forall (s2 : stmt_evals_lifted pr (unit_states s0_res) s1 s_sharp_is),
  Forall2 (fun oi s_sharp_i => P oi s1 s_sharp_i) (unit_states s0_res) s_sharp_is ->
  P o (SSeq s0 s1) (concat s_sharp_is ++ non_unit s0_res))
  (f2 : forall (o : state) (p : place) (rv : rv) (o' : state)
  (a : assign_evals o p rv o'),
  P o (SAssign p rv) [(RUnit, o')])
  (f4 : forall (o o0 o1 : state) (p : place) (pi pi' : full_path) (v : val)
(pr : program) (l : loc) (stm0 stm1 : stmt) (t0 t1 : ty)
(s0_sharp s1_sharp : list (res * state)),
read_at o p MImm pi v ->
v = VSymbolic (TSum t0 t1) /\ pi' = pi \/
v = VShrLoan l (VSymbolic (TSum t0 t1)) /\ pi' = push_backf PiUnloan pi ->
state_updates pi' o (VLeft (sym_of t0) t1) o0 ->
state_updates pi' o (VRight t0 (sym_of t1)) o1 ->
stmt_evals pr o0 stm0 s0_sharp ->
P o0 stm0 s0_sharp ->
stmt_evals pr o1 stm1 s1_sharp ->
P o1 stm1 s1_sharp ->
P o (SMatch p stm0 stm1) (s0_sharp ++ s1_sharp))
  (f5 : forall (o : state) (p : place)  (l : loc) (v v' : val) (t : ty)
  (s1 s2 : stmt) (res : list (res * state)) (r : read o p MImm v)
  (o0 : v = VLeft v' t \/ v = VShrLoan l (VLeft v' t)) (s : stmt_evals pr o s1
  res),
  P o s1 res -> P o (SMatch p s1 s2) res)
  (f6 : forall (o : state)  (p : place) (l : loc) (v v' : val) (t : ty)
  (s1 s2 : stmt) (res : list (res * state)) (r : read o p MImm v)
  (o0 : v = VRight t v' \/ v = VShrLoan l (VRight t v')) (s : stmt_evals pr o s2
  res),
  P o s2 res -> P o (SMatch p s1 s2) res)
  (f7 : forall  (o0 o1 : state) (s : stmt) (res : list (res * state))
  (e : env_reorg o0 o1) (s0 : stmt_evals pr o1 s res),
  P o1 s res -> P o0 s res)
  (f8 : forall (o : state)  (p : place) (f8 : fn) (op : op) (o' : state)
  (c : call_evals pr o p f8 op o'),
  P o (SCall p f8 op) [(RUnit, o')])
  (f9 : forall (o : state), P o SNil [(RUnit, o)])
  (o : state)(s : stmt)(r : list (res * state))
  (evals : stmt_evals pr o s r)
  : P o s r.
Proof.
set (P' := fun p o s r (evals : stmt_evals p o s r) => p = pr -> P o s r).
set (P0' := fun p os s rs (evals : stmt_evals_lifted p os s rs) =>
  p = pr ->
  Forall2 (fun oi s_sharp_i => P oi s s_sharp_i) os rs
).
eapply (stmt_evals_mut P' P0').
Unshelve.
13: eassumption.
13: reflexivity.
all: unfold P' in *; intros; subst.
all: try solve [eauto].
1:{
  econstructor.
}
econstructor.
1:{
  auto.
}
auto.
Qed.
