(*! Framing for LLBC+: a callee's run on its own state, joined with the
    caller's state, is a run of the joined state up to renaming the labels it
    mints, and refinement of framable callee states survives the join.
    Labels and their kinds are read off the endpoints of a state
    (invariants/Endpoints.v). *)

From Stdlib Require Import List Permutation PeanoNat Lia Relations.Relation_Operators.
Require Import Mechanization.syntax.vanilla.Syntax Mechanization.semantics.common.operations.CommonOperations Mechanization.semantics.vanilla.common.operations.VanillaOperations.
Require Import Mechanization.semantics.vanilla.combined.data.State Mechanization.semantics.vanilla.combined.PlusSemantics.
Require Import Mechanization.semantics.vanilla.symbolic.data.Values.
Require Import Mechanization.semantics.vanilla.combined.PlusSemantics.
Require Import Mechanization.semantics.vanilla.common.operations.VanillaOperations.
Require Import Mechanization.semantics.common.data.Base Mechanization.proofs.common.lib Mechanization.proofs.common.operations.CommonOperations.
Require Import Mechanization.proofs.vanilla.spec.StateWF.
Require Import Mechanization.proofs.vanilla.combined.PlusSemantics.
Require Import Mechanization.proofs.vanilla.combined.FreshLabel.
Require Import Mechanization.proofs.vanilla.invariants.StateLabels.
Require Import Mechanization.proofs.vanilla.combined.Relabel.
Require Import Mechanization.proofs.vanilla.combined.Framing.
Require Import Mechanization.proofs.vanilla.symbolic.operations.ValueOperations.
Require Import Mechanization.proofs.vanilla.invariants.Endpoints.
Require Import Mechanization.proofs.vanilla.soundness.LabelSwap.
Import ListNotations.

(** * Swap lists *)

Definition relabel_res_list (Sw : relabling) (r : stmt_res) : stmt_res :=
  match r with NoFuel => NoFuel | Finished tag o => Finished tag (relabel Sw o) end.

Lemma relabel_app A B o : relabel (A ++ B) o = relabel A (relabel B o).
Proof. induction A as [| [l l'] A IH]; simpl; [reflexivity | rewrite IH; reflexivity]. Qed.

Lemma relabel_rev A o : relabel (rev A) (relabel A o) = o.
Proof.
  induction A as [| [l l'] A IH]; [reflexivity |].
  simpl; rewrite relabel_app; simpl; rewrite relabel_state_invol; exact IH.
Qed.

Lemma relabel_state_join l0 l1 g o : relabel_state l0 l1 (join g o) = join (relabel_state l0 l1 g) (relabel_state l0 l1 o).
Proof. unfold join, relabel_state, map_state; simpl; rewrite !map_app; reflexivity. Qed.

Lemma relabel_join A g o : relabel A (join g o) = join (relabel A g) (relabel A o).
Proof. induction A as [| [l l'] A IH]; simpl; [reflexivity | rewrite IH; apply relabel_state_join]. Qed.

Lemma relabel_lift (R : state -> state -> Prop) :
  (forall l0 l1 o o', R o o' -> R (relabel_state l0 l1 o) (relabel_state l0 l1 o')) ->
  forall A o o', R o o' -> R (relabel A o) (relabel A o').
Proof. intros H A o o' Hr; induction A as [| [l l'] A IH]; [exact Hr | exact (H _ _ _ _ IH)]. Qed.

Lemma relabel_lift_v (R : state -> val -> state -> Prop) :
  (forall l0 l1 o v o', R o v o' -> R (relabel_state l0 l1 o) (relabel_val l0 l1 v) (relabel_state l0 l1 o')) ->
  forall A o v o', R o v o' -> R (relabel A o) (relabel_vals A v) (relabel A o').
Proof. intros H A o v o' Hr; induction A as [| [l l'] A IH]; [exact Hr | exact (H _ _ _ _ _ IH)]. Qed.

Lemma relabel_vals_ty A v : ty_of (relabel_vals A v) = ty_of v.
Proof. induction A as [| [l l'] A IH]; simpl; rewrite ?relabel_val_ty; auto. Qed.

Lemma relabel_vals_left A v t : relabel_vals A (VLeft v t) = VLeft (relabel_vals A v) t.
Proof. induction A as [| [l l'] A IH]; simpl; rewrite ?IH; reflexivity. Qed.

Lemma relabel_vals_right A v t : relabel_vals A (VRight t v) = VRight t (relabel_vals A v).
Proof. induction A as [| [l l'] A IH]; simpl; rewrite ?IH; reflexivity. Qed.

Lemma relabel_vals_sym A t : relabel_vals A (sym_of t) = sym_of t.
Proof. induction A as [| [l l'] A IH]; simpl; rewrite ?IH, ?relabel_sym; reflexivity. Qed.

Lemma relabel_vals_bot A t : relabel_vals A (bot_of t) = bot_of t.
Proof. induction A as [| [l l'] A IH]; simpl; rewrite ?IH, ?relabel_bot; reflexivity. Qed.

Lemma relabel_vals_symbolic A t : relabel_vals A (VSymbolic t) = VSymbolic t.
Proof. induction A as [| [l l'] A IH]; simpl; rewrite ?IH; reflexivity. Qed.

Lemma relabel_vals_loan A l v : exists l', relabel_vals A (VShrLoan l v) = VShrLoan l' (relabel_vals A v).
Proof. induction A as [| [k k'] A [l' IH]]; simpl; [exists l; reflexivity | rewrite IH; eexists; reflexivity]. Qed.

Lemma relabel_push_frame A f o :
  relabel A {| frames := f :: frames o; anons := anons o; abs := abs o |} =
  {| frames := {| locv := relabel_vals A (locv f); inv := relabel_vals A (inv f); retv := relabel_vals A (retv f) |}
                 :: frames (relabel A o);
     anons := anons (relabel A o); abs := abs (relabel A o) |}.
Proof. induction A as [| [l l'] A IH]; [destruct f; reflexivity |]; simpl; rewrite IH; reflexivity. Qed.

Lemma fp_applies_relabels A fp o v : fp_applies fp o v -> fp_applies fp (relabel A o) (relabel_vals A v).
Proof. induction A as [| [l l'] A IH]; [exact id | intro H; exact (fp_applies_relabel _ _ _ _ _ (IH H))]. Qed.

Lemma read_at_relabels A o p k pi v : read_at o p k pi v -> read_at (relabel A o) p k pi (relabel_vals A v).
Proof. induction A as [| [l l'] A IH]; [exact id | intro H; exact (read_at_relabel _ _ _ _ _ _ _ (IH H))]. Qed.

Lemma read_relabels A o p k v : read o p k v -> read (relabel A o) p k (relabel_vals A v).
Proof. induction A as [| [l l'] A IH]; [exact id | intro H; exact (read_relabel _ _ _ _ _ _ (IH H))]. Qed.

Lemma state_updates_relabels A fp o w o' :
  state_updates fp o w o' -> state_updates fp (relabel A o) (relabel_vals A w) (relabel A o').
Proof. revert o w o'; apply (relabel_lift_v (fun o w o' => state_updates fp o w o')); intros; apply state_updates_relabel; assumption. Qed.

Lemma op_evals_relabels A o op v o' : op_evals o op v o' -> op_evals (relabel A o) op (relabel_vals A v) (relabel A o').
Proof. revert o v o'; apply (relabel_lift_v (fun o v o' => op_evals o op v o')); intros; apply op_evals_relabel; assumption. Qed.

Lemma ren_ep_invol l0 l1 e : ren_ep l0 l1 (ren_ep l0 l1 e) = e.
Proof. destruct e; simpl; rewrite ren_ren; reflexivity. Qed.

Lemma ep_label_ren l0 l1 e : ep_label (ren_ep l0 l1 e) = ren l0 l1 (ep_label e).
Proof. destruct e; reflexivity. Qed.

Lemma in_ren_eps l0 l1 e es : In e (map (ren_ep l0 l1) es) <-> In (ren_ep l0 l1 e) es.
Proof.
  rewrite in_map_iff; split; [intros (x & <- & Hx); rewrite ren_ep_invol; exact Hx |].
  intro H; exists (ren_ep l0 l1 e); split; [apply ren_ep_invol | exact H].
Qed.

Lemma relabel_fixed_eps A o l :
  Forall (fun p => fst p <> l /\ snd p <> l) A ->
  forall e, ep_label e = l -> In e (state_eps (relabel A o)) <-> In e (state_eps o).
Proof.
  intros HA e El; induction HA as [| [k k'] A [H0 H1] _ IH]; [reflexivity |]; simpl in *.
  rewrite relabel_state_eps, in_ren_eps, <- IH; replace (ren_ep k k' e) with e; [reflexivity |].
  destruct e; simpl in *; subst; rewrite ren_absent; auto.
Qed.

Lemma relabel_fixed_scl A o l :
  Forall (fun p => fst p <> l /\ snd p <> l) A -> state_contains_loc l (relabel A o) <-> state_contains_loc l o.
Proof.
  intro HA; rewrite !scl_eps, !in_map_iff; split; intros (e & El & He); exists e; split; try exact El;
    [apply (relabel_fixed_eps A o l HA e El) | apply (relabel_fixed_eps A o l HA e El)]; exact He.
Qed.

(** * Moving labels out of the way *)

Lemma evict (X : state) (K A L : list loc) :
  exists Sw, Forall (fun p => In (fst p) L /\ ~ In (fst p) K /\ ~ In (snd p) K /\ ~ In (snd p) A) Sw /\
    forall l, state_contains_loc l (relabel Sw X) -> In l L -> In l K.
Proof.
  induction L as [| n L IH]; [exists []; split; [constructor | intros l _ []] |].
  destruct IH as (Sw & HS & Hl).
  assert (HS' : Forall (fun p => In (fst p) (n :: L) /\ ~ In (fst p) K /\ ~ In (snd p) K /\ ~ In (snd p) A) Sw)
    by (eapply Forall_impl; [| exact HS]; intros p (H1 & H2 & H3 & H4); repeat split; auto; right; exact H1).
  destruct (in_dec Nat.eq_dec n K) as [Hk | Hk].
  { exists Sw; split; [exact HS' |]; intros l Hx [<- | Hin]; [exact Hk | exact (Hl _ Hx Hin)]. }
  destruct (in_dec Nat.eq_dec n (map ep_label (state_eps (relabel Sw X)))) as [Hn | Hn].
  2:{ exists Sw; split; [exact HS' |]; intros l Hx [<- | Hin]; [apply scl_eps in Hx; contradiction | exact (Hl _ Hx Hin)]. }
  set (m := S (state_max_loc (relabel Sw X) + fold_right Nat.max 0 (K ++ A ++ n :: L))).
  assert (Hm : forall x, In x (K ++ A ++ n :: L) -> x < m) by (intros x Hx; pose proof (fold_max_in _ _ Hx); unfold m; lia).
  assert (HmX : ~ state_contains_loc m (relabel Sw X)) by (apply fresh_above; unfold m; lia).
  exists ((n, m) :: Sw); split.
  - constructor; [simpl | exact HS']; repeat split.
    + left; reflexivity.
    + exact Hk.
    + intro C; specialize (Hm m (in_or_app _ _ _ (or_introl C))); lia.
    + intro C; specialize (Hm m (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_introl C))))); lia.
  - intros l Hx Hin; simpl in Hx; apply scl_relabel in Hx.
    assert (Hml : l <> m) by (intro E; subst; specialize (Hm m (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_intror Hin))))); lia).
    destruct (Nat.eq_dec l n) as [-> | Hln].
    + unfold ren in Hx; rewrite Nat.eqb_refl in Hx; contradiction.
    + rewrite ren_absent in Hx by assumption; destruct Hin as [E | Hin]; [congruence | exact (Hl _ Hx Hin)].
Qed.

(** * The joined state *)

(*@ congr join *)
Lemma state_get_join (g o : state)(x : var)(v : val) :
  state_get x o = Some v -> state_get x (join g o) = Some v.
Proof.
  unfold state_get, join, frames_get; simpl.
  destruct (frames o) as [|fr rest]; simpl; [discriminate | auto].
Qed.

(*@ congr join *)
Lemma join_get_va (g o : state)(va : val_addr)(v : val) :
  state_get_va va o = Some v -> state_get_va va (join g o) = Some v.
Proof.
  destruct o as [frs ans abss]; destruct va; simpl; unfold get_abs; simpl; intro H.
  - rewrite nth_error_app1; [assumption|].
    apply nth_error_Some; intro E; rewrite E in H; simpl in H; congruence.
  - rewrite nth_error_app1; [assumption|]; apply nth_error_Some; congruence.
  - unfold region_abs in *.
    destruct (nth_error abss n) as [r|] eqn:E; [|discriminate].
    rewrite nth_error_app1; [rewrite E; assumption|].
    apply nth_error_Some; rewrite E; discriminate.
Qed.

(*@ congr join *)
Lemma fp_applies_join (g o : state)(fp : full_path)(v : val) :
  fp_applies fp o v -> fp_applies fp (join g o) v.
Proof.
  intros [bigv [Hva Hdp]]; exists bigv; split; [apply join_get_va|]; assumption.
Qed.

(*@ congr join *)
Lemma place_address_aux_join (g o : state)(pi : full_path)(v : val)
  (pc : projection)(k : mode)(pi' : full_path) :
  place_address_aux o pi v pc k pi' -> place_address_aux (join g o) pi v pc k pi'.
Proof.
  induction 1.
  1: apply PABase.
  1: apply PAProjSumLeft; assumption.
  1: apply PAProjSumRight; assumption.
  1: apply PAProjPairLeft; assumption.
  1: apply PAProjPairRight; assumption.
  1: apply PASharedLoan; assumption.
  1: eapply PADerefMutBor; eassumption.
  eapply PADerefSharedBor; [apply fp_applies_join; eassumption | eassumption].
Qed.

(*@ congr join *)
Lemma place_address_join (g o : state)(p : place)(k : mode)(pi : full_path) :
  place_address o p k pi -> place_address (join g o) p k pi.
Proof.
  intros [bigv [Hget Haux]]; exists bigv; split;
    [apply state_get_join | apply place_address_aux_join]; assumption.
Qed.

(*@ congr join *)
Lemma state_set_va_join (g : state)(va : val_addr)(v : val)(o o' : state) :
  state_set_va va v o o' -> state_set_va va v (join g o) (join g o').
Proof.
  destruct g as [gf ga gab]; induction 1; unfold join; simpl.
  1:{ econstructor; apply list_update_app; assumption. }
  1:{ econstructor; [rewrite nth_error_app1;
        [eassumption | apply nth_error_Some; congruence] |].
      apply list_update_app; assumption. }
  subst abs_before abs_after.
  repeat rewrite <- app_assoc.
  econstructor; assumption.
Qed.

(*@ congr join *)
Lemma state_updates_join (g o o' : state)(fp : full_path)(w : val) :
  state_updates fp o w o' -> state_updates fp (join g o) w (join g o').
Proof.
  intros [bigv [bigv' [Hva [Hupd Hset]]]].
  exists bigv, bigv'; split; [apply join_get_va; assumption|].
  split; [assumption | apply state_set_va_join; assumption].
Qed.

(*@ congr join *)
Lemma read_write_join (g o o' : state)(p : place)(k : mode)(v w : val) :
  read_write o p k v w o' -> read_write (join g o) p k v w (join g o').
Proof.
  intros [pi [[Hpa Hfp] Hu]]; exists pi; split; [split|].
  1: apply place_address_join; assumption.
  1: apply fp_applies_join; assumption.
  apply state_updates_join; assumption.
Qed.

Lemma contains_join g o v : state_contains v o -> state_contains v (join g o).
Proof. intros [fp H]; exists fp; exact (fp_applies_join _ _ _ _ H). Qed.

Lemma replace_values_at_join g fps vs vs' o o' :
  replace_values_at fps vs vs' o o' -> replace_values_at fps vs vs' (join g o) (join g o').
Proof.
  induction 1 as [o | fps vs vs' fp v v' o o' o'' _ IH Ha Hu]; [constructor |].
  exact (ReplaceValsAtCons _ _ _ _ _ _ _ _ _ IH (fp_applies_join _ _ _ _ Ha) (state_updates_join _ _ _ _ _ Hu)).
Qed.

Lemma give_back_join g fp w o v o' : give_back fp w o v o' -> give_back fp w (join g o) v (join g o').
Proof.
  destruct 1 as [fp w o v o' Hn Hw Hu | v e FR an abs_hd a_hd a_tl abs_tl Hn].
  - exact (GiveBackInPlace _ _ _ _ _ Hn (fp_applies_join _ _ _ _ Hw) (state_updates_join _ _ _ _ _ Hu)).
  - unfold join; simpl; rewrite <- !app_assoc; simpl; exact (GiveBackAbs _ _ _ _ _ _ _ _ Hn).
Qed.

Lemma read_at_join g o p k pi v : read_at o p k pi v -> read_at (join g o) p k pi v.
Proof. intros [Hpa Hf]; split; [exact (place_address_join _ _ _ _ _ Hpa) | exact (fp_applies_join _ _ _ _ Hf)]. Qed.

Lemma read_join g o p k v : read o p k v -> read (join g o) p k v.
Proof. intros [pi H]; exists pi; exact (read_at_join _ _ _ _ _ _ H). Qed.

Lemma op_evals_join g o op v o' : op_evals o op v o' -> op_evals (join g o) op v (join g o').
Proof. induction 1; econstructor; eauto using read_write_join. Qed.

Lemma join_eps g o : Permutation (state_eps (join g o)) (state_eps o ++ state_eps g).
Proof.
  destruct o as [fr an ab], g as [frg ang abg]; unfold join; simpl.
  rewrite !state_eps_parts, !flat_map_app, !concat_app, !flat_map_app; perm_solve.
Qed.

Lemma in_join_eps g o e : In e (state_eps (join g o)) <-> In e (state_eps o) \/ In e (state_eps g).
Proof. rewrite <- in_app_iff; split; apply Permutation_in; [| apply Permutation_sym]; apply join_eps. Qed.

Lemma scl_join g o l : state_contains_loc l (join g o) <-> state_contains_loc l o \/ state_contains_loc l g.
Proof.
  rewrite !scl_eps, !in_map_iff; split.
  - intros (e & El & He); apply in_join_eps in He as [He | He]; [left | right]; exists e; split; assumption.
  - intros [(e & El & He) | (e & El & He)]; exists e; split; try exact El; apply in_join_eps; [left | right]; exact He.
Qed.

(** ** Framable states *)

Definition eps_framable (G L : list endpoint) : Prop :=
  forall e e', In e L -> In e' G -> ep_label e = ep_label e' ->
    exists k t t', e = EBorrow k (ep_label e) t /\ e' = ELoan k (ep_label e) t'.

Lemma framable_eps g o : framable g o <-> eps_framable (state_eps g) (state_eps o).
Proof.
  split.
  - intros Hf e e' He He' E.
    assert (Ho : state_contains_loc (ep_label e) o) by (apply scl_eps, in_map; exact He).
    assert (Hg : state_contains_loc (ep_label e) g) by (apply scl_eps; rewrite E; apply in_map; exact He').
    destruct (Hf _ Ho Hg) as [[[N1 [N2 N3]] [M1 [M2 M3]]] | [[N1 [N2 N3]] [M1 [M2 M3]]]];
      destruct e as [k l t | k l t], e' as [k' l' t' | k' l' t']; simpl in E; subst l'; simpl;
      destruct k, k'; try (exists TMut, t, t'; split; reflexivity); try (exists TShr, t, t'; split; reflexivity); exfalso;
      let s := first [ apply eps_shr_bor | apply eps_mut_bor | apply eps_mut_loan | apply eps_shr_loan ]; eexists; eassumption in
      first [ apply N1; s | apply N2; s | apply N3; s | apply M1; s | apply M2; s | apply M3; s ].
  - intros H l Ho Hg.
    apply scl_eps, in_map_iff in Ho as (e0 & E0 & He0); apply scl_eps, in_map_iff in Hg as (e1 & E1 & He1).
    destruct (H _ _ He0 He1 (eq_trans E0 (eq_sym E1))) as (k & t0 & t1 & _ & Ek1); rewrite E0 in Ek1.
    assert (Hl : forall e, In e (state_eps o) -> ep_label e = l -> exists t, e = EBorrow k l t).
    { intros e He El; destruct (H _ _ He He1 (eq_trans El (eq_sym E1))) as (k2 & t2 & t3 & Ee & Ee1).
      rewrite El in Ee, Ee1; rewrite Ek1 in Ee1; injection Ee1 as Ek _; subst k2; exists t2; exact Ee. }
    assert (Hr : forall e, In e (state_eps g) -> ep_label e = l -> exists t, e = ELoan k l t).
    { intros e He El; destruct (H _ _ He0 He (eq_trans E0 (eq_sym El))) as (k2 & t2 & t3 & Ee0 & Ee).
      destruct (Hl _ He0 E0) as [t4 F]; rewrite E0 in Ee, Ee0; rewrite F in Ee0; injection Ee0 as Ek _; subst k2.
      exists t3; exact Ee. }
    destruct k; [left | right]; (split; [split; [| split] | split; [| split]]); intro C;
      first [apply eps_shr_bor in C | apply eps_mut_bor in C | apply eps_mut_loan in C | apply eps_shr_loan in C];
      destruct C as [t C];
      first [destruct (Hl _ C eq_refl) as [? E] | destruct (Hr _ C eq_refl) as [? E]]; discriminate E.
Qed.

Lemma loan_outside g o k l t : framable g o -> In (ELoan k l t) (state_eps o) -> ~ state_contains_loc l g.
Proof.
  intros Hf He Hg; apply framable_eps in Hf; apply scl_eps, in_map_iff in Hg as (e' & E & He').
  destruct (Hf _ _ He He' (eq_sym E)) as (k' & t1 & t2 & C & _); discriminate.
Qed.

Lemma framable_sub g o o' : framable g o -> incl (state_eps o') (state_eps o) -> framable g o'.
Proof. rewrite !framable_eps; intros Hf Hi e e' He; exact (Hf _ _ (Hi _ He)). Qed.

Lemma framable_perm g o o' : framable g o -> Permutation (state_eps o') (state_eps o) -> framable g o'.
Proof. intros Hf Hp; apply (framable_sub _ _ _ Hf); intros e He; exact (Permutation_in _ Hp He). Qed.

Definition grows (es X : list endpoint) : Prop :=
  forall e, In e X -> fresh_in (ep_label e) es \/ exists t, In (ELoan TShr (ep_label e) t) es.

Lemma framable_grow g o o' X :
  framable g o -> Permutation (state_eps o') (state_eps o ++ X) -> grows (state_eps o) X ->
  (forall l, state_contains_loc l o' -> state_contains_loc l g -> state_contains_loc l o) -> framable g o'.
Proof.
  intros Hf Hp Hx Hl; apply framable_eps; apply framable_eps in Hf; intros e e' He He' E.
  pose proof (Permutation_in _ Hp He) as He1; apply in_app_or in He1 as [He1 | He1]; [exact (Hf _ _ He1 He' E) |].
  exfalso; assert (Ho : state_contains_loc (ep_label e) o).
  { apply Hl; [apply scl_eps, in_map; exact He | apply scl_eps; rewrite E; apply in_map; exact He']. }
  apply scl_eps, in_map_iff in Ho as (e0 & E0 & He0).
  destruct (Hx _ He1) as [Hfr | [t Hsl]]; [exact (Hfr _ He0 E0) |].
  destruct (Hf _ _ Hsl He' E) as (k & t1 & t2 & C & _); discriminate.
Qed.

(** ** Joined steps *)

Lemma shr_borrow_at_join g pi v o l o' :
  shr_borrow_at pi v o l o' -> (state_contains_loc l g -> state_contains_loc l o) ->
  shr_borrow_at pi v (join g o) l (join g o').
Proof.
  intros H Hl; assert (Hf : ~ state_contains_loc l o -> ~ state_contains_loc l (join g o))
    by (intros Hn C; apply scl_join in C as [C | C]; [exact (Hn C) | exact (Hn (Hl C))]).
  destruct H as [pi l0 v0 o | pi v l o o' Ha Hn Hc Hu | pi v l o r i dp2 lk vk Ha Hn Hc Hs Hk].
  - apply ShrBorrowReuse.
  - exact (ShrBorrowWrap _ _ _ _ _ Ha Hn (Hf Hc) (state_updates_join _ _ _ _ _ Hu)).
  - exact (ShrBorrowAbs _ _ _ _ _ _ _ _ _ Ha Hn (Hf Hc) Hs (fp_applies_join _ _ _ _ Hk)).
Qed.

Lemma rv_evals_join g o r v o' :
  rv_evals o r v o' -> (forall l, val_contains_loc l v -> state_contains_loc l g -> state_contains_loc l o) ->
  rv_evals (join g o) r v (join g o').
Proof.
  destruct 1 as [o op v o' Hop | o o' p v l Hr Hb Hn Hf | o o' p pi v l Hr Hb Hm Hs]; intro H.
  - exact (EOp _ _ _ _ (op_evals_join _ _ _ _ _ Hop)).
  - apply (EMutBorrow _ _ _ _ _ (read_write_join _ _ _ _ _ _ _ Hr) Hb Hn).
    intro C; apply scl_join in C as [C | C]; [exact (Hf C) | exact (Hf (H l (vcl_here _ _ (IsMutBor _ _)) C))].
  - exact (EShrBorrow _ _ _ _ _ _ (read_at_join _ _ _ _ _ _ Hr) Hb Hm (shr_borrow_at_join _ _ _ _ _ _ Hs (H l (vcl_here _ _ (IsShrBor _ _))))).
Qed.

Lemma assign_val_evals_join g o p v o' : assign_val_evals o p v o' -> assign_val_evals (join g o) p v (join g o').
Proof. destruct 1 as [o v p vp o'' o''' Hr Hn ->]; exact (AssignValEvals _ _ _ _ _ _ (read_write_join _ _ _ _ _ _ _ Hr) Hn eq_refl). Qed.

Lemma scl_push_anon l v o : state_contains_loc l o -> state_contains_loc l (push_anon v o).
Proof.
  rewrite !scl_eps, !in_map_iff; intros (e & El & He); exists e; split; [exact El |].
  apply (Permutation_in _ (Permutation_sym (push_anon_eps v o))); apply in_or_app; right; exact He.
Qed.

Lemma assign_evals_join g o p r o' :
  assign_evals o p r o' -> (forall l, state_contains_loc l o' -> state_contains_loc l g -> state_contains_loc l o) ->
  assign_evals (join g o) p r (join g o').
Proof.
  destruct 1 as [o r v o1 p o2 Hr Ha]; intro H.
  refine (AssignEvals _ _ _ _ _ _ (rv_evals_join _ _ _ _ _ Hr _) (assign_val_evals_join _ _ _ _ _ Ha)).
  intros l Hl; apply H; destruct Ha as [? ? ? vp o'' ? (pi & _ & Hu) _ ->].
  exact (scl_push_anon _ _ _ (fp_applies_locs _ _ _ _ (state_updates_applies _ _ _ _ Hu) Hl)).
Qed.

Lemma pop_frame_join g o v o' : pop_frame o v o' -> pop_frame (join g o) v (join g o').
Proof.
  destruct 1 as [o fr v vi vl Hf Hli Hii Hb Hl].
  refine (PopFrame (join g o) (fr ++ frames g) v vi vl _ Hli Hii Hb Hl).
  unfold join; simpl; rewrite Hf; reflexivity.
Qed.

Lemma exit_fn_join g p r r' : exit_fn p r r' -> exit_fn p (join_res g r) (join_res g r').
Proof.
  destruct 1 as [p | p o | p v o o' o'' Hp Ha]; simpl; try constructor.
  exact (ExitRet _ _ _ _ _ (pop_frame_join _ _ _ _ Hp) (assign_val_evals_join _ _ _ _ _ Ha)).
Qed.

Lemma env_reorg_join g o o' : env_reorg o o' -> framable g o -> env_reorg (join g o) (join g o').
Proof.
  destruct 1 as [l v pi o o' Hn Hg | o o' fp l t Hb Ha Hf Hs Hu | o o1 o2 fp owner l v t Hb Ha Hf Hnl Hu Hg Hty
                 | a r abs_hd abs_tl an fr He]; intro Hfr.
  (* ReorgEndShrLoan *)
  - pose proof (give_back_applies _ _ _ _ _ Hg) as Hf.
    apply (ReorgEndShrLoan l v pi); [| exact (give_back_join _ _ _ _ _ _ Hg)].
    rewrite eps_shr_bor; intros [t C]; apply in_join_eps in C as [C | C]; [exact (Hn (proj2 (eps_shr_bor _ _) (ex_intro _ t C))) |].
    apply (loan_outside g o TShr l (ty_of v) Hfr); [exact (at_state_eps _ _ _ _ Hf eq_refl) |].
    apply scl_eps, in_map_iff; exists (EBorrow TShr l t); split; [reflexivity | exact C].
  (* ReorgEndShrBor *)
  - apply (ReorgEndShrBor _ _ fp l t Hb Ha (fp_applies_join _ _ _ _ Hf)); [| exact (state_updates_join _ _ _ _ _ Hu)].
    apply eps_shr_loan in Hs as [t' Hs]; apply eps_shr_loan; exists t'; apply in_join_eps; left; exact Hs.
  (* ReorgEndMutBor *)
  - exact (ReorgEndMutBor _ _ _ fp owner l v t Hb Ha (fp_applies_join _ _ _ _ Hf) Hnl
             (state_updates_join _ _ _ _ _ Hu) (give_back_join _ _ _ _ _ _ Hg) Hty).
  (* ReorgEndAbstraction *)
  - unfold join; simpl; rewrite <- !app_assoc; exact (ReorgEndAbstraction _ _ _ _ _ _ He).
Qed.

Lemma contains_loan_join g o e : In e (state_eps o) -> In e (state_eps (join g o)).
Proof. intro H; apply in_join_eps; left; exact H. Qed.

Lemma push_anon_join g v o : join g (push_anon v o) = push_anon v (join g o).
Proof. reflexivity. Qed.

Lemma push_abs_join g a o : join g (push_abs a o) = push_abs a (join g o).
Proof. reflexivity. Qed.

Lemma fresh_join g o o' l k t :
  ~ state_contains_loc l o -> framable g o' -> In (ELoan k l t) (state_eps o') -> ~ state_contains_loc l (join g o).
Proof. intros Hn Hf He C; apply scl_join in C as [C | C]; [exact (Hn C) | exact (loan_outside _ _ _ _ _ Hf He C)]. Qed.

Lemma le1_join g o o' : le1 o o' -> framable g o -> framable g o' -> le1 (join g o) (join g o').
Proof.
  intros H Hf Hf'; destruct H as [fr v an ab a Hta | fp v ov os Hv Hu Hnl Hnb Hni Hnp | fp ov ob v o' Hv Hu Hol Hin Hnp -> | fr an ab
                  | fr an abs_tl a0 a1 a Hm | k0 k1 fp v ob0 ob1 Hc Hb Hu | o l v o' Hcl -> | o o' fp l v Hin Hgb Hnc
                  | n k0 k1 v o o' Hc Hnb Hnm Hnbr Hcl [fps Hrep] | fr an abs1 abs2 Hp | fr an a a' abs_tl Hp
                  | fr anons1 anons2 ab Hp | t o | fr an abs_tl a l t Hcov | k0 k1 o Hpre Hc].
  - unfold join; simpl; rewrite <- app_assoc; exact (LeToAbs _ _ _ _ _ Hta).
  - exact (LeToSymbolic _ _ _ _ (fp_applies_join _ _ _ _ Hv) (state_updates_join _ _ _ _ _ Hu) Hnl Hnb Hni Hnp).
  - rewrite push_anon_join; exact (LeMoveValue _ _ _ _ _ (fp_applies_join _ _ _ _ Hv) (state_updates_join _ _ _ _ _ Hu) Hol Hin Hnp eq_refl).
  - unfold join; simpl; apply LeEmptyAbs.
  - unfold join; simpl; exact (LeMergeAbs _ _ _ _ _ _ Hm).
  - rewrite push_anon_join; apply (LeReborrowMutBorrow _ _ fp v _ (join g ob1));
      [| exact (fp_applies_join _ _ _ _ Hb) | exact (state_updates_join _ _ _ _ _ Hu)].
    apply (fresh_join _ _ _ _ TMut (ty_of v) Hc Hf'); apply (Permutation_in _ (Permutation_sym (push_anon_eps _ _))).
    apply in_or_app; left; simpl; auto.
  - rewrite push_anon_join; exact (LeFreshSharedBorrow _ _ _ _ (contains_join _ _ _ Hcl) eq_refl).
  - pose proof (give_back_applies _ _ _ _ _ Hgb) as Hv.
    apply (LeEndSharedLoan _ _ fp l v Hin (give_back_join _ _ _ _ _ _ Hgb)).
    intro C; apply scl_join in C as [C | C]; [exact (Hnc C) |].
    exact (loan_outside g o TShr l (ty_of v) Hf (at_state_eps _ _ _ _ Hv eq_refl) C).
  - rewrite push_abs_join; apply (LeReborrowSharedBorrow n k0 k1 v _ (join g o')); try assumption.
    + apply (fresh_join _ _ _ _ TShr (ty_of (strip_outer_loans v)) Hc Hf'); apply (Permutation_in _ (Permutation_sym (push_abs_eps _ _))).
      apply in_or_app; left; simpl; auto.
    + exact (contains_join _ _ _ Hcl).
    + exists fps; exact (replace_values_at_join _ _ _ _ _ _ Hrep).
  - unfold join; simpl; exact (LePermAbs _ _ _ _ (Permutation_app_tail _ Hp)).
  - unfold join; simpl; exact (LePermInAbs _ _ _ _ _ Hp).
  - unfold join; simpl; exact (LePermAnons _ _ _ _ (Permutation_app_tail _ Hp)).
  - rewrite push_anon_join; apply LeAnonValue.
  - unfold join; simpl; apply LeAbsDropCoveredBorrow.
    destruct Hcov as [l0 t0 v Hin Hc Hli]; refine (CoversUnder _ _ _ l0 t0 v Hin _ Hli).
    exact (contains_join g {| frames := fr; anons := an; abs := a :: abs_tl |} _ Hc).
  - assert (Hk : exists k t, In (ELoan k k0 t) (state_eps o)).
    { destruct Hpre as [Hs | [Hm _]];
        [apply eps_shr_loan in Hs as [t Hs]; exists TShr, t; exact Hs | apply eps_mut_loan in Hm as [t Hm]; exists TMut, t; exact Hm]. }
    destruct Hk as (k & t & Hk).
    assert (H0 : ~ state_contains_loc k0 g) by exact (loan_outside _ _ _ _ _ Hf Hk).
    assert (H1 : ~ state_contains_loc k1 g).
    { apply (loan_outside _ _ k _ t Hf'); rewrite relabel_state_eps; apply in_map_iff; exists (ELoan k k0 t); split; [| exact Hk].
      simpl; unfold ren; rewrite Nat.eqb_refl; reflexivity. }
    replace (join g (relabel_state k0 k1 o)) with (relabel_state k0 k1 (join g o))
      by (rewrite relabel_state_join, (relabel_state_absent _ _ g H0 H1); reflexivity).
    apply LeRename; [| intro C; apply scl_join in C as [C | C]; [exact (Hc C) | exact (H1 C)]].
    destruct Hpre as [Hs | [Hm Hb]]; [left | right; split].
    + apply eps_shr_loan in Hs as [t' Hs]; apply eps_shr_loan; exists t'; exact (contains_loan_join _ _ _ Hs).
    + apply eps_mut_loan in Hm as [t' Hm]; apply eps_mut_loan; exists t'; exact (contains_loan_join _ _ _ Hm).
    + apply eps_mut_bor in Hb as [t' Hb]; apply eps_mut_bor; exists t'; exact (contains_loan_join _ _ _ Hb).
Qed.

(** * Endpoints along a run *)

Lemma rv_eps o r v o' :
  rv_evals o r v o' -> exists X, Permutation (state_eps o' ++ val_eps v) (state_eps o ++ X) /\ grows (state_eps o) X.
Proof.
  destruct 1 as [o op v o' H | o o' p v l (pi & [_ Hfp] & Hu) _ _ Hf | o o' p pi v l [_ Hfp] _ _ Hs].
  - exists []; split; [pose proof (op_evals_eps _ _ _ _ H); perm_solve | intros e []].
  - exists [ELoan TMut l (ty_of v); EBorrow TMut l (ty_of v)]; split; [pose proof (state_updates_eps_at _ _ _ _ _ Hu Hfp); simpl in *; perm_solve |].
    pose proof (state_eps_fresh _ _ Hf); intros e [<- | [<- | []]]; left; assumption.
  - destruct Hs as [pi l0 v0 o | pi v l o o' _ _ Hf Hu | pi v l o r i dp2 lk vk _ _ Hf _ Hk].
    + exists [EBorrow TShr l0 (ty_of (VShrLoan l0 v0))]; split; [reflexivity |].
      intros e [<- | []]; right; exists (ty_of v0); exact (at_state_eps _ _ _ _ Hfp eq_refl).
    + exists [ELoan TShr l (ty_of v); EBorrow TShr l (ty_of v)]; split; [pose proof (state_updates_eps_at _ _ _ _ _ Hu Hfp); simpl in *; perm_solve |].
      pose proof (state_eps_fresh _ _ Hf); intros e [<- | [<- | []]]; left; assumption.
    + pose proof (push_abs_eps [VShrBor lk (ty_of vk); VShrLoan l (sym_of (ty_of v))] o) as Hp; simpl in Hp;
        rewrite sym_of_eps, ty_of_sym_of in Hp.
      exists [EBorrow TShr lk (ty_of vk); ELoan TShr l (ty_of v); EBorrow TShr l (ty_of v)]; split; [simpl; perm_solve |].
      pose proof (state_eps_fresh _ _ Hf); intros e [<- | [<- | [<- | []]]]; [right | left | left]; try assumption.
      exists (ty_of vk); exact (fp_eps _ _ _ _ Hk (or_introl eq_refl)).
Qed.

Lemma assign_eps o p r o' :
  assign_evals o p r o' -> exists X, Permutation (state_eps o') (state_eps o ++ X) /\ grows (state_eps o) X.
Proof.
  destruct 1 as [o r v o1 p o2 Hr Ha]; pose proof (assign_val_eps _ _ _ _ Ha) as Hp.
  destruct (rv_eps _ _ _ _ Hr) as (X & Hq & HX); exists X; split; [perm_solve | exact HX].
Qed.

Lemma sym_write_eps o pi t w o' :
  fp_applies pi o (VSymbolic t) -> state_updates pi o w o' -> val_eps w = [] -> Permutation (state_eps o') (state_eps o).
Proof. intros Hv Hu Hw; pose proof (state_updates_eps_at _ _ _ _ _ Hu Hv) as Hp; rewrite Hw in Hp; simpl in Hp; rewrite !app_nil_r in Hp; exact Hp. Qed.

(** ** Borrows whose loan is outside *)

Lemma orphan_eps l o :
  orphan_bor l o <->
  ((exists t, In (EBorrow TMut l t) (state_eps o)) \/ (exists t, In (EBorrow TShr l t) (state_eps o))) /\
  ~ (exists t, In (ELoan TMut l t) (state_eps o)) /\ ~ (exists t, In (ELoan TShr l t) (state_eps o)).
Proof. unfold orphan_bor, state_has_borrow; rewrite eps_mut_bor, eps_shr_bor, eps_mut_loan, eps_shr_loan; reflexivity. Qed.

Lemma orphan_keep l o o' :
  orphan_bor l o -> (forall e, ep_label e = l -> In e (state_eps o') <-> In e (state_eps o)) -> orphan_bor l o'.
Proof.
  intros Ho H; apply orphan_eps in Ho; apply orphan_eps.
  assert (Hx : forall f : ty -> endpoint, (forall t, ep_label (f t) = l) ->
                 (exists t, In (f t) (state_eps o')) <-> (exists t, In (f t) (state_eps o)))
    by (intros f Hf; split; intros [t Ht]; exists t; apply (H _ (Hf t)); exact Ht).
  pose proof (Hx (EBorrow TMut l) (fun _ => eq_refl)); pose proof (Hx (EBorrow TShr l) (fun _ => eq_refl));
    pose proof (Hx (ELoan TMut l) (fun _ => eq_refl)); pose proof (Hx (ELoan TShr l) (fun _ => eq_refl)); tauto.
Qed.

Lemma orphan_shrink l o o' X :
  orphan_bor l o -> Permutation (state_eps o' ++ X) (state_eps o) ->
  (forall e, In e X -> exists k t, In (ELoan k (ep_label e) t) (state_eps o)) -> orphan_bor l o'.
Proof.
  intros Ho Hp HX; apply (orphan_keep _ _ _ Ho); intros e El; split; intro He.
  - apply (Permutation_in _ Hp); apply in_or_app; left; exact He.
  - apply (Permutation_in _ (Permutation_sym Hp)) in He; apply in_app_or in He as [He | He]; [exact He |].
    exfalso; destruct (HX _ He) as (k & t & Hk); rewrite El in Hk; apply orphan_eps in Ho as (_ & Hm & Hs).
    destruct k; [apply Hm | apply Hs]; exists t; exact Hk.
Qed.

Lemma orphan_grow l o o' X :
  orphan_bor l o -> Permutation (state_eps o') (state_eps o ++ X) -> grows (state_eps o) X -> orphan_bor l o'.
Proof.
  intros Ho Hp HX; apply (orphan_keep _ _ _ Ho); intros e El; split; intro He.
  - apply (Permutation_in _ Hp) in He; apply in_app_or in He as [He | He]; [exact He |].
    exfalso; apply orphan_eps in Ho as (Hb & Hm & Hs); destruct (HX _ He) as [Hf | [t Hl]]; rewrite El in *; [| apply Hs; exists t; exact Hl].
    destruct Hb as [[t Hb] | [t Hb]]; exact (Hf _ Hb eq_refl).
  - apply (Permutation_in _ (Permutation_sym Hp)); apply in_or_app; left; exact He.
Qed.

Lemma orphan_perm l o o' : orphan_bor l o -> Permutation (state_eps o') (state_eps o) -> orphan_bor l o'.
Proof. intros Ho Hp; apply (orphan_keep _ _ _ Ho); intros e _; split; apply Permutation_in; [| apply Permutation_sym]; exact Hp. Qed.

Lemma orphan_contains l o : orphan_bor l o -> state_contains_loc l o.
Proof.
  intro Ho; apply orphan_eps in Ho as ([[t Hb] | [t Hb]] & _); apply scl_eps, in_map_iff; eexists; split; [| exact Hb | | exact Hb]; reflexivity.
Qed.

Lemma labels_ok_fix F g P A o l : labels_ok F g P A -> P l -> state_contains_loc l (relabel A o) <-> state_contains_loc l o.
Proof.
  intros HA Hl; apply relabel_fixed_scl; eapply Forall_impl; [| exact HA].
  intros p (_ & _ & H0 & H1); split; intro E; subst; contradiction.
Qed.

(** * Results *)

Lemma join_results_app g A B : join_results g (A ++ B) = join_results g A ++ join_results g B.
Proof. apply map_app. Qed.

Lemma join_results_concat g L : join_results g (concat L) = concat (map (join_results g) L).
Proof. apply concat_map. Qed.

Lemma unit_states_join g R : unit_states (join_results g R) = map (join g) (unit_states R).
Proof. induction R as [| [| [] o] R IH]; simpl; rewrite ?IH; reflexivity. Qed.

Lemma non_unit_join g R : non_unit (join_results g R) = join_results g (non_unit R).
Proof. induction R as [| [| [] o] R IH]; simpl; rewrite ?IH; reflexivity. Qed.

Lemma in_unit_states o R : In o (unit_states R) <-> In (Finished RUnit o) R.
Proof.
  unfold unit_states; rewrite in_flat_map; split.
  - intros (r & Hr & Ho); destruct r as [| [] o']; simpl in Ho; try contradiction; destruct Ho as [<- | []]; exact Hr.
  - intro H; exists (Finished RUnit o); split; [exact H | left; reflexivity].
Qed.

Lemma lifted_join pr g s n os (Q : list stmt_res -> Prop) :
  (forall o, In o os -> exists Ri, stmt_evals pr (join g o) s n (join_results g Ri) /\ Q Ri) ->
  exists Ris, stmt_evals_lifted pr (map (join g) os) s n (map (join_results g) Ris) /\ Forall Q Ris.
Proof.
  induction os as [| o os IH]; intro H; [exists []; split; constructor |].
  destruct (H o (or_introl eq_refl)) as (Ri & Hi & Qi); destruct IH as (Ris & Hl & HQ); [intros; apply H; right; assumption |].
  exists (Ri :: Ris); split; [simpl; constructor; assumption | constructor; assumption].
Qed.

Lemma single_res F g P tag o A :
  labels_ok F g P A -> orphan_borrows P o -> framable g (relabel A o) ->
  results_relabeled F g P [Finished tag o] [Finished tag (relabel A o)] /\ results_framable g [Finished tag (relabel A o)].
Proof.
  intros HA Ho Hf; split; [intros r' [<- | []]; exists (Finished tag o); split; [left; reflexivity | constructor; assumption] |].
  constructor; [exact Hf | constructor].
Qed.

Lemma exit_relabel A p o o' :
  exit_fn p (Finished RRet o) (Finished RUnit o') -> exit_fn p (Finished RRet (relabel A o)) (Finished RUnit (relabel A o')).
Proof. revert o o'; apply (relabel_lift (fun o o' => exit_fn p (Finished RRet o) (Finished RUnit o'))); intros; exact (exit_fn_relabel _ _ _ _ _ H). Qed.

Lemma exit_lifted_join F g P p R R' FR :
  results_relabeled F g P R R' -> results_framable g R' -> exit_fn_lifted p R FR ->
  exists FR', results_relabeled F g P FR FR' /\ results_framable g FR' /\
    exit_fn_lifted p (join_results g R') (join_results g FR').
Proof.
  intros Hr Hf He; induction R' as [| r' R' IH]; [exists []; split; [intros _ [] | split; constructor] |].
  destruct IH as (FR' & Hr' & Hf' & He'); [intros x Hx; apply Hr; right; exact Hx | inversion Hf; assumption |].
  destruct (Hr r' (or_introl eq_refl)) as (r & Hin & Hrr).
  destruct (Forall2_forall _ _ _ He _ Hin) as (fr & Hfr & Hx).
  assert (Hfr' : res_framable g r') by (inversion Hf; assumption).
  assert (Hfx : exists fr', res_relabeled F g P fr fr' /\ res_framable g fr' /\ exit_fn p (join_res g r') (join_res g fr')).
  { destruct Hrr as [| tag o A HA Ho]; [inversion Hx; subst; exists NoFuel; repeat constructor |].
    inversion Hx as [| p' o0 | p' v o0 o1 o2 Hp Ha]; subst.
    - exists (Finished RPanic (relabel A o)); split; [constructor; assumption | split; [exact Hfr' | constructor]].
    - pose proof (exit_relabel A _ _ _ Hx) as Hx'.
      exists (Finished RUnit (relabel A o2)); split; [constructor; [exact HA |] | split].
      + intros l Hl; exact (orphan_perm _ _ _ (Ho l Hl) (exit_eps _ _ _ Hx)).
      + exact (framable_perm _ _ _ Hfr' (exit_eps _ _ _ Hx')).
      + exact (exit_fn_join _ _ _ _ Hx'). }
  destruct Hfx as (fr' & Hrr' & Hff' & Hex).
  exists (fr' :: FR'); split; [| split; [constructor; assumption | constructor; assumption]].
  intros x [<- | Hx']; [exists fr; split; assumption | exact (Hr' _ Hx')].
Qed.

(** * Runs *)

Lemma framing_preserves_eval (global local F : state) (P : loc -> Prop) pr s n R :
  framable global local -> orphan_borrows P local ->
  stmt_evals pr local s n R ->
  exists R', results_relabeled F global P R R' /\ results_framable global R' /\
    stmt_evals pr (join global local) s n (join_results global R').
Proof.
  intros Hf Ho Hr.
  enough (EN : forall A, labels_ok F global P A -> orphan_borrows P local -> framable global (relabel A local) ->
            exists R', results_relabeled F global P R R' /\ results_framable global R' /\
              stmt_evals pr (join global (relabel A local)) s n (join_results global R'))
    by exact (EN [] (Forall_nil _) Ho Hf).
  clear Hf Ho; revert local s n R Hr.
  apply (stmt_evals_easy_induction (fun o s n R => forall A, labels_ok F global P A -> orphan_borrows P o ->
            framable global (relabel A o) -> exists R', results_relabeled F global P R R' /\ results_framable global R' /\
              stmt_evals pr (join global (relabel A o)) s n (join_results global R'))).
  (* EStepZero *)
  - intros o s A _ _ _; exists [NoFuel]; split; [intros r' [<- | []]; exists NoFuel; split; [left; reflexivity | constructor] |].
    split; [repeat constructor | apply EStepZero].
  (* EReturn *)
  - intros o n A HA Ho Hf; exists [Finished RRet (relabel A o)]; destruct (single_res F _ P RRet o A HA Ho Hf) as [H1 H2].
    split; [exact H1 | split; [exact H2 | apply EReturn]].
  (* EPanic *)
  - intros o n A HA Ho Hf; exists [Finished RPanic (relabel A o)]; destruct (single_res F _ P RPanic o A HA Ho Hf) as [H1 H2].
    split; [exact H1 | split; [exact H2 | apply EPanic]].
  (* EReorg *)
  - intros o0 o1 s R n Hre _ IH A HA Ho Hf.
    pose proof (relabel_lift env_reorg env_reorg_relabel A _ _ Hre) as Hre'.
    destruct (env_reorg_eps _ _ Hre) as (X & Hp & HX).
    destruct (env_reorg_eps _ _ Hre') as (X' & Hp' & _).
    destruct (IH A HA (fun l Hl => orphan_shrink _ _ _ X (Ho l Hl) Hp HX)) as (R' & H1 & H2 & H3).
    { apply (framable_sub _ _ _ Hf); intros e He; apply (Permutation_in _ Hp'); apply in_or_app; left; exact He. }
    exists R'; split; [exact H1 | split; [exact H2 | exact (EReorg _ _ _ _ _ _ (env_reorg_join _ _ _ Hre' Hf) H3)]].
  (* ESeq *)
  - intros o s0 s1 n R0 L _ IH0 _ IHL A HA Ho Hf.
    destruct (IH0 A HA Ho Hf) as (R0' & Hr0 & Hf0 & He0).
    destruct (lifted_join pr global s1 (n + 1) (unit_states R0')
                (fun Ri => results_framable global Ri /\ exists ssi, In ssi L /\ results_relabeled F global P ssi Ri))
      as (Ris & HL & HQ).
    { intros oi' Hi; apply in_unit_states in Hi.
      destruct (Hr0 _ Hi) as (r & Hr & Hrr); inversion Hrr as [| tag oi Ai HAi Hoi E1 E2]; subst.
      apply in_unit_states in Hr; destruct (Forall2_forall _ _ _ IHL _ Hr) as (ssi & Hssi & IHi).
      assert (Hfi : framable global (relabel Ai oi)) by (unfold results_framable in Hf0; rewrite Forall_forall in Hf0; exact (Hf0 _ Hi)).
      destruct (IHi Ai HAi Hoi Hfi) as (Ri & Hri & Hfri & Hei).
      exists Ri; split; [exact Hei | split; [exact Hfri | exists ssi; split; assumption]]. }
    exists (concat Ris ++ non_unit R0'); split; [| split].
    + intros r' Hin; apply in_app_or in Hin as [Hin | Hin].
      * apply in_concat in Hin as (Ri & HRi & Hr'); rewrite Forall_forall in HQ; destruct (HQ _ HRi) as (_ & ssi & Hssi & Hri).
        destruct (Hri _ Hr') as (r & Hr & Hrr); exists r; split; [| exact Hrr].
        apply in_or_app; left; apply in_concat; exists ssi; split; assumption.
      * unfold non_unit in Hin; apply filter_In in Hin as [Hin Hnu].
        destruct (Hr0 _ Hin) as (r & Hr & Hrr); exists r; split; [| exact Hrr].
        apply in_or_app; right; unfold non_unit; apply filter_In; split; [exact Hr |].
        destruct Hrr; [reflexivity | exact Hnu].
    + unfold results_framable; apply Forall_app; split.
      * apply Forall_forall; intros r' Hin; apply in_concat in Hin as (Ri & HRi & Hr').
        rewrite Forall_forall in HQ; destruct (HQ _ HRi) as (Hfr & _); unfold results_framable in Hfr; rewrite Forall_forall in Hfr; exact (Hfr _ Hr').
      * apply Forall_forall; intros r' Hin; unfold non_unit in Hin; apply filter_In in Hin as [Hin _].
        unfold results_framable in Hf0; rewrite Forall_forall in Hf0; exact (Hf0 _ Hin).
    + rewrite join_results_app, join_results_concat, <- non_unit_join.
      apply (ESeq _ _ _ _ _ _ _ He0); rewrite unit_states_join; exact HL.
  (* EAssign *)
  - intros o p r o' n Ha A HA Ho Hf.
    set (orr := relabel A o).
    pose proof (relabel_lift (fun a b => assign_evals a p r b) (fun l0 l1 a b H => assign_evals_relabel l0 l1 _ _ _ _ H) A _ _ Ha) as Har.
    destruct (evict (relabel A o') (map ep_label (state_eps orr)) (map ep_label (state_eps F)) (map ep_label (state_eps global)))
      as (S & HS & Hev).
    assert (Hfix : relabel S orr = orr).
    { apply relabel_absent; eapply Forall_impl; [| exact HS]; intros q (_ & H1 & H2 & _); split; rewrite scl_eps; assumption. }
    pose proof (relabel_lift (fun a b => assign_evals a p r b) (fun l0 l1 a b H => assign_evals_relabel l0 l1 _ _ _ _ H) S _ _ Har) as Har2.
    fold orr in Har2; rewrite Hfix, <- relabel_app in Har2.
    assert (Hin : forall l, state_contains_loc l (relabel (S ++ A) o') -> state_contains_loc l global -> state_contains_loc l orr).
    { intros l Hl Hg; rewrite relabel_app in Hl; apply scl_eps; apply scl_eps in Hg; exact (Hev l Hl Hg). }
    destruct (assign_eps _ _ _ _ Ha) as (X & Hp & HX).
    destruct (assign_eps _ _ _ _ Har2) as (X' & Hp' & HX').
    assert (HA' : labels_ok F global P (S ++ A)).
    { apply Forall_app; split; [| exact HA]; eapply Forall_impl; [| exact HS]; intros [k k'] (H1 & H2 & H3 & H4); simpl in *.
      repeat split.
      - apply scl_eps; exact H1.
      - rewrite scl_eps; exact H4.
      - intro Hk; apply H2, scl_eps; apply (labels_ok_fix _ _ _ _ _ _ HA Hk), orphan_contains, (Ho _ Hk).
      - intro Hk; apply H3, scl_eps; apply (labels_ok_fix _ _ _ _ _ _ HA Hk), orphan_contains, (Ho _ Hk). }
    exists [Finished RUnit (relabel (S ++ A) o')].
    destruct (single_res F global P RUnit o' (S ++ A) HA' (fun l Hl => orphan_grow _ _ _ X (Ho l Hl) Hp HX)
                (framable_grow _ _ _ _ Hf Hp' HX' Hin)) as [H1 H2].
    split; [exact H1 | split; [exact H2 | apply EAssign; exact (assign_evals_join _ _ _ _ _ Har2 Hin)]].
  (* EMatchSymbolic *)
  - intros o o0 o1 p pi pi' v pr' l stm0 stm1 t0 t1 R0 R1 n Hra Hv Hu0 Hu1 _ IH0 _ IH1 A HA Ho Hf.
    assert (Hsym : fp_applies pi' o (VSymbolic (TSum t0 t1))).
    { destruct Hra as [_ Hfp]; destruct Hv as [[-> ->] | [-> ->]]; [exact Hfp |].
      exact (fp_applies_unloan _ _ _ _ Hfp). }
    pose proof (read_at_relabels A _ _ _ _ _ Hra) as Hra'.
    pose proof (state_updates_relabels A _ _ _ _ Hu0) as Hu0'; rewrite relabel_vals_left, relabel_vals_sym in Hu0'.
    pose proof (state_updates_relabels A _ _ _ _ Hu1) as Hu1'; rewrite relabel_vals_right, relabel_vals_sym in Hu1'.
    pose proof (fp_applies_relabels A _ _ _ Hsym) as Hsym'; rewrite relabel_vals_symbolic in Hsym'.
    assert (Hw0 : val_eps (VLeft (sym_of t0) t1) = []) by apply sym_of_eps.
    assert (Hw1 : val_eps (VRight t0 (sym_of t1)) = []) by apply sym_of_eps.
    destruct (IH0 A HA (fun l Hl => orphan_perm _ _ _ (Ho l Hl) (sym_write_eps _ _ _ _ _ Hsym Hu0 Hw0))
                (framable_perm _ _ _ Hf (sym_write_eps _ _ _ _ _ Hsym' Hu0' Hw0))) as (R0' & H01 & H02 & H03).
    destruct (IH1 A HA (fun l Hl => orphan_perm _ _ _ (Ho l Hl) (sym_write_eps _ _ _ _ _ Hsym Hu1 Hw1))
                (framable_perm _ _ _ Hf (sym_write_eps _ _ _ _ _ Hsym' Hu1' Hw1))) as (R1' & H11 & H12 & H13).
    exists (R0' ++ R1'); split; [| split].
    + intros r' Hin; apply in_app_or in Hin as [Hin | Hin];
        [destruct (H01 _ Hin) as (r & Hr & Hrr) | destruct (H11 _ Hin) as (r & Hr & Hrr)];
        exists r; split; try exact Hrr; apply in_or_app; [left | right]; exact Hr.
    + unfold results_framable in *; apply Forall_app; split; assumption.
    + rewrite join_results_app; destruct Hv as [[-> ->] | [-> ->]].
      * rewrite relabel_vals_symbolic in Hra'.
        eapply (EMatchSymbolic _ _ _ _ _ _ _ _ 0); [exact (read_at_join _ _ _ _ _ _ Hra') | left; split; reflexivity
          | exact (state_updates_join _ _ _ _ _ Hu0') | exact (state_updates_join _ _ _ _ _ Hu1') | exact H03 | exact H13].
      * destruct (relabel_vals_loan A l (VSymbolic (TSum t0 t1))) as [l' E]; rewrite E, relabel_vals_symbolic in Hra'.
        eapply (EMatchSymbolic _ _ _ _ _ _ _ _ l'); [exact (read_at_join _ _ _ _ _ _ Hra') | right; split; reflexivity
          | exact (state_updates_join _ _ _ _ _ Hu0') | exact (state_updates_join _ _ _ _ _ Hu1') | exact H03 | exact H13].
  (* EMatchLeft *)
  - intros o p l v v' t s1 s2 n R Hr Hv _ IH A HA Ho Hf.
    destruct (IH A HA Ho Hf) as (R' & H1 & H2 & H3); exists R'; split; [exact H1 | split; [exact H2 |]].
    pose proof (read_relabels A _ _ _ _ Hr) as Hr'; destruct Hv as [-> | ->].
    + rewrite relabel_vals_left in Hr'; exact (EMatchLeft _ _ _ 0 _ _ _ _ _ _ _ (read_join _ _ _ _ _ Hr') (or_introl eq_refl) H3).
    + destruct (relabel_vals_loan A l (VLeft v' t)) as [l' E]; rewrite E, relabel_vals_left in Hr'.
      exact (EMatchLeft _ _ _ l' _ _ _ _ _ _ _ (read_join _ _ _ _ _ Hr') (or_intror eq_refl) H3).
  (* EMatchRight *)
  - intros o p l v v' t s1 s2 R n Hr Hv _ IH A HA Ho Hf.
    destruct (IH A HA Ho Hf) as (R' & H1 & H2 & H3); exists R'; split; [exact H1 | split; [exact H2 |]].
    pose proof (read_relabels A _ _ _ _ Hr) as Hr'; destruct Hv as [-> | ->].
    + rewrite relabel_vals_right in Hr'; exact (EMatchRight _ _ 0 _ _ _ _ _ _ _ _ (read_join _ _ _ _ _ Hr') (or_introl eq_refl) H3).
    + destruct (relabel_vals_loan A l (VRight t v')) as [l' E]; rewrite E, relabel_vals_right in Hr'.
      exact (EMatchRight _ _ l' _ _ _ _ _ _ _ _ (read_join _ _ _ _ _ Hr') (or_intror eq_refl) H3).
  (* ECall *)
  - intros fn0 fndec op opv o0 om p n body_res fn_res Hin Hop Hty o_begin _ IH Hex A HA Ho Hf.
    pose proof (call_entry_eps _ _ _ _ (local fndec) (ret fndec) Hop) as Hp.
    pose proof (op_evals_relabels A _ _ _ _ Hop) as Hop'.
    assert (Erb : relabel A o_begin =
      {| frames := {| locv := bot_of (local fndec); inv := relabel_vals A opv; retv := bot_of (ret fndec) |} :: frames (relabel A om);
         anons := anons (relabel A om); abs := abs (relabel A om) |})
      by (unfold o_begin; rewrite (relabel_push_frame A _ om); simpl; rewrite !relabel_vals_bot; reflexivity).
    assert (Hfb : framable global (relabel A o_begin))
      by (rewrite Erb; exact (framable_perm _ _ _ Hf (call_entry_eps _ _ _ _ _ _ Hop'))).
    destruct (IH A HA (fun l Hl => orphan_perm _ _ _ (Ho l Hl) Hp) Hfb) as (R' & H1 & H2 & H3).
    destruct (exit_lifted_join F global P p _ _ _ H1 H2 Hex) as (FR' & G1 & G2 & G3).
    exists FR'; split; [exact G1 | split; [exact G2 |]]; rewrite Erb in H3.
    exact (ECall fn0 pr fndec op (relabel_vals A opv) _ _ p n _ _ Hin (op_evals_join _ _ _ _ _ Hop')
             (eq_trans (relabel_vals_ty A opv) Hty) H3 G3).
  (* ENil *)
  - intros o n A HA Ho Hf; exists [Finished RUnit (relabel A o)]; destruct (single_res F _ P RUnit o A HA Ho Hf) as [H1 H2].
    split; [exact H1 | split; [exact H2 | apply ENil]].
Qed.

(** * Refinement *)

Definition label_step (l : loc) (es es' : list endpoint) : Prop :=
  (forall e, ep_label e = l -> In e es' <-> In e es) \/
  ((exists k t, In (ELoan k l t) es') /\ (fresh_in l es \/ exists k t, In (ELoan k l t) es)) \/
  (fresh_in l es' /\ exists k t, In (ELoan k l t) es).

Lemma step_same l es es' R D :
  Permutation (es' ++ R) (es ++ D) -> (forall e, In e R -> ep_label e <> l) -> (forall e, In e D -> ep_label e <> l) ->
  label_step l es es'.
Proof.
  intros Hp HR HD; left; intros e El; split; intro He.
  - assert (H : In e (es ++ D)) by (apply (Permutation_in _ Hp), in_or_app; left; exact He).
    apply in_app_or in H as [H | H]; [exact H | exfalso; exact (HD _ H El)].
  - assert (H : In e (es' ++ R)) by (apply (Permutation_in _ (Permutation_sym Hp)), in_or_app; left; exact He).
    apply in_app_or in H as [H | H]; [exact H | exfalso; exact (HR _ H El)].
Qed.

Lemma step_perm l es es' : Permutation es' es -> label_step l es es'.
Proof. intro Hp; apply (step_same l es es' [] []); [rewrite !app_nil_r; exact Hp | intros _ [] | intros _ []]. Qed.

Lemma own_twice es A B e e' : own es -> Permutation (A ++ B) es -> In e A -> In e' B ->
  (exists k t k' t', e = ELoan k (ep_label e) t /\ e' = ELoan k' (ep_label e) t') \/
  (exists t t', e = EBorrow TMut (ep_label e) t /\ e' = EBorrow TMut (ep_label e) t') -> False.
Proof.
  intros [Hl _ Hm] Hp HA HB He.
  apply in_split in HA as (A1 & A2 & ->); apply in_split in HB as (B1 & B2 & ->).
  assert (Hq : Permutation es (e :: e' :: (A1 ++ A2) ++ B1 ++ B2)) by (rewrite <- Hp; perm_solve).
  destruct He as [(k & t & k' & t' & Ee & Ee') | (t & t' & Ee & Ee')]; rewrite Ee' in Hq; rewrite Ee in Hq at 1;
    [unfold loan_labs in Hl; pose proof (Permutation_NoDup (Permutation_flat_map _ Hq) Hl) as N
    | unfold mut_labs in Hm; pose proof (Permutation_NoDup (Permutation_flat_map _ Hq) Hm) as N];
    simpl in N; inversion N as [| ? ? Hn _]; apply Hn; left; reflexivity.
Qed.

Lemma abs_eps_in o a e : In a (abs o) -> In e (flat_map val_eps a) -> In e (state_eps o).
Proof.
  destruct o as [fr an ab]; intros Ha He; rewrite state_eps_parts; simpl in *; apply in_or_app; right; apply in_or_app; right.
  apply in_flat_map in He as (x & Hx & He); apply in_flat_map; exists x; split; [apply in_concat; exists a; split; assumption | exact He].
Qed.

Lemma le1_label o o' l : le1 o o' -> own (state_eps o) -> label_step l (state_eps o) (state_eps o').
Proof.
  intros H Ho; destruct H as [fr v an ab a Hta | fp v ov os Hv Hu Hnl Hnb Hni Hnp | fp ov ob v o' Hv Hu Hol Hin Hnp -> | fr an ab
                  | fr an abs_tl a0 a1 a Hm | k0 k1 fp v ob0 ob1 Hc Hb Hu | o l' v o' Hcl -> | o o' fp l' v Hin Hgb Hnc
                  | n k0 k1 v o o' Hc Hnb Hnm Hnbr Hcl [fps Hrep] | fr an abs1 abs2 Hp | fr an a a' abs_tl Hp
                  | fr anons1 anons2 ab Hp | t o | fr an abs_tl a l' t Hcov | k0 k1 o Hpre Hc].
  (* LeToAbs *)
  - apply step_perm; pose proof (to_abs_eps _ _ Hta); rewrite !state_eps_parts, concat_app, flat_map_app; simpl; perm_solve.
  (* LeToSymbolic *)
  - apply step_perm; pose proof (state_updates_eps_at _ _ _ _ _ Hu Hv) as Hp; rewrite (no_locs_eps _ Hnl) in Hp; simpl in Hp.
    rewrite !app_nil_r in Hp; exact Hp.
  (* LeMoveValue *)
  - apply step_perm; pose proof (push_anon_eps v ob); pose proof (state_updates_eps_at _ _ _ _ _ Hu Hv); simpl in *; perm_solve.
  (* LeEmptyAbs *)
  - apply step_perm; rewrite !state_eps_parts; reflexivity.
  (* LeMergeAbs *)
  - destruct (merge_abs_eps _ _ _ Hm) as (X & HX & HXs & HXe).
    assert (Hp : Permutation (state_eps {| frames := fr; anons := an; abs := a :: abs_tl |} ++ X)
                             (state_eps {| frames := fr; anons := an; abs := a0 :: a1 :: abs_tl |}))
      by (rewrite !state_eps_parts; simpl; rewrite !flat_map_app; perm_solve).
    destruct (in_dec Nat.eq_dec l (map ep_label X)) as [Hl | Hl].
    2:{ apply (step_same l _ _ _ [] (eq_ind_r (fun x => Permutation _ x) Hp (app_nil_r _))); [| intros _ []].
        intros e He El; apply Hl; rewrite <- El; apply in_map; exact He. }
    apply in_map_iff in Hl as (e0 & E0 & He0); subst l.
    destruct (HXe _ He0) as [(t & _ & Hl1 & Hm2) | ((t & Ee) & t' & Hs)].
    + right; right; split; [| exists TMut, t; apply (Permutation_in _ Hp), in_or_app; right; exact Hl1].
      intros e He El.
      assert (Ho' : In e (state_eps {| frames := fr; anons := an; abs := a0 :: a1 :: abs_tl |}))
        by (apply (Permutation_in _ Hp), in_or_app; left; exact He).
      assert (Hk : ep_kind e = TMut) by (rewrite (own_kinds _ Ho _ _ Ho' (Permutation_in _ Hp (in_or_app _ _ _ (or_intror Hl1))) El); reflexivity).
      destruct e as [k l1 t1 | k l1 t1]; simpl in Hk, El; subst k.
      * apply (own_twice _ _ _ _ (ELoan TMut l1 t) Ho Hp He); [rewrite El; exact Hl1 | left; exists TMut, t1, TMut, t; split; reflexivity].
      * apply (own_twice _ _ _ _ (EBorrow TMut l1 t) Ho Hp He); [rewrite El; exact Hm2 | right; exists t1, t; split; reflexivity].
    + assert (Hs' : In (ELoan TShr (ep_label e0) t') (state_eps {| frames := fr; anons := an; abs := a0 :: a1 :: abs_tl |}))
        by (apply (abs_eps_in _ a0); [left; reflexivity | exact Hs]).
      right; left; split; [exists TShr, t' | right; exists TShr, t'; exact Hs'].
      apply (Permutation_in _ (Permutation_sym Hp)) in Hs'; apply in_app_or in Hs' as [Hs' | Hs']; [exact Hs' | exfalso; exact (HXs _ _ Hs')].
  (* LeReborrowMutBorrow *)
  - pose proof (push_anon_eps (VMutBor k0 (VMutLoan k1 (ty_of v))) ob1).
    pose proof (state_updates_eps_at _ _ _ _ _ Hu Hb).
    assert (Hp : Permutation (state_eps (push_anon (VMutBor k0 (VMutLoan k1 (ty_of v))) ob1) ++ [])
                             (state_eps ob0 ++ [ELoan TMut k1 (ty_of v); EBorrow TMut k1 (ty_of v)])) by (simpl in *; perm_solve).
    destruct (Nat.eq_dec l k1) as [-> | Hl].
    + right; left; split; [exists TMut, (ty_of v) | left; exact (state_eps_fresh _ _ Hc)].
      rewrite app_nil_r in Hp; apply (Permutation_in _ (Permutation_sym Hp)), in_or_app; right; left; reflexivity.
    + apply (step_same l _ _ _ _ Hp); [intros _ [] | intros e [<- | [<- | []]]; simpl; congruence].
  (* LeFreshSharedBorrow *)
  - pose proof (push_anon_eps (VShrBor l' (ty_of v)) o) as Hp; simpl in Hp.
    pose proof (contains_loan_eps _ _ _ Hcl) as Hk.
    destruct (Nat.eq_dec l l') as [-> | Hl].
    + right; left; split; [exists TShr, (ty_of v); apply (Permutation_in _ (Permutation_sym Hp)); right; exact Hk | right; exists TShr, (ty_of v); exact Hk].
    + apply (step_same l _ _ [] [EBorrow TShr l' (ty_of v)]); [rewrite app_nil_r; perm_solve | intros _ [] | intros e [<- | []]; simpl; congruence].
  (* LeEndSharedLoan *)
  - pose proof (give_back_applies _ _ _ _ _ Hgb) as Hv.
    pose proof (end_shared_loan_eps _ _ _ _ _ Hgb) as Hp.
    assert (Hq : Permutation (state_eps o' ++ [ELoan TShr l' (ty_of v)]) (state_eps o ++ [])) by perm_solve.
    destruct (Nat.eq_dec l l') as [-> | Hl].
    + right; right; split; [exact (state_eps_fresh _ _ Hnc) | exists TShr, (ty_of v); exact (at_state_eps _ _ _ _ Hv eq_refl)].
    + apply (step_same l _ _ _ _ Hq); [intros e [<- | []]; simpl; congruence | intros _ []].
  (* LeReborrowSharedBorrow *)
  - pose proof (replace_values_at_eps _ _ _ _ _ Hrep) as Hp; rewrite !repeat_shr_eps in Hp.
    pose proof (push_abs_eps [VShrBor k0 (ty_of v); VShrLoan k1 (strip_outer_loans v)] o') as Hq; simpl in Hq;
      rewrite strip_outer_loans_eps, ty_of_strip_outer_loans in Hq by assumption.
    assert (Hr : Permutation (state_eps (push_abs [VShrBor k0 (ty_of v); VShrLoan k1 (strip_outer_loans v)] o') ++ repeat (EBorrow TShr k0 (ty_of v)) n)
                             (state_eps o ++ EBorrow TShr k0 (ty_of v) :: ELoan TShr k1 (ty_of v) :: repeat (EBorrow TShr k1 (ty_of v)) n))
      by perm_solve.
    pose proof (contains_loan_eps _ _ _ Hcl) as Hl0.
    destruct (Nat.eq_dec l k1) as [-> | Hl1]; [| destruct (Nat.eq_dec l k0) as [-> | Hl0']].
    + right; left; split; [exists TShr, (ty_of v); apply (Permutation_in _ (Permutation_sym Hq)); simpl; auto | left; exact (state_eps_fresh _ _ Hc)].
    + right; left; split; [exists TShr, (ty_of v) | right; exists TShr, (ty_of v); exact Hl0].
      assert (H : In (ELoan TShr k0 (ty_of v)) (state_eps (push_abs [VShrBor k0 (ty_of v); VShrLoan k1 (strip_outer_loans v)] o')
                                                ++ repeat (EBorrow TShr k0 (ty_of v)) n))
        by (apply (Permutation_in _ (Permutation_sym Hr)), in_or_app; left; exact Hl0).
      apply in_app_or in H as [H | H]; [exact H | apply repeat_spec in H; discriminate].
    + apply (step_same l _ _ _ _ Hr); intros e He.
      * apply repeat_spec in He; subst; simpl; congruence.
      * destruct He as [<- | [<- | He]]; [simpl; congruence | simpl; congruence | apply repeat_spec in He; subst; simpl; congruence].
  (* LePermAbs *)
  - apply step_perm; rewrite !state_eps_parts; apply Permutation_app_head, Permutation_app_head.
    apply Permutation_flat_map; change (Permutation (flat_map (fun a => a) abs2) (flat_map (fun a => a) abs1)).
    apply Permutation_flat_map, Permutation_sym, Hp.
  (* LePermInAbs *)
  - apply step_perm; rewrite !state_eps_parts; apply Permutation_app_head, Permutation_app_head; simpl;
      rewrite !flat_map_app; apply Permutation_app_tail, Permutation_flat_map, Permutation_sym, Hp.
  (* LePermAnons *)
  - apply step_perm; rewrite !state_eps_parts; apply Permutation_app_head, Permutation_app_tail.
    apply Permutation_flat_map, Permutation_sym, Hp.
  (* LeAnonValue *)
  - apply step_perm; pose proof (push_anon_eps (bot_of t) o) as Hp; rewrite bot_of_eps in Hp; exact Hp.
  (* LeAbsDropCoveredBorrow *)
  - assert (Hp : Permutation (state_eps {| frames := fr; anons := an; abs := a :: abs_tl |} ++ [EBorrow TShr l' t])
                             (state_eps {| frames := fr; anons := an; abs := (VShrBor l' t :: a) :: abs_tl |} ++ []))
      by (rewrite !state_eps_parts; simpl; rewrite !flat_map_app; simpl; perm_solve).
    destruct (Nat.eq_dec l l') as [-> | Hl].
    + destruct Hcov as [l0 t0 w Hin Hc [dp [u Hd]]].
      assert (Hk : In (ELoan TShr l' (ty_of u)) (state_eps {| frames := fr; anons := an; abs := a :: abs_tl |})).
      { destruct Hc as [fp Hf]; exact (fp_eps _ _ _ _ Hf (or_intror (eps_of_dp _ _ _ _ Hd (or_introl eq_refl)))). }
      right; left; split; [exists TShr, (ty_of u); exact Hk | right; exists TShr, (ty_of u)].
      rewrite app_nil_r in Hp; apply (Permutation_in _ Hp), in_or_app; left; exact Hk.
    + apply (step_same l _ _ _ _ Hp); [intros e [<- | []]; simpl; congruence | intros _ []].
  (* LeRename *)
  - rewrite relabel_state_eps.
    assert (Hk : exists k t, In (ELoan k k0 t) (state_eps o)).
    { destruct Hpre as [Hs | [Hm _]];
        [apply eps_shr_loan in Hs as [t Hs]; exists TShr, t; exact Hs | apply eps_mut_loan in Hm as [t Hm]; exists TMut, t; exact Hm]. }
    pose proof (state_eps_fresh _ _ Hc) as Hf1.
    assert (Hinm : forall e, In e (map (ren_ep k0 k1) (state_eps o)) <-> In (ren_ep k0 k1 e) (state_eps o)) by (intro; apply in_ren_eps).
    destruct (Nat.eq_dec l k0) as [-> | H0]; [| destruct (Nat.eq_dec l k1) as [-> | H1]].
    + right; right; split; [| exact Hk].
      intros e He El; apply Hinm in He; apply (Hf1 _ He); rewrite ep_label_ren, El, ren_source; reflexivity.
    + right; left; split; [| left; exact Hf1].
      destruct Hk as (k & t & Hk); exists k, t; apply Hinm; simpl.
      replace (ren k0 k1 k1) with k0 by (unfold ren; destruct (Nat.eqb_spec k1 k0) as [-> | _]; [reflexivity | rewrite Nat.eqb_refl; reflexivity]).
      exact Hk.
    + left; intros e El; rewrite Hinm; replace (ren_ep k0 k1 e) with e; [reflexivity |].
      destruct e; simpl in *; subst; rewrite ren_absent; auto.
Qed.

Definition orph (l : loc) (es : list endpoint) : Prop :=
  (exists e, In e es /\ ep_label e = l) /\ forall k t, ~ In (ELoan k l t) es.

Lemma orph_same l es es' : orph l es -> (forall e, ep_label e = l -> In e es' <-> In e es) -> orph l es'.
Proof.
  intros [(e & He & El) Hn] H; split; [exists e; split; [apply (H _ El); exact He | exact El] |].
  intros k t Hk; apply (Hn k t), (H (ELoan k l t) eq_refl), Hk.
Qed.

Lemma le_sharp_orph o o' l : le_sharp o o' -> own (state_eps o) -> orph l (state_eps o) ->
  forall e, ep_label e = l -> In e (state_eps o') <-> In e (state_eps o).
Proof.
  intro H; revert l; induction H as [o o' H | o | o om o' H1 IH1 H2 IH2]; intros l Ho Hl e El.
  - destruct Hl as [(e0 & He0 & E0) Hn]; destruct (le1_label _ _ l H Ho) as [S | [[_ [Hf | (k & t & Hk)]] | [_ (k & t & Hk)]]];
      [exact (S e El) | exfalso; exact (Hf _ He0 E0) | exfalso; exact (Hn _ _ Hk) | exfalso; exact (Hn _ _ Hk)].
  - reflexivity.
  - rewrite (IH2 l (le_sharp_own _ _ H1 Ho) (orph_same _ _ _ Hl (IH1 l Ho Hl)) e El); exact (IH1 l Ho Hl e El).
Qed.

Lemma le_sharp_orph_back o o' l : le_sharp o o' -> own (state_eps o) -> orph l (state_eps o') -> orph l (state_eps o).
Proof.
  intro H; revert l; induction H as [o o' H | o | o om o' H1 IH1 H2 IH2]; intros l Ho Hl.
  - destruct (le1_label _ _ l H Ho) as [S | [[(k & t & Hk) _] | [Hf _]]]; [exact (orph_same _ _ _ Hl (fun e El => iff_sym (S e El))) | |];
      destruct Hl as [(e0 & He0 & E0) Hn]; exfalso; [exact (Hn _ _ Hk) | exact (Hf _ He0 E0)].
  - exact Hl.
  - exact (IH1 l Ho (IH2 l (le_sharp_own _ _ H1 Ho) Hl)).
Qed.

Lemma framable_orph g o e' :
  framable g o -> In e' (state_eps g) -> In (ep_label e') (map ep_label (state_eps o)) -> orph (ep_label e') (state_eps o).
Proof.
  intros Hf He' Hl; apply framable_eps in Hf; apply in_map_iff in Hl as (e & E & He); split; [exists e; split; assumption |].
  intros k t Hk; destruct (Hf _ _ Hk He' eq_refl) as (k' & t1 & t2 & C & _); discriminate.
Qed.

Lemma le_sharp_join o o' : le_sharp o o' -> own (state_eps o) ->
  forall g, framable g o -> framable g o' -> le_sharp (join g o) (join g o').
Proof.
  induction 1 as [o o' H | o | o om o' H1 IH1 H2 IH2]; intros Ho g Hf Hf'.
  - apply rt_step; exact (le1_join _ _ _ H Hf Hf').
  - apply rt_refl.
  - set (K := map ep_label (state_eps o) ++ map ep_label (state_eps o')).
    destruct (evict g K [] (map ep_label (state_eps om))) as (S & HS & Hev).
    assert (HK : forall x, In x K -> Forall (fun p => fst p <> x /\ snd p <> x) S)
      by (intros x Hx; eapply Forall_impl; [| exact HS]; intros p (_ & H3 & H4 & _); split; intro E; subst; contradiction).
    assert (Hend : forall x, framable g x -> (forall l, In l (map ep_label (state_eps x)) -> In l K) -> framable (relabel S g) x).
    { intros x Hx HxK; apply framable_eps; apply framable_eps in Hx; intros e e' He He' E.
      apply Hx; [exact He | | exact E].
      apply (relabel_fixed_eps S g (ep_label e) (HK _ (HxK _ (in_map _ _ _ He))) e' (eq_sym E)); exact He'. }
    assert (Hgo : framable (relabel S g) o) by (apply Hend; [exact Hf | intros l Hl; apply in_or_app; left; exact Hl]).
    assert (Hgo' : framable (relabel S g) o') by (apply Hend; [exact Hf' | intros l Hl; apply in_or_app; right; exact Hl]).
    assert (Hom : own (state_eps om)) by exact (le_sharp_own _ _ H1 Ho).
    assert (Hgm : framable (relabel S g) om).
    { apply framable_eps; intros e e' He He' E.
      assert (HlK : In (ep_label e) K).
      { apply (Hev (ep_label e)); [apply scl_eps; rewrite E; apply in_map; exact He' | apply in_map; exact He]. }
      assert (He'g : In e' (state_eps g)) by (apply (relabel_fixed_eps S g (ep_label e) (HK _ HlK) e' (eq_sym E)); exact He').
      assert (Hol : orph (ep_label e) (state_eps o)).
      { rewrite E in HlK |- *; apply in_app_or in HlK as [Hl | Hl]; [exact (framable_orph _ _ _ Hf He'g Hl) |].
        apply (le_sharp_orph_back _ _ _ H1 Ho), (le_sharp_orph_back _ _ _ H2 Hom); exact (framable_orph _ _ _ Hf' He'g Hl). }
      apply framable_eps in Hf; apply (Hf e e'); [apply (le_sharp_orph _ _ _ H1 Ho Hol e eq_refl); exact He | exact He'g | exact E]. }
    pose proof (rt_trans _ _ _ _ _ (IH1 Ho _ Hgo Hgm) (IH2 Hom _ Hgm Hgo')) as Hc.
    pose proof (relabel_lift le_sharp le_sharp_relabel (rev S) _ _ Hc) as Hb.
    assert (Hr : forall x, (forall l, In l (map ep_label (state_eps x)) -> In l K) -> relabel (rev S) x = x).
    { intros x HxK; apply relabel_absent; apply Forall_rev; eapply Forall_impl; [| exact HS]; intros p (_ & H3 & H4 & _).
      split; rewrite scl_eps; intro C; [exact (H3 (HxK _ C)) | exact (H4 (HxK _ C))]. }
    rewrite !relabel_join, relabel_rev, !Hr in Hb; [exact Hb | |]; intros l Hl; apply in_or_app; [right | left]; exact Hl.
Qed.

Lemma framing_preserves_refinement (global local_l local_r : state) :
  framable global local_l -> framable global local_r ->
  le_sharp local_l local_r -> own (state_eps local_l) ->
  le_sharp (join global local_l) (join global local_r).
Proof. intros Hf Hf' H Hw; exact (le_sharp_join _ _ H Hw global Hf Hf'). Qed.
