(*! [LeMoveValue] answers every reorganisation run.  The right side is the
    left one with the moved value as its last anonymous value and a bottom at
    its place ([mv_at]); a right step inside the moved value is the left's
    step below that place, any other right step is the same left step. *)

From Stdlib Require Import List Arith Lia Relations.Relation_Operators Relations.Operators_Properties Permutation.
Require Import Mechanization.semantics.views.combined.PlusSemantics.
Require Import Mechanization.semantics.common.data.Base Mechanization.proofs.common.lib Mechanization.proofs.common.operations.CommonOperations.
Require Import Mechanization.proofs.views.common.operations.ViewsOperations.
Require Import Mechanization.proofs.views.combined.PlusSemantics.
Require Import Mechanization.proofs.views.symbolic.operations.ValueOperations.
Require Import Mechanization.proofs.views.simulation.reorg.ReorgReorder.
Require Import Mechanization.proofs.views.simulation.reorg.ReorgCongruence.
Import ListNotations.

Definition add_last (v : val) (o : state) : state := {| frames := frames o; anons := anons o ++ [v]; abs := abs o |}.

Record mv_at (s m : state) (va : val_addr) (d : direct_path) (v : val) : Prop := {
  mv_fp : fp_applies (va, d) s v;
  mv_loan : ~ has_outer_loan v;
  mv_abs : forall r i, va <> InAbs r i;
  mv_out : ~ dp_inside_borrowed_val d;
  mv_np : forall ta tb, ty_of v <> TPair ta tb;
  mv_eq : m = add_last v (state_write (va, d) s (VBot (ty_of v)))
}.

(** * Paths *)

Lemma dp_disjoint_sym a b : dp_disjoint a b -> dp_disjoint b a.
Proof. intros H [Hp | Hp]; apply H; [right | left]; exact Hp. Qed.

(** An active node is not above the end of a path that crosses no loan or reference. *)
Lemma active_not_above d r v d1 x :
  dp_applies d r v -> ~ dp_inside_borrowed_val d -> dp_applies d1 r x -> active x -> dp_disjoint d1 d \/ exists e, d1 = d ++ e.
Proof.
  intros Hd Hn H1 Ha; destruct (dp_cases d d1) as [(e & ->) | [(seg & e & ->) | Hdis]];
    [right; exists e; reflexivity | | left; exact (dp_disjoint_sym _ _ Hdis)].
  exfalso; destruct (dp_applies_split _ _ _ _ Hd) as (y & Hy & Hs); rewrite (dp_applies_det _ _ _ _ Hy H1) in Hs.
  destruct Ha as [(l & u & ->) | [(l & t & ->) | (t & bc & ->)]]; inversion Hs; subst; apply Hn.
  - left; apply in_or_app; right; left; reflexivity.
  - right; exists q; apply in_or_app; right; left; reflexivity.
Qed.

Lemma bot_not_active t : ~ active (VBot t).
Proof. intros [(l & u & E) | [(l & t' & E) | (t' & bc & E)]]; discriminate E. Qed.

Lemma length_state_write fp o w : length (anons (state_write fp o w)) = length (anons o).
Proof.
  unfold state_write, state_map; destruct (state_get_va (fst fp) o); [| reflexivity].
  destruct fp as [[n x | n | r i] d]; simpl; [destruct (nth_error (frames o) n) | apply length_list_set | destruct (nth_error (abs o) r)]; reflexivity.
Qed.

Lemma abs_state_write va d o w : (forall r i, va <> InAbs r i) -> abs (state_write (va, d) o w) = abs o.
Proof.
  intro Hn; unfold state_write, state_map; simpl; destruct (state_get_va va o); [| reflexivity].
  destruct va as [n x | n | r i]; simpl; [destruct (nth_error (frames o) n) | | exfalso; exact (Hn _ _ eq_refl)]; reflexivity.
Qed.

Lemma get_last v o : state_get_va (Anon (length (anons o))) (add_last v o) = Some v.
Proof. simpl; rewrite nth_error_app2, Nat.sub_diag by lia; reflexivity. Qed.

Lemma get_not_last v o va : va <> Anon (length (anons o)) -> state_get_va va (add_last v o) = state_get_va va o.
Proof.
  intro Hn; destruct va as [n x | n | r i]; simpl; try reflexivity.
  destruct (Nat.lt_ge_cases n (length (anons o))) as [H | H]; [apply nth_error_app1; exact H |].
  assert (n <> length (anons o)) by (intro E; apply Hn; rewrite E; reflexivity).
  assert (E1 : nth_error (anons o) n = None) by (apply nth_error_None; lia).
  rewrite E1; apply nth_error_None; rewrite length_app; simpl; lia.
Qed.

Lemma valid_not_last o va x : state_get_va va o = Some x -> va <> Anon (length (anons o)).
Proof. intros Hg ->; simpl in Hg; assert (E : nth_error (anons o) (length (anons o)) = None) by (apply nth_error_None; lia); congruence. Qed.

Lemma write_last v o e w : state_write (Anon (length (anons o)), e) (add_last v o) w = add_last (val_set e v w) o.
Proof.
  unfold state_write, state_map; cbn [fst snd]; rewrite get_last; unfold add_last; simpl.
  rewrite <- (Nat.add_0_r (length (anons o))), list_set_app_r; reflexivity.
Qed.

Lemma write_not_last v o va d w :
  state_get_va va o <> None -> state_write (va, d) (add_last v o) w = add_last v (state_write (va, d) o w).
Proof.
  intro Hv; destruct (state_get_va va o) as [r |] eqn:Hg; [| exfalso; exact (Hv eq_refl)].
  unfold state_write, state_map; cbn [fst snd]; rewrite (get_not_last _ _ _ (valid_not_last _ _ _ Hg)), Hg.
  destruct va as [n x | n | r' i]; unfold add_last; simpl; [destruct (nth_error (frames o) n); reflexivity | | destruct (nth_error (abs o) r'); reflexivity].
  rewrite list_set_app_l by (apply nth_error_Some; simpl in Hg; rewrite Hg; discriminate); reflexivity.
Qed.

(** * Outer loans *)

Lemma outer_loan_set_under v e u w : (exists q, In (PiUnbor q) e) -> dp_applies e v u -> has_outer_loan_b (val_set e v w) = has_outer_loan_b v.
Proof.
  intros Hq Hd; induction Hd as [v | v0 v1 v dp Hd IH | v0 v1 v dp Hd IH | v0 v t dp Hd IH | v0 v t dp Hd IH
                                | v0 v l dp Hd IH | t bc q l v0 v dp He Hd IH]; unfold val_set in *; simpl.
  1: destruct Hq as [q []].
  all: try reflexivity.
  all: destruct Hq as [q [E | Hq]]; [discriminate E | rewrite (IH (ex_intro _ q Hq)); reflexivity].
Qed.

Lemma outer_loan_set v e u w : has_outer_loan_b w = false -> dp_applies e v u -> has_outer_loan_b (val_set e v w) = true -> has_outer_loan_b v = true.
Proof.
  intros Hw Hd; induction Hd as [v | v0 v1 v dp Hd IH | v0 v1 v dp Hd IH | v0 v t dp Hd IH | v0 v t dp Hd IH
                                | v0 v l dp Hd IH | t bc q l v0 v dp He Hd IH]; unfold val_set in *; simpl; intro Ht.
  - congruence.
  - apply Bool.orb_true_iff in Ht as [Ht | Ht]; [rewrite (IH Ht); reflexivity | rewrite Ht, Bool.orb_true_r; reflexivity].
  - apply Bool.orb_true_iff in Ht as [Ht | Ht]; [rewrite Ht; reflexivity | rewrite (IH Ht), Bool.orb_true_r; reflexivity].
  - exact (IH Ht).
  - exact (IH Ht).
  - reflexivity.
  - discriminate Ht.
Qed.

Lemma end_st_add_last r res v o : end_st r res (add_last v o) = add_last v (end_st r res o).
Proof. unfold end_st, add_last; simpl; rewrite app_assoc; reflexivity. Qed.

Lemma gb_st_add_last r i A v o : gb_st r i A (add_last v o) = add_last v (gb_st r i A o).
Proof. reflexivity. Qed.

Lemma write_gb_st va d r i A o w :
  (forall r' i', va <> InAbs r' i') -> state_write (va, d) (gb_st r i A o) w = gb_st r i A (state_write (va, d) o w).
Proof.
  intro Hn; unfold state_write, state_map, gb_st; cbn [fst snd].
  destruct va as [n x | n | r' i']; [| | exfalso; exact (Hn _ _ eq_refl)]; simpl.
  - destruct (nth_error (frames o) n) as [f |]; simpl; [| reflexivity]; destruct (nth_error (frames o) n); reflexivity.
  - destruct (nth_error (anons o) n); reflexivity.
Qed.

Definition shift_va (k : nat) (va : val_addr) : val_addr :=
  match va with Anon n => Anon (k + n) | _ => va end.

Lemma write_end_st va d r res o w :
  (forall r' i', va <> InAbs r' i') -> state_write (shift_va (length res) va, d) (end_st r res o) w = end_st r res (state_write (va, d) o w).
Proof.
  intro Hn; unfold state_write, state_map, end_st; cbn [fst snd].
  destruct va as [n x | n | r' i']; [| | exfalso; exact (Hn _ _ eq_refl)]; simpl.
  - destruct (nth_error (frames o) n) as [f |]; simpl; [| reflexivity]; destruct (nth_error (frames o) n); reflexivity.
  - rewrite nth_error_app2 by lia; replace (length res + n - length res) with n by lia.
    destruct (nth_error (anons o) n); simpl; [rewrite list_set_app_r |]; reflexivity.
Qed.

Lemma fp_end_st va d r res o x :
  (forall r' i', va <> InAbs r' i') -> fp_applies (va, d) o x -> fp_applies (shift_va (length res) va, d) (end_st r res o) x.
Proof.
  intros Hn (y & Hg & Hd); exists y; split; [| exact Hd]; unfold end_st; cbn [fst] in *.
  destruct va as [n x' | n | r' i']; [exact Hg | | exfalso; exact (Hn _ _ eq_refl)]; simpl in *.
  rewrite nth_error_app2 by lia; replace (length res + n - length res) with n by lia; exact Hg.
Qed.

Lemma fp_gb_st va d r i A o x : (forall r' i', va <> InAbs r' i') -> fp_applies (va, d) o x -> fp_applies (va, d) (gb_st r i A o) x.
Proof. intros Hn (y & Hg & Hd); exists y; split; [| exact Hd]; destruct va as [n x' | n | r' i']; [exact Hg | exact Hg | exfalso; exact (Hn _ _ eq_refl)]. Qed.

Lemma give_back_abs_inv r i u o v o' :
  give_back (InAbs r i, []) u o v o' -> exists A, nth_error (abs o) r = Some A /\ nth_error A i = Some u /\ o' = gb_st r i A o /\ val_has_no_locs v.
Proof.
  intro Hg; inversion Hg as [fp u0 o0 v0 o0' Hn _ Hu | v0 e FR an ahd ahd' atl abtl Hnl]; subst.
  - exfalso; apply Hn; exists r, i; reflexivity.
  - exists (ahd' ++ [u] ++ atl); split; [apply nth_error_length | split; [apply nth_error_length | split; [| exact Hnl]]].
    unfold gb_st; simpl; rewrite remove_nth_mid, list_set_app; reflexivity.
Qed.

Section Move.

Variables (s m : state) (va : val_addr) (d : direct_path) (v : val).
Hypothesis H : mv_at s m va d v.

Let n0 := length (anons s).

Lemma mv_len : length (anons (state_write (va, d) s (VBot (ty_of v)))) = n0.
Proof. apply length_state_write. Qed.

Lemma mv_in e x : fp_applies (Anon n0, e) m x <-> fp_applies (va, d ++ e) s x.
Proof.
  rewrite (mv_eq _ _ _ _ _ H); split.
  - intros (y & Hg & He); cbn [fst snd] in Hg, He; rewrite <- mv_len, get_last in Hg; injection Hg as <-.
    exact (fp_applies_app (va, d) _ _ _ _ (mv_fp _ _ _ _ _ H) He).
  - intro Hx; exists v; split; [cbn [fst]; rewrite <- mv_len; apply get_last | exact (fp_applies_below _ _ _ _ _ _ (mv_fp _ _ _ _ _ H) Hx)].
Qed.

Lemma mv_root : exists r, state_get_va va s = Some r /\ dp_applies d r v.
Proof. destruct (mv_fp _ _ _ _ _ H) as (r & Hg & Hd); exists r; split; assumption. Qed.

Lemma mv_get_m va' d' x :
  va' <> Anon n0 -> fp_applies (va', d') m x -> active x -> fp_applies (va', d') s x /\ fp_disjoint (va', d') (va, d).
Proof.
  intros Hne (y & Hg & Hy) Ha; cbn [fst snd] in Hg, Hy; rewrite (mv_eq _ _ _ _ _ H) in Hg.
  rewrite get_not_last in Hg by (rewrite mv_len; exact Hne).
  destruct mv_root as (r & Hr & Hd).
  destruct (val_addr_eq_dec va' va) as [-> | Hva].
  - unfold state_write, state_map in Hg; cbn [fst snd] in Hg; rewrite Hr, state_set_fun_get in Hg by (rewrite Hr; discriminate).
    injection Hg as <-.
    assert (Hd' : dp_applies d (val_set d r (VBot (ty_of v))) (VBot (ty_of v))) by exact (val_map_applies _ _ _ _ Hd).
    destruct (active_not_above _ _ _ _ _ Hd' (mv_out _ _ _ _ _ H) Hy Ha) as [Hdis | (e & ->)].
    + split; [| intros [[_ P] | [_ P]]; apply Hdis; [left | right]; exact P].
      exists r; split; [exact Hr |].
      replace r with (val_set d (val_set d r (VBot (ty_of v))) v) by (unfold val_set; rewrite val_map_comp; exact (val_set_self _ _ _ Hd)).
      exact (val_map_disjoint_applies _ _ _ _ _ (dp_disjoint_sym _ _ Hdis) Hy).
    + exfalso; destruct (dp_applies_split _ _ _ _ Hy) as (z & Hz & He); rewrite (dp_applies_det _ _ _ _ Hz Hd') in He.
      destruct (bot_below _ _ _ He) as [_ ->]; exact (bot_not_active _ Ha).
  - unfold state_write in Hg; rewrite state_map_get_other in Hg by exact Hva.
    split; [exists y; split; assumption | intros [[E _] | [E _]]; simpl in E; congruence].
Qed.

Lemma mv_get_s va' d' x :
  fp_applies (va', d') s x -> active x ->
  (va' = va /\ exists e, d' = d ++ e /\ fp_applies (Anon n0, e) m x) \/ (va' <> Anon n0 /\ fp_applies (va', d') m x /\ fp_disjoint (va', d') (va, d)).
Proof.
  intros (y & Hg & Hy) Ha; cbn [fst snd] in Hg, Hy; destruct mv_root as (r & Hr & Hd).
  assert (Hnl : va' <> Anon n0) by exact (valid_not_last _ _ _ Hg).
  destruct (val_addr_eq_dec va' va) as [-> | Hva].
  - rewrite Hr in Hg; injection Hg as <-.
    destruct (active_not_above _ _ _ _ _ Hd (mv_out _ _ _ _ _ H) Hy Ha) as [Hdis | (e & ->)].
    + right; split; [exact Hnl | split; [| intros [[_ P] | [_ P]]; apply Hdis; [left | right]; exact P]].
      exists (val_set d r (VBot (ty_of v))); split.
      * rewrite (mv_eq _ _ _ _ _ H); cbn [fst]; rewrite get_not_last by (rewrite mv_len; exact Hnl).
        unfold state_write, state_map; cbn [fst snd]; rewrite Hr; apply state_set_fun_get; rewrite Hr; discriminate.
      * exact (val_map_disjoint_applies _ _ _ _ _ (dp_disjoint_sym _ _ Hdis) Hy).
    + left; split; [reflexivity | exists e; split; [reflexivity | apply mv_in; exists r; split; assumption]].
  - right; split; [exact Hnl | split; [| intros [[E _] | [E _]]; simpl in E; congruence]].
    exists y; split; [| exact Hy]; rewrite (mv_eq _ _ _ _ _ H); cbn [fst]; rewrite get_not_last by (rewrite mv_len; exact Hnl).
    unfold state_write; rewrite state_map_get_other by exact Hva; exact Hg.
Qed.

Lemma mv_write_in e w m' :
  state_updates (Anon n0, e) m w m' ->
  exists s', state_updates (va, d ++ e) s w s' /\ fp_applies (va, d) s' (val_set e v w) /\
    m' = add_last (val_set e v w) (state_write (va, d) s' (VBot (ty_of v))) /\ ty_of (val_set e v w) = ty_of v /\
    exists u, dp_applies e v u /\ ty_of w = ty_of u.
Proof.
  intro Hu; apply state_updates_write in Hu as ((u & Hu & Ht) & ->).
  pose proof (proj1 (mv_in e u) Hu) as Hs; pose proof (fp_applies_below _ _ _ _ _ _ (mv_fp _ _ _ _ _ H) Hs) as He.
  exists (state_write (va, d ++ e) s w); split; [apply state_updates_write; split; [exists u; split; assumption | reflexivity] |].
  rewrite (state_write_nest _ _ _ _ _ _ (mv_fp _ _ _ _ _ H)).
  split; [exact (state_write_applies _ _ _ _ (mv_fp _ _ _ _ _ H)) |].
  split; [rewrite (mv_eq _ _ _ _ _ H) at 1; rewrite <- mv_len, write_last, state_write_write; reflexivity |].
  split; [exact (val_set_ty _ _ _ _ He Ht) | exists u; split; assumption].
Qed.

Lemma mv_write_out va' d' x w m' :
  va' <> Anon n0 -> fp_applies (va', d') m x -> active x -> state_updates (va', d') m w m' ->
  exists s', state_updates (va', d') s w s' /\ mv_at s' m' va d v.
Proof.
  intros Hne Hx Ha Hu; destruct (mv_get_m _ _ _ Hne Hx Ha) as [Hs Hdis].
  apply state_updates_write in Hu as ((u & Hu & Ht) & ->); rewrite (fp_applies_det _ _ _ _ Hu Hx) in Ht.
  exists (state_write (va', d') s w); split; [apply state_updates_write; split; [exists x; split; assumption | reflexivity] |].
  destruct H as [Hf Hl Hab Ho Hp Em]; constructor; try assumption.
  - exact (state_map_disjoint_applies _ _ _ _ _ Hdis Hf).
  - subst m; rewrite write_not_last by (destruct Hx as (y & Hy & _); cbn [fst] in Hy; rewrite get_not_last in Hy by (rewrite length_state_write; exact Hne); rewrite Hy; discriminate).
    rewrite state_write_comm by exact Hdis; reflexivity.
Qed.

End Move.

Lemma dp_disjoint_ext_r p va d e : fp_disjoint p (va, d) -> fp_disjoint p (va, d ++ e).
Proof.
  intros Hd [[E (s & P)] | [E (s & P)]]; apply Hd; cbn [fst snd] in *.
  - destruct (dp_cases (snd p) d) as [(s' & E') | [(seg & s' & E') | Hdis]].
    + left; split; [exact E | exists s'; symmetry; exact E'].
    + right; split; [symmetry; exact E | exists (seg :: s'); symmetry; exact E'].
    + exfalso; exact (dp_disjoint_ext _ _ _ _ Hdis P).
  - right; split; [exact E | exists (e ++ s); rewrite app_assoc; exact P].
Qed.

Lemma fp_disjoint_app va d d1 d2 : dp_disjoint d1 d2 -> fp_disjoint (va, d ++ d1) (va, d ++ d2).
Proof.
  intros Hd [[_ (s & P)] | [_ (s & P)]]; apply Hd; cbn [snd] in P; rewrite <- app_assoc in P; apply app_inv_head in P; [left | right]; exists s; exact P.
Qed.

Lemma give_back_len fp u o v o' : give_back fp u o v o' -> length (anons o') = length (anons o).
Proof.
  destruct 1 as [fp u o v o' _ _ Hu | v e FR an ahd ahd' atl abtl _]; [| reflexivity].
  apply state_updates_write in Hu as [_ ->]; apply length_state_write.
Qed.

Lemma not_abs_path va d : (forall r i, va <> InAbs r i) -> ~ fp_inside_region_abs (va, d).
Proof. intros Hn (r & i & E); exact (Hn r i E). Qed.

Section Step.

Variables (s m : state) (va : val_addr) (d : direct_path) (v : val).
Hypothesis H : mv_at s m va d v.

Let n0 := length (anons s).

Lemma mv_map va1 d1 x :
  fp_applies (va1, d1) m x -> active x ->
  (va1 = Anon n0 /\ fp_applies (va, d ++ d1) s x) \/ (va1 <> Anon n0 /\ fp_applies (va1, d1) s x /\ fp_disjoint (va1, d1) (va, d)).
Proof.
  intros Hx Ha; destruct (val_addr_eq_dec va1 (Anon n0)) as [-> | Hne].
  - left; split; [reflexivity | exact (proj1 (mv_in _ _ _ _ _ H d1 x) Hx)].
  - right; destruct (mv_get_m _ _ _ _ _ H _ _ _ Hne Hx Ha) as [A B]; split; [exact Hne | split; assumption].
Qed.

Lemma mv_below e x : fp_applies (va, d ++ e) s x -> dp_applies e v x.
Proof. exact (fp_applies_below _ _ _ _ _ _ (mv_fp _ _ _ _ _ H)). Qed.

Lemma mv_after_in e w m' :
  state_updates (Anon n0, e) m w m' -> (has_outer_loan_b (val_set e v w) = has_outer_loan_b v \/ has_outer_loan_b w = false) ->
  exists s', state_updates (va, d ++ e) s w s' /\ mv_at s' m' va d (val_set e v w).
Proof.
  intros Hu Ho; destruct (mv_write_in _ _ _ _ _ H _ _ _ Hu) as (s' & Hs & Hf & Em & Ht & u & Hdu & _).
  exists s'; split; [exact Hs |]; destruct H as [_ Hl Hab Hout Hp _]; constructor; try assumption.
  - destruct Ho as [E | Hw]; unfold has_outer_loan in *; [rewrite E; exact Hl | intro E; exact (Hl (outer_loan_set _ _ _ _ Hw Hdu E))].
  - rewrite Ht; exact Hp.
  - rewrite Ht; exact Em.
Qed.

Lemma mv_shr_bor l : state_contains_shr_bor l s -> state_contains_shr_bor l m.
Proof.
  intro Hc; inversion Hc as [? ? [va2 d2] z Hf Hs]; subst.
  assert (Ha : active z) by (inversion Hs; right; right; eauto).
  destruct (mv_get_s _ _ _ _ _ H _ _ _ Hf Ha) as [(_ & e & _ & Hm) | (_ & Hm & _)]; exact (SCSB _ _ _ _ Hm Hs).
Qed.

Lemma mv_shr_loan l : state_contains_shr_loan l m -> state_contains_shr_loan l s.
Proof.
  intro Hc; inversion Hc as [? ? [va2 d2] z Hf Hs]; subst; inversion Hs; subst.
  destruct (mv_map _ _ _ Hf ltac:(left; eauto)) as [(_ & Hs') | (_ & Hs' & _)]; exact (SCSL _ _ _ _ Hs' (IsShrLoan_ _ _)).
Qed.

Lemma mv_abs_eq : abs m = abs s.
Proof. rewrite (mv_eq _ _ _ _ _ H); exact (abs_state_write _ _ _ _ (mv_abs _ _ _ _ _ H)). Qed.

Lemma mv_give_back_out va2 d2 w m' x :
  va2 <> Anon n0 -> fp_applies (va2, d2) s x -> active x -> give_back (va2, d2) x m w m' ->
  exists s', give_back (va2, d2) x s w s' /\ mv_at s' m' va d v.
Proof.
  intros Hne Hxs Ha Hg; destruct va2 as [n y | n | r i].
  1, 2: inversion Hg as [fp u o w0 o' Hn Hx Hu |]; subst;
        destruct (mv_write_out _ _ _ _ _ H _ _ _ _ _ Hne Hx Ha Hu) as (s' & Hs & H'); exists s'; split; [apply GiveBackInPlace; assumption | exact H'].
  assert (E : d2 = []) by (inversion Hg as [fp u o w0 o' Hn _ Hu |]; subst; [exfalso; apply Hn; exists r, i; reflexivity | reflexivity]); subst d2.
  destruct (give_back_abs_inv _ _ _ _ _ _ Hg) as (A & HA & He & -> & Hnl); rewrite mv_abs_eq in HA.
  exists (gb_st r i A s); split; [exact (give_back_at s r i A x w HA He Hnl) |].
  destruct H as [Hf Hl Hab Hout Hp Em]; constructor; try assumption; [exact (fp_gb_st _ _ _ _ _ _ _ Hab Hf) |].
  subst m; rewrite gb_st_add_last, write_gb_st by exact Hab; reflexivity.
Qed.

Lemma mv_inside_ok e : ~ dp_inside_borrowed_val e -> ~ dp_inside_borrowed_val (d ++ e).
Proof. intros He Hi; destruct (inside_app _ _ Hi) as [Hd | Hd]; [exact (mv_out _ _ _ _ _ H Hd) | exact (He Hd)]. Qed.

Lemma mv_loan_under e x : fp_applies (va, d ++ e) s x -> ((exists l u, x = VShrLoan l u) \/ (exists l t, x = VMutLoan l t)) ->
  forall w, has_outer_loan_b (val_set e v w) = has_outer_loan_b v.
Proof.
  intros Hx Hl w; pose proof (mv_below _ _ Hx) as Hd.
  exact (outer_loan_set_under _ _ _ _ (outer_loan_under _ _ _ (mv_loan _ _ _ _ _ H) Hd Hl) Hd).
Qed.

(** The owner of an ended mutable entry, on the left. *)
Lemma mv_owner va2 d2 l t' w m1 :
  give_back (va2, d2) (VMutLoan l t') m w m1 ->
  exists s1 v1 o2, give_back o2 (VMutLoan l t') s w s1 /\ mv_at s1 m1 va d v1.
Proof.
  intros Hg; destruct (mv_map _ _ _ (give_back_applies _ _ _ _ _ Hg) ltac:(right; left; eauto)) as [(-> & Hs) | (Hne & Hs & Hdis)].
  - inversion Hg as [fp u o w0 o' Hn _ Hu |]; subst.
    destruct (mv_after_in _ _ _ Hu (or_introl (mv_loan_under _ _ Hs ltac:(right; eauto) w))) as (s1 & Hs1 & H1).
    exists s1, (val_set d2 v w), (va, d ++ d2); split; [apply GiveBackInPlace; [apply not_abs_path, (mv_abs _ _ _ _ _ H) | exact Hs | exact Hs1] |].
    exact H1.
  - destruct (mv_give_back_out _ _ _ _ _ Hne Hs ltac:(right; left; eauto) Hg) as (s1 & Hg' & H1).
    exists s1, v, (va2, d2); split; [exact Hg' | exact H1].
Qed.

End Step.

Lemma mv_step s m va d v m' : mv_at s m va d v -> env_reorg m m' -> exists s' va' d' v', env_reorg s s' /\ mv_at s' m' va' d' v'.
Proof.
  intros H Hr; destruct Hr as [l w [va1 d1] o o' Hnb Hg | o o' [va1 [d1 q]] l u Hnbv Hna Hb Hl Hu
                           | o o1 o2 [va1 [d1 q]] [va2 d2] l w t' Hnbv Hna Hb Hnl Hu Hg | o o' [va1 d1] t bc Hf Had Hu
                           | a res hd tl an fr He].
  - pose proof (give_back_applies _ _ _ _ _ Hg) as Hf.
    assert (Hnb' : ~ state_contains_shr_bor l s) by (intro Hc; exact (Hnb (mv_shr_bor _ _ _ _ _ H _ Hc))).
    destruct (mv_map _ _ _ _ _ H _ _ _ Hf ltac:(left; eauto)) as [(-> & Hs) | (Hne & Hs & Hdis)].
    + inversion Hg as [fp u0 o0 w0 o0' Hn _ Hu |]; subst.
      destruct (mv_after_in _ _ _ _ _ H _ _ _ Hu (or_introl (mv_loan_under _ _ _ _ _ H _ _ Hs ltac:(left; eauto) w))) as (s' & Hs' & H').
      exists s', va, d, (val_set d1 v w); split; [| exact H'].
      apply (ReorgEndShrLoan l w (va, d ++ d1)); [exact Hnb' | apply GiveBackInPlace; [apply not_abs_path, (mv_abs _ _ _ _ _ H) | exact Hs | exact Hs']].
    + destruct (mv_give_back_out _ _ _ _ _ H _ _ _ _ _ Hne Hs ltac:(left; eauto) Hg) as (s' & Hg' & H').
      exists s', va, d, v; split; [exact (ReorgEndShrLoan l w (va1, d1) _ _ Hnb' Hg') | exact H'].
  - pose proof (mv_shr_loan _ _ _ _ _ H _ Hl) as Hl'.
    destruct (state_updates_entry_inv _ _ _ _ Hu) as (t & bc & bc' & Hp & Hbu & Hup); unfold fea_path, fea_vp in *; cbn [fst snd] in *.
    destruct (fea_applies_inv _ _ _ Hb) as (t0 & bc0 & Hp0 & Hv0); unfold fea_path, fea_vp in *; cbn [fst snd] in *.
    pose proof (fp_applies_det _ _ _ _ Hp Hp0) as E; injection E as <- <-.
    destruct (mv_map _ _ _ _ _ H _ _ _ Hp ltac:(right; right; eauto)) as [(-> & Hs) | (Hne & Hs & Hdis)].
    + destruct (mv_after_in _ _ _ _ _ H _ _ _ Hup (or_intror eq_refl)) as (s' & Hs' & H').
      exists s', va, d, (val_set d1 v (VBorrow t bc')); split; [| exact H'].
      apply (ReorgEndShrEntry _ _ (fea_of (va, d ++ d1) q) l u); unfold fea_path, fea_of; cbn [fst snd];
        [exact (mv_inside_ok _ _ _ _ _ H _ Hnbv) | apply not_abs_path, (mv_abs _ _ _ _ _ H) | exact (fea_applies_at _ _ _ _ _ _ Hs Hv0) | exact Hl'
        | exact (state_updates_entry_at _ _ _ _ _ _ _ _ Hs Hbu Hs')].
    + destruct (mv_write_out _ _ _ _ _ H _ _ _ _ _ Hne Hp ltac:(right; right; eauto) Hup) as (s' & Hs' & H').
      exists s', va, d, v; split; [| exact H'].
      apply (ReorgEndShrEntry _ _ (fea_of (va1, d1) q) l u); unfold fea_path, fea_of; cbn [fst snd];
        [exact Hnbv | exact Hna | exact (fea_applies_at _ _ _ _ _ _ Hs Hv0) | exact Hl' | exact (state_updates_entry_at _ _ _ _ _ _ _ _ Hs Hbu Hs')].
  - destruct (state_updates_entry_inv _ _ _ _ Hu) as (t1 & bc1 & bc1' & Hp1 & Hbu1 & Hup1); unfold fea_path, fea_vp in *; cbn [fst snd] in *.
    destruct (fea_applies_inv _ _ _ Hb) as (tb & bcb & Hpb & Hvb); unfold fea_path, fea_vp in Hpb, Hvb; cbn [fst snd] in Hpb, Hvb.
    pose proof (fp_applies_det _ _ _ _ Hp1 Hpb) as E; injection E as <- <-.
    destruct (mv_map _ _ _ _ _ H _ _ _ Hp1 ltac:(right; right; eauto)) as [(-> & Hs) | (Hne & Hs & Hdis)].
    + destruct (mv_after_in _ _ _ _ _ H _ _ _ Hup1 (or_intror eq_refl)) as (s1 & Hs1 & H1).
      destruct (mv_owner _ _ _ _ _ H1 _ _ _ _ _ _ Hg) as (s2 & v2 & o2s & Hgs & H2).
      exists s2, va, d, v2; split; [| exact H2].
      apply (ReorgEndMutEntry s s1 s2 (fea_of (va, d ++ d1) q) o2s l w t'); unfold fea_path, fea_content, fea_of; cbn [fst snd];
        [exact (mv_inside_ok _ _ _ _ _ H _ Hnbv) | apply not_abs_path, (mv_abs _ _ _ _ _ H) | exact (fea_applies_at _ _ _ _ _ _ Hs Hvb) | exact Hnl
        | exact (state_updates_entry_at _ _ _ _ _ _ _ _ Hs Hbu1 Hs1) | exact Hgs].
    + destruct (mv_write_out _ _ _ _ _ H _ _ _ _ _ Hne Hp1 ltac:(right; right; eauto) Hup1) as (s1 & Hs1 & H1).
      destruct (mv_owner _ _ _ _ _ H1 _ _ _ _ _ _ Hg) as (s2 & v2 & o2s & Hgs & H2).
      exists s2, va, d, v2; split; [| exact H2].
      apply (ReorgEndMutEntry s s1 s2 (fea_of (va1, d1) q) o2s l w t'); unfold fea_path, fea_content, fea_of; cbn [fst snd];
        [exact Hnbv | exact Hna | exact (fea_applies_at _ _ _ _ _ _ Hs Hvb) | exact Hnl
        | exact (state_updates_entry_at _ _ _ _ _ _ _ _ Hs Hbu1 Hs1) | exact Hgs].
  - destruct (mv_map _ _ _ _ _ H _ _ _ Hf ltac:(right; right; eauto)) as [(-> & Hs) | (Hne & Hs & Hdis)].
    + destruct (mv_after_in _ _ _ _ _ H _ _ _ Hu (or_intror eq_refl)) as (s' & Hs' & H').
      exists s', va, d, (val_set d1 v (bot_of (TRef (view_of bc) t))); split; [exact (ReorgDropDead _ _ (va, d ++ d1) t bc Hs Had Hs') | exact H'].
    + destruct (mv_write_out _ _ _ _ _ H _ _ _ _ _ Hne Hf ltac:(right; right; eauto) Hu) as (s' & Hs' & H').
      exists s', va, d, v; split; [exact (ReorgDropDead _ _ (va1, d1) t bc Hs Had Hs') | exact H'].
  - set (o := {| frames := fr; abs := hd ++ [a] ++ tl; anons := an |}) in *.
    assert (Ha : nth_error (abs o) (length hd) = Some a) by apply nth_error_length.
    replace {| frames := fr; abs := hd ++ tl; anons := res ++ an |} with (end_st (length hd) res o)
      by (unfold end_st, o; simpl; rewrite remove_nth_mid; reflexivity).
    rewrite (mv_abs_eq _ _ _ _ _ H) in Ha.
    exists (end_st (length hd) res s), (shift_va (length res) va), d, v; split; [exact (end_abs_at _ _ _ _ Ha He) |].
    destruct H as [Hf Hl Hab Hout Hp Em]; constructor; try assumption.
    + exact (fp_end_st _ _ _ _ _ _ Hab Hf).
    + intros r i E; destruct va as [? ? | ? | r' i']; simpl in E; [discriminate | discriminate | exact (Hab r' i' eq_refl)].
    + rewrite Em, end_st_add_last, write_end_st by exact Hab; reflexivity.
Qed.


Lemma mv_runs s m va d v out : mv_at s m va d v -> runs m out -> exists s' va' d' v', runs s s' /\ mv_at s' out va' d' v'.
Proof.
  intros H Hr; revert s va d v H; induction Hr as [m m' Hm | m | m k out _ IH1 _ IH2]; intros s va d v H.
  - destruct (mv_step _ _ _ _ _ _ H Hm) as (s' & va' & d' & v' & Hs & H'); exists s', va', d', v'; split; [apply rt_step; exact Hs | exact H'].
  - exists s, va, d, v; split; [apply rt_refl | exact H].
  - destruct (IH1 _ _ _ _ H) as (s1 & va1 & d1 & v1 & R1 & H1); destruct (IH2 _ _ _ _ H1) as (s2 & va2 & d2 & v2 & R2 & H2).
    exists s2, va2, d2, v2; split; [exact (rt_trans _ _ _ _ _ R1 R2) | exact H2].
Qed.

Lemma mv_le s m va d v : mv_at s m va d v -> le_sharp s m.
Proof.
  intros [Hf Hl Hab Hout Hp ->].
  eapply rt_trans; [apply rt_step; apply (LeMoveValue (va, d) s (state_write (va, d) s (VBot (ty_of v))) v Hf) | apply rt_step, LePermAnons, Permutation_cons_append].
  - apply state_updates_write; split; [exists v; split; [exact Hf | reflexivity] | reflexivity].
  - exact Hl.
  - intros [Ha | Hi]; [exact (not_abs_path _ _ Hab Ha) | exact (Hout Hi)].
  - exact Hp.
Qed.

Lemma move_answers fp ov ob v :
  fp_applies fp ov v -> state_updates fp ov (VBot (ty_of v)) ob -> ~ has_outer_loan v ->
  ~ (fp_inside_region_abs fp \/ fp_inside_borrowed_val fp) -> (forall ta tb, ty_of v <> TPair ta tb) ->
  answers ov (push_anon v ob).
Proof.
  intros Hf Hu Hl Hin Hp; destruct fp as [va d].
  apply state_updates_write in Hu as [_ ->].
  assert (H : mv_at ov (add_last v (state_write (va, d) ov (VBot (ty_of v)))) va d v).
  { constructor; try assumption; [intros r i E; apply Hin; left; exists r, i; exact E | intro Hi; apply Hin; right; exact Hi | reflexivity]. }
  apply (answers_trans _ (add_last v (state_write (va, d) ov (VBot (ty_of v))))).
  - intros out Hr; destruct (mv_runs _ _ _ _ _ _ H Hr) as (s' & va' & d' & v' & Rs & H'); exists s'; split; [exact Rs | exact (mv_le _ _ _ _ _ H')].
  - intro out; apply padded_runs; eexists; split; [apply pad_refl |].
    destruct (state_write (va, d) ov (VBot (ty_of v))) as [fr an ab]; apply reorder_anons, Permutation_sym, Permutation_cons_append.
Qed.
