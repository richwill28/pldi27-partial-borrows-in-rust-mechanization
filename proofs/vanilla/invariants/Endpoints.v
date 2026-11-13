(*! The three label invariants of LLBC+ ([unique_loans], [kinds_dont_mix],
    [unique_mut_borrows]) restated over the loans and borrows of a state
    ([state_eps]), and kept by every step. *)

From Stdlib Require Import List Permutation Lia PeanoNat.
Require Import Mechanization.semantics.vanilla.combined.PlusSemantics.
Require Import Mechanization.semantics.vanilla.combined.data.State Mechanization.semantics.vanilla.combined.PlusSemantics.
Require Import Mechanization.semantics.vanilla.symbolic.data.Values.
Require Import Mechanization.syntax.vanilla.Syntax Mechanization.semantics.common.operations.CommonOperations Mechanization.semantics.vanilla.common.operations.VanillaOperations.
Require Import Mechanization.semantics.vanilla.common.operations.VanillaOperations.
Require Import Mechanization.proofs.vanilla.spec.StateWF.
Require Import Mechanization.proofs.vanilla.combined.PlusSemantics.
Require Import Mechanization.proofs.vanilla.combined.FreshLabel.
Require Import Mechanization.proofs.vanilla.combined.Relabel.
Require Import Mechanization.proofs.vanilla.symbolic.operations.ValueOperations.
Require Import Mechanization.proofs.vanilla.invariants.VanillaWF.
Require Mechanization.proofs.vanilla.symbolic.SymbolicSemantics.
Require Mechanization.proofs.vanilla.syntax.Syntax Mechanization.semantics.common.operations.CommonOperations Mechanization.semantics.vanilla.common.operations.VanillaOperations.
Require Import Mechanization.semantics.common.data.Base Mechanization.proofs.common.lib Mechanization.proofs.common.operations.CommonOperations.
Import ListNotations.

(** * Endpoint lists *)

(** The type is that of the content: a shared borrow's type is matched with
    its loan's through it. *)
Inductive endpoint : Type :=
  | ELoan : tyref_mode -> loc -> ty -> endpoint
  | EBorrow : tyref_mode -> loc -> ty -> endpoint.

Definition ep_label (e : endpoint) : loc := match e with ELoan _ l _ | EBorrow _ l _ => l end.

Definition ep_kind (e : endpoint) : tyref_mode := match e with ELoan k _ _ | EBorrow k _ _ => k end.

Definition loan_labs (es : list endpoint) : list loc :=
  flat_map (fun e => match e with ELoan _ l _ => [l] | _ => [] end) es.

Definition mut_labs (es : list endpoint) : list loc :=
  flat_map (fun e => match e with EBorrow TMut l _ => [l] | _ => [] end) es.

Record own (es : list endpoint) : Prop := {
  own_loans : NoDup (loan_labs es);
  own_kinds : forall e e', In e es -> In e' es -> ep_label e = ep_label e' -> ep_kind e = ep_kind e';
  own_muts : NoDup (mut_labs es);
}.

Lemma ep_eq_dec (e e' : endpoint) : {e = e'} + {e <> e'}.
Proof.
  decide equality;
    first [apply Nat.eq_dec | apply Mechanization.proofs.vanilla.syntax.Syntax.ty_eq_dec | decide equality].
Defined.

Definition cnt (x : endpoint) (es : list endpoint) : nat := count_occ ep_eq_dec es x.

Lemma cnt_app x a b : cnt x (a ++ b) = cnt x a + cnt x b.
Proof. apply count_occ_app. Qed.

Lemma cnt_cons x a l : cnt x (a :: l) = cnt x [a] + cnt x l.
Proof. unfold cnt; simpl; destruct (ep_eq_dec a x); reflexivity. Qed.

Lemma cnt_nil x : cnt x [] = 0.
Proof. reflexivity. Qed.

Lemma perm_cnt a b : Permutation a b <-> forall x, cnt x a = cnt x b.
Proof. apply Permutation_count_occ. Qed.

Lemma in_cnt e l : In e l <-> cnt e l > 0.
Proof. apply count_occ_In. Qed.

Ltac perm_solve :=
  apply (proj2 (perm_cnt _ _)); let x := fresh "x" in intro x;
  repeat match goal with H : @Permutation endpoint ?a ?b |- _ =>
    let H' := fresh in pose proof (proj1 (perm_cnt a b) H x) as H'; clear H end;
  repeat match goal with
    | |- context [cnt ?y (?a :: ?l)] => lazymatch l with [] => fail | _ => rewrite (cnt_cons y a l) end
    | H : context [cnt ?y (?a :: ?l)] |- _ => lazymatch l with [] => fail | _ => rewrite (cnt_cons y a l) in H end
    | |- context [cnt ?y (?a ++ ?b)] => rewrite (cnt_app y a b)
    | H : context [cnt ?y (?a ++ ?b)] |- _ => rewrite (cnt_app y a b) in H
    | |- context [cnt ?y []] => rewrite (cnt_nil y)
    | H : context [cnt ?y []] |- _ => rewrite (cnt_nil y) in H
    end;
  lia.

Lemma loan_labs_in es l : In l (loan_labs es) -> exists e, In e es /\ ep_label e = l /\ exists k t, e = ELoan k l t.
Proof.
  intro H; apply in_flat_map in H as [e [He Hl]].
  destruct e as [k m t | k m t]; simpl in Hl; [destruct Hl as [<- | []] | contradiction].
  exists (ELoan k m t); repeat split; [exact He | exists k, t; reflexivity].
Qed.

Lemma mut_labs_in es l : In l (mut_labs es) -> exists t, In (EBorrow TMut l t) es.
Proof.
  intro H; apply in_flat_map in H as [e [He Hl]].
  destruct e as [k m t | [|] m t]; simpl in Hl; try contradiction; destruct Hl as [<- | []]; exists t; exact He.
Qed.

Lemma loan_label_member es k l t : In (ELoan k l t) es -> In l (loan_labs es).
Proof. intro H; apply in_flat_map; exists (ELoan k l t); split; [exact H | left; reflexivity]. Qed.

Lemma own_perm es es' : Permutation es es' -> own es -> own es'.
Proof.
  intros Hp [Hl Hk Hm]; constructor.
  - exact (Permutation_NoDup (Permutation_flat_map _ Hp) Hl).
  - intros e e' He He'; apply Hk; apply (Permutation_in _ (Permutation_sym Hp)); assumption.
  - exact (Permutation_NoDup (Permutation_flat_map _ Hp) Hm).
Qed.

Lemma own_nil : own [].
Proof. constructor; [constructor | intros e e' [] | constructor]. Qed.

Lemma own_app_l es X : own (es ++ X) -> own es.
Proof.
  intros [Hl Hk Hm]; unfold loan_labs, mut_labs in *; rewrite flat_map_app in Hl, Hm; constructor.
  - exact (NoDup_app_remove_r _ _ Hl).
  - intros e e' He He'; apply Hk; apply in_or_app; left; assumption.
  - exact (NoDup_app_remove_r _ _ Hm).
Qed.

Lemma own_drop es es' X : Permutation (es' ++ X) es -> own es -> own es'.
Proof. intros Hp Ho; exact (own_app_l _ X (own_perm _ _ (Permutation_sym Hp) Ho)). Qed.

Lemma own_cons e es :
  own es ->
  (forall e', In e' es -> ep_label e' = ep_label e -> ep_kind e' = ep_kind e) ->
  (forall l, In l (loan_labs [e]) -> ~ In l (loan_labs es)) ->
  (forall l, In l (mut_labs [e]) -> ~ In l (mut_labs es)) ->
  own (e :: es).
Proof.
  intros [Hl Hk Hm] Hx Hnl Hnm; constructor.
  - replace (loan_labs (e :: es)) with (loan_labs [e] ++ loan_labs es)
      by (unfold loan_labs; simpl; rewrite app_nil_r; reflexivity).
    apply NoDup_app; [destruct e as [? ? ? | [|] ? ?]; repeat constructor; simpl; tauto | exact Hl |].
    intros l H1 H2; exact (Hnl _ H1 H2).
  - intros a b [<- | Ha] [<- | Hb] E; [reflexivity | | |].
    + symmetry; apply Hx; [exact Hb | symmetry; exact E].
    + apply Hx; [exact Ha | exact E].
    + exact (Hk _ _ Ha Hb E).
  - replace (mut_labs (e :: es)) with (mut_labs [e] ++ mut_labs es)
      by (unfold mut_labs; simpl; rewrite app_nil_r; reflexivity).
    apply NoDup_app; [destruct e as [? ? ? | [|] ? ?]; repeat constructor; simpl; tauto | exact Hm |].
    intros l H1 H2; exact (Hnm _ H1 H2).
Qed.

Definition fresh_in (l : loc) (es : list endpoint) : Prop := forall e, In e es -> ep_label e <> l.

Lemma fresh_loan l es : fresh_in l es -> ~ In l (loan_labs es).
Proof. intros Hf H; destruct (loan_labs_in _ _ H) as (e & He & E & _); exact (Hf _ He E). Qed.

Lemma fresh_mut l es : fresh_in l es -> ~ In l (mut_labs es).
Proof. intros Hf H; destruct (mut_labs_in _ _ H) as [t Ht]; exact (Hf _ Ht eq_refl). Qed.

Lemma own_cons_fresh e es : own es -> fresh_in (ep_label e) es -> own (e :: es).
Proof.
  intros Ho Hf; apply (own_cons _ _ Ho).
  - intros e' He' E; exfalso; exact (Hf _ He' E).
  - intros l Hl; destruct e; simpl in Hl; try (destruct t); simpl in Hl; try contradiction;
      destruct Hl as [<- | []]; exact (fresh_loan _ _ Hf).
  - intros l Hl; destruct e as [? ? ? | [|] ? ?]; simpl in Hl; try contradiction;
      destruct Hl as [<- | []]; exact (fresh_mut _ _ Hf).
Qed.

Lemma own_shr_bor l t t' es : own es -> In (ELoan TShr l t') es -> own (EBorrow TShr l t :: es).
Proof.
  intros Ho Hin; apply (own_cons _ _ Ho); simpl; [| tauto | tauto].
  intros e' He' E; rewrite (own_kinds _ Ho _ _ He' Hin E); reflexivity.
Qed.

Lemma own_pair k l t es : own es -> fresh_in l es -> own (ELoan k l t :: EBorrow k l t :: es).
Proof.
  intros Ho Hf; assert (H1 : own (EBorrow k l t :: es)) by exact (own_cons_fresh (EBorrow k l t) _ Ho Hf).
  apply (own_cons _ _ H1).
  - intros e' [<- | He'] E; [reflexivity | exfalso; exact (Hf _ He' E)].
  - simpl; intros l' [<- | []]; destruct k; exact (fresh_loan _ _ Hf).
  - destruct k; simpl; tauto.
Qed.

Lemma own_add_repeat l t t' n es : own es -> In (ELoan TShr l t') es -> own (repeat (EBorrow TShr l t) n ++ es).
Proof.
  intros Ho Hin; induction n as [| n IH]; [exact Ho |].
  apply (own_shr_bor _ _ t' _ IH); apply in_or_app; right; exact Hin.
Qed.

Definition ren_ep (l0 l1 : loc) (e : endpoint) : endpoint :=
  match e with
  | ELoan k l t => ELoan k (ren l0 l1 l) t
  | EBorrow k l t => EBorrow k (ren l0 l1 l) t
  end.

Lemma loan_labs_ren l0 l1 es : loan_labs (map (ren_ep l0 l1) es) = map (ren l0 l1) (loan_labs es).
Proof. unfold loan_labs; induction es as [| [k l t | k l t] es IH]; simpl; rewrite ?IH; reflexivity. Qed.

Lemma mut_labs_ren l0 l1 es : mut_labs (map (ren_ep l0 l1) es) = map (ren l0 l1) (mut_labs es).
Proof. unfold mut_labs; induction es as [| [k l t | [|] l t] es IH]; simpl; rewrite ?IH; reflexivity. Qed.

Lemma own_relabel l0 l1 es : own es -> own (map (ren_ep l0 l1) es).
Proof.
  assert (Hinj : forall xs, NoDup xs -> NoDup (map (ren l0 l1) xs)).
  { induction 1; simpl; constructor; [| assumption].
    intro Hin; apply in_map_iff in Hin as [y [E Hy]]; apply ren_inj in E; subst; contradiction. }
  intros [Hl Hk Hm]; constructor.
  - rewrite loan_labs_ren; exact (Hinj _ Hl).
  - intros e e' He He' E.
    apply in_map_iff in He as [x [<- Hx]]; apply in_map_iff in He' as [x' [<- Hx']].
    assert (Hlab : ep_label x = ep_label x') by (destruct x, x'; simpl in E; exact (ren_inj _ _ _ _ E)).
    pose proof (Hk _ _ Hx Hx' Hlab); destruct x, x'; simpl in *; assumption.
  - rewrite mut_labs_ren; exact (Hinj _ Hm).
Qed.

(** * The endpoints of a value *)

Fixpoint val_eps (v : val) : list endpoint :=
  match v with
  | VPair a b => val_eps a ++ val_eps b
  | VLeft a _ | VRight _ a => val_eps a
  | VMutLoan l t => [ELoan TMut l t]
  | VShrLoan l a => ELoan TShr l (ty_of a) :: val_eps a
  | VMutBor l a => EBorrow TMut l (ty_of a) :: val_eps a
  | VShrBor l t => [EBorrow TShr l t]
  | _ => []
  end.

Lemma eps_of_dp dp v x e : dp_applies dp v x -> In e (val_eps x) -> In e (val_eps v).
Proof. intro Hd; revert e; induction Hd; intros e He; simpl; auto using in_or_app. Qed.

Lemma dp_eps dp v x : dp_applies dp v x -> exists rest, Permutation (val_eps v) (val_eps x ++ rest).
Proof.
  induction 1 as [v | v0 v1 v dp _ [r IH] | v0 v1 v dp _ [r IH] | v0 v t dp _ [r IH] | v0 v t dp _ [r IH]
                 | v0 v l dp _ [r IH] | v0 v l dp _ [r IH]].
  - exists []; rewrite app_nil_r; reflexivity.
  - exists (r ++ val_eps v1); simpl; perm_solve.
  - exists (r ++ val_eps v0); simpl; perm_solve.
  - exists r; exact IH.
  - exists r; exact IH.
  - exists (ELoan TShr l (ty_of v0) :: r); simpl; perm_solve.
  - exists (EBorrow TMut l (ty_of v0) :: r); simpl; perm_solve.
Qed.

Lemma val_updates_eps dp v w v' :
  vanilla.symbolic.operations.ValueOperations.val_updates dp v w v' -> forall x, dp_applies dp v x ->
  Permutation (val_eps v' ++ val_eps x) (val_eps v ++ val_eps w).
Proof.
  induction 1 as [v w _ | v w v' t pi _ IH | v w v' t pi _ IH | v0 v1 w v0' pi _ IH | v0 v1 w v1' pi _ IH
                 | v w v' l pi Hv IH | v w v' l pi Hv IH]; intros x Hd;
    inversion Hd; subst.
  - perm_solve.
  - exact (IH _ ltac:(eassumption)).
  - exact (IH _ ltac:(eassumption)).
  - pose proof (IH _ ltac:(eassumption)); simpl; perm_solve.
  - pose proof (IH _ ltac:(eassumption)); simpl; perm_solve.
  - pose proof (IH _ ltac:(eassumption)); simpl; rewrite (Mechanization.proofs.vanilla.symbolic.operations.ValueOperations.val_updates_ty _ _ _ _ Hv); perm_solve.
  - pose proof (IH _ ltac:(eassumption)); simpl; rewrite (Mechanization.proofs.vanilla.symbolic.operations.ValueOperations.val_updates_ty _ _ _ _ Hv); perm_solve.
Qed.

(** Where an endpoint sits: the subvalue it is the root of. *)
Definition ep_at (e : endpoint) (sv : val) : Prop :=
  match sv with
  | VMutLoan l t => e = ELoan TMut l t
  | VShrLoan l u => e = ELoan TShr l (ty_of u)
  | VMutBor l u => e = EBorrow TMut l (ty_of u)
  | VShrBor l t => e = EBorrow TShr l t
  | _ => False
  end.

Lemma ep_at_here e v : ep_at e v -> In e (val_eps v).
Proof. destruct v; simpl; intro H; try contradiction; left; symmetry; exact H. Qed.

Lemma ep_at_loc e sv : ep_at e sv -> is_borrow_loan (ep_label e) sv.
Proof. destruct sv; simpl; intro H; try contradiction; subst e; constructor. Qed.

Lemma eps_at e : forall v, In e (val_eps v) -> exists dp sv, dp_applies dp v sv /\ ep_at e sv.
Proof.
  induction v; simpl; intro Hin; try contradiction.
  - apply in_app_or in Hin as [Hin | Hin].
    + destruct (IHv1 Hin) as (dp & sv & Hd & Ha); exists (PiProj 0 :: dp), sv; split; [constructor; exact Hd | exact Ha].
    + destruct (IHv2 Hin) as (dp & sv & Hd & Ha); exists (PiProj 1 :: dp), sv; split; [constructor; exact Hd | exact Ha].
  - destruct (IHv Hin) as (dp & sv & Hd & Ha); exists (PiProj 0 :: dp), sv; split; [constructor; exact Hd | exact Ha].
  - destruct (IHv Hin) as (dp & sv & Hd & Ha); exists (PiProj 1 :: dp), sv; split; [constructor; exact Hd | exact Ha].
  - destruct Hin as [<- | []]; exists [], (VMutLoan l t); split; [constructor | reflexivity].
  - destruct Hin as [<- | Hin]; [exists [], (VShrLoan l v); split; [constructor | reflexivity] |].
    destruct (IHv Hin) as (dp & sv & Hd & Ha); exists (PiUnloan :: dp), sv; split; [constructor; exact Hd | exact Ha].
  - destruct Hin as [<- | Hin]; [exists [], (VMutBor l v); split; [constructor | reflexivity] |].
    destruct (IHv Hin) as (dp & sv & Hd & Ha); exists (PiUnbor :: dp), sv; split; [constructor; exact Hd | exact Ha].
  - destruct Hin as [<- | []]; exists [], (VShrBor l t); split; [constructor | reflexivity].
Qed.

Lemma no_locs_eps v : val_has_no_locs v -> val_eps v = [].
Proof.
  intro H; destruct (val_eps v) as [| e es] eqn:E; [reflexivity | exfalso].
  destruct (eps_at e v ltac:(rewrite E; left; reflexivity)) as (dp & sv & Hd & Ha).
  exact (H _ (VCL _ _ _ _ Hd (ep_at_loc _ _ Ha))).
Qed.

Lemma bot_of_eps t : val_eps (bot_of t) = [].
Proof. induction t; simpl; rewrite ?IHt1, ?IHt2; reflexivity. Qed.

Lemma sym_of_eps t : val_eps (sym_of t) = [].
Proof. apply no_locs_eps, sym_of_no_locs. Qed.

Lemma strip_outer_loans_eps v :
  no_mut_loans v -> no_borrows v -> val_eps (strip_outer_loans v) = [].
Proof.
  intros; apply no_locs_eps, strip_outer_loans_no_locs; assumption.
Qed.

Lemma relabel_eps l0 l1 v : val_eps (relabel_val l0 l1 v) = map (ren_ep l0 l1) (val_eps v).
Proof. induction v; simpl; rewrite ?relabel_val_ty, ?IHv, ?IHv1, ?IHv2, ?map_app; reflexivity. Qed.

Lemma loan_labels_eps v : val_loan_labels v = loan_labs (val_eps v).
Proof. unfold loan_labs; induction v; simpl; rewrite ?flat_map_app; simpl; congruence. Qed.

Lemma mut_labels_eps v : val_mut_borrow_labels v = mut_labs (val_eps v).
Proof. unfold mut_labs; induction v; simpl; rewrite ?flat_map_app; simpl; congruence. Qed.

(** * The endpoints of a state *)

Definition state_eps (o : state) : list endpoint := flat_map val_eps (state_vals o).

Lemma state_eps_at e o : In e (state_eps o) -> exists fp sv, fp_applies fp o sv /\ ep_at e sv.
Proof.
  intro H; apply in_flat_map in H as [w [Hw He]].
  destruct (state_vals_addr _ _ Hw) as [va Hva]; destruct (eps_at _ _ He) as (dp & sv & Hd & Ha).
  exists (va, dp), sv; split; [exists w; split; assumption | exact Ha].
Qed.

Lemma fp_eps fp o x e : fp_applies fp o x -> In e (val_eps x) -> In e (state_eps o).
Proof.
  intros [w [Hg Hd]] Hx; apply in_flat_map; exists w; split; [exact (state_vals_complete _ _ _ Hg) |].
  exact (eps_of_dp _ _ _ _ Hd Hx).
Qed.

Lemma at_state_eps fp o sv e : fp_applies fp o sv -> ep_at e sv -> In e (state_eps o).
Proof. intros Hf Ha; exact (fp_eps _ _ _ _ Hf (ep_at_here _ _ Ha)). Qed.

Lemma state_ep_location o e : In e (state_eps o) -> state_contains_loc (ep_label e) o.
Proof. intro He; destruct (state_eps_at _ _ He) as (fp & sv & Hf & Ha); exact (SCL _ _ _ _ Hf (ep_at_loc _ _ Ha)). Qed.

Lemma state_contains_loc_ep l o : state_contains_loc l o -> exists e, In e (state_eps o) /\ ep_label e = l.
Proof.
  inversion 1 as [? fp v ? Hf Hb]; subst.
  destruct Hb; eexists; (split; [exact (at_state_eps _ _ _ _ Hf eq_refl) | reflexivity]).
Qed.

Lemma state_shared_borrow_ep o l t : In (EBorrow TShr l t) (state_eps o) -> state_contains_shr_bor l o.
Proof.
  intro H; destruct (state_eps_at _ _ H) as (fp & sv & Hf & Ha).
  destruct sv; simpl in Ha; try contradiction; try discriminate; injection Ha as <- <-.
  econstructor; [exact Hf | constructor].
Qed.

Lemma state_eps_fresh l o : ~ state_contains_loc l o -> fresh_in l (state_eps o).
Proof. intros Hn e He E; apply Hn; rewrite <- E; exact (state_ep_location _ _ He). Qed.

Lemma loan_labels_state o : flat_map val_loan_labels (state_vals o) = loan_labs (state_eps o).
Proof.
  unfold state_eps; induction (state_vals o) as [| w ws IH]; [reflexivity |].
  simpl; unfold loan_labs in *; rewrite flat_map_app, <- IH, loan_labels_eps; reflexivity.
Qed.

Lemma mut_labels_state o : flat_map val_mut_borrow_labels (state_vals o) = mut_labs (state_eps o).
Proof.
  unfold state_eps; induction (state_vals o) as [| w ws IH]; [reflexivity |].
  simpl; unfold mut_labs in *; rewrite flat_map_app, <- IH, mut_labels_eps; reflexivity.
Qed.

Lemma kind_contains e o : In e (state_eps o) ->
  (ep_kind e = TShr -> state_contains_shr_loan (ep_label e) o \/ state_contains_shr_bor (ep_label e) o) /\
  (ep_kind e = TMut -> state_contains_mut_loan (ep_label e) o \/ state_contains_mut_bor (ep_label e) o).
Proof.
  intro He; destruct (state_eps_at _ _ He) as (fp & sv & Hf & Ha).
  destruct sv; simpl in Ha; try contradiction; subst e; simpl; split; intro K; try discriminate;
    first [left; econstructor; [exact Hf | constructor] | right; econstructor; [exact Hf | constructor]].
Qed.

Lemma eps_shr_bor l o : state_contains_shr_bor l o <-> exists t, In (EBorrow TShr l t) (state_eps o).
Proof.
  split.
  - inversion 1 as [? ? fp v Hf Hs]; subst; inversion Hs; subst; eexists; exact (at_state_eps _ _ _ _ Hf eq_refl).
  - intros [t H]; exact (state_shared_borrow_ep _ _ _ H).
Qed.

Lemma eps_mut_bor l o : state_contains_mut_bor l o <-> exists t, In (EBorrow TMut l t) (state_eps o).
Proof.
  split.
  - inversion 1 as [? ? fp v Hf Hs]; subst; inversion Hs; subst; eexists; exact (at_state_eps _ _ _ _ Hf eq_refl).
  - intros [t H]; destruct (state_eps_at _ _ H) as (fp & sv & Hf & Ha).
    destruct sv; simpl in Ha; try contradiction; try discriminate; injection Ha as E1 E2; subst; econstructor; [exact Hf | constructor].
Qed.

Lemma eps_mut_loan l o : state_contains_mut_loan l o <-> exists t, In (ELoan TMut l t) (state_eps o).
Proof.
  split.
  - inversion 1 as [? ? fp v Hf Hs]; subst; inversion Hs; subst; eexists; exact (at_state_eps _ _ _ _ Hf eq_refl).
  - intros [t H]; destruct (state_eps_at _ _ H) as (fp & sv & Hf & Ha).
    destruct sv; simpl in Ha; try contradiction; try discriminate; injection Ha as E1 E2; subst; econstructor; [exact Hf | constructor].
Qed.

Lemma eps_shr_loan l o : state_contains_shr_loan l o <-> exists t, In (ELoan TShr l t) (state_eps o).
Proof.
  split.
  - inversion 1 as [? ? fp v Hf Hs]; subst; inversion Hs; subst; eexists; exact (at_state_eps _ _ _ _ Hf eq_refl).
  - intros [t H]; destruct (state_eps_at _ _ H) as (fp & sv & Hf & Ha).
    destruct sv; simpl in Ha; try contradiction; try discriminate; injection Ha as E1 E2; subst; econstructor; [exact Hf | constructor].
Qed.

Lemma scl_eps l o : state_contains_loc l o <-> In l (map ep_label (state_eps o)).
Proof.
  rewrite in_map_iff; split.
  - intro H; destruct (state_contains_loc_ep _ _ H) as (e & He & El); exists e; split; assumption.
  - intros (e & <- & He); exact (state_ep_location _ _ He).
Qed.

Lemma own_of_wf o : state_wf o -> own (state_eps o).
Proof.
  intro Hw; constructor.
  - rewrite <- loan_labels_state; exact (wf_loans_unique _ Hw).
  - intros e e' He He' E.
    destruct (kind_contains _ _ He) as [Hs Hm]; destruct (kind_contains _ _ He') as [Hs' Hm'].
    pose proof (wf_kinds_separate _ Hw) as Hk.
    destruct (ep_kind e) eqn:K, (ep_kind e') eqn:K'; try reflexivity; exfalso.
    + destruct (Hk _ (Hs' eq_refl)) as [N1 N2]; rewrite <- E in N1, N2; destruct (Hm eq_refl); contradiction.
    + destruct (Hk _ (Hs eq_refl)) as [N1 N2]; rewrite E in N1, N2; destruct (Hm' eq_refl); contradiction.
  - rewrite <- mut_labels_state; exact (wf_mut_borrows_unique _ Hw).
Qed.

Lemma unique_loans_own o : own (state_eps o) -> unique_loans o.
Proof. intro Ho; unfold unique_loans; rewrite loan_labels_state; exact (own_loans _ Ho). Qed.

Lemma unique_mut_borrows_own o : own (state_eps o) -> unique_mut_borrows o.
Proof. intro Ho; unfold unique_mut_borrows; rewrite mut_labels_state; exact (own_muts _ Ho). Qed.

Lemma kinds_dont_mix_own o : own (state_eps o) -> kinds_dont_mix o.
Proof.
  intros Ho l Hs.
  assert (Hshr : exists e, In e (state_eps o) /\ ep_label e = l /\ ep_kind e = TShr).
  { destruct Hs as [Hs | Hs]; inversion Hs as [? ? fp v Hf Hl]; subst; inversion Hl; subst;
      eexists; (split; [exact (at_state_eps _ _ _ _ Hf eq_refl) | split; reflexivity]). }
  destruct Hshr as (e & He & El & Ek).
  split; intro Hm; inversion Hm as [? ? fp x Hf Hl]; subst; inversion Hl; subst;
    pose proof (own_kinds _ Ho _ _ He (at_state_eps _ _ _ _ Hf eq_refl) eq_refl); rewrite Ek in *; discriminate.
Qed.

(** * Writes *)

Lemma state_set_split va o o' old new :
  state_get_va va o = Some old -> state_set_va va new o o' ->
  exists pre post, state_vals o = pre ++ old :: post /\ state_vals o' = pre ++ new :: post.
Proof.
  intros Hg Hs.
  destruct Hs as [n v fr an an' ab Hlu | n x v fr fr' f an ab Hn Hlu |
    i v ahd atl a a' fr an before after Hlu].
  all: repeat match goal with z := _ |- _ => unfold z in *; clear z end.
  all: inversion Hlu as [nn vv xs xs' pre w post E0 E1 E2]; subst; cbn in Hg.
  - rewrite nth_error_length in Hg; injection Hg as <-.
    exists (flat_map (fun f => [locv f; inv f; retv f]) fr ++ pre), (post ++ concat ab).
    unfold state_vals; cbn; rewrite <- !app_assoc; cbn; auto.
  - rewrite nth_error_length in Hn, Hg; injection Hn as <-; cbn in Hg; injection Hg as <-.
    destruct x; cbn.
    + exists (flat_map (fun f => [locv f; inv f; retv f]) pre),
        (inv w :: retv w :: flat_map (fun f => [locv f; inv f; retv f]) post ++ an ++ concat ab).
      unfold state_vals; cbn; rewrite !flat_map_app; cbn; rewrite <- !app_assoc; auto.
    + exists (flat_map (fun f => [locv f; inv f; retv f]) pre ++ [locv w]),
        (retv w :: flat_map (fun f => [locv f; inv f; retv f]) post ++ an ++ concat ab).
      unfold state_vals; cbn; rewrite !flat_map_app; cbn; rewrite <- !app_assoc; auto.
    + exists (flat_map (fun f => [locv f; inv f; retv f]) pre ++ [locv w; inv w]),
        (flat_map (fun f => [locv f; inv f; retv f]) post ++ an ++ concat ab).
      unfold state_vals; cbn; rewrite !flat_map_app; cbn; rewrite <- !app_assoc; auto.
  - unfold get_abs in Hg; cbn in Hg; rewrite nth_error_length in Hg; cbn in Hg.
    rewrite nth_error_length in Hg; injection Hg as <-.
    exists (flat_map (fun f => [locv f; inv f; retv f]) fr ++ an ++ concat ahd ++ pre),
      (post ++ concat atl).
    unfold state_vals; cbn; rewrite !concat_app; cbn; rewrite <- !app_assoc; cbn; auto.
Qed.

Lemma state_set_eps va o o' old new :
  state_get_va va o = Some old -> state_set_va va new o o' ->
  Permutation (state_eps o' ++ val_eps old) (state_eps o ++ val_eps new).
Proof.
  intros Hg Hs; destruct (state_set_split _ _ _ _ _ Hg Hs) as (pre & post & E & E').
  unfold state_eps; rewrite E, E', !flat_map_app; simpl; perm_solve.
Qed.

Lemma state_updates_eps_at fp o w o' x :
  state_updates fp o w o' -> fp_applies fp o x ->
  Permutation (state_eps o' ++ val_eps x) (state_eps o ++ val_eps w).
Proof.
  intros (b & b' & Hg & Hv & Hs) [b0 [Hg0 Hd]]; rewrite Hg in Hg0; injection Hg0 as <-.
  pose proof (state_set_eps _ _ _ _ _ Hg Hs); pose proof (val_updates_eps _ _ _ _ Hv _ Hd); perm_solve.
Qed.

Lemma state_updates_bot_in fp o t o1 x e :
  state_updates fp o (VBot t) o1 -> fp_applies fp o x -> In e (state_eps o1) -> In e (state_eps o).
Proof.
  intros Hu Hb He; pose proof (state_updates_eps_at _ _ _ _ _ Hu Hb) as Hp; simpl in Hp; rewrite app_nil_r in Hp.
  apply (Permutation_in _ Hp), in_or_app; left; exact He.
Qed.

Lemma state_eps_parts fr an ab :
  state_eps {| frames := fr; anons := an; abs := ab |} =
  flat_map val_eps (flat_map (fun f => [locv f; inv f; retv f]) fr) ++ flat_map val_eps an ++ flat_map val_eps (concat ab).
Proof. unfold state_eps, state_vals; simpl; rewrite !flat_map_app; reflexivity. Qed.

Lemma push_anon_eps v o : Permutation (state_eps (push_anon v o)) (val_eps v ++ state_eps o).
Proof. destruct o as [fr an ab]; unfold push_anon; simpl; rewrite !state_eps_parts; simpl; perm_solve. Qed.

Lemma push_abs_eps a o : Permutation (state_eps (push_abs a o)) (flat_map val_eps a ++ state_eps o).
Proof.
  destruct o as [fr an ab]; unfold push_abs; simpl; rewrite !state_eps_parts; simpl; rewrite flat_map_app; perm_solve.
Qed.

Lemma give_back_eps fp o v o' x :
  give_back fp x o v o' ->
  Permutation (state_eps o' ++ val_eps x) (state_eps o ++ val_eps v).
Proof.
  destruct 1 as [fp x o v o' _ Hx Hu | v e FR an ahd ahd' atl abtl Hnl]; [exact (state_updates_eps_at _ _ _ _ _ Hu Hx) |].
  rewrite !state_eps_parts, (no_locs_eps _ Hnl), !concat_app; simpl; rewrite !flat_map_app; simpl; perm_solve.
Qed.

Lemma end_shared_loan_eps fp o o' l v :
  give_back fp (VShrLoan l v) o v o' ->
  Permutation (state_eps o) (ELoan TShr l (ty_of v) :: state_eps o').
Proof. intros Hg; pose proof (give_back_eps _ _ _ _ _ Hg); simpl in *; perm_solve. Qed.

(** * Reorganisations and refinement steps *)

Lemma own_write fp o w o' : state_updates fp o w o' -> val_eps w = [] -> own (state_eps o) -> own (state_eps o').
Proof.
  intros Hu Hw Ho; destruct (state_updates_then_applies2 _ _ _ _ Hu) as [x Hx].
  refine (own_drop _ _ (val_eps x) _ Ho); pose proof (state_updates_eps_at _ _ _ _ _ Hu Hx).
  rewrite Hw in *; perm_solve.
Qed.

Lemma end_elem_eps e e' : vanilla.symbolic.operations.ValueOperations.end_elem e e' -> val_eps e' = val_eps e.
Proof. destruct 1 as [l t | l v Hn]; simpl; [reflexivity | rewrite ty_of_sym_of, sym_of_eps, (no_locs_eps _ Hn); reflexivity]. Qed.

Lemma end_abstraction_eps a res : SymbolicSemantics.end_abstraction a res -> flat_map val_eps res = flat_map val_eps a.
Proof. induction 1 as [| e e' a res He _ IH]; simpl; [reflexivity | rewrite (end_elem_eps _ _ He), IH; reflexivity]. Qed.

Lemma to_abs_eps v a : SymbolicSemantics.to_abs v a -> Permutation (val_eps v) (flat_map val_eps (concat a)).
Proof.
  induction 1 as [v Hn | v v' t a [-> | ->] _ IH | l t | l v Hn | vl al vr ar _ IHl _ IHr | l t | l v va _ _ _ IH];
    simpl; rewrite ?app_nil_r.
  - rewrite (no_locs_eps _ Hn); reflexivity.
  - exact IH.
  - exact IH.
  - reflexivity.
  - rewrite (no_locs_eps _ Hn); reflexivity.
  - rewrite concat_app, flat_map_app; perm_solve.
  - reflexivity.
  - perm_solve.
Qed.

Lemma merge_abs_eps a0 a1 a : SymbolicSemantics.merge_abs a0 a1 a ->
  exists X, Permutation (flat_map val_eps a ++ X) (flat_map val_eps a0 ++ flat_map val_eps a1) /\
            (forall l t, ~ In (ELoan TShr l t) X) /\
            forall e, In e X ->
              (exists t, (e = ELoan TMut (ep_label e) t \/ e = EBorrow TMut (ep_label e) t) /\
                 In (ELoan TMut (ep_label e) t) X /\ In (EBorrow TMut (ep_label e) t) X) \/
              ((exists t, e = EBorrow TShr (ep_label e) t) /\ exists t', In (ELoan TShr (ep_label e) t') (flat_map val_eps a0)).
Proof.
  induction 1 as [a0 a1 | l t a0 a1 a _ (X & IH & HX & HE) | l v t a0 a1 a Hin _ (X & IH & HX & HE)].
  - exists []; split; [rewrite flat_map_app, app_nil_r; reflexivity | split; [intros l t [] | intros e []]].
  - exists (ELoan TMut l t :: EBorrow TMut l t :: X); split; [simpl; perm_solve |]; split.
    + intros l' t' [E | [E | Hin]]; [discriminate | discriminate | exact (HX l' t' Hin)].
    + intros e [<- | [<- | Hin]]; [left; exists t; simpl; auto | left; exists t; simpl; auto |].
      destruct (HE _ Hin) as [(t' & Ee & H1 & H2) | (Ee & t' & H1)]; [left; exists t'; simpl; auto | right; split; [exact Ee | exists t'; simpl; auto]].
  - exists (EBorrow TShr l t :: X); split; [simpl; perm_solve |]; split.
    + intros l' t' [E | Hin']; [discriminate | exact (HX l' t' Hin')].
    + intros e [<- | Hin']; [right; split; [exists t; reflexivity | exists (ty_of v); apply in_flat_map; exists (VShrLoan l v); split; [exact Hin | left; reflexivity]] |].
      destruct (HE _ Hin') as [(t' & Ee & H1 & H2) | (Ee & H1)]; [left; exists t'; simpl; auto | right; auto].
Qed.

Lemma release_abstraction_eps a b hd tl an fr :
  flat_map val_eps b = flat_map val_eps a ->
  Permutation
    (state_eps {| frames := fr; anons := an; abs := hd ++ [a] ++ tl |})
    (state_eps {| frames := fr; anons := b ++ an; abs := hd ++ tl |}).
Proof. intro E; rewrite !state_eps_parts, !concat_app, !flat_map_app, E; simpl; rewrite ?app_nil_r, ?flat_map_app; perm_solve. Qed.

Lemma end_mutable_borrow_eps o o' :
  end_mut_bor o o' -> exists l t, Permutation (state_eps o) (ELoan TMut l t :: EBorrow TMut l t :: state_eps o').
Proof.
  intros (o1 & fp & owner & l & v & t & _ & _ & Hb & _ & Hu & Hg & Hty).
  pose proof (state_updates_eps_at _ _ _ _ _ Hu Hb).
  pose proof (give_back_eps _ _ _ _ _ Hg).
  assert (E : ty_of v = t) by exact Hty.
  exists l, t; simpl in *; rewrite E in *; perm_solve.
Qed.

Lemma env_reorg_eps o o' : env_reorg o o' ->
  exists X, Permutation (state_eps o' ++ X) (state_eps o) /\
    forall e, In e X -> exists k t, In (ELoan k (ep_label e) t) (state_eps o).
Proof.
  destruct 1.
  (* ReorgEndShrLoan *)
  - exists [ELoan TShr l (ty_of v)]; split; [pose proof (end_shared_loan_eps _ _ _ _ _ H0); perm_solve |].
    intros e [<- | []]; exists TShr, (ty_of v); exact (at_state_eps _ _ _ _ (give_back_applies _ _ _ _ _ H0) eq_refl).
  (* ReorgEndShrBor *)
  - pose proof (state_updates_eps_at _ _ _ _ _ H3 H1).
    exists [EBorrow TShr l t]; split; [simpl in *; perm_solve |].
    intros e [<- | []]; apply eps_shr_loan in H2 as [t' Ht']; exists TShr, t'; exact Ht'.
  (* ReorgEndMutBor *)
  - destruct (end_mutable_borrow_eps o o2) as (l' & t' & Hp); [exists o1, fp, owner, l, v, t; tauto |].
    exists [ELoan TMut l' t'; EBorrow TMut l' t']; split; [perm_solve |].
    intros e [<- | [<- | []]]; exists TMut, t'; apply (Permutation_in _ (Permutation_sym Hp)); left; reflexivity.
  (* ReorgEndAbstraction *)
  - exists []; split; [| intros e []].
    rewrite app_nil_r; apply Permutation_sym; exact (release_abstraction_eps _ _ _ _ _ _ (end_abstraction_eps _ _ H)).
Qed.

(** What a reorganisation drops from the endpoints: nothing, a shared loan
    with no borrow left, a shared borrow, or a mutable loan with its borrow. *)
Lemma reorg_eps_cases o o' : env_reorg o o' ->
  exists X, Permutation (state_eps o' ++ X) (state_eps o) /\
    (X = [] \/ (exists l t, X = [ELoan TShr l t] /\ forall t', ~ In (EBorrow TShr l t') (state_eps o)) \/
     (exists l t, X = [EBorrow TShr l t]) \/ exists l t, X = [ELoan TMut l t; EBorrow TMut l t]).
Proof.
  destruct 1.
  (* ReorgEndShrLoan *)
  - exists [ELoan TShr l (ty_of v)]; split; [pose proof (end_shared_loan_eps _ _ _ _ _ H0); perm_solve |].
    right; left; exists l, (ty_of v); split; [reflexivity | intros t' Hin; exact (H (state_shared_borrow_ep _ _ _ Hin))].
  (* ReorgEndShrBor *)
  - pose proof (state_updates_eps_at _ _ _ _ _ H3 H1).
    exists [EBorrow TShr l t]; split; [simpl in *; perm_solve | right; right; left; exists l, t; reflexivity].
  (* ReorgEndMutBor *)
  - destruct (end_mutable_borrow_eps o o2) as (l' & t' & Hp); [exists o1, fp, owner, l, v, t; tauto |].
    exists [ELoan TMut l' t'; EBorrow TMut l' t']; split; [perm_solve | right; right; right; exists l', t'; reflexivity].
  (* ReorgEndAbstraction *)
  - exists []; split; [| left; reflexivity].
    rewrite app_nil_r; apply Permutation_sym; exact (release_abstraction_eps _ _ _ _ _ _ (end_abstraction_eps _ _ H)).
Qed.

Lemma env_reorg_own o o' : env_reorg o o' -> own (state_eps o) -> own (state_eps o').
Proof. intros H Ho; destruct (env_reorg_eps _ _ H) as (X & Hp & _); exact (own_drop _ _ X Hp Ho). Qed.

Lemma replace_values_at_eps fps olds news o o' :
  replace_values_at fps olds news o o' ->
  Permutation (state_eps o' ++ flat_map val_eps olds) (state_eps o ++ flat_map val_eps news).
Proof.
  induction 1 as [o | fps vals vals' fp val val' o o' o'' _ IH Ha Hu]; [rewrite !app_nil_r; reflexivity |].
  pose proof (state_updates_eps_at _ _ _ _ _ Hu Ha); simpl; perm_solve.
Qed.

Lemma repeat_shr_eps l t n : flat_map val_eps (repeat (VShrBor l t) n) = repeat (EBorrow TShr l t) n.
Proof. induction n as [| n IH]; simpl; [reflexivity | rewrite IH; reflexivity]. Qed.

Lemma relabel_state_eps l0 l1 o : state_eps (relabel_state l0 l1 o) = map (ren_ep l0 l1) (state_eps o).
Proof.
  unfold state_eps; rewrite state_vals_relabel.
  induction (state_vals o) as [| w ws IH]; simpl; [reflexivity | rewrite relabel_eps, IH, map_app; reflexivity].
Qed.

Lemma contains_loan_eps l v o : state_contains (VShrLoan l v) o -> In (ELoan TShr l (ty_of v)) (state_eps o).
Proof. intros [fp Hf]; exact (at_state_eps _ _ _ _ Hf eq_refl). Qed.

Lemma le1_own o o' : le1 o o' -> own (state_eps o) -> own (state_eps o').
Proof.
  intros H Ho; destruct H as
    [fr v an ab a Hto | fp v ov os Hfp Hu Hnl Hnb Hni Hty | fp ov ob v o' Hfp Hu Hnol Hpos Hty ->
    | fr an ab | fr an tl a0 a1 a Hm | l0 l1 fp v ob0 ob1 Hnc Hfp Hu | o l v o' Hc ->
    | o o' fp l v Hpos Hg Hnc | n l0 l1 v o o' Hnc Hnb Hnm Hnbr Hc [fps Hr]
    | fr an ab1 ab2 Hp | fr an a a' tl Hp | fr an1 an2 ab Hp | t o
    | fr an tl a l t Hcov | l0 l1 o Hpre Hnc].
  (* LeToAbs *)
  - refine (own_perm _ _ _ Ho); pose proof (to_abs_eps _ _ Hto).
    rewrite !state_eps_parts, concat_app, flat_map_app; simpl; perm_solve.
  (* LeToSymbolic *)
  - exact (own_write _ _ _ _ Hu eq_refl Ho).
  (* LeMoveValue *)
  - refine (own_perm _ _ _ Ho); pose proof (push_anon_eps v ob); pose proof (state_updates_eps_at _ _ _ _ _ Hu Hfp);
    simpl in *; perm_solve.
  (* LeEmptyAbs *)
  - exact Ho.
  (* LeMergeAbs *)
  - destruct (merge_abs_eps _ _ _ Hm) as (X & HX & _).
    refine (own_drop _ _ X _ Ho); rewrite !state_eps_parts; simpl; rewrite !flat_map_app; perm_solve.
  (* LeReborrowMutBorrow *)
  - refine (own_perm _ _ _ (own_pair TMut l1 (ty_of v) _ Ho (state_eps_fresh _ _ Hnc))).
    pose proof (push_anon_eps (VMutBor l0 (VMutLoan l1 (ty_of v))) ob1).
    pose proof (state_updates_eps_at _ _ _ _ _ Hu Hfp); simpl in *; perm_solve.
  (* LeFreshSharedBorrow *)
  - refine (own_perm _ _ _ (own_shr_bor _ (ty_of v) _ _ Ho (contains_loan_eps _ _ _ Hc)));
    pose proof (push_anon_eps (VShrBor l (ty_of v)) o); simpl in *; perm_solve.
  (* LeEndSharedLoan *)
  - refine (own_drop _ _ [ELoan TShr l (ty_of v)] _ Ho); pose proof (end_shared_loan_eps _ _ _ _ _ Hg); perm_solve.
  (* LeReborrowSharedBorrow *)
  - pose proof (replace_values_at_eps _ _ _ _ _ Hr) as Hp; rewrite !repeat_shr_eps in Hp.
    pose proof (contains_loan_eps _ _ _ Hc) as Hl0.
    assert (Hl1 : own (ELoan TShr l1 (ty_of v) :: state_eps o))
      by exact (own_cons_fresh (ELoan TShr l1 (ty_of v)) _ Ho (state_eps_fresh _ _ Hnc)).
    pose proof (own_add_repeat l1 (ty_of v) _ n _ Hl1 (or_introl eq_refl)) as Hn.
    pose proof (own_shr_bor l0 (ty_of v) _ _ Hn ltac:(apply in_or_app; right; right; exact Hl0)) as Hn0.
    refine (own_drop _ _ (repeat (EBorrow TShr l0 (ty_of v)) n) _ Hn0).
    pose proof (push_abs_eps [VShrBor l0 (ty_of v); VShrLoan l1 (strip_outer_loans v)] o').
    simpl in *; rewrite strip_outer_loans_eps, ty_of_strip_outer_loans in * by assumption; perm_solve.
  (* LePermAbs *)
  - refine (own_perm _ _ _ Ho); rewrite !state_eps_parts; apply Permutation_app_head, Permutation_app_head.
    apply Permutation_flat_map; change (Permutation (flat_map (fun a => a) ab1) (flat_map (fun a => a) ab2)).
    apply Permutation_flat_map, Hp.
  (* LePermInAbs *)
  - refine (own_perm _ _ _ Ho); rewrite !state_eps_parts; apply Permutation_app_head, Permutation_app_head; simpl;
    rewrite !flat_map_app; apply Permutation_app_tail, Permutation_flat_map, Hp.
  (* LePermAnons *)
  - refine (own_perm _ _ _ Ho); rewrite !state_eps_parts; apply Permutation_app_head, Permutation_app_tail;
    apply Permutation_flat_map, Hp.
  (* LeAnonValue *)
  - refine (own_perm _ _ _ Ho); pose proof (push_anon_eps (bot_of t) o); rewrite bot_of_eps in *; perm_solve.
  (* LeAbsDropCoveredBorrow *)
  - refine (own_drop _ _ [EBorrow TShr l t] _ Ho); rewrite !state_eps_parts; simpl; rewrite !flat_map_app; simpl; perm_solve.
  (* LeRename *)
  - rewrite relabel_state_eps; exact (own_relabel _ _ _ Ho).
Qed.

Lemma le_sharp_own o o' : le_sharp o o' -> own (state_eps o) -> own (state_eps o').
Proof. induction 1; eauto using le1_own. Qed.

(** * Statements *)

Lemma op_evals_eps o op v o' : op_evals o op v o' -> Permutation (state_eps o' ++ val_eps v) (state_eps o).
Proof.
  induction 1 as [o o' p v (pi & [_ Hfp] & Hu) _ _ | o0 o1 o2 op0 op1 v0 v1 _ IH0 _ IH1
                 | o o' op v t _ IH | o o' op v t _ IH | o]; simpl.
  - pose proof (state_updates_eps_at _ _ _ _ _ Hu Hfp); rewrite bot_of_eps in *; perm_solve.
  - perm_solve.
  - exact IH.
  - exact IH.
  - rewrite app_nil_r; reflexivity.
Qed.

Lemma rv_evals_own o r v o' : rv_evals o r v o' -> own (state_eps o) -> own (state_eps o' ++ val_eps v).
Proof.
  destruct 1 as [o op v o' H | o o' p v l (pi & [_ Hfp] & Hu) _ _ Hf | o o' p pi v l [_ Hfp] _ _ Hs]; intro Ho.
  - exact (own_perm _ _ (Permutation_sym (op_evals_eps _ _ _ _ H)) Ho).
  - refine (own_perm _ _ _ (own_pair TMut l (ty_of v) _ Ho (state_eps_fresh _ _ Hf))).
    pose proof (state_updates_eps_at _ _ _ _ _ Hu Hfp); simpl in *; perm_solve.
  - destruct Hs as [pi l0 v0 o | pi v l o o' _ _ Hf Hu | pi v l o r i dp2 lk vk _ _ Hf _ Hk].
    + refine (own_perm _ _ _ (own_shr_bor l0 (ty_of v0) _ _ Ho (fp_eps _ _ _ _ Hfp (or_introl eq_refl)))); simpl; perm_solve.
    + refine (own_perm _ _ _ (own_pair TShr l (ty_of v) _ Ho (state_eps_fresh _ _ Hf))).
      pose proof (state_updates_eps_at _ _ _ _ _ Hu Hfp); simpl in *; perm_solve.
    + pose proof (own_shr_bor lk (ty_of vk) _ _ (own_pair TShr l (ty_of v) _ Ho (state_eps_fresh _ _ Hf))
                    ltac:(right; right; exact (fp_eps _ _ _ _ Hk (or_introl eq_refl)))) as Hn.
      refine (own_perm _ _ _ Hn); pose proof (push_abs_eps [VShrBor lk (ty_of vk); VShrLoan l (sym_of (ty_of v))] o).
      simpl in *; rewrite sym_of_eps, ty_of_sym_of in *; perm_solve.
Qed.

Lemma assign_val_eps o p v o' : assign_val_evals o p v o' -> Permutation (state_eps o') (state_eps o ++ val_eps v).
Proof.
  destruct 1 as [o v p vp o' o'' (pi & [_ Hfp] & Hu) _ ->].
  pose proof (push_anon_eps vp o'); pose proof (state_updates_eps_at _ _ _ _ _ Hu Hfp); perm_solve.
Qed.

Lemma assign_val_own o p v o' : assign_val_evals o p v o' -> own (state_eps o ++ val_eps v) -> own (state_eps o').
Proof. intros H Ho; exact (own_perm _ _ (Permutation_sym (assign_val_eps _ _ _ _ H)) Ho). Qed.

Lemma assign_own o p r o' : assign_evals o p r o' -> own (state_eps o) -> own (state_eps o').
Proof. destruct 1 as [o r v o1 p o' Hr Ha]; intro Ho; exact (assign_val_own _ _ _ _ Ha (rv_evals_own _ _ _ _ Hr Ho)). Qed.

Lemma exit_eps p o o' :
  exit_fn p (Finished RRet o) (Finished RUnit o') -> Permutation (state_eps o') (state_eps o).
Proof.
  inversion 1 as [| | p' v o_end o1 o2 Hpop Ha]; subst.
  destruct Hpop as [o0 fr v' vi vl Hfr _ _ _ _].
  pose proof (assign_val_eps _ _ _ _ Ha).
  destruct o0 as [fr0 an0 ab0]; simpl in Hfr; subst fr0.
  rewrite !state_eps_parts in *; simpl in *; perm_solve.
Qed.

Lemma exit_own p o o' :
  exit_fn p (Finished RRet o) (Finished RUnit o') -> own (state_eps o) -> own (state_eps o').
Proof. intros H Ho; exact (own_perm _ _ (Permutation_sym (exit_eps _ _ _ H)) Ho). Qed.

Lemma call_entry_eps o o1 op v tloc tret :
  op_evals o op v o1 ->
  Permutation (state_eps {| frames := {| locv := bot_of tloc; inv := v; retv := bot_of tret |} :: frames o1;
                            anons := anons o1; abs := abs o1 |}) (state_eps o).
Proof.
  intro Hop; pose proof (op_evals_eps _ _ _ _ Hop).
  destruct o1 as [fr an ab]; rewrite !state_eps_parts in *; simpl in *; rewrite !bot_of_eps; simpl; perm_solve.
Qed.

Lemma call_entry_own o o1 op v tloc tret :
  op_evals o op v o1 -> own (state_eps o) ->
  own (state_eps {| frames := {| locv := bot_of tloc; inv := v; retv := bot_of tret |} :: frames o1;
                    anons := anons o1; abs := abs o1 |}).
Proof. intros Hop Ho; exact (own_perm _ _ (Permutation_sym (call_entry_eps _ _ _ _ tloc tret Hop)) Ho). Qed.

Lemma match_write_own o o' pi' w t0 t1 :
  (w = VLeft (sym_of t0) t1 \/ w = VRight t0 (sym_of t1)) ->
  state_updates pi' o w o' -> own (state_eps o) -> own (state_eps o').
Proof. intros Hw Hu; apply (own_write _ _ _ _ Hu); destruct Hw as [-> | ->]; apply sym_of_eps. Qed.


