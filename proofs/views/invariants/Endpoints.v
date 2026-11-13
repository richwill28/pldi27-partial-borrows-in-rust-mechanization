(*! The three label invariants of views LLBC+ ([unique_loans],
    [kinds_dont_mix], [unique_mut_borrows]) restated over the loans and live
    entries of a state ([state_eps]), as vanilla's [own]
    (proofs/vanilla/invariants/Endpoints.v), and kept by every step. *)

From Stdlib Require Import List Permutation Lia PeanoNat Relations.Relation_Operators.
Require Import Mechanization.semantics.views.combined.PlusSemantics.
Require Import Mechanization.proofs.views.spec.StateWF.
Require Import Mechanization.proofs.views.combined.PlusSemantics.
Require Import Mechanization.proofs.views.common.operations.ViewsOperations.
Require Import Mechanization.proofs.views.symbolic.operations.ValueOperations.
Require Import Mechanization.proofs.views.invariants.RefsFit.
Require Import Mechanization.proofs.views.invariants.LabelsTyped.
Require Import Mechanization.proofs.views.invariants.StateLabels.
Require Import Mechanization.semantics.common.data.Base Mechanization.proofs.common.lib Mechanization.proofs.common.operations.CommonOperations.
Require Import Mechanization.proofs.views.combined.FreshLabel.
Import ListNotations.

(** * Endpoint lists *)

Inductive endpoint : Type :=
  | ELoan : tyref_mode -> loc -> endpoint
  | EEntry : tyref_mode -> loc -> endpoint.

Definition ep_label (e : endpoint) : loc := match e with ELoan _ l | EEntry _ l => l end.

Definition ep_kind (e : endpoint) : tyref_mode := match e with ELoan k _ | EEntry k _ => k end.

Definition loan_labs (es : list endpoint) : list loc :=
  flat_map (fun e => match e with ELoan _ l => [l] | _ => [] end) es.

Definition mut_labs (es : list endpoint) : list loc :=
  flat_map (fun e => match e with EEntry TMut l => [l] | _ => [] end) es.

Record own (es : list endpoint) : Prop := {
  own_loans : NoDup (loan_labs es);
  own_kinds : forall e e', In e es -> In e' es -> ep_label e = ep_label e' -> ep_kind e = ep_kind e';
  own_muts : NoDup (mut_labs es);
}.

Lemma ep_eq_dec (e e' : endpoint) : {e = e'} + {e <> e'}.
Proof. decide equality; first [apply Nat.eq_dec | decide equality]. Defined.

Definition cnt (x : endpoint) (es : list endpoint) : nat := count_occ ep_eq_dec es x.

Lemma cnt_app x a b : cnt x (a ++ b) = cnt x a + cnt x b.
Proof. apply count_occ_app. Qed.

Lemma cnt_cons x a l : cnt x (a :: l) = cnt x [a] + cnt x l.
Proof. unfold cnt; simpl; destruct (ep_eq_dec a x); reflexivity. Qed.

Lemma cnt_nil x : cnt x [] = 0.
Proof. reflexivity. Qed.

Lemma perm_cnt a b : Permutation a b <-> forall x, cnt x a = cnt x b.
Proof. apply Permutation_count_occ. Qed.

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

Lemma loan_labs_in es l : In l (loan_labs es) -> exists e, In e es /\ ep_label e = l /\ exists k, e = ELoan k l.
Proof.
  intro H; apply in_flat_map in H as [e [He Hl]].
  destruct e as [k m | k m]; simpl in Hl; [destruct Hl as [<- | []] | contradiction].
  exists (ELoan k m); repeat split; [exact He | exists k; reflexivity].
Qed.

Lemma mut_labs_in es l : In l (mut_labs es) -> In (EEntry TMut l) es.
Proof.
  intro H; apply in_flat_map in H as [e [He Hl]].
  destruct e as [k m | [|] m]; simpl in Hl; try contradiction; destruct Hl as [<- | []]; exact He.
Qed.

Lemma own_perm es es' : Permutation es es' -> own es -> own es'.
Proof.
  intros Hp [Hl Hk Hm]; constructor.
  - exact (Permutation_NoDup (Permutation_flat_map _ Hp) Hl).
  - intros e e' He He'; apply Hk; apply (Permutation_in _ (Permutation_sym Hp)); assumption.
  - exact (Permutation_NoDup (Permutation_flat_map _ Hp) Hm).
Qed.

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
    apply NoDup_app; [destruct e as [? ? | [|] ?]; repeat constructor; simpl; tauto | exact Hl |].
    intros l H1 H2; exact (Hnl _ H1 H2).
  - intros a b [<- | Ha] [<- | Hb] E; [reflexivity | | |].
    + symmetry; apply Hx; [exact Hb | symmetry; exact E].
    + apply Hx; [exact Ha | exact E].
    + exact (Hk _ _ Ha Hb E).
  - replace (mut_labs (e :: es)) with (mut_labs [e] ++ mut_labs es)
      by (unfold mut_labs; simpl; rewrite app_nil_r; reflexivity).
    apply NoDup_app; [destruct e as [? ? | [|] ?]; repeat constructor; simpl; tauto | exact Hm |].
    intros l H1 H2; exact (Hnm _ H1 H2).
Qed.

Definition fresh_in (l : loc) (es : list endpoint) : Prop := forall e, In e es -> ep_label e <> l.

Lemma fresh_loan l es : fresh_in l es -> ~ In l (loan_labs es).
Proof. intros Hf H; destruct (loan_labs_in _ _ H) as (e & He & E & _); exact (Hf _ He E). Qed.

Lemma fresh_mut l es : fresh_in l es -> ~ In l (mut_labs es).
Proof. intros Hf H; exact (Hf _ (mut_labs_in _ _ H) eq_refl). Qed.

Lemma own_cons_fresh e es : own es -> fresh_in (ep_label e) es -> own (e :: es).
Proof.
  intros Ho Hf; apply (own_cons _ _ Ho).
  - intros e' He' E; exfalso; exact (Hf _ He' E).
  - intros l Hl; destruct e; simpl in Hl; try (destruct t); simpl in Hl; try contradiction;
      destruct Hl as [<- | []]; exact (fresh_loan _ _ Hf).
  - intros l Hl; destruct e as [? ? | [|] ?]; simpl in Hl; try contradiction;
      destruct Hl as [<- | []]; exact (fresh_mut _ _ Hf).
Qed.

(** What a borrow adds: a fresh label with its loan and entry, or a shared
    entry of a present shared loan; a shared borrow inside an abstraction
    ([ShrBorrowAbs]) adds both. *)
Inductive ok_add (es : list endpoint) : list endpoint -> Prop :=
  | AddMut : forall l, fresh_in l es -> ok_add es [ELoan TMut l; EEntry TMut l]
  | AddShr : forall l, fresh_in l es -> ok_add es [ELoan TShr l; EEntry TShr l]
  | AddShrEntry : forall l, In (ELoan TShr l) es -> ok_add es [EEntry TShr l]
  | AddShrAbs : forall l lk, fresh_in l es -> In (ELoan TShr lk) es ->
      ok_add es [ELoan TShr l; EEntry TShr l; EEntry TShr lk].

Lemma own_shr_entry l es : own es -> In (ELoan TShr l) es -> own (EEntry TShr l :: es).
Proof.
  intros Ho Hin; apply (own_cons _ _ Ho); simpl; [| tauto | tauto].
  intros e' He' E; rewrite (own_kinds _ Ho _ _ He' Hin E); reflexivity.
Qed.

Lemma own_pair k l es : own es -> fresh_in l es -> own (ELoan k l :: EEntry k l :: es).
Proof.
  intros Ho Hf; assert (H1 : own (EEntry k l :: es)) by exact (own_cons_fresh (EEntry k l) _ Ho Hf).
  apply (own_cons _ _ H1).
  - intros e' [<- | He'] E; [reflexivity | exfalso; exact (Hf _ He' E)].
  - simpl; intros l' [<- | []]; destruct k; exact (fresh_loan _ _ Hf).
  - destruct k; simpl; tauto.
Qed.

Lemma own_add es X : own es -> ok_add es X -> own (es ++ X).
Proof.
  intros Ho Ha; apply (own_perm (X ++ es)); [apply Permutation_app_comm |].
  destruct Ha as [l Hf | l Hf | l Hin | l lk Hf Hin]; [exact (own_pair _ _ _ Ho Hf) | exact (own_pair _ _ _ Ho Hf) | |].
  - exact (own_shr_entry _ _ Ho Hin).
  - apply (own_perm (EEntry TShr lk :: ELoan TShr l :: EEntry TShr l :: es)); [perm_solve |].
    apply own_shr_entry; [exact (own_pair _ _ _ Ho Hf) | right; right; exact Hin].
Qed.

Lemma own_add_repeat l n es : own es -> In (ELoan TShr l) es -> own (repeat (EEntry TShr l) n ++ es).
Proof.
  intros Ho Hin; induction n as [| n IH]; [exact Ho |].
  apply (own_shr_entry _ _ IH); apply in_or_app; right; exact Hin.
Qed.

Definition ren_ep (l0 l1 : loc) (e : endpoint) : endpoint :=
  match e with
  | ELoan k l => ELoan k (ren l0 l1 l)
  | EEntry k l => EEntry k (ren l0 l1 l)
  end.

Lemma loan_labs_ren l0 l1 es : loan_labs (map (ren_ep l0 l1) es) = map (ren l0 l1) (loan_labs es).
Proof. unfold loan_labs; induction es as [| [k l | k l] es IH]; simpl; rewrite ?IH; reflexivity. Qed.

Lemma mut_labs_ren l0 l1 es : mut_labs (map (ren_ep l0 l1) es) = map (ren l0 l1) (mut_labs es).
Proof. unfold mut_labs; induction es as [| [k l | [|] l] es IH]; simpl; rewrite ?IH; reflexivity. Qed.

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

Definition entry_eps (f : val -> list endpoint) (b : borrow_entry) : list endpoint :=
  match b with
  | BMut l v => EEntry TMut l :: f v
  | BShared l _ => [EEntry TShr l]
  | BDead _ => []
  end.

Fixpoint val_eps (v : val) : list endpoint :=
  match v with
  | VPair a b => val_eps a ++ val_eps b
  | VLeft a _ | VRight _ a => val_eps a
  | VMutLoan l _ => [ELoan TMut l]
  | VShrLoan l a => ELoan TShr l :: val_eps a
  | VBorrow _ (SingleBorrow _ b) => entry_eps val_eps b
  | VBorrow _ (DoubleBorrow b0 b1) => entry_eps val_eps b0 ++ entry_eps val_eps b1
  | _ => []
  end.

Definition content_eps (bc : borrow_content) : list endpoint :=
  match bc with
  | SingleBorrow _ b => entry_eps val_eps b
  | DoubleBorrow b0 b1 => entry_eps val_eps b0 ++ entry_eps val_eps b1
  end.

Lemma val_eps_borrow t bc : val_eps (VBorrow t bc) = content_eps bc.
Proof. destruct bc; reflexivity. Qed.

Lemma vp_eps q bc b : vp_applies q bc b -> exists rest, Permutation (content_eps bc) (entry_eps val_eps b ++ rest).
Proof.
  destruct 1; simpl; [exists []; rewrite app_nil_r; reflexivity | exists (entry_eps val_eps b1); reflexivity |].
  exists (entry_eps val_eps b0); apply Permutation_app_comm.
Qed.

Lemma borrow_updates_eps q bc b b' bc' :
  vp_applies q bc b -> borrow_updates q bc b' bc' ->
  Permutation (content_eps bc' ++ entry_eps val_eps b) (content_eps bc ++ entry_eps val_eps b').
Proof. intros He Hu; destruct Hu; inversion He; subst; simpl; perm_solve. Qed.

Lemma dp_eps dp v x : dp_applies dp v x -> exists rest, Permutation (val_eps v) (val_eps x ++ rest).
Proof.
  induction 1 as [v | v0 v1 v dp _ [r IH] | v0 v1 v dp _ [r IH] | v0 v t dp _ [r IH] | v0 v t dp _ [r IH]
                 | v0 v l dp _ [r IH] | t bc q l v0 v dp He _ [r IH]].
  - exists []; rewrite app_nil_r; reflexivity.
  - exists (r ++ val_eps v1); simpl; perm_solve.
  - exists (r ++ val_eps v0); simpl; perm_solve.
  - exists r; exact IH.
  - exists r; exact IH.
  - exists (ELoan TShr l :: r); simpl; perm_solve.
  - destruct (vp_eps _ _ _ He) as [r' Hr]; exists (EEntry TMut l :: r ++ r'); rewrite val_eps_borrow; simpl in Hr; perm_solve.
Qed.

Lemma eps_of_dp dp v x e : dp_applies dp v x -> In e (val_eps x) -> In e (val_eps v).
Proof.
  intros Hd Hx; destruct (dp_eps _ _ _ Hd) as [r Hr].
  apply (Permutation_in _ (Permutation_sym Hr)); apply in_or_app; left; exact Hx.
Qed.

Lemma val_updates_eps dp v w v' :
  val_updates dp v w v' -> forall x, dp_applies dp v x ->
  Permutation (val_eps v' ++ val_eps x) (val_eps v ++ val_eps w).
Proof.
  induction 1 as [v w _ | v w v' t pi _ IH | v w v' t pi _ IH | v0 v1 w v0' pi _ IH | v0 v1 w v1' pi _ IH
                 | v w v' l pi _ IH | t bc bc_new q pi l v_old w v_new He _ IH Hb]; intros x Hd;
    inversion Hd; subst.
  - perm_solve.
  - exact (IH _ ltac:(eassumption)).
  - exact (IH _ ltac:(eassumption)).
  - pose proof (IH _ ltac:(eassumption)); simpl; perm_solve.
  - pose proof (IH _ ltac:(eassumption)); simpl; perm_solve.
  - pose proof (IH _ ltac:(eassumption)); simpl; perm_solve.
  - match goal with H : vp_applies q bc _ |- _ => pose proof (vp_applies_det _ _ _ _ He H) as E end.
    injection E as <- <-.
    pose proof (IH _ ltac:(eassumption)); pose proof (borrow_updates_eps _ _ _ _ _ He Hb).
    rewrite !val_eps_borrow; simpl in *; perm_solve.
Qed.

(** Where an endpoint sits: the subvalue it is the root of. *)
Definition ep_at (e : endpoint) (sv : val) : Prop :=
  match e with
  | ELoan TMut l => exists t, sv = VMutLoan l t
  | ELoan TShr l => is_shr_loan l sv
  | EEntry TMut l => has_mut_entry l sv
  | EEntry TShr l => has_shr_entry l sv
  end.

Lemma ep_at_here e v : ep_at e v -> In e (val_eps v).
Proof.
  destruct e as [[|] l | [|] l]; simpl.
  - intros [t ->]; left; reflexivity.
  - destruct 1; left; reflexivity.
  - destruct 1 as [l t bc q v He]; rewrite val_eps_borrow; destruct (vp_eps _ _ _ He) as [r Hr].
    apply (Permutation_in _ (Permutation_sym Hr)); left; reflexivity.
  - destruct 1 as [l t bc q u He]; rewrite val_eps_borrow; destruct (vp_eps _ _ _ He) as [r Hr].
    apply (Permutation_in _ (Permutation_sym Hr)); left; reflexivity.
Qed.

Lemma ep_at_loc e sv : ep_at e sv -> is_borrow_loan (ep_label e) sv.
Proof.
  destruct e as [[|] l | [|] l]; simpl.
  - intros [t ->]; apply IsMutLoan.
  - destruct 1; apply IsShrLoan.
  - intro H; apply IsMutEntry; exact H.
  - intro H; apply IsShrEntry; exact H.
Qed.

Lemma eps_at e : forall v, In e (val_eps v) -> exists dp sv, dp_applies dp v sv /\ ep_at e sv.
Proof.
  assert (Hroot : forall t bc q b, vp_applies q bc b -> In e (entry_eps (fun _ => []) b) ->
            exists dp sv, dp_applies dp (VBorrow t bc) sv /\ ep_at e sv).
  { intros t bc q b He Hin; exists [], (VBorrow t bc); split; [constructor |].
    destruct b as [l a | l u | k]; simpl in Hin; [destruct Hin as [<- | []] | destruct Hin as [<- | []] | contradiction];
      [exact (HasMutEntry _ _ _ _ _ He) | exact (HasShrEntry _ _ _ _ _ He)]. }
  assert (Hsub : forall t bc q l a, vp_applies q bc (BMut l a) ->
            (exists dp sv, dp_applies dp a sv /\ ep_at e sv) ->
            exists dp sv, dp_applies dp (VBorrow t bc) sv /\ ep_at e sv).
  { intros t bc q l a He (dp & sv & Hd & Ha); exists (PiUnbor q :: dp), sv; split; [econstructor; eassumption | exact Ha]. }
  fix IH 1; intros v Hin; destruct v as [| a b | a t | t a | t | l t | l a | t bc | t | t]; simpl in Hin; try contradiction.
  - apply in_app_or in Hin as [Hin | Hin]; destruct (IH _ Hin) as (dp & sv & Hd & Ha).
    + exists (PiProj 0 :: dp), sv; split; [constructor; exact Hd | exact Ha].
    + exists (PiProj 1 :: dp), sv; split; [constructor; exact Hd | exact Ha].
  - destruct (IH _ Hin) as (dp & sv & Hd & Ha); exists (PiProj 0 :: dp), sv; split; [constructor; exact Hd | exact Ha].
  - destruct (IH _ Hin) as (dp & sv & Hd & Ha); exists (PiProj 1 :: dp), sv; split; [constructor; exact Hd | exact Ha].
  - destruct Hin as [E | []]; rewrite <- E; exists [], (VMutLoan l t); split; [constructor | exists t; reflexivity].
  - destruct Hin as [E | Hin]; [rewrite <- E; exists [], (VShrLoan l a); split; [constructor | constructor] |].
    destruct (IH _ Hin) as (dp & sv & Hd & Ha); exists (PiUnloan :: dp), sv; split; [constructor; exact Hd | exact Ha].
  - destruct bc as [q b | b0 b1].
    + destruct b as [l a | l u | k]; simpl in Hin; [destruct Hin as [E | Hin] | |].
      * exact (Hroot t _ q (BMut l a) (EntrySingle _ _) (or_introl E)).
      * exact (Hsub t _ q l a (EntrySingle _ _) (IH _ Hin)).
      * exact (Hroot t _ q (BShared l u) (EntrySingle _ _) Hin).
      * contradiction.
    + apply in_app_or in Hin as [Hin | Hin].
      * destruct b0 as [l a | l u | k]; simpl in Hin; [destruct Hin as [E | Hin] | |].
        -- exact (Hroot t _ VP0 (BMut l a) (EntryDouble0 _ _) (or_introl E)).
        -- exact (Hsub t _ VP0 l a (EntryDouble0 _ _) (IH _ Hin)).
        -- exact (Hroot t _ VP0 (BShared l u) (EntryDouble0 _ _) Hin).
        -- contradiction.
      * destruct b1 as [l a | l u | k]; simpl in Hin; [destruct Hin as [E | Hin] | |].
        -- exact (Hroot t _ VP1 (BMut l a) (EntryDouble1 _ _) (or_introl E)).
        -- exact (Hsub t _ VP1 l a (EntryDouble1 _ _) (IH _ Hin)).
        -- exact (Hroot t _ VP1 (BShared l u) (EntryDouble1 _ _) Hin).
        -- contradiction.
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
  no_mut_loans v -> no_borrows v -> no_bottoms v -> val_eps (strip_outer_loans v) = [].
Proof.
  intros; apply no_locs_eps, strip_outer_loans_no_locs; assumption.
Qed.

Lemma all_dead_eps t bc : all_dead bc = true -> val_eps (VBorrow t bc) = [].
Proof.
  destruct bc as [q [| |] | [| |] [| |]]; simpl; try discriminate; reflexivity.
Qed.

Lemma relabel_eps l0 l1 v : val_eps (relabel_val l0 l1 v) = map (ren_ep l0 l1) (val_eps v).
Proof.
  revert v; fix IH 1; intro v; destruct v as [| a b | a t | t a | t | l t | l a | t bc | t | t]; simpl;
    rewrite ?map_app, ?IH; try reflexivity.
  destruct bc as [q [l a | l u | k] | [l0' a0 | l0' u0 | k0] [l1' a1 | l1' u1 | k1]]; simpl;
    rewrite ?map_app, ?IH; reflexivity.
Qed.

Lemma loan_labels_eps v : val_loan_labels v = loan_labs (val_eps v).
Proof.
  revert v; fix IH 1; intro v; destruct v as [| a b | a t | t a | t | l t | l a | t bc | t | t]; simpl;
    unfold loan_labs in *; rewrite ?flat_map_app, <- ?IH; try reflexivity.
  destruct bc as [q [l a | l u | k] | [l0' a0 | l0' u0 | k0] [l1' a1 | l1' u1 | k1]]; simpl;
    rewrite ?flat_map_app; simpl; rewrite <- ?IH; reflexivity.
Qed.

Lemma mut_labels_eps v : val_mut_entry_labels v = mut_labs (val_eps v).
Proof.
  revert v; fix IH 1; intro v; destruct v as [| a b | a t | t a | t | l t | l a | t bc | t | t]; simpl;
    unfold mut_labs in *; rewrite ?flat_map_app, <- ?IH; try reflexivity.
  destruct bc as [q [l a | l u | k] | [l0' a0 | l0' u0 | k0] [l1' a1 | l1' u1 | k1]]; simpl;
    rewrite ?flat_map_app; simpl; rewrite <- ?IH; reflexivity.
Qed.

(** * The endpoints of a state *)

Definition state_eps (o : state) : list endpoint := flat_map val_eps (state_vals o).

Lemma state_eps_at e o : In e (state_eps o) -> exists fp sv, fp_applies fp o sv /\ ep_at e sv.
Proof.
  intro H; apply in_flat_map in H as [w [Hw He]].
  destruct (state_vals_va _ _ Hw) as [va Hva]; destruct (eps_at _ _ He) as (dp & sv & Hd & Ha).
  exists (va, dp), sv; split; [exists w; split; assumption | exact Ha].
Qed.

Lemma fp_eps fp o x e : fp_applies fp o x -> In e (val_eps x) -> In e (state_eps o).
Proof.
  intros [w [Hg Hd]] Hx; apply in_flat_map; exists w; split; [exact (state_get_va_in _ _ _ Hg) |].
  exact (eps_of_dp _ _ _ _ Hd Hx).
Qed.

Lemma at_state_eps fp o sv e : fp_applies fp o sv -> ep_at e sv -> In e (state_eps o).
Proof. intros Hf Ha; exact (fp_eps _ _ _ _ Hf (ep_at_here _ _ Ha)). Qed.

Lemma state_eps_fresh l o : ~ state_contains_loc l o -> fresh_in l (state_eps o).
Proof.
  intros Hn e He E; destruct (state_eps_at _ _ He) as (fp & sv & Hf & Ha).
  apply Hn; rewrite <- E; exact (SCL _ _ _ _ Hf (ep_at_loc _ _ Ha)).
Qed.

Lemma loan_labels_state o : flat_map val_loan_labels (state_vals o) = loan_labs (state_eps o).
Proof.
  unfold state_eps; induction (state_vals o) as [| w ws IH]; [reflexivity |].
  simpl; unfold loan_labs in *; rewrite flat_map_app, <- IH, loan_labels_eps; reflexivity.
Qed.

Lemma mut_labels_state o : flat_map val_mut_entry_labels (state_vals o) = mut_labs (state_eps o).
Proof.
  unfold state_eps; induction (state_vals o) as [| w ws IH]; [reflexivity |].
  simpl; unfold mut_labs in *; rewrite flat_map_app, <- IH, mut_labels_eps; reflexivity.
Qed.

Lemma kind_contains e o : In e (state_eps o) ->
  (ep_kind e = TShr -> state_contains_shr_loan (ep_label e) o \/ state_contains_shr_bor (ep_label e) o) /\
  (ep_kind e = TMut -> state_contains_mut_loan (ep_label e) o \/ state_contains_mut_bor (ep_label e) o).
Proof.
  intro He; destruct (state_eps_at _ _ He) as (fp & sv & Hf & Ha).
  destruct e as [[|] l | [|] l]; simpl in Ha |- *; split; intro K; try discriminate.
  - destruct Ha as [t ->]; left; exact (SCML _ _ _ _ Hf).
  - left; exact (SCSL _ _ _ _ Hf Ha).
  - right; exact (SCMB _ _ _ _ Hf Ha).
  - right; exact (SCSB _ _ _ _ Hf Ha).
Qed.

Lemma eps_shr_bor l o : state_contains_shr_bor l o <-> In (EEntry TShr l) (state_eps o).
Proof.
  split.
  - inversion 1 as [? ? fp v Hf Hs]; subst; exact (at_state_eps _ _ _ (EEntry TShr l) Hf Hs).
  - intro H; destruct (state_eps_at _ _ H) as (fp & sv & Hf & Ha); exact (SCSB _ _ _ _ Hf Ha).
Qed.

Lemma eps_mut_bor l o : state_contains_mut_bor l o <-> In (EEntry TMut l) (state_eps o).
Proof.
  split.
  - inversion 1 as [? ? fp v Hf Hs]; subst; exact (at_state_eps _ _ _ (EEntry TMut l) Hf Hs).
  - intro H; destruct (state_eps_at _ _ H) as (fp & sv & Hf & Ha); exact (SCMB _ _ _ _ Hf Ha).
Qed.

Lemma eps_mut_loan l o : state_contains_mut_loan l o <-> In (ELoan TMut l) (state_eps o).
Proof.
  split.
  - inversion 1 as [? ? fp t Hf]; subst; exact (at_state_eps _ _ _ (ELoan TMut l) Hf (ex_intro _ t eq_refl)).
  - intro H; destruct (state_eps_at _ _ H) as (fp & sv & Hf & [t ->]); exact (SCML _ _ _ _ Hf).
Qed.

Lemma eps_shr_loan l o : state_contains_shr_loan l o <-> In (ELoan TShr l) (state_eps o).
Proof.
  split.
  - inversion 1 as [? ? fp v Hf Hs]; subst; exact (at_state_eps _ _ _ (ELoan TShr l) Hf Hs).
  - intro H; destruct (state_eps_at _ _ H) as (fp & sv & Hf & Ha); exact (SCSL _ _ _ _ Hf Ha).
Qed.

Lemma scl_eps l o : state_contains_loc l o <-> In l (map ep_label (state_eps o)).
Proof.
  rewrite in_map_iff; split.
  - intro H; inversion H as [? fp v ? Hf Hb]; subst.
    assert (He : exists e, ep_at e v /\ ep_label e = l).
    { destruct Hb as [l v Hm | l v Hs | l t | l v];
        [exists (EEntry TMut l) | exists (EEntry TShr l) | exists (ELoan TMut l) | exists (ELoan TShr l)];
        simpl; split; try reflexivity; try assumption; [exists t; reflexivity | constructor]. }
    destruct He as (e & Ha & <-); exists e; split; [reflexivity | exact (at_state_eps _ _ _ _ Hf Ha)].
  - intros (e & <- & He); destruct (state_eps_at _ _ He) as (fp & sv & Hf & Ha); exact (SCL _ _ _ _ Hf (ep_at_loc _ _ Ha)).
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
  { destruct Hs as [Hs | Hs]; inversion Hs as [? ? fp v Hf Hl]; subst;
      [exists (ELoan TShr l) | exists (EEntry TShr l)]; repeat split; try reflexivity;
      apply (at_state_eps _ _ _ _ Hf); exact Hl. }
  destruct Hshr as (e & He & El & Ek).
  split; intro Hm; inversion Hm as [? ? fp x Hf Hl]; subst.
  - assert (Hin : In (ELoan TMut (ep_label e)) (state_eps o)) by (apply (at_state_eps _ _ _ _ Hf); exists x; reflexivity).
    pose proof (own_kinds _ Ho _ _ He Hin eq_refl); rewrite Ek in *; discriminate.
  - assert (Hin : In (EEntry TMut (ep_label e)) (state_eps o)) by (apply (at_state_eps _ _ _ _ Hf); exact Hl).
    pose proof (own_kinds _ Ho _ _ He Hin eq_refl); rewrite Ek in *; discriminate.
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

Lemma state_updates_eps fp o w o' :
  state_updates fp o w o' -> exists x, fp_applies fp o x /\
  Permutation (state_eps o' ++ val_eps x) (state_eps o ++ val_eps w).
Proof.
  intros (b & b' & Hg & Hv & Hs).
  destruct (val_updates_old _ _ _ _ Hv) as [x [Hd _]]; exists x; split; [exists b; split; assumption |].
  pose proof (state_set_eps _ _ _ _ _ Hg Hs); pose proof (val_updates_eps _ _ _ _ Hv _ Hd); perm_solve.
Qed.

Lemma state_updates_eps_at fp o w o' x :
  state_updates fp o w o' -> fp_applies fp o x ->
  Permutation (state_eps o' ++ val_eps x) (state_eps o ++ val_eps w).
Proof.
  intros Hu Hx; destruct (state_updates_eps _ _ _ _ Hu) as (x' & Hx' & Hp).
  rewrite (fp_applies_det _ _ _ _ Hx Hx'); exact Hp.
Qed.

Lemma state_updates_entry_eps fea o b' o' :
  state_updates_entry fea o b' o' -> exists b, fea_applies fea o b /\
  Permutation (state_eps o' ++ entry_eps val_eps b) (state_eps o ++ entry_eps val_eps b').
Proof.
  intro Hu; destruct (state_updates_entry_inv _ _ _ _ Hu) as (t & bc & bc' & Hf & Hb & Hs).
  destruct (borrow_updates_old _ _ _ _ Hb) as [b He]; exists b; split.
  - destruct fea as [va [dp q]]; destruct Hf as [w [Hg Hd]]; exists w; split; [exact Hg | exists t, bc; split; assumption].
  - pose proof (state_updates_eps_at _ _ _ _ _ Hs Hf); pose proof (borrow_updates_eps _ _ _ _ _ He Hb).
    rewrite !val_eps_borrow in *; perm_solve.
Qed.

Lemma fea_applies_det fea o b1 b2 : fea_applies fea o b1 -> fea_applies fea o b2 -> b1 = b2.
Proof.
  intros H1 H2; destruct (fea_applies_inv _ _ _ H1) as (t & bc & Hf & He);
    destruct (fea_applies_inv _ _ _ H2) as (t' & bc' & Hf' & He').
  pose proof (fp_applies_det _ _ _ _ Hf Hf') as E; injection E as <- <-.
  exact (vp_applies_det _ _ _ _ He He').
Qed.

Lemma state_updates_entry_eps_at fea o b b' o' :
  state_updates_entry fea o b' o' -> fea_applies fea o b ->
  Permutation (state_eps o' ++ entry_eps val_eps b) (state_eps o ++ entry_eps val_eps b').
Proof.
  intros Hu Hb; destruct (state_updates_entry_eps _ _ _ _ Hu) as (b0 & Hb0 & Hp).
  rewrite (fea_applies_det _ _ _ _ Hb Hb0); exact Hp.
Qed.

Lemma state_updates_entry_dead_in fea o b k o1 e :
  state_updates_entry fea o (BDead k) o1 -> fea_applies fea o b -> In e (state_eps o1) -> In e (state_eps o).
Proof.
  intros Hu Hb He; pose proof (state_updates_entry_eps_at _ _ _ _ _ Hu Hb) as Hp; simpl in Hp; rewrite app_nil_r in Hp.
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

(** * Reorganisations and refinement steps *)

Lemma own_write fp o w o' : state_updates fp o w o' -> val_eps w = [] -> own (state_eps o) -> own (state_eps o').
Proof.
  intros Hu Hw Ho; destruct (state_updates_eps _ _ _ _ Hu) as (x & _ & Hp); refine (own_drop _ _ (val_eps x) _ Ho).
  rewrite Hw in Hp; perm_solve.
Qed.

Lemma end_elem_eps e e' : end_elem e e' -> val_eps e' = val_eps e.
Proof.
  destruct 1 as [t b b' Hb]; destruct Hb as [l v Hn | l t']; simpl; [| reflexivity].
  rewrite sym_of_eps, (no_locs_eps _ Hn); reflexivity.
Qed.

Lemma end_abstraction_eps a res : end_abstraction a res -> flat_map val_eps res = flat_map val_eps a.
Proof. induction 1 as [| e e' a res He _ IH]; simpl; [reflexivity | rewrite (end_elem_eps _ _ He), IH; reflexivity]. Qed.

Lemma to_abs_eps : forall v a, to_abs v a -> Permutation (val_eps v) (flat_map val_eps (concat a)).
Proof.
  apply (to_abs_mut (fun v a _ => Permutation (val_eps v) (flat_map val_eps (concat a)))
           (fun b a _ => Permutation (entry_eps val_eps b) (flat_map val_eps (concat a)))
           (fun bc a _ => Permutation (content_eps bc) (flat_map val_eps (concat a)))); simpl.
  - intros v Hn; rewrite (no_locs_eps _ Hn); reflexivity.
  - intros v v' t a [-> | ->] T IH; exact IH.
  - reflexivity.
  - intros l v Hn; rewrite (no_locs_eps _ Hn); reflexivity.
  - intros vl al Tl IHl vr ar Tr IHr; rewrite concat_app, flat_map_app; perm_solve.
  - intros t bc a T IH; rewrite ?val_eps_borrow; destruct bc; exact IH.
  - reflexivity.
  - intros l v va N1 N2 T IH; rewrite app_nil_r; perm_solve.
  - reflexivity.
  - intros q b a T IH; exact IH.
  - intros b0 b1 a0 a1 T0 IH0 T1 IH1; rewrite concat_app, flat_map_app; perm_solve.
Qed.

Lemma merge_abs_eps a0 a1 a : merge_abs a0 a1 a ->
  exists X, Permutation (flat_map val_eps a ++ X) (flat_map val_eps a0 ++ flat_map val_eps a1) /\
            (forall l, ~ In (ELoan TShr l) X) /\
            forall e, In e X ->
              ((e = ELoan TMut (ep_label e) \/ e = EEntry TMut (ep_label e)) /\
               In (ELoan TMut (ep_label e)) X /\ In (EEntry TMut (ep_label e)) X) \/
              (e = EEntry TShr (ep_label e) /\ In (ELoan TShr (ep_label e)) (flat_map val_eps a0)).
Proof.
  induction 1 as [a0 a1 | l t a0 a1 a _ (X & IH & HX & HE) | l v t a0 a1 a Hin _ (X & IH & HX & HE)].
  - exists []; split; [rewrite flat_map_app, app_nil_r; reflexivity | split; [intros l [] | intros e []]].
  - exists (ELoan TMut l :: EEntry TMut l :: X); split; [simpl; perm_solve |]; split.
    + intros l' [E | [E | Hin]]; [discriminate | discriminate | exact (HX l' Hin)].
    + intros e [<- | [<- | Hin]]; [left; simpl; auto | left; simpl; auto |].
      destruct (HE _ Hin) as [(Ee & H1 & H2) | (Ee & H1)]; [left; simpl; auto | right; simpl; auto].
  - exists (EEntry TShr l :: X); split; [simpl; perm_solve |]; split.
    + intros l' [E | Hin']; [discriminate | exact (HX l' Hin')].
    + intros e [<- | Hin']; [right; split; [reflexivity | apply in_flat_map; exists (VShrLoan l v); split; [exact Hin | left; reflexivity]] |].
      destruct (HE _ Hin') as [(Ee & H1 & H2) | (Ee & H1)]; [left; simpl; auto | right; auto].
Qed.

Lemma give_back_entry fea owner o v o1 b l t' :
  give_back owner (VMutLoan l t') o v o1 -> fp_disjoint (fea_content fea) owner ->
  ~ fp_inside_region_abs (fea_path fea) -> fea_applies fea o b -> fea_applies fea o1 b.
Proof.
  intros Hg Hd Hn Hb; pose proof (give_back_applies _ _ _ _ _ Hg) as Ho.
  destruct (fea_applies_inv _ _ _ Hb) as (t & bc & Hf & He).
  destruct fea as [va [dp q]]; unfold fea_path, fea_content, fea_vp in *; simpl in *.
  remember (VMutLoan l t') as x eqn:Ex.
  destruct Hg as [[vo do] x o v o1 _ _ Hu | v e FR an ahd ahd' atl abtl _]; [subst x |].
  - apply state_updates_write in Hu as [_ ->].
    assert (Hdis : fp_disjoint (va, dp) (vo, do) \/ exists q' e', vo = va /\ do = dp ++ PiUnbor q' :: e' /\ q' <> q).
    { destruct (val_addr_eq_dec vo va) as [-> | Hva]; [| left; intros [[E _] | [E _]]; simpl in E; congruence].
      destruct (dp_cases dp do) as [([| seg e'] & ->) | [(seg & s' & ->) | Hdd]].
      - exfalso; rewrite app_nil_r in Ho; pose proof (fp_applies_det _ _ _ _ Ho Hf); discriminate.
      - right; pose proof (fp_applies_below _ _ _ _ _ _ Hf Ho) as Hbo; inversion Hbo as [| | | | | | t0 bc0 q' l0 c0 x0 e0 Hv0 Hc0]; subst.
        exists q', e'; split; [reflexivity | split; [reflexivity |]]; intros ->.
        apply Hd; left; split; [reflexivity | exists e'; simpl; rewrite <- app_assoc; reflexivity].
      - exfalso; pose proof (fp_applies_below _ _ _ _ _ _ Ho Hf) as Hbo; inversion Hbo.
      - left; intros [[_ P] | [_ P]]; apply Hdd; [left | right]; exact P. }
    destruct Hdis as [Hdis | (q' & e' & -> & -> & Hq)].
    + apply (fea_applies_at (va, dp) q _ t bc b); [exact (state_map_disjoint_applies _ _ _ _ _ (fp_disjoint_sym _ _ Hdis) Hf) | exact He].
    + rewrite (state_write_nest _ _ _ _ _ _ Hf); cbn [val_set val_map].
      apply (fea_applies_at (va, dp) q _ t (content_map q' (val_map e' (fun _ => v)) bc) b); [exact (state_write_applies _ _ _ _ Hf) |].
      unfold content_map; exact (content_upd_other _ _ _ _ _ (not_eq_sym Hq) He).
  - apply (fea_applies_at (va, dp) q _ t bc b); [| exact He].
    destruct Hf as [w [Hw Hdw]]; exists w; split; [| exact Hdw].
    destruct va as [n x | n | r i]; [exact Hw | exact Hw |].
    exfalso; apply Hn; exists r, i; reflexivity.
Qed.

Lemma env_reorg_eps o o' : env_reorg o o' ->
  exists X, Permutation (state_eps o' ++ X) (state_eps o) /\
    forall e, In e X -> exists k, In (ELoan k (ep_label e)) (state_eps o).
Proof.
  destruct 1.
  (* ReorgEndShrLoan *)
  - exists [ELoan TShr l]; split; [pose proof (give_back_eps _ _ _ _ _ H0); simpl in *; perm_solve |].
    intros e [<- | []]; exists TShr; apply (at_state_eps _ _ _ _ (give_back_applies _ _ _ _ _ H0)); constructor.
  (* ReorgEndShrEntry *)
  - exists [EEntry TShr l]; split; [pose proof (state_updates_entry_eps_at _ _ _ _ _ H3 H1); simpl in *; perm_solve |].
    intros e [<- | []]; exists TShr; apply eps_shr_loan; exact H2.
  (* ReorgEndMutEntry *)
  - exists [ELoan TMut l; EEntry TMut l]; split.
    + pose proof (state_updates_entry_eps_at _ _ _ _ _ H3 H1).
      pose proof (give_back_eps _ _ _ _ _ H4); simpl in *; perm_solve.
    + assert (Hl : In (ELoan TMut l) (state_eps o)).
      { apply (state_updates_entry_dead_in _ _ _ _ _ _ H3 H1).
        apply (at_state_eps _ _ _ _ (give_back_applies _ _ _ _ _ H4)); exists t'; reflexivity. }
      intros e [<- | [<- | []]]; exists TMut; exact Hl.
  (* ReorgDropDead *)
  - exists []; split; [| intros e []].
    pose proof (state_updates_eps_at _ _ _ _ _ H1 H) as Hp; rewrite bot_of_eps, (all_dead_eps _ _ H0), (app_nil_r (state_eps o)) in Hp; exact Hp.
  (* ReorgEndAbstraction *)
  - exists []; split; [| intros e []].
    rewrite app_nil_r, !state_eps_parts, !concat_app, !flat_map_app, (end_abstraction_eps _ _ H); simpl;
      rewrite ?app_nil_r, ?flat_map_app; perm_solve.
Qed.

Lemma env_reorg_own o o' : env_reorg o o' -> own (state_eps o) -> own (state_eps o').
Proof. intros H Ho; destruct (env_reorg_eps _ _ H) as (X & Hp & _); exact (own_drop _ _ X Hp Ho). Qed.

Lemma replace_entries_at_eps feas olds news o o' :
  replace_entries_at feas olds news o o' ->
  Permutation (state_eps o' ++ flat_map (entry_eps val_eps) olds) (state_eps o ++ flat_map (entry_eps val_eps) news).
Proof.
  induction 1 as [o | feas bs bs' fea b b' o o' o'' _ IH Hb Hu]; [rewrite !app_nil_r; reflexivity |].
  pose proof (state_updates_entry_eps_at _ _ _ _ _ Hu Hb); simpl; perm_solve.
Qed.

Lemma repeat_shr_eps l t n : flat_map (entry_eps val_eps) (repeat (BShared l t) n) = repeat (EEntry TShr l) n.
Proof. induction n as [| n IH]; simpl; [reflexivity | rewrite IH; reflexivity]. Qed.

(** What a reorganisation drops from the endpoints: nothing, a shared loan
    with no entry left, a shared entry, or a mutable loan with its entry. *)
Lemma reorg_eps_cases o o' : env_reorg o o' ->
  exists X, Permutation (state_eps o' ++ X) (state_eps o) /\
    (X = [] \/ (exists l, X = [ELoan TShr l] /\ ~ In (EEntry TShr l) (state_eps o)) \/ (exists l, X = [EEntry TShr l]) \/
     exists l, X = [ELoan TMut l; EEntry TMut l]).
Proof.
  destruct 1.
  (* ReorgEndShrLoan *)
  - exists [ELoan TShr l]; split; [pose proof (give_back_eps _ _ _ _ _ H0); simpl in *; perm_solve |].
    right; left; exists l; split; [reflexivity | intro Hin; destruct (state_eps_at _ _ Hin) as (fp & sv & Hf & Ha); exact (H (SCSB _ _ _ _ Hf Ha))].
  (* ReorgEndShrEntry *)
  - exists [EEntry TShr l]; split; [pose proof (state_updates_entry_eps_at _ _ _ _ _ H3 H1); simpl in *; perm_solve |].
    right; right; left; exists l; reflexivity.
  (* ReorgEndMutEntry *)
  - exists [ELoan TMut l; EEntry TMut l]; split; [| right; right; right; exists l; reflexivity].
    pose proof (state_updates_entry_eps_at _ _ _ _ _ H3 H1).
    pose proof (give_back_eps _ _ _ _ _ H4); simpl in *; perm_solve.
  (* ReorgDropDead *)
  - exists []; split; [| left; reflexivity].
    pose proof (state_updates_eps_at _ _ _ _ _ H1 H) as Hp; rewrite bot_of_eps, (all_dead_eps _ _ H0), (app_nil_r (state_eps o)) in Hp; exact Hp.
  (* ReorgEndAbstraction *)
  - exists []; split; [| left; reflexivity].
    rewrite app_nil_r, !state_eps_parts, !concat_app, !flat_map_app, (end_abstraction_eps _ _ H); simpl;
      rewrite ?app_nil_r, ?flat_map_app; perm_solve.
Qed.

Lemma relabel_state_eps l0 l1 o : state_eps (relabel_state l0 l1 o) = map (ren_ep l0 l1) (state_eps o).
Proof.
  unfold state_eps; rewrite state_vals_relabel.
  induction (state_vals o) as [| w ws IH]; simpl; [reflexivity | rewrite relabel_eps, IH, map_app; reflexivity].
Qed.

Lemma contains_loan_eps l v o : state_contains (VShrLoan l v) o -> In (ELoan TShr l) (state_eps o).
Proof. intros [fp Hf]; apply (at_state_eps _ _ _ _ Hf); constructor. Qed.

Lemma le1_own o o' : le1 o o' -> own (state_eps o) -> own (state_eps o').
Proof.
  intros H Ho; destruct H.
  (* LeToAbs *)
  - refine (own_perm _ _ _ Ho); pose proof (to_abs_eps _ _ H).
    rewrite !state_eps_parts, concat_app, flat_map_app; simpl; perm_solve.
  (* LeToSymbolic *)
  - exact (own_write _ _ _ _ H0 eq_refl Ho).
  (* LeMoveValue *)
  - refine (own_perm _ _ _ Ho); pose proof (push_anon_eps v ob); pose proof (state_updates_eps_at _ _ _ _ _ H0 H);
    simpl in *; perm_solve.
  (* LeMoveEntry *)
  - refine (own_perm _ _ _ Ho); pose proof (push_anon_eps (VBorrow (ty_of v) (SingleBorrow VPEpsilon (BMut l v))) o');
    pose proof (state_updates_entry_eps_at _ _ _ _ _ H2 H1); simpl in *; perm_solve.
  (* LeMergeAbs *)
  - destruct (merge_abs_eps _ _ _ H) as (X & HX & _ & _).
    refine (own_drop _ _ X _ Ho); rewrite !state_eps_parts; simpl; rewrite !flat_map_app; perm_solve.
  (* LeReborrowMutBorrow *)
  - refine (own_perm _ _ _ (own_pair TMut _ _ Ho (state_eps_fresh _ _ H))).
    pose proof (push_anon_eps (VBorrow (ty_of v) (SingleBorrow VPEpsilon (BMut l0 (VMutLoan l1 (ty_of v))))) ob1).
    pose proof (state_updates_entry_eps_at _ _ _ _ _ H1 H0); simpl in *; perm_solve.
  (* LeEndSharedLoan *)
  - refine (own_drop _ _ [ELoan TShr l] _ Ho); pose proof (give_back_eps _ _ _ _ _ H0); simpl in *; perm_solve.
  (* LeReborrowSharedBorrow *)
  - destruct H4 as [feas Hr]; pose proof (replace_entries_at_eps _ _ _ _ _ Hr) as Hp; rewrite !repeat_shr_eps in Hp.
    pose proof (contains_loan_eps _ _ _ H3) as Hl0.
    assert (Hl1 : own (ELoan TShr l1 :: state_eps o))
      by exact (own_cons_fresh (ELoan TShr l1) _ Ho (state_eps_fresh _ _ H)).
    pose proof (own_add_repeat l1 n _ Hl1 (or_introl eq_refl)) as Hn.
    pose proof (own_shr_entry l0 _ Hn ltac:(apply in_or_app; right; right; exact Hl0)) as Hn0.
    refine (own_drop _ _ (repeat (EEntry TShr l0) n) _ Hn0).
    pose proof (push_abs_eps [VBorrow (ty_of v) (SingleBorrow VPEpsilon (BShared l0 (ty_of v)));
                              VShrLoan l1 (strip_outer_loans v)] o').
    simpl in *; rewrite strip_outer_loans_eps in * by assumption; perm_solve.
  (* LePermAbs *)
  - refine (own_perm _ _ _ Ho); rewrite !state_eps_parts; apply Permutation_app_head, Permutation_app_head;
    apply Permutation_flat_map, concat_perm, H.
  (* LePermInAbs *)
  - refine (own_perm _ _ _ Ho); rewrite !state_eps_parts; apply Permutation_app_head, Permutation_app_head; simpl;
    rewrite !flat_map_app; apply Permutation_app_tail, Permutation_flat_map, H.
  (* LePermAnons *)
  - refine (own_perm _ _ _ Ho); rewrite !state_eps_parts; apply Permutation_app_head, Permutation_app_tail;
    apply Permutation_flat_map, H.
  (* LeAbsDropCoveredBorrow *)
  - refine (own_drop _ _ [EEntry TShr l] _ Ho); rewrite !state_eps_parts; simpl; rewrite !flat_map_app; simpl; perm_solve.
  (* LeEmptyAbs *)
  - exact Ho.
  (* LeAnonValue *)
  - refine (own_perm _ _ _ Ho); pose proof (push_anon_eps (bot_of t) o); rewrite bot_of_eps in *; perm_solve.
  (* LeAnonDead *)
  - match goal with E : all_dead ?bc = true |- context [VBorrow ?t ?bc] =>
      refine (own_perm _ _ _ Ho); pose proof (push_anon_eps (VBorrow t bc) o); rewrite (all_dead_eps _ _ E) in *; perm_solve end.
  (* LeFreshSharedBorrow *)
  - refine (own_perm _ _ _ (own_shr_entry _ _ Ho (contains_loan_eps _ _ _ H)));
    pose proof (push_anon_eps (VBorrow (ty_of v) (SingleBorrow VPEpsilon (BShared l (ty_of v)))) o);
    simpl in *; perm_solve.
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

Lemma ok_add_mono es es' X : ok_add es X -> incl es es' ->
  (forall e', In e' es' -> exists e, In e es /\ ep_label e = ep_label e') -> ok_add es' X.
Proof.
  intros Ha Hi Hc.
  assert (Hf : forall l, fresh_in l es -> fresh_in l es').
  { intros l Hf e' He' E; destruct (Hc _ He') as (e & He & E'); exact (Hf _ He (eq_trans E' E)). }
  destruct Ha as [l H | l H | l H | l lk H Hk]; constructor; auto.
Qed.

Lemma in_cnt e l : In e l <-> cnt e l > 0.
Proof. apply count_occ_In. Qed.

Lemma borrow_at_eps o p k b o' : borrow_at o p k b o' -> exists X,
  Permutation (state_eps o' ++ entry_eps val_eps b) (state_eps o ++ X) /\ ok_add (state_eps o) X /\
  forall e, In e (entry_eps (fun _ => []) b) -> exists k', In (ELoan k' (ep_label e)) (state_eps o').
Proof.
  destruct 1 as [o o' p v l (pi & [_ Hfp] & Hu) _ _ Hfresh | o o' p pi v l [_ Hfp] _ _ Hs].
  - exists [ELoan TMut l; EEntry TMut l]; split; [pose proof (state_updates_eps_at _ _ _ _ _ Hu Hfp); simpl in *; perm_solve |].
    split; [constructor; exact (state_eps_fresh _ _ Hfresh) |].
    intros e [<- | []]; exists TMut; apply (at_state_eps _ _ _ _ (state_updates_applies _ _ _ _ Hu)).
    exists (ty_of v); reflexivity.
  - inversion Hs as [pi' l0 v0 o0 | pi' v' l' o0 o0' _ _ Hfresh Hu | pi' v' l' o0 r i dp2 lk vk _ _ Hfresh _ Hk]; subst.
    + exists [EEntry TShr l]; split; [reflexivity |].
      split; [constructor; apply (at_state_eps _ _ _ _ Hfp); constructor |].
      intros e [<- | []]; exists TShr; apply (at_state_eps _ _ _ _ Hfp); constructor.
    + exists [ELoan TShr l; EEntry TShr l]; split; [pose proof (state_updates_eps_at _ _ _ _ _ Hu Hfp); simpl in *; perm_solve |].
      split; [constructor; exact (state_eps_fresh _ _ Hfresh) |].
      intros e [<- | []]; exists TShr; apply (at_state_eps _ _ _ _ (state_updates_applies _ _ _ _ Hu)); constructor.
    + pose proof (push_abs_eps [VBorrow (ty_of vk) (SingleBorrow VPEpsilon (BShared lk (ty_of vk)));
                                VShrLoan l (sym_of (ty_of v))] o) as Hp; simpl in Hp; rewrite sym_of_eps in Hp.
      exists [ELoan TShr l; EEntry TShr l; EEntry TShr lk]; split; [simpl; perm_solve |].
      split; [constructor; [exact (state_eps_fresh _ _ Hfresh) | apply (at_state_eps _ _ _ _ Hk); constructor] |].
      intros e [<- | []]; exists TShr; apply (Permutation_in _ (Permutation_sym Hp)); right; left; reflexivity.
Qed.

Lemma entry_eps_split b : entry_eps val_eps b = entry_eps (fun _ => []) b ++ val_eps (entry_content b).
Proof. destruct b; reflexivity. Qed.

Lemma borrow_evals_eps o p V bc o' : borrow_evals o p V bc o' -> exists X0 X1,
  Permutation (state_eps o' ++ content_eps bc) (state_eps o ++ X0 ++ X1) /\
  ok_add (state_eps o) X0 /\ (X1 = [] \/ ok_add (state_eps o ++ X0) X1).
Proof.
  destruct 1 as [o o' p q k b H | o0 o1 o2 p k0 k1 b0 b1 H0 H1].
  - destruct (borrow_at_eps _ _ _ _ _ H) as (X & Hp & Ha & _).
    exists X, []; split; [rewrite app_nil_r; exact Hp | split; [exact Ha | left; reflexivity]].
  - destruct (borrow_at_eps _ _ _ _ _ H0) as (X0 & P0 & A0 & R0).
    destruct (borrow_at_eps _ _ _ _ _ H1) as (X1 & P1 & A1 & _).
    pose proof (push_anon_eps (entry_content b0) o1) as Q1; pose proof (push_anon_eps (entry_content b0) o2) as Q2.
    pose proof (entry_eps_split b0) as Es.
    assert (A1' : ok_add (state_eps o0 ++ X0) X1).
    { apply (ok_add_mono _ _ _ A1).
      - intros e He; apply in_cnt; apply in_cnt in He; rewrite Es in P0.
        pose proof (proj1 (perm_cnt _ _) P0 e); pose proof (proj1 (perm_cnt _ _) Q1 e).
        rewrite !cnt_app in *; lia.
      - intros e' He'.
        assert (Hin : In e' (state_eps o1 ++ entry_eps val_eps b0))
          by exact (Permutation_in _ (Permutation_sym P0) He').
        rewrite Es in Hin; apply in_app_or in Hin as [Hin | Hin]; [| apply in_app_or in Hin as [Hin | Hin]].
        + exists e'; split; [| reflexivity]; apply (Permutation_in _ (Permutation_sym Q1)); apply in_or_app; right; exact Hin.
        + destruct (R0 _ Hin) as [k' Hk']; exists (ELoan k' (ep_label e')); split; [| reflexivity].
          apply (Permutation_in _ (Permutation_sym Q1)); apply in_or_app; right; exact Hk'.
        + exists e'; split; [| reflexivity]; apply (Permutation_in _ (Permutation_sym Q1)); apply in_or_app; left; exact Hin. }
    exists X0, X1; split; [simpl; rewrite Es in *; perm_solve | split; [exact A0 | right; exact A1']].
Qed.

Lemma borrow_evals_own o p V bc o' : borrow_evals o p V bc o' -> own (state_eps o) -> own (state_eps o' ++ content_eps bc).
Proof.
  intros H Ho; destruct (borrow_evals_eps _ _ _ _ _ H) as (X0 & X1 & Hp & A0 & [-> | A1]).
  - rewrite app_nil_r in Hp; exact (own_perm _ _ (Permutation_sym Hp) (own_add _ _ Ho A0)).
  - rewrite app_assoc in Hp; exact (own_perm _ _ (Permutation_sym Hp) (own_add _ _ (own_add _ _ Ho A0) A1)).
Qed.

Lemma rv_evals_own o r v o' : rv_evals o r v o' -> own (state_eps o) -> own (state_eps o' ++ val_eps v).
Proof.
  destruct 1 as [o op v o' H | o o' p V t bc _ _ H]; intro Ho.
  - exact (own_perm _ _ (Permutation_sym (op_evals_eps _ _ _ _ H)) Ho).
  - rewrite val_eps_borrow; exact (borrow_evals_own _ _ _ _ _ H Ho).
Qed.

Lemma assign_val_eps o p v o' : assign_val_evals o p v o' -> Permutation (state_eps o') (state_eps o ++ val_eps v).
Proof.
  destruct 1 as [o v p vp o' (pi & [_ Hfp] & Hu) _].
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

Lemma state_shared_borrow_ep l o : In (EEntry TShr l) (state_eps o) -> state_contains_shr_bor l o.
Proof. intro H; destruct (state_eps_at _ _ H) as (fp & sv & Hf & Ha); exact (SCSB _ _ _ _ Hf Ha). Qed.
