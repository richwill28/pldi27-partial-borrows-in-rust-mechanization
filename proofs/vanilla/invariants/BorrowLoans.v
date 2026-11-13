(*! [shr_bors_have_loans] along LLBC+ runs: the shared borrows due a loan
    ([due]) are the endpoints of [Endpoints.v], except a shared borrow that is
    a whole anonymous value or abstraction element, and every step keeps a
    loan of the borrow's label and type for each of them. *)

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
Require Import Mechanization.proofs.vanilla.invariants.Endpoints.
Require Import Mechanization.proofs.vanilla.invariants.VanillaWF.
Require Import Mechanization.semantics.common.data.Base Mechanization.proofs.common.lib Mechanization.proofs.common.operations.CommonOperations.
Import ListNotations.

(** * Counting endpoints *)

Lemma cnt_other x y : x <> y -> cnt x [y] = 0.
Proof. intro H; unfold cnt; simpl; destruct (ep_eq_dec y x); [congruence | reflexivity]. Qed.

Lemma cnt_borrow_loan k l t k' l' t' : cnt (EBorrow k l t) [ELoan k' l' t'] = 0.
Proof. apply cnt_other; discriminate. Qed.

Lemma cnt_loan_borrow k l t k' l' t' : cnt (ELoan k l t) [EBorrow k' l' t'] = 0.
Proof. apply cnt_other; discriminate. Qed.

Lemma cnt_shr_mut l t l' t' : cnt (EBorrow TShr l t) [EBorrow TMut l' t'] = 0.
Proof. apply cnt_other; discriminate. Qed.

Lemma cnt_loan_shr_mut l t l' t' : cnt (ELoan TShr l t) [ELoan TMut l' t'] = 0.
Proof. apply cnt_other; discriminate. Qed.

Lemma cnt_same x : cnt x [x] = 1.
Proof. unfold cnt; simpl; destruct (ep_eq_dec x x); [reflexivity | contradiction]. Qed.

Lemma cnt_not_in x l : ~ In x l -> cnt x l = 0.
Proof. apply count_occ_not_In. Qed.

Ltac cnt_norm :=
  repeat match goal with
    | |- context [cnt ?y (?a :: ?l)] => lazymatch l with [] => fail | _ => rewrite (cnt_cons y a l) end
    | H : context [cnt ?y (?a :: ?l)] |- _ => lazymatch l with [] => fail | _ => rewrite (cnt_cons y a l) in H end
    | |- context [cnt ?y (?a ++ ?b)] => rewrite (cnt_app y a b)
    | H : context [cnt ?y (?a ++ ?b)] |- _ => rewrite (cnt_app y a b) in H
    | |- context [cnt ?y []] => rewrite (cnt_nil y)
    | H : context [cnt ?y []] |- _ => rewrite (cnt_nil y) in H
    end;
  rewrite ?cnt_borrow_loan, ?cnt_loan_borrow, ?cnt_shr_mut, ?cnt_loan_shr_mut, ?cnt_same in *.

(** [B] holds every shared borrow of [A]. *)
Definition sub_shr (A B : list endpoint) : Prop :=
  forall l t, cnt (EBorrow TShr l t) A <= cnt (EBorrow TShr l t) B.

(** Settles a goal about the count of endpoint [x], label [l], type [t], from
    the permutations, memberships and count bounds in the context. *)
Ltac cnt_solve x l t :=
  unfold sub_shr in *;
  repeat match goal with
    | H : forall (l0 : loc) (t0 : ty), _ |- _ => specialize (H l t)
    | H : @Permutation endpoint ?a ?b |- _ =>
        let H' := fresh in pose proof (proj1 (perm_cnt a b) H x) as H'; clear H
    | H : In ?e ?L |- _ => apply in_cnt in H
    | H : ~ In ?e ?L |- _ => rewrite in_cnt in H
    end;
  try apply in_cnt; cnt_norm; lia.

(** * The borrows due a loan *)

Definition owed (v : val) : list endpoint :=
  match v with
  | VShrBor _ _ => []
  | _ => val_eps v
  end.

Lemma owed_cases v :
  owed v = val_eps v \/ (owed v = [] /\ exists l t, v = VShrBor l t).
Proof. destruct v; try (left; reflexivity); right; split; [reflexivity | eauto]. Qed.

Lemma owed_sub v : exists r, Permutation (val_eps v) (owed v ++ r).
Proof.
  destruct (owed_cases v) as [E | [E _]]; rewrite E; [exists []; rewrite app_nil_r; reflexivity | exists (val_eps v); reflexivity].
Qed.

Lemma owed_nil v : val_eps v = [] -> owed v = [].
Proof. intro E; destruct (owed_cases v) as [E' | [E' _]]; rewrite E'; [exact E | reflexivity]. Qed.

Lemma owed_root s dp v x : dp_applies (s :: dp) v x -> owed v = val_eps v.
Proof. intro H; inversion H; subst; reflexivity. Qed.

Lemma owed_root_updates s dp v w v' : vanilla.symbolic.operations.ValueOperations.val_updates (s :: dp) v w v' -> owed v' = val_eps v'.
Proof. intro H; inversion H; subst; reflexivity. Qed.

Definition due (o : state) : list endpoint :=
  flat_map val_eps (frame_vals o) ++ flat_map owed (anons o ++ concat (abs o)).

Definition covered (o : state) : Prop :=
  forall l t, In (EBorrow TShr l t) (due o) -> In (ELoan TShr l t) (state_eps o).

Lemma due_parts fr an ab :
  due {| frames := fr; anons := an; abs := ab |} =
  flat_map val_eps (flat_map (fun f => [locv f; inv f; retv f]) fr) ++
  flat_map owed an ++ flat_map owed (concat ab).
Proof. unfold due, frame_vals; simpl; rewrite flat_map_app; reflexivity. Qed.

Lemma push_anon_due v o : Permutation (due (push_anon v o)) (owed v ++ due o).
Proof. destruct o as [fr an ab]; unfold push_anon; simpl; rewrite !due_parts; simpl; perm_solve. Qed.

Lemma push_abs_due a o : Permutation (due (push_abs a o)) (flat_map owed a ++ due o).
Proof.
  destruct o as [fr an ab]; unfold push_abs; simpl; rewrite !due_parts; simpl; rewrite flat_map_app; perm_solve.
Qed.

Lemma due_eps o : sub_shr (due o) (state_eps o).
Proof.
  intros l t; destruct o as [fr an ab]; rewrite due_parts, state_eps_parts.
  assert (H : forall vs, cnt (EBorrow TShr l t) (flat_map owed vs) <= cnt (EBorrow TShr l t) (flat_map val_eps vs)).
  { induction vs as [| v vs IH]; simpl; [reflexivity |]; destruct (owed_sub v) as [r Hr]; cnt_solve (EBorrow TShr l t) l t. }
  pose proof (H an); pose proof (H (concat ab)); cnt_norm; lia.
Qed.

(** * The field as a count *)

Lemma ep_shr_bor l t sv : ep_at (EBorrow TShr l t) sv -> sv = VShrBor l t.
Proof. destruct sv; simpl; intro H; try contradiction; try discriminate; injection H as -> ->; reflexivity. Qed.

Lemma ep_shr_loan l t sv : ep_at (ELoan TShr l t) sv -> exists u, sv = VShrLoan l u /\ ty_of u = t.
Proof. destruct sv; simpl; intro H; try contradiction; try discriminate; injection H as -> ->; eauto. Qed.

Lemma state_vals_split o w : In w (state_vals o) <-> In w (frame_vals o) \/ In w (anons o ++ concat (abs o)).
Proof. unfold state_vals, frame_vals; rewrite in_app_iff; reflexivity. Qed.

Lemma due_in l t o :
  In (EBorrow TShr l t) (due o) <->
  exists w dp, In w (state_vals o) /\ dp_applies dp w (VShrBor l t) /\ (In w (frame_vals o) \/ dp <> []).
Proof.
  unfold due; rewrite in_app_iff, !in_flat_map; split.
  - intros [[w [Hw Hin]] | [w [Hw Hin]]].
    + destruct (eps_at _ _ Hin) as (dp & sv & Hd & Ha); rewrite (ep_shr_bor _ _ _ Ha) in Hd.
      exists w, dp; repeat split; [apply state_vals_split; left; exact Hw | exact Hd | left; exact Hw].
    + destruct (owed_cases w) as [E | [E _]]; rewrite E in Hin; [| destruct Hin].
      destruct (eps_at _ _ Hin) as (dp & sv & Hd & Ha); rewrite (ep_shr_bor _ _ _ Ha) in Hd.
      exists w, dp; repeat split; [apply state_vals_split; right; exact Hw | exact Hd |].
      right; destruct dp as [| s dp]; [| discriminate].
      inversion Hd; subst; discriminate E.
  - intros (w & dp & Hw & Hd & Hs).
    assert (Hhere : In (EBorrow TShr l t) (val_eps (VShrBor l t))) by (left; reflexivity).
    apply state_vals_split in Hw as [Hf | Ha]; [left; exists w; split; [exact Hf | exact (eps_of_dp _ _ _ _ Hd Hhere)] |].
    destruct Hs as [Hf | Hs]; [left; exists w; split; [exact Hf | exact (eps_of_dp _ _ _ _ Hd Hhere)] |].
    right; exists w; split; [exact Ha |].
    destruct dp as [| s dp]; [contradiction |]; rewrite (owed_root _ _ _ _ Hd); exact (eps_of_dp _ _ _ _ Hd Hhere).
Qed.

Lemma shr_loan_eps l t o : In (ELoan TShr l t) (state_eps o) <-> exists u, state_contains (VShrLoan l u) o /\ ty_of u = t.
Proof.
  split.
  - intro H; destruct (state_eps_at _ _ H) as (fp & sv & Hf & Ha); destruct (ep_shr_loan _ _ _ Ha) as (u & -> & E).
    exists u; split; [exists fp; exact Hf | exact E].
  - intros (u & [fp Hf] & <-); exact (at_state_eps _ _ _ (ELoan TShr l (ty_of u)) Hf eq_refl).
Qed.

Lemma covered_iff o : covered o <-> shr_bors_have_loans o.
Proof.
  split.
  - intros H w dp l t Hw Hd.
    destruct (in_dec ep_eq_dec (ELoan TShr l t) (state_eps o)) as [Hl | Hl]; [left; apply shr_loan_eps; exact Hl | right].
    assert (Hn : ~ (In w (frame_vals o) \/ dp <> [])) by (intro Hs; apply Hl, H, due_in; exists w, dp; auto).
    split; [intro Hf; exact (Hn (or_introl Hf)) |].
    destruct dp as [| s dp]; [reflexivity | exfalso; apply Hn; right; discriminate].
  - intros H l t Hin; apply due_in in Hin as (w & dp & Hw & Hd & Hs).
    destruct (H w dp l t Hw Hd) as [Hl | (Hf & ->)]; [apply shr_loan_eps; exact Hl |].
    exfalso; destruct Hs as [Hs | Hs]; [exact (Hf Hs) | exact (Hs eq_refl)].
Qed.

(** * The step *)

(** [Y] holds the shared borrows [o'] owes beyond those of [o]. *)
Lemma covered_step o o' Y :
  sub_shr (due o') (due o ++ Y) ->
  (forall l t, In (EBorrow TShr l t) Y -> In (ELoan TShr l t) (state_eps o')) ->
  (forall l t, In (ELoan TShr l t) (state_eps o) -> In (EBorrow TShr l t) (due o') -> In (ELoan TShr l t) (state_eps o')) ->
  covered o -> covered o'.
Proof.
  intros Hs HY Hk Hc l t Hin.
  assert (H : In (EBorrow TShr l t) (due o) \/ In (EBorrow TShr l t) Y).
  { rewrite !in_cnt; specialize (Hs l t); apply in_cnt in Hin; rewrite cnt_app in Hs; lia. }
  destruct H as [H | H]; [exact (Hk l t (Hc l t H) Hin) | exact (HY l t H)].
Qed.

(** * Positions *)

(** What a value at [fp] owes: all its endpoints, or [owed] for a whole
    anonymous value or abstraction element. *)
Definition at_dp (dp : direct_path) (v : val) : list endpoint :=
  match dp with [] => owed v | _ :: _ => val_eps v end.

Definition at_eps (fp : full_path) (v : val) : list endpoint :=
  match fst fp with Inframes _ _ => val_eps v | _ => at_dp (snd fp) v end.

Definition pos_eps (va : val_addr) (v : val) : list endpoint :=
  match va with Inframes _ _ => val_eps v | _ => owed v end.

Lemma at_dp_cases dp : (forall v, at_dp dp v = val_eps v) \/ (forall v, at_dp dp v = owed v).
Proof. destruct dp; [right | left]; intro; reflexivity. Qed.

Lemma at_eps_cases fp : (forall v, at_eps fp v = val_eps v) \/ (forall v, at_eps fp v = owed v).
Proof. destruct fp as [[n x | n | r i] dp]; unfold at_eps; simpl; [left; intro; reflexivity | |]; apply at_dp_cases. Qed.

Lemma at_eps_sub fp v : exists r, Permutation (val_eps v) (at_eps fp v ++ r).
Proof. destruct (at_eps_cases fp) as [E | E]; rewrite E; [exists []; rewrite app_nil_r; reflexivity | apply owed_sub]. Qed.

Lemma owed_at fp v : exists r, Permutation (at_eps fp v) (owed v ++ r).
Proof. destruct (at_eps_cases fp) as [E | E]; rewrite E; [apply owed_sub | exists []; rewrite app_nil_r; reflexivity]. Qed.

Lemma at_eps_full fp v : (forall l t, v <> VShrBor l t) -> at_eps fp v = val_eps v.
Proof.
  intro H; destruct (at_eps_cases fp) as [E | E]; rewrite E; [reflexivity |].
  destruct (owed_cases v) as [E' | [_ (l & t & ->)]]; [exact E' | exfalso; exact (H l t eq_refl)].
Qed.

Lemma at_eps_unloan fp l v l' t' : cnt (EBorrow TShr l' t') (at_eps fp v) <= cnt (EBorrow TShr l' t') (at_eps fp (VShrLoan l v)).
Proof.
  destruct (owed_sub v) as [r Hr].
  destruct fp as [[n x | n | r' i] [| s dp]]; unfold at_eps; cbn [fst snd at_dp owed val_eps]; cnt_solve (EBorrow TShr l' t') l' t'.
Qed.

Lemma dp_owed dp v x : dp_applies dp v x -> exists r, Permutation (owed v) (at_dp dp x ++ r).
Proof.
  intro Hd; destruct dp as [| s dp].
  - inversion Hd; subst; exists []; rewrite app_nil_r; reflexivity.
  - rewrite (owed_root _ _ _ _ Hd); exact (dp_eps _ _ _ Hd).
Qed.

Lemma fp_due fp o x : fp_applies fp o x -> exists r, Permutation (due o) (at_eps fp x ++ r).
Proof.
  intros [b [Hg Hd]]; destruct fp as [va dp]; unfold at_eps; simpl in *.
  destruct va as [n y | n | r i]; simpl in Hg.
  - destruct (nth_error (frames o) n) as [f |] eqn:E; [| discriminate]; injection Hg as <-.
    assert (Hin : In (frame_get y f) (frame_vals o)).
    { unfold frame_vals; apply in_flat_map; exists f; split; [exact (nth_error_In _ _ E) | destruct y; simpl; auto]. }
    destruct (flat_map_in_perm val_eps _ _ Hin) as [r Hr]; destruct (dp_eps _ _ _ Hd) as [r' Hr'].
    exists (r' ++ r ++ flat_map owed (anons o ++ concat (abs o))); unfold due; perm_solve.
  - assert (Hin : In b (anons o ++ concat (abs o))) by (apply in_or_app; left; exact (nth_error_In _ _ Hg)).
    destruct (flat_map_in_perm owed _ _ Hin) as [r Hr]; destruct (dp_owed _ _ _ Hd) as [r' Hr'].
    exists (r' ++ flat_map val_eps (frame_vals o) ++ r); unfold due; perm_solve.
  - unfold get_abs in Hg; destruct (nth_error (abs o) r) as [a |] eqn:E; [| discriminate].
    assert (Hin : In b (anons o ++ concat (abs o)))
      by (apply in_or_app; right; apply in_concat; exists a; split; [exact (nth_error_In _ _ E) | exact (nth_error_In _ _ Hg)]).
    destruct (flat_map_in_perm owed _ _ Hin) as [r' Hr]; destruct (dp_owed _ _ _ Hd) as [r'' Hr'].
    exists (r'' ++ flat_map val_eps (frame_vals o) ++ r'); unfold due; perm_solve.
Qed.

(** * Writes *)

Lemma val_updates_owed dp v w v' x :
  vanilla.symbolic.operations.ValueOperations.val_updates dp v w v' -> dp_applies dp v x -> Permutation (owed v' ++ at_dp dp x) (owed v ++ at_dp dp w).
Proof.
  intros Hu Hd; destruct dp as [| s dp].
  - inversion Hu; inversion Hd; subst; cbn [at_dp]; perm_solve.
  - rewrite (owed_root _ _ _ _ Hd), (owed_root_updates _ _ _ _ _ Hu); exact (val_updates_eps _ _ _ _ Hu _ Hd).
Qed.

Lemma state_set_due va o o' old new :
  state_get_va va o = Some old -> state_set_va va new o o' ->
  Permutation (due o' ++ pos_eps va old) (due o ++ pos_eps va new).
Proof.
  intros Hg Hs.
  destruct Hs as [n v fr an an' ab Hlu | n x v fr fr' f an ab Hn Hlu | i v ahd atl a a' fr an before after Hlu].
  all: repeat match goal with z := _ |- _ => unfold z in *; clear z end.
  all: inversion Hlu as [nn vv xs xs' pre w post E0 E1 E2]; subst; cbn in Hg.
  - rewrite nth_error_length in Hg; injection Hg as <-.
    rewrite !due_parts, !flat_map_app; simpl; perm_solve.
  - rewrite nth_error_length in Hn, Hg; injection Hn as <-; cbn in Hg; injection Hg as <-.
    rewrite !due_parts, !flat_map_app; destruct x; simpl; perm_solve.
  - unfold get_abs in Hg; cbn in Hg; rewrite nth_error_length in Hg; cbn in Hg.
    rewrite nth_error_length in Hg; injection Hg as <-.
    rewrite !due_parts, !concat_app; simpl; rewrite !flat_map_app; simpl; perm_solve.
Qed.

Lemma state_updates_due fp o w o' x :
  state_updates fp o w o' -> fp_applies fp o x ->
  Permutation (due o' ++ at_eps fp x) (due o ++ at_eps fp w).
Proof.
  intros Hu Hx; destruct fp as [va dp]; destruct Hu as (b & b' & Hg & Hv & Hs); destruct Hx as [b0 [Hg0 Hd]].
  simpl in Hg, Hv, Hs, Hg0, Hd; rewrite Hg in Hg0; injection Hg0 as <-.
  pose proof (state_set_due _ _ _ _ _ Hg Hs) as Hp.
  pose proof (val_updates_eps _ _ _ _ Hv _ Hd); pose proof (val_updates_owed _ _ _ _ _ Hv Hd).
  destruct va; cbn [pos_eps] in Hp; cbn [at_eps fst snd]; perm_solve.
Qed.

Lemma state_updates_sub fp o w o' : state_updates fp o w o' -> sub_shr (due o') (due o ++ val_eps w).
Proof.
  intro Hu; destruct (state_updates_then_applies2 _ _ _ _ Hu) as [x Hx].
  pose proof (state_updates_due _ _ _ _ _ Hu Hx); destruct (at_eps_sub fp w) as [r Hr].
  intros l t; cnt_solve (EBorrow TShr l t) l t.
Qed.

Lemma give_back_sub fp o v o' x :
  give_back fp x o v o' -> sub_shr (due o' ++ at_eps fp x) (due o ++ at_eps fp v).
Proof.
  destruct 1 as [fp x o v o' _ Hx Hu | v e FR an ahd ahd' atl abtl Hnl].
  - pose proof (state_updates_due _ _ _ _ _ Hu Hx); intros l t; cnt_solve (EBorrow TShr l t) l t.
  - destruct (at_eps_sub (InAbs (length ahd) (length ahd'), []) v) as [r Hr]; rewrite (no_locs_eps _ Hnl) in Hr.
    rewrite !due_parts, !concat_app; simpl; rewrite !flat_map_app; simpl.
    unfold at_eps in *; cbn [fst snd at_dp] in *; intros l t; cnt_solve (EBorrow TShr l t) l t.
Qed.

(** * Reorganisations and refinement steps *)

Lemma end_shr_loan_covered l v pi o o' :
  (forall l' t', In (EBorrow TShr l' t') (due o') -> l' <> l) ->
  give_back pi (VShrLoan l v) o v o' -> covered o -> covered o'.
Proof.
  intros Hno Hg Hc; pose proof (give_back_applies _ _ _ _ _ Hg) as Hf.
  destruct (fp_due _ _ _ Hf) as [r Hr].
  pose proof (give_back_sub _ _ _ _ _ Hg) as Hs; pose proof (give_back_eps _ _ _ _ _ Hg) as Hp; simpl in Hp.
  assert (Hd : sub_shr (due o') (due o ++ []))
    by (pose proof (at_eps_unloan pi l v); intros l' t'; cnt_solve (EBorrow TShr l' t') l' t').
  refine (covered_step _ _ [] Hd _ _ Hc); [intros l' t' [] |].
  intros l' t' Hl Hd'; destruct (Nat.eq_dec l' l) as [-> | Hne]; [exfalso; exact (Hno _ _ Hd' eq_refl) |].
  pose proof (cnt_other (ELoan TShr l' t') (ELoan TShr l (ty_of v)) ltac:(congruence)); cnt_solve (ELoan TShr l' t') l' t'.
Qed.

Lemma end_abstraction_due a res :
  SymbolicSemantics.end_abstraction a res -> forall l t, cnt (EBorrow TShr l t) (flat_map owed res) = 0.
Proof.
  induction 1 as [| e e' a res He _ IH]; intros l t; cbn [flat_map]; [apply cnt_nil |]; rewrite cnt_app, IH.
  destruct He as [l' t' | l' v Hn]; cbn [owed val_eps]; rewrite ?sym_of_eps; cnt_norm; lia.
Qed.

Lemma env_reorg_covered o o' : env_reorg o o' -> covered o -> covered o'.
Proof.
  destruct 1; intro Hc.
  (* ReorgEndShrLoan *)
  - refine (end_shr_loan_covered _ _ _ _ _ _ H0 Hc).
    intros l' t' Hd E; subst l'; apply H; apply (state_shared_borrow_ep _ _ t').
    pose proof (give_back_sub _ _ _ _ _ H0); pose proof (at_eps_unloan pi l v l t').
    pose proof (due_eps o); cnt_solve (EBorrow TShr l t') l t'.
  (* ReorgEndShrBor *)
  - pose proof (state_updates_sub _ _ _ _ H3) as S; pose proof (state_updates_eps_at _ _ _ _ _ H3 H1) as P.
    cbn [val_eps] in S, P.
    refine (covered_step _ _ [] _ _ _ Hc); [| intros m q [] |].
    + intros m q; cnt_solve (EBorrow TShr m q) m q.
    + intros m q Hl _; cnt_solve (ELoan TShr m q) m q.
  (* ReorgEndMutBor *)
  - destruct (end_mutable_borrow_eps o o2) as (l'' & t'' & Hp); [exists o1, fp, owner, l, v, t; tauto |].
    pose proof (state_updates_due _ _ _ _ _ H3 H1) as P.
    rewrite !(at_eps_full fp) in P by (intros ? ? E; discriminate E); cbn [val_eps] in P.
    pose proof (give_back_sub _ _ _ _ _ H4) as S.
    destruct (at_eps_sub owner v) as [r Hr].
    refine (covered_step _ _ [] _ _ _ Hc); [| intros m q [] |].
    + intros m q; cnt_solve (EBorrow TShr m q) m q.
    + intros m q Hl' _; cnt_solve (ELoan TShr m q) m q.
  (* ReorgEndAbstraction *)
  - refine (covered_step _ _ [] _ _ _ Hc); [| intros m q [] |].
    + pose proof (end_abstraction_due _ _ H); rewrite !due_parts, !concat_app, !flat_map_app; simpl; rewrite ?flat_map_app.
      intros m q; cnt_solve (EBorrow TShr m q) m q.
    + pose proof (release_abstraction_eps _ _ abs_hd abs_tl anons' frame (end_abstraction_eps _ _ H)) as P.
      intros m q Hl _; exact (Permutation_in _ P Hl).
Qed.

Lemma to_abs_due v a : SymbolicSemantics.to_abs v a -> forall l t, cnt (EBorrow TShr l t) (flat_map owed (concat a)) = 0.
Proof.
  induction 1 as [v Hn | v v' t a _ _ IH | l t | l v Hn | vl al vr ar _ IHl _ IHr | l t | l v va _ _ _ IH];
    intros l' t'; simpl; rewrite ?app_nil_r.
  - reflexivity.
  - exact (IH l' t').
  - cnt_norm; reflexivity.
  - rewrite (no_locs_eps _ Hn); cnt_norm; reflexivity.
  - rewrite concat_app, flat_map_app; cnt_norm; rewrite IHl, IHr; reflexivity.
  - reflexivity.
  - cnt_norm; rewrite IH; reflexivity.
Qed.

Lemma merge_abs_due a0 a1 a :
  SymbolicSemantics.merge_abs a0 a1 a -> sub_shr (flat_map owed a) (flat_map owed a0 ++ flat_map owed a1).
Proof.
  induction 1 as [a0 a1 | l t a0 a1 a _ IH | l v t a0 a1 a _ _ IH]; intros l' t'; simpl.
  - rewrite flat_map_app; reflexivity.
  - specialize (IH l' t'); cnt_norm; lia.
  - specialize (IH l' t'); cnt_norm; lia.
Qed.

Lemma merge_abs_loans a0 a1 a :
  SymbolicSemantics.merge_abs a0 a1 a ->
  forall l t, cnt (ELoan TShr l t) (flat_map val_eps a0 ++ flat_map val_eps a1) <= cnt (ELoan TShr l t) (flat_map val_eps a).
Proof.
  induction 1 as [a0 a1 | l t a0 a1 a _ IH | l v t a0 a1 a _ _ IH]; intros l' t'; simpl.
  - rewrite flat_map_app; reflexivity.
  - specialize (IH l' t'); cnt_norm; lia.
  - specialize (IH l' t'); cnt_norm; lia.
Qed.

Lemma relabel_owed l0 l1 v : owed (relabel_val l0 l1 v) = map (ren_ep l0 l1) (owed v).
Proof.
  destruct (owed_cases v) as [E | [E (l & t & ->)]]; [rewrite E, <- relabel_eps | reflexivity].
  destruct v; try reflexivity; discriminate E.
Qed.

Lemma flat_map_relabel l0 l1 (f : val -> list endpoint) (Hf : forall v, f (relabel_val l0 l1 v) = map (ren_ep l0 l1) (f v)) L :
  flat_map f (map (relabel_val l0 l1) L) = map (ren_ep l0 l1) (flat_map f L).
Proof. induction L as [| v L IH]; simpl; [reflexivity | rewrite Hf, IH, map_app; reflexivity]. Qed.

Lemma frame_vals_relabel l0 l1 o : frame_vals (relabel_state l0 l1 o) = map (relabel_val l0 l1) (frame_vals o).
Proof.
  unfold frame_vals, relabel_state, map_state; simpl; induction (frames o) as [| f fr IH]; simpl; [reflexivity | rewrite IH; reflexivity].
Qed.

Lemma relabel_state_due l0 l1 o : due (relabel_state l0 l1 o) = map (ren_ep l0 l1) (due o).
Proof.
  unfold due; rewrite frame_vals_relabel.
  change (anons (relabel_state l0 l1 o)) with (map (relabel_val l0 l1) (anons o)).
  change (abs (relabel_state l0 l1 o)) with (map (map (relabel_val l0 l1)) (abs o)).
  rewrite <- concat_map, <- map_app, (flat_map_relabel _ _ _ (relabel_eps l0 l1)), (flat_map_relabel _ _ _ (relabel_owed l0 l1)), map_app.
  reflexivity.
Qed.

Lemma relabel_covered l0 l1 o : covered o -> covered (relabel_state l0 l1 o).
Proof.
  intros Hc l t Hin; rewrite relabel_state_due in Hin; rewrite relabel_state_eps.
  apply in_map_iff in Hin as [e [E He]]; destruct e as [k m u | [|] m u]; simpl in E; try discriminate; injection E as <- <-.
  apply in_map_iff; exists (ELoan TShr m u); split; [reflexivity | exact (Hc m u He)].
Qed.

Lemma replace_values_at_sub fps olds news o o' :
  replace_values_at fps olds news o o' -> sub_shr (due o') (due o ++ flat_map val_eps news).
Proof.
  induction 1 as [o | fps vals vals' fp val val' o o' o'' _ IH Ha Hu]; [intros l t; simpl; rewrite app_nil_r; reflexivity |].
  pose proof (state_updates_sub _ _ _ _ Hu); simpl; intros l t; cnt_solve (EBorrow TShr l t) l t.
Qed.

Lemma cnt_repeat_loan_borrow k l t k' l' t' n : cnt (ELoan k l t) (repeat (EBorrow k' l' t') n) = 0.
Proof. apply count_occ_repeat_neq; discriminate. Qed.

Lemma le1_covered o o' : le1 o o' -> covered o -> covered o'.
Proof.
  intros H Hc; destruct H as
    [fr v an ab a Hto | fp v ov os Hfp Hu Hnl Hnb Hni Hty | fp ov ob v o' Hfp Hu Hnol Hpos Hty ->
    | fr an ab | fr an tl a0 a1 a Hm | l0 l1 fp v ob0 ob1 Hnc Hfp Hu | o l v o' Hcl ->
    | o o' fp l v Hpos Hg Hnc | n l0 l1 v o o' Hnc Hnb Hnm Hnbr Hcl [fps Hr]
    | fr an ab1 ab2 Hp | fr an a a' tl Hp | fr an1 an2 ab Hp | t o
    | fr an tl a l t Hcov | l0 l1 o Hpre Hnc].
  (* LeToAbs *)
  - refine (covered_step _ _ [] _ _ _ Hc); [| intros m q [] |].
    + pose proof (to_abs_due _ _ Hto); rewrite !due_parts, concat_app, flat_map_app; simpl; intros m q; cnt_solve (EBorrow TShr m q) m q.
    + pose proof (to_abs_eps _ _ Hto); rewrite !state_eps_parts, concat_app, flat_map_app; simpl; intros m q Hl _; cnt_solve (ELoan TShr m q) m q.
  (* LeToSymbolic *)
  - refine (covered_step _ _ [] _ _ _ Hc); [| intros m q [] |].
    + pose proof (state_updates_sub _ _ _ _ Hu) as S; simpl in S; rewrite app_nil_r in S; rewrite app_nil_r; exact S.
    + pose proof (state_updates_eps_at _ _ _ _ _ Hu Hfp); rewrite (no_locs_eps _ Hnl) in *; intros m q Hl _; cnt_solve (ELoan TShr m q) m q.
  (* LeMoveValue *)
  - refine (covered_step _ _ [] _ _ _ Hc); [| intros m q [] |].
    + pose proof (push_anon_due v ob) as D; pose proof (state_updates_due _ _ _ _ _ Hu Hfp) as P.
      destruct (at_eps_sub fp (VBot (ty_of v))) as [r Hr]; cbn [val_eps] in Hr.
      destruct (fp_due _ _ _ Hfp) as [r' Hr']; destruct (owed_at fp v) as [r'' Hr'']; intros m q; cnt_solve (EBorrow TShr m q) m q.
    + pose proof (push_anon_eps v ob) as E; pose proof (state_updates_eps_at _ _ _ _ _ Hu Hfp) as P; cbn [val_eps] in P.
      intros m q Hl _; cnt_solve (ELoan TShr m q) m q.
  (* LeEmptyAbs *)
  - exact Hc.
  (* LeMergeAbs *)
  - pose proof (merge_abs_due _ _ _ Hm); pose proof (merge_abs_loans _ _ _ Hm).
    refine (covered_step _ _ [] _ _ _ Hc); [| intros m q [] |].
    + rewrite !due_parts; simpl; rewrite !flat_map_app; intros m q; cnt_solve (EBorrow TShr m q) m q.
    + rewrite !state_eps_parts; simpl; rewrite !flat_map_app; intros m q Hl _; cnt_solve (ELoan TShr m q) m q.
  (* LeReborrowMutBorrow *)
  - pose proof (state_updates_due _ _ _ _ _ Hu Hfp) as P; pose proof (state_updates_eps_at _ _ _ _ _ Hu Hfp) as Q.
    rewrite !(at_eps_full fp) in P by (intros ? ? E; discriminate E).
    pose proof (push_anon_due (VMutBor l0 (VMutLoan l1 (ty_of v))) ob1) as D.
    pose proof (push_anon_eps (VMutBor l0 (VMutLoan l1 (ty_of v))) ob1) as E.
    cbn [owed val_eps ty_of] in P, Q, D, E.
    refine (covered_step _ _ [] _ _ _ Hc); [| intros m q [] |].
    + intros m q; cnt_solve (EBorrow TShr m q) m q.
    + intros m q Hl _; cnt_solve (ELoan TShr m q) m q.
  (* LeFreshSharedBorrow *)
  - refine (covered_step _ _ [] _ _ _ Hc); [| intros m q [] |].
    + pose proof (push_anon_due (VShrBor l (ty_of v)) o) as D; cbn [owed] in D; intros m q; cnt_solve (EBorrow TShr m q) m q.
    + pose proof (push_anon_eps (VShrBor l (ty_of v)) o) as E; cbn [val_eps] in E; intros m q Hl _; cnt_solve (ELoan TShr m q) m q.
  (* LeEndSharedLoan *)
  - refine (end_shr_loan_covered _ _ _ _ _ _ Hg Hc).
    intros m q Hd E; subst m; apply Hnc.
    assert (Hin : In (EBorrow TShr l q) (state_eps o')) by (pose proof (due_eps o'); cnt_solve (EBorrow TShr l q) l q).
    exact (state_ep_location _ _ Hin).
  (* LeReborrowSharedBorrow *)
  - pose proof (replace_values_at_eps _ _ _ _ _ Hr) as P; rewrite !repeat_shr_eps in P.
    pose proof (replace_values_at_sub _ _ _ _ _ Hr) as S; rewrite repeat_shr_eps in S.
    pose proof (push_abs_due [VShrBor l0 (ty_of v); VShrLoan l1 (strip_outer_loans v)] o') as D.
    pose proof (push_abs_eps [VShrBor l0 (ty_of v); VShrLoan l1 (strip_outer_loans v)] o') as E.
    simpl in D, E; rewrite strip_outer_loans_eps, ty_of_strip_outer_loans in D, E by assumption.
    pose proof (cnt_repeat_loan_borrow TShr) as R0; pose proof (cnt_repeat_loan_borrow TShr) as R1.
    refine (covered_step _ _ (repeat (EBorrow TShr l1 (ty_of v)) n) _ _ _ Hc).
    + intros m q; cnt_solve (EBorrow TShr m q) m q.
    + intros m q Hin; apply repeat_spec in Hin; injection Hin as -> ->; cnt_solve (ELoan TShr l1 (ty_of v)) l1 (ty_of v).
    + intros m q Hl _; specialize (R0 m q TShr l0 (ty_of v) n); specialize (R1 m q TShr l1 (ty_of v) n).
      cnt_solve (ELoan TShr m q) m q.
  (* LePermAbs *)
  - assert (Hcc : Permutation (concat ab1) (concat ab2))
      by (change (Permutation (flat_map (fun a => a) ab1) (flat_map (fun a => a) ab2)); apply Permutation_flat_map, Hp).
    refine (covered_step _ _ [] _ _ _ Hc); [| intros m q [] |].
    + rewrite !due_parts; pose proof (Permutation_flat_map owed Hcc); intros m q; cnt_solve (EBorrow TShr m q) m q.
    + rewrite !state_eps_parts; pose proof (Permutation_flat_map val_eps Hcc); intros m q Hl _; cnt_solve (ELoan TShr m q) m q.
  (* LePermInAbs *)
  - refine (covered_step _ _ [] _ _ _ Hc); [| intros m q [] |].
    + rewrite !due_parts; simpl; rewrite !flat_map_app; pose proof (Permutation_flat_map owed Hp); intros m q; cnt_solve (EBorrow TShr m q) m q.
    + rewrite !state_eps_parts; simpl; rewrite !flat_map_app; pose proof (Permutation_flat_map val_eps Hp); intros m q Hl _; cnt_solve (ELoan TShr m q) m q.
  (* LePermAnons *)
  - refine (covered_step _ _ [] _ _ _ Hc); [| intros m q [] |].
    + rewrite !due_parts; pose proof (Permutation_flat_map owed Hp); intros m q; cnt_solve (EBorrow TShr m q) m q.
    + rewrite !state_eps_parts; pose proof (Permutation_flat_map val_eps Hp); intros m q Hl _; cnt_solve (ELoan TShr m q) m q.
  (* LeAnonValue *)
  - refine (covered_step _ _ [] _ _ _ Hc); [| intros m q [] |].
    + pose proof (push_anon_due (bot_of t) o); rewrite (owed_nil _ (bot_of_eps t)) in *; intros m q; cnt_solve (EBorrow TShr m q) m q.
    + pose proof (push_anon_eps (bot_of t) o); rewrite bot_of_eps in *; intros m q Hl _; cnt_solve (ELoan TShr m q) m q.
  (* LeAbsDropCoveredBorrow *)
  - refine (covered_step _ _ [] _ _ _ Hc); [| intros m q [] |].
    + rewrite !due_parts; simpl; rewrite !flat_map_app; simpl; intros m q; cnt_solve (EBorrow TShr m q) m q.
    + rewrite !state_eps_parts; simpl; rewrite !flat_map_app; simpl; intros m q Hl _; cnt_solve (ELoan TShr m q) m q.
  (* LeRename *)
  - exact (relabel_covered _ _ _ Hc).
Qed.

Lemma le_sharp_covered o o' : le_sharp o o' -> covered o -> covered o'.
Proof. induction 1; eauto using le1_covered. Qed.

(** * Statements *)

Lemma no_loans_eps v : no_loans v -> forall k l t, cnt (ELoan k l t) (val_eps v) = 0.
Proof.
  intros [Hm Hs] k l t; apply cnt_not_in; intro Hin.
  destruct (eps_at _ _ Hin) as (dp & sv & Hd & Ha); destruct sv; simpl in Ha; try contradiction; try discriminate.
  - apply Hm; eexists _, _, _; exact Hd.
  - apply Hs; eexists _, _, _; exact Hd.
Qed.

Lemma read_write_frame o p k v w o' :
  read_write o p k v w o' -> k <> MImm ->
  exists dp, fp_applies (Inframes 0 (snd p), dp) o v /\ state_updates (Inframes 0 (snd p), dp) o w o'.
Proof.
  intros (pi & [Hpa Hfp] & Hu) Hk; pose proof (place_address_frame _ _ _ _ Hpa Hk) as E.
  destruct pi as [va dp]; simpl in E; subst va; exists dp; split; assumption.
Qed.

Lemma state_updates_frame n y dp o w o' x :
  state_updates (Inframes n y, dp) o w o' -> fp_applies (Inframes n y, dp) o x ->
  Permutation (due o' ++ val_eps x) (due o ++ val_eps w).
Proof. intros Hu Hx; exact (state_updates_due _ _ _ _ _ Hu Hx). Qed.

Lemma op_evals_due o op v o' :
  op_evals o op v o' -> sub_shr (due o' ++ val_eps v) (due o) /\ (forall k l t, cnt (ELoan k l t) (val_eps v) = 0).
Proof.
  induction 1 as [o o' p v Hrw _ Hnl | o0 o1 o2 op0 op1 v0 v1 _ [IH0 N0] _ [IH1 N1] | o o' op v t _ [IH N]
                 | o o' op v t _ [IH N] | o].
  - destruct (read_write_frame _ _ _ _ _ _ Hrw ltac:(discriminate)) as (dp & Hfp & Hu).
    pose proof (state_updates_frame _ _ _ _ _ _ _ Hu Hfp) as P; rewrite bot_of_eps in P.
    split; [intros l t; cnt_solve (EBorrow TShr l t) l t | exact (no_loans_eps _ Hnl)].
  - split; [intros l t; cbn [val_eps]; cnt_solve (EBorrow TShr l t) l t |].
    intros k l t; cbn [val_eps]; rewrite cnt_app, (N0 k l t), (N1 k l t); reflexivity.
  - cbn [val_eps]; exact (conj IH N).
  - cbn [val_eps]; exact (conj IH N).
  - split; [intros l t; cbn [val_eps]; rewrite app_nil_r; reflexivity | reflexivity].
Qed.

Lemma pa_not_anon_root o pi w p k pi' :
  place_address_aux o pi w p k pi' ->
  (exists n x, fst pi = Inframes n x) \/ snd pi <> [] \/ (fp_applies pi o w /\ exists l u, w = VShrLoan l u) ->
  (exists n x, fst pi' = Inframes n x) \/ snd pi' <> [] \/ exists l u, fp_applies pi' o (VShrLoan l u).
Proof.
  induction 1 as [o pi v k | o pi v t p k pi' _ IH | o pi v t p k pi' _ IH | o pi v0 v1 p k pi' _ IH
                 | o pi v0 v1 p k pi' _ IH | o pi v p l pi' _ _ IH | o pi v p k l pi' _ _ IH
                 | o pi pi' v t p l pi'' Hf _ IH]; intro H.
  1: destruct H as [H | [H | [Hf (l & u & ->)]]]; [left | right; left | right; right; exists l, u]; assumption.
  7: { apply IH; right; right; split; [exact Hf | eauto]. }
  all: apply IH; right; left; unfold push_backf, push_back; simpl; intro E; apply app_eq_nil in E as [_ E]; discriminate E.
Qed.

Lemma at_eps_loan pi l v :
  (exists n x, fst pi = Inframes n x) \/ snd pi <> [] -> at_eps pi (VShrLoan l v) = ELoan TShr l (ty_of v) :: at_eps pi v.
Proof.
  destruct pi as [[n x | n | r i] [| s dp]]; unfold at_eps; cbn [fst snd at_dp]; try reflexivity;
    intros [(n' & x' & E) | E]; try discriminate E; contradiction.
Qed.

Lemma shr_borrow_due o p pi v l o' :
  place_address o p MImm pi -> fp_applies pi o v -> shr_borrow_at pi v o l o' ->
  sub_shr (due o') (due o) /\
  In (ELoan TShr l (ty_of v)) (state_eps o') /\
  (forall l' t', In (ELoan TShr l' t') (state_eps o) -> In (ELoan TShr l' t') (state_eps o')).
Proof.
  intros [bigv [_ Hpa]] Hfp Hs.
  destruct Hs as [pi l0 v0 o | pi v l o o' Hna Hnl _ Hu | pi v l o r i dp2 lk vk _ _ _ _ Hk].
  - split; [intros l' t'; reflexivity |].
    split; [exact (at_state_eps _ _ _ (ELoan TShr l0 (ty_of v0)) Hfp eq_refl) | intros l' t' Hl; exact Hl].
  - pose proof (state_updates_due _ _ _ _ _ Hu Hfp) as P; pose proof (state_updates_eps_at _ _ _ _ _ Hu Hfp) as Q.
    cbn [val_eps] in Q.
    assert (Hr : (exists n x, fst pi = Inframes n x) \/ snd pi <> []).
    { destruct (pa_not_anon_root _ _ _ _ _ _ Hpa (or_introl (ex_intro _ 0 (ex_intro _ (snd p) eq_refl)))) as [H | [H | (l1 & u & H)]]; [left; exact H | right; exact H |].
      exfalso; exact (Hnl _ _ (fp_applies_det _ _ _ _ Hfp H)). }
    rewrite (at_eps_loan _ l v Hr) in P.
    split; [intros l' t'; cnt_solve (EBorrow TShr l' t') l' t' |].
    split; [exact (at_state_eps _ _ _ (ELoan TShr l (ty_of v)) (state_updates_applies _ _ _ _ Hu) eq_refl) |].
    intros l' t' Hl; cnt_solve (ELoan TShr l' t') l' t'.
  - pose proof (push_abs_due [VShrBor lk (ty_of vk); VShrLoan l (sym_of (ty_of v))] o) as D.
    pose proof (push_abs_eps [VShrBor lk (ty_of vk); VShrLoan l (sym_of (ty_of v))] o) as E.
    simpl in D, E; rewrite sym_of_eps, ty_of_sym_of in D, E.
    split; [intros l' t'; cnt_solve (EBorrow TShr l' t') l' t' |].
    split; [cnt_solve (ELoan TShr l (ty_of v)) l (ty_of v) | intros l' t' Hl; cnt_solve (ELoan TShr l' t') l' t'].
Qed.

Lemma rv_evals_due o r v o' :
  rv_evals o r v o' ->
  exists Y, sub_shr (due o' ++ val_eps v) (due o ++ Y) /\
            (forall l t, In (EBorrow TShr l t) Y -> In (ELoan TShr l t) (state_eps o')) /\
            (forall l t, In (ELoan TShr l t) (state_eps o) -> In (ELoan TShr l t) (state_eps o')).
Proof.
  destruct 1 as [o op v o' H | o o' p v l Hrw _ Hnl _ | o o' p pi v l [Hpa Hfp] _ _ Hs].
  - destruct (op_evals_due _ _ _ _ H) as [S N]; exists []; split; [intros l t; rewrite app_nil_r; exact (S l t) | split; [intros l t [] |]].
    pose proof (op_evals_eps _ _ _ _ H); intros l t Hl; specialize (N TShr l t); cnt_solve (ELoan TShr l t) l t.
  - destruct (read_write_frame _ _ _ _ _ _ Hrw ltac:(discriminate)) as (dp & Hfp & Hu).
    pose proof (state_updates_frame _ _ _ _ _ _ _ Hu Hfp) as P; pose proof (state_updates_eps_at _ _ _ _ _ Hu Hfp) as Q.
    cbn [val_eps] in P, Q; pose proof (no_loans_eps _ Hnl) as N.
    exists []; split; [intros l' t'; cbn [val_eps]; cnt_solve (EBorrow TShr l' t') l' t' | split; [intros l' t' [] |]].
    intros l' t' Hl; specialize (N TShr l' t'); cnt_solve (ELoan TShr l' t') l' t'.
  - destruct (shr_borrow_due _ _ _ _ _ _ Hpa Hfp Hs) as (S & L & K); exists [EBorrow TShr l (ty_of v)].
    split; [intros l' t'; cbn [val_eps]; cnt_solve (EBorrow TShr l' t') l' t' |].
    split; [intros l' t' [E | []]; injection E as <- <-; exact L | exact K].
Qed.

Lemma assign_val_due o p v o' :
  assign_val_evals o p v o' -> sub_shr (due o') (due o ++ val_eps v) /\ Permutation (state_eps o') (state_eps o ++ val_eps v).
Proof.
  destruct 1 as [o v p vp o'' o''' Hrw _ ->].
  destruct (read_write_frame _ _ _ _ _ _ Hrw ltac:(discriminate)) as (dp & Hfp & Hu).
  pose proof (state_updates_frame _ _ _ _ _ _ _ Hu Hfp) as P; pose proof (state_updates_eps_at _ _ _ _ _ Hu Hfp) as Q.
  pose proof (push_anon_due vp o'') as D; pose proof (push_anon_eps vp o'') as E; destruct (owed_sub vp) as [r Hr].
  split; [intros l t; cnt_solve (EBorrow TShr l t) l t | perm_solve].
Qed.

Lemma assign_covered o p r o' : assign_evals o p r o' -> covered o -> covered o'.
Proof.
  destruct 1 as [o r v o1 p o' Hr Ha]; intro Hc.
  destruct (rv_evals_due _ _ _ _ Hr) as (Y & S & HY & L); destruct (assign_val_due _ _ _ _ Ha) as [S' P].
  refine (covered_step _ _ Y _ _ _ Hc).
  - intros l t; cnt_solve (EBorrow TShr l t) l t.
  - intros l t Hl; pose proof (HY l t Hl); cnt_solve (ELoan TShr l t) l t.
  - intros l t Hl _; apply L in Hl; cnt_solve (ELoan TShr l t) l t.
Qed.

Lemma exit_covered p o o' :
  exit_fn p (Finished RRet o) (Finished RUnit o') -> covered o -> covered o'.
Proof.
  inversion 1 as [| | p' v o_end o1 o2 Hpop Ha]; subst; intro Hc.
  destruct Hpop as [o0 fr v' vi vl Hfr _ _ _ _].
  destruct (assign_val_due _ _ _ _ Ha) as [S3 P3].
  destruct (owed_sub vi) as [ri Pi]; destruct (owed_sub vl) as [rl Pl].
  destruct o0 as [fr0 an0 ab0]; simpl in Hfr; subst fr0.
  rewrite ?due_parts, ?state_eps_parts in *; simpl in *.
  refine (covered_step _ _ [] _ _ _ Hc).
  - intros l t; rewrite ?due_parts, ?state_eps_parts in *; simpl in *; cnt_solve (EBorrow TShr l t) l t.
  - intros l t [].
  - intros l t Hl _; rewrite ?due_parts, ?state_eps_parts in *; simpl in *; cnt_solve (ELoan TShr l t) l t.
Qed.

Lemma call_entry_covered o o1 op v tloc tret :
  op_evals o op v o1 -> covered o ->
  covered {| frames := {| locv := bot_of tloc; inv := v; retv := bot_of tret |} :: frames o1;
             anons := anons o1; abs := abs o1 |}.
Proof.
  intros Hop Hc; destruct (op_evals_due _ _ _ _ Hop) as [S N]; pose proof (op_evals_eps _ _ _ _ Hop) as P.
  destruct o1 as [fr an ab]; simpl.
  refine (covered_step _ _ [] _ _ _ Hc); [| intros l t [] |]; rewrite !due_parts, !state_eps_parts in *; simpl; rewrite !bot_of_eps; simpl.
  - intros l t; cnt_solve (EBorrow TShr l t) l t.
  - intros l t Hl _; cnt_solve (ELoan TShr l t) l t.
Qed.

Lemma match_write_covered o o' p pi pi' v w l t0 t1 :
  read_at o p MImm pi v ->
  (v = VSymbolic (TSum t0 t1) /\ pi' = pi \/
   v = VShrLoan l (VSymbolic (TSum t0 t1)) /\ pi' = push_backf PiUnloan pi) ->
  (w = VLeft (sym_of t0) t1 \/ w = VRight t0 (sym_of t1)) ->
  state_updates pi' o w o' -> covered o -> covered o'.
Proof.
  intros [_ Hfp] Hv Hw Hu Hc.
  assert (Hx : fp_applies pi' o (VSymbolic (TSum t0 t1))).
  { destruct Hv as [[-> ->] | [-> ->]]; [exact Hfp | exact (fp_applies_unloan _ _ _ _ Hfp)]. }
  pose proof (state_updates_due _ _ _ _ _ Hu Hx) as P; pose proof (state_updates_eps_at _ _ _ _ _ Hu Hx) as Q.
  destruct (at_eps_sub pi' w) as [r Hr]; destruct (at_eps_sub pi' (VSymbolic (TSum t0 t1))) as [r' Hr'].
  assert (Ew : val_eps w = []) by (destruct Hw as [-> | ->]; simpl; apply sym_of_eps).
  rewrite Ew in *; cbn [val_eps] in *.
  refine (covered_step _ _ [] _ _ _ Hc);
    [intros l' t'; cnt_solve (EBorrow TShr l' t') l' t' | intros l' t' [] | intros l' t' Hl _; cnt_solve (ELoan TShr l' t') l' t'].
Qed.
