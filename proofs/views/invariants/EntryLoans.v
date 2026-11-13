(*! [shr_entries_have_loans] along views LLBC+ runs: the entries due a loan
    ([due]) are the endpoints of [Endpoints.v], except the entry of a
    full-view shared reference that is a whole anonymous value or abstraction
    element, and every step keeps a loan for each of them. *)

From Stdlib Require Import List Permutation Lia PeanoNat Relations.Relation_Operators.
Require Import Mechanization.semantics.views.combined.PlusSemantics.
Require Import Mechanization.proofs.views.spec.StateWF.
Require Import Mechanization.proofs.views.combined.PlusSemantics.
Require Import Mechanization.proofs.views.symbolic.operations.ValueOperations.
Require Import Mechanization.proofs.views.invariants.RefsFit.
Require Import Mechanization.proofs.views.invariants.LabelsTyped.
Require Import Mechanization.proofs.views.invariants.Endpoints.
Require Import Mechanization.proofs.views.invariants.TypingEval.
Require Import Mechanization.proofs.views.invariants.VanillaWF.
Require Import Mechanization.semantics.common.data.Base Mechanization.proofs.common.lib Mechanization.proofs.common.operations.CommonOperations.
Import ListNotations.

(** * Counting endpoints *)

Lemma cnt_other x y : x <> y -> cnt x [y] = 0.
Proof. intro H; unfold cnt; simpl; destruct (ep_eq_dec y x); [congruence | reflexivity]. Qed.

Lemma cnt_entry_loan k l k' l' : cnt (EEntry k l) [ELoan k' l'] = 0.
Proof. apply cnt_other; discriminate. Qed.

Lemma cnt_loan_entry k l k' l' : cnt (ELoan k l) [EEntry k' l'] = 0.
Proof. apply cnt_other; discriminate. Qed.

Lemma cnt_shr_mut l l' : cnt (EEntry TShr l) [EEntry TMut l'] = 0.
Proof. apply cnt_other; discriminate. Qed.

Lemma cnt_loan_shr_mut l l' : cnt (ELoan TShr l) [ELoan TMut l'] = 0.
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
  rewrite ?cnt_entry_loan, ?cnt_loan_entry, ?cnt_shr_mut, ?cnt_loan_shr_mut, ?cnt_same in *.

(** [B] holds every shared entry of [A]. *)
Definition sub_shr (A B : list endpoint) : Prop :=
  forall l, cnt (EEntry TShr l) A <= cnt (EEntry TShr l) B.

(** Settles a goal about the count of endpoint [x], label [l], from the
    permutations, memberships and count bounds in the context. *)
Ltac cnt_solve x l :=
  unfold sub_shr in *;
  repeat match goal with
    | H : forall l0 : loc, _ |- _ => specialize (H l)
    | H : @Permutation endpoint ?a ?b |- _ =>
        let H' := fresh in pose proof (proj1 (perm_cnt a b) H x) as H'; clear H
    | H : In ?e ?L |- _ => apply in_cnt in H
    | H : ~ In ?e ?L |- _ => rewrite in_cnt in H
    end;
  try apply in_cnt; cnt_norm; lia.

(** * The entries due a loan *)

Definition roots (bc : borrow_content) : list endpoint :=
  match bc with
  | SingleBorrow _ b => entry_eps (fun _ => []) b
  | DoubleBorrow b0 b1 => entry_eps (fun _ => []) b0 ++ entry_eps (fun _ => []) b1
  end.

Definition inner_eps (bc : borrow_content) : list endpoint :=
  match bc with
  | SingleBorrow _ b => val_eps (entry_content b)
  | DoubleBorrow b0 b1 => val_eps (entry_content b0) ++ val_eps (entry_content b1)
  end.

Lemma val_eps_borrow_split t bc : Permutation (val_eps (VBorrow t bc)) (roots bc ++ inner_eps bc).
Proof.
  destruct bc as [q b | b0 b1]; simpl; [rewrite entry_eps_split; reflexivity | rewrite !entry_eps_split; perm_solve].
Qed.

Definition owed (v : val) : list endpoint :=
  match v with
  | VBorrow _ (SingleBorrow q b) => match b, q with BShared _ _, VPEpsilon => [] | _, _ => val_eps v end
  | _ => val_eps v
  end.

Lemma owed_cases v :
  owed v = val_eps v \/ (owed v = [] /\ exists t l u, v = VBorrow t (SingleBorrow VPEpsilon (BShared l u))).
Proof.
  destruct v as [| a b | a t | t a | t | l t | l a | t [q [l a | l u | k] | b0 b1] | t | t]; try (left; reflexivity).
  destruct q; [right; split; [reflexivity | eauto] | left; reflexivity | left; reflexivity].
Qed.

Lemma owed_sub v : exists r, Permutation (val_eps v) (owed v ++ r).
Proof.
  destruct (owed_cases v) as [E | [E _]]; rewrite E; [exists []; rewrite app_nil_r; reflexivity | exists (val_eps v); reflexivity].
Qed.

Lemma owed_nil v : val_eps v = [] -> owed v = [].
Proof. intro E; destruct (owed_cases v) as [E' | [E' _]]; rewrite E'; [exact E | reflexivity]. Qed.

Lemma owed_borrow t q bc b :
  vp_applies q bc b ->
  val_eps (VBorrow t bc) = owed (VBorrow t bc) \/
  (owed (VBorrow t bc) = [] /\ val_eps (VBorrow t bc) = entry_eps (fun _ => []) b).
Proof.
  intro He; destruct (owed_cases (VBorrow t bc)) as [E | [E (t' & l & u & Ev)]]; [left; congruence | right].
  injection Ev as <- ->; inversion He; subst; split; reflexivity.
Qed.

Lemma owed_root s dp v x : dp_applies (s :: dp) v x -> owed v = val_eps v.
Proof.
  intro H; inversion H; subst; try reflexivity.
  match goal with He : vp_applies _ _ _ |- _ => inversion He; reflexivity end.
Qed.

Lemma owed_root_updates s dp v w v' : val_updates (s :: dp) v w v' -> owed v' = val_eps v'.
Proof.
  intro H; inversion H; subst; try reflexivity.
  match goal with Hb : borrow_updates _ _ _ _ |- _ => inversion Hb; reflexivity end.
Qed.

Definition due (o : state) : list endpoint :=
  flat_map val_eps (frame_vals o) ++ flat_map owed (anons o ++ concat (abs o)).

Definition covered (o : state) : Prop :=
  forall l, In (EEntry TShr l) (due o) -> In (ELoan TShr l) (state_eps o).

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
  intro l; destruct o as [fr an ab]; rewrite due_parts, state_eps_parts.
  assert (H : forall vs, cnt (EEntry TShr l) (flat_map owed vs) <= cnt (EEntry TShr l) (flat_map val_eps vs)).
  { induction vs as [| v vs IH]; simpl; [reflexivity |]; destruct (owed_sub v) as [r Hr]; cnt_solve (EEntry TShr l) l. }
  pose proof (H an); pose proof (H (concat ab)); cnt_norm; lia.
Qed.

(** * The field as a count *)

Lemma vp_inner q bc b :
  vp_applies q bc b -> exists r, Permutation (inner_eps bc) (val_eps (entry_content b) ++ r).
Proof.
  destruct 1; simpl; [exists []; rewrite app_nil_r; reflexivity | exists (val_eps (entry_content b1)); reflexivity |].
  exists (val_eps (entry_content b0)); apply Permutation_app_comm.
Qed.

Lemma owed_inner t q bc b : vp_applies q bc b -> exists r, Permutation (owed (VBorrow t bc)) (val_eps (entry_content b) ++ r).
Proof.
  intro He; destruct (owed_cases (VBorrow t bc)) as [E | [E (t' & l & u & Ev)]].
  - rewrite E; destruct (vp_inner _ _ _ He) as [r Hr]; pose proof (val_eps_borrow_split t bc); exists (roots bc ++ r); perm_solve.
  - injection Ev as <- ->; inversion He; subst; exists []; reflexivity.
Qed.

Lemma state_vals_split o w : In w (state_vals o) <-> In w (frame_vals o) \/ In w (anons o ++ concat (abs o)).
Proof. unfold state_vals, frame_vals; rewrite in_app_iff; reflexivity. Qed.

Lemma due_in l o :
  In (EEntry TShr l) (due o) <->
  exists w dp t bc, In w (state_vals o) /\ dp_applies dp w (VBorrow t bc) /\ has_shr_entry l (VBorrow t bc) /\
                    (In w (frame_vals o) \/ dp <> [] \/ forall u, bc <> SingleBorrow VPEpsilon (BShared l u)).
Proof.
  unfold due; rewrite in_app_iff, !in_flat_map; split.
  - intros [[w [Hw Hin]] | [w [Hw Hin]]].
    + destruct (eps_at _ _ Hin) as (dp & sv & Hd & Ha); destruct Ha as [l' t bc q u He].
      exists w, dp, t, bc; repeat split; [apply state_vals_split; left; exact Hw | exact Hd | econstructor; exact He | left; exact Hw].
    + destruct (owed_cases w) as [E | [E _]]; rewrite E in Hin; [| destruct Hin].
      destruct (eps_at _ _ Hin) as (dp & sv & Hd & Ha); destruct Ha as [l' t bc q u He].
      exists w, dp, t, bc; repeat split; [apply state_vals_split; right; exact Hw | exact Hd | econstructor; exact He |].
      right; destruct dp as [| s dp]; [right | left; discriminate].
      inversion Hd; subst; intros u' ->; discriminate E.
  - intros (w & dp & t & bc & Hw & Hd & He & Hs).
    assert (Hhere : In (EEntry TShr l) (val_eps (VBorrow t bc))) by exact (ep_at_here (EEntry TShr l) _ He).
    apply state_vals_split in Hw as [Hf | Ha]; [left; exists w; split; [exact Hf | exact (eps_of_dp _ _ _ _ Hd Hhere)] |].
    destruct Hs as [Hf | Hs]; [left; exists w; split; [exact Hf | exact (eps_of_dp _ _ _ _ Hd Hhere)] |].
    right; exists w; split; [exact Ha |].
    destruct (owed_cases w) as [E | [_ (t' & l' & u & ->)]]; [rewrite E; exact (eps_of_dp _ _ _ _ Hd Hhere) |].
    exfalso; inversion Hd; subst.
    + destruct Hs as [Hs | Hs]; [exact (Hs eq_refl) |].
      inversion He; subst; match goal with Hv : vp_applies _ _ (BShared _ _) |- _ => inversion Hv; subst end.
      exact (Hs _ eq_refl).
    + match goal with Hv : vp_applies _ _ (BMut _ _) |- _ => inversion Hv end.
Qed.

Lemma shr_loan_eps l o : In (ELoan TShr l) (state_eps o) <-> state_contains_shr_loan l o.
Proof.
  split.
  - intro H; destruct (state_eps_at _ _ H) as (fp & sv & Hf & Ha); exact (SCSL _ _ _ _ Hf Ha).
  - inversion 1 as [? ? fp v Hf Hl]; subst; exact (at_state_eps _ _ _ (ELoan TShr l) Hf Hl).
Qed.

Lemma covered_iff o : covered o <-> shr_entries_have_loans o.
Proof.
  split.
  - intros H w dp t bc l Hw Hd He.
    destruct (in_dec ep_eq_dec (ELoan TShr l) (state_eps o)) as [Hl | Hl]; [left; apply shr_loan_eps; exact Hl | right].
    assert (Hn : ~ (In w (frame_vals o) \/ dp <> [] \/ forall u, bc <> SingleBorrow VPEpsilon (BShared l u)))
      by (intro Hs; apply Hl, H, due_in; exists w, dp, t, bc; auto).
    split; [intro Hf; exact (Hn (or_introl Hf)) |].
    destruct dp as [| s dp]; [split; [reflexivity |] | exfalso; apply Hn; right; left; discriminate].
    inversion He; subst; match goal with Hv : vp_applies _ _ (BShared _ _) |- _ => inversion Hv; subst end;
      [destruct q; [eexists; reflexivity | |] | |]; exfalso; apply Hn; right; right; intros u' E; discriminate E.
  - intros H l Hin; apply due_in in Hin as (w & dp & t & bc & Hw & Hd & He & Hs).
    destruct (H w dp t bc l Hw Hd He) as [Hl | (Hf & -> & u & ->)]; [apply shr_loan_eps; exact Hl |].
    exfalso; destruct Hs as [Hs | [Hs | Hs]]; [exact (Hf Hs) | exact (Hs eq_refl) | exact (Hs u eq_refl)].
Qed.

(** * The step *)

(** [Y] holds the shared entries [o'] owes beyond those of [o]. *)
Lemma covered_step o o' Y :
  sub_shr (due o') (due o ++ Y) ->
  (forall l, In (EEntry TShr l) Y -> In (ELoan TShr l) (state_eps o')) ->
  (forall l, In (ELoan TShr l) (state_eps o) -> In (EEntry TShr l) (due o') -> In (ELoan TShr l) (state_eps o')) ->
  covered o -> covered o'.
Proof.
  intros Hs HY Hk Hc l Hin.
  assert (H : In (EEntry TShr l) (due o) \/ In (EEntry TShr l) Y).
  { rewrite !in_cnt; specialize (Hs l); apply in_cnt in Hin; rewrite cnt_app in Hs; lia. }
  destruct H as [H | H]; [exact (Hk l (Hc l H) Hin) | exact (HY l H)].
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

Lemma at_eps_unloan fp l v l' : cnt (EEntry TShr l') (at_eps fp v) <= cnt (EEntry TShr l') (at_eps fp (VShrLoan l v)).
Proof.
  destruct (owed_sub v) as [r Hr].
  destruct fp as [[n x | n | r' i] [| s dp]]; unfold at_eps; cbn [fst snd at_dp owed val_eps]; cnt_solve (EEntry TShr l') l'.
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

Lemma fea_due fea o b : fea_applies fea o b -> exists r, Permutation (due o) (val_eps (entry_content b) ++ r).
Proof.
  intro H; destruct (fea_applies_inv _ _ _ H) as (t & bc & Hf & He).
  destruct (fp_due _ _ _ Hf) as [r Hr]; destruct (owed_at (fea_path fea) (VBorrow t bc)) as [r' Hr'].
  destruct (owed_inner t _ _ _ He) as [r'' Hr'']; exists (r'' ++ r' ++ r); perm_solve.
Qed.

(** * Writes *)

Lemma at_eps_entry fp t q bc b b' bc' :
  vp_applies q bc b -> borrow_updates q bc b' bc' ->
  sub_shr (at_eps fp (VBorrow t bc') ++ val_eps (entry_content b)) (at_eps fp (VBorrow t bc) ++ entry_eps val_eps b').
Proof.
  intros He Hu; pose proof (borrow_updates_eps _ _ _ _ _ He Hu) as Hc.
  rewrite <- (val_eps_borrow t bc), <- (val_eps_borrow t bc'), (entry_eps_split b) in Hc.
  destruct (at_eps_cases fp) as [E0 | E0]; rewrite !E0; [intro l; cnt_solve (EEntry TShr l) l |].
  destruct (owed_sub (VBorrow t bc')) as [r Hr].
  destruct (owed_borrow t _ _ _ He) as [E | [E E']]; [rewrite E in Hc | rewrite E; rewrite E' in Hc]; intro l; cnt_solve (EEntry TShr l) l.
Qed.

Lemma val_updates_owed dp v w v' x :
  val_updates dp v w v' -> dp_applies dp v x -> Permutation (owed v' ++ at_dp dp x) (owed v ++ at_dp dp w).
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
  intro Hu; destruct (state_updates_eps _ _ _ _ Hu) as (x & Hx & _).
  pose proof (state_updates_due _ _ _ _ _ Hu Hx); destruct (at_eps_sub fp w) as [r Hr].
  intro l; cnt_solve (EEntry TShr l) l.
Qed.

Lemma state_updates_entry_sub fea o b b' o' :
  state_updates_entry fea o b' o' -> fea_applies fea o b ->
  sub_shr (due o' ++ val_eps (entry_content b)) (due o ++ entry_eps val_eps b').
Proof.
  intros Hu Hb; destruct (state_updates_entry_inv _ _ _ _ Hu) as (t & bc & bc' & Hf & Hbu & Hs).
  destruct (fea_applies_inv _ _ _ Hb) as (t0 & bc0 & Hf0 & He).
  pose proof (fp_applies_det _ _ _ _ Hf Hf0) as E; injection E as <- <-.
  pose proof (state_updates_due _ _ _ _ _ Hs Hf) as Hp.
  pose proof (at_eps_entry (fea_path fea) t _ _ _ _ _ He Hbu) as Ha.
  intro l; cnt_solve (EEntry TShr l) l.
Qed.

Lemma give_back_sub fp o v o' x :
  give_back fp x o v o' -> sub_shr (due o' ++ at_eps fp x) (due o ++ at_eps fp v).
Proof.
  destruct 1 as [fp x o v o' _ Hx Hu | v e FR an ahd ahd' atl abtl Hnl].
  - pose proof (state_updates_due _ _ _ _ _ Hu Hx); intro l; cnt_solve (EEntry TShr l) l.
  - destruct (at_eps_sub (InAbs (length ahd) (length ahd'), []) v) as [r Hr]; rewrite (no_locs_eps _ Hnl) in Hr.
    rewrite !due_parts, !concat_app; simpl; rewrite !flat_map_app; simpl.
    unfold at_eps in *; cbn [fst snd at_dp] in *; intro l; cnt_solve (EEntry TShr l) l.
Qed.

(** * Reorganisations and refinement steps *)

Lemma end_shr_loan_covered l v pi o o' :
  (forall l', In (EEntry TShr l') (due o') -> l' <> l) ->
  give_back pi (VShrLoan l v) o v o' -> covered o -> covered o'.
Proof.
  intros Hno Hg Hc; pose proof (give_back_applies _ _ _ _ _ Hg) as Hf.
  destruct (fp_due _ _ _ Hf) as [r Hr].
  pose proof (give_back_sub _ _ _ _ _ Hg) as Hs; pose proof (give_back_eps _ _ _ _ _ Hg) as Hp; simpl in Hp.
  assert (Hd : sub_shr (due o') (due o ++ []))
    by (pose proof (at_eps_unloan pi l v); intro l'; cnt_solve (EEntry TShr l') l').
  refine (covered_step _ _ [] Hd _ _ Hc); [intros l' [] |].
  intros l' Hl Hd'; destruct (Nat.eq_dec l' l) as [-> | Hne]; [exfalso; exact (Hno _ Hd' eq_refl) |].
  pose proof (cnt_other (ELoan TShr l') (ELoan TShr l) ltac:(congruence)); cnt_solve (ELoan TShr l') l'.
Qed.

Lemma end_abstraction_due a res : end_abstraction a res -> forall l, cnt (EEntry TShr l) (flat_map owed res) = 0.
Proof.
  induction 1 as [| e e' a res He _ IH]; intro l; cbn [flat_map]; [apply cnt_nil |]; rewrite cnt_app, IH.
  destruct He as [t b b' Hb]; destruct Hb; cbn [owed val_eps entry_eps]; rewrite ?sym_of_eps; cnt_norm; reflexivity.
Qed.

Lemma env_reorg_covered o o' : env_reorg o o' -> covered o -> covered o'.
Proof.
  intros H Hc; destruct H.
  (* ReorgEndShrLoan *)
  - refine (end_shr_loan_covered _ _ _ _ _ _ H0 Hc).
    intros l' Hd E; subst l'; apply H; apply state_shared_borrow_ep.
    pose proof (give_back_sub _ _ _ _ _ H0); destruct (fp_due _ _ _ (give_back_applies _ _ _ _ _ H0)) as [r Hr].
    pose proof (at_eps_unloan pi l v); pose proof (due_eps o); cnt_solve (EEntry TShr l) l.
  (* ReorgEndShrEntry *)
  - refine (covered_step _ _ [] _ _ _ Hc); [| intros l' [] |].
    + pose proof (state_updates_entry_sub _ _ _ _ _ H3 H1); simpl in *; intro l'; cnt_solve (EEntry TShr l') l'.
    + pose proof (state_updates_entry_eps_at _ _ _ _ _ H3 H1); simpl in *; intros l' Hl _; cnt_solve (ELoan TShr l') l'.
  (* ReorgEndMutEntry *)
  - pose proof (state_updates_entry_sub _ _ _ _ _ H3 H1) as S2; pose proof (state_updates_entry_eps_at _ _ _ _ _ H3 H1) as P2.
    pose proof (give_back_sub _ _ _ _ _ H4) as S1; pose proof (give_back_eps _ _ _ _ _ H4) as P1.
    destruct (fea_due _ _ _ H1) as [r Hr]; destruct (at_eps_sub owner v) as [r' Hr']; simpl in *.
    refine (covered_step _ _ [] _ _ _ Hc); [| intros l' [] |].
    + intro l'; cnt_solve (EEntry TShr l') l'.
    + intros l' Hl _; cnt_solve (ELoan TShr l') l'.
  (* ReorgDropDead *)
  - refine (covered_step _ _ [] _ _ _ Hc); [| intros l' [] |].
    + pose proof (state_updates_sub _ _ _ _ H1); rewrite bot_of_eps, app_nil_r in *; exact H2.
    + pose proof (state_updates_eps_at _ _ _ _ _ H1 H); rewrite (all_dead_eps _ _ H0), bot_of_eps in *.
      intros l' Hl _; cnt_solve (ELoan TShr l') l'.
  (* ReorgEndAbstraction *)
  - refine (covered_step _ _ [] _ _ _ Hc); [| intros l' [] |].
    + pose proof (end_abstraction_due _ _ H); rewrite !due_parts, !concat_app, !flat_map_app; simpl; rewrite ?flat_map_app.
      intro l'; cnt_solve (EEntry TShr l') l'.
    + rewrite !state_eps_parts, !concat_app, !flat_map_app, (end_abstraction_eps _ _ H); simpl;
        rewrite ?app_nil_r, ?flat_map_app; intros l' Hl _; cnt_solve (ELoan TShr l') l'.
Qed.

Lemma to_abs_due : forall v a, to_abs v a -> forall l, cnt (EEntry TShr l) (flat_map owed (concat a)) = 0.
Proof.
  apply (to_abs_mut (fun v a _ => forall l, cnt (EEntry TShr l) (flat_map owed (concat a)) = 0)
           (fun b a _ => forall l, cnt (EEntry TShr l) (flat_map owed (concat a)) = 0)
           (fun bc a _ => forall l, cnt (EEntry TShr l) (flat_map owed (concat a)) = 0)); simpl.
  - reflexivity.
  - intros v v' t a _ _ IH; exact IH.
  - reflexivity.
  - intros l v Hn l'; rewrite (no_locs_eps _ Hn); reflexivity.
  - intros vl al vr ar _ IHl _ IHr l; rewrite concat_app, flat_map_app; cnt_norm; rewrite IHl, IHr; reflexivity.
  - intros t bc a _ IH; exact IH.
  - reflexivity.
  - intros l v va _ _ _ IH l'; rewrite app_nil_r; simpl; exact (IH l').
  - reflexivity.
  - intros q b a _ IH; exact IH.
  - intros b0 b1 a0 a1 _ IH0 _ IH1 l; rewrite concat_app, flat_map_app; cnt_norm; rewrite IH0, IH1; reflexivity.
Qed.

Lemma merge_abs_due a0 a1 a :
  merge_abs a0 a1 a -> sub_shr (flat_map owed a) (flat_map owed a0 ++ flat_map owed a1).
Proof.
  induction 1 as [a0 a1 | l t a0 a1 a _ IH | l v t a0 a1 a _ _ IH]; intro l'; simpl.
  - rewrite flat_map_app; reflexivity.
  - specialize (IH l'); cnt_norm; lia.
  - specialize (IH l'); cnt_norm; lia.
Qed.

Lemma relabel_owed l0 l1 v : owed (relabel_val l0 l1 v) = map (ren_ep l0 l1) (owed v).
Proof.
  destruct (owed_cases v) as [E | [E (t & l & u & ->)]]; [rewrite E, <- relabel_eps | reflexivity].
  destruct v as [| a b | a t | t a | t | l t | l a | t [q [l a | l u | k] | b0 b1] | t | t]; try reflexivity.
  destruct q; [simpl in E; discriminate E | reflexivity | reflexivity].
Qed.

Lemma flat_map_relabel l0 l1 (f : val -> list endpoint) (Hf : forall v, f (relabel_val l0 l1 v) = map (ren_ep l0 l1) (f v)) L :
  flat_map f (map (relabel_val l0 l1) L) = map (ren_ep l0 l1) (flat_map f L).
Proof. induction L as [| v L IH]; simpl; [reflexivity | rewrite Hf, IH, map_app; reflexivity]. Qed.

Lemma frame_vals_relabel l0 l1 o : frame_vals (relabel_state l0 l1 o) = map (relabel_val l0 l1) (frame_vals o).
Proof.
  unfold frame_vals, relabel_state; simpl; induction (frames o) as [| f fr IH]; simpl; [reflexivity | rewrite IH; reflexivity].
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
  intros Hc l Hin; rewrite relabel_state_due in Hin; rewrite relabel_state_eps.
  apply in_map_iff in Hin as [e [E He]]; destruct e as [k m | [|] m]; simpl in E; try discriminate; injection E as <-.
  apply in_map_iff; exists (ELoan TShr m); split; [reflexivity | exact (Hc m He)].
Qed.

Lemma replace_entries_at_sub feas olds news o o' :
  replace_entries_at feas olds news o o' -> sub_shr (due o') (due o ++ flat_map (entry_eps val_eps) news).
Proof.
  induction 1 as [o | feas bs bs' fea b b' o o' o'' _ IH Hb Hu]; [intro l; rewrite app_nil_r; reflexivity |].
  pose proof (state_updates_entry_sub _ _ _ _ _ Hu Hb); simpl; intro l; cnt_solve (EEntry TShr l) l.
Qed.

Lemma cnt_repeat_loan_entry k l k' l' n : cnt (ELoan k l) (repeat (EEntry k' l') n) = 0.
Proof. apply count_occ_repeat_neq; discriminate. Qed.

Lemma le1_covered o o' : le1 o o' -> covered o -> covered o'.
Proof.
  intros H Hc; destruct H.
  (* LeToAbs *)
  - refine (covered_step _ _ [] _ _ _ Hc); [| intros l' [] |].
    + pose proof (to_abs_due _ _ H); rewrite !due_parts, concat_app, flat_map_app; simpl; intro l'; cnt_solve (EEntry TShr l') l'.
    + pose proof (to_abs_eps _ _ H); rewrite !state_eps_parts, concat_app, flat_map_app; simpl; intros l' Hl _; cnt_solve (ELoan TShr l') l'.
  (* LeToSymbolic *)
  - refine (covered_step _ _ [] _ _ _ Hc); [| intros l' [] |].
    + pose proof (state_updates_sub _ _ _ _ H0); simpl in *; rewrite app_nil_r in *; assumption.
    + pose proof (state_updates_eps_at _ _ _ _ _ H0 H); rewrite (no_locs_eps _ H1) in *; intros l' Hl _; cnt_solve (ELoan TShr l') l'.
  (* LeMoveValue *)
  - refine (covered_step _ _ [] _ _ _ Hc); [| intros l' [] |].
    + pose proof (push_anon_due v ob) as D; pose proof (state_updates_due _ _ _ _ _ H0 H) as P.
      destruct (at_eps_sub fp (VBot (ty_of v))) as [r Hr]; cbn [val_eps] in Hr.
      destruct (fp_due _ _ _ H) as [r' Hr']; destruct (owed_at fp v) as [r'' Hr'']; intro l'; cnt_solve (EEntry TShr l') l'.
    + pose proof (push_anon_eps v ob) as E; pose proof (state_updates_eps_at _ _ _ _ _ H0 H) as P; cbn [val_eps] in P.
      intros l' Hl _; cnt_solve (ELoan TShr l') l'.
  (* LeMoveEntry *)
  - pose proof (state_updates_entry_sub _ _ _ _ _ H2 H1) as S; pose proof (state_updates_entry_eps_at _ _ _ _ _ H2 H1) as P.
    pose proof (push_anon_due (VBorrow (ty_of v) (SingleBorrow VPEpsilon (BMut l v))) o') as D.
    pose proof (push_anon_eps (VBorrow (ty_of v) (SingleBorrow VPEpsilon (BMut l v))) o') as E.
    simpl in *.
    refine (covered_step _ _ [] _ _ _ Hc); [| intros l' [] |].
    + intro l'; cnt_solve (EEntry TShr l') l'.
    + intros l' Hl _; cnt_solve (ELoan TShr l') l'.
  (* LeMergeAbs *)
  - destruct (merge_abs_eps _ _ _ H) as (X & HX & HXl & _); pose proof (merge_abs_due _ _ _ H).
    refine (covered_step _ _ [] _ _ _ Hc); [| intros l' [] |].
    + rewrite !due_parts; simpl; rewrite !flat_map_app; intro l'; cnt_solve (EEntry TShr l') l'.
    + rewrite !state_eps_parts; simpl; rewrite !flat_map_app.
      intros l' Hl _; specialize (HXl l'); cnt_solve (ELoan TShr l') l'.
  (* LeReborrowMutBorrow *)
  - pose proof (state_updates_entry_sub _ _ _ _ _ H1 H0) as S; pose proof (state_updates_entry_eps_at _ _ _ _ _ H1 H0) as P.
    destruct (fea_due _ _ _ H0) as [r Hr]; simpl in *.
    pose proof (push_anon_due (VBorrow (ty_of v) (SingleBorrow VPEpsilon (BMut l0 (VMutLoan l1 (ty_of v))))) ob1) as D.
    pose proof (push_anon_eps (VBorrow (ty_of v) (SingleBorrow VPEpsilon (BMut l0 (VMutLoan l1 (ty_of v))))) ob1) as E.
    simpl in D, E.
    refine (covered_step _ _ [] _ _ _ Hc); [| intros l' [] |].
    + intro l'; cnt_solve (EEntry TShr l') l'.
    + intros l' Hl _; cnt_solve (ELoan TShr l') l'.
  (* LeEndSharedLoan *)
  - refine (end_shr_loan_covered _ _ _ _ _ _ H0 Hc).
    intros l' Hd E; subst l'; apply H1.
    assert (Hin : In (EEntry TShr l) (state_eps o')) by (pose proof (due_eps o'); cnt_solve (EEntry TShr l) l).
    destruct (state_eps_at _ _ Hin) as (fp' & sv & Hf & Ha); exact (SCL _ _ _ _ Hf (ep_at_loc _ _ Ha)).
  (* LeReborrowSharedBorrow *)
  - destruct H4 as [feas Hr]; pose proof (replace_entries_at_eps _ _ _ _ _ Hr) as P; rewrite !repeat_shr_eps in P.
    pose proof (replace_entries_at_sub _ _ _ _ _ Hr) as S; rewrite repeat_shr_eps in S.
    pose proof (push_abs_due [VBorrow (ty_of v) (SingleBorrow VPEpsilon (BShared l0 (ty_of v))); VShrLoan l1 (strip_outer_loans v)] o') as D.
    pose proof (push_abs_eps [VBorrow (ty_of v) (SingleBorrow VPEpsilon (BShared l0 (ty_of v))); VShrLoan l1 (strip_outer_loans v)] o') as E.
    simpl in D, E; rewrite strip_outer_loans_eps in D, E by assumption.
    pose proof (cnt_repeat_loan_entry TShr) as R0; pose proof (cnt_repeat_loan_entry TShr) as R1.
    refine (covered_step _ _ (repeat (EEntry TShr l1) n) _ _ _ Hc).
    + intro l'; cnt_solve (EEntry TShr l') l'.
    + intros l' Hin; apply repeat_spec in Hin; injection Hin as ->; cnt_solve (ELoan TShr l1) l1.
    + intros l' Hl _; specialize (R0 l' TShr l0 n); specialize (R1 l' TShr l1 n); cnt_solve (ELoan TShr l') l'.
  (* LePermAbs *)
  - refine (covered_step _ _ [] _ _ _ Hc); [| intros l' [] |].
    + rewrite !due_parts; pose proof (Permutation_flat_map owed (concat_perm _ _ H)); intro l'; cnt_solve (EEntry TShr l') l'.
    + rewrite !state_eps_parts; pose proof (Permutation_flat_map val_eps (concat_perm _ _ H)); intros l' Hl _; cnt_solve (ELoan TShr l') l'.
  (* LePermInAbs *)
  - refine (covered_step _ _ [] _ _ _ Hc); [| intros l' [] |].
    + rewrite !due_parts; simpl; rewrite !flat_map_app; pose proof (Permutation_flat_map owed H); intro l'; cnt_solve (EEntry TShr l') l'.
    + rewrite !state_eps_parts; simpl; rewrite !flat_map_app; pose proof (Permutation_flat_map val_eps H); intros l' Hl _; cnt_solve (ELoan TShr l') l'.
  (* LePermAnons *)
  - refine (covered_step _ _ [] _ _ _ Hc); [| intros l' [] |].
    + rewrite !due_parts; pose proof (Permutation_flat_map owed H); intro l'; cnt_solve (EEntry TShr l') l'.
    + rewrite !state_eps_parts; pose proof (Permutation_flat_map val_eps H); intros l' Hl _; cnt_solve (ELoan TShr l') l'.
  (* LeAbsDropCoveredBorrow *)
  - refine (covered_step _ _ [] _ _ _ Hc); [| intros l' [] |].
    + rewrite !due_parts; simpl; rewrite !flat_map_app; simpl; intro l'; cnt_solve (EEntry TShr l') l'.
    + rewrite !state_eps_parts; simpl; rewrite !flat_map_app; simpl; intros l' Hl _; cnt_solve (ELoan TShr l') l'.
  (* LeEmptyAbs *)
  - exact Hc.
  (* LeAnonValue *)
  - refine (covered_step _ _ [] _ _ _ Hc); [| intros l' [] |].
    + pose proof (push_anon_due (bot_of t) o); rewrite (owed_nil _ (bot_of_eps t)) in *; intro l'; cnt_solve (EEntry TShr l') l'.
    + pose proof (push_anon_eps (bot_of t) o); rewrite bot_of_eps in *; intros l' Hl _; cnt_solve (ELoan TShr l') l'.
  (* LeAnonDead *)
  - match goal with E : all_dead ?bc = true |- context [VBorrow ?t ?bc] =>
      refine (covered_step _ _ [] _ _ _ Hc); [| intros l' [] |];
      [ pose proof (push_anon_due (VBorrow t bc) o); rewrite (owed_nil _ (all_dead_eps _ _ E)) in *; intro l'; cnt_solve (EEntry TShr l') l'
      | pose proof (push_anon_eps (VBorrow t bc) o); rewrite (all_dead_eps _ _ E) in *; intros l' Hl _; cnt_solve (ELoan TShr l') l' ] end.
  (* LeFreshSharedBorrow *)
  - refine (covered_step _ _ [] _ _ _ Hc); [| intros l' [] |].
    + pose proof (push_anon_due (VBorrow (ty_of v) (SingleBorrow VPEpsilon (BShared l (ty_of v)))) o); simpl in *; intro l'; cnt_solve (EEntry TShr l') l'.
    + pose proof (push_anon_eps (VBorrow (ty_of v) (SingleBorrow VPEpsilon (BShared l (ty_of v)))) o); simpl in *; intros l' Hl _; cnt_solve (ELoan TShr l') l'.
  (* LeRename *)
  - exact (relabel_covered _ _ _ Hc).
Qed.

(** * Statements *)

Lemma no_loans_eps v : no_loans v -> forall k l, cnt (ELoan k l) (val_eps v) = 0.
Proof.
  intros [Hm Hs] k l; apply cnt_not_in; intro Hin.
  destruct (eps_at _ _ Hin) as (dp & sv & Hd & Ha); destruct k; simpl in Ha.
  - destruct Ha as [t ->]; apply Hm; exists dp, l, t; exact Hd.
  - inversion Ha; subst; apply Hs; eexists _, _, _; exact Hd.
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

Lemma fp_due_frame n y dp o x : fp_applies (Inframes n y, dp) o x -> sub_shr (val_eps x) (flat_map val_eps (frame_vals o)).
Proof.
  intros [b [Hg Hd]]; simpl in Hg; destruct (nth_error (frames o) n) as [f |] eqn:E; [| discriminate]; injection Hg as <-.
  assert (Hin : In (frame_get y f) (frame_vals o)).
  { unfold frame_vals; apply in_flat_map; exists f; split; [exact (nth_error_In _ _ E) | destruct y; simpl; auto]. }
  destruct (flat_map_in_perm val_eps _ _ Hin) as [r Hr]; destruct (dp_eps _ _ _ Hd) as [r' Hr']; intro l; cnt_solve (EEntry TShr l) l.
Qed.

Lemma op_evals_due o op v o' :
  op_evals o op v o' -> sub_shr (due o' ++ val_eps v) (due o) /\ (forall k l, cnt (ELoan k l) (val_eps v) = 0).
Proof.
  induction 1 as [o o' p v Hrw _ Hnl | o0 o1 o2 op0 op1 v0 v1 _ [IH0 N0] _ [IH1 N1] | o o' op v t _ [IH N]
                 | o o' op v t _ [IH N] | o].
  - destruct (read_write_frame _ _ _ _ _ _ Hrw ltac:(discriminate)) as (dp & Hfp & Hu).
    pose proof (state_updates_frame _ _ _ _ _ _ _ Hu Hfp) as P; rewrite bot_of_eps in P.
    split; [intro l; cnt_solve (EEntry TShr l) l | exact (no_loans_eps _ Hnl)].
  - split; [intro l; cbn [val_eps]; cnt_solve (EEntry TShr l) l |].
    intros k l; cbn [val_eps]; rewrite cnt_app, (N0 k l), (N1 k l); reflexivity.
  - cbn [val_eps]; exact (conj IH N).
  - cbn [val_eps]; exact (conj IH N).
  - split; [intro l; cbn [val_eps]; rewrite app_nil_r; reflexivity | reflexivity].
Qed.

Lemma pa_not_anon_root o pi w p k pi' :
  place_address_aux o pi w p k pi' ->
  (exists n x, fst pi = Inframes n x) \/ snd pi <> [] \/ (fp_applies pi o w /\ exists l u, w = VShrLoan l u) ->
  (exists n x, fst pi' = Inframes n x) \/ snd pi' <> [] \/ exists l u, fp_applies pi' o (VShrLoan l u).
Proof.
  induction 1 as [o pi v k | o pi v t p k pi' _ IH | o pi v t p k pi' _ IH | o pi v0 v1 p k pi' _ IH
                 | o pi v0 v1 p k pi' _ IH | o pi v p l pi' _ _ IH | o pi t bc q l v p k pi' _ _ _ IH
                 | o pi pi' t bc q l u v p pi'' _ Hf _ IH]; intro H.
  1: destruct H as [H | [H | [Hf (l & u & ->)]]]; [left | right; left | right; right; exists l, u]; assumption.
  7: { apply IH; right; right; split; [exact Hf | eauto]. }
  all: apply IH; right; left; unfold push_backf, push_back; simpl; intro E; apply app_eq_nil in E as [_ E]; discriminate E.
Qed.

Lemma at_eps_loan pi l v :
  (exists n x, fst pi = Inframes n x) \/ snd pi <> [] -> at_eps pi (VShrLoan l v) = ELoan TShr l :: at_eps pi v.
Proof.
  destruct pi as [[n x | n | r i] [| s dp]]; unfold at_eps; cbn [fst snd at_dp]; try reflexivity;
    intros [(n' & x' & E) | E]; try discriminate E; contradiction.
Qed.

Lemma borrow_at_due o p k b o' :
  borrow_at o p k b o' ->
  sub_shr (due o' ++ val_eps (entry_content b)) (due o) /\
  (forall l, In (EEntry TShr l) (entry_eps (fun _ => []) b) -> In (ELoan TShr l) (state_eps o')) /\
  sub_shr (val_eps (entry_content b)) (flat_map val_eps (frame_vals o)) /\
  (forall k l, cnt (ELoan k l) (val_eps (entry_content b)) = 0) /\
  (forall l, In (ELoan TShr l) (state_eps o) -> In (ELoan TShr l) (state_eps o')).
Proof.
  destruct 1 as [o o' p v l Hrw _ Hnl _ | o o' p pi v l [[bigv [_ Hpa]] Hfp] _ _ Hs]; cbn [entry_content entry_eps].
  - destruct (read_write_frame _ _ _ _ _ _ Hrw ltac:(discriminate)) as (dp & Hfp & Hu).
    pose proof (state_updates_frame _ _ _ _ _ _ _ Hu Hfp) as P; cbn [val_eps] in P.
    pose proof (state_updates_eps_at _ _ _ _ _ Hu Hfp) as Q; cbn [val_eps] in Q.
    pose proof (no_loans_eps _ Hnl) as N; pose proof (fp_due_frame _ _ _ _ _ Hfp) as F.
    split; [intro l'; cnt_solve (EEntry TShr l') l' |].
    split; [intros l' [E | []]; discriminate |].
    split; [exact F |]; split; [exact N |].
    intros l' Hl; specialize (N TShr l'); cnt_solve (ELoan TShr l') l'.
  - destruct Hs as [pi l0 v0 o | pi v l o o' Hna Hnl _ Hu | pi v l o r i dp2 lk vk _ _ _ _ Hk]; cbn [val_eps].
    + split; [intro l'; rewrite app_nil_r; reflexivity |].
      split; [intros l' [E | []]; injection E as <-; exact (at_state_eps _ _ _ (ELoan TShr l0) Hfp ltac:(constructor)) |].
      split; [intro l'; cnt_norm; lia |]; split; [reflexivity | intros l' Hl; exact Hl].
    + pose proof (state_updates_due _ _ _ _ _ Hu Hfp) as P; pose proof (state_updates_eps_at _ _ _ _ _ Hu Hfp) as Q.
      cbn [val_eps] in Q.
      assert (Hr : (exists n x, fst pi = Inframes n x) \/ snd pi <> []).
      { destruct (pa_not_anon_root _ _ _ _ _ _ Hpa (or_introl (ex_intro _ 0 (ex_intro _ (snd p) eq_refl)))) as [H | [H | (l1 & u & H)]]; [left; exact H | right; exact H |].
        exfalso; exact (Hnl _ _ (fp_applies_det _ _ _ _ Hfp H)). }
      rewrite (at_eps_loan _ l v Hr) in P.
      assert (S : sub_shr (due o' ++ []) (due o)) by (intro l'; cnt_solve (EEntry TShr l') l').
      split; [exact S |].
      split; [intros l' [E' | []]; injection E' as <-;
              exact (at_state_eps _ _ _ (ELoan TShr l) (state_updates_applies _ _ _ _ Hu) ltac:(constructor)) |].
      split; [intro l'; cnt_norm; lia |]; split; [reflexivity | intros l' Hl; cnt_solve (ELoan TShr l') l'].
    + pose proof (push_abs_due [VBorrow (ty_of vk) (SingleBorrow VPEpsilon (BShared lk (ty_of vk))); VShrLoan l (sym_of (ty_of v))] o) as D.
      pose proof (push_abs_eps [VBorrow (ty_of vk) (SingleBorrow VPEpsilon (BShared lk (ty_of vk))); VShrLoan l (sym_of (ty_of v))] o) as E.
      simpl in D, E; rewrite sym_of_eps in D, E.
      split; [intro l'; cnt_solve (EEntry TShr l') l' |].
      split; [intros l' [E' | []]; injection E' as <-; cnt_solve (ELoan TShr l) l |].
      split; [intro l'; cnt_norm; lia |]; split; [reflexivity | intros l' Hl; cnt_solve (ELoan TShr l') l'].
Qed.

Lemma borrow_evals_due o p V bc o' :
  borrow_evals o p V bc o' ->
  sub_shr (due o' ++ inner_eps bc) (due o) /\
  (forall l, In (EEntry TShr l) (roots bc) -> In (ELoan TShr l) (state_eps o')) /\
  (forall l, In (ELoan TShr l) (state_eps o) -> In (ELoan TShr l) (state_eps o')).
Proof.
  destruct 1 as [o o' p q k b H | o0 o1 o2 p k0 k1 b0 b1 H0 H1]; simpl.
  - destruct (borrow_at_due _ _ _ _ _ H) as (S & R & _ & _ & L).
    split; [intro l; cnt_solve (EEntry TShr l) l |]; split; [exact R | exact L].
  - destruct (borrow_at_due _ _ _ _ _ H0) as (S0 & R0 & C0 & N0 & L0).
    destruct (borrow_at_due _ _ _ _ _ H1) as (S1 & R1 & C1 & N1 & L1).
    change (frame_vals (push_anon (entry_content b0) o1)) with (frame_vals o1) in C1.
    pose proof (push_anon_due (entry_content b0) o1) as D1; pose proof (push_anon_due (entry_content b0) o2) as D2.
    pose proof (push_anon_eps (entry_content b0) o1) as E1; pose proof (push_anon_eps (entry_content b0) o2) as E2.
    destruct (owed_sub (entry_content b0)) as [r Hr].
    split; [intro l; cnt_solve (EEntry TShr l) l |].
    split.
    { intros l Hl; apply in_app_or in Hl as [Hl | Hl].
      - pose proof (R0 l Hl) as Hin.
        assert (Hin1 : In (ELoan TShr l) (state_eps (push_anon (entry_content b0) o1))) by cnt_solve (ELoan TShr l) l.
        apply L1 in Hin1; specialize (N0 TShr l); cnt_solve (ELoan TShr l) l.
      - pose proof (R1 l Hl) as Hin; specialize (N0 TShr l); cnt_solve (ELoan TShr l) l. }
    intros l Hl; apply L0 in Hl.
    assert (Hin1 : In (ELoan TShr l) (state_eps (push_anon (entry_content b0) o1))) by cnt_solve (ELoan TShr l) l.
    apply L1 in Hin1; specialize (N0 TShr l); cnt_solve (ELoan TShr l) l.
Qed.

Lemma rv_evals_due o r v o' :
  rv_evals o r v o' ->
  exists Y, sub_shr (due o' ++ val_eps v) (due o ++ Y) /\
            (forall l, In (EEntry TShr l) Y -> In (ELoan TShr l) (state_eps o')) /\
            (forall l, In (ELoan TShr l) (state_eps o) -> In (ELoan TShr l) (state_eps o')).
Proof.
  destruct 1 as [o op v o' H | o o' p V t bc _ _ H].
  - destruct (op_evals_due _ _ _ _ H) as [S N]; exists []; split; [intro l; rewrite app_nil_r; exact (S l) | split; [intros l [] |]].
    pose proof (op_evals_eps _ _ _ _ H); intros l Hl; specialize (N TShr l); cnt_solve (ELoan TShr l) l.
  - destruct (borrow_evals_due _ _ _ _ _ H) as (S & R & L); exists (roots bc).
    pose proof (val_eps_borrow_split t bc).
    split; [intro l; cnt_solve (EEntry TShr l) l | split; [exact R | exact L]].
Qed.

Lemma assign_val_due o p v o' :
  assign_val_evals o p v o' -> sub_shr (due o') (due o ++ val_eps v) /\ Permutation (state_eps o') (state_eps o ++ val_eps v).
Proof.
  destruct 1 as [o v p vp o'' Hrw _].
  destruct (read_write_frame _ _ _ _ _ _ Hrw ltac:(discriminate)) as (dp & Hfp & Hu).
  pose proof (state_updates_frame _ _ _ _ _ _ _ Hu Hfp) as P; pose proof (state_updates_eps_at _ _ _ _ _ Hu Hfp) as Q.
  pose proof (push_anon_due vp o'') as D; pose proof (push_anon_eps vp o'') as E; destruct (owed_sub vp) as [r Hr].
  split; [intro l; cnt_solve (EEntry TShr l) l | perm_solve].
Qed.

Lemma assign_covered o p r o' : assign_evals o p r o' -> covered o -> covered o'.
Proof.
  destruct 1 as [o r v o1 p o' Hr Ha]; intro Hc.
  destruct (rv_evals_due _ _ _ _ Hr) as (Y & S & HY & L); destruct (assign_val_due _ _ _ _ Ha) as [S' P].
  refine (covered_step _ _ Y _ _ _ Hc).
  - intro l; cnt_solve (EEntry TShr l) l.
  - intros l Hl; pose proof (HY l Hl); cnt_solve (ELoan TShr l) l.
  - intros l Hl _; apply L in Hl; cnt_solve (ELoan TShr l) l.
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
  - intro l; rewrite ?due_parts, ?state_eps_parts in *; simpl in *; cnt_solve (EEntry TShr l) l.
  - intros l [].
  - intros l Hl _; rewrite ?due_parts, ?state_eps_parts in *; simpl in *; cnt_solve (ELoan TShr l) l.
Qed.

Lemma call_entry_covered o o1 op v tloc tret :
  op_evals o op v o1 -> covered o ->
  covered {| frames := {| locv := bot_of tloc; inv := v; retv := bot_of tret |} :: frames o1;
             anons := anons o1; abs := abs o1 |}.
Proof.
  intros Hop Hc; destruct (op_evals_due _ _ _ _ Hop) as [S N]; pose proof (op_evals_eps _ _ _ _ Hop) as P.
  destruct o1 as [fr an ab]; simpl.
  refine (covered_step _ _ [] _ _ _ Hc); [| intros l [] |]; rewrite !due_parts, !state_eps_parts in *; simpl; rewrite !bot_of_eps; simpl.
  - intro l; cnt_solve (EEntry TShr l) l.
  - intros l Hl _; cnt_solve (ELoan TShr l) l.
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
  { destruct Hv as [[-> ->] | [-> ->]]; [exact Hfp | apply (fp_applies_push _ _ _ _ _ Hfp); constructor; constructor]. }
  pose proof (state_updates_due _ _ _ _ _ Hu Hx) as P; pose proof (state_updates_eps_at _ _ _ _ _ Hu Hx) as Q.
  destruct (at_eps_sub pi' w) as [r Hr]; destruct (at_eps_sub pi' (VSymbolic (TSum t0 t1))) as [r' Hr'].
  assert (Ew : val_eps w = []) by (destruct Hw as [-> | ->]; simpl; apply sym_of_eps).
  rewrite Ew in *; cbn [val_eps] in *.
  refine (covered_step _ _ [] _ _ _ Hc);
    [intro l'; cnt_solve (EEntry TShr l') l' | intros l' [] | intros l' Hl _; cnt_solve (ELoan TShr l') l'].
Qed.
