(*! Every BC step keeps [well_typed]: a borrow extends [Γ] at its fresh
    label, every other step keeps [Γ]. *)

Require Import Mechanization.syntax.vanilla.Syntax Mechanization.semantics.common.operations.CommonOperations Mechanization.semantics.vanilla.common.operations.VanillaOperations.
Require Import Mechanization.semantics.vanilla.common.operations.VanillaOperations.
Require Import Mechanization.semantics.common.data.Base Mechanization.semantics.common.operations.CommonOperations.
Require Import Mechanization.semantics.vanilla.concrete.data.Values Mechanization.semantics.vanilla.concrete.operations.ValueOperations.
Require Import Mechanization.semantics.vanilla.concrete.data.State Mechanization.semantics.vanilla.concrete.BCSemantics.
Require Import Mechanization.semantics.vanilla.concrete.BCSemantics Mechanization.semantics.vanilla.concrete.operations.ValueOperations.
Require Import Mechanization.proofs.vanilla.spec.ConcreteTyping.
Require Import Mechanization.proofs.vanilla.common.operations.VanillaOperations.
Require Import Mechanization.proofs.vanilla.concrete.operations.ValueOperations.
Require Import Mechanization.proofs.vanilla.concrete.BCSemantics.
Require Import Mechanization.proofs.vanilla.concrete.BCSemantics Mechanization.proofs.vanilla.concrete.operations.ValueOperations.
From Stdlib Require Import List Arith.
Import ListNotations.

Definition val_typed (Γ : loc -> ty) (v : val) : Prop :=
  forall dp u, dp_applies dp v u -> label_typed Γ u.

Definition typed_except (Γ : loc -> ty) (ex : list full_path) (o : state) : Prop :=
  forall fp u, fp_applies fp o u -> (forall e, In e ex -> ~ fp_is_prefix e fp) -> label_typed Γ u.

Lemma labels_typed_except (Γ : loc -> ty) (o : state) :
  labels_typed Γ o <-> typed_except Γ [] o.
Proof.
  split.
  - intros Ht fp u Hu _; apply Ht; exists fp; exact Hu.
  - intros Ht u [fp Hu]; apply (Ht fp u Hu); intros e [].
Qed.

Lemma typed_except_weaken (Γ : loc -> ty) (e : full_path) (ex : list full_path) (o : state) :
  typed_except Γ ex o -> typed_except Γ (e :: ex) o.
Proof. intros Ht fp u Hu Hex; apply (Ht fp u Hu); intros e' He'; apply Hex; right; exact He'. Qed.

Lemma labels_typed_val (Γ : loc -> ty) (o : state) (fp : full_path) (w : val) :
  labels_typed Γ o -> fp_applies fp o w -> val_typed Γ w.
Proof.
  intros Ht Hw dp u Hd; apply Ht; exists (fst fp, snd fp ++ dp).
  apply fp_applies_app; exists w; split; [destruct fp; exact Hw | exact Hd].
Qed.

Lemma val_typed_sub (Γ : loc -> ty) (v : val) (dp : direct_path) (u : val) :
  val_typed Γ v -> dp_applies dp v u -> val_typed Γ u.
Proof. intros Hv Hd dp' u' Hd'; apply (Hv (dp ++ dp') u'); apply dp_applies_app with u; assumption. Qed.

Lemma val_typed_here (Γ : loc -> ty) (v : val) : val_typed Γ v -> label_typed Γ v.
Proof. intro Hv; apply (Hv [] v); constructor. Qed.

Lemma val_typed_bot (Γ : loc -> ty) (t : ty) : val_typed Γ (bot_of t).
Proof.
  induction t; intros dp u Hd; simpl in Hd; inversion Hd; subst; simpl; try exact I; eauto.
Qed.

Lemma val_typed_pair (Γ : loc -> ty) (v0 v1 : val) :
  val_typed Γ v0 -> val_typed Γ v1 -> val_typed Γ (VPair v0 v1).
Proof. intros H0 H1 dp u Hd; inversion Hd; subst; [exact I | eapply H0 | eapply H1]; eassumption. Qed.

Lemma val_typed_left (Γ : loc -> ty) (v : val) (t : ty) :
  val_typed Γ v -> val_typed Γ (VLeft v t).
Proof. intros H dp u Hd; inversion Hd; subst; [exact I | eapply H; eassumption]. Qed.

Lemma val_typed_right (Γ : loc -> ty) (v : val) (t : ty) :
  val_typed Γ v -> val_typed Γ (VRight t v).
Proof. intros H dp u Hd; inversion Hd; subst; [exact I | eapply H; eassumption]. Qed.

Lemma val_typed_mut_bor (Γ : loc -> ty) (l : loc) (v : val) :
  Γ l = ty_of v -> val_typed Γ v -> val_typed Γ (VMutBor l v).
Proof. intros E H dp u Hd; inversion Hd; subst; [exact E | eapply H; eassumption]. Qed.

Lemma val_typed_shr_loan (Γ : loc -> ty) (l : loc) (v : val) :
  Γ l = ty_of v -> val_typed Γ v -> val_typed Γ (VShrLoan l v).
Proof. intros E H dp u Hd; inversion Hd; subst; [exact E | eapply H; eassumption]. Qed.

Lemma val_typed_mut_loan (Γ : loc -> ty) (l : loc) (t : ty) :
  Γ l = t -> val_typed Γ (VMutLoan l t).
Proof. intros E dp u Hd; inversion Hd; subst u; exact E. Qed.

Lemma val_typed_shr_bor (Γ : loc -> ty) (l : loc) (t : ty) :
  Γ l = t -> val_typed Γ (VShrBor l t).
Proof. intros E dp u Hd; inversion Hd; subst u; exact E. Qed.

Lemma val_typed_vbot (Γ : loc -> ty) (t : ty) : val_typed Γ (VBot t).
Proof. intros dp u Hd; inversion Hd; subst; exact I. Qed.

(** * Updates *)

Lemma val_updates_outside (dp : direct_path) (big w big' : val) :
  val_updates dp big w big' ->
  forall dp' u, dp_applies dp' big' u -> ~ dp_is_prefix dp dp' ->
  exists u0, dp_applies dp' big u0 /\ forall Γ, label_typed Γ u0 -> label_typed Γ u.
Proof.
  induction 1 as [v w Hty | v w v' t pi H IH | v w v' t pi H IH | v0 v1 w v0' pi H IH
                  | v0 v1 w v1' pi H IH | v w v' l pi H IH | v w v' l pi H IH];
    intros dp' u Hd Hnp;
    [ exfalso; apply Hnp; exists dp'; reflexivity
    | inversion Hd; subst;
      first
        [ solve [eexists; split; [constructor |
            simpl; intros Γ HP; try rewrite (val_updates_ty _ _ _ _ H); exact HP]]
        | solve [exists u; split; [constructor; assumption | auto]]
        | match goal with Hd' : dp_applies ?rest _ u |- _ =>
            destruct (IH _ _ Hd' (fun Hp => Hnp (dp_is_prefix_cons _ _ _ Hp))) as [u0 [Hu0 HP]] end;
          exists u0; split; [constructor; exact Hu0 | exact HP] ] .. ].
Qed.

Lemma state_updates_typed_except (Γ : loc -> ty) (ex : list full_path) (fp : full_path)
  (o : state) (w : val) (o' : state) :
  state_updates fp o w o' -> In fp ex -> typed_except Γ ex o -> typed_except Γ ex o'.
Proof.
  destruct fp as [va dp].
  intros [big [big' [Hg [Hup Hs]]]] Hin Ht [va' dp'] u [b [Hg' Hd]] Hex; simpl in *.
  destruct (val_addr_eq_dec va' va) as [->|Hne].
  - rewrite (state_get_va_after_set _ _ _ _ Hs) in Hg'; injection Hg' as <-.
    destruct (val_updates_outside _ _ _ _ Hup dp' u Hd) as [u0 [Hu0 HP]].
    { intro Hp; apply (Hex _ Hin); split; [reflexivity | exact Hp]. }
    apply HP; apply (Ht (va, dp') u0); [exists big; auto | exact Hex].
  - rewrite (state_set_va_other _ _ _ _ _ Hs Hne) in Hg'.
    apply (Ht (va', dp') u); [exists b; auto | exact Hex].
Qed.

Lemma typed_except_fill (Γ : loc -> ty) (ex : list full_path) (fp : full_path) (o : state) (w : val) :
  fp_applies fp o w -> val_typed Γ w -> typed_except Γ (fp :: ex) o -> typed_except Γ ex o.
Proof.
  destruct fp as [va dp].
  intros Hw Hv Ht [va' dp'] u Hu Hex.
  destruct (val_addr_eq_dec va' va) as [->|Hne].
  2: apply (Ht (va', dp') u Hu); intros e [<-|He];
       [intros [E _]; apply Hne; symmetry; exact E | apply Hex; exact He].
  destruct (dp_is_prefix_dec dp dp') as [[suf <-]|Hnp].
  - apply fp_applies_app in Hu; destruct Hu as [w' [Hw' Hd]].
    rewrite (fp_applies_det _ _ _ _ Hw' Hw) in Hd; exact (Hv _ _ Hd).
  - apply (Ht (va, dp') u Hu); intros e [<-|He]; [intros [_ Hp]; exact (Hnp Hp) | apply Hex; exact He].
Qed.

Lemma state_updates_typed (Γ : loc -> ty) (fp : full_path) (o : state) (w : val) (o' : state) :
  labels_typed Γ o -> val_typed Γ w -> state_updates fp o w o' -> labels_typed Γ o'.
Proof.
  intros Ht Hw Hup; apply labels_typed_except.
  apply (typed_except_fill Γ [] fp o' w (state_updates_applies _ _ _ _ Hup) Hw).
  apply (state_updates_typed_except Γ [fp] fp o w o' Hup (or_introl eq_refl)).
  apply typed_except_weaken, labels_typed_except, Ht.
Qed.

Lemma read_write_typed (Γ : loc -> ty) (o : state) (p : place) (k : mode) (v w : val) (o' : state) :
  labels_typed Γ o -> val_typed Γ w -> read_write o p k v w o' ->
  val_typed Γ v /\ labels_typed Γ o'.
Proof.
  intros Ht Hw [pi [[_ Hv] Hup]]; split.
  - apply (labels_typed_val _ o pi); assumption.
  - apply (state_updates_typed _ pi o w); assumption.
Qed.

(** * Frames and anonymous values *)

Lemma push_anon_typed (Γ : loc -> ty) (v : val) (o : state) :
  labels_typed Γ o -> val_typed Γ v -> labels_typed Γ (push_anon v o).
Proof.
  intros Ht Hv u [[[n x | [|n]] dp] [b [Hg Hd]]]; simpl in Hg.
  - apply Ht; exists (Inframes n x, dp); exists b; auto.
  - injection Hg as <-; apply (Hv dp u Hd).
  - apply Ht; exists (Inanons n, dp); exists b; auto.
Qed.

Lemma push_frame_typed (Γ : loc -> ty) (f : frame) (fr : list frame) (an : list val) :
  labels_typed Γ {| frames := fr; anons := an |} ->
  val_typed Γ (inv f) -> val_typed Γ (locv f) -> val_typed Γ (retv f) ->
  labels_typed Γ {| frames := f :: fr; anons := an |}.
Proof.
  intros Ht Hi Hl Hr u [[[[|n] x | n] dp] [b [Hg Hd]]]; simpl in Hg.
  - injection Hg as <-; destruct x; simpl in Hd;
      first [apply (Hi dp u Hd) | apply (Hl dp u Hd) | apply (Hr dp u Hd)].
  - apply Ht; exists (Inframes n x, dp); exists b; auto.
  - apply Ht; exists (Inanons n, dp); exists b; auto.
Qed.

Lemma pop_frame_state_typed (Γ : loc -> ty) (f : frame) (fr : list frame) (an : list val) :
  labels_typed Γ {| frames := f :: fr; anons := an |} ->
  labels_typed Γ {| frames := fr; anons := an |}.
Proof.
  intros Ht u [[[n x | n] dp] [b [Hg Hd]]]; simpl in Hg.
  - apply Ht; exists (Inframes (S n) x, dp); exists b; auto.
  - apply Ht; exists (Inanons n, dp); exists b; auto.
Qed.

(** * Fresh labels *)

Definition extend (Γ : loc -> ty) (l : loc) (t : ty) : loc -> ty :=
  fun m => if Nat.eq_dec m l then t else Γ m.

Lemma extend_at (Γ : loc -> ty) (l : loc) (t : ty) : extend Γ l t l = t.
Proof. unfold extend; destruct (Nat.eq_dec l l); congruence. Qed.

Lemma label_typed_extend (Γ : loc -> ty) (l : loc) (t : ty) (u : val) :
  ~ is_borrow_loan l u -> label_typed Γ u -> label_typed (extend Γ l t) u.
Proof.
  intros Hn H; destruct u; simpl in *; try exact I; unfold extend;
    destruct (Nat.eq_dec l0 l) as [->|]; try exact H; exfalso; apply Hn; constructor; auto.
Qed.

Lemma labels_typed_extend (Γ : loc -> ty) (l : loc) (t : ty) (o : state) :
  ~ state_contains_loc l o -> labels_typed Γ o -> labels_typed (extend Γ l t) o.
Proof.
  intros Hn Ht u Hu; apply label_typed_extend; [| apply Ht; exact Hu].
  intro Hl; apply Hn; destruct Hu as [fp Hu]; exact (SCL _ _ _ _ Hu Hl).
Qed.

Lemma val_typed_extend (Γ : loc -> ty) (l : loc) (t : ty) (o : state) (fp : full_path) (v : val) :
  ~ state_contains_loc l o -> labels_typed Γ o -> fp_applies fp o v -> val_typed (extend Γ l t) v.
Proof.
  intros Hn Ht Hv; apply (labels_typed_val _ o fp); [apply labels_typed_extend | ]; assumption.
Qed.

(** * Steps *)

Lemma op_evals_typed (Γ : loc -> ty) (o : state) (op : op) (v : val) (o' : state) :
  labels_typed Γ o -> op_evals o op v o' -> labels_typed Γ o' /\ val_typed Γ v.
Proof.
  intros Ht H; revert Ht; induction H; intro Ht.
  - destruct (read_write_typed _ _ _ _ _ _ _ Ht (val_typed_bot _ _) H) as [Hv Ht']; auto.
  - destruct (IHop_evals1 Ht) as [Ht1 Hv0]; destruct (IHop_evals2 Ht1) as [Ht2 Hv1].
    split; [exact Ht2 | apply val_typed_pair; assumption].
  - destruct (IHop_evals Ht) as [Ht' Hv]; split; [exact Ht' | apply val_typed_left; assumption].
  - destruct (IHop_evals Ht) as [Ht' Hv]; split; [exact Ht' | apply val_typed_right; assumption].
  - split; [exact Ht | intros dp u Hd; inversion Hd; exact I].
Qed.

Lemma shr_borrow_fresh_typed (Γ : loc -> ty) (o : state) (pi : full_path) (v : val) (l : loc) (o' : state) :
  labels_typed Γ o -> fp_applies pi o v -> ~ state_contains_loc l o ->
  state_updates pi o (VShrLoan l v) o' ->
  exists Γ', labels_typed Γ' o' /\ val_typed Γ' (VShrBor l (ty_of v)).
Proof.
  intros Ht Hv Hfresh Hup; exists (extend Γ l (ty_of v)); split.
  - apply (state_updates_typed _ pi o (VShrLoan l v) o'); [| | exact Hup].
    + apply labels_typed_extend; assumption.
    + apply val_typed_shr_loan; [apply extend_at | apply (val_typed_extend _ _ _ o pi); assumption].
  - apply val_typed_shr_bor, extend_at.
Qed.

Lemma rv_evals_typed (Γ : loc -> ty) (o : state) (r : rv) (v : val) (o' : state) :
  labels_typed Γ o -> rv_evals o r v o' ->
  exists Γ', labels_typed Γ' o' /\ val_typed Γ' v.
Proof.
  intros Ht H; destruct H as [o op v o' Hop | o o' p v l Hrw Hb Hl Hfresh | o o' p v l l_v' Hrw Hb Hl Hfresh].
  - exists Γ; apply (op_evals_typed _ o op); assumption.
  - destruct Hrw as [pi [[_ Hv] Hup]].
    exists (extend Γ l (ty_of v)).
    assert (Hv' : val_typed (extend Γ l (ty_of v)) v) by (apply (val_typed_extend _ _ _ o pi); assumption).
    split.
    + apply (state_updates_typed _ pi o (VMutLoan l (ty_of v)) o'); [| | exact Hup].
      * apply labels_typed_extend; assumption.
      * apply val_typed_mut_loan, extend_at.
    + apply val_typed_mut_bor; [apply extend_at | exact Hv'].
  - destruct Hrw as [pi [[_ Hv] Hup]].
    destruct v as [| | | | l_old v'' | | | |]; simpl in *;
      try solve [apply (shr_borrow_fresh_typed Γ o pi _ l o' Ht Hv Hfresh Hup)].
    exists Γ.
    assert (Hv' : val_typed Γ (VShrLoan l_old v'')) by (apply (labels_typed_val _ o pi); assumption).
    split.
    + apply (state_updates_typed _ pi o (VShrLoan l_old v'') o'); assumption.
    + apply val_typed_shr_bor; exact (val_typed_here _ _ Hv').
Qed.

Lemma assign_val_evals_typed (Γ : loc -> ty) (o : state) (p : place) (v : val) (o' : state) :
  labels_typed Γ o -> val_typed Γ v -> assign_val_evals o p v o' -> labels_typed Γ o'.
Proof.
  intros Ht Hv H; destruct H as [o v p vp o'' Hrw Hol].
  destruct (read_write_typed _ _ _ _ _ _ _ Ht Hv Hrw) as [Hvp Ht''].
  apply push_anon_typed; assumption.
Qed.

Lemma assign_evals_typed (o : state) (p : place) (r : rv) (o' : state) :
  well_typed o -> assign_evals o p r o' -> well_typed o'.
Proof.
  intros [Γ Ht] H; destruct H as [o r v o1 p o' Hrv Hav].
  destruct (rv_evals_typed _ _ _ _ _ Ht Hrv) as [Γ' [Ht1 Hv]].
  exists Γ'; apply (assign_val_evals_typed _ o1 p v); assumption.
Qed.

Lemma pop_frame_typed (Γ : loc -> ty) (o : state) (v : val) (o' : state) :
  labels_typed Γ o -> pop_frame o v o' -> labels_typed Γ o' /\ val_typed Γ v.
Proof.
  intros Ht H; destruct H as [o fr v vi vl Hfr Hli Hii Hb Hl].
  destruct o as [fr0 an]; simpl in Hfr |- *; subst fr0.
  assert (Hslot : forall x w, frame_get x {| inv := vi; locv := vl; retv := v |} = w -> val_typed Γ w).
  { intros x w Hw; apply (labels_typed_val _ _ (Inframes 0 x, []) _ Ht); exists w; split; [simpl; rewrite Hw; reflexivity | constructor]. }
  split; [| exact (Hslot RetVar v eq_refl)].
  change {| frames := fr; anons := vi :: vl :: an |} with (push_anon vi (push_anon vl {| frames := fr; anons := an |})).
  apply push_anon_typed; [apply push_anon_typed |].
  - apply (pop_frame_state_typed _ {| inv := vi; locv := vl; retv := v |}); exact Ht.
  - exact (Hslot LocVar vl eq_refl).
  - exact (Hslot InVar vi eq_refl).
Qed.

Definition res_typed (r : stmt_res) : Prop :=
  match r with
  | NoFuel => True
  | Finished _ o => well_typed o
  end.

Lemma exit_fn_typed (p : place) (r : stmt_res) (r' : stmt_res) :
  res_typed r -> exit_fn p r r' -> res_typed r'.
Proof.
  intros Hr H; destruct H as [| | p v o_end o' o'' Hpop Hav]; try exact Hr.
  destruct Hr as [Γ Ht].
  destruct (pop_frame_typed _ _ _ _ Ht Hpop) as [Ht' Hv].
  exists Γ; apply (assign_val_evals_typed _ o' p v); assumption.
Qed.

Lemma env_reorg_typed (Γ : loc -> ty) (o o' : state) :
  labels_typed Γ o -> env_reorg o o' -> labels_typed Γ o'.
Proof.
  intros Ht H; destruct H.
  - refine (state_updates_typed _ _ _ _ _ Ht _ H1).
    apply (val_typed_sub _ (VShrLoan l v) [PiUnloan]); [exact (labels_typed_val _ _ _ _ Ht H0) | constructor; constructor].
  - exact (state_updates_typed _ _ _ _ _ Ht (val_typed_vbot _ _) H1).
  - assert (Hv : val_typed Γ v).
    { apply (val_typed_sub _ (VMutBor l v) [PiUnbor]); [exact (labels_typed_val _ _ _ _ Ht H0) | constructor; constructor]. }
    exact (state_updates_typed _ _ _ _ _ (state_updates_typed _ _ _ _ _ Ht (val_typed_vbot _ _) H2) Hv H4).
Qed.

Lemma stmt_evals_typed (pr : program) (o : state) (s : stmt) (n : nat) (r : stmt_res) :
  well_typed o -> stmt_evals pr o s n r -> res_typed r.
Proof.
  intros Hw H; revert Hw; induction H; intro Hw; simpl.
  - exact I.
  - exact Hw.
  - exact Hw.
  - apply IHstmt_evals; destruct Hw as [Γ Ht]; exists Γ; apply (env_reorg_typed _ o0); assumption.
  - apply IHstmt_evals2; exact (IHstmt_evals1 Hw).
  - exact (IHstmt_evals Hw).
  - exact (IHstmt_evals Hw).
  - exact (IHstmt_evals Hw).
  - apply (assign_evals_typed o p rv); assumption.
  - apply (exit_fn_typed p body_res); [| assumption].
    apply IHstmt_evals.
    destruct Hw as [Γ Ht].
    destruct (op_evals_typed _ _ _ _ _ Ht H0) as [Ht1 Hv].
    exists Γ; destruct o1 as [fr1 an1]; apply push_frame_typed; simpl;
      [exact Ht1 | exact Hv | apply val_typed_bot | apply val_typed_bot].
  - exact Hw.
Qed.
