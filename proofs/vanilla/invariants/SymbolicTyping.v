(*! Every symbolic step keeps [well_typed]: a borrow or a call extends [Γ]
    at the fresh labels, every other step keeps [Γ]. *)

Require Import Mechanization.syntax.vanilla.Syntax Mechanization.semantics.common.operations.CommonOperations Mechanization.semantics.vanilla.common.operations.VanillaOperations.
Require Import Mechanization.semantics.vanilla.common.operations.VanillaOperations.
Require Import Mechanization.semantics.common.data.Base Mechanization.semantics.common.operations.CommonOperations.
Require Import Mechanization.semantics.vanilla.symbolic.data.Values.
Require Import Mechanization.semantics.vanilla.symbolic.operations.ValueOperations.
Require Import Mechanization.semantics.vanilla.symbolic.data.State.
Require Import Mechanization.semantics.vanilla.symbolic.SymbolicSemantics.
Require Import Mechanization.proofs.vanilla.spec.SymbolicTyping.
Require Import Mechanization.proofs.vanilla.spec.SymbolicStateContents.
Require Import Mechanization.proofs.vanilla.common.operations.VanillaOperations.
Require Import Mechanization.semantics.common.data.Base Mechanization.proofs.common.lib Mechanization.proofs.common.operations.CommonOperations.
Require Import Mechanization.proofs.vanilla.symbolic.SymbolicSemantics.
Require Mechanization.proofs.vanilla.symbolic.Decide.
Require Mechanization.proofs.vanilla.symbolic.operations.ValueOperations.
Require Mechanization.proofs.vanilla.symbolic.SymbolicSemantics.
Module Decide := Mechanization.proofs.vanilla.symbolic.Decide.
Module VP := Mechanization.proofs.vanilla.symbolic.operations.ValueOperations.
Module SymSem := Mechanization.proofs.vanilla.symbolic.SymbolicSemantics.
From Stdlib Require Import List Arith Lia.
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

Lemma labels_typed_vals (Γ : loc -> ty) (o : state) :
  labels_typed Γ o <-> Forall (val_typed Γ) (state_vals o).
Proof.
  split.
  - intro Ht; apply Forall_forall; intros b Hb dp u Hd.
    destruct (Decide.state_vals_addr _ _ Hb) as [va Hva]; apply Ht; exists (va, dp), b; split; assumption.
  - intros HF v [[va dp] [b [Hg Hd]]]; simpl in *.
    rewrite Forall_forall in HF; exact (HF b (Decide.state_vals_complete _ _ _ Hg) dp v Hd).
Qed.

Lemma val_typed_sub (Γ : loc -> ty) (v : val) (dp : direct_path) (u : val) :
  val_typed Γ v -> dp_applies dp v u -> val_typed Γ u.
Proof. intros Hv Hd dp' u' Hd'; apply (Hv (dp ++ dp') u'); apply VP.dp_applies_app with u; assumption. Qed.

Lemma val_typed_here (Γ : loc -> ty) (v : val) : val_typed Γ v -> label_typed Γ v.
Proof. intro Hv; apply (Hv [] v); constructor. Qed.

Lemma no_locs_val_typed (Γ : loc -> ty) (v : val) : val_has_no_locs v -> val_typed Γ v.
Proof.
  intros Hn dp u Hd; destruct u; simpl; try exact I; exfalso; apply (Hn l);
    apply (VCL _ dp _ _ Hd); constructor.
Qed.

Lemma val_typed_bot (Γ : loc -> ty) (t : ty) : val_typed Γ (bot_of t).
Proof. apply no_locs_val_typed, VP.bot_of_no_locs. Qed.

Lemma val_typed_sym (Γ : loc -> ty) (t : ty) : val_typed Γ (sym_of t).
Proof. apply no_locs_val_typed, VP.sym_of_no_locs. Qed.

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

Lemma val_typed_vign (Γ : loc -> ty) (t : ty) : val_typed Γ (VIgnored t).
Proof. intros dp u Hd; inversion Hd; subst; exact I. Qed.

(** * Updates *)

Lemma val_updates_outside (dp : direct_path) (big w big' : val) :
  val_updates dp big w big' ->
  forall dp' u, dp_applies dp' big' u -> ~ dp_is_prefix dp dp' ->
  exists u0, dp_applies dp' big u0 /\
    (forall Γ, label_typed Γ u0 -> label_typed Γ u) /\
    (forall l, is_borrow_loan l u -> is_borrow_loan l u0).
Proof.
  induction 1 as [v w Hty | v w v' t pi H IH | v w v' t pi H IH | v0 v1 w v0' pi H IH
                  | v0 v1 w v1' pi H IH | v w v' l pi H IH | v w v' l pi H IH];
    intros dp' u Hd Hnp;
    [ exfalso; apply Hnp; exists dp'; reflexivity
    | inversion Hd; subst;
      first
        [ solve [eexists; split; [constructor |]; split;
            [simpl; intros Γ HP; try rewrite (VP.val_updates_ty _ _ _ _ H); exact HP
            | intros l0 Hb; inversion Hb; subst; constructor]]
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
    destruct (val_updates_outside _ _ _ _ Hup dp' u Hd) as [u0 [Hu0 [HP _]]].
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

(** * Labels under updates *)

Lemma state_updates_locs (fp : full_path) (o : state) (w : val) (o' : state) (l : loc) :
  state_updates fp o w o' -> val_has_no_locs w ->
  state_contains_loc l o' -> state_contains_loc l o.
Proof.
  destruct fp as [va dp].
  intros [big [big' [Hg [Hup Hs]]]] Hn Hc; inversion Hc as [? [va' dp'] u ? [b [Hg' Hd]] Hb]; subst; simpl in *.
  destruct (val_addr_eq_dec va' va) as [->|Hne].
  - rewrite (state_get_va_after_set _ _ _ _ Hs) in Hg'; injection Hg' as <-.
    destruct (dp_is_prefix_dec dp dp') as [[suf <-]|Hnp].
    + exfalso; apply (Hn l).
      destruct (VP.dp_applies_split _ _ _ _ Hd) as [w' [Hw' Hdu]].
      rewrite (VP.dp_applies_det _ _ _ _ Hw' (VP.val_updates_applies _ _ _ _ Hup)) in Hdu.
      exact (VCL _ _ _ _ Hdu Hb).
    + destruct (val_updates_outside _ _ _ _ Hup dp' u Hd Hnp) as [u0 [Hu0 [_ HL]]].
      apply (SCL _ (va, dp') u0); [exists big; auto | exact (HL _ Hb)].
  - rewrite (state_set_va_other _ _ _ _ _ Hs Hne) in Hg'.
    apply (SCL _ (va', dp') u); [exists b; auto | exact Hb].
Qed.

(** * Frames, anons and abstractions *)

Lemma push_anon_typed (Γ : loc -> ty) (v : val) (o : state) :
  labels_typed Γ o -> val_typed Γ v -> labels_typed Γ (push_anon v o).
Proof.
  intros Ht Hv u [[[x | [|n] | r i] dp] [b [Hg Hd]]]; simpl in Hg.
  - apply Ht; exists (Var x, dp); exists b; auto.
  - injection Hg as <-; apply (Hv dp u Hd).
  - apply Ht; exists (Anon n, dp); exists b; auto.
  - apply Ht; exists (InAbs r i, dp); exists b; auto.
Qed.

Lemma push_abs_typed (Γ : loc -> ty) (a : region_abs) (o : state) :
  labels_typed Γ o -> Forall (val_typed Γ) a -> labels_typed Γ (push_abs a o).
Proof.
  intros Ht Ha u [[[x | n | [|r] i] dp] [b [Hg Hd]]]; simpl in Hg.
  - apply Ht; exists (Var x, dp); exists b; auto.
  - apply Ht; exists (Anon n, dp); exists b; auto.
  - unfold get_abs in Hg; simpl in Hg.
    rewrite Forall_forall in Ha; exact (Ha b (nth_error_In _ _ Hg) dp u Hd).
  - apply Ht; exists (InAbs r i, dp); exists b; auto.
Qed.

Lemma forall_incl (P : val -> Prop) (l l' : list val) :
  Forall P l -> (forall x, In x l' -> In x l) -> Forall P l'.
Proof. intros H Hi; apply Forall_forall; intros x Hx; rewrite Forall_forall in H; exact (H x (Hi x Hx)). Qed.

Lemma del_elem_typed (Γ : loc -> ty) (FR : frame) (an : list val) (abs_hd abs_tl : list region_abs)
  (a_hd a_tl : list val) (e : val) :
  labels_typed Γ {| vars := FR; anons := an; abs := abs_hd ++ [a_hd ++ [e] ++ a_tl] ++ abs_tl |} ->
  labels_typed Γ {| vars := FR; anons := an; abs := abs_hd ++ [a_hd ++ a_tl] ++ abs_tl |}.
Proof.
  rewrite !labels_typed_vals; intro H; apply (forall_incl _ _ _ H).
  intro x; unfold state_vals; cbn [vars anons abs]; rewrite !in_app_iff, !in_concat.
  intros [H1|[H1|[l [Hl Hx]]]]; [tauto | tauto |].
  right; right.
  rewrite in_app_iff in Hl; simpl in Hl; destruct Hl as [Hl|[<-|Hl]].
  - exists l; split; [rewrite in_app_iff; left; exact Hl | exact Hx].
  - exists (a_hd ++ [e] ++ a_tl); split; [rewrite in_app_iff; right; left; reflexivity |].
    rewrite !in_app_iff in Hx |- *; simpl; tauto.
  - exists l; split; [rewrite in_app_iff; right; right; exact Hl | exact Hx].
Qed.

Lemma give_back_typed (Γ : loc -> ty) (fp : full_path) (w : val) (o : state) (v : val) (o' : state) :
  labels_typed Γ o -> val_typed Γ v -> give_back fp w o v o' -> labels_typed Γ o'.
Proof.
  intros Ht Hv H; destruct H as [fp w o v o' _ _ Hup | v e FR an abs_hd a_hd a_tl abs_tl _].
  - exact (state_updates_typed _ _ _ _ _ Ht Hv Hup).
  - exact (del_elem_typed _ _ _ _ _ _ _ _ Ht).
Qed.

Lemma end_elem_typed (Γ : loc -> ty) (e e' : val) :
  end_elem e e' -> val_typed Γ e -> val_typed Γ e'.
Proof.
  intro H; destruct H as [l t | l v Hn]; intro Hv; [exact Hv |].
  apply val_typed_mut_bor; [| apply val_typed_sym].
  rewrite VP.ty_of_sym_of; exact (val_typed_here _ _ Hv).
Qed.

Lemma end_abstraction_typed (Γ : loc -> ty) (FR : frame) (an : list val) (abs_hd abs_tl : list region_abs)
  (a res : region_abs) :
  end_abstraction a res ->
  labels_typed Γ {| vars := FR; anons := an; abs := abs_hd ++ [a] ++ abs_tl |} ->
  labels_typed Γ {| vars := FR; anons := res ++ an; abs := abs_hd ++ abs_tl |}.
Proof.
  intros He; rewrite !labels_typed_vals; unfold state_vals; cbn [vars anons abs].
  rewrite !concat_app; cbn [concat]; rewrite app_nil_r.
  intro H; rewrite !Forall_app in H |- *.
  assert (Hres : Forall (val_typed Γ) a -> Forall (val_typed Γ) res).
  { clear - He; induction He as [| x y a res Hxy _ IH]; intro H3; constructor.
    - exact (end_elem_typed _ _ _ Hxy (Forall_inv H3)).
    - exact (IH (Forall_inv_tail H3)). }
  tauto.
Qed.

(** * Fresh labels *)

Definition extend (Γ : loc -> ty) (l : loc) (t : ty) : loc -> ty :=
  fun m => if Nat.eq_dec m l then t else Γ m.

Lemma extend_at (Γ : loc -> ty) (l : loc) (t : ty) : extend Γ l t l = t.
Proof. unfold extend; destruct (Nat.eq_dec l l); congruence. Qed.

Lemma extend_other (Γ : loc -> ty) (l m : loc) (t : ty) : m <> l -> extend Γ l t m = Γ m.
Proof. unfold extend; intro H; destruct (Nat.eq_dec m l); congruence. Qed.

Lemma label_typed_agree (Γ Γ' : loc -> ty) (u : val) :
  (forall l, is_borrow_loan l u -> Γ' l = Γ l) -> label_typed Γ u -> label_typed Γ' u.
Proof.
  intros Ha H; destruct u; simpl in *; try exact I; rewrite Ha; [exact H | constructor | exact H | constructor | exact H | constructor | exact H | constructor].
Qed.

Lemma val_typed_agree (Γ Γ' : loc -> ty) (v : val) :
  (forall l, val_contains_loc l v -> Γ' l = Γ l) -> val_typed Γ v -> val_typed Γ' v.
Proof.
  intros Ha Hv dp u Hd; apply (label_typed_agree Γ); [| exact (Hv dp u Hd)].
  intros l Hl; apply Ha; exact (VCL _ _ _ _ Hd Hl).
Qed.

Lemma labels_typed_agree (Γ Γ' : loc -> ty) (o : state) :
  (forall l, state_contains_loc l o -> Γ' l = Γ l) -> labels_typed Γ o -> labels_typed Γ' o.
Proof.
  intros Ha Ht u [fp Hu]; apply (label_typed_agree Γ); [| apply Ht; exists fp; exact Hu].
  intros l Hl; apply Ha; exact (SCL _ _ _ _ Hu Hl).
Qed.

Lemma labels_typed_extend (Γ : loc -> ty) (l : loc) (t : ty) (o : state) :
  ~ state_contains_loc l o -> labels_typed Γ o -> labels_typed (extend Γ l t) o.
Proof.
  intros Hn; apply labels_typed_agree; intros m Hm; apply extend_other; intros ->; exact (Hn Hm).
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

Lemma op_evals_locs (o : state) (op : op) (v : val) (o' : state) (l : loc) :
  op_evals o op v o' -> state_contains_loc l o' -> state_contains_loc l o.
Proof.
  induction 1; intro H'; auto.
  destruct H as [pi [_ Hup]].
  exact (state_updates_locs _ _ _ _ _ Hup (VP.bot_of_no_locs _) H').
Qed.

Lemma shr_borrow_at_typed (Γ : loc -> ty) (pi : full_path) (v : val) (o : state) (l : loc) (o' : state) :
  labels_typed Γ o -> fp_applies pi o v -> shr_borrow_at pi v o l o' ->
  exists Γ', labels_typed Γ' o' /\ Γ' l = ty_of v.
Proof.
  intros Ht Hv H; destruct H as [pi l0 v0 o | pi v l o o' _ _ Hfresh Hup | pi v l o r i dp2 lk vk _ _ Hfresh Hpi Hk].
  - exists Γ; split; [exact Ht |].
    pose proof (val_typed_here _ _ (labels_typed_val _ _ _ _ Ht Hv)) as H; exact H.
  - exists (extend Γ l (ty_of v)); split; [| apply extend_at].
    apply (state_updates_typed _ pi o (VShrLoan l v) o'); [| | exact Hup].
    + apply labels_typed_extend; assumption.
    + apply val_typed_shr_loan; [apply extend_at | apply (val_typed_extend _ _ _ o pi); assumption].
  - exists (extend Γ l (ty_of v)); split; [| apply extend_at].
    apply push_abs_typed; [apply labels_typed_extend; assumption |].
    constructor; [| constructor; [| constructor]].
    + apply val_typed_shr_bor.
      rewrite extend_other.
      * exact (val_typed_here _ _ (labels_typed_val _ _ _ _ Ht Hk)).
      * intros ->; apply Hfresh; apply (SCL _ _ _ _ Hk); constructor.
    + apply val_typed_shr_loan; [rewrite extend_at, VP.ty_of_sym_of; reflexivity | apply val_typed_sym].
Qed.

Lemma rv_evals_typed (Γ : loc -> ty) (o : state) (r : rv) (v : val) (o' : state) :
  labels_typed Γ o -> rv_evals o r v o' ->
  exists Γ', labels_typed Γ' o' /\ val_typed Γ' v.
Proof.
  intros Ht H; destruct H as [o op v o' Hop | o o' p v l Hrw Hb Hl Hfresh | o o' p pi v l Hra Hb Hl Hsb].
  - exists Γ; apply (op_evals_typed _ o op); assumption.
  - destruct Hrw as [pi [[_ Hv] Hup]].
    exists (extend Γ l (ty_of v)).
    assert (Hv' : val_typed (extend Γ l (ty_of v)) v) by (apply (val_typed_extend _ _ _ o pi); assumption).
    split.
    + apply (state_updates_typed _ pi o (VMutLoan l (ty_of v)) o'); [| | exact Hup].
      * apply labels_typed_extend; assumption.
      * apply val_typed_mut_loan, extend_at.
    + apply val_typed_mut_bor; [apply extend_at | exact Hv'].
  - destruct Hra as [_ Hv].
    destruct (shr_borrow_at_typed _ _ _ _ _ _ Ht Hv Hsb) as [Γ' [Ht' E]].
    exists Γ'; split; [exact Ht' | apply val_typed_shr_bor; exact E].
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

Lemma env_reorg_typed (o o' : state) :
  well_typed o -> env_reorg o o' -> well_typed o'.
Proof.
  intros [Γ Ht] H; exists Γ; destruct H.
  - (* ReorgEndShrLoan *)
    refine (give_back_typed _ _ _ _ _ _ Ht _ H0).
    apply (val_typed_sub _ (VShrLoan l v) [PiUnloan]);
      [exact (labels_typed_val _ _ _ _ Ht (give_back_applies _ _ _ _ _ H0)) | constructor; constructor].
  - (* ReorgEndShrBor *)
    exact (state_updates_typed _ _ _ _ _ Ht (val_typed_vbot _ _) H3).
  - (* ReorgEndMutBor *)
    assert (Hv : val_typed Γ v).
    { apply (val_typed_sub _ (VMutBor l v) [PiUnbor]); [exact (labels_typed_val _ _ _ _ Ht H1) | constructor; constructor]. }
    exact (give_back_typed _ _ _ _ _ _ (state_updates_typed _ _ _ _ _ Ht (val_typed_vbot _ _) H3) Hv H4).
  - (* ReorgEndAbstraction *)
    exact (end_abstraction_typed _ _ _ _ _ _ _ H Ht).
Qed.

Lemma state_updates_no_locs_typed (fp : full_path) (o : state) (w : val) (o' : state) :
  well_typed o -> val_has_no_locs w -> state_updates fp o w o' -> well_typed o'.
Proof.
  intros [Γ Ht] Hn Hup; exists Γ.
  exact (state_updates_typed _ _ _ _ _ Ht (no_locs_val_typed _ _ Hn) Hup).
Qed.

(** * Calls *)

Lemma proj_input_typed (Γ : loc -> ty) (v : val) (a : list val) :
  val_typed Γ v -> proj_input v a -> Forall (val_typed Γ) a.
Proof.
  intros Hv H; revert Hv; induction H as [v _ | v0 a0 v1 a1 _ H0 IH0 H1 IH1 | l v _ | t l _]; intros Hv.
  - constructor.
  - apply Forall_app; split.
    + apply IH0; apply (val_typed_sub _ (VPair v0 v1) [PiProj 0]); [exact Hv | constructor; constructor].
    + apply IH1; apply (val_typed_sub _ (VPair v0 v1) [PiProj 1]); [exact Hv | constructor; constructor].
  - constructor; [| constructor].
    apply val_typed_mut_bor; [| apply val_typed_vign].
    simpl; exact (val_typed_here _ _ Hv).
  - constructor; [exact Hv | constructor].
Qed.

Lemma proj_output_typed (Γ : loc -> ty) (t : ty) (v : val) (a : region_abs) :
  proj_output t v a ->
  exists Γ', (forall l, ~ (val_contains_loc l v \/ abs_contains_loc l a) -> Γ' l = Γ l) /\
    val_typed Γ' v /\ Forall (val_typed Γ') a.
Proof.
  intro H; revert Γ; induction H as [t _ | t0 t1 v0 v1 a0 a1 _ H0 IH0 H1 IH1 Hd | t l _ | t l _]; intro Γ.
  - exists Γ; repeat split; [apply val_typed_sym | constructor].
  - destruct (IH0 Γ) as [Γ0 [Ha0 [Hv0 Hab0]]].
    destruct (IH1 Γ0) as [Γ1 [Ha1 [Hv1 Hab1]]].
    exists Γ1; repeat split.
    + intros l Hn; rewrite Ha1, Ha0; [reflexivity | |].
      * intro C; apply Hn; destruct C as [C | [e [He C]]].
        { left; inversion C as [? dp ? sv Hdp Hb]; subst; exact (VCL _ _ _ _ (DPPair0 _ _ _ _ Hdp) Hb). }
        { right; exists e; split; [apply in_or_app; left; exact He | exact C]. }
      * intro C; apply Hn; destruct C as [C | [e [He C]]].
        { left; inversion C as [? dp ? sv Hdp Hb]; subst; exact (VCL _ _ _ _ (DPPair1 _ _ _ _ Hdp) Hb). }
        { right; exists e; split; [apply in_or_app; right; exact He | exact C]. }
    + apply val_typed_pair; [| exact Hv1].
      apply (val_typed_agree Γ0); [| exact Hv0].
      intros l Hl; apply Ha1; intro C; exact (Hd l (or_introl Hl) C).
    + apply Forall_app; split; [| exact Hab1].
      apply Forall_forall; intros e He; rewrite Forall_forall in Hab0.
      apply (val_typed_agree Γ0); [| exact (Hab0 e He)].
      intros l Hl; apply Ha1; intro C; exact (Hd l (or_intror (ex_intro _ e (conj He Hl))) C).
  - exists (extend Γ l t); repeat split.
    + intros m Hn; apply extend_other; intros ->; apply Hn; left; apply (VCL _ [] _ _ (DPNil _)); constructor.
    + apply val_typed_shr_bor, extend_at.
    + constructor; [| constructor]; apply val_typed_shr_loan; [rewrite extend_at, VP.ty_of_sym_of; reflexivity | apply val_typed_sym].
  - exists (extend Γ l t); repeat split.
    + intros m Hn; apply extend_other; intros ->; apply Hn; left; apply (VCL _ [] _ _ (DPNil _)); constructor.
    + apply val_typed_mut_bor; [rewrite extend_at, VP.ty_of_sym_of; reflexivity | apply val_typed_sym].
    + constructor; [| constructor]; apply val_typed_mut_loan, extend_at.
Qed.

Lemma init_extern_typed (Γ : loc -> ty) (t : ty) (a : region_abs) :
  init_extern t a ->
  exists Γ', (forall l, ~ abs_contains_loc l a -> Γ' l = Γ l) /\ Forall (val_typed Γ') a.
Proof.
  intro H; revert Γ; induction H as [t _ | t0 a0 t1 a1 _ H0 IH0 H1 IH1 Hd | l t _ | l t _]; intro Γ.
  - exists Γ; split; [reflexivity | constructor].
  - destruct (IH0 Γ) as [Γ0 [Ha0 Hab0]].
    destruct (IH1 Γ0) as [Γ1 [Ha1 Hab1]].
    exists Γ1; split.
    + intros l Hn.
      assert (N0 : ~ abs_contains_loc l a0)
        by (intros [e [He C]]; apply Hn; exists e; split; [apply in_or_app; left; exact He | exact C]).
      assert (N1 : ~ abs_contains_loc l a1)
        by (intros [e [He C]]; apply Hn; exists e; split; [apply in_or_app; right; exact He | exact C]).
      rewrite (Ha1 l N1), (Ha0 l N0); reflexivity.
    + apply Forall_app; split; [| exact Hab1].
      apply Forall_forall; intros e He; rewrite Forall_forall in Hab0.
      apply (val_typed_agree Γ0); [| exact (Hab0 e He)].
      intros l Hl; apply Ha1; intro C; exact (Hd l (ex_intro _ e (conj He Hl)) C).
  - exists (extend Γ l t); split.
    + intros m Hn; apply extend_other; intros ->; apply Hn.
      exists (VMutBor l (VIgnored t)); split; [left; reflexivity | apply (VCL _ [] _ _ (DPNil _)); constructor].
    + constructor; [| constructor]; apply val_typed_mut_bor; [rewrite extend_at; reflexivity | apply val_typed_vign].
  - exists (extend Γ l t); split.
    + intros m Hn; apply extend_other; intros ->; apply Hn.
      exists (VShrBor l t); split; [left; reflexivity | apply (VCL _ [] _ _ (DPNil _)); constructor].
    + constructor; [| constructor]; apply val_typed_shr_bor, extend_at.
Qed.

(** The state [borrow_checks] runs a body from. *)
Lemma entry_well_typed (t local ret : ty) (a_ext : region_abs) (v : val) (a_in : region_abs) :
  init_extern t a_ext -> inst_arg t a_ext v a_in ->
  well_typed {| vars := {| inv := v; locv := bot_of local; retv := bot_of ret |}; anons := []; abs := [a_in] |}.
Proof.
  intros Hext [a_out [Hout [Hfresh ->]]].
  destruct (init_extern_typed (fun _ => TUnit) _ _ Hext) as [Γ0 [_ Hab0]].
  destruct (proj_output_typed Γ0 _ _ _ Hout) as [Γ1 [Ha1 [Hv1 Hab1]]].
  exists Γ1; apply labels_typed_vals; unfold state_vals; cbn [vars anons abs locv inv retv concat].
  rewrite app_nil_r.
  constructor; [apply val_typed_bot |]; constructor; [exact Hv1 |]; constructor; [apply val_typed_bot |].
  rewrite app_nil_l; apply Forall_app; split; [| exact Hab1].
  apply Forall_forall; intros e He; rewrite Forall_forall in Hab0.
  apply (val_typed_agree Γ0); [| exact (Hab0 e He)].
  intros l Hl; apply Ha1; exact (Hfresh l (ex_intro _ e (conj He Hl))).
Qed.

Lemma op_evals_val_locs (o : state) (op : op) (v : val) (o' : state) (l : loc) :
  op_evals o op v o' -> val_contains_loc l v -> state_contains_loc l o.
Proof.
  induction 1; intro H'.
  - destruct H as [pi [[_ Hv] _]]; destruct H' as [? dp ? u Hd Hb].
    apply (SCL _ (fst pi, snd pi ++ dp) u); [| exact Hb].
    apply fp_applies_app; exists v; split; [destruct pi; exact Hv | exact Hd].
  - rewrite Decide.val_locs_spec in H'; simpl in H'; rewrite in_app_iff in H'; destruct H' as [H'|H'].
    + apply IHop_evals1; rewrite Decide.val_locs_spec; exact H'.
    + apply (op_evals_locs _ _ _ _ _ H), IHop_evals2; rewrite Decide.val_locs_spec; exact H'.
  - apply IHop_evals; rewrite Decide.val_locs_spec in *; exact H'.
  - apply IHop_evals; rewrite Decide.val_locs_spec in *; exact H'.
  - rewrite Decide.val_locs_spec in H'; destruct H'.
Qed.

Lemma call_evals_typed (pr : program) (o : state) (p : place) (f : fn) (op : op) (o' : state) :
  well_typed o -> call_evals pr o p f op o' -> well_typed o'.
Proof.
  intros [Γ Ht] [t [ys [t_ret [body [_ [op_v [o1 [Hop [Hty [a_sigs [v_out [Hsig Hav]]]]]]]]]]]].
  destruct (op_evals_typed _ _ _ _ _ Ht Hop) as [Ht1 Hv].
  destruct Hsig as [o op_v t_ret a_in v_out a_outs Hin Hout Hfresh].
  destruct (proj_output_typed Γ _ _ _ Hout) as [Γ' [Ha [Hvo Hao]]].
  exists Γ'.
  apply (assign_val_evals_typed _ (push_abs (a_in ++ a_outs) o1) p v_out); [| exact Hvo | exact Hav].
  apply push_abs_typed.
  - apply (labels_typed_agree Γ); [| exact Ht1].
    intros l Hl; apply Ha; intro C; exact (Hfresh l C (op_evals_locs _ _ _ _ _ Hop Hl)).
  - apply Forall_app; split; [| exact Hao].
    apply (proj_input_typed Γ' op_v); [| exact Hin].
    apply (val_typed_agree Γ); [| exact Hv].
    intros l Hl; apply Ha; intro C; exact (Hfresh l C (op_evals_val_locs _ _ _ _ _ Hop Hl)).
Qed.

(** * Statements *)

Lemma stmt_evals_typed (pr : program) (o : state) (s : stmt) (res : list (res * state)) :
  well_typed o -> stmt_evals pr o s res -> Forall (fun r => well_typed (snd r)) res.
Proof.
  intros Ht H; revert Ht.
  apply (SymSem.stmt_evals_easy_induction pr (fun o s res => well_typed o -> Forall (fun r => well_typed (snd r)) res))
    with (s := s); try exact H; clear o s res H.
  - intros o Ht; constructor; [exact Ht | constructor].
  - intros o Ht; constructor; [exact Ht | constructor].
  - intros o s0 s1 s0_res s_sharp_is _ IH0 _ IH1 Ht.
    specialize (IH0 Ht); apply Forall_app; split.
    + assert (Hu : Forall well_typed (unit_states s0_res)).
      { clear - IH0; induction IH0 as [| [[] o'] rs Hr _ IH]; simpl; [constructor | ..];
          try exact IH; constructor; [exact Hr | exact IH]. }
      clear - IH1 Hu; induction IH1 as [| oi si os ss Hi _ IH]; [constructor |].
      inversion Hu; subst; simpl; apply Forall_app; split; [apply Hi; assumption | apply IH; assumption].
    + unfold non_unit; apply Forall_forall; intros r Hr; rewrite filter_In in Hr.
      rewrite Forall_forall in IH0; apply IH0, Hr.
  - intros o p rv o' Ha Ht; constructor; [exact (assign_evals_typed _ _ _ _ Ht Ha) | constructor].
  - intros o o0 o1 p pi pi' v pr' l stm0 stm1 t0 t1 s0 s1 _ _ Hu0 Hu1 _ IH0 _ IH1 Ht.
    apply Forall_app; split.
    + apply IH0; apply (state_updates_no_locs_typed _ _ _ _ Ht (VP.no_locs_left_of _ t1 (VP.sym_of_no_locs t0)) Hu0).
    + apply IH1; apply (state_updates_no_locs_typed _ _ _ _ Ht (VP.no_locs_right_of _ t0 (VP.sym_of_no_locs t1)) Hu1).
  - intros; auto.
  - intros; auto.
  - intros o0 o1 s res He _ IH Ht; apply IH; exact (env_reorg_typed _ _ Ht He).
  - intros o p f op o' Hc Ht; constructor; [exact (call_evals_typed _ _ _ _ _ _ Ht Hc) | constructor].
  - intros o Ht; constructor; [exact Ht | constructor].
Qed.
