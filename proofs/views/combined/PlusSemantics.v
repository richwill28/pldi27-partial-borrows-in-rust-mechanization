(*! Lemmas about [semantics/views/combined/PlusSemantics.v]: every write, every
    reorganisation and every refinement step keeps the type of each frame
    slot, so the two sides of the simulation compute the same [place_type]
    for the borrows they evaluate. *)

Require Import Mechanization.semantics.views.combined.PlusSemantics.
Require Export Mechanization.proofs.views.combined.operations.ValueOperations.
Require Import Mechanization.semantics.common.data.Base Mechanization.proofs.common.lib Mechanization.proofs.common.operations.CommonOperations.
Require Import Mechanization.proofs.views.common.operations.ViewsOperations.
Require Import Mechanization.proofs.views.symbolic.operations.ValueOperations.
Require Import Mechanization.proofs.views.spec.StateWF.
Require Import Mechanization.proofs.views.combined.FreshLabel.
From Stdlib Require Import List Arith Lia Relations.Relation_Operators.
Import ListNotations.

Definition fp_is_prefix (pref pi : full_path) : Prop :=
  (fst pref) = fst pi /\ (dp_is_prefix (snd pref) (snd pi)).

Definition fp_nested (pi1 pi2 : full_path) : Prop :=
  fp_is_prefix pi1 pi2 \/ fp_is_prefix pi2 pi1.

Definition fp_disjoint (pi1 pi2 : full_path) : Prop :=
  ~ (fp_nested pi1 pi2).

(** The path of the entry's content. *)
Definition fea_content (fea : full_entry_addr) : full_path :=
  (fst fea, fst (snd fea) ++ [PiUnbor (snd (snd fea))]).

Scheme to_abs_mut := Induction for to_abs Sort Prop
  with entry_to_abs_mut := Induction for entry_to_abs Sort Prop
  with content_to_abs_mut := Induction for content_to_abs Sort Prop.

Definition fea_of (fp : full_path) (q : viewpoint) : full_entry_addr :=
  (fst fp, (snd fp, q)).

(** The part of the reference the entry covers. *)
Definition fea_vp (fea : full_entry_addr) : viewpoint :=
  snd (snd fea).

Lemma fea_path_of fp q : fea_path (fea_of fp q) = fp.
Proof. destruct fp; reflexivity. Qed.

Lemma fea_vp_of fp q : fea_vp (fea_of fp q) = q.
Proof. reflexivity. Qed.

Lemma fea_applies_inv fea o b :
  fea_applies fea o b ->
  exists t bc, fp_applies (fea_path fea) o (VBorrow t bc) /\ vp_applies (fea_vp fea) bc b.
Proof.
  intros (bigv & Hg & t & bc & Hd & He); exists t, bc; split; [exists bigv; split |]; assumption.
Qed.

Lemma fea_applies_at fp q o t bc b :
  fp_applies fp o (VBorrow t bc) -> vp_applies q bc b -> fea_applies (fea_of fp q) o b.
Proof. intros (bigv & Hg & Hd) He; exists bigv; split; [exact Hg | exists t, bc; split; assumption]. Qed.

Lemma state_updates_entry_inv fea o b' o' :
  state_updates_entry fea o b' o' ->
  exists t bc bc',
    fp_applies (fea_path fea) o (VBorrow t bc) /\
    borrow_updates (fea_vp fea) bc b' bc' /\
    state_updates (fea_path fea) o (VBorrow t bc') o'.
Proof.
  intros (bigv & bigv' & Hg & (t & bc & bc' & Hd & Hr & Hv) & Hs).
  exists t, bc, bc'; split; [exists bigv; split; assumption |].
  split; [exact Hr | exists bigv, bigv'; repeat split; assumption].
Qed.

Lemma state_updates_entry_at fp q o t bc b' bc' o' :
  fp_applies fp o (VBorrow t bc) -> borrow_updates q bc b' bc' ->
  state_updates fp o (VBorrow t bc') o' -> state_updates_entry (fea_of fp q) o b' o'.
Proof.
  intros (bigv & Hg & Hd) Hr (bigv1 & bigv' & Hg1 & Hv & Hs).
  rewrite Hg in Hg1; injection Hg1 as <-.
  exists bigv, bigv'; split; [exact Hg | split; [exists t, bc, bc'; repeat split; assumption | exact Hs]].
Qed.

Definition frame_tys (f : frame) : ty * ty * ty := (ty_of (locv f), ty_of (inv f), ty_of (retv f)).

Definition state_tys (o : state) : list (ty * ty * ty) := map frame_tys (frames o).

Lemma frame_set_tys x v f : ty_of v = ty_of (frame_get x f) -> frame_tys (frame_set x v f) = frame_tys f.
Proof. destruct x, f; unfold frame_tys; simpl; intro E; rewrite E; reflexivity. Qed.

Lemma state_set_va_tys va v o o' u :
  state_set_va va v o o' -> state_get_va va o = Some u -> ty_of v = ty_of u -> state_tys o' = state_tys o.
Proof.
  destruct 1 as [n v fr an an' ab _ | n x v fr fr' f an ab Hf Hu | i v hd tl a a' fr an abb aba _];
    intros Hg E; unfold state_tys; simpl; try reflexivity.
  simpl in Hg; rewrite Hf in Hg; simpl in Hg; injection Hg as <-.
  inversion Hu as [i w l l' hd vp tl El El' Hlen]; subst.
  assert (Hvp : vp = f).
  { rewrite nth_error_app2 in Hf by apply le_n; rewrite PeanoNat.Nat.sub_diag in Hf.
    simpl in Hf; injection Hf as ->; reflexivity. }
  subst vp; rewrite !map_app; simpl; rewrite (frame_set_tys _ _ _ E); reflexivity.
Qed.

Lemma state_updates_tys fp o w o' : state_updates fp o w o' -> state_tys o' = state_tys o.
Proof.
  intros [b [b' [Hg [Hv Hs]]]].
  exact (state_set_va_tys _ _ _ _ _ Hs Hg (val_updates_ty _ _ _ _ Hv)).
Qed.

Lemma push_anon_tys v o : state_tys (push_anon v o) = state_tys o.
Proof. reflexivity. Qed.

Lemma push_abs_tys a o : state_tys (push_abs a o) = state_tys o.
Proof. reflexivity. Qed.

Lemma give_back_applies (fp : full_path) (w : val) (o : state) (v : val) (o' : state) :
  give_back fp w o v o' -> fp_applies fp o w.
Proof.
  destruct 1 as [fp w o v o' _ Hw _ | v e FR an abs_hd a_hd a_tl abs_tl _]; [exact Hw |].
  exists e; split; [| constructor]; simpl; unfold get_abs; simpl.
  rewrite nth_error_app2, Nat.sub_diag by lia; simpl.
  rewrite nth_error_app2, Nat.sub_diag by lia; reflexivity.
Qed.

Lemma give_back_tys fp w o v o' : give_back fp w o v o' -> state_tys o' = state_tys o.
Proof. destruct 1; [exact (state_updates_tys _ _ _ _ H1) | reflexivity]. Qed.

Lemma relabel_state_tys l0 l1 o : state_tys (relabel_state l0 l1 o) = state_tys o.
Proof.
  unfold state_tys, relabel_state; simpl; rewrite map_map; apply map_ext; intro f.
  unfold frame_tys; simpl; rewrite !relabel_val_ty; reflexivity.
Qed.

Lemma state_updates_entry_tys fea o b' o' : state_updates_entry fea o b' o' -> state_tys o' = state_tys o.
Proof.
  intro H; destruct (state_updates_entry_inv _ _ _ _ H) as (? & ? & ? & _ & _ & Hu).
  exact (state_updates_tys _ _ _ _ Hu).
Qed.

Lemma replace_entries_at_tys feas olds news o o' :
  replace_entries_at feas olds news o o' -> state_tys o' = state_tys o.
Proof. induction 1; [reflexivity | rewrite (state_updates_entry_tys _ _ _ _ H1); exact IHreplace_entries_at]. Qed.

Lemma env_reorg_tys o o' : env_reorg o o' -> state_tys o' = state_tys o.
Proof.
  destruct 1; try reflexivity.
  all: try match goal with H : state_updates_entry _ _ _ ?a, G : give_back _ _ ?a _ _ |- _ =>
    rewrite (give_back_tys _ _ _ _ _ G); exact (state_updates_entry_tys _ _ _ _ H) end.
  all: try match goal with H : state_updates_entry _ _ _ _ |- _ => exact (state_updates_entry_tys _ _ _ _ H) end.
  all: try match goal with H : give_back _ _ _ _ _ |- _ => exact (give_back_tys _ _ _ _ _ H) end.
  all: match goal with H : state_updates _ _ _ _ |- _ => exact (state_updates_tys _ _ _ _ H) end.
Qed.

Lemma le1_tys o o' : le1 o o' -> state_tys o' = state_tys o.
Proof.
  destruct 1; try reflexivity;
    try (subst; match goal with H : state_updates_entry _ _ _ _ |- _ => rewrite push_anon_tys; exact (state_updates_entry_tys _ _ _ _ H) end); try (subst; match goal with H : state_updates _ _ _ _ |- _ => exact (state_updates_tys _ _ _ _ H) end); try match goal with H : give_back _ _ _ _ _ |- _ => exact (give_back_tys _ _ _ _ _ H) end; try apply relabel_state_tys.
  match goal with H : replace_entries _ _ _ _ |- _ => destruct H as [feas H];
    rewrite push_abs_tys; exact (replace_entries_at_tys _ _ _ _ _ H) end.
Qed.

Lemma le_sharp_tys o o' : le_sharp o o' -> state_tys o' = state_tys o.
Proof.
  induction 1; [exact (le1_tys _ _ H) | reflexivity | congruence].
Qed.

Lemma state_get_ty x o o' :
  state_tys o' = state_tys o -> option_map ty_of (state_get x o') = option_map ty_of (state_get x o).
Proof.
  unfold state_tys, state_get; destruct (frames o) as [|f fr], (frames o') as [|f' fr']; simpl;
    intro E; try discriminate; [reflexivity|].
  assert (Ef : frame_tys f' = frame_tys f) by congruence.
  unfold frame_tys in Ef; destruct x; simpl; inversion Ef; reflexivity.
Qed.

(** The type a borrow reads: the same on both sides of a refinement. *)
Lemma place_type_tys p o o' : state_tys o' = state_tys o -> place_type o' p = place_type o p.
Proof.
  intro E; pose proof (state_get_ty (snd p) _ _ E) as Eg; unfold place_type.
  destruct (state_get (snd p) o), (state_get (snd p) o'); simpl in Eg; try discriminate; [|reflexivity].
  injection Eg as ->; reflexivity.
Qed.

Lemma place_type_le_sharp p o o' : le_sharp o o' -> place_type o' p = place_type o p.
Proof. intro H; apply place_type_tys, le_sharp_tys, H. Qed.

(** * Reads and writes *)

Lemma fp_applies_det fp o u1 u2 : fp_applies fp o u1 -> fp_applies fp o u2 -> u1 = u2.
Proof.
  intros [b [Hg Hd]] [b' [Hg' Hd']]; rewrite Hg in Hg'; injection Hg' as <-.
  exact (dp_applies_det _ _ _ _ Hd Hd').
Qed.

Lemma fp_applies_app fp s o w u :
  fp_applies fp o w -> dp_applies s w u -> fp_applies (fst fp, snd fp ++ s) o u.
Proof. intros [b [Hg Hd]] Hs; exists b; split; [exact Hg | exact (dp_applies_app _ _ _ _ _ Hd Hs)]. Qed.

Definition state_set_fun (va : val_addr) (v : val) (o : state) : state :=
  match va with
  | Inframes n x =>
    match nth_error (frames o) n with
    | Some f => {| frames := list_set n (frame_set x v f) (frames o); anons := anons o; abs := abs o |}
    | None => o
    end
  | Anon n => {| frames := frames o; anons := list_set n v (anons o); abs := abs o |}
  | InAbs r i =>
    match nth_error (abs o) r with
    | Some a => {| frames := frames o; anons := anons o; abs := list_set r (list_set i v a) (abs o) |}
    | None => o
    end
  end.

Lemma state_set_va_fun va v o o' : state_set_va va v o o' -> o' = state_set_fun va v o.
Proof.
  destruct 1 as [n v fr an an' ab Hlu | n x v fr fr' f an ab Hn Hlu | i v ahd atl a a' fr an ab0 ab1 Hlu]; simpl.
  - rewrite (list_update_list_set _ _ _ _ Hlu); reflexivity.
  - rewrite Hn, (list_update_list_set _ _ _ _ Hlu); reflexivity.
  - unfold ab0, ab1; simpl; rewrite nth_error_length, (list_update_list_set _ _ _ _ Hlu), list_set_app; reflexivity.
Qed.

Lemma state_set_fun_va va v o : state_get_va va o <> None -> state_set_va va v o (state_set_fun va v o).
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

Lemma state_get_va_after_set va v o o' : state_set_va va v o o' -> state_get_va va o' = Some v.
Proof.
  destruct 1 as [n v fr an an' ab Hlu | n x v fr fr' f an ab Hn Hlu | i v ahd atl a a' fr an ab0 ab1 Hlu]; simpl.
  - exact (list_update_at _ _ _ _ Hlu).
  - rewrite (list_update_at _ _ _ _ Hlu); simpl; destruct x; reflexivity.
  - unfold ab1, get_abs; simpl; rewrite nth_error_length; exact (list_update_at _ _ _ _ Hlu).
Qed.

Lemma val_addr_eq_dec (a b : val_addr) : {a = b} + {a <> b}.
Proof. decide equality; try apply Nat.eq_dec; decide equality. Qed.

Lemma frame_get_set_other x y v f : y <> x -> frame_get y (frame_set x v f) = frame_get y f.
Proof. destruct x, y; simpl; congruence. Qed.

Lemma state_set_va_other va va' v o o' :
  state_set_va va v o o' -> va' <> va -> state_get_va va' o' = state_get_va va' o.
Proof.
  intros H Hne; rewrite (state_set_va_fun _ _ _ _ H).
  destruct o as [fr an ab]; destruct va as [n x | n | r i], va' as [n' x' | n' | r' i']; simpl in *; try reflexivity.
  - destruct (nth_error fr n) as [f|] eqn:Hf; simpl; [| reflexivity].
    destruct (Nat.eq_dec n' n) as [-> | Hn].
    + rewrite (nth_error_list_set n _ fr ltac:(rewrite Hf; discriminate)), Hf; simpl.
      f_equal; apply frame_get_set_other; intro E; apply Hne; subst; reflexivity.
    + rewrite nth_error_list_set_other by congruence; reflexivity.
  - destruct (nth_error fr n) as [f|] eqn:Hf; cbn [frames anons abs]; rewrite ?Hf; reflexivity.
  - destruct (nth_error fr n) as [f|] eqn:Hf; cbn [frames anons abs]; rewrite ?Hf; reflexivity.
  - rewrite nth_error_list_set_other by congruence; reflexivity.
  - unfold get_abs; simpl; destruct (nth_error ab r) as [a|]; reflexivity.
  - unfold get_abs; simpl; destruct (nth_error ab r) as [a|]; reflexivity.
  - unfold get_abs in *; simpl in *.
    destruct (nth_error ab r) as [a|] eqn:Ha; simpl; [| reflexivity].
    destruct (Nat.eq_dec r' r) as [-> | Hr].
    + rewrite (nth_error_list_set r _ ab ltac:(rewrite Ha; discriminate)), Ha.
      destruct (Nat.eq_dec i' i) as [-> | Hi]; [exfalso; apply Hne; reflexivity |].
      rewrite nth_error_list_set_other by congruence; reflexivity.
    + rewrite nth_error_list_set_other by congruence; reflexivity.
Qed.

Lemma state_updates_applies fp o w o' : state_updates fp o w o' -> fp_applies fp o' w.
Proof.
  intros (b & b' & Hg & Hv & Hs); exists b'.
  split; [exact (state_get_va_after_set _ _ _ _ Hs) | exact (val_updates_applies _ _ _ _ Hv)].
Qed.

Lemma state_updates_exists fp o old w : fp_applies fp o old -> ty_of w = ty_of old -> exists o', state_updates fp o w o'.
Proof.
  intros [b [Hg Hd]] Hty.
  destruct (val_updates_exists _ _ _ _ Hd Hty) as [b' Hb'].
  exists (state_set_fun (fst fp) b' o), b, b'; split; [exact Hg | split; [exact Hb' |]].
  apply state_set_fun_va; rewrite Hg; discriminate.
Qed.

Lemma state_updates_old fp o w o' : state_updates fp o w o' -> exists old, fp_applies fp o old /\ ty_of w = ty_of old.
Proof.
  intros (b & b' & Hg & Hv & _); destruct (val_updates_old _ _ _ _ Hv) as [old [Hd Hty]].
  exists old; split; [exists b; split; assumption | exact Hty].
Qed.

Lemma fp_disjoint_dp va a b : fp_disjoint (va, a) (va, b) -> dp_disjoint a b.
Proof. intros H [Hp|Hp]; apply H; [left|right]; split; [reflexivity | exact Hp | reflexivity | exact Hp]. Qed.

Lemma fp_disjoint_sym a b : fp_disjoint a b -> fp_disjoint b a.
Proof. intros H [Hp|Hp]; apply H; [right|left]; exact Hp. Qed.

Lemma state_updates_disjoint fp1 fp2 o w o' u :
  fp_disjoint fp1 fp2 -> state_updates fp2 o w o' -> fp_applies fp1 o u -> fp_applies fp1 o' u.
Proof.
  destruct fp1 as [va1 dp1], fp2 as [va2 dp2].
  intros Hd (b & b' & Hg & Hv & Hs) [c [Hc Hdc]]; simpl in *.
  destruct (val_addr_eq_dec va1 va2) as [->|Hne].
  - rewrite Hg in Hc; injection Hc as <-.
    exists b'; split; [exact (state_get_va_after_set _ _ _ _ Hs) |].
    apply (val_updates_disjoint dp2 dp1 b w); [| exact Hv | exact Hdc].
    apply (fp_disjoint_dp va2); exact (fp_disjoint_sym _ _ Hd).
  - exists c; split; [simpl; rewrite (state_set_va_other _ _ _ _ _ Hs Hne); exact Hc | exact Hdc].
Qed.

(** * Writes as functions *)

Definition vp_eqb (a b : viewpoint) : bool :=
  match a, b with
  | VPEpsilon, VPEpsilon | VP0, VP0 | VP1, VP1 => true
  | _, _ => false
  end.

Lemma vp_eqb_refl q : vp_eqb q q = true.
Proof. destruct q; reflexivity. Qed.

Lemma vp_eqb_neq q q' : q <> q' -> vp_eqb q q' = false.
Proof. destruct q, q'; simpl; congruence. Qed.

Lemma vp_eqb_true q q' : vp_eqb q q' = true -> q = q'.
Proof. destruct q, q'; simpl; congruence. Qed.

(** The entry covering part [q] becomes [h] of itself. *)
Definition content_upd (q : viewpoint) (h : borrow_entry -> borrow_entry) (bc : borrow_content) : borrow_content :=
  match bc with
  | SingleBorrow q' b => if vp_eqb q q' then SingleBorrow q' (h b) else bc
  | DoubleBorrow b0 b1 =>
      match q with
      | VP0 => DoubleBorrow (h b0) b1
      | VP1 => DoubleBorrow b0 (h b1)
      | VPEpsilon => bc
      end
  end.

Definition entry_map (f : val -> val) (b : borrow_entry) : borrow_entry :=
  match b with
  | BMut l a => BMut l (f a)
  | _ => b
  end.

Lemma content_upd_applies q bc b h : vp_applies q bc b -> vp_applies q (content_upd q h bc) (h b).
Proof. inversion 1; subst; simpl; rewrite ?vp_eqb_refl; constructor. Qed.

Lemma content_upd_other q q' bc b h : q' <> q -> vp_applies q' bc b -> vp_applies q' (content_upd q h bc) b.
Proof.
  intros Hne H; inversion H; subst; simpl.
  - rewrite (vp_eqb_neq _ _ (fun E => Hne (eq_sym E))); constructor.
  - destruct q; [constructor | congruence | constructor].
  - destruct q; [constructor | constructor | congruence].
Qed.

Lemma content_upd_back q q' bc b h : q' <> q -> vp_applies q' (content_upd q h bc) b -> vp_applies q' bc b.
Proof.
  intros Hne H; destruct bc as [q0 b0 | b0 b1]; simpl in H.
  - destruct (vp_eqb q q0) eqn:E; [apply vp_eqb_true in E; subst; inversion H; congruence | exact H].
  - destruct q; inversion H; subst; try congruence; constructor.
Qed.

Lemma content_upd_same q bc b h : vp_applies q (content_upd q h bc) b -> exists b0, vp_applies q bc b0 /\ b = h b0.
Proof.
  intro H; destruct bc as [q0 b0 | b0 b1]; simpl in H.
  - destruct (vp_eqb q q0) eqn:E; [apply vp_eqb_true in E; subst; inversion H; subst; eexists; split; [constructor | reflexivity] |].
    inversion H; subst; rewrite vp_eqb_refl in E; discriminate.
  - destruct q; inversion H; subst; eexists; split; constructor || reflexivity.
Qed.

Lemma content_upd_ext_at q bc b h h' : vp_applies q bc b -> h b = h' b -> content_upd q h bc = content_upd q h' bc.
Proof. inversion 1; subst; simpl; intro E; rewrite ?vp_eqb_refl, ?E; reflexivity. Qed.

Lemma content_upd_ext q h h' bc : (forall b, h b = h' b) -> content_upd q h bc = content_upd q h' bc.
Proof. intro E; destruct bc; simpl; [destruct (vp_eqb q v) | destruct q]; rewrite ?E; reflexivity. Qed.

Lemma content_upd_comp q h h' bc : content_upd q h (content_upd q h' bc) = content_upd q (fun b => h (h' b)) bc.
Proof. destruct bc as [q0 b | b0 b1]; simpl; [destruct (vp_eqb q q0) eqn:E; simpl; rewrite ?E |]; try destruct q; reflexivity. Qed.

Lemma content_upd_comm q q' h h' bc :
  q <> q' -> content_upd q h (content_upd q' h' bc) = content_upd q' h' (content_upd q h bc).
Proof. intro Hne; destruct bc as [q0 b | b0 b1]; destruct q, q'; try destruct q0; simpl; first [reflexivity | congruence]. Qed.

Lemma borrow_updates_upd q bc b b' bc' :
  vp_applies q bc b -> borrow_updates q bc b' bc' -> bc' = content_upd q (fun _ => b') bc.
Proof. intros He Hb; inversion Hb; subst; inversion He; subst; simpl; rewrite ?vp_eqb_refl; reflexivity. Qed.

Lemma borrow_updates_intro q bc b b' : vp_applies q bc b -> borrow_updates q bc b' (content_upd q (fun _ => b') bc).
Proof. inversion 1; subst; simpl; rewrite ?vp_eqb_refl; constructor. Qed.

(** The mutable entry covering part [q] gets its content mapped by [f]. *)
Definition content_map (q : viewpoint) (f : val -> val) (bc : borrow_content) : borrow_content :=
  content_upd q (entry_map f) bc.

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
      | PiUnbor q, VBorrow t bc => VBorrow t (content_map q (val_map d' f) bc)
      | _, _ => v
      end
  end.

Definition val_set (d : direct_path) (v w : val) : val := val_map d (fun _ => w) v.

Lemma val_map_applies d v u f : dp_applies d v u -> dp_applies d (val_map d f v) (f u).
Proof.
  induction 1; simpl; try (constructor; assumption).
  eapply DPUnbor; [exact (content_upd_applies _ _ _ (entry_map (val_map dp f)) H) | exact IHdp_applies].
Qed.

Lemma val_map_ext d f g v : (forall x, f x = g x) -> val_map d f v = val_map d g v.
Proof.
  revert v; induction d as [| seg d IH]; intros v E; simpl; [apply E |].
  destruct seg as [| [| [| n]] | q], v; try reflexivity; try (f_equal; apply IH; exact E).
  f_equal; apply content_upd_ext; intros [l a | |]; simpl; rewrite ?IH by exact E; reflexivity.
Qed.

Lemma val_map_at d v u f : dp_applies d v u -> val_map d f v = val_map d (fun _ => f u) v.
Proof.
  induction 1; simpl; try reflexivity; try (f_equal; exact IHdp_applies).
  f_equal; apply (content_upd_ext_at _ _ _ _ _ H); simpl; rewrite IHdp_applies; reflexivity.
Qed.

Lemma val_map_app d s f v : val_map (d ++ s) f v = val_map d (val_map s f) v.
Proof.
  revert v; induction d as [| seg d IH]; intro v; [reflexivity |].
  destruct seg as [| [| [| n]] | q], v; simpl; try reflexivity; try (f_equal; apply IH).
  f_equal; apply content_upd_ext; intros [l a | |]; simpl; rewrite ?IH; reflexivity.
Qed.

Lemma val_map_comp d f g v : val_map d f (val_map d g v) = val_map d (fun x => f (g x)) v.
Proof.
  revert v; induction d as [| seg d IH]; intro v; [reflexivity |].
  destruct seg as [| [| [| n]] | q], v; simpl; try reflexivity; try (f_equal; apply IH).
  f_equal; unfold content_map; rewrite content_upd_comp; apply content_upd_ext; intros [l a | |]; simpl; rewrite ?IH; reflexivity.
Qed.

Lemma val_map_disjoint_applies d d' f v u :
  dp_disjoint d d' -> dp_applies d' v u -> dp_applies d' (val_map d f v) u.
Proof.
  intros Hd H; revert d Hd; induction H as [v | v0 v1 v dp Hv IH | v0 v1 v dp Hv IH | v0 v t dp Hv IH
                                         | v0 v t dp Hv IH | v0 v l dp Hv IH | t bc q l v0 v dp He Hv IH];
    intros d Hd; [exfalso; exact (dp_disjoint_nil_r _ Hd) | ..].
  all: destruct d as [| s d]; [exfalso; exact (dp_disjoint_nil_l _ Hd) |].
  all: destruct (dp_segment_eq_dec s (PiProj 0)) as [-> | Hs0];
    [| destruct (dp_segment_eq_dec s (PiProj 1)) as [-> | Hs1];
       [| destruct (dp_segment_eq_dec s PiUnloan) as [-> | Hs2]]].
  all: try (simpl; constructor; apply IH; exact (dp_disjoint_cons _ _ _ Hd)).
  all: try (simpl; econstructor; eassumption).
  all: destruct s as [| [| [| n]] | q']; try congruence; simpl; try (econstructor; eassumption).
  destruct (viewpoint_eq_dec q' q) as [-> | Hq].
  - eapply DPUnbor; [exact (content_upd_applies _ _ _ (entry_map (val_map d f)) He) |].
    apply IH; exact (dp_disjoint_cons _ _ _ Hd).
  - eapply DPUnbor; [exact (content_upd_other _ _ _ _ _ (fun E => Hq (eq_sym E)) He) | exact Hv].
Qed.

Lemma val_map_comm d1 d2 f g v :
  dp_disjoint d1 d2 -> val_map d1 f (val_map d2 g v) = val_map d2 g (val_map d1 f v).
Proof.
  revert d2 v; induction d1 as [| s1 d1 IH]; intros d2 v Hd; [exfalso; exact (dp_disjoint_nil_l _ Hd) |].
  destruct d2 as [| s2 d2]; [exfalso; exact (dp_disjoint_nil_r _ Hd) |].
  destruct (dp_segment_eq_dec s1 s2) as [<- | Hs].
  - pose proof (dp_disjoint_cons _ _ _ Hd) as Hd'.
    destruct s1 as [| [| [| n]] | q], v; simpl; try reflexivity; f_equal; try (apply IH; exact Hd').
    unfold content_map; rewrite !content_upd_comp; apply content_upd_ext; intros [l a | |]; simpl; rewrite ?IH by exact Hd'; reflexivity.
  - destruct s1 as [| [| [| n]] | q], s2 as [| [| [| n']] | q'], v; simpl; try reflexivity; try congruence.
    f_equal; apply content_upd_comm; congruence.
Qed.

Lemma val_map_below d s v u f x :
  dp_applies d v u -> dp_applies (d ++ s) (val_map d f v) x -> dp_applies s (f u) x.
Proof.
  intros H Hx; destruct (dp_applies_split _ _ _ _ Hx) as (y & Hy & Hs).
  rewrite (dp_applies_det _ _ _ _ Hy (val_map_applies _ _ _ f H)) in Hs; exact Hs.
Qed.

Lemma val_updates_set d v w v' :
  val_updates d v w v' <-> (exists u, dp_applies d v u /\ ty_of w = ty_of u) /\ v' = val_set d v w.
Proof.
  unfold val_set; split.
  - induction 1; simpl.
    1: split; [exists v; split; [constructor | exact H] | reflexivity].
    all: destruct IHval_updates as [[u [Hd Ht]] E]; split; [exists u; split; [| exact Ht] | subst; try reflexivity].
    all: try (constructor; exact Hd).
    + eapply DPUnbor; eassumption.
    + f_equal; rewrite (borrow_updates_upd _ _ _ _ _ H H1); unfold content_map.
      exact (content_upd_ext_at _ _ _ (fun _ => BMut l (val_map pi (fun _ => w) v_old)) (entry_map (val_map pi (fun _ => w))) H eq_refl).
  - intros [[u [Hd Ht]] ->]; revert w Ht; induction Hd; intros w Ht; simpl.
    1: constructor; exact Ht.
    all: try (constructor; apply IHHd; exact Ht).
    econstructor; [exact H | exact (IHHd w Ht) |].
    unfold content_map; rewrite <- (content_upd_ext_at _ _ _ (fun _ => BMut l (val_map dp (fun _ => w) v0)) (entry_map (val_map dp (fun _ => w))) H eq_refl).
    exact (borrow_updates_intro _ _ _ _ H).
Qed.

Lemma val_set_ty d v u w : dp_applies d v u -> ty_of w = ty_of u -> ty_of (val_set d v w) = ty_of v.
Proof.
  intros Hd Ht; apply (val_updates_ty d v w).
  apply val_updates_set; split; [exists u; split; assumption | reflexivity].
Qed.

(** What a node is apart from its children. *)
Definition entry_shape (b : borrow_entry) : borrow_entry :=
  match b with
  | BMut l a => BMut l (VBot (ty_of a))
  | _ => b
  end.

Definition node_shape (v : val) : val :=
  match v with
  | VPair _ _ => VPair VUnit VUnit
  | VLeft _ t => VLeft VUnit t
  | VRight t _ => VRight t VUnit
  | VShrLoan l _ => VShrLoan l VUnit
  | VBorrow t (SingleBorrow q b) => VBorrow t (SingleBorrow q (entry_shape b))
  | VBorrow t (DoubleBorrow b0 b1) => VBorrow t (DoubleBorrow (entry_shape b0) (entry_shape b1))
  | _ => v
  end.

Lemma val_map_ty d v u f : dp_applies d v u -> ty_of (f u) = ty_of u -> ty_of (val_map d f v) = ty_of v.
Proof. intros H E; rewrite (val_map_at _ _ _ f H); exact (val_set_ty _ _ _ _ H E). Qed.

Lemma node_shape_map seg s f v u :
  dp_applies (seg :: s) v u -> ty_of (f u) = ty_of u -> node_shape (val_map (seg :: s) f v) = node_shape v.
Proof.
  intros H E; inversion H as [| ? ? ? ? Hd | ? ? ? ? Hd | ? ? ? ? Hd | ? ? ? ? Hd | ? ? ? ? Hd | t bc q l a ? ? He Hd]; subst; try reflexivity.
  inversion He; subst; simpl; rewrite ?vp_eqb_refl; simpl; rewrite (val_map_ty _ _ _ _ Hd E); reflexivity.
Qed.

Lemma val_map_id d v : val_map d (fun x => x) v = v.
Proof.
  revert v; induction d as [| seg d IH]; intro v; [reflexivity |].
  destruct seg as [| [| [| n]] | q], v; simpl; rewrite ?IH; try reflexivity.
  f_equal; unfold content_map; rewrite (content_upd_ext q _ (fun b => b)) by (intros [l a | |]; simpl; rewrite ?IH; reflexivity).
  destruct b as [q0 b | b0 b1]; simpl; [destruct (vp_eqb q q0) | destruct q]; reflexivity.
Qed.

Lemma val_set_self d v u : dp_applies d v u -> val_set d v u = v.
Proof. intro H; unfold val_set; rewrite <- (val_map_at _ _ _ (fun x => x) H); apply val_map_id. Qed.

(** The entry covering part [q] of a reference takes label [l]. *)
Definition set_label (l : loc) (b : borrow_entry) : borrow_entry :=
  match b with
  | BMut _ v => BMut l v
  | BShared _ t => BShared l t
  | BDead k => BDead k
  end.

Definition relabel_node (q : viewpoint) (l : loc) (u : val) : val :=
  match u with
  | VBorrow t bc => VBorrow t (content_upd q (set_label l) bc)
  | _ => u
  end.

Lemma relabel_node_map q l seg s f u :
  val_map (seg :: s) f (relabel_node q l u) = relabel_node q l (val_map (seg :: s) f u).
Proof.
  destruct u; destruct seg as [| [| [| n]] | q']; simpl; try reflexivity.
  f_equal; unfold content_map; destruct (viewpoint_eq_dec q q') as [<- | Hne].
  - rewrite !content_upd_comp; apply content_upd_ext; intros [? ? | ? ? | ?]; reflexivity.
  - apply content_upd_comm; congruence.
Qed.

Lemma relabel_node_applies q l q' s u x :
  dp_applies (PiUnbor q' :: s) (relabel_node q l u) x <-> dp_applies (PiUnbor q' :: s) u x.
Proof.
  destruct u; simpl; try reflexivity.
  split; intro H; inversion H as [| | | | | | t' bc q0 l0 a ? ? He Hd]; subst.
  - destruct (viewpoint_eq_dec q' q) as [-> | Hne].
    + destruct (content_upd_same _ _ _ _ He) as ([l1 a1 | ? ? | ?] & He' & E); simpl in E; try discriminate.
      injection E as <- <-; econstructor; [exact He' | exact Hd].
    + econstructor; [exact (content_upd_back _ _ _ _ _ Hne He) | exact Hd].
  - destruct (viewpoint_eq_dec q' q) as [-> | Hne].
    + econstructor; [exact (content_upd_applies _ _ _ (set_label l) He) | exact Hd].
    + econstructor; [exact (content_upd_other _ _ _ _ _ Hne He) | exact Hd].
Qed.

Lemma relabel_node_applies_any q l seg s u w :
  dp_applies (seg :: s) (relabel_node q l u) w <-> dp_applies (seg :: s) u w.
Proof.
  destruct seg as [| n | q']; [| | apply relabel_node_applies].
  all: destruct u; simpl; try reflexivity; split; intro H; inversion H.
Qed.

(** ** On states *)

Definition state_map (fp : full_path) (f : val -> val) (o : state) : state :=
  match state_get_va (fst fp) o with
  | Some r => state_set_fun (fst fp) (val_map (snd fp) f r) o
  | None => o
  end.

Definition state_write (fp : full_path) (o : state) (w : val) : state := state_map fp (fun _ => w) o.

Lemma frame_set_set_same x v v' f : frame_set x v (frame_set x v' f) = frame_set x v f.
Proof. destruct x; reflexivity. Qed.

Lemma frame_set_comm x y v w f : x <> y -> frame_set x v (frame_set y w f) = frame_set y w (frame_set x v f).
Proof. destruct x, y; simpl; congruence. Qed.

Lemma state_set_fun_get va r o : state_get_va va o <> None -> state_get_va va (state_set_fun va r o) = Some r.
Proof. intro H; exact (state_get_va_after_set _ _ _ _ (state_set_fun_va _ r _ H)). Qed.

Lemma state_set_fun_get_other va va' r o :
  state_get_va va o <> None -> va' <> va -> state_get_va va' (state_set_fun va r o) = state_get_va va' o.
Proof. intros H Hne; exact (state_set_va_other _ _ _ _ _ (state_set_fun_va _ r _ H) Hne). Qed.

Lemma state_set_fun_same va r1 r2 o : state_set_fun va r2 (state_set_fun va r1 o) = state_set_fun va r2 o.
Proof.
  destruct o as [fr an ab]; destruct va as [n x | n | r i]; simpl.
  - destruct (nth_error fr n) as [f|] eqn:Hf; simpl; [| rewrite Hf; reflexivity].
    rewrite (nth_error_list_set n _ fr ltac:(rewrite Hf; discriminate)), list_set_set_same, frame_set_set_same; reflexivity.
  - rewrite list_set_set_same; reflexivity.
  - destruct (nth_error ab r) as [a|] eqn:Ha; simpl; [| rewrite Ha; reflexivity].
    rewrite (nth_error_list_set r _ ab ltac:(rewrite Ha; discriminate)), !list_set_set_same; reflexivity.
Qed.

Lemma state_set_fun_self va r o : state_get_va va o = Some r -> state_set_fun va r o = o.
Proof.
  destruct o as [fr an ab]; destruct va as [n x | n | p i]; simpl; intro Hg.
  - destruct (nth_error fr n) as [f|] eqn:Hf; [| reflexivity]; simpl in Hg; injection Hg as <-.
    replace (frame_set x (frame_get x f) f) with f by (destruct x, f; reflexivity).
    rewrite (list_set_self _ _ _ Hf); reflexivity.
  - rewrite (list_set_self _ _ _ Hg); reflexivity.
  - unfold get_abs in Hg; simpl in Hg; destruct (nth_error ab p) as [a|] eqn:Ha; [| reflexivity].
    rewrite (list_set_self _ _ _ Hg); f_equal; exact (list_set_self _ _ _ Ha).
Qed.

Lemma state_set_fun_comm va va' r r' o :
  va <> va' -> state_set_fun va r (state_set_fun va' r' o) = state_set_fun va' r' (state_set_fun va r o).
Proof.
  intro Hne; destruct o as [fr an ab]; destruct va as [n x | n | p i], va' as [n' x' | n' | p' i'];
    unfold state_set_fun; cbn [frames anons abs].
  - destruct (PeanoNat.Nat.eq_dec n n') as [<- | Hn].
    + destruct (nth_error fr n) as [f|] eqn:Hf; cbn [frames anons abs]; [| rewrite Hf; reflexivity].
      rewrite !(nth_error_list_set n _ fr ltac:(rewrite Hf; discriminate)), !list_set_set_same, frame_set_comm;
        [reflexivity | congruence].
    + destruct (nth_error fr n) as [f|] eqn:Hf, (nth_error fr n') as [f'|] eqn:Hf'; cbn [frames anons abs];
        rewrite ?nth_error_list_set_other by congruence; rewrite ?Hf, ?Hf'; try reflexivity.
      rewrite list_set_comm by congruence; reflexivity.
  - destruct (nth_error fr n) as [f|] eqn:Hf; cbn [frames anons abs]; rewrite ?Hf; reflexivity.
  - destruct (nth_error fr n) as [f|] eqn:Hf, (nth_error ab p') as [a|] eqn:Ha; cbn [frames anons abs]; rewrite ?Hf, ?Ha; reflexivity.
  - destruct (nth_error fr n') as [f|] eqn:Hf; cbn [frames anons abs]; rewrite ?Hf; reflexivity.
  - rewrite list_set_comm by congruence; reflexivity.
  - destruct (nth_error ab p') as [a|] eqn:Ha; cbn [frames anons abs]; rewrite ?Ha; reflexivity.
  - destruct (nth_error fr n') as [f|] eqn:Hf, (nth_error ab p) as [a|] eqn:Ha; cbn [frames anons abs]; rewrite ?Hf, ?Ha; reflexivity.
  - destruct (nth_error ab p) as [a|] eqn:Ha; cbn [frames anons abs]; rewrite ?Ha; reflexivity.
  - destruct (PeanoNat.Nat.eq_dec p p') as [<- | Hp].
    + destruct (nth_error ab p) as [a|] eqn:Ha; cbn [frames anons abs]; [| rewrite Ha; reflexivity].
      rewrite !(nth_error_list_set p _ ab ltac:(rewrite Ha; discriminate)), !list_set_set_same.
      rewrite list_set_comm by congruence; reflexivity.
    + destruct (nth_error ab p) as [a|] eqn:Ha, (nth_error ab p') as [a'|] eqn:Ha'; cbn [frames anons abs];
        rewrite ?nth_error_list_set_other by congruence; rewrite ?Ha, ?Ha'; try reflexivity.
      rewrite list_set_comm by congruence; reflexivity.
Qed.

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
    rewrite !state_set_fun_same, val_map_comm by exact (fp_disjoint_dp _ _ _ Hd); reflexivity.
  - destruct (state_get_va va o) as [r|] eqn:Hg, (state_get_va va' o) as [r'|] eqn:Hg';
      rewrite ?state_set_fun_get_other by (try rewrite Hg; try rewrite Hg'; congruence);
      rewrite ?Hg, ?Hg'; try reflexivity.
    apply state_set_fun_comm; exact Hne.
Qed.

Lemma state_map_app va d s f o : state_map (va, d ++ s) f o = state_map (va, d) (val_map s f) o.
Proof. unfold state_map; simpl; destruct (state_get_va va o); [rewrite val_map_app |]; reflexivity. Qed.

Lemma state_map_comp fp f g o : state_map fp f (state_map fp g o) = state_map fp (fun x => f (g x)) o.
Proof.
  unfold state_map; destruct (state_get_va (fst fp) o) as [r|] eqn:Hg; [| rewrite Hg; reflexivity].
  rewrite state_set_fun_get by (rewrite Hg; discriminate).
  rewrite state_set_fun_same, val_map_comp; reflexivity.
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
  destruct (dp_applies_split _ _ _ _ Hd') as (w & Hw & Hs); rewrite (dp_applies_det _ _ _ _ Hw Hd) in Hs; exact Hs.
Qed.

(** A label change of one entry is a map of the reference holding it. *)
Lemma state_updates_entry_label fea o b l o1 :
  fea_applies fea o b ->
  (state_updates_entry fea o (set_label l b) o1 <-> o1 = state_map (fea_path fea) (relabel_node (fea_vp fea) l) o).
Proof.
  intro Hb; destruct (fea_applies_inv _ _ _ Hb) as (t & bc & Hp & He).
  rewrite (state_map_at _ _ _ _ Hp); simpl.
  assert (Ebu : borrow_updates (fea_vp fea) bc (set_label l b) (content_upd (fea_vp fea) (set_label l) bc)).
  { rewrite (content_upd_ext_at _ _ _ (set_label l) (fun _ => set_label l b) He eq_refl); exact (borrow_updates_intro _ _ _ _ He). }
  assert (Ety : ty_of (VBorrow t (content_upd (fea_vp fea) (set_label l) bc)) = ty_of (VBorrow t bc)).
  { simpl; rewrite (borrow_updates_view _ _ _ _ _ Ebu He); [reflexivity | destruct b; reflexivity]. }
  split.
  - intro Hu; destruct (state_updates_entry_inv _ _ _ _ Hu) as (t' & bc0 & bc' & Hp' & Hbu & Hup).
    pose proof (fp_applies_det _ _ _ _ Hp Hp') as E; injection E as <- <-.
    rewrite (borrow_updates_upd _ _ _ _ _ He Hbu), <- (content_upd_ext_at _ _ _ (set_label l) (fun _ => set_label l b) He eq_refl) in Hup.
    apply state_updates_write in Hup as [_ ->]; reflexivity.
  - intros ->; destruct fea as [va [d q]].
    apply (state_updates_entry_at (va, d) q o t bc _ _ _ Hp Ebu).
    apply state_updates_write; split; [exists (VBorrow t bc); split; [exact Hp | exact Ety] | reflexivity].
Qed.

Lemma state_write_applies fp o u w : fp_applies fp o u -> fp_applies fp (state_write fp o w) w.
Proof. exact (state_map_applies fp o u (fun _ => w)). Qed.

Lemma state_map_ext fp f g o : (forall x, f x = g x) -> state_map fp f o = state_map fp g o.
Proof. intro E; unfold state_map; destruct (state_get_va (fst fp) o); [rewrite (val_map_ext _ _ _ _ E) |]; reflexivity. Qed.

(** The entry covering part [q] becomes dead. *)
Definition kill_node (q : viewpoint) (k : tyref_mode) (u : val) : val :=
  match u with VBorrow t bc => VBorrow t (content_upd q (fun _ => BDead k) bc) | _ => u end.

Lemma state_updates_entry_kill fea o b k o1 :
  fea_applies fea o b -> entry_mode b = k ->
  (state_updates_entry fea o (BDead k) o1 <-> o1 = state_map (fea_path fea) (kill_node (fea_vp fea) k) o).
Proof.
  intros Hb Ek; destruct (fea_applies_inv _ _ _ Hb) as (t & bc & Hp & He).
  rewrite (state_map_at _ _ _ _ Hp); simpl.
  pose proof (borrow_updates_intro _ _ _ (BDead k) He) as Ebu.
  assert (Ety : ty_of (VBorrow t (content_upd (fea_vp fea) (fun _ => BDead k) bc)) = ty_of (VBorrow t bc))
    by (simpl; rewrite (borrow_updates_view _ _ _ _ _ Ebu He); [reflexivity | exact (eq_sym Ek)]).
  split.
  - intro Hu; destruct (state_updates_entry_inv _ _ _ _ Hu) as (t' & bc0 & bc' & Hp' & Hbu & Hup).
    pose proof (fp_applies_det _ _ _ _ Hp Hp') as E; injection E as <- <-.
    rewrite (borrow_updates_upd _ _ _ _ _ He Hbu) in Hup.
    apply state_updates_write in Hup as [_ ->]; reflexivity.
  - intros ->; destruct fea as [va [d q]].
    apply (state_updates_entry_at (va, d) q o t bc _ _ _ Hp Ebu).
    apply state_updates_write; split; [exists (VBorrow t bc); split; [exact Hp | exact Ety] | reflexivity].
Qed.

Lemma kill_node_map q k seg s f u :
  val_map (seg :: s) f (kill_node q k u) = kill_node q k (val_map (seg :: s) f u).
Proof.
  destruct u; destruct seg as [| [| [| n]] | q']; simpl; try reflexivity.
  f_equal; unfold content_map; destruct (viewpoint_eq_dec q q') as [<- | Hne].
  - rewrite !content_upd_comp; reflexivity.
  - apply content_upd_comm; congruence.
Qed.

Lemma kill_node_applies q k seg s u w :
  seg <> PiUnbor q -> dp_applies (seg :: s) (kill_node q k u) w <-> dp_applies (seg :: s) u w.
Proof.
  intro Hs; destruct u; simpl; try reflexivity.
  split; intro H; inversion H as [| | | | | | t' bc' q' l a ? ? He Hd]; subst;
    (assert (Hne : q' <> q) by congruence); eapply DPUnbor; try exact Hd.
  - exact (content_upd_back _ _ _ _ _ Hne He).
  - exact (content_upd_other _ _ _ _ _ Hne He).
Qed.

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

Lemma map_keeps_shared seg s f tb bc q k T :
  vp_applies q bc (BShared k T) -> exists bc', val_map (seg :: s) f (VBorrow tb bc) = VBorrow tb bc' /\ vp_applies q bc' (BShared k T).
Proof.
  intro He; destruct seg as [| m | q'']; [| destruct m as [| [| m]] |]; simpl; try (eexists; split; [reflexivity | exact He]).
  destruct (viewpoint_eq_dec q'' q) as [-> | Hne].
  - eexists; split; [reflexivity | exact (content_upd_applies _ _ _ (entry_map (val_map s f)) He)].
  - eexists; split; [reflexivity | exact (content_upd_other _ _ _ _ _ (fun E => Hne (eq_sym E)) He)].
Qed.

(** * Place resolution through an address map

    [f] sends the roots of [o] to roots of [o'] holding the same values. *)

Section AddrMap.
Variables (o o' : state) (f : val_addr -> val_addr).

Lemma pa_map :
  (forall va d u, fp_applies (va, d) o u -> fp_applies (f va, d) o' u) ->
  forall pi v pc k pi', place_address_aux o pi v pc k pi' ->
  place_address_aux o' (f (fst pi), snd pi) v pc k (f (fst pi'), snd pi').
Proof.
  intros Hf pi v pc k pi' H; induction H as [o0 pi v k | o0 pi v t p k pi' H IH | o0 pi v t p k pi' H IH | o0 pi v0 v1 p k pi' H IH
                 | o0 pi v0 v1 p k pi' H IH | o0 pi v p l pi' Hp H IH | o0 pi t bc q l v p k pi' He Hk H IH
                 | o0 pi pi' t bc q l u v p pi'' He Hv H IH].
  - apply PABase.
  - apply PAProjSumLeft; exact (IH Hf).
  - apply PAProjSumRight; exact (IH Hf).
  - apply PAProjPairLeft; exact (IH Hf).
  - apply PAProjPairRight; exact (IH Hf).
  - apply PASharedLoan; [exact Hp | exact (IH Hf)].
  - eapply PADerefMutBor; [exact He | exact Hk | exact (IH Hf)].
  - destruct pi' as [va' d']; eapply PADerefSharedBor; [exact He | exact (Hf _ _ _ Hv) | exact (IH Hf)].
Qed.

(** Back from [o'], when every shared loan of [o'] sits in the image [img]
    of the injective [f]. *)
Lemma pa_unmap (img : val_addr -> Prop) :
  (forall a b, f a = f b -> a = b) -> (forall va, img va -> exists va0, va = f va0) ->
  (forall va d l u, fp_applies (va, d) o' (VShrLoan l u) -> img va) ->
  (forall va d u, fp_applies (f va, d) o' u -> fp_applies (va, d) o u) ->
  forall pi v pc k pi', place_address_aux o' pi v pc k pi' -> img (fst pi) ->
  img (fst pi') /\ forall va va', fst pi = f va -> fst pi' = f va' -> place_address_aux o (va, snd pi) v pc k (va', snd pi').
Proof.
  intros Hinj Honto Hloan Hback pi v pc k pi' H; induction H as [o0 pi v k | o0 pi v t p k pi' H IH | o0 pi v t p k pi' H IH | o0 pi v0 v1 p k pi' H IH
                 | o0 pi v0 v1 p k pi' H IH | o0 pi v p l pi' Hp H IH | o0 pi t bc q l v p k pi' He Hk H IH
                 | o0 pi pi' t bc q l u v p pi'' He Hv H IH]; intro Hi.
  - split; [exact Hi |]; intros va va' E1 E2; rewrite E1 in E2; apply Hinj in E2; subst; apply PABase.
  - destruct (IH Hloan Hback Hi) as [H1 H2]; split; [exact H1 |]; intros va va' E1 E2; apply PAProjSumLeft; exact (H2 _ _ E1 E2).
  - destruct (IH Hloan Hback Hi) as [H1 H2]; split; [exact H1 |]; intros va va' E1 E2; apply PAProjSumRight; exact (H2 _ _ E1 E2).
  - destruct (IH Hloan Hback Hi) as [H1 H2]; split; [exact H1 |]; intros va va' E1 E2; apply PAProjPairLeft; exact (H2 _ _ E1 E2).
  - destruct (IH Hloan Hback Hi) as [H1 H2]; split; [exact H1 |]; intros va va' E1 E2; apply PAProjPairRight; exact (H2 _ _ E1 E2).
  - destruct (IH Hloan Hback Hi) as [H1 H2]; split; [exact H1 |]; intros va va' E1 E2; apply PASharedLoan; [exact Hp | exact (H2 _ _ E1 E2)].
  - destruct (IH Hloan Hback Hi) as [H1 H2]; split; [exact H1 |]; intros va va' E1 E2; eapply PADerefMutBor; [exact He | exact Hk | exact (H2 _ _ E1 E2)].
  - destruct pi' as [vb db]; pose proof (Hloan _ _ _ _ Hv) as Hib.
    destruct (IH Hloan Hback Hib) as [H1 H2]; split; [exact H1 |]; intros va va' E1 E2.
    destruct (Honto _ Hib) as [vb' ->].
    eapply PADerefSharedBor; [exact He | exact (Hback _ _ _ Hv) | exact (H2 _ _ eq_refl E2)].
Qed.

End AddrMap.

Lemma state_set_va_vals va v o o' x :
  state_set_va va v o o' -> In x (state_vals o') -> In x (state_vals o) \/ x = v.
Proof.
  intros H; destruct H as [n v fr an an' ab Hlu | n x0 v fr fr' f an ab Hn Hlu
                          | i v ahd atl ra ra' fr an abb aba Hlu]; unfold state_vals; simpl; intro Hin.
  - apply in_app_or in Hin as [Hin | Hin]; [left; apply in_or_app; left; exact Hin |].
    apply in_app_or in Hin as [Hin | Hin].
    + destruct (list_update_In _ _ _ _ _ Hlu Hin) as [-> | Hin']; [right; reflexivity |].
      left; apply in_or_app; right; apply in_or_app; left; exact Hin'.
    + left; apply in_or_app; right; apply in_or_app; right; exact Hin.
  - apply in_app_or in Hin as [Hin | Hin]; [| left; apply in_or_app; right; exact Hin].
    apply in_flat_map in Hin as [g [Hg Hx]].
    destruct (list_update_In _ _ _ _ _ Hlu Hg) as [-> | Hg'].
    + destruct x0; simpl in Hx; destruct Hx as [<- | [<- | [<- | []]]];
        first [ right; reflexivity
              | left; apply in_or_app; left; apply (state_vals_in_frames f);
                  [exact (nth_error_In _ _ Hn) | simpl; auto] ].
    + left; apply in_or_app; left; exact (state_vals_in_frames _ _ _ Hg' Hx).
  - apply in_app_or in Hin as [Hin | Hin]; [left; apply in_or_app; left; exact Hin |].
    apply in_app_or in Hin as [Hin | Hin]; [left; apply in_or_app; right; apply in_or_app; left; exact Hin |].
    apply in_concat in Hin as [r [Hr Hx]].
    apply in_app_or in Hr as [Hr | [<- | Hr]].
    + left; apply in_or_app; right; apply in_or_app; right; apply in_concat; exists r; split; [apply in_or_app; left |]; assumption.
    + destruct (list_update_In _ _ _ _ _ Hlu Hx) as [-> | Hx']; [right; reflexivity |].
      left; apply in_or_app; right; apply in_or_app; right; apply in_concat; exists ra; split; [| exact Hx'].
      apply in_or_app; right; left; reflexivity.
    + left; apply in_or_app; right; apply in_or_app; right; apply in_concat; exists r; split; [| exact Hx].
      apply in_or_app; right; right; exact Hr.
Qed.

Lemma push_anon_vals h o x : In x (state_vals o) -> In x (state_vals (push_anon h o)).
Proof.
  unfold state_vals; simpl; intro Hx; apply in_app_or in Hx as [Hx | Hx]; apply in_or_app; [left; exact Hx | right].
  right; exact Hx.
Qed.

Lemma unit_states_in o R : In o (unit_states R) -> In (Finished RUnit o) R.
Proof.
  unfold unit_states; intro H; apply in_flat_map in H as [r [Hr Hx]].
  destruct r as [| [] o1]; simpl in Hx; try contradiction.
  destruct Hx as [<- | []]; exact Hr.
Qed.

Definition abs_shift (va : val_addr) : val_addr := match va with InAbs r i => InAbs (S r) i | _ => va end.

(** * Runs *)

Scheme stmt_evals_mut := Induction for stmt_evals Sort Prop
  with stmt_evals_lifted_mut := Induction for stmt_evals_lifted Sort Prop.

(** Induction on [stmt_evals] for a fixed program, one case per rule.  The
    [ESeq] case receives the induction hypothesis of every continuation
    derivation as a [Forall2], which the generated scheme keeps inside
    [stmt_evals_lifted]. *)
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

Lemma mut_entry_loan_disjoint (fea : full_entry_addr) (owner : full_path) (o : state) (l : loc) (v : val) (t : ty) :
  fea_applies fea o (BMut l v) -> fp_applies owner o (VMutLoan l t) -> no_loans v ->
  fp_disjoint (fea_content fea) owner.
Proof.
  intros (b & Gb & t0 & bc & Db & Vb) (b' & Gl & Dl) [Hnl _] Hn.
  destruct fea as [va [d q]], owner as [va' d']; unfold fea_content in Hn; simpl in *.
  assert (Dc : dp_applies (d ++ [PiUnbor q]) b v)
    by (apply dp_applies_app with (VBorrow t0 bc); [exact Db | econstructor; [exact Vb | constructor]]).
  destruct Hn as [[Hva [s Hs]]|[Hva [s Hs]]]; simpl in Hva, Hs; subst va'; rewrite Gb in Gl; injection Gl as <-.
  - subst d'; destruct (dp_applies_split _ _ _ _ Dl) as [w [Hw Hs]].
    rewrite (dp_applies_det _ _ _ _ Hw Dc) in Hs; apply Hnl; do 3 eexists; exact Hs.
  - rewrite <- Hs in Dc; destruct (dp_applies_split _ _ _ _ Dc) as [w [Hw Hs']].
    rewrite (dp_applies_det _ _ _ _ Hw Dl) in Hs'; inversion Hs'; subst; apply Hnl; exists [], l, t; constructor.
Qed.

(** * Ending a mutable entry: the kill and the give-back commute *)

Lemma owner_cases va d o t bc owner l t' :
  fp_applies (va, d) o (VBorrow t bc) -> fp_applies owner o (VMutLoan l t') ->
  fp_disjoint (va, d) owner \/ exists seg s, owner = (va, d ++ seg :: s).
Proof.
  intros Hp Hw; destruct owner as [vo dw].
  destruct (val_addr_eq_dec vo va) as [-> | Hne]; [| left; intros [[E _] | [E _]]; cbn in E; congruence].
  destruct (dp_cases d dw) as [(s & ->) | [(seg & s & ->) | Hdj]].
  - destruct s as [| seg s]; [rewrite app_nil_r in Hw; pose proof (fp_applies_det _ _ _ _ Hp Hw) as E; discriminate E |].
    right; exists seg, s; reflexivity.
  - exfalso; pose proof (fp_applies_below _ _ _ _ _ _ Hw Hp) as H; inversion H.
  - left; intros [[_ P] | [_ P]]; apply Hdj; [left | right]; exact P.
Qed.

Lemma kill_unbor_dead q k t bc s x : ~ dp_applies (PiUnbor q :: s) (kill_node q k (VBorrow t bc)) x.
Proof.
  cbn [kill_node]; intro H; inversion H as [| | | | | | t' bc' q' l a ? ? He Hd]; subst.
  destruct (content_upd_same _ _ _ _ He) as (b0 & _ & E); discriminate E.
Qed.

Lemma map_keeps_entry seg s f t bc q b :
  seg <> PiUnbor q -> vp_applies q bc b -> exists bc', val_map (seg :: s) f (VBorrow t bc) = VBorrow t bc' /\ vp_applies q bc' b.
Proof.
  intros Hs He; destruct seg as [| m | q'']; [| destruct m as [| [| m]] |]; simpl; try (eexists; split; [reflexivity | exact He]).
  eexists; split; [reflexivity |]; apply (content_upd_other q'' q); [congruence | exact He].
Qed.

Lemma kill_write_below va d q k seg s o w :
  state_write (va, d ++ seg :: s) (state_map (va, d) (kill_node q k) o) w =
  state_map (va, d) (kill_node q k) (state_write (va, d ++ seg :: s) o w).
Proof.
  unfold state_write; rewrite !state_map_app, !state_map_comp; apply state_map_ext; intro x; apply kill_node_map.
Qed.

Lemma state_map_abs_swap va d f fr an ab ab' :
  (forall r i, va <> InAbs r i) ->
  state_map (va, d) f {| frames := fr; anons := an; abs := ab' |} =
  {| frames := frames (state_map (va, d) f {| frames := fr; anons := an; abs := ab |});
     anons := anons (state_map (va, d) f {| frames := fr; anons := an; abs := ab |}); abs := ab' |}.
Proof.
  intro H; destruct va as [n x | n | r i]; [| | exfalso; exact (H r i eq_refl)]; unfold state_map, state_set_fun; cbn;
    [destruct (nth_error fr n) | destruct (nth_error an n)]; reflexivity.
Qed.

Lemma fea_applies_abs_indep va d q fr an ab ab' b :
  (forall r i, va <> InAbs r i) ->
  fea_applies (va, (d, q)) {| frames := fr; anons := an; abs := ab |} b -> fea_applies (va, (d, q)) {| frames := fr; anons := an; abs := ab' |} b.
Proof. intro H; destruct va as [n x | n | r i]; [exact (fun H => H) | exact (fun H => H) | exfalso; exact (H r i eq_refl)]. Qed.

Lemma entry_give_back_comm fea owner o b k o1 l t' v o2 :
  fea_applies fea o b -> entry_mode b = k -> ~ fp_inside_region_abs (fea_path fea) ->
  state_updates_entry fea o (BDead k) o1 -> give_back owner (VMutLoan l t') o1 v o2 ->
  exists o1', give_back owner (VMutLoan l t') o v o1' /\ state_updates_entry fea o1' (BDead k) o2.
Proof.
  intros Hb Ek Hna Hu Hg.
  apply (state_updates_entry_kill _ _ _ _ _ Hb Ek) in Hu.
  destruct fea as [va [d q]]; unfold fea_path, fea_vp in *; cbn [fst snd] in *.
  assert (Hnav : forall r i, va <> InAbs r i) by (intros r i ->; apply Hna; exists r, i; reflexivity).
  destruct (fea_applies_inv _ _ _ Hb) as (t & bc & Hp & He); unfold fea_path, fea_vp in Hp, He; cbn [fst snd] in Hp, He.
  revert Hu; remember (VMutLoan l t') as x eqn:Ex.
  destruct Hg as [owner w o1 v o2 Hno Hw Hv | v e FR an abs_hd a_hd a_tl abs_tl Hnl]; intro Hu.
  - subst o1 w; apply state_updates_write in Hv as [(u & Hu0 & Ht) ->]; rewrite (fp_applies_det _ _ _ _ Hu0 Hw) in Ht.
    pose proof (state_map_applies _ _ _ (kill_node q k) Hp) as Hpk.
    destruct (owner_cases _ _ _ _ _ _ _ _ Hpk Hw) as [Hdj | (seg & s & ->)].
    + assert (Hw0 : fp_applies owner o (VMutLoan l t')).
      { rewrite <- (state_write_self _ _ _ Hp); unfold state_write at 1.
        replace (state_map (va, d) (fun _ => VBorrow t bc) o) with (state_map (va, d) (fun _ => VBorrow t bc) (state_map (va, d) (kill_node q k) o))
          by (rewrite state_map_comp; reflexivity).
        exact (state_map_disjoint_applies _ _ _ _ _ Hdj Hw). }
      exists (state_write owner o v); split.
      * apply GiveBackInPlace; [exact Hno | exact Hw0 |].
        apply state_updates_write; split; [exists (VMutLoan l t'); split; [exact Hw0 | exact Ht] | reflexivity].
      * apply (state_updates_entry_kill (va, (d, q)) _ b k _ (fea_applies_at (va, d) q _ _ _ _ (state_map_disjoint_applies _ _ _ _ _ (fp_disjoint_sym _ _ Hdj) Hp) He) Ek).
        unfold state_write, fea_path, fea_vp; cbn [fst snd]; apply state_map_comm, fp_disjoint_sym, Hdj.
    + assert (Hs : seg <> PiUnbor q) by (intros ->; exact (kill_unbor_dead q k t bc s _ (fp_applies_below _ _ _ _ _ _ Hpk Hw))).
      pose proof (proj1 (kill_node_applies q k seg s _ _ Hs) (fp_applies_below _ _ _ _ _ _ Hpk Hw)) as Hd.
      pose proof (fp_applies_app _ _ _ _ _ Hp Hd) as Hw0; cbn [fst snd] in Hw0.
      exists (state_write (va, d ++ seg :: s) o v); split.
      * apply GiveBackInPlace; [exact Hno | exact Hw0 |].
        apply state_updates_write; split; [exists (VMutLoan l t'); split; [exact Hw0 | exact Ht] | reflexivity].
      * destruct (map_keeps_entry seg s (fun _ => v) t bc q b Hs He) as (bc' & Eb & He').
        assert (Hp' : fp_applies (va, d) (state_write (va, d ++ seg :: s) o v) (VBorrow t bc'))
          by (rewrite <- Eb; unfold state_write; rewrite state_map_app; exact (state_map_applies _ _ _ _ Hp)).
        apply (state_updates_entry_kill (va, (d, q)) _ b k _ (fea_applies_at (va, d) q _ _ _ _ Hp' He') Ek).
        unfold fea_path, fea_vp; cbn [fst snd]; apply kill_write_below.
  - destruct o as [fr0 an0 ab0].
    rewrite (state_map_abs_swap _ _ _ _ _ ab0 ab0 Hnav) in Hu; injection Hu as EF EA EB.
    exists {| frames := fr0; anons := an0; abs := abs_hd ++ [a_hd ++ a_tl] ++ abs_tl |}; split.
    + rewrite <- EB; apply GiveBackAbs; exact Hnl.
    + apply (state_updates_entry_kill (va, (d, q)) _ b k _ (fea_applies_abs_indep _ _ _ _ _ _ _ _ Hnav Hb) Ek).
      unfold fea_path, fea_vp; cbn [fst snd]; rewrite (state_map_abs_swap _ _ _ _ _ ab0 _ Hnav), <- EF, <- EA; reflexivity.
Qed.

Lemma give_back_entry_comm fea owner o b k o1 l t' v o2 :
  fea_applies fea o b -> entry_mode b = k -> ~ fp_inside_region_abs (fea_path fea) -> fp_disjoint (fea_content fea) owner ->
  give_back owner (VMutLoan l t') o v o1 -> state_updates_entry fea o1 (BDead k) o2 ->
  exists o1', state_updates_entry fea o (BDead k) o1' /\ give_back owner (VMutLoan l t') o1' v o2.
Proof.
  intros Hb Ek Hna Hc Hg Hu.
  destruct fea as [va [d q]]; unfold fea_path, fea_vp, fea_content in *; cbn [fst snd] in *.
  assert (Hnav : forall r i, va <> InAbs r i) by (intros r i ->; apply Hna; exists r, i; reflexivity).
  destruct (fea_applies_inv _ _ _ Hb) as (t & bc & Hp & He); unfold fea_path, fea_vp in Hp, He; cbn [fst snd] in Hp, He.
  exists (state_map (va, d) (kill_node q k) o); split; [apply (state_updates_entry_kill (va, (d, q)) _ b k _ Hb Ek); reflexivity |].
  revert Hu; remember (VMutLoan l t') as x eqn:Ex.
  destruct Hg as [owner w o v o1 Hno Hw Hv | v e FR an abs_hd a_hd a_tl abs_tl Hnl]; intro Hu.
  - subst w; apply state_updates_write in Hv as [(u & Hu0 & Ht) ->]; rewrite (fp_applies_det _ _ _ _ Hu0 Hw) in Ht.
    destruct (owner_cases _ _ _ _ _ _ _ _ Hp Hw) as [Hdj | (seg & s & ->)].
    + pose proof (state_map_disjoint_applies _ _ _ _ (kill_node q k) Hdj Hw) as Hw1.
      apply (state_updates_entry_kill (va, (d, q)) _ b k _ (fea_applies_at (va, d) q _ _ _ _ (state_map_disjoint_applies _ _ _ _ _ (fp_disjoint_sym _ _ Hdj) Hp) He) Ek) in Hu.
      unfold fea_path, fea_vp in Hu; cbn [fst snd] in Hu; subst o2.
      apply GiveBackInPlace; [exact Hno | exact Hw1 |].
      apply state_updates_write; split; [exists (VMutLoan l t'); split; [exact Hw1 | exact Ht] |].
      unfold state_write; symmetry; apply state_map_comm, fp_disjoint_sym, Hdj.
    + assert (Hs : seg <> PiUnbor q) by (intros ->; apply Hc; left; split; [reflexivity | exists s; cbn [snd]; rewrite <- app_assoc; reflexivity]).
      pose proof (proj2 (kill_node_applies q k seg s _ _ Hs) (fp_applies_below _ _ _ _ _ _ Hp Hw)) as Hd.
      pose proof (fp_applies_app _ _ _ _ _ (state_map_applies _ _ _ (kill_node q k) Hp) Hd) as Hw1; cbn [fst snd] in Hw1.
      destruct (map_keeps_entry seg s (fun _ => v) t bc q b Hs He) as (bc' & Eb & He').
      assert (Hp' : fp_applies (va, d) (state_write (va, d ++ seg :: s) o v) (VBorrow t bc'))
        by (rewrite <- Eb; unfold state_write; rewrite state_map_app; exact (state_map_applies _ _ _ _ Hp)).
      apply (state_updates_entry_kill (va, (d, q)) _ b k _ (fea_applies_at (va, d) q _ _ _ _ Hp' He') Ek) in Hu.
      unfold fea_path, fea_vp in Hu; cbn [fst snd] in Hu; subst o2.
      apply GiveBackInPlace; [exact Hno | exact Hw1 |].
      apply state_updates_write; split; [exists (VMutLoan l t'); split; [exact Hw1 | exact Ht] |].
      symmetry; apply kill_write_below.
  - apply (state_updates_entry_kill (va, (d, q)) _ b k _ (fea_applies_abs_indep _ _ _ _ _ _ _ _ Hnav Hb) Ek) in Hu.
    unfold fea_path, fea_vp in Hu; cbn [fst snd] in Hu; subst o2.
    set (AE := abs_hd ++ [a_hd ++ [e] ++ a_tl] ++ abs_tl).
    set (X := state_map (va, d) (kill_node q k) {| frames := FR; anons := an; abs := AE |}).
    pose proof (GiveBackAbs v e (frames X) (anons X) abs_hd a_hd a_tl abs_tl Hnl) as G; unfold X in G.
    rewrite <- (state_map_abs_swap _ _ _ _ _ AE AE Hnav), <- (state_map_abs_swap _ _ _ _ _ AE (abs_hd ++ [a_hd ++ a_tl] ++ abs_tl) Hnav) in G.
    exact G.
Qed.

Lemma reorg_end_mut_entry_gb o o1 o2 fea owner l v t' :
  ~ fp_inside_borrowed_val (fea_path fea) -> ~ fp_inside_region_abs (fea_path fea) ->
  fea_applies fea o (BMut l v) -> no_loans v ->
  give_back owner (VMutLoan l t') o v o1 -> state_updates_entry fea o1 (BDead TMut) o2 ->
  env_reorg o o2.
Proof.
  intros Hnb Hna Hb Hnl Hg Hu.
  pose proof (mut_entry_loan_disjoint _ _ _ _ _ _ Hb (give_back_applies _ _ _ _ _ Hg) Hnl) as Hc.
  destruct (give_back_entry_comm _ _ _ _ _ _ _ _ _ _ Hb eq_refl Hna Hc Hg Hu) as (o1' & H1 & H2).
  exact (ReorgEndMutEntry _ _ _ _ _ _ _ _ Hnb Hna Hb Hnl H1 H2).
Qed.
