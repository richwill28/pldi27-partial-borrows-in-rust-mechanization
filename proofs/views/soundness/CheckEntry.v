(*! The entry state of a callee's check, in LLBC+, satisfies [state_wf]:
    the external abstraction holds full-view references with distinct
    labels, and the input projection pairs each fresh label's entry in the
    argument with its loan in the abstraction. *)

From Stdlib Require Import List PeanoNat Bool.
Require Import Mechanization.semantics.views.combined.PlusSemantics.
Require Import Mechanization.semantics.common.data.Base Mechanization.proofs.common.lib Mechanization.proofs.common.operations.CommonOperations.
Require Import Mechanization.proofs.views.spec.StateWF.
Require Import Mechanization.proofs.views.invariants.RefsFit.
Require Import Mechanization.proofs.views.invariants.LabelsTyped.
Require Import Mechanization.proofs.views.invariants.StateLabels.
Require Import Mechanization.proofs.views.invariants.Endpoints.
Require Import Mechanization.proofs.views.invariants.EntryLoans.
Require Mechanization.semantics.views.symbolic.SymbolicSemantics.
Require Import Mechanization.proofs.views.combined.FreshLabel.
Require Import Mechanization.proofs.views.symbolic.operations.ValueOperations.
Module Sym := Mechanization.semantics.views.symbolic.SymbolicSemantics.
Require Mechanization.proofs.views.symbolic.SymbolicSemantics.
Module SymSem := Mechanization.proofs.views.symbolic.SymbolicSemantics.
Import ListNotations.

(** * What a path reaches *)

Definition ext_elem (e : val) : Prop :=
  exists u l, e = VBorrow u (SingleBorrow VPEpsilon (BMut l (VIgnored u))) \/
              e = VBorrow u (SingleBorrow VPEpsilon (BShared l u)).

Lemma init_extern_shape t a : Sym.init_extern t a -> forall e, In e a -> ext_elem e.
Proof.
  induction 1 as [t _ | t0 t1 a0 a1 _ _ IH0 _ IH1 _ | t V a Hc]; intros e He.
  - destruct He.
  - apply in_app_or in He as [He | He]; auto.
  - destruct Hc as [t q k u b _ Hb | t0 t1 k0 k1 b0 b1 Hb0 Hb1 _];
      [destruct He as [<- | []] | destruct He as [<- | [<- | []]]];
      [destruct Hb | destruct Hb0 | destruct Hb1]; eexists _, _; eauto.
Qed.

Lemma ext_elem_sub e dp sv : ext_elem e -> dp_applies dp e sv -> sv = e \/ exists u, sv = VIgnored u.
Proof.
  intros (u & l & [-> | ->]) Hd; inversion Hd as [| | | | | | t' bc q l' v0 sv' dp' He Hd']; subst;
    auto; inversion He; subst; inversion Hd'; subst; right; eexists; reflexivity.
Qed.

Definition out_loan (e : val) : Prop :=
  exists l u, e = VMutLoan l u \/ e = VShrLoan l (sym_of u).

Lemma proj_output_entry_loan k u b loan : Sym.proj_output_entry k u b loan -> out_loan loan.
Proof. destruct 1; eexists _, _; eauto. Qed.

Lemma proj_output_loans t v a : Sym.proj_output t v a -> forall e, In e a -> out_loan e.
Proof.
  induction 1 as [t _ | t0 t1 v0 v1 a0 a1 _ _ IH0 _ IH1 _ | t V bc a Hc]; intros e He.
  - destruct He.
  - apply in_app_or in He as [He | He]; auto.
  - destruct Hc as [t q k u b loan _ Hb | t0 t1 k0 k1 b0 b1 loan0 loan1 Hb0 Hb1 _];
      [destruct He as [<- | []] | destruct He as [<- | [<- | []]]]; eapply proj_output_entry_loan; eassumption.
Qed.

Lemma out_loan_sub e dp sv : out_loan e -> dp_applies dp e sv -> sv = e \/ exists t', sv = sym_of t'.
Proof.
  intros (l & u & [-> | ->]) Hd; inversion Hd; subst; auto.
  right; eapply sym_of_sub; eassumption.
Qed.

Ltac kill :=
  match goal with
  | E : bot_of ?u = _ |- _ => destruct u; simpl in E; discriminate
  | E : sym_of ?u = _ |- _ => destruct u; simpl in E; discriminate
  | E : _ = bot_of ?u |- _ => destruct u; simpl in E; discriminate
  | E : _ = sym_of ?u |- _ => destruct u; simpl in E; discriminate
  end.

(** * Fit and label lists *)

Lemma proj_output_fit t v a : Sym.proj_output t v a -> val_fit v.
Proof.
  induction 1 as [t _ | t0 t1 v0 v1 a0 a1 _ _ IH0 _ IH1 _ | t V bc a Hc]; simpl.
  - apply sym_of_fit.
  - split; assumption.
  - destruct Hc as [t q k u b loan Hq Hb | t0 t1 k0 k1 b0 b1 loan0 loan1 Hb0 Hb1 _];
      [destruct Hb | destruct Hb0; destruct Hb1]; simpl; rewrite ?ty_of_sym_of;
      repeat split; auto using sym_of_fit.
Qed.

Lemma loan_labels_bot t : val_loan_labels (bot_of t) = [].
Proof. induction t; simpl; rewrite ?IHt1, ?IHt2; reflexivity. Qed.

Lemma loan_labels_sym t : val_loan_labels (sym_of t) = [].
Proof. induction t; simpl; rewrite ?IHt1, ?IHt2; reflexivity. Qed.

Lemma mut_labels_bot t : val_mut_entry_labels (bot_of t) = [].
Proof. induction t; simpl; rewrite ?IHt1, ?IHt2; reflexivity. Qed.

Lemma mut_labels_sym t : val_mut_entry_labels (sym_of t) = [].
Proof. induction t; simpl; rewrite ?IHt1, ?IHt2; reflexivity. Qed.

Lemma proj_output_loan_labels t v a : Sym.proj_output t v a -> val_loan_labels v = [].
Proof.
  induction 1 as [t _ | t0 t1 v0 v1 a0 a1 _ _ IH0 _ IH1 _ | t V bc a Hc]; simpl.
  - apply loan_labels_sym.
  - rewrite IH0, IH1; reflexivity.
  - destruct Hc as [t q k u b loan Hq Hb | t0 t1 k0 k1 b0 b1 loan0 loan1 Hb0 Hb1 _];
      [destruct Hb | destruct Hb0; destruct Hb1]; simpl; rewrite ?loan_labels_sym; reflexivity.
Qed.

Lemma out_loan_labels e : out_loan e -> exists l, val_loan_labels e = [l] /\ is_borrow_loan l e /\ val_mut_entry_labels e = [].
Proof.
  intros (l & u & [-> | ->]); exists l; simpl; rewrite ?loan_labels_sym, ?mut_labels_sym;
    repeat split; [apply IsMutLoan | apply IsShrLoan].
Qed.

Lemma abs_loc_of_in l e a : In e a -> val_contains_loc l e -> Sym.abs_contains_loc l a.
Proof. intros Hin Hc; exists e; split; assumption. Qed.

Lemma proj_output_loans_nodup t v a :
  Sym.proj_output t v a ->
  NoDup (flat_map val_loan_labels a) /\ (forall l, In l (flat_map val_loan_labels a) -> Sym.abs_contains_loc l a).
Proof.
  intro H.
  assert (Hin : forall l, In l (flat_map val_loan_labels a) -> Sym.abs_contains_loc l a).
  { intros l Hl; apply in_flat_map in Hl as [e [He Hl]].
    destruct (out_loan_labels e (proj_output_loans _ _ _ H e He)) as (l' & E & Hb & _).
    rewrite E in Hl; destruct Hl as [<- | []]; exact (abs_loc_of_in _ _ _ He (vcl_here _ _ Hb)). }
  split; [| exact Hin]; clear Hin.
  induction H as [t _ | t0 t1 v0 v1 a0 a1 _ H0 IH0 H1 IH1 Hd | t V bc a Hc].
  - constructor.
  - rewrite flat_map_app; apply NoDup_app; [exact IH0 | exact IH1 |].
    intros l Hl0 Hl1.
    assert (C0 : Sym.abs_contains_loc l a0).
    { apply in_flat_map in Hl0 as [e [He Hl]].
      destruct (out_loan_labels e (proj_output_loans _ _ _ H0 e He)) as (l' & E & Hb & _).
      rewrite E in Hl; destruct Hl as [<- | []]; exact (abs_loc_of_in _ _ _ He (vcl_here _ _ Hb)). }
    assert (C1 : Sym.abs_contains_loc l a1).
    { apply in_flat_map in Hl1 as [e [He Hl]].
      destruct (out_loan_labels e (proj_output_loans _ _ _ H1 e He)) as (l' & E & Hb & _).
      rewrite E in Hl; destruct Hl as [<- | []]; exact (abs_loc_of_in _ _ _ He (vcl_here _ _ Hb)). }
    exact (Hd l (or_intror C0) (or_intror C1)).
  - destruct Hc as [t q k u b loan Hq Hb | t0 t1 k0 k1 b0 b1 loan0 loan1 Hb0 Hb1 Hd].
    + destruct (out_loan_labels _ (proj_output_entry_loan _ _ _ _ Hb)) as (l & E & _); simpl; rewrite E.
      repeat constructor; intros [].
    + destruct (out_loan_labels _ (proj_output_entry_loan _ _ _ _ Hb0)) as (l0 & E0 & B0 & _).
      destruct (out_loan_labels _ (proj_output_entry_loan _ _ _ _ Hb1)) as (l1 & E1 & B1 & _).
      simpl; rewrite E0, E1; simpl.
      constructor; [| constructor; [intros [] | constructor]].
      intros [E | []]; subst l1.
      exact (Hd l0 (abs_loc_of_in l0 loan0 [loan0] (or_introl eq_refl) (vcl_here _ _ B0))
                (abs_loc_of_in l0 loan1 [loan1] (or_introl eq_refl) (vcl_here _ _ B1))).
Qed.

Lemma proj_output_mut_labels t v a :
  Sym.proj_output t v a -> NoDup (val_mut_entry_labels v) /\ (forall l, In l (val_mut_entry_labels v) -> val_contains_loc l v).
Proof.
  induction 1 as [t _ | t0 t1 v0 v1 a0 a1 _ _ [N0 I0] _ [N1 I1] Hd | t V bc a Hc]; simpl.
  - rewrite mut_labels_sym; split; [constructor | intros _ []].
  - split.
    + apply NoDup_app; [exact N0 | exact N1 |].
      intros l H0 H1; exact (Hd l (or_introl (I0 l H0)) (or_introl (I1 l H1))).
    + intros l Hl; apply vcl_pair; apply in_app_or in Hl as [Hl | Hl]; [left; exact (I0 l Hl) | right; exact (I1 l Hl)].
  - destruct Hc as [t q k u b loan Hq Hb | t0 t1 k0 k1 b0 b1 loan0 loan1 Hb0 Hb1 Hd].
    + destruct Hb as [l0 u0 _ | l0 u0 _]; simpl; rewrite ?mut_labels_sym; split.
      * repeat constructor; intros [].
      * intros l' [<- | []]; apply vcl_borrow; exists q, (BMut l0 (sym_of u0)); split; [constructor | left; reflexivity].
      * constructor.
      * intros _ [].
    + assert (Hl : forall k t b loan, Sym.proj_output_entry k t b loan ->
                     match b with BMut l a => l :: val_mut_entry_labels a | _ => [] end =
                     match b with BMut l _ => [l] | _ => [] end).
      { intros ? ? ? ? Hb; destruct Hb; simpl; rewrite ?mut_labels_sym; reflexivity. }
      rewrite (Hl _ _ _ _ Hb0), (Hl _ _ _ _ Hb1).
      assert (Hm : forall q b, vp_applies q (DoubleBorrow b0 b1) b ->
                     forall l, In l (match b with BMut l _ => [l] | _ => [] end) -> val_contains_loc l (VBorrow (TPair t0 t1) (DoubleBorrow b0 b1))).
      { intros q b Hq l Hin; destruct b as [l' w | l' u | k]; simpl in Hin; try contradiction.
        destruct Hin as [<- | []]; apply vcl_borrow; exists q, (BMut l' w); split; [exact Hq | left; reflexivity]. }
      split.
      * apply NoDup_app; [destruct b0; repeat constructor; intros [] | destruct b1; repeat constructor; intros [] |].
        intros l H0 H1.
        destruct Hb0 as [x0 u0 _ | x0 u0 _]; destruct Hb1 as [x1 u1 _ | x1 u1 _]; simpl in H0, H1; try contradiction.
        destruct H0 as [E0 | []]; destruct H1 as [E1 | []]; subst x0 x1.
        exact (Hd l (abs_loc_of_in l _ [VMutLoan l u0] (or_introl eq_refl) (vcl_here _ _ (IsMutLoan _ _)))
                    (abs_loc_of_in l _ [VMutLoan l u1] (or_introl eq_refl) (vcl_here _ _ (IsMutLoan _ _)))).
      * intros l Hin; apply in_app_or in Hin as [Hin | Hin]; [exact (Hm VP0 b0 (EntryDouble0 _ _) l Hin) | exact (Hm VP1 b1 (EntryDouble1 _ _) l Hin)].
Qed.

Lemma ext_loan_labels e : ext_elem e -> val_loan_labels e = [].
Proof. intros (u & l & [-> | ->]); reflexivity. Qed.

Lemma ext_mut_labels_in e l : ext_elem e -> In l (val_mut_entry_labels e) -> val_contains_loc l e.
Proof.
  intros (u & l' & [-> | ->]) Hin; simpl in Hin; [destruct Hin as [E | []]; subst l | contradiction].
  apply vcl_borrow; exists VPEpsilon, (BMut l' (VIgnored u)); split; [constructor | left; reflexivity].
Qed.

Lemma init_extern_mut_labels t a :
  Sym.init_extern t a -> NoDup (flat_map val_mut_entry_labels a) /\
    (forall l, In l (flat_map val_mut_entry_labels a) -> Sym.abs_contains_loc l a).
Proof.
  intro H.
  assert (Hin : forall a, (forall e, In e a -> ext_elem e) ->
            forall l, In l (flat_map val_mut_entry_labels a) -> Sym.abs_contains_loc l a).
  { intros a' Ha' l Hl; apply in_flat_map in Hl as [e [He Hl]].
    exact (abs_loc_of_in _ _ _ He (ext_mut_labels_in _ _ (Ha' e He) Hl)). }
  split; [| exact (Hin a (init_extern_shape _ _ H))].
  induction H as [t _ | t0 t1 a0 a1 _ H0 IH0 H1 IH1 Hd | t V a Hc].
  - constructor.
  - rewrite flat_map_app; apply NoDup_app; [exact IH0 | exact IH1 |].
    intros l Hl0 Hl1; exact (Hd l (Hin a0 (init_extern_shape _ _ H0) l Hl0) (Hin a1 (init_extern_shape _ _ H1) l Hl1)).
  - destruct Hc as [t q k u b _ Hb | t0 t1 k0 k1 b0 b1 Hb0 Hb1 Hd]; simpl.
    + destruct Hb; simpl; repeat constructor; intros [].
    + destruct Hb0 as [x0 u0 _ | x0 u0 _]; destruct Hb1 as [x1 u1 _ | x1 u1 _]; simpl;
        try (repeat constructor; intros []; fail).
      constructor; [| constructor; [intros [] | constructor]].
      intros [E | []]; subst x1.
      exact (Hd x0 (abs_loc_of_in x0 _ [_] (or_introl eq_refl) (ext_mut_labels_in _ _ (ex_intro _ u0 (ex_intro _ x0 (or_introl eq_refl))) (or_introl eq_refl)))
                   (abs_loc_of_in x0 _ [_] (or_introl eq_refl) (ext_mut_labels_in _ _ (ex_intro _ u1 (ex_intro _ x0 (or_introl eq_refl))) (or_introl eq_refl)))).
Qed.

(** * Label kinds and types *)

(** Every loan and live entry of label [l] has mode [fst (K l)] and type
    [snd (K l)]. *)
Fixpoint val_kt (K : loc -> tyref_mode * ty) (v : val) : Prop :=
  match v with
  | VPair a b => val_kt K a /\ val_kt K b
  | VLeft a _ | VRight _ a => val_kt K a
  | VMutLoan l t => K l = (TMut, t)
  | VShrLoan l a => K l = (TShr, ty_of a) /\ val_kt K a
  | VBorrow _ bc => content_kt K bc
  | _ => True
  end
with content_kt (K : loc -> tyref_mode * ty) (bc : borrow_content) : Prop :=
  match bc with
  | SingleBorrow _ b => entry_kt K b
  | DoubleBorrow b0 b1 => entry_kt K b0 /\ entry_kt K b1
  end
with entry_kt (K : loc -> tyref_mode * ty) (b : borrow_entry) : Prop :=
  match b with
  | BMut l a => K l = (TMut, ty_of a) /\ val_kt K a
  | BShared l u => K l = (TShr, u)
  | BDead _ => True
  end.

Lemma content_kt_entry K bc q b : content_kt K bc -> vp_applies q bc b -> entry_kt K b.
Proof. intros H He; destruct He; simpl in H; tauto. Qed.

Lemma kt_typed K :
  forall v, val_kt K v -> val_typed (fun l => snd (K l)) v.
Proof.
  apply (val_ind_mut (fun v => val_kt K v -> val_typed (fun l => snd (K l)) v)
           (fun b => entry_kt K b -> entry_typed (fun l => snd (K l)) b)
           (fun bc => content_kt K bc -> content_typed (fun l => snd (K l)) bc)); simpl;
    try tauto; intros; repeat match goal with H : _ /\ _ |- _ => destruct H end;
    repeat match goal with E : K _ = _ |- _ => rewrite E end; simpl; auto.
Qed.

Lemma kt_dp K dp v x : dp_applies dp v x -> val_kt K v -> val_kt K x.
Proof.
  induction 1; simpl; try tauto.
  intro Hv; apply IHdp_applies; exact (proj2 (content_kt_entry _ _ _ _ Hv H)).
Qed.

Lemma kt_agree K K' :
  forall v, (forall x, val_contains_loc x v -> K x = K' x) -> val_kt K v -> val_kt K' v.
Proof.
  apply (val_ind_mut
           (fun v => (forall x, val_contains_loc x v -> K x = K' x) -> val_kt K v -> val_kt K' v)
           (fun b => (forall x, entry_contains_loc x b -> K x = K' x) -> entry_kt K b -> entry_kt K' b)
           (fun bc => (forall q b x, vp_applies q bc b -> entry_contains_loc x b -> K x = K' x) ->
                      content_kt K bc -> content_kt K' bc)); simpl.
  - tauto.
  - intros a IHa b IHb Hg [Ha Hb]; split.
    + apply IHa; [intros x Hc; apply Hg, vcl_pair; left; exact Hc | exact Ha].
    + apply IHb; [intros x Hc; apply Hg, vcl_pair; right; exact Hc | exact Hb].
  - intros a IHa t Hg Ha; apply IHa; [intros x Hc; apply Hg, vcl_left; exact Hc | exact Ha].
  - intros t a IHa Hg Ha; apply IHa; [intros x Hc; apply Hg, vcl_right; exact Hc | exact Ha].
  - tauto.
  - intros l t Hg E; rewrite <- (Hg l (vcl_here _ _ (IsMutLoan _ _))); exact E.
  - intros l a IHa Hg [E Ha]; split.
    + rewrite <- (Hg l (vcl_here _ _ (IsShrLoan _ _))); exact E.
    + apply IHa; [intros x Hc; apply Hg, vcl_shr_loan; right; exact Hc | exact Ha].
  - intros t bc IH Hg Hc; apply IH; [| exact Hc].
    intros q b x He Hx; exact (Hg x (entry_contains_in t _ _ _ _ He Hx)).
  - tauto.
  - tauto.
  - intros l a IHa Hg [E Ha]; split.
    + rewrite <- (Hg l (or_introl eq_refl)); exact E.
    + apply IHa; [intros x Hc; exact (Hg x (or_intror Hc)) | exact Ha].
  - intros l u Hg E; rewrite <- (Hg l eq_refl); exact E.
  - tauto.
  - intros q b IH Hg Hb; apply IH; [intros x Hx; exact (Hg q b x (EntrySingle _ _) Hx) | exact Hb].
  - intros b0 IH0 b1 IH1 Hg [H0 H1]; split.
    + apply IH0; [intros x Hx; exact (Hg _ _ x (EntryDouble0 _ _) Hx) | exact H0].
    + apply IH1; [intros x Hx; exact (Hg _ _ x (EntryDouble1 _ _) Hx) | exact H1].
Qed.

Lemma kt_sym K t : val_kt K (sym_of t).
Proof. induction t; simpl; auto. Qed.

Lemma kt_bot K t : val_kt K (bot_of t).
Proof. induction t; simpl; auto. Qed.

Fixpoint look (B : list (loc * (tyref_mode * ty))) (x : loc) : tyref_mode * ty :=
  match B with
  | [] => (TMut, TUnit)
  | (l, p) :: B => if Nat.eqb l x then p else look B x
  end.

Lemma look_app_in B0 B1 x : In x (map fst B0) -> look (B0 ++ B1) x = look B0 x.
Proof.
  induction B0 as [| [l p] B0 IH]; simpl; [intros [] |].
  intros [-> | H]; [rewrite Nat.eqb_refl; reflexivity |]; destruct (Nat.eqb l x); [reflexivity | exact (IH H)].
Qed.

Lemma look_app_out B0 B1 x : ~ In x (map fst B0) -> look (B0 ++ B1) x = look B1 x.
Proof.
  induction B0 as [| [l p] B0 IH]; simpl; [reflexivity |].
  intro H; destruct (Nat.eqb_spec l x); [exfalso; apply H; left; exact e | apply IH; intro; apply H; right; assumption].
Qed.

(** The labels of a projection's output, bound to their mode and type. *)
Definition binds_out (v : val) (a : list val) (B : list (loc * (tyref_mode * ty))) : Prop :=
  (forall x, In x (map fst B) <-> val_contains_loc x v \/ Sym.abs_contains_loc x a) /\
  val_kt (look B) v /\ (forall e, In e a -> val_kt (look B) e).

Lemma acl_app x a0 a1 : Sym.abs_contains_loc x (a0 ++ a1) <-> Sym.abs_contains_loc x a0 \/ Sym.abs_contains_loc x a1.
Proof.
  split.
  - intros [e [He Hc]]; apply in_app_or in He as [He | He]; [left | right]; exists e; split; assumption.
  - intros [[e [He Hc]] | [e [He Hc]]]; exists e; split; try assumption; apply in_or_app; auto.
Qed.

Lemma entry_binds k u b loan :
  Sym.proj_output_entry k u b loan ->
  exists l, b = match k with TMut => BMut l (sym_of u) | TShr => BShared l u end /\
            loan = match k with TMut => VMutLoan l u | TShr => VShrLoan l (sym_of u) end.
Proof. destruct 1; eexists; split; reflexivity. Qed.

Lemma entry_kt_bind k u l :
  entry_kt (look [(l, (k, u))]) (match k with TMut => BMut l (sym_of u) | TShr => BShared l u end) /\
  val_kt (look [(l, (k, u))]) (match k with TMut => VMutLoan l u | TShr => VShrLoan l (sym_of u) end).
Proof. destruct k; simpl; rewrite Nat.eqb_refl, ?ty_of_sym_of; repeat split; auto using kt_sym. Qed.

Lemma acl_single x e : Sym.abs_contains_loc x [e] <-> val_contains_loc x e.
Proof. split; [intros [e' [[<- | []] Hc]]; exact Hc | intro Hc; exists e; split; [left; reflexivity | exact Hc]]. Qed.

Lemma acl_cons x e a : Sym.abs_contains_loc x (e :: a) <-> val_contains_loc x e \/ Sym.abs_contains_loc x a.
Proof.
  split.
  - intros [e' [[<- | He] Hc]]; [left; exact Hc | right; exists e'; split; assumption].
  - intros [Hc | [e' [He Hc]]]; [exists e; split; [left; reflexivity | exact Hc] | exists e'; split; [right; exact He | exact Hc]].
Qed.

Lemma acl_nil x : ~ Sym.abs_contains_loc x [].
Proof. intros [e [[] _]]. Qed.

Lemma look_two l0 p0 l1 p1 : l0 <> l1 -> look [(l0, p0); (l1, p1)] l0 = p0 /\ look [(l0, p0); (l1, p1)] l1 = p1.
Proof.
  intro Hn; simpl; rewrite Nat.eqb_refl; split; [reflexivity |].
  destruct (Nat.eqb_spec l0 l1); [contradiction | rewrite Nat.eqb_refl; reflexivity].
Qed.

Lemma entry_kt_at K k u l : K l = (k, u) ->
  entry_kt K (match k with TMut => BMut l (sym_of u) | TShr => BShared l u end) /\
  val_kt K (match k with TMut => VMutLoan l u | TShr => VShrLoan l (sym_of u) end).
Proof. intro E; destruct k; simpl; rewrite E, ?ty_of_sym_of; repeat split; auto using kt_sym. Qed.

Lemma binds_combine B0 B1 v0 a0 v1 a1 :
  binds_out v0 a0 B0 -> binds_out v1 a1 B1 -> Sym.val_abs_disjoint v0 a0 v1 a1 ->
  binds_out (VPair v0 v1) (a0 ++ a1) (B0 ++ B1).
Proof.
  intros (D0 & K0 & E0) (D1 & K1 & E1) Hd.
  assert (In0 : forall x, val_contains_loc x v0 \/ Sym.abs_contains_loc x a0 -> look (B0 ++ B1) x = look B0 x)
    by (intros x Hx; apply look_app_in, D0, Hx).
  assert (In1 : forall x, val_contains_loc x v1 \/ Sym.abs_contains_loc x a1 -> look (B0 ++ B1) x = look B1 x).
  { intros x Hx; apply look_app_out; intro H0; exact (Hd x (proj1 (D0 x) H0) Hx). }
  split; [| split].
  - intro x; rewrite map_app, in_app_iff, D0, D1, vcl_pair, acl_app; tauto.
  - split; [apply (kt_agree (look B0)); [intros x Hx; symmetry; apply In0; left; exact Hx | exact K0]
           | apply (kt_agree (look B1)); [intros x Hx; symmetry; apply In1; left; exact Hx | exact K1]].
  - intros e He; apply in_app_or in He as [He | He].
    + apply (kt_agree (look B0)); [intros x Hx; symmetry; apply In0; right; exists e; split; assumption | exact (E0 e He)].
    + apply (kt_agree (look B1)); [intros x Hx; symmetry; apply In1; right; exists e; split; assumption | exact (E1 e He)].
Qed.

Lemma proj_output_binds t v a : Sym.proj_output t v a -> exists B, binds_out v a B.
Proof.
  induction 1 as [t _ | t0 t1 v0 v1 a0 a1 _ _ [B0 IH0] _ [B1 IH1] Hd | t V bc a Hc].
  - exists []; split; [| split; [apply kt_sym | intros e []]].
    intro x; simpl; split; [intros [] | intros [Hc | Hc]; [exact (sym_of_no_locs _ _ Hc) | exact (acl_nil _ Hc)]].
  - exists (B0 ++ B1); exact (binds_combine _ _ _ _ _ _ IH0 IH1 Hd).
  - destruct Hc as [t q k u b loan _ Hb | t0 t1 k0 k1 b0 b1 loan0 loan1 Hb0 Hb1 Hd].
    + destruct (entry_binds _ _ _ _ Hb) as [l [-> ->]].
      exists [(l, (k, u))]; split; [| split].
      * intro x; simpl; rewrite vcl_single, acl_single, entry_labels_bind, loan_labels_bind; intuition.
      * exact (proj1 (entry_kt_bind k u l)).
      * intros e [<- | []]; exact (proj2 (entry_kt_bind k u l)).
    + destruct (entry_binds _ _ _ _ Hb0) as [l0 [-> ->]].
      destruct (entry_binds _ _ _ _ Hb1) as [l1 [-> ->]].
      assert (Hn : l0 <> l1).
      { intros ->; apply (Hd l1); apply acl_single, loan_labels_bind; reflexivity. }
      destruct (look_two l0 (k0, t0) l1 (k1, t1) Hn) as [L0 L1].
      exists [(l0, (k0, t0)); (l1, (k1, t1))]; split; [| split].
      * intro x; simpl; rewrite vcl_double, acl_cons, acl_single, !entry_labels_bind, !loan_labels_bind.
        split; [intros [<- | [<- | []]]; tauto | intros [[E | E] | [E | E]]; subst; tauto].
      * simpl; split; [exact (proj1 (entry_kt_at _ _ _ _ L0)) | exact (proj1 (entry_kt_at _ _ _ _ L1))].
      * intros e [<- | [<- | []]]; [exact (proj2 (entry_kt_at _ _ _ _ L0)) | exact (proj2 (entry_kt_at _ _ _ _ L1))].
Qed.

Lemma extern_entry_binds k u b :
  Sym.init_extern_entry k u b -> exists l, b = match k with TMut => BMut l (VIgnored u) | TShr => BShared l u end.
Proof. destruct 1; eexists; reflexivity. Qed.

Lemma extern_elem_kt K k u l : K l = (k, u) ->
  val_kt K (VBorrow u (SingleBorrow VPEpsilon (match k with TMut => BMut l (VIgnored u) | TShr => BShared l u end))).
Proof. intro E; destruct k; simpl; rewrite E; auto. Qed.

Lemma init_extern_binds t a :
  Sym.init_extern t a ->
  exists B, (forall x, In x (map fst B) <-> Sym.abs_contains_loc x a) /\ (forall e, In e a -> val_kt (look B) e).
Proof.
  induction 1 as [t _ | t0 t1 a0 a1 _ _ [B0 [D0 E0]] _ [B1 [D1 E1]] Hd | t V a Hc].
  - exists []; split; [intro x; simpl; split; [intros [] | apply acl_nil] | intros e []].
  - exists (B0 ++ B1); split.
    + intro x; rewrite map_app, in_app_iff, D0, D1, acl_app; tauto.
    + intros e He; apply in_app_or in He as [He | He].
      * apply (kt_agree (look B0)); [| exact (E0 e He)].
        intros x Hx; symmetry; apply look_app_in, D0; exists e; split; assumption.
      * apply (kt_agree (look B1)); [| exact (E1 e He)].
        intros x Hx; symmetry; apply look_app_out; rewrite D0; intro H0.
        exact (Hd x H0 (ex_intro _ e (conj He Hx))).
  - destruct Hc as [t q k u b _ Hb | t0 t1 k0 k1 b0 b1 Hb0 Hb1 Hd].
    + destruct (extern_entry_binds _ _ _ Hb) as [l ->].
      exists [(l, (k, u))]; split.
      * intro x; simpl; rewrite acl_single, extern_elem_labels; intuition.
      * intros e [<- | []]; apply extern_elem_kt; simpl; rewrite Nat.eqb_refl; reflexivity.
    + destruct (extern_entry_binds _ _ _ Hb0) as [l0 ->].
      destruct (extern_entry_binds _ _ _ Hb1) as [l1 ->].
      assert (Hn : l0 <> l1).
      { intros ->; apply (Hd l1); apply acl_single, extern_elem_labels; reflexivity. }
      destruct (look_two l0 (k0, t0) l1 (k1, t1) Hn) as [L0 L1].
      exists [(l0, (k0, t0)); (l1, (k1, t1))]; split.
      * intro x; simpl; rewrite acl_cons, acl_single, !extern_elem_labels.
        split; [intros [<- | [<- | []]]; tauto | intros [E | E]; subst; tauto].
      * intros e [<- | [<- | []]]; apply extern_elem_kt; assumption.
Qed.

Section Kinds.

Variables (K : loc -> tyref_mode * ty) (o : state).
Hypothesis HK : forall w, In w (state_vals o) -> val_kt K w.

Lemma kt_at fp v : fp_applies fp o v -> val_kt K v.
Proof. intros [w [Hg Hd]]; exact (kt_dp _ _ _ _ Hd (HK w (state_get_va_in _ _ _ Hg))). Qed.

Lemma kind_shr_loan l : state_contains_shr_loan l o -> fst (K l) = TShr.
Proof. inversion 1 as [? ? fp v Hf Hs]; subst; inversion Hs; subst; apply kt_at in Hf; simpl in Hf; rewrite (proj1 Hf); reflexivity. Qed.

Lemma kind_shr_bor l : state_contains_shr_bor l o -> fst (K l) = TShr.
Proof.
  inversion 1 as [? ? fp v Hf Hs]; subst; inversion Hs as [? t bc q u He]; subst; apply kt_at in Hf.
  simpl in Hf; pose proof (content_kt_entry _ _ _ _ Hf He) as E; simpl in E; rewrite E; reflexivity.
Qed.

Lemma kind_mut_loan l : state_contains_mut_loan l o -> fst (K l) = TMut.
Proof. inversion 1 as [? ? fp t Hf]; subst; apply kt_at in Hf; simpl in Hf; rewrite Hf; reflexivity. Qed.

Lemma kind_mut_bor l : state_contains_mut_bor l o -> fst (K l) = TMut.
Proof.
  inversion 1 as [? ? fp v Hf Hs]; subst; inversion Hs as [? t bc q u He]; subst; apply kt_at in Hf.
  simpl in Hf; pose proof (content_kt_entry _ _ _ _ Hf He) as E; simpl in E; rewrite (proj1 E); reflexivity.
Qed.

Lemma kt_kinds_dont_mix : kinds_dont_mix o.
Proof.
  intros l Hs; assert (E : fst (K l) = TShr) by (destruct Hs; [apply kind_shr_loan | apply kind_shr_bor]; assumption).
  split; intro H; [apply kind_mut_loan in H | apply kind_mut_bor in H]; congruence.
Qed.

Lemma kt_labels_typed : labels_typed (fun l => snd (K l)) o.
Proof. intros w Hw; exact (kt_typed K w (HK w Hw)). Qed.

End Kinds.

(** * The entry state *)

Section Entry.

Variables (localty t retty : ty) (a_ext a_out : list val) (vb : val).
Hypothesis Hext : Sym.init_extern t a_ext.
Hypothesis Hpo : Sym.proj_output t vb a_out.
Hypothesis Hfr : forall l, Sym.abs_contains_loc l a_ext -> ~ (val_contains_loc l vb \/ Sym.abs_contains_loc l a_out).

Definition check_state : state :=
  {| frames := [{| locv := bot_of localty; inv := vb; retv := bot_of retty |}];
     anons := []; abs := [a_ext ++ a_out] |}.

(** Every value of the entry state, by where it comes from. *)
Lemma check_state_vals w :
  In w (state_vals check_state) ->
  (exists u, w = bot_of u) \/ w = vb \/ (ext_elem w /\ In w a_ext) \/ (out_loan w /\ In w a_out).
Proof.
  unfold state_vals; simpl; rewrite app_nil_r.
  intros [<- | [<- | [<- | Hw]]]; [left; eauto | right; left; reflexivity | left; eauto |].
  apply in_app_or in Hw as [Hw | Hw]; right; right;
    [left; split; [exact (init_extern_shape _ _ Hext w Hw) | exact Hw]
    | right; split; [exact (proj_output_loans _ _ _ Hpo w Hw) | exact Hw]].
Qed.

(** What a path reaches in a value of the entry state. *)
Lemma check_state_sub w dp sv :
  In w (state_vals check_state) -> dp_applies dp w sv ->
  (exists u, sv = bot_of u) \/ Mechanization.proofs.views.symbolic.operations.ValueOperations.out_shape sv \/ (ext_elem sv) \/ (exists u, sv = VIgnored u) \/ out_loan sv.
Proof.
  intros Hw Hd; destruct (check_state_vals w Hw) as [[u ->] | [-> | [[He _] | [Hl _]]]].
  - left; eapply bot_of_sub; eassumption.
  - right; left; eapply SymSem.proj_output_sub; eassumption.
  - destruct (ext_elem_sub _ _ _ He Hd) as [-> | Hi]; right; right; [left; exact He | right; left; exact Hi].
  - destruct (out_loan_sub _ _ _ Hl Hd) as [-> | [t' ->]]; right; [right; right; right; exact Hl | left; left; eauto].
Qed.


Lemma check_state_loans_wf : loans_wf check_state.
Proof.
  split; intros w dp l u Hw Hd;
    destruct (check_state_sub w dp _ Hw Hd) as [[u' E] | [[[t' E] | [(a & b & E) | (t' & bc & E & _)]] | [(u' & l' & [E | E]) | [[u' E] | (l' & u' & [E | E])]]]];
    try kill; try discriminate; injection E as -> ->.
  - intros (dp' & l2 & t2 & H); destruct (sym_of_sub _ _ _ H) as [t3 E]; kill.
  - intros l2 w' E; kill.
Qed.

Lemma check_state_ignored_wf : ignored_wf check_state.
Proof.
  split.
  - intros y Hy (dp & t' & Hd); simpl in Hy; destruct Hy as [<- | [<- | [<- | []]]].
    + destruct (bot_of_sub _ _ _ Hd) as [u E]; kill.
    + destruct (SymSem.proj_output_sub _ _ _ _ _ Hpo Hd) as [[t2 E] | [(a & b & E) | (t2 & bc & E & _)]]; try kill; discriminate.
    + destruct (bot_of_sub _ _ _ Hd) as [u E]; kill.
  - intros a y Ha Hy; destruct Ha as [<- | []]; apply in_app_or in Hy as [Hy | Hy].
    + destruct (init_extern_shape _ _ Hext y Hy) as (u & l & [-> | ->]).
      * right; exists l, u, u; reflexivity.
      * left; intros (dp & t' & Hd); apply shr_elem_sub in Hd; discriminate.
    + left; intros (dp & t' & Hd).
      destruct (out_loan_sub _ _ _ (proj_output_loans _ _ _ Hpo y Hy) Hd) as [<- | [t2 E]]; [| kill].
      destruct (proj_output_loans _ _ _ Hpo _ Hy) as (l & u & [E | E]); discriminate.
Qed.

Lemma check_state_abs_locs_wf : abs_locs_wf check_state.
Proof.
  intros a e Ha He; destruct Ha as [<- | []]; apply in_app_or in He as [He | He].
  - destruct (init_extern_shape _ _ Hext e He) as (u & l & [-> | ->]); constructor; apply ignored_has_no_locs.
  - destruct (proj_output_loans _ _ _ Hpo e He) as (l & u & [-> | ->]); constructor; apply sym_of_no_locs.
Qed.

Lemma check_state_bots_plain : bots_plain check_state.
Proof.
  intros w Hw; split.
  - intros dp t' Hd; destruct (check_state_vals w Hw) as [[u ->] | [-> | [[He _] | [Hl _]]]].
    + exact (bot_of_path _ _ _ Hd).
    + destruct (SymSem.proj_output_sub _ _ _ _ _ Hpo Hd) as [[t2 E] | [(a & b & E) | (t2 & bc & E & _)]]; try kill; discriminate.
    + destruct (ext_elem_sub _ _ _ He Hd) as [<- | [u E]]; [destruct He as (u & l & [E | E]) |]; discriminate.
    + destruct (out_loan_sub _ _ _ Hl Hd) as [<- | [t2 E]]; [destruct Hl as (l & u & [E | E]); discriminate | kill].
  - intros dp t' bc Hd (q & k & Hq); exfalso.
    destruct (check_state_sub w dp _ Hw Hd) as [[u' E] | [[[t2 E] | [(a & b & E) | (t2 & bc' & E & Hn)]] | [(u' & l' & [E | E]) | [[u' E] | (l' & u' & [E | E])]]]];
      try kill; try discriminate; injection E as -> ->; [exact (Hn (ex_intro _ q (ex_intro _ k Hq))) | inversion Hq | inversion Hq].
Qed.

Lemma check_state_sym_pair_free : sym_pair_free check_state.
Proof.
  intros w Hw (dp & ta & tb & Hd).
  destruct (check_state_sub w dp _ Hw Hd) as [[u' E] | [[[t2 E] | [(a & b & E) | (t2 & bc' & E & Hn)]] | [(u' & l' & [E | E]) | [[u' E] | (l' & u' & [E | E])]]]];
    try kill; discriminate.
Qed.

Lemma check_state_refs_fit : refs_fit check_state.
Proof.
  intros w Hw; destruct (check_state_vals w Hw) as [[u ->] | [-> | [[He _] | [Hl _]]]].
  - apply bot_of_fit.
  - exact (proj_output_fit _ _ _ Hpo).
  - destruct He as (u & l & [-> | ->]); simpl; auto.
  - destruct Hl as (l & u & [-> | ->]); simpl; [exact I | apply sym_of_fit].
Qed.

Lemma check_state_vals_eq : state_vals check_state = bot_of localty :: vb :: bot_of retty :: a_ext ++ a_out.
Proof. unfold state_vals; simpl; rewrite !app_nil_r; reflexivity. Qed.

Lemma check_state_unique_loans : unique_loans check_state.
Proof.
  unfold unique_loans; rewrite check_state_vals_eq; simpl.
  rewrite !loan_labels_bot, (proj_output_loan_labels _ _ _ Hpo), flat_map_app,
    (flat_map_nil_of _ a_ext (fun e He => ext_loan_labels e (init_extern_shape _ _ Hext e He))); simpl.
  exact (proj1 (proj_output_loans_nodup _ _ _ Hpo)).
Qed.

Lemma check_state_unique_mut_borrows : unique_mut_borrows check_state.
Proof.
  unfold unique_mut_borrows; rewrite check_state_vals_eq; simpl.
  rewrite !mut_labels_bot, flat_map_app,
    (flat_map_nil_of _ a_out (fun e He => match out_loan_labels e (proj_output_loans _ _ _ Hpo e He) with ex_intro _ _ (conj _ (conj _ H)) => H end));
    simpl; rewrite app_nil_r.
  destruct (proj_output_mut_labels _ _ _ Hpo) as [N0 I0].
  destruct (init_extern_mut_labels _ _ Hext) as [N1 I1].
  apply NoDup_app; [exact N0 | exact N1 |].
  intros l H0 H1; exact (Hfr l (I1 l H1) (or_introl (I0 l H0))).
Qed.

Lemma proj_output_shr_loan t' v a l :
  Sym.proj_output t' v a -> In (EEntry TShr l) (val_eps v) -> exists u, In (VShrLoan l (sym_of u)) a.
Proof.
  induction 1 as [t' _ | t0 t1 v0 v1 a0 a1 _ _ IH0 _ IH1 _ | t' V bc a Hc]; intro Hin.
  - rewrite sym_of_eps in Hin; destruct Hin.
  - simpl in Hin; apply in_app_or in Hin as [Hin | Hin]; [destruct (IH0 Hin) as [u Hu] | destruct (IH1 Hin) as [u Hu]];
      exists u; apply in_or_app; [left | right]; exact Hu.
  - rewrite val_eps_borrow in Hin.
    destruct Hc as [t' q k u b loan _ Hb | t0 t1 k0 k1 b0 b1 loan0 loan1 Hb0 Hb1 _]; simpl in Hin.
    + destruct Hb; simpl in Hin; rewrite ?sym_of_eps in Hin; destruct Hin as [E | []]; try discriminate.
      injection E as <-; eexists; left; reflexivity.
    + apply in_app_or in Hin as [Hin | Hin]; [destruct Hb0 | destruct Hb1]; simpl in Hin; rewrite ?sym_of_eps in Hin;
        destruct Hin as [E | []]; try discriminate; injection E as <-; eexists; [left | right; left]; reflexivity.
Qed.

Lemma check_state_shr_entries_loaned : shr_entries_have_loans check_state.
Proof.
  apply covered_iff; intros l Hin.
  assert (Hm : ~ In (EEntry TShr l) (flat_map owed (a_ext ++ a_out))).
  { rewrite in_flat_map; intros (e & He & Hin'); apply in_app_or in He as [He | He].
    - destruct (init_extern_shape _ _ Hext e He) as (u & l' & [-> | ->]); simpl in Hin'; [destruct Hin' as [E | []]; discriminate E | exact Hin'].
    - destruct (proj_output_loans _ _ _ Hpo e He) as (l' & u & [-> | ->]); simpl in Hin'; rewrite ?sym_of_eps in Hin';
        destruct Hin' as [E | []]; discriminate E. }
  unfold check_state in Hin; rewrite due_parts in Hin; simpl in Hin; rewrite !bot_of_eps, !app_nil_r in Hin.
  apply in_app_or in Hin as [Hin | Hin]; [| contradiction].
  destruct (proj_output_shr_loan _ _ _ _ Hpo Hin) as [u Hu].
  unfold state_eps; rewrite check_state_vals_eq; apply in_flat_map; exists (VShrLoan l (sym_of u)); split.
  - right; right; right; apply in_or_app; right; exact Hu.
  - left; reflexivity.
Qed.

Lemma check_state_kt : exists K, forall w, In w (state_vals check_state) -> val_kt K w.
Proof.
  destruct (init_extern_binds _ _ Hext) as [Be [De Ee]].
  destruct (proj_output_binds _ _ _ Hpo) as [Bo (Do & Ko & Eo)].
  exists (look (Be ++ Bo)).
  assert (Out : forall x, val_contains_loc x vb \/ Sym.abs_contains_loc x a_out -> look (Be ++ Bo) x = look Bo x).
  { intros x Hx; apply look_app_out; rewrite De; intro He; exact (Hfr x He Hx). }
  intros w Hw; rewrite check_state_vals_eq in Hw.
  destruct Hw as [<- | [<- | [<- | Hw]]]; [apply kt_bot | | apply kt_bot |].
  - apply (kt_agree (look Bo)); [intros x Hx; symmetry; apply Out; left; exact Hx | exact Ko].
  - apply in_app_or in Hw as [Hw | Hw].
    + apply (kt_agree (look Be)); [| exact (Ee w Hw)].
      intros x Hx; symmetry; apply look_app_in, De; exists w; split; assumption.
    + apply (kt_agree (look Bo)); [| exact (Eo w Hw)].
      intros x Hx; symmetry; apply Out; right; exists w; split; assumption.
Qed.

Lemma check_state_state_wf : state_wf check_state.
Proof.
  destruct check_state_kt as [K HK].
  constructor.
  - exact check_state_loans_wf.
  - exact check_state_ignored_wf.
  - exact check_state_abs_locs_wf.
  - exact check_state_bots_plain.
  - exact check_state_sym_pair_free.
  - exact check_state_unique_loans.
  - exact (kt_kinds_dont_mix K _ HK).
  - exact check_state_unique_mut_borrows.
  - exact check_state_shr_entries_loaned.
  - exact check_state_refs_fit.
  - exists (fun l => snd (K l)); exact (kt_labels_typed K _ HK).
Qed.

End Entry.
