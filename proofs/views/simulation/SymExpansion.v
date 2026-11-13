(*! Refinement is kept by expanding a symbolic sum ([EMatchSymbolic]): where
    the right side of [le_sharp] reads a symbolic sum, bare or under one
    shared loan, and writes an injection there, the left either reads the
    same symbolic sum and writes the injection too, or already holds an
    injection of that branch and refines the written right state.
    [expand_case] is the invariant of the induction over [le_sharp]; each
    [le1] rule is an instance of [read_sim] (MatchRefinement.v), the value
    relation carrying the paths, with the write at the symbolic leaf
    commuting with the rule. *)

From Stdlib Require Import List Permutation Lia PeanoNat Relations.Relation_Operators.
Require Import Mechanization.semantics.views.combined.PlusSemantics.
Require Import Mechanization.semantics.common.data.Base Mechanization.proofs.common.lib Mechanization.proofs.common.operations.CommonOperations.
Require Import Mechanization.proofs.views.common.operations.ViewsOperations.
Require Import Mechanization.proofs.views.symbolic.operations.ValueOperations.
Require Import Mechanization.proofs.views.combined.PlusSemantics.
Require Import Mechanization.proofs.views.combined.Relabel.
Require Import Mechanization.proofs.views.combined.LeVarPred.
Require Import Mechanization.proofs.views.combined.Relocation.
Require Import Mechanization.proofs.views.spec.StateWF.
Require Import Mechanization.proofs.views.invariants.VanillaWF.
Require Import Mechanization.proofs.views.invariants.StateLabels.
Require Import Mechanization.proofs.views.invariants.TypingEval.
Require Import Mechanization.proofs.views.invariants.RefsFit.
Require Import Mechanization.proofs.views.invariants.LabelsTyped.
Require Import Mechanization.proofs.views.simulation.MatchRefinement.
Import ListNotations.

(** * The expansion of a symbolic sum *)

Inductive expansion : ty -> val -> Prop :=
| ExpLeft : forall t0 t1, expansion (TSum t0 t1) (VLeft (sym_of t0) t1)
| ExpRight : forall t0 t1, expansion (TSum t0 t1) (VRight t0 (sym_of t1)).

Lemma expansion_ty t W : expansion t W -> ty_of W = t.
Proof. destruct 1; simpl; rewrite ty_of_sym_of; reflexivity. Qed.

Lemma expansion_shape_ok t W : expansion t W -> shape_ok (VSymbolic t).
Proof. destruct 1; exact I. Qed.

Lemma expansion_no_locs t W : expansion t W -> val_has_no_locs W.
Proof.
  destruct 1; intros l Hc; inversion Hc as [? dp ? sv Hd Hb]; subst; inversion Hd; subst;
    try (inversion Hb; subst; match goal with H : has_mut_entry _ _ |- _ => inversion H | H : has_shr_entry _ _ |- _ => inversion H end);
    exact (sym_of_no_locs _ l (VCL _ _ _ _ ltac:(eassumption) Hb)).
Qed.

Lemma expansion_clean t W : expansion t W -> clean W.
Proof.
  destruct 1; intros dq sv Hd Hb; inversion Hd; subst;
    try (destruct Hb as [[? E] | (? & ? & E & _)]; discriminate E);
    exact (clean_sym _ _ _ ltac:(eassumption) Hb).
Qed.

Lemma expansion_nob_ig t W : expansion t W -> nob ig W.
Proof.
  destruct 1; intros dq sv Hd; inversion Hd; subst; [intros [? E]; discriminate E | | intros [? E]; discriminate E |];
    match goal with H : dp_applies _ (sym_of _) _ |- _ => exact (ig_sym _ _ _ H) end.
Qed.

Lemma expansion_sum t W : expansion t W -> exists t0 t1, t = TSum t0 t1.
Proof. destruct 1; eexists; eexists; reflexivity. Qed.

Lemma expansion_not_pair t W : expansion t W -> forall ta tb, ty_of W <> TPair ta tb.
Proof. destruct 1; discriminate. Qed.

Lemma expansion_strip_outer_loans t W : expansion t W -> strip_outer_loans W = W.
Proof. destruct 1; simpl; rewrite strip_outer_loans_sym_of; reflexivity. Qed.

Lemma expansion_relabel t W l l' : expansion t W -> relabel_val l l' W = W.
Proof. destruct 1; simpl; rewrite relabel_sym; reflexivity. Qed.

(** * The invariant of the induction over [le_sharp]

    The right reads [VSymbolic t] at [pi'], bare or under one shared loan,
    and writes its expansion [W] there.  The left reads [u] at the
    corresponding place: the same symbolic value, and writing [W] there
    keeps it below the right; or a concrete value, and if it has the shape
    of [W] the left is already below the right's result. *)
Definition expand_case (ol or : state) : Prop :=
  sym_pair_free ol ->
  forall p pi pi' vr t,
    read_at or p MImm pi vr ->
    (vr = VSymbolic t /\ pi' = pi \/ exists l, vr = VShrLoan l (VSymbolic t) /\ pi' = push_backf PiUnloan pi) ->
    (exists W, expansion t W) ->
    exists pil pil' vl u,
      read_at ol p MImm pil vl /\
      (vl = u /\ pil' = pil \/ exists ll, vl = VShrLoan ll u /\ pil' = push_backf PiUnloan pil) /\
      ty_of u = t /\ shape_ok u /\
      (u = VSymbolic t /\ (forall W, expansion t W -> le_sharp (state_write pil' ol W) (state_write pi' or W))
       \/ u <> VSymbolic t /\ (forall t', u <> VIgnored t') /\
          (forall W, expansion t W -> same_head u W -> le_sharp ol (state_write pi' or W))).

(** What the left holds at [pil] where the right holds [VSymbolic t] at
    [pi]: the same leaf, the leaf under one more shared loan, or a concrete
    value of its type. *)
Definition exp_at (ol or : state) (pil pi : full_path) (vl : val) (t : ty) : Prop :=
  (vl = VSymbolic t /\ forall W, expansion t W -> le_sharp (state_write pil ol W) (state_write pi or W)) \/
  (exists k, vl = VShrLoan k (VSymbolic t) /\
     forall W, expansion t W -> le_sharp (state_write (push_backf PiUnloan pil) ol W) (state_write pi or W)) \/
  (ty_of vl = t /\ vl <> VSymbolic t /\ (forall t', vl <> VIgnored t') /\
     forall W, expansion t W -> shape_ok vl /\ (same_head vl W -> le_sharp ol (state_write pi or W))).

Section ExpandSim.
Variable ol or : state.
Variable VR : full_path -> val -> full_path -> val -> Prop.
Variable LR : loc -> loc -> Prop.
Hypothesis Hwf : not_nested ol.
Hypothesis Hstep : forall pil vl pi vr seg ur,
  fp_applies pil ol vl -> fp_applies pi or vr -> VR pil vl pi vr -> dp_applies [seg] vr ur ->
  (exists ul, dp_applies [seg] vl ul /\ VR (push_backf seg pil) ul (push_backf seg pi) ur) \/
  (exists k vl', vl = VShrLoan k vl' /\ VR (push_backf PiUnloan pil) vl' pi vr).
Hypothesis Hbor : forall pil vl pi t bc q l u,
  fp_applies pil ol vl -> fp_applies pi or (VBorrow t bc) -> VR pil vl pi (VBorrow t bc) -> vp_applies q bc (BShared l u) ->
  (exists t' bc' l' u', vl = VBorrow t' bc' /\ vp_applies q bc' (BShared l' u') /\ LR l' l) \/
  (exists k vl', vl = VShrLoan k vl' /\ VR (push_backf PiUnloan pil) vl' pi (VBorrow t bc)).
Hypothesis Hloan : forall fp l v, fp_applies fp or (VShrLoan l v) -> forall l', LR l' l ->
  exists fpl u', fp_applies fpl ol (VShrLoan l' u') /\ VR fpl (VShrLoan l' u') fp (VShrLoan l v).
Hypothesis Hframes : forall x b, state_get x or = Some b ->
  exists bl, state_get x ol = Some bl /\ VR (Inframes 0 x, []) bl (Inframes 0 x, []) b.
Hypothesis Hsym : forall pil vl pi t, fp_applies pil ol vl -> fp_applies pi or (VSymbolic t) ->
  VR pil vl pi (VSymbolic t) -> exp_at ol or pil pi vl t.

Lemma expand_sim : expand_case ol or.
Proof.
  intros _ p pi pi' vr t Hr Hshape [W0 HW0].
  destruct (read_sim ol or VR LR Hwf Hstep Hbor Hloan Hframes p pi vr Hr) as (pil & vl & Hrl & Hvr).
  pose proof (expansion_shape_ok _ _ HW0) as Hok.
  destruct Hshape as [[-> ->] | [l [-> ->]]].
  - destruct (Hsym _ _ _ _ (proj2 Hrl) (proj2 Hr) Hvr) as [[-> Hw] | [[k [-> Hw]] | (Hty & Hne & Hni & Hw)]].
    3: pose proof (proj1 (Hw _ HW0)) as Hok'; pose proof (fun W HW => proj2 (Hw W HW)) as Hw'; clear Hw; rename Hw' into Hw.
    + exists pil, pil, (VSymbolic t), (VSymbolic t); split; [exact Hrl | split; [left; split; reflexivity |]].
      split; [reflexivity | split; [exact Hok | left; split; [reflexivity | exact Hw]]].
    + exists pil, (push_backf PiUnloan pil), (VShrLoan k (VSymbolic t)), (VSymbolic t).
      split; [exact Hrl | split; [right; exists k; split; reflexivity |]].
      split; [reflexivity | split; [exact Hok | left; split; [reflexivity | exact Hw]]].
    + exists pil, pil, vl, vl; split; [exact Hrl | split; [left; split; reflexivity |]].
      split; [exact Hty | split; [exact Hok' | right; split; [exact Hne | split; [exact Hni | exact Hw]]]].
  - assert (Hd : dp_applies [PiUnloan] (VShrLoan l (VSymbolic t)) (VSymbolic t)) by (constructor; constructor).
    destruct (Hstep _ _ _ _ _ _ (proj2 Hrl) (proj2 Hr) Hvr Hd) as [[ul [Hul Hrel]] | [k [vl' [-> Hvr']]]].
    2:{ exfalso; assert (Hd' : dp_applies [PiUnloan] (VShrLoan l (VSymbolic t)) (VSymbolic t)) by (constructor; constructor).
        destruct (Hstep _ _ _ _ _ _ (fp_applies_push _ _ _ _ _ (proj2 Hrl) (DPUnloan _ _ _ _ (DPNil _))) (proj2 Hr) Hvr' Hd')
          as [[ul [Hul _]] | [k2 [vl'' [E _]]]]; [inversion Hul; subst | subst vl']; exact (Hwf _ _ _ _ (proj2 Hrl)). }
    inversion Hul; subst; match goal with Hn : dp_applies [] _ _ |- _ => inversion Hn; subst end.
    pose proof (fp_applies_push _ _ _ _ _ (proj2 Hrl) (DPUnloan _ _ _ _ (DPNil _))) as Hfl.
    destruct (Hsym _ _ _ _ Hfl (fp_applies_push _ _ _ _ _ (proj2 Hr) Hd) Hrel) as [[-> Hw] | [[k [-> Hw]] | (Hty & Hne & Hni & Hw)]].
    3: pose proof (proj1 (Hw _ HW0)) as Hok'; pose proof (fun W HW => proj2 (Hw W HW)) as Hw'; clear Hw; rename Hw' into Hw.
    + exists pil, (push_backf PiUnloan pil), (VShrLoan l0 (VSymbolic t)), (VSymbolic t).
      split; [exact Hrl | split; [right; exists l0; split; reflexivity |]].
      split; [reflexivity | split; [exact Hok | left; split; [reflexivity | exact Hw]]].
    + exfalso; exact (Hwf _ _ _ _ (proj2 Hrl)).
    + exists pil, (push_backf PiUnloan pil), (VShrLoan l0 ul), ul.
      split; [exact Hrl | split; [right; exists l0; split; reflexivity |]].
      split; [exact Hty | split; [exact Hok' | right; split; [exact Hne | split; [exact Hni | exact Hw]]]].
Qed.

End ExpandSim.

(** * Writes at a symbolic leaf

    The leaf has no children: a value of the state sits beside it or above
    it, and keeps its root node when the leaf is written. *)
Lemma leaf_cases o pi t fp x :
  fp_applies pi o (VSymbolic t) -> fp_applies fp o x ->
  (exists s, pi = (fst fp, snd fp ++ s)) \/ fp_disjoint fp pi.
Proof.
  intros Hpi Hx; destruct pi as [va d], fp as [va' d']; simpl.
  destruct (val_addr_eq_dec va va') as [-> | Hne].
  2:{ right; intros [[E _] | [E _]]; simpl in E; [exact (Hne (eq_sym E)) | exact (Hne E)]. }
  destruct (dp_cases d' d) as [[s ->] | [(seg & s & ->) | Hdis]].
  - left; exists s; reflexivity.
  - exfalso; pose proof (fp_applies_below _ _ _ _ _ _ Hpi Hx) as Hd; inversion Hd.
  - right; intros [[_ Hp] | [_ Hp]]; apply Hdis; [left; exact Hp | right; exact Hp].
Qed.

Lemma leaf_not_prefix o pi t fp x :
  fp_applies pi o (VSymbolic t) -> fp_applies fp o x -> (forall t', x <> VSymbolic t') -> ~ fp_is_prefix pi fp.
Proof.
  intros Hpi Hx Hne [E [s Es]]; destruct pi as [va d], fp as [va' d']; simpl in E, Es; subst va' d'.
  destruct s as [| seg s].
  - rewrite app_nil_r in Hx; exact (Hne _ (fp_applies_det _ _ _ _ Hx Hpi)).
  - pose proof (fp_applies_below _ _ _ _ _ _ Hpi Hx) as Hd; inversion Hd.
Qed.

Lemma leaf_write_keeps (R : val -> Prop) :
  (forall x y, node_shape y = node_shape x -> R x -> R y) -> (forall t, ~ R (VSymbolic t)) ->
  forall o pi t W fp x, fp_applies pi o (VSymbolic t) -> ty_of W = t -> fp_applies fp o x -> R x ->
  exists x', fp_applies fp (state_write pi o W) x' /\ R x'.
Proof.
  intros HR Hleaf o pi t W [va d] x Hpi Hty Hx HRx.
  destruct (node_write va d pi o x (VSymbolic t) W Hx Hpi Hty) as (x' & Hx' & Hsh).
  { apply (leaf_not_prefix _ _ _ _ _ Hpi Hx); intros t' ->; exact (Hleaf _ HRx). }
  exists x'; split; [exact Hx' | exact (HR _ _ Hsh HRx)].
Qed.

Lemma shr_loan_shape l x y : node_shape y = node_shape x -> is_shr_loan l x -> is_shr_loan l y.
Proof.
  intros E Hx; inversion Hx; subst; destruct y as [| | | | | | | ? [] | |]; simpl in E; try discriminate; injection E as ->; constructor.
Qed.

Lemma mut_loan_shape l x y : node_shape y = node_shape x -> (exists tl, x = VMutLoan l tl) -> exists tl, y = VMutLoan l tl.
Proof.
  intros E [tl ->]; destruct y as [| | | | | | | ? [] | |]; simpl in E; try discriminate; injection E as -> ->; exists tl; reflexivity.
Qed.

Lemma leaf_write_shr_loan o pi t W l :
  fp_applies pi o (VSymbolic t) -> ty_of W = t ->
  state_contains_shr_loan l o -> state_contains_shr_loan l (state_write pi o W).
Proof.
  intros Hpi Hty Hc; revert Hty; inversion Hc as [? ? fp v Hfp Hv]; subst; intro Hty.
  destruct (leaf_write_keeps (is_shr_loan l) (shr_loan_shape l) ltac:(intros t' C; inversion C) _ _ _ _ _ _ Hpi Hty Hfp Hv)
    as (v' & Hfp' & Hv').
  exact (SCSL _ _ _ _ Hfp' Hv').
Qed.

Lemma leaf_write_mut_loan o pi t W l :
  fp_applies pi o (VSymbolic t) -> ty_of W = t ->
  state_contains_mut_loan l o -> state_contains_mut_loan l (state_write pi o W).
Proof.
  intros Hpi Hty Hc; revert Hty; inversion Hc as [? ? fp tl Hfp]; subst; intro Hty.
  destruct (leaf_write_keeps (fun x => exists tl, x = VMutLoan l tl) (mut_loan_shape l) ltac:(intros t' [? C]; discriminate C)
              _ _ _ _ _ _ Hpi Hty Hfp (ex_intro _ tl eq_refl)) as (v' & Hfp' & [tl' ->]).
  exact (SCML _ _ _ _ Hfp').
Qed.

Lemma leaf_write_mut_bor o pi t W l :
  fp_applies pi o (VSymbolic t) -> ty_of W = t ->
  state_contains_mut_bor l o -> state_contains_mut_bor l (state_write pi o W).
Proof.
  intros Hpi Hty Hc; revert Hty; inversion Hc as [? ? fp v Hfp Hv]; subst; intro Hty.
  destruct (leaf_write_keeps (has_mut_entry l) (has_mut_entry_shape l) ltac:(intros t' C; inversion C) _ _ _ _ _ _ Hpi Hty Hfp Hv)
    as (v' & Hfp' & Hv').
  exact (SCMB _ _ _ _ Hfp' Hv').
Qed.

Lemma leaf_write_locs o pi t W l :
  fp_applies pi o (VSymbolic t) -> ty_of W = t -> val_has_no_locs W ->
  state_contains_loc l (state_write pi o W) -> state_contains_loc l o.
Proof.
  intros Hpi Hty Hnl Hc.
  destruct (state_updates_locs l pi o W _ (proj2 (state_updates_write _ _ _ _) (conj (ex_intro _ _ (conj Hpi Hty)) eq_refl)) Hc)
    as [H | H]; [exact H | exfalso; exact (Hnl _ H)].
Qed.

(** A loan keeps its place; its content changes only below the leaf. *)
Lemma leaf_write_loan o pi t W fp l v :
  fp_applies pi o (VSymbolic t) -> ty_of W = t -> fp_applies fp o (VShrLoan l v) ->
  exists v', fp_applies fp (state_write pi o W) (VShrLoan l v') /\ ty_of v' = ty_of v /\
    (v' = v \/ exists s, pi = (fst fp, snd fp ++ PiUnloan :: s) /\ v' = val_set s v W).
Proof.
  intros Hpi Hty Hfp; destruct fp as [va d]; simpl.
  destruct (leaf_cases _ _ _ _ _ Hpi Hfp) as [[s ->] | Hdis]; simpl in *.
  - destruct s as [| [| n | q] s]; [exfalso; rewrite app_nil_r in Hpi; discriminate (fp_applies_det _ _ _ _ Hpi Hfp) | | |].
    2,3: exfalso; pose proof (fp_applies_below _ _ _ _ _ _ Hfp Hpi) as Hd; inversion Hd.
    pose proof (fp_applies_below _ _ _ _ _ _ Hfp Hpi) as Hd; inversion Hd; subst.
    exists (val_set s v W); split; [| split].
    + rewrite (state_write_nest _ _ _ _ _ _ Hfp); simpl.
      exact (state_map_applies _ _ _ (fun _ => VShrLoan l (val_set s v W)) Hfp).
    + exact (val_set_ty _ _ _ W H3 eq_refl).
    + right; exists s; split; reflexivity.
  - exists v; split; [exact (state_map_disjoint_applies _ _ _ _ _ (fp_disjoint_sym _ _ Hdis) Hfp) | split; [reflexivity | left; reflexivity]].
Qed.

(** * Rules that only move values

    The right's roots are paths of the left holding the same value ([AR]);
    the two writes then land at related places. *)
Section RootSim.
Variable ol or : state.
Variable AR : val_addr -> full_path -> Prop.
Hypothesis Hwf : not_nested ol.
Hypothesis HAR_applies : forall va q x, AR va q -> state_get_va va or = Some x -> fp_applies q ol x.
Hypothesis HAR_total : forall va dp l u, fp_applies (va, dp) or (VShrLoan l u) -> exists q, AR va q.
Hypothesis HAR_frame : forall x, AR (Inframes 0 x) (Inframes 0 x, []).
Hypothesis Hwrite : forall va q dp t W, AR va q -> fp_applies (va, dp) or (VSymbolic t) -> expansion t W ->
  le_sharp (state_write (fst q, snd q ++ dp) ol W) (state_write (va, dp) or W).

Lemma expand_root : expand_case ol or.
Proof.
  apply (expand_sim ol or (fun pil vl pi vr => vl = vr /\ exists q, AR (fst pi) q /\ pil = (fst q, snd q ++ snd pi)) eq Hwf).
  - intros pil vl pi vr seg ur _ _ [<- [q [Hq ->]]] Hd; left; exists ur; split; [exact Hd |].
    split; [reflexivity | exists q; split; [exact Hq |]]; unfold push_backf, push_back; simpl; rewrite app_assoc; reflexivity.
  - intros pil vl pi t bc q0 l u _ _ [-> _] He; left; exists t, bc, l, u; split; [reflexivity | split; [exact He | reflexivity]].
  - intros [va dp] l v Hfp l' <-; destruct (HAR_total _ _ _ _ Hfp) as [q Hq].
    destruct Hfp as [x [Hx Hd]]; exists (fst q, snd q ++ dp), v.
    split; [exact (fp_applies_app _ _ _ _ _ (HAR_applies _ _ _ Hq Hx) Hd) | split; [reflexivity | exists q; split; [exact Hq | reflexivity]]].
  - intros x b Hg; exists b; rewrite state_get_va_root in Hg |- *.
    destruct (HAR_applies _ _ _ (HAR_frame x) Hg) as [bl [Hbl Hd]]; inversion Hd; subst.
    split; [exact Hbl | split; [reflexivity | exists (Inframes 0 x, []); split; [apply HAR_frame | reflexivity]]].
  - intros pil vl [va dp] t Hl Hr [-> [q [Hq ->]]]; left; split; [reflexivity | intros W HW].
    exact (Hwrite _ _ _ _ _ Hq Hr HW).
Qed.
End RootSim.

(** The right's roots are roots of the left ([RA]); both writes set the
    same value at the related roots. *)
Section RootsSim.
Variable ol or : state.
Variable RA : val_addr -> val_addr -> Prop.
Hypothesis Hwf : not_nested ol.
Hypothesis HRA_get : forall va va' x, RA va va' -> state_get_va va or = Some x -> state_get_va va' ol = Some x.
Hypothesis HRA_total : forall va dp l u, fp_applies (va, dp) or (VShrLoan l u) -> exists va', RA va va'.
Hypothesis HRA_frame : forall x, RA (Inframes 0 x) (Inframes 0 x).
Hypothesis Hwrite : forall va va' r dp t W, RA va va' -> state_get_va va or = Some r ->
  dp_applies dp r (VSymbolic t) -> expansion t W ->
  le_sharp (state_set_fun va' (val_set dp r W) ol) (state_set_fun va (val_set dp r W) or).

Lemma expand_roots : expand_case ol or.
Proof.
  apply (expand_root ol or (fun va q => exists va', RA va va' /\ q = (va', [])) Hwf).
  - intros va q x [va' [Hra ->]] Hx; exists x; split; [exact (HRA_get _ _ _ Hra Hx) | constructor].
  - intros va dp l u Hfp; destruct (HRA_total _ _ _ _ Hfp) as [va' Hra]; exists (va', []), va'; split; [exact Hra | reflexivity].
  - intro x; exists (Inframes 0 x); split; [apply HRA_frame | reflexivity].
  - intros va q dp t W [va' [Hra ->]] [r [Hr Hd]] HW; simpl.
    rewrite (state_write_root _ _ _ _ _ Hr), (state_write_root _ _ _ _ _ (HRA_get _ _ _ Hra Hr)).
    exact (Hwrite _ _ _ _ _ _ Hra Hr Hd HW).
Qed.
End RootsSim.

(** * Permutations *)

Lemma expand_case_LePermAnons fr an1 an2 (ab : list region_abs) :
  Permutation an1 an2 -> not_nested {| frames := fr; anons := an1; abs := ab |} ->
  expand_case {| frames := fr; anons := an1; abs := ab |} {| frames := fr; anons := an2; abs := ab |}.
Proof.
  intros Hp Hwf.
  apply (expand_roots _ _ (fun va va' =>
    (va' = va /\ forall k, va <> Anon k) \/
    (exists k k', va = Anon k /\ va' = Anon k' /\ nth_error an1 k' = nth_error an2 k /\
       forall y, Permutation (list_set k' y an1) (list_set k y an2))) Hwf).
  - intros va va' x [[-> Hna] | (k & k' & -> & -> & Hk & _)] Hx; [| simpl in *; rewrite Hk; exact Hx].
    destruct va as [n y | k | r i]; [exact Hx | exfalso; exact (Hna k eq_refl) | exact Hx].
  - intros [n y | k | r i] dp l u [x [Hx _]];
      [exists (Inframes n y); left; split; [reflexivity | discriminate] | | exists (InAbs r i); left; split; [reflexivity | discriminate]].
    simpl in Hx; destruct (perm_index _ _ _ _ Hp Hx) as (k' & Hk' & Hset).
    exists (Anon k'); right; exists k, k'; split; [reflexivity | split; [reflexivity | split; [rewrite Hk', Hx; reflexivity | exact Hset]]].
  - intro x; left; split; [reflexivity | discriminate].
  - intros va va' r dp t W [[-> Hna] | (k & k' & -> & -> & _ & Hset)] Hr Hd HW.
    + destruct va as [n y | k | r' i]; [| exfalso; exact (Hna k eq_refl) |]; simpl.
      * destruct (nth_error fr n); apply rt_step; apply LePermAnons; exact Hp.
      * destruct (nth_error ab r'); apply rt_step; apply LePermAnons; exact Hp.
    + simpl; apply rt_step; apply LePermAnons; apply Hset.
Qed.

Lemma expand_case_LePermAbs fr an (ab1 ab2 : list region_abs) :
  Permutation ab1 ab2 -> not_nested {| frames := fr; anons := an; abs := ab1 |} ->
  expand_case {| frames := fr; anons := an; abs := ab1 |} {| frames := fr; anons := an; abs := ab2 |}.
Proof.
  intros Hp Hwf.
  apply (expand_roots _ _ (fun va va' =>
    (va' = va /\ forall r i, va <> InAbs r i) \/
    (exists r r' i, va = InAbs r i /\ va' = InAbs r' i /\ nth_error ab1 r' = nth_error ab2 r /\
       forall y, Permutation (list_set r' y ab1) (list_set r y ab2))) Hwf).
  - intros va va' x [[-> Hna] | (r & r' & i & -> & -> & Hk & _)] Hx; [| simpl in *; unfold get_abs in *; simpl in *; rewrite Hk; exact Hx].
    destruct va as [n y | k | r i]; [exact Hx | exact Hx | exfalso; exact (Hna r i eq_refl)].
  - intros [n y | k | r i] dp l u [x [Hx _]];
      [exists (Inframes n y); left; split; [reflexivity | discriminate] | exists (Anon k); left; split; [reflexivity | discriminate] |].
    simpl in Hx; unfold get_abs in Hx; simpl in Hx; destruct (nth_error ab2 r) as [A |] eqn:HA; [| discriminate Hx].
    destruct (perm_index _ _ _ _ Hp HA) as (r' & Hr' & Hset).
    exists (InAbs r' i); right; exists r, r', i; split; [reflexivity | split; [reflexivity | split; [rewrite Hr', HA; reflexivity | exact Hset]]].
  - intro x; left; split; [reflexivity | discriminate].
  - intros va va' r0 dp t W [[-> Hna] | (r & r' & i & -> & -> & Hk & Hset)] Hr Hd HW.
    + destruct va as [n y | k | r' i]; [| | exfalso; exact (Hna r' i eq_refl)]; simpl.
      * destruct (nth_error fr n); apply rt_step; apply LePermAbs; exact Hp.
      * apply rt_step; apply LePermAbs; exact Hp.
    + simpl in Hr |- *; unfold get_abs in Hr; simpl in Hr; rewrite Hk.
      destruct (nth_error ab2 r) as [A |]; [| discriminate Hr].
      apply rt_step; apply LePermAbs; apply Hset.
Qed.

Lemma expand_case_LePermInAbs fr an (a a' : region_abs) (tl : list region_abs) :
  Permutation a a' -> not_nested {| frames := fr; anons := an; abs := a :: tl |} ->
  expand_case {| frames := fr; anons := an; abs := a :: tl |} {| frames := fr; anons := an; abs := a' :: tl |}.
Proof.
  intros Hp Hwf.
  apply (expand_roots _ _ (fun va va' =>
    (va' = va /\ forall i, va <> InAbs 0 i) \/
    (exists i i', va = InAbs 0 i /\ va' = InAbs 0 i' /\ nth_error a i' = nth_error a' i /\
       forall y, Permutation (list_set i' y a) (list_set i y a'))) Hwf).
  - intros va va' x [[-> Hna] | (i & i' & -> & -> & Hk & _)] Hx; [| simpl in *; rewrite Hk; exact Hx].
    destruct va as [n y | k | [| r] i]; [exact Hx | exact Hx | exfalso; exact (Hna i eq_refl) | exact Hx].
  - intros [n y | k | [| r] i] dp l u [x [Hx _]];
      [exists (Inframes n y); left; split; [reflexivity | discriminate] | exists (Anon k); left; split; [reflexivity | discriminate]
      | | exists (InAbs (S r) i); left; split; [reflexivity | discriminate]].
    simpl in Hx; destruct (perm_index _ _ _ _ Hp Hx) as (i' & Hi' & Hset).
    exists (InAbs 0 i'); right; exists i, i'; split; [reflexivity | split; [reflexivity | split; [rewrite Hi', Hx; reflexivity | exact Hset]]].
  - intro x; left; split; [reflexivity | discriminate].
  - intros va va' r0 dp t W [[-> Hna] | (i & i' & -> & -> & _ & Hset)] Hr Hd HW.
    + destruct va as [n y | k | [| r] i]; [| | exfalso; exact (Hna i eq_refl) |]; simpl.
      * destruct (nth_error fr n); apply rt_step; apply LePermInAbs; exact Hp.
      * apply rt_step; apply LePermInAbs; exact Hp.
      * destruct (nth_error tl r); apply rt_step; apply LePermInAbs; exact Hp.
    + simpl; apply rt_step; apply LePermInAbs; apply Hset.
Qed.

Lemma expand_case_LeEmptyAbs fr an (ab : list region_abs) :
  not_nested {| frames := fr; anons := an; abs := ab |} ->
  expand_case {| frames := fr; anons := an; abs := ab |} {| frames := fr; anons := an; abs := [] :: ab |}.
Proof.
  intro Hwf.
  apply (expand_roots _ _ (fun va va' =>
    (va' = va /\ forall r i, va <> InAbs r i) \/ (exists r i, va = InAbs (S r) i /\ va' = InAbs r i)) Hwf).
  - intros va va' x [[-> Hna] | (r & i & -> & ->)] Hx; [| exact Hx].
    destruct va as [n y | k | r i]; [exact Hx | exact Hx | exfalso; exact (Hna r i eq_refl)].
  - intros [n y | k | [| r] i] dp l u [x [Hx _]];
      [exists (Inframes n y); left; split; [reflexivity | discriminate] | exists (Anon k); left; split; [reflexivity | discriminate]
      | destruct i; discriminate Hx | exists (InAbs r i); right; exists r, i; split; reflexivity].
  - intro x; left; split; [reflexivity | discriminate].
  - intros va va' r0 dp t W [[-> Hna] | (r & i & -> & ->)] Hr Hd HW.
    + destruct va as [n y | k | r i]; [| | exfalso; exact (Hna r i eq_refl)]; simpl.
      * destruct (nth_error fr n); apply rt_step; apply LeEmptyAbs.
      * apply rt_step; apply LeEmptyAbs.
    + simpl; destruct (nth_error ab r); apply rt_step; apply LeEmptyAbs.
Qed.

(** * A value pushed in front of the anonymous values *)

Lemma set_fun_push_anon va y b o :
  (forall i, va <> Anon i) -> state_set_fun va y (push_anon b o) = push_anon b (state_set_fun va y o).
Proof.
  destruct o as [fr an ab]; destruct va as [n x | i | r i]; simpl; intro H;
    [destruct (nth_error fr n); reflexivity | exfalso; exact (H i eq_refl) | destruct (nth_error ab r); reflexivity].
Qed.

Lemma get_va_push_anon va b o : (forall i, va <> Anon i) -> state_get_va va (push_anon b o) = state_get_va va o.
Proof. destruct o as [fr an ab]; destruct va as [n x | i | r i]; intro H; [reflexivity | exfalso; exact (H i eq_refl) | reflexivity]. Qed.

Lemma expand_push_anon o b :
  not_nested o -> (forall dp l u, ~ dp_applies dp b (VShrLoan l u)) ->
  (forall pi t W, fp_applies pi o (VSymbolic t) -> expansion t W ->
     le_sharp (state_write pi o W) (push_anon b (state_write pi o W))) ->
  expand_case o (push_anon b o).
Proof.
  intros Hwf Hb Hrule.
  apply (expand_roots _ _ (fun va va' => (va' = va /\ forall i, va <> Anon i) \/ (exists i, va = Anon (S i) /\ va' = Anon i)) Hwf).
  - intros va va' x [[-> Hna] | (i & -> & ->)] Hx; [rewrite (get_va_push_anon _ _ _ Hna) in Hx; exact Hx | exact Hx].
  - intros [n y | [| k] | r i] dp l u [x [Hx Hd]];
      [exists (Inframes n y); left; split; [reflexivity | discriminate] | | exists (Anon k); right; exists k; split; reflexivity
      | exists (InAbs r i); left; split; [reflexivity | discriminate]].
    simpl in Hx; injection Hx as <-; exfalso; exact (Hb _ _ _ Hd).
  - intro x; left; split; [reflexivity | discriminate].
  - intros va va' r dp t W Hra Hr Hd HW.
    assert (Hr' : state_get_va va' o = Some r)
      by (destruct Hra as [[-> Hna] | (i & -> & ->)]; [rewrite (get_va_push_anon _ _ _ Hna) in Hr |]; exact Hr).
    assert (E : state_set_fun va (val_set dp r W) (push_anon b o) = push_anon b (state_set_fun va' (val_set dp r W) o))
      by (destruct Hra as [[-> Hna] | (i & -> & ->)]; [exact (set_fun_push_anon _ _ _ _ Hna) | destruct o; reflexivity]).
    rewrite E, <- (state_write_root _ dp _ _ W Hr').
    exact (Hrule (va', dp) t W (ex_intro _ r (conj Hr' Hd)) HW).
Qed.

Lemma expand_case_LeAnonValue o t :
  not_nested o -> expand_case o (push_anon (bot_of t) o).
Proof.
  intro Hwf; apply expand_push_anon; [exact Hwf | |].
  - intros dp l u Hd; exact (bot_of_no_locs l t (VCL _ _ _ _ Hd (IsShrLoan _ _))).
  - intros; apply rt_step; apply LeAnonValue.
Qed.

Lemma expand_case_LeAnonDead o t bc :
  not_nested o -> all_dead bc = true -> expand_case o (push_anon (VBorrow t bc) o).
Proof.
  intros Hwf E; apply expand_push_anon; [exact Hwf | |].
  - intros dp l u Hd; exact (dead_ref_no_shr_loans _ _ E (ex_intro _ dp (ex_intro _ l (ex_intro _ u Hd)))).
  - intros; apply rt_step; apply LeAnonDead, E.
Qed.

Lemma expand_case_LeFreshSharedBorrow o l v :
  not_nested o -> state_contains (VShrLoan l v) o ->
  expand_case o (push_anon (VBorrow (ty_of v) (SingleBorrow VPEpsilon (BShared l (ty_of v)))) o).
Proof.
  intros Hwf [fp Hfp]; apply expand_push_anon; [exact Hwf | intros dp l' u Hd; inversion Hd; subst; match goal with H : vp_applies _ _ _ |- _ => inversion H end |].
  intros pi t W Hpi HW.
  destruct (leaf_write_loan _ _ _ _ _ _ _ Hpi (expansion_ty _ _ HW) Hfp) as (v' & Hfp' & Ety & _).
  rewrite <- Ety; apply rt_step; apply LeFreshSharedBorrow; exists fp; exact Hfp'.
Qed.

(** * Writes inside an abstraction element *)

(** The abstraction lists of a state are built at type [list val] and at
    type [region_abs]; the list lemmas rewrite only when both agree. *)
Ltac norm_abs :=
  repeat match goal with
  | |- context [@cons (list val)] => change (@cons (list val)) with (@cons region_abs)
  | |- context [@app (list val)] => change (@app (list val)) with (@app region_abs)
  | |- context [@list_set (list val)] => change (@list_set (list val)) with (@list_set region_abs)
  | |- context [@length (list val)] => change (@length (list val)) with (@length region_abs)
  | |- context [@nth_error (list val)] => change (@nth_error (list val)) with (@nth_error region_abs)
  | H : context [@cons (list val)] |- _ => change (@cons (list val)) with (@cons region_abs) in H
  | H : context [@app (list val)] |- _ => change (@app (list val)) with (@app region_abs) in H
  | H : context [@list_set (list val)] |- _ => change (@list_set (list val)) with (@list_set region_abs) in H
  | H : context [@length (list val)] |- _ => change (@length (list val)) with (@length region_abs) in H
  | H : context [@nth_error (list val)] |- _ => change (@nth_error (list val)) with (@nth_error region_abs) in H
  end.


(** A value beside or above the leaf keeps its root node when the leaf is
    written, as [leaf_write_keeps] inside one value. *)
Lemma leaf_set_keeps (R : val -> Prop) :
  (forall x y, node_shape y = node_shape x -> R x -> R y) -> (forall t, ~ R (VSymbolic t)) ->
  forall v s t W dq x, dp_applies s v (VSymbolic t) -> ty_of W = t -> dp_applies dq v x -> R x ->
  exists x', dp_applies dq (val_set s v W) x' /\ R x'.
Proof.
  intros HR Hleaf v s t W dq x Hs Hty Hx HRx.
  destruct (dp_cases dq s) as [[s' ->] | [(seg & s' & ->) | Hdis]].
  - destruct s' as [| seg s'].
    + exfalso; rewrite app_nil_r in Hs; rewrite (dp_applies_det _ _ _ _ Hx Hs) in HRx; exact (Hleaf _ HRx).
    + destruct (dp_applies_split _ _ _ _ Hs) as (x0 & Hx0 & Hs'); rewrite (dp_applies_det _ _ _ _ Hx0 Hx) in Hs'.
      unfold val_set; rewrite val_map_app.
      exists (val_map (seg :: s') (fun _ => W) x); split; [exact (val_map_applies _ _ _ _ Hx) |].
      apply (HR x); [exact (node_shape_map _ _ _ _ _ Hs' (eq_trans Hty eq_refl)) | exact HRx].
  - exfalso; destruct (dp_applies_split _ _ _ _ Hx) as (y & Hy & Hd); rewrite (dp_applies_det _ _ _ _ Hy Hs) in Hd; inversion Hd.
  - exists x; split; [| exact HRx].
    apply val_map_disjoint_applies; [intros [H | H]; apply Hdis; [right | left]; exact H | exact Hx].
Qed.

Lemma loan_inside_set l v s t W : dp_applies s v (VSymbolic t) -> ty_of W = t -> loan_inside l v -> loan_inside l (val_set s v W).
Proof.
  intros Hs Hty (dq & u & Hd).
  destruct (leaf_set_keeps (is_shr_loan l) (shr_loan_shape l) ltac:(intros t' C; inversion C) _ _ _ _ _ _ Hs Hty Hd (IsShrLoan_ _ _))
    as (x' & Hx' & Hl); inversion Hl; subst; exists dq, v0; exact Hx'.
Qed.

Lemma leaf_write_abs_covers o pi t W a a' l :
  fp_applies pi o (VSymbolic t) -> ty_of W = t ->
  (forall x, In x a -> (exists t' l0, x = VBorrow t' (SingleBorrow VPEpsilon (BShared l0 t'))) -> In x a') ->
  abs_covers o a l -> abs_covers (state_write pi o W) a' l.
Proof.
  intros Hpi Hty Hin [l0 t' v Hb [fp Hc] Hl].
  destruct (leaf_write_loan _ _ _ _ _ _ _ Hpi Hty Hc) as (v' & Hc' & _ & [-> | (s & -> & ->)]).
  - exact (CoversUnder _ _ _ l0 t' v (Hin _ Hb (ex_intro _ _ (ex_intro _ _ eq_refl))) (ex_intro _ fp Hc') Hl).
  - refine (CoversUnder _ _ _ l0 t' _ (Hin _ Hb (ex_intro _ _ (ex_intro _ _ eq_refl))) (ex_intro _ fp Hc') _).
    apply (loan_inside_set _ _ _ t); [| exact Hty | exact Hl].
    pose proof (fp_applies_below _ _ _ _ _ _ Hc Hpi) as Hd; inversion Hd; subst; assumption.
Qed.

Lemma expand_case_LeAbsDropCoveredBorrow fr an (a : region_abs) (tl : list region_abs) l t :
  not_nested {| frames := fr; anons := an; abs := (VBorrow t (SingleBorrow VPEpsilon (BShared l t)) :: a) :: tl |} ->
  abs_covers {| frames := fr; anons := an; abs := a :: tl |} a l ->
  expand_case {| frames := fr; anons := an; abs := (VBorrow t (SingleBorrow VPEpsilon (BShared l t)) :: a) :: tl |}
              {| frames := fr; anons := an; abs := a :: tl |}.
Proof.
  intros Hwf Hcov.
  apply (expand_roots _ _ (fun va va' => (va' = va /\ forall i, va <> InAbs 0 i) \/ (exists i, va = InAbs 0 i /\ va' = InAbs 0 (S i))) Hwf).
  - intros va va' x [[-> Hna] | (i & -> & ->)] Hx; [| exact Hx].
    destruct va as [n y | k | [| r] i]; [exact Hx | exact Hx | exfalso; exact (Hna i eq_refl) | exact Hx].
  - intros [n y | k | [| r] i] dp l' u [x [Hx _]];
      [exists (Inframes n y); left; split; [reflexivity | discriminate] | exists (Anon k); left; split; [reflexivity | discriminate]
      | exists (InAbs 0 (S i)); right; exists i; split; reflexivity | exists (InAbs (S r) i); left; split; [reflexivity | discriminate]].
  - intro x; left; split; [reflexivity | discriminate].
  - intros va va' r dp t' W Hra Hr Hd HW; pose proof (expansion_ty _ _ HW) as Ety.
    assert (Hpi : fp_applies (va, dp) {| frames := fr; anons := an; abs := a :: tl |} (VSymbolic t')) by (exists r; split; assumption).
    destruct Hra as [[-> Hna] | (i & -> & ->)].
    + assert (Hcov' : abs_covers (state_set_fun va (val_set dp r W) {| frames := fr; anons := an; abs := a :: tl |}) a l).
      { rewrite <- (state_write_root _ _ _ _ _ Hr); exact (leaf_write_abs_covers _ _ _ _ _ _ _ Hpi Ety (fun x Hx _ => Hx) Hcov). }
      destruct va as [n y | k | [| r'] i]; [| | exfalso; exact (Hna i eq_refl) |]; simpl in Hcov' |- *.
      * destruct (nth_error fr n); apply rt_step; apply LeAbsDropCoveredBorrow; exact Hcov'.
      * apply rt_step; apply LeAbsDropCoveredBorrow; exact Hcov'.
      * destruct (nth_error tl r'); apply rt_step; apply LeAbsDropCoveredBorrow; exact Hcov'.
    + assert (Hcov' : abs_covers (state_set_fun (InAbs 0 i) (val_set dp r W) {| frames := fr; anons := an; abs := a :: tl |})
                        (list_set i (val_set dp r W) a) l).
      { rewrite <- (state_write_root _ _ _ _ _ Hr); apply (leaf_write_abs_covers _ _ _ _ a _ _ Hpi Ety); [| exact Hcov].
        intros x Hx (tx & lx & ->); apply (In_list_set _ _ _ _ r Hx Hr).
        intros <-; exact (shr_ref_not_sym _ _ _ _ _ Hd). }
      simpl in Hcov' |- *; apply rt_step; apply LeAbsDropCoveredBorrow; exact Hcov'.
Qed.

(** * Ending a shared loan held by an abstraction *)

Lemma le_end_loan_abs FR an (hd tl : list region_abs) (a_hd a_tl : region_abs) l v :
  val_has_no_locs v ->
  ~ state_contains_loc l {| frames := FR; anons := an; abs := hd ++ (a_hd ++ a_tl) :: tl |} ->
  le1 {| frames := FR; anons := an; abs := hd ++ (a_hd ++ VShrLoan l v :: a_tl) :: tl |}
      {| frames := FR; anons := an; abs := hd ++ (a_hd ++ a_tl) :: tl |}.
Proof.
  intros Hnl Hno.
  apply LeEndSharedLoan with (fp := (InAbs (length hd) (length a_hd), [])) (l := l) (v := v); [left; eexists _, _; reflexivity | | exact Hno].
  exact (GiveBackAbs v (VShrLoan l v) FR an hd a_hd a_tl tl Hnl).
Qed.

Lemma expand_case_end_loan_abs FR an (hd tl : list region_abs) (a_hd a_tl : region_abs) l v :
  not_nested {| frames := FR; anons := an; abs := hd ++ (a_hd ++ VShrLoan l v :: a_tl) :: tl |} ->
  val_has_no_locs v ->
  ~ state_contains_loc l {| frames := FR; anons := an; abs := hd ++ (a_hd ++ a_tl) :: tl |} ->
  expand_case {| frames := FR; anons := an; abs := hd ++ (a_hd ++ VShrLoan l v :: a_tl) :: tl |}
              {| frames := FR; anons := an; abs := hd ++ (a_hd ++ a_tl) :: tl |}.
Proof.
  intros Hwf Hnl Hno; norm_abs.
  pose proof (nth_error_mid_ne hd tl (a_hd ++ VShrLoan l v :: a_tl) (a_hd ++ a_tl)) as Hmid.
  apply (expand_roots _ _ (fun va va' =>
    (va' = va /\ forall i, va <> InAbs (length hd) i) \/
    (exists i, va = InAbs (length hd) i /\ (i < length a_hd /\ va' = va \/ length a_hd <= i /\ va' = InAbs (length hd) (S i)))) Hwf).
  - intros va va' x [[-> Hna] | (i & -> & [[Hi ->] | [Hi ->]])] Hx.
    + destruct va as [n y | k | r i]; [exact Hx | exact Hx |]; simpl in Hx |- *; unfold get_abs in *; simpl in *.
      rewrite (Hmid r) by (intros ->; exact (Hna i eq_refl)); exact Hx.
    + unfold state_get_va, get_abs in Hx |- *; simpl (abs _) in *; rewrite nth_error_length in Hx |- *.
      rewrite nth_error_app1 in Hx |- * by assumption; exact Hx.
    + unfold state_get_va, get_abs in Hx |- *; simpl (abs _) in *; rewrite nth_error_length in Hx |- *.
      rewrite nth_error_app2 in Hx |- * by lia; replace (S i - length a_hd) with (S (i - length a_hd)) by lia; exact Hx.
  - intros [n y | k | r i] dp l' u _; [exists (Inframes n y); left; split; [reflexivity | discriminate] | exists (Anon k); left; split; [reflexivity | discriminate] |].
    destruct (Nat.eq_dec r (length hd)) as [-> | Hne]; [| exists (InAbs r i); left; split; [reflexivity | intros i' E; injection E as E _; exact (Hne E)]].
    destruct (Nat.lt_ge_cases i (length a_hd)) as [Hi | Hi];
      [exists (InAbs (length hd) i); right; exists i; split; [reflexivity | left; split; [exact Hi | reflexivity]]
      | exists (InAbs (length hd) (S i)); right; exists i; split; [reflexivity | right; split; [exact Hi | reflexivity]]].
  - intro x; left; split; [reflexivity | discriminate].
  - intros va va' r dp t W Hra Hr Hd HW; pose proof (expansion_ty _ _ HW) as Ety.
    assert (Hpi : fp_applies (va, dp) {| frames := FR; anons := an; abs := hd ++ (a_hd ++ a_tl) :: tl |} (VSymbolic t)) by (exists r; split; assumption).
    assert (Hno' : forall o', state_set_fun va (val_set dp r W) {| frames := FR; anons := an; abs := hd ++ (a_hd ++ a_tl) :: tl |} = o' ->
                    ~ state_contains_loc l o').
    { intros o' <-; rewrite <- (state_write_root _ _ _ _ _ Hr); intro C.
      exact (Hno (leaf_write_locs _ _ _ _ _ Hpi Ety (expansion_no_locs _ _ HW) C)). }
    destruct Hra as [[-> Hna] | (i & -> & [[Hi ->] | [Hi ->]])].
    + destruct va as [n y | k | r' i]; simpl in Hno' |- *; norm_abs.
      * destruct (nth_error FR n); (apply rt_step; apply le_end_loan_abs; [exact Hnl | apply Hno'; reflexivity]).
      * apply rt_step; apply le_end_loan_abs; [exact Hnl | apply Hno'; reflexivity].
      * assert (Hne : r' <> length hd) by (intros ->; exact (Hna i eq_refl)).
        unfold get_abs; rewrite (Hmid r' Hne).
        unfold state_get_va, get_abs in Hr; simpl (abs _) in Hr.
        match goal with |- context [nth_error ?L r'] => destruct (nth_error L r') as [A |] eqn:HA end.
        2:{ exfalso; discriminate Hr. }
        destruct (list_set_other_mid hd tl (list_set i (val_set dp r W) A) r' Hne) as (hd' & tl' & Hlen & Hset).
        rewrite !Hset; apply rt_step; apply le_end_loan_abs; [exact Hnl |].
        specialize (Hno' _ eq_refl); simpl in Hno'; rewrite Hset in Hno'; exact Hno'.
    + simpl in Hno' |- *; unfold get_abs in *; norm_abs.
      rewrite nth_error_length in Hno'; rewrite !nth_error_length.
      rewrite list_set_app in Hno'; rewrite !list_set_app.
      rewrite list_set_app_l in Hno' by assumption; rewrite !list_set_app_l by assumption.
      apply rt_step; apply le_end_loan_abs; [exact Hnl | apply Hno'; reflexivity].
    + simpl in Hno'; unfold state_set_fun, get_abs in *; cbn [abs]; norm_abs.
      rewrite nth_error_length in Hno'; rewrite !nth_error_length; cbv beta iota.
      rewrite list_set_app in Hno'; rewrite !list_set_app.
      rewrite list_set_app_ge in Hno' by lia; rewrite !list_set_app_ge by lia.
      replace (S i - length a_hd) with (S (i - length a_hd)) by lia; simpl (list_set (S _) _ (_ :: _)).
      apply rt_step; apply le_end_loan_abs; [exact Hnl | apply Hno'; reflexivity].
Qed.

(** * What a leaf write leaves below it *)

Lemma val_set_applies_inv s v t W dq x :
  dp_applies s v (VSymbolic t) -> ty_of W = t -> dp_applies dq (val_set s v W) x ->
  (exists s', dq = s ++ s' /\ dp_applies s' W x) \/ (exists x0, dp_applies dq v x0 /\ node_shape x = node_shape x0).
Proof.
  intros Hs Hty Hx.
  destruct (dp_cases s dq) as [[s' ->] | [(seg & s' & ->) | Hdis]].
  - left; exists s'; split; [reflexivity | exact (val_map_below _ _ _ _ _ _ Hs Hx)].
  - right; destruct (dp_applies_split _ _ _ _ Hs) as (x0 & Hx0 & Hs').
    unfold val_set in Hx; rewrite val_map_app in Hx.
    rewrite (dp_applies_det _ _ _ _ Hx (val_map_applies _ _ _ _ Hx0)).
    exists x0; split; [exact Hx0 | exact (node_shape_map _ _ _ _ _ Hs' (eq_trans Hty eq_refl))].
  - right; exists x; split; [| reflexivity].
    rewrite <- (val_set_self _ _ _ Hs) at 1.
    pose proof (val_map_disjoint_applies _ _ (fun _ => VSymbolic t) _ _ Hdis Hx) as H.
    unfold val_set in H |- *; rewrite val_map_comp in H.
    exact H.
Qed.

(** A property of nodes held nowhere in [v] or [W] is held nowhere after
    writing [W] over a symbolic leaf of [v]. *)
Lemma nob_set (R : val -> Prop) :
  (forall x y, node_shape y = node_shape x -> R x -> R y) ->
  forall s v t W, dp_applies s v (VSymbolic t) -> ty_of W = t -> nob R v -> nob R W -> nob R (val_set s v W).
Proof.
  intros HR s v t W Hs Hty Hv HW dq x Hx HRx.
  destruct (val_set_applies_inv _ _ _ _ _ _ Hs Hty Hx) as [(s' & _ & Hx') | (x0 & Hx0 & Hsh)].
  - exact (HW _ _ Hx' HRx).
  - exact (Hv _ _ Hx0 (HR _ _ (eq_sym Hsh) HRx)).
Qed.

Lemma dead_entry_shape t bc t' bc' :
  node_shape (VBorrow t' bc') = node_shape (VBorrow t bc) -> has_dead_entry bc -> has_dead_entry bc'.
Proof.
  intros E (q & k & He); simpl in E; inversion He; subst.
  - destruct bc' as [q1 b' | b0' b1']; [| discriminate E]; injection E as _ <- Eb.
    destruct b'; simpl in Eb; try discriminate; injection Eb as <-; eexists; eexists; constructor.
  - destruct bc' as [q1 b' | b0' b1']; [discriminate E |]; injection E as _ E0 _.
    destruct b0'; simpl in E0; try discriminate; injection E0 as <-; exists VP0; eexists; constructor.
  - destruct bc' as [q1 b' | b0' b1']; [discriminate E |]; injection E as _ _ E1.
    destruct b1'; simpl in E1; try discriminate; injection E1 as <-; exists VP1; eexists; constructor.
Qed.

Lemma bt_shape x y : node_shape y = node_shape x -> bt x -> bt y.
Proof.
  intros E [[t ->] | (t & bc & -> & Hd)].
  - destruct y as [| | | | | | | ? [] | |]; simpl in E; try discriminate; injection E as <-; left; eexists; reflexivity.
  - destruct y as [| | | | | | | t' bc' | |]; simpl in E; try (destruct bc; discriminate).
    right; exists t', bc'; split; [reflexivity | exact (dead_entry_shape _ _ _ _ E Hd)].
Qed.

Lemma mut_loan_shape' x y : node_shape y = node_shape x -> mut_loan x -> mut_loan y.
Proof. intros E (l & tl & Ex); destruct (mut_loan_shape l x y E (ex_intro _ tl Ex)) as [tl' ->]; exists l, tl'; reflexivity. Qed.

Lemma set_nob (Bp : val -> Prop) dq v x w :
  (forall a b, node_shape b = node_shape a -> Bp a -> Bp b) ->
  dp_applies dq v x -> ty_of w = ty_of x -> nob Bp v -> nob Bp w -> nob Bp (val_set dq v w).
Proof.
  intros Hshape Hx Hty Hv Hw d0 z Hz Bz.
  destruct (dp_cases dq d0) as [[s ->] | [(seg & s & ->) | Hdis]].
  - exact (Hw s z (val_map_below _ _ _ _ _ _ Hx Hz) Bz).
  - destruct (dp_applies_split _ _ _ _ Hx) as (z0 & Hz0 & Hs).
    assert (E : z = val_map (seg :: s) (fun _ => w) z0).
    { apply (dp_applies_det _ _ _ _ Hz); unfold val_set; rewrite val_map_app; exact (val_map_applies _ _ _ _ Hz0). }
    subst z; apply (Hv d0 z0 Hz0); exact (Hshape _ _ (eq_sym (node_shape_map seg s (fun _ => w) z0 x Hs Hty)) Bz).
  - pose proof (val_map_disjoint_applies _ _ (fun _ => x) _ _ Hdis Hz) as H.
    unfold val_set in H; rewrite val_map_comp in H; change (dp_applies d0 (val_set dq v x) z) in H.
    rewrite (val_set_self _ _ _ Hx) in H; exact (Hv _ _ H Bz).
Qed.

Lemma unset_nob (Bp : val -> Prop) dq x y w :
  (forall a b, node_shape b = node_shape a -> Bp a -> Bp b) ->
  dp_applies dq x y -> ty_of w = ty_of y -> nob Bp (val_set dq x w) -> nob Bp y -> nob Bp x.
Proof.
  intros Hshape Hd Hty Hr Hy d z Hz Bz; destruct (dp_cases dq d) as [[s' ->] | [(seg & s' & ->) | Hdis]].
  - destruct (dp_applies_split _ _ _ _ Hz) as (y' & Hy' & Hs); rewrite (dp_applies_det _ _ _ _ Hy' Hd) in Hs.
    exact (Hy _ _ Hs Bz).
  - destruct (dp_applies_split _ _ _ _ Hd) as (y' & Hy' & Hs); rewrite (dp_applies_det _ _ _ _ Hy' Hz) in Hs.
    apply (Hr d (val_map (seg :: s') (fun _ => w) z)).
    + unfold val_set; rewrite val_map_app; exact (val_map_applies _ _ _ _ Hz).
    + apply (Hshape z); [exact (node_shape_map seg s' (fun _ => w) z y Hs Hty) | exact Bz].
  - exact (Hr _ _ (val_map_disjoint_applies _ _ _ _ _ Hdis Hz) Bz).
Qed.

Lemma nob_loan_any (Bp : val -> Prop) k u : ~ Bp (VShrLoan k u) -> nob Bp u -> nob Bp (VShrLoan k u).
Proof. intros Hk Hu [| s dq] z Hz; inversion Hz; subst; [exact Hk | eapply Hu; eassumption]. Qed.

Lemma entry_node_shape a b t bc q e : node_shape b = node_shape a -> a = VBorrow t bc -> vp_applies q bc e ->
  exists t' bc' e', b = VBorrow t' bc' /\ vp_applies q bc' e' /\ entry_shape e' = entry_shape e.
Proof.
  intros E -> Hq; destruct b as [| | | | | | | t' bc' | |]; cbn [node_shape] in E; try (destruct bc; discriminate E).
  exists t', bc'; destruct bc as [q0 e0 | e0 e1], bc' as [q1 e2 | e2 e3]; cbn [node_shape] in E; try discriminate E;
    injection E; intros; subst; inversion Hq; subst; eexists; (split; [reflexivity | split; [constructor | eassumption]]).
Qed.

Lemma mb_shape a b : node_shape b = node_shape a -> (exists l, has_mut_entry l a) -> exists l, has_mut_entry l b.
Proof.
  intros E [l Hm]; inversion Hm as [? t bc q a0 He]; subst.
  destruct (entry_node_shape _ _ _ _ _ _ E eq_refl He) as (t' & bc' & e' & -> & He' & Es).
  destruct e'; simpl in Es; try discriminate Es; injection Es as -> _; exists l; econstructor; exact He'.
Qed.

Lemma sb_shape a b : node_shape b = node_shape a -> (exists l, has_shr_entry l a) -> exists l, has_shr_entry l b.
Proof.
  intros E [l Hm]; inversion Hm as [? t bc q a0 He]; subst.
  destruct (entry_node_shape _ _ _ _ _ _ E eq_refl He) as (t' & bc' & e' & -> & He' & Es).
  destruct e'; simpl in Es; try discriminate Es; injection Es as -> _; exists l; econstructor; exact He'.
Qed.

Lemma no_borrows_nob v : no_borrows v <-> nob (fun x => exists l, has_mut_entry l x) v /\ nob (fun x => exists l, has_shr_entry l x) v.
Proof.
  split.
  - intros [Hm Hs]; split; intros dq x Hx [l Hl]; [apply Hm | apply Hs]; exists dq, l, x; split; assumption.
  - intros [Hm Hs]; split; intros (dq & l & x & Hx & Hl); [exact (Hm _ _ Hx (ex_intro _ l Hl)) | exact (Hs _ _ Hx (ex_intro _ l Hl))].
Qed.

Lemma ibl_shape' x y : node_shape y = node_shape x -> (exists l, is_borrow_loan l x) -> exists l, is_borrow_loan l y.
Proof. intros E [l H]; exists l; exact (ibl_shape l x y E H). Qed.

Lemma no_locs_nob v : val_has_no_locs v <-> nob (fun x => exists l, is_borrow_loan l x) v.
Proof.
  split.
  - intros Hn dq x Hd [l Hl]; exact (Hn l (VCL _ _ _ _ Hd Hl)).
  - intros Hn l Hc; inversion Hc as [? dq ? sv Hd Hl]; subst; exact (Hn _ _ Hd (ex_intro _ l Hl)).
Qed.

Lemma leaf_set_no_locs s v t W : dp_applies s v (VSymbolic t) -> ty_of W = t -> val_has_no_locs v -> val_has_no_locs W -> val_has_no_locs (val_set s v W).
Proof. intros Hs Hty Hv HW; apply no_locs_nob; apply (nob_set _ ibl_shape' _ _ _ _ Hs Hty); apply no_locs_nob; assumption. Qed.

Lemma leaf_set_no_bottoms s v t W : dp_applies s v (VSymbolic t) -> ty_of W = t -> no_bottoms v -> no_bottoms W -> no_bottoms (val_set s v W).
Proof. intros Hs Hty Hv HW; apply no_bottoms_clean; apply (nob_set _ bt_shape _ _ _ _ Hs Hty); apply no_bottoms_clean; assumption. Qed.

Lemma leaf_set_no_mut_loans s v t W : dp_applies s v (VSymbolic t) -> ty_of W = t -> no_mut_loans v -> no_mut_loans W -> no_mut_loans (val_set s v W).
Proof. intros Hs Hty Hv HW; apply no_mut_loans_nob; apply (nob_set _ mut_loan_shape' _ _ _ _ Hs Hty); apply no_mut_loans_nob; assumption. Qed.

Lemma leaf_set_no_borrows s v t W : dp_applies s v (VSymbolic t) -> ty_of W = t -> no_borrows v -> val_has_no_locs W -> no_borrows (val_set s v W).
Proof.
  intros Hs Hty [Hm Hsh] HW; split.
  - intros (dq & l & w & Hd & He).
    destruct (val_set_applies_inv _ _ _ _ _ _ Hs Hty Hd) as [(s' & _ & Hd') | (x0 & Hx0 & Hsh')].
    + exact (HW l (VCL _ _ _ _ Hd' (IsMutEntry _ _ He))).
    + exact (Hm (ex_intro _ dq (ex_intro _ l (ex_intro _ x0 (conj Hx0 (has_mut_entry_shape _ _ _ (eq_sym Hsh') He)))))).
  - intros (dq & l & w & Hd & He).
    destruct (val_set_applies_inv _ _ _ _ _ _ Hs Hty Hd) as [(s' & _ & Hd') | (x0 & Hx0 & Hsh')].
    + exact (HW l (VCL _ _ _ _ Hd' (IsShrEntry _ _ He))).
    + exact (Hsh (ex_intro _ dq (ex_intro _ l (ex_intro _ x0 (conj Hx0 (has_shr_entry_shape _ _ _ (eq_sym Hsh') He)))))).
Qed.

Lemma leaf_set_no_outer_loan s v t W :
  dp_applies s v (VSymbolic t) -> ~ has_outer_loan v -> ~ has_outer_loan W -> ~ has_outer_loan (val_set s v W).
Proof.
  unfold has_outer_loan, val_set; intro H; remember (VSymbolic t) as x eqn:Ex.
  induction H as [v | v0 v1 v dp Hv IH | v0 v1 v dp Hv IH | v0 v tt dp Hv IH | v0 v tt dp Hv IH | v0 v l dp Hv IH | tb bc q l v0 v dp He Hv IH];
    intros Hv0 HW; simpl in *.
  - subst; exact HW.
  - intro C; apply Hv0; apply Bool.orb_true_iff; apply Bool.orb_true_iff in C as [C | C]; [left; exfalso; exact (IH Ex ltac:(intro C'; apply Hv0; apply Bool.orb_true_iff; left; exact C') HW C) | right; exact C].
  - intro C; apply Hv0; apply Bool.orb_true_iff; apply Bool.orb_true_iff in C as [C | C]; [left; exact C | right; exfalso; exact (IH Ex ltac:(intro C'; apply Hv0; apply Bool.orb_true_iff; right; exact C') HW C)].
  - exact (IH Ex Hv0 HW).
  - exact (IH Ex Hv0 HW).
  - exfalso; apply Hv0; reflexivity.
  - discriminate.
Qed.

(** * Merging two abstractions *)

Lemma merge_abs_index a0 a1 a :
  merge_abs a0 a1 a -> forall i x, nth_error a i = Some x ->
  (exists j, nth_error a0 j = Some x /\
     forall y, (forall l v, x = VShrLoan l v -> exists v', y = VShrLoan l v') -> merge_abs (list_set j y a0) a1 (list_set i y a)) \/
  (exists j, nth_error a1 j = Some x /\ forall y, merge_abs a0 (list_set j y a1) (list_set i y a)).
Proof.
  induction 1 as [a0 a1 | l t a0 a1 a Hm IH | l v t a0 a1 a Hin Hm IH]; intros i x Hx.
  - destruct (Nat.lt_ge_cases i (length a0)) as [Hi | Hi].
    + left; exists i; rewrite nth_error_app1 in Hx by exact Hi; split; [exact Hx | intros y _; rewrite list_set_app_l by exact Hi; constructor].
    + right; exists (i - length a0); rewrite nth_error_app2 in Hx by exact Hi; split; [exact Hx | intro y; rewrite list_set_app_ge by exact Hi; constructor].
  - destruct (IH i x Hx) as [(j & Hj & H) | (j & Hj & H)]; [left; exists (S j) | right; exists (S j)]; (split; [exact Hj |]).
    + intros y Hy; simpl; apply MergeAbsMut; exact (H y Hy).
    + intros y; simpl; apply MergeAbsMut; exact (H y).
  - destruct (IH i x Hx) as [(j & Hj & H) | (j & Hj & H)]; [left; exists j | right; exists (S j)]; (split; [exact Hj |]).
    + intros y Hy; destruct (In_nth_error _ _ Hin) as [m Hm'].
      destruct (Nat.eq_dec m j) as [-> | Hne].
      * rewrite Hm' in Hj; injection Hj as Ex; subst x; destruct (Hy l v eq_refl) as [v' ->].
        apply MergeAbsShared with (v := v'); [| exact (H _ Hy)].
        apply nth_error_In with (n := j); apply nth_error_list_set; rewrite Hm'; discriminate.
      * apply MergeAbsShared with (v := v); [| exact (H _ Hy)].
        apply nth_error_In with (n := m); rewrite nth_error_list_set_other by exact Hne; exact Hm'.
    + intro y; simpl; apply MergeAbsShared with (v := v); [exact Hin | exact (H y)].
Qed.

Lemma leaf_keeps_loan_head x dp t W : dp_applies dp x (VSymbolic t) -> forall l v, x = VShrLoan l v -> exists v', val_set dp x W = VShrLoan l v'.
Proof. intros Hd l v ->; inversion Hd; subst; eexists; reflexivity. Qed.

Lemma expand_case_LeMergeAbs fr an (a0 a1 a : region_abs) (tl : list region_abs) :
  merge_abs a0 a1 a -> not_nested {| frames := fr; anons := an; abs := a0 :: a1 :: tl |} ->
  expand_case {| frames := fr; anons := an; abs := a0 :: a1 :: tl |} {| frames := fr; anons := an; abs := a :: tl |}.
Proof.
  intros Hm Hwf.
  apply (expand_roots _ _ (fun va va' =>
    (va' = va /\ forall r i, va <> InAbs r i) \/
    (exists r i, va = InAbs (S r) i /\ va' = InAbs (S (S r)) i) \/
    (exists i j x, va = InAbs 0 i /\ nth_error a i = Some x /\
       (va' = InAbs 0 j /\ nth_error a0 j = Some x /\
          (forall y, (forall l v, x = VShrLoan l v -> exists v', y = VShrLoan l v') -> merge_abs (list_set j y a0) a1 (list_set i y a)) \/
        va' = InAbs 1 j /\ nth_error a1 j = Some x /\ forall y, merge_abs a0 (list_set j y a1) (list_set i y a)))) Hwf).
  - intros va va' x [[-> Hna] | [(r & i & -> & ->) | (i & j & x0 & -> & Hi & [(-> & Hj & _) | (-> & Hj & _)])]] Hx; try exact Hx.
    + destruct va as [n y | k | r i]; [exact Hx | exact Hx | exfalso; exact (Hna r i eq_refl)].
    + simpl in Hx |- *; rewrite Hi in Hx; injection Hx as ->; exact Hj.
    + simpl in Hx |- *; rewrite Hi in Hx; injection Hx as ->; exact Hj.
  - intros [n y | k | [| r] i] dp l u [x [Hx _]];
      [exists (Inframes n y); left; split; [reflexivity | discriminate] | exists (Anon k); left; split; [reflexivity | discriminate]
      | | exists (InAbs (S (S r)) i); right; left; exists r, i; split; reflexivity].
    simpl in Hx; destruct (merge_abs_index _ _ _ Hm _ _ Hx) as [(j & Hj & H) | (j & Hj & H)].
    + exists (InAbs 0 j); right; right; exists i, j, x; split; [reflexivity | split; [exact Hx | left; split; [reflexivity | split; [exact Hj | exact H]]]].
    + exists (InAbs 1 j); right; right; exists i, j, x; split; [reflexivity | split; [exact Hx | right; split; [reflexivity | split; [exact Hj | exact H]]]].
  - intro x; left; split; [reflexivity | discriminate].
  - intros va va' r dp t W [[-> Hna] | [(r' & i & -> & ->) | (i & j & x0 & -> & Hi & [(-> & Hj & H) | (-> & Hj & H)])]] Hr Hd HW.
    + destruct va as [n y | k | r' i]; [| | exfalso; exact (Hna r' i eq_refl)]; simpl.
      * destruct (nth_error fr n); apply rt_step; apply LeMergeAbs; exact Hm.
      * apply rt_step; apply LeMergeAbs; exact Hm.
    + simpl; destruct (nth_error tl r'); apply rt_step; apply LeMergeAbs; exact Hm.
    + simpl in Hr |- *; rewrite Hi in Hr; injection Hr as ->.
      apply rt_step; apply LeMergeAbs; apply H; exact (leaf_keeps_loan_head _ _ _ W Hd).
    + simpl in Hr |- *; rewrite Hi in Hr; injection Hr as ->.
      apply rt_step; apply LeMergeAbs; apply H.
Qed.

(** * Moving an anonymous value into abstractions *)

(** The references [to_abs] makes for an entry: no loan and no symbolic below. *)
Definition abs_ref (e : val) : Prop :=
  exists t l, e = VBorrow t (SingleBorrow VPEpsilon (BMut l (VIgnored t))) \/ e = VBorrow t (SingleBorrow VPEpsilon (BShared l t)).

Lemma abs_ref_sub e : abs_ref e -> forall dq x, dp_applies dq e x -> x = e \/ exists t, x = VIgnored t.
Proof.
  intros (t & l & [-> | ->]) dq x Hd; inversion Hd; subst; try (left; reflexivity);
    match goal with H : vp_applies _ _ _ |- _ => inversion H; subst end;
    match goal with H : dp_applies _ (VIgnored _) _ |- _ => inversion H; subst; right; eexists; reflexivity end.
Qed.

Lemma abs_ref_no_loan e : abs_ref e -> forall dq l u, ~ dp_applies dq e (VShrLoan l u).
Proof. intros He dq l u Hd; destruct (abs_ref_sub _ He _ _ Hd) as [E | [? E]]; [destruct He as (? & ? & [E' | E']); subst; discriminate | discriminate]. Qed.

(** An abstraction element is one of those references or a sub-value of
    [v]; writing an expansion at a symbolic leaf of the element and at the
    same leaf of [v] keeps [to_abs]. *)
Definition elem_write (v : val) (a : list region_abs) (r i : nat) (A : region_abs) (e : val) (pref : direct_path) : Prop :=
  forall d t W, dp_applies d e (VSymbolic t) -> val_has_no_locs W -> no_bottoms W -> ty_of W = t ->
    to_abs (val_set (pref ++ d) v W) (list_set r (list_set i (val_set d e W) A) a).

Lemma to_abs_elem v a :
  to_abs v a -> forall r A i e, nth_error a r = Some A -> nth_error A i = Some e ->
  abs_ref e \/ exists pref, dp_applies pref v e /\ elem_write v a r i A e pref.
Proof.
  apply (to_abs_mut
    (fun v a _ => forall r A i e, nth_error a r = Some A -> nth_error A i = Some e ->
       abs_ref e \/ exists pref, dp_applies pref v e /\ elem_write v a r i A e pref)
    (fun b a _ => forall r A i e, nth_error a r = Some A -> nth_error A i = Some e ->
       abs_ref e \/ exists l c pref, b = BMut l c /\ dp_applies pref c e /\
         forall d t W, dp_applies d e (VSymbolic t) -> val_has_no_locs W -> no_bottoms W -> ty_of W = t ->
           entry_to_abs (BMut l (val_set (pref ++ d) c W)) (list_set r (list_set i (val_set d e W) A) a))
    (fun bc a _ => forall r A i e, nth_error a r = Some A -> nth_error A i = Some e ->
       abs_ref e \/ exists q l c pref, vp_applies q bc (BMut l c) /\ dp_applies pref c e /\
         forall d t W, dp_applies d e (VSymbolic t) -> val_has_no_locs W -> no_bottoms W -> ty_of W = t ->
           content_to_abs (content_map q (fun x => val_set (pref ++ d) x W) bc) (list_set r (list_set i (val_set d e W) A) a))).
  (* ToAbsEmpty *)
  - intros v0 _ r A i e HA; destruct r; discriminate HA.
  (* ToAbsSum *)
  - intros v0 v' t a0 Hor _ IH r A i e HA He.
    destruct (IH r A i e HA He) as [Hr | (pref & Hp & Hw)]; [left; exact Hr | right].
    destruct Hor as [-> | ->]; [exists (PiProj 0 :: pref) | exists (PiProj 1 :: pref)]; (split; [constructor; exact Hp |]);
      intros d t' W Hd Hnl Hnb Hty; unfold val_set; simpl; (apply (ToAbsSum _ _ _ _ (or_introl eq_refl) (Hw d t' W Hd Hnl Hnb Hty)) ||
      apply (ToAbsSum _ _ _ _ (or_intror eq_refl) (Hw d t' W Hd Hnl Hnb Hty))).
  (* ToAbsMutLoan *)
  - intros l t r A i e HA He; destruct r as [| r]; [| destruct r; discriminate HA]; injection HA as <-.
    destruct i as [| i]; [| destruct i; discriminate He]; injection He as <-.
    right; exists []; split; [constructor | intros d t' W Hd; inversion Hd].
  (* ToAbsSharedLoan *)
  - intros l v0 Hnl r A i e HA He; destruct r as [| r]; [| destruct r; discriminate HA]; injection HA as <-.
    destruct i as [| i]; [| destruct i; discriminate He]; injection He as <-.
    right; exists []; split; [constructor | intros d t W Hd HnW Hnb Hty; inversion Hd; subst; unfold val_set; simpl].
    apply ToAbsSharedLoan; refine (leaf_set_no_locs _ _ _ W _ eq_refl Hnl HnW); eassumption.
  (* ToAbsPair *)
  - intros vl al vr ar Htl IHl Htr IHr r A i e HA He.
    destruct (Nat.lt_ge_cases r (length al)) as [Hr | Hr].
    + rewrite nth_error_app1 in HA by exact Hr.
      destruct (IHl r A i e HA He) as [H | (pref & Hp & Hw)]; [left; exact H | right].
      exists (PiProj 0 :: pref); split; [constructor; exact Hp |].
      intros d t W Hd Hnl Hnb Hty; unfold val_set; simpl; rewrite list_set_app_l by exact Hr.
      apply ToAbsPair; [exact (Hw d t W Hd Hnl Hnb Hty) | exact Htr].
    + rewrite nth_error_app2 in HA by exact Hr.
      destruct (IHr _ A i e HA He) as [H | (pref & Hp & Hw)]; [left; exact H | right].
      exists (PiProj 1 :: pref); split; [constructor; exact Hp |].
      intros d t W Hd Hnl Hnb Hty; unfold val_set; simpl; rewrite list_set_app_ge by exact Hr.
      apply ToAbsPair; [exact Htl | exact (Hw d t W Hd Hnl Hnb Hty)].
  (* ToAbsBorrow *)
  - intros t bc a0 _ IH r A i e HA He.
    destruct (IH r A i e HA He) as [H | (q & l & c & pref & Hq & Hp & Hw)]; [left; exact H | right].
    exists (PiUnbor q :: pref); split; [exact (DPUnbor _ _ _ _ _ _ _ Hq Hp) |].
    intros d t' W Hd Hnl Hnb Hty; unfold val_set; simpl; apply ToAbsBorrow; exact (Hw d t' W Hd Hnl Hnb Hty).
  (* EntryToAbsShared *)
  - intros l t r A i e HA He; destruct r as [| r]; [| destruct r; discriminate HA]; injection HA as <-.
    destruct i as [| i]; [| destruct i; discriminate He]; injection He as <-.
    left; exists t, l; right; reflexivity.
  (* EntryToAbsMut *)
  - intros l v0 va Hnb0 Hnbot0 _ IH r A i e HA He; destruct r as [| r]; [| destruct r; discriminate HA]; injection HA as <-.
    destruct i as [| i]; [injection He as <-; left; exists (ty_of v0), l; left; reflexivity |]; simpl in He.
    destruct (concat_list_set va i e He) as (j & B & k & HB & Hk & Hc).
    destruct (IH j B k e HB Hk) as [H | (pref & Hp & Hw)]; [left; exact H | right].
    exists l, v0, pref; split; [reflexivity | split; [exact Hp |]].
    intros d t W Hd Hnl Hnb Hty; simpl (list_set _ _ _); rewrite <- Hc.
    pose proof (val_set_ty _ _ _ W (dp_applies_app _ _ _ _ _ Hp Hd) (eq_trans Hty eq_refl)) as Ety.
    rewrite <- Ety; apply EntryToAbsMut.
    + exact (leaf_set_no_borrows _ _ _ _ (dp_applies_app _ _ _ _ _ Hp Hd) Hty Hnb0 Hnl).
    + exact (leaf_set_no_bottoms _ _ _ _ (dp_applies_app _ _ _ _ _ Hp Hd) Hty Hnbot0 Hnb).
    + exact (Hw d t W Hd Hnl Hnb Hty).
  (* EntryToAbsDead *)
  - intros k r A i e HA; destruct r; discriminate HA.
  (* ContentToAbsSingle *)
  - intros q b a0 _ IH r A i e HA He.
    destruct (IH r A i e HA He) as [H | (l & c & pref & -> & Hp & Hw)]; [left; exact H | right].
    exists q, l, c, pref; split; [constructor | split; [exact Hp |]].
    intros d t W Hd Hnl Hnb Hty; unfold content_map, content_upd; rewrite vp_eqb_refl; simpl.
    apply ContentToAbsSingle; exact (Hw d t W Hd Hnl Hnb Hty).
  (* ContentToAbsDouble *)
  - intros b0 b1 a0 a1 H0 IH0 H1 IH1 r A i e HA He.
    destruct (Nat.lt_ge_cases r (length a0)) as [Hr | Hr].
    + rewrite nth_error_app1 in HA by exact Hr.
      destruct (IH0 r A i e HA He) as [H | (l & c & pref & -> & Hp & Hw)]; [left; exact H | right].
      exists VP0, l, c, pref; split; [constructor | split; [exact Hp |]].
      intros d t W Hd Hnl Hnb Hty; unfold content_map, content_upd; simpl; rewrite list_set_app_l by exact Hr.
      apply ContentToAbsDouble; [exact (Hw d t W Hd Hnl Hnb Hty) | exact H1].
    + rewrite nth_error_app2 in HA by exact Hr.
      destruct (IH1 _ A i e HA He) as [H | (l & c & pref & -> & Hp & Hw)]; [left; exact H | right].
      exists VP1, l, c, pref; split; [constructor | split; [exact Hp |]].
      intros d t W Hd Hnl Hnb Hty; unfold content_map, content_upd; simpl; rewrite list_set_app_ge by exact Hr.
      apply ContentToAbsDouble; [exact H0 | exact (Hw d t W Hd Hnl Hnb Hty)].
Qed.

Lemma expand_case_LeToAbs fr v an (ab a : list region_abs) :
  to_abs v a -> not_nested {| frames := fr; anons := v :: an; abs := ab |} ->
  expand_case {| frames := fr; anons := v :: an; abs := ab |} {| frames := fr; anons := an; abs := a ++ ab |}.
Proof.
  intros Hta Hwf.
  apply (expand_root _ _ (fun va q =>
    (exists n x, va = Inframes n x /\ q = (va, [])) \/
    (exists i, va = Anon i /\ q = (Anon (S i), [])) \/
    (exists r i, va = InAbs (length a + r) i /\ q = (InAbs r i, [])) \/
    (exists r A i e pref, va = InAbs r i /\ nth_error a r = Some A /\ nth_error A i = Some e /\ q = (Anon 0, pref) /\
       dp_applies pref v e /\ elem_write v a r i A e pref)) Hwf).
  - intros va q x [(n & y & -> & ->) | [(i & -> & ->) | [(r & i & -> & ->) | (r & A & i & e & pref & -> & HA & He & -> & Hp & _)]]] Hx.
    + exists x; split; [exact Hx | constructor].
    + exists x; split; [exact Hx | constructor].
    + exists x; split; [| constructor]; simpl in Hx |- *; unfold get_abs in *; simpl in *.
      rewrite nth_error_app2, Nat.add_comm, Nat.add_sub in Hx by lia; exact Hx.
    + simpl in Hx; unfold get_abs in Hx; simpl in Hx.
      rewrite nth_error_app1 in Hx by (apply nth_error_Some; rewrite HA; discriminate).
      rewrite HA, He in Hx; injection Hx as <-; exists v; split; [reflexivity | exact Hp].
  - intros [n y | i | r i] dp l u [x [Hx Hd]];
      [exists (Inframes n y, []); left; exists n, y; split; reflexivity | exists (Anon (S i), []); right; left; exists i; split; reflexivity |].
    destruct (Nat.lt_ge_cases r (length a)) as [Hr | Hr].
    + simpl in Hx; unfold get_abs in Hx; simpl in Hx; rewrite nth_error_app1 in Hx by exact Hr.
      destruct (nth_error a r) as [A |] eqn:HA; [| discriminate Hx].
      destruct (to_abs_elem _ _ Hta _ _ _ _ HA Hx) as [Href | (pref & Hp & Hw)]; [exfalso; exact (abs_ref_no_loan _ Href _ _ _ Hd) |].
      exists (Anon 0, pref); right; right; right; exists r, A, i, x, pref; repeat split; assumption.
    + exists (InAbs (r - length a) i, []); right; right; left; exists (r - length a), i; split; [f_equal; lia | reflexivity].
  - intro x; left; exists 0, x; split; reflexivity.
  - intros va q dp t W Hrel [x [Hx Hd]] HW; pose proof (expansion_ty _ _ HW) as Ety.
    destruct Hrel as [(n & y & -> & ->) | [(i & -> & ->) | [(r & i & -> & ->) | (r & A & i & e & pref & -> & HA & He & -> & Hp & Hw)]]];
      cbn [fst snd] in Hx, Hd; simpl.
    + assert (Hxl : state_get_va (Inframes n y) {| frames := fr; anons := v :: an; abs := ab |} = Some x) by exact Hx.
      assert (Hxr : state_get_va (Inframes n y) {| frames := fr; anons := an; abs := a ++ ab |} = Some x) by exact Hx.
      rewrite (state_write_root _ _ _ _ _ Hxl), (state_write_root _ _ _ _ _ Hxr); simpl.
      destruct (nth_error fr n); apply rt_step; apply LeToAbs; exact Hta.
    + assert (Hxl : state_get_va (Anon (S i)) {| frames := fr; anons := v :: an; abs := ab |} = Some x) by exact Hx.
      assert (Hxr : state_get_va (Anon i) {| frames := fr; anons := an; abs := a ++ ab |} = Some x) by exact Hx.
      rewrite (state_write_root _ _ _ _ _ Hxl), (state_write_root _ _ _ _ _ Hxr); simpl.
      apply rt_step; apply LeToAbs; exact Hta.
    + simpl in Hx; unfold get_abs in Hx; simpl in Hx; rewrite nth_error_app2, Nat.add_comm, Nat.add_sub in Hx by lia.
      destruct (nth_error ab r) as [A |] eqn:HA; [| discriminate Hx].
      assert (Hxl : state_get_va (InAbs r i) {| frames := fr; anons := v :: an; abs := ab |} = Some x)
        by (simpl; unfold get_abs; simpl; rewrite HA; exact Hx).
      assert (Hxr : state_get_va (InAbs (length a + r) i) {| frames := fr; anons := an; abs := a ++ ab |} = Some x)
        by (simpl; unfold get_abs; simpl; rewrite nth_error_app2, Nat.add_comm, Nat.add_sub, HA by lia; exact Hx).
      rewrite (state_write_root _ _ _ _ _ Hxl), (state_write_root _ _ _ _ _ Hxr); unfold state_set_fun; unfold get_abs; simpl.
      rewrite nth_error_app2 by lia; replace (length a + r - length a) with r by lia; rewrite HA; cbv beta iota.
      norm_abs; rewrite list_set_app_r.
      apply rt_step; apply LeToAbs; exact Hta.
    + assert (Hr : r < length a) by (apply nth_error_Some; rewrite HA; discriminate).
      simpl in Hx; unfold get_abs in Hx; simpl in Hx; rewrite nth_error_app1, HA, He in Hx by exact Hr; injection Hx as <-.
      assert (Hxl : state_get_va (Anon 0) {| frames := fr; anons := v :: an; abs := ab |} = Some v) by reflexivity.
      assert (Hxr : state_get_va (InAbs r i) {| frames := fr; anons := an; abs := a ++ ab |} = Some e)
        by (simpl; unfold get_abs; simpl; rewrite nth_error_app1, HA by exact Hr; exact He).
      rewrite (state_write_root _ _ _ _ _ Hxl), (state_write_root _ _ _ _ _ Hxr); unfold state_set_fun; unfold get_abs; simpl.
      rewrite nth_error_app1, HA by exact Hr; norm_abs; rewrite list_set_app_l by exact Hr.
      apply rt_step; apply LeToAbs.
      exact (Hw dp t W Hd (expansion_no_locs _ _ HW) (proj2 (no_bottoms_clean _) (expansion_clean _ _ HW)) Ety).
Qed.

(** * Rules that write one value

    The right state is the left one with [w] over [old] at [fp], its roots
    moved by [AR]; the left may keep a shared loan the right ended there. *)
Lemma val_set_disjoint_inv dq d x old w z :
  dp_disjoint dq d -> dp_applies dq x old -> dp_applies d (val_set dq x w) z -> dp_applies d x z.
Proof.
  intros Hdis Hdo Hz.
  rewrite <- (val_set_self _ _ _ Hdo) at 1.
  pose proof (val_map_disjoint_applies _ _ (fun _ => old) _ _ Hdis Hz) as H.
  unfold val_set in H |- *; rewrite val_map_comp in H; exact H.
Qed.

Section ExpandWrite.
Variable ol or : state.
Variable fp : full_path.
Variable old w : val.
Variable AR : val_addr -> list dp_segment -> full_path -> Prop.
Hypothesis Hwf : not_nested ol.
Hypothesis Hold : fp_applies fp ol old.
Hypothesis Hty : ty_of w = ty_of old.
Hypothesis HAR_rel : forall va pre q y, AR va pre q -> state_get_va va or = Some y ->
  exists y' x, dp_applies pre y y' /\ fp_applies q ol x /\
    (x = y' \/ exists dq, val_updates dq x w y' /\ dp_applies dq x old /\ (fst q, snd q ++ dq) = fp).
Hypothesis HAR_total : forall va dp l u, fp_applies (va, dp) or (VShrLoan l u) ->
  exists pre s q, dp = pre ++ s /\ AR va pre q.
Hypothesis HAR_frame : forall x, AR (Inframes 0 x) [] (Inframes 0 x, []).
Hypothesis Wstep : forall seg ur, dp_applies [seg] w ur -> dp_applies [seg] old ur \/ (exists k, old = VShrLoan k w).
Hypothesis Wbor : forall t bc q l u, w = VBorrow t bc -> vp_applies q bc (BShared l u) ->
  (exists bc', old = VBorrow t bc' /\ vp_applies q bc' (BShared l u)) \/ (exists k, old = VShrLoan k w).
Hypothesis Wloan : forall dq l u, dp_applies dq w (VShrLoan l u) -> dp_applies dq old (VShrLoan l u) \/ (exists k, old = VShrLoan k w).

Definition wr_rel (pil : full_path) (vl : val) (pi : full_path) (vr : val) : Prop :=
  (exists pre s q, AR (fst pi) pre q /\ snd pi = pre ++ s /\ pil = (fst q, snd q ++ s) /\
     (vl = vr \/ exists dq, val_updates dq vl w vr /\ dp_applies dq vl old /\ (fst pil, snd pil ++ dq) = fp)) \/
  (exists k s pre s' q, old = VShrLoan k w /\ vl = vr /\ pil = (fst fp, snd fp ++ PiUnloan :: s) /\
     AR (fst pi) pre q /\ snd pi = pre ++ s' /\ (fst q, snd q ++ s') = (fst fp, snd fp ++ s)).

Lemma wr_rel_eq pre s q pi vl : AR (fst pi) pre q -> snd pi = pre ++ s -> wr_rel (fst q, snd q ++ s) vl pi vl.
Proof. intros Hq Epi; left; exists pre, s, q; split; [exact Hq | split; [exact Epi | split; [reflexivity | left; reflexivity]]]. Qed.

Lemma push_app va d s seg : push_backf seg (va, d ++ s) = (va, d ++ (s ++ [seg])).
Proof. unfold push_backf, push_back; simpl; rewrite app_assoc; reflexivity. Qed.

Lemma push_snd seg pi pre s : snd pi = pre ++ s -> snd (push_backf seg pi) = pre ++ (s ++ [seg]).
Proof. destruct pi as [va d]; simpl; intros ->; unfold push_backf, push_back; simpl; rewrite app_assoc; reflexivity. Qed.

Lemma wr_skip k s pre s' q pi vl :
  old = VShrLoan k w -> AR (fst pi) pre q -> snd pi = pre ++ s' -> (fst q, snd q ++ s') = (fst fp, snd fp ++ s) ->
  wr_rel (fst fp, snd fp ++ PiUnloan :: s) vl pi vl.
Proof.
  intros Eold Hq Epi Eq; right; exists k, s, pre, s', q.
  split; [exact Eold | split; [reflexivity | split; [reflexivity | split; [exact Hq | split; [exact Epi | exact Eq]]]]].
Qed.

Lemma wr_skip_here k pil pi vl pre s q :
  old = VShrLoan k w -> AR (fst pi) pre q -> snd pi = pre ++ s -> pil = (fst q, snd q ++ s) -> (fst pil, snd pil ++ []) = fp ->
  wr_rel (push_backf PiUnloan pil) vl pi vl.
Proof.
  intros Eold Hq Epi -> Efp; simpl in Efp; rewrite app_nil_r in Efp.
  replace (push_backf PiUnloan (fst q, snd q ++ s)) with (fst fp, snd fp ++ [PiUnloan]) by (rewrite <- Efp; reflexivity).
  apply (wr_skip k [] pre s q pi vl Eold Hq Epi); rewrite app_nil_r, <- surjective_pairing; exact Efp.
Qed.

Lemma expand_write :
  (forall pil vl pi t, sym_pair_free ol -> fp_applies pil ol vl -> fp_applies pi or (VSymbolic t) ->
     wr_rel pil vl pi (VSymbolic t) -> exp_at ol or pil pi vl t) ->
  expand_case ol or.
Proof.
  intros Hsym Hsf; refine (expand_sim ol or wr_rel eq Hwf _ _ _ _ (fun pil vl pi t => Hsym pil vl pi t Hsf) Hsf).
  (* Hstep *)
  - intros pil vl pi vr seg ur Hl Hr Hrel Hd.
    destruct Hrel as [(pre & s & q & Hq & Epi & -> & [-> | (dq & Hvu & Hdo & Efp)])
                     | (k & s & pre & s' & q & Eold & -> & -> & Hq & Epi & Eq)].
    + left; exists ur; split; [exact Hd |].
      rewrite push_app; exact (wr_rel_eq pre _ q (push_backf seg pi) _ Hq (push_snd _ _ _ _ Epi)).
    + destruct dq as [| s0 dq].
      * inversion Hvu; subst; inversion Hdo; subst.
        destruct (Wstep _ _ Hd) as [Hul | [k Eold]].
        -- left; exists ur; split; [exact Hul |].
           rewrite push_app; exact (wr_rel_eq pre _ q (push_backf seg pi) _ Hq (push_snd _ _ _ _ Epi)).
        -- right; exists k, w; split; [exact Eold | exact (wr_skip_here k _ pi w pre s q Eold Hq Epi eq_refl Efp)].
      * destruct (val_updates_child _ _ _ _ _ _ _ Hvu Hd) as [ul [Hul [[-> Hvu'] | [_ ->]]]].
        -- left; exists ul; split; [exact Hul |].
           left; exists pre, (s ++ [s0]), q; split; [exact Hq | split; [exact (push_snd _ _ _ _ Epi) | split; [rewrite push_app; reflexivity |]]].
           right; exists dq; split; [exact Hvu' | split; [exact (dp_applies_cons_step _ _ _ _ _ Hdo Hul) |]].
           unfold push_backf, push_back; simpl in Efp |- *; rewrite <- !app_assoc in *; exact Efp.
        -- left; exists ur; split; [exact Hul |].
           rewrite push_app; exact (wr_rel_eq pre _ q (push_backf seg pi) _ Hq (push_snd _ _ _ _ Epi)).
    + left; exists ur; split; [exact Hd |].
      rewrite push_app; simpl.
      apply (wr_skip k (s ++ [seg]) pre (s' ++ [seg]) q (push_backf seg pi) _ Eold Hq (push_snd _ _ _ _ Epi)).
      injection Eq as E1 E2; rewrite E1, app_assoc, E2, <- app_assoc; reflexivity.
  (* Hbor *)
  - intros pil vl pi t bc q0 l u Hl Hr Hrel He.
    destruct Hrel as [(pre & s & q & Hq & Epi & -> & [-> | (dq & Hvu & Hdo & Efp)])
                     | (k & s & pre & s' & q & Eold & -> & -> & Hq & Epi & Eq)].
    + left; exists t, bc, l, u; split; [reflexivity | split; [exact He | reflexivity]].
    + destruct dq as [| s0 dq].
      * inversion Hvu; subst; inversion Hdo; subst.
        match goal with E : w = VBorrow _ _ |- _ => destruct (Wbor _ _ _ _ _ E He) as [[bc' [Eold He']] | [k Eold]] end.
        -- left; exists t, bc', l, u; split; [exact Eold | split; [exact He' | reflexivity]].
        -- right; exists k, w; split; [exact Eold |].
           match goal with E : w = VBorrow _ _ |- _ => rewrite <- E end.
           exact (wr_skip_here k _ pi w pre s q Eold Hq Epi eq_refl Efp).
      * inversion Hvu; subst.
        match goal with Hb : borrow_updates ?q' _ _ _ |- _ =>
          destruct (viewpoint_eq_dec q0 q') as [-> | Hne];
          [pose proof (vp_applies_det _ _ _ _ He (borrow_updates_new _ _ _ _ Hb)) as E; discriminate E |];
          left; eexists _, _, l, u; split; [reflexivity | split; [exact (borrow_updates_back _ _ _ _ _ _ Hb Hne He) | reflexivity]] end.
    + left; exists t, bc, l, u; split; [reflexivity | split; [exact He | reflexivity]].
  (* Hloan *)
  - intros [va d] l v Hfp l' <-.
    destruct (HAR_total _ _ _ _ Hfp) as (pre & d' & q & -> & Hq).
    destruct Hfp as [y [Hy Hd0]]; simpl in Hy, Hd0.
    destruct (HAR_rel _ _ _ _ Hq Hy) as (y' & x & Hy' & Hx & Hxy).
    destruct (dp_applies_split _ _ _ _ Hd0) as (z & Hz & Hd); rewrite (dp_applies_det _ _ _ _ Hz Hy') in Hd; clear z Hz Hd0.
    destruct Hxy as [<- | (dq & Hvu & Hdo & Efp)].
    + exists (fst q, snd q ++ d'), v; split; [exact (fp_applies_app _ _ _ _ _ Hx Hd) | exact (wr_rel_eq pre d' q (va, pre ++ d') _ Hq eq_refl)].
    + apply val_updates_set in Hvu as [_ ->].
      destruct (dp_cases dq d') as [[s' ->] | [(seg & s' & ->) | Hdis]].
      * pose proof (val_map_below _ _ _ _ _ _ Hdo Hd) as Hw'.
        destruct (Wloan _ _ _ Hw') as [Hold' | [k Eold]].
        -- exists (fst q, snd q ++ (dq ++ s')), v; split.
           ++ rewrite app_assoc; exact (fp_applies_app _ _ _ _ _ (fp_applies_app _ _ _ _ _ Hx Hdo) Hold').
           ++ exact (wr_rel_eq pre _ q (va, pre ++ (dq ++ s')) _ Hq eq_refl).
        -- exists (fst fp, snd fp ++ PiUnloan :: s'), v; split.
           ++ apply (fp_applies_app _ _ _ _ _ Hold); rewrite Eold; constructor; exact Hw'.
           ++ apply (wr_skip k s' pre (dq ++ s') q (va, pre ++ (dq ++ s'))); [exact Eold | exact Hq | reflexivity |].
              rewrite <- Efp; simpl; rewrite app_assoc; reflexivity.
      * destruct (dp_applies_split _ _ _ _ Hdo) as (x0 & Hx0 & Hs).
        unfold val_set in Hd; rewrite val_map_app in Hd.
        pose proof (dp_applies_det _ _ _ _ Hd (val_map_applies _ _ _ _ Hx0)) as Ey.
        inversion Hs; subst; simpl in Ey; try discriminate Ey.
        injection Ey as <- ->.
        eexists (fst q, snd q ++ d'), v0; split; [exact (fp_applies_app _ _ _ _ _ Hx Hx0) |].
        left; exists pre, d', q; split; [exact Hq | split; [reflexivity | split; [reflexivity |]]].
        right; exists (PiUnloan :: s'); split; [| split; [exact Hs | simpl; rewrite <- app_assoc; exact Efp]].
        apply val_updates_set; split; [exists old; split; [exact Hs | exact Hty] | reflexivity].
      * exists (fst q, snd q ++ d'), v; split; [exact (fp_applies_app _ _ _ _ _ Hx (val_set_disjoint_inv _ _ _ _ _ _ Hdis Hdo Hd)) |].
        exact (wr_rel_eq pre d' q (va, pre ++ d') _ Hq eq_refl).
  (* Hframes *)
  - intros x b Hg; rewrite state_get_va_root in Hg.
    destruct (HAR_rel _ _ _ _ (HAR_frame x) Hg) as (y' & xl & Hy' & [bl [Hbl Hd]] & Hrel); inversion Hy'; subst; inversion Hd; subst.
    eexists; split; [rewrite state_get_va_root; exact Hbl |].
    left; exists [], [], (Inframes 0 x, []); split; [apply HAR_frame | split; [reflexivity | split; [reflexivity | exact Hrel]]].
Qed.

End ExpandWrite.

Definition at_root (A : val_addr -> full_path -> Prop) (va : val_addr) (pre : list dp_segment) (q : full_path) : Prop :=
  pre = [] /\ A va q.

Lemma at_root_rel ol or fp old w (A : val_addr -> full_path -> Prop) :
  (forall va q y, A va q -> state_get_va va or = Some y ->
     exists x, fp_applies q ol x /\ (x = y \/ exists dq, val_updates dq x w y /\ dp_applies dq x old /\ (fst q, snd q ++ dq) = fp)) ->
  forall va pre q y, at_root A va pre q -> state_get_va va or = Some y ->
    exists y' x, dp_applies pre y y' /\ fp_applies q ol x /\
      (x = y' \/ exists dq, val_updates dq x w y' /\ dp_applies dq x old /\ (fst q, snd q ++ dq) = fp).
Proof. intros H va pre q y [-> Hq] Hy; destruct (H _ _ _ Hq Hy) as (x & Hx & Hr); exists y, x; split; [constructor | split; assumption]. Qed.

Lemma at_root_total or (A : val_addr -> full_path -> Prop) :
  (forall va dp l u, fp_applies (va, dp) or (VShrLoan l u) -> exists q, A va q) ->
  forall va dp l u, fp_applies (va, dp) or (VShrLoan l u) -> exists pre s q, dp = pre ++ s /\ at_root A va pre q.
Proof. intros H va dp l u Hf; destruct (H _ _ _ _ Hf) as [q Hq]; exists [], dp, q; split; [reflexivity | split; [reflexivity | exact Hq]]. Qed.

Lemma wr_rel_root fp old w A pil vl pi vr :
  wr_rel fp old w (at_root A) pil vl pi vr ->
  (exists q, A (fst pi) q /\ pil = (fst q, snd q ++ snd pi) /\
     (vl = vr \/ exists dq, val_updates dq vl w vr /\ dp_applies dq vl old /\ (fst pil, snd pil ++ dq) = fp)) \/
  (exists k s q, old = VShrLoan k w /\ vl = vr /\ pil = (fst fp, snd fp ++ PiUnloan :: s) /\
     A (fst pi) q /\ (fst q, snd q ++ snd pi) = (fst fp, snd fp ++ s)).
Proof.
  intros [(pre & s & q & [-> Hq] & Epi & -> & R) | (k & s & pre & s' & q & Eold & -> & -> & [-> Hq] & Epi & Eq)];
    simpl in Epi.
  - subst s; left; exists q; split; [exact Hq | split; [reflexivity | exact R]].
  - subst s'; right; exists k, s, q; split; [exact Eold | split; [reflexivity | split; [reflexivity | split; [exact Hq | exact Eq]]]].
Qed.

(** * Symbolising a value leaf by leaf *)

Lemma symbolize_leaf fp o w :
  fp_applies fp o w -> val_has_no_locs w -> clean w -> nob ig w -> (forall ta tb, ty_of w <> TPair ta tb) ->
  le1 o (state_write fp o (sym_of (ty_of w))).
Proof.
  intros Hf Hnl Hcl Hig Hp; rewrite (sym_of_not_pair _ Hp).
  apply (LeToSymbolic fp w); try assumption.
  - apply state_updates_write; split; [exists w; split; [exact Hf | reflexivity] | reflexivity].
  - apply no_bottoms_clean; exact Hcl.
  - apply no_ignored_nob; exact Hig.
Qed.

Lemma symbolize_tree w : forall fp o,
  fp_applies fp o w -> val_has_no_locs w -> clean w -> nob ig w -> nob sym_pair w ->
  le_sharp o (state_write fp o (sym_of (ty_of w))).
Proof.
  induction w as [| a IHa b IHb | | | t | l t | l a | t bc | t | t]; intros [va d] o Hf Hnl Hcl Hig Hsp.
  - apply rt_step, symbolize_leaf; try assumption; discriminate.
  - simpl.
    assert (Ha : fp_applies (va, d ++ [PiProj 0]) o a)
      by exact (fp_applies_app (va, d) _ _ _ _ Hf (DPPair0 _ _ _ _ (DPNil _))).
    set (o1 := state_write (va, d ++ [PiProj 0]) o (sym_of (ty_of a))).
    assert (E1 : o1 = state_write (va, d) o (VPair (sym_of (ty_of a)) b))
      by (unfold o1; rewrite (state_write_nest _ _ _ _ _ _ Hf); reflexivity).
    assert (H1 : fp_applies (va, d) o1 (VPair (sym_of (ty_of a)) b))
      by (rewrite E1; exact (state_map_applies _ _ _ (fun _ => VPair (sym_of (ty_of a)) b) Hf)).
    assert (Hb : fp_applies (va, d ++ [PiProj 1]) o1 b)
      by exact (fp_applies_app (va, d) _ _ _ _ H1 (DPPair1 _ _ _ _ (DPNil _))).
    apply rt_trans with (y := o1).
    { apply (IHa (va, d ++ [PiProj 0]) o Ha).
      - exact (no_locs_sub _ _ _ (DPPair0 _ _ _ _ (DPNil _)) Hnl).
      - exact (clean_sub _ _ _ (DPPair0 _ _ _ _ (DPNil _)) Hcl).
      - exact (nob_sub _ _ _ _ (DPPair0 _ _ _ _ (DPNil _)) Hig).
      - exact (nob_sub _ _ _ _ (DPPair0 _ _ _ _ (DPNil _)) Hsp). }
    apply rt_trans with (y := state_write (va, d ++ [PiProj 1]) o1 (sym_of (ty_of b))).
    { apply (IHb (va, d ++ [PiProj 1]) o1 Hb).
      - exact (no_locs_sub _ _ _ (DPPair1 _ _ _ _ (DPNil _)) Hnl).
      - exact (clean_sub _ _ _ (DPPair1 _ _ _ _ (DPNil _)) Hcl).
      - exact (nob_sub _ _ _ _ (DPPair1 _ _ _ _ (DPNil _)) Hig).
      - exact (nob_sub _ _ _ _ (DPPair1 _ _ _ _ (DPNil _)) Hsp). }
    rewrite (state_write_nest _ _ _ _ _ _ H1); simpl; rewrite E1, state_write_write; apply rt_refl.
  - apply rt_step, symbolize_leaf; try assumption; discriminate.
  - apply rt_step, symbolize_leaf; try assumption; discriminate.
  - exfalso; exact (Hcl _ _ (DPNil _) (or_introl (ex_intro _ t eq_refl))).
  - exfalso; exact (Hnl l (vcl_here _ _ (IsMutLoan _ _))).
  - exfalso; exact (Hnl l (vcl_here _ _ (IsShrLoan _ _))).
  - exfalso; destruct (borrow_loc_or_dead t bc) as [[l Hl] | Hdead].
    + exact (Hnl l Hl).
    + exact (Hcl _ _ (DPNil _) (or_intror (ex_intro _ t (ex_intro _ bc (conj eq_refl Hdead))))).
  - apply rt_step, symbolize_leaf; try assumption.
    intros ta tb E; simpl in E; subst t; exact (Hsp _ _ (DPNil _) (ex_intro _ ta (ex_intro _ tb eq_refl))).
  - exfalso; exact (Hig _ _ (DPNil _) (ex_intro _ t eq_refl)).
Qed.

(** Writing the expansion over a concrete value of its shape symbolises the
    child in place. *)
Lemma expand_concrete o fp t u W :
  expansion t W -> same_head u W -> val_has_no_locs u -> no_bottoms u -> no_ignored u -> no_sym_pair u ->
  fp_applies fp o u -> le_sharp o (state_write fp o W).
Proof.
  intros HW [Hty Hh] Hnl Hnb Hni Hsp Hfp; destruct fp as [va d].
  pose proof (proj1 (no_bottoms_clean _) Hnb) as Hcl; pose proof (proj1 (no_ignored_nob _) Hni) as Hig; pose proof (proj1 (no_sym_pair_nob _) Hsp) as Hsp'.
  destruct HW as [t0 t1 | t0 t1].
  - destruct u as [| | a t1' | | | | | | |]; simpl in Hh; try contradiction.
    simpl in Hty; rewrite ty_of_sym_of in Hty; injection Hty as Ea ->.
    assert (Hd : dp_applies [PiProj 0] (VLeft a t1) a) by (constructor; constructor).
    pose proof (symbolize_tree a (va, d ++ [PiProj 0]) o (fp_applies_app _ _ _ _ _ Hfp Hd) (no_locs_sub _ _ _ Hd Hnl)
                  (clean_sub _ _ _ Hd Hcl) (nob_sub _ _ _ _ Hd Hig) (nob_sub _ _ _ _ Hd Hsp')) as H.
    rewrite (state_write_nest _ _ _ _ _ _ Hfp), Ea in H; exact H.
  - destruct u as [| | | t0' a | | | | | |]; simpl in Hh; try contradiction.
    simpl in Hty; rewrite ty_of_sym_of in Hty; injection Hty as -> Ea.
    assert (Hd : dp_applies [PiProj 1] (VRight t0 a) a) by (constructor; constructor).
    pose proof (symbolize_tree a (va, d ++ [PiProj 1]) o (fp_applies_app _ _ _ _ _ Hfp Hd) (no_locs_sub _ _ _ Hd Hnl)
                  (clean_sub _ _ _ Hd Hcl) (nob_sub _ _ _ _ Hd Hig) (nob_sub _ _ _ _ Hd Hsp')) as H.
    rewrite (state_write_nest _ _ _ _ _ _ Hfp), Ea in H; exact H.
Qed.

Lemma shape_ok_sum u t0 t1 : ty_of u = TSum t0 t1 -> val_has_no_locs u -> no_bottoms u -> no_ignored u -> shape_ok u.
Proof.
  destruct u as [| | | | t | l t | l v | | t | t]; simpl; intros E Hnl Hnb Hni; try discriminate E; try exact I.
  - exfalso; apply Hnb; left; exists [], t; constructor.
  - exfalso; exact (Hnl l (VCL _ _ _ _ (DPNil _) (IsMutLoan _ _))).
  - exfalso; exact (Hnl l (VCL _ _ _ _ (DPNil _) (IsShrLoan _ _))).
  - subst t; exact I.
Qed.

Lemma val_updates_leaf s dq vl w t : ~ val_updates (s :: dq) vl w (VSymbolic t).
Proof. intro Hvu; destruct (val_updates_head _ _ _ _ _ Hvu) as [_ Hh]; destruct vl; simpl in Hh; try contradiction; inversion Hvu. Qed.

(** * Symbolising a value *)

Lemma expand_case_LeToSymbolic fp v ov os :
  not_nested ov ->
  fp_applies fp ov v -> state_updates fp ov (VSymbolic (ty_of v)) os ->
  val_has_no_locs v -> no_bottoms v -> no_ignored v -> (forall ta tb, ty_of v <> TPair ta tb) ->
  expand_case ov os.
Proof.
  intros Hwf Hfp Hup Hnl Hnb Hni Hnp; apply state_updates_write in Hup as [_ ->]; destruct fp as [va d].
  apply (expand_write ov _ (va, d) v (VSymbolic (ty_of v)) (at_root (fun va' q => q = (va', []))) Hwf Hfp eq_refl).
  - apply at_root_rel; intros va' q y -> Hy; unfold state_write in Hy; destruct (val_addr_eq_dec va' va) as [-> | Hne].
    + destruct Hfp as [r [Hr Hd]]; simpl in Hr, Hd; rewrite (state_map_get_same _ _ _ _ _ Hr) in Hy; injection Hy as <-.
      exists r; split; [exists r; split; [exact Hr | constructor] | right; exists d; split; [| split; [exact Hd | reflexivity]]].
      apply val_updates_set; split; [exists v; split; [exact Hd | reflexivity] | reflexivity].
    + rewrite (state_map_get_other (va, d) _ _ _ Hne) in Hy; exists y; split; [exists y; split; [exact Hy | constructor] | left; reflexivity].
  - apply at_root_total; intros; eexists; reflexivity.
  - intro; split; reflexivity.
  - intros seg ur Hd; inversion Hd.
  - intros ? ? ? ? ? E; discriminate E.
  - intros dq l u Hd; inversion Hd.
  - intros pil vl pi t Hsf Hl Hr Hrel.
    apply wr_rel_root in Hrel; destruct Hrel as [(q & -> & -> & [-> | (dq & Hvu & Hdo & Efp)]) | (k & s & q & Eold & _)].
    3: exfalso; exact (Hnl k (VCL _ _ _ _ (DPNil _) (eq_ind_r (fun x => is_borrow_loan k x) (IsShrLoan _ _) Eold))).
    + simpl in Hl |- *; rewrite <- surjective_pairing in Hl |- *.
      left; split; [reflexivity | intros W HW].
      destruct (leaf_cases _ _ _ _ _ Hl Hfp) as [[s' E] | Hdis].
      * destruct s' as [| seg s'].
        -- rewrite app_nil_r, <- surjective_pairing in E; subst pi; simpl in Hl.
           rewrite state_write_write; apply rt_refl.
        -- exfalso; subst pi; simpl in Hr.
           pose proof (fp_applies_below _ _ _ _ _ _ (state_map_applies _ _ _ (fun _ => VSymbolic (ty_of v)) Hfp) Hr) as Hb; inversion Hb.
      * rewrite (state_write_comm _ _ _ _ _ (fp_disjoint_sym _ _ Hdis)).
        apply rt_step; apply (LeToSymbolic (va, d) v); [exact (state_map_disjoint_applies _ _ _ _ _ (fp_disjoint_sym _ _ Hdis) Hfp) | | exact Hnl | exact Hnb | exact Hni | exact Hnp].
        apply state_updates_write; split; [exists v; split; [exact (state_map_disjoint_applies _ _ _ _ _ (fp_disjoint_sym _ _ Hdis) Hfp) | reflexivity] | reflexivity].
    + destruct dq as [| s dq]; [| exfalso; exact (val_updates_leaf _ _ _ _ _ Hvu)].
      inversion Hvu; subst; inversion Hdo; subst; simpl in Efp; rewrite app_nil_r, <- surjective_pairing in Efp; subst pi.
      destruct v as [| | | | | | | | tv |] eqn:Ev.
      9:{ left; split; [reflexivity | intros W HW; rewrite state_write_write; apply rt_refl]. }
      9: exfalso; apply Hni; eexists; eexists; constructor.
      all: right; right; split; [reflexivity | split; [discriminate | split; [intros ? E; discriminate E |]]].
      all: intros W HW; split; [destruct (expansion_sum _ _ HW) as (t0 & t1 & E); exact (shape_ok_sum _ _ _ E Hnl Hnb Hni) | intro Hsh].
      all: rewrite state_write_write.
      all: refine (expand_concrete _ _ _ _ _ HW Hsh Hnl Hnb Hni _ Hfp).
      all: apply no_sym_pair_nob; apply (fp_applies_nob sym_pair _ _ _ Hfp); apply sym_pair_free_snob; exact Hsf.
Qed.

(** The roots of a written state, related to the roots of the state before. *)
Lemma write_root_rel o fp old w va y :
  fp_applies fp o old -> ty_of w = ty_of old -> state_get_va va (state_write fp o w) = Some y ->
  exists x, fp_applies (va, []) o x /\ (x = y \/ exists dq, val_updates dq x w y /\ dp_applies dq x old /\ (va, [] ++ dq) = fp).
Proof.
  intros Hfp Hty Hy; destruct fp as [va0 d]; unfold state_write in Hy; destruct (val_addr_eq_dec va va0) as [-> | Hne].
  - destruct Hfp as [r [Hr Hd]]; simpl in Hr, Hd; rewrite (state_map_get_same _ _ _ _ _ Hr) in Hy; injection Hy as <-.
    exists r; split; [exists r; split; [exact Hr | constructor] | right; exists d; split; [| split; [exact Hd | reflexivity]]].
    apply val_updates_set; split; [exists old; split; [exact Hd | exact Hty] | reflexivity].
  - rewrite (state_map_get_other (va0, d) _ _ _ Hne) in Hy; exists y; split; [exists y; split; [exact Hy | constructor] | left; reflexivity].
Qed.

(** The roots of a state with a value pushed in front of its anonymous values. *)
Definition anon_shift (va : val_addr) : val_addr := match va with Anon i => Anon (S i) | _ => va end.

Lemma anon_shift_total va : va <> Anon 0 -> exists va', va = anon_shift va'.
Proof. destruct va as [n x | [| i] | r i]; intro H; [exists (Inframes n x) | exfalso; exact (H eq_refl) | exists (Anon i) | exists (InAbs r i)]; reflexivity. Qed.

Lemma get_va_shift va x o : state_get_va (anon_shift va) (push_anon x o) = state_get_va va o.
Proof. destruct o, va; reflexivity. Qed.

Lemma write_shift va d x o W : state_write (anon_shift va, d) (push_anon x o) W = push_anon x (state_write (va, d) o W).
Proof.
  unfold state_write, state_map; simpl; rewrite get_va_shift; destruct (state_get_va va o); [| reflexivity].
  destruct o as [fr an ab]; destruct va as [n y | i | r i]; simpl; [destruct (nth_error fr n) | | destruct (nth_error ab r)]; reflexivity.
Qed.

Lemma fp_applies_shift va d x o u : fp_applies (anon_shift va, d) (push_anon x o) u <-> fp_applies (va, d) o u.
Proof. unfold fp_applies; simpl; rewrite get_va_shift; reflexivity. Qed.

Lemma write_anon0 s x o W : state_write (Anon 0, s) (push_anon x o) W = push_anon (val_set s x W) o.
Proof. destruct o; reflexivity. Qed.

Lemma fp_applies_anon0 s x o u : fp_applies (Anon 0, s) (push_anon x o) u <-> dp_applies s x u.
Proof. split; [intros [b [Hb Hd]]; simpl in Hb; injection Hb as <-; exact Hd | intro Hd; exists x; split; [reflexivity | exact Hd]]. Qed.

(** * Ending a shared loan in place *)

Lemma expand_case_end_loan_in_place o fp l v :
  not_nested o ->
  fp_inside_region_abs fp \/ fp_inside_shared_loan fp ->
  fp_applies fp o (VShrLoan l v) -> ~ fp_inside_region_abs fp ->
  ~ state_contains_loc l (state_write fp o v) ->
  expand_case o (state_write fp o v).
Proof.
  intros Hwf Hin Hfp Hnabs Hnc.
  assert (Hns : forall l2 w, v <> VShrLoan l2 w) by (intros l2 w ->; exact (Hwf _ _ _ _ Hfp)).
  destruct fp as [va d].
  apply (expand_write o _ (va, d) (VShrLoan l v) v (at_root (fun va q => q = (va, []))) Hwf Hfp eq_refl).
  - apply at_root_rel; intros va' q y -> Hy; destruct (write_root_rel _ _ _ v _ _ Hfp eq_refl Hy) as (x & Hx & Hr); exists x; split; [exact Hx | exact Hr].
  - apply at_root_total; intros; eexists; reflexivity.
  - intro; split; reflexivity.
  - intros; right; exists l; reflexivity.
  - intros; right; exists l; reflexivity.
  - intros; right; exists l; reflexivity.
  - intros pil vl pi t _ Hl Hr Hrel.
    assert (Hgb : forall o1 o2 v', fp_applies (va, d) o1 (VShrLoan l v') -> o2 = state_write (va, d) o1 v' -> ~ state_contains_loc l o2 ->
                    le_sharp o1 o2).
    { intros o1 o2 v' H1 -> H2; apply rt_step; apply (LeEndSharedLoan _ _ (va, d) l v' Hin); [| exact H2].
      apply GiveBackInPlace; [exact Hnabs | exact H1 |]; apply state_updates_write; split; [exists (VShrLoan l v'); split; [exact H1 | reflexivity] | reflexivity]. }
    apply wr_rel_root in Hrel; destruct Hrel as [(q & -> & -> & [-> | (dq & Hvu & Hdo & Efp)]) | (k & s & q & Eold & -> & -> & -> & Eq)].
    + simpl in Hl |- *; rewrite <- surjective_pairing in Hl |- *.
      left; split; [reflexivity | intros W HW].
      destruct (leaf_cases _ _ _ _ _ Hl Hfp) as [[s' E] | Hdis].
      * exfalso; subst pi; destruct s' as [| seg s'].
        -- rewrite app_nil_r, <- surjective_pairing in Hl; discriminate (fp_applies_det _ _ _ _ Hl Hfp).
        -- pose proof (fp_applies_below _ _ _ _ _ _ Hfp Hl) as Hb; inversion Hb; subst.
           pose proof (fp_applies_below _ _ _ _ _ _ (state_map_applies _ _ _ (fun _ => v) Hfp) Hr) as Hb'.
           inversion Hb'; subst; exact (Hns _ _ eq_refl).
      * assert (Hnc' : ~ state_contains_loc l (state_write pi (state_write (va, d) o v) W))
          by (intro C; exact (Hnc (leaf_write_locs _ _ _ _ _ Hr (expansion_ty _ _ HW) (expansion_no_locs _ _ HW) C))).
        rewrite (state_write_comm _ _ _ _ _ (fp_disjoint_sym _ _ Hdis)) in Hnc' |- *.
        exact (Hgb _ _ v (state_map_disjoint_applies _ _ _ _ _ (fp_disjoint_sym _ _ Hdis) Hfp) eq_refl Hnc').
    + destruct dq as [| s dq]; [| exfalso; exact (val_updates_leaf _ _ _ _ _ Hvu)].
      inversion Hvu; subst; inversion Hdo; subst; simpl in Efp; rewrite app_nil_r, <- surjective_pairing in Efp; subst pi.
      right; left; exists l; split; [reflexivity | intros W HW].
      unfold push_backf, push_back; simpl.
      rewrite (state_write_nest _ _ _ _ _ _ Hfp), state_write_write; unfold val_set; simpl.
      refine (Hgb _ _ W (state_map_applies _ _ _ (fun _ => VShrLoan l W) Hfp) _ _ ); [symmetry; apply state_write_write |].
      intro C; rewrite <- (state_write_write (va, d) o (VSymbolic t) W) in C.
      exact (Hnc (leaf_write_locs _ _ _ _ _ Hr (expansion_ty _ _ HW) (expansion_no_locs _ _ HW) C)).
    + injection Eold as <-; simpl in Eq; rewrite <- surjective_pairing in Eq; subst pi.
      left; split; [reflexivity | intros W HW]; simpl in *.
      pose proof (fp_applies_below _ _ _ _ _ _ Hfp Hl) as Hb; inversion Hb; subst.
      assert (Hv : fp_applies (va, d) (state_write (va, d) o v) v) by exact (state_map_applies _ _ _ (fun _ => v) Hfp).
      rewrite (state_write_nest _ _ _ _ _ _ Hfp), (state_write_nest _ _ _ _ _ _ Hv), state_write_write.
      change (val_set (PiUnloan :: s) (VShrLoan l v) W) with (VShrLoan l (val_set s v W)).
      refine (Hgb _ _ (val_set s v W) (state_map_applies _ _ _ (fun _ => VShrLoan l (val_set s v W)) Hfp) _ _); [symmetry; apply state_write_write |].
      intro C; apply Hnc; apply (leaf_write_locs _ (va, d ++ s) _ _ _ Hr (expansion_ty _ _ HW) (expansion_no_locs _ _ HW)).
      rewrite (state_write_nest _ _ _ _ _ _ Hv), state_write_write; exact C.
Qed.

(** * Moving a value out of its place *)

Lemma expand_case_LeMoveValue fp ov v :
  not_nested ov ->
  fp_applies fp ov v -> ~ has_outer_loan v ->
  ~ (fp_inside_region_abs fp \/ fp_inside_borrowed_val fp) -> (forall ta tb, ty_of v <> TPair ta tb) ->
  expand_case ov (push_anon v (state_write fp ov (VBot (ty_of v)))).
Proof.
  intros Hwf Hfp Hol Hin Hnp.
  set (ob := state_write fp ov (VBot (ty_of v))).
  assert (Hob : forall o', fp_applies fp o' v -> state_updates fp o' (VBot (ty_of v)) (state_write fp o' (VBot (ty_of v))))
    by (intros o' H; apply state_updates_write; split; [exists v; split; [exact H | reflexivity] | reflexivity]).
  apply (expand_write ov _ fp v (VBot (ty_of v))
           (at_root (fun va q => (va = Anon 0 /\ q = fp) \/ (exists va', va = anon_shift va' /\ q = (va', [])))) Hwf Hfp eq_refl).
  - apply at_root_rel; intros va q y [[-> ->] | (va' & -> & ->)] Hy.
    + simpl in Hy; injection Hy as <-; exists v; split; [exact Hfp | left; reflexivity].
    + rewrite get_va_shift in Hy; destruct (write_root_rel _ _ _ (VBot (ty_of v)) _ _ Hfp eq_refl Hy) as (x & Hx & Hr); exists x; split; [exact Hx | exact Hr].
  - apply at_root_total; intros va dp l u _; destruct (val_addr_eq_dec va (Anon 0)) as [-> | Hne]; [exists fp; left; split; reflexivity |].
    destruct (anon_shift_total _ Hne) as [va' ->]; exists (va', []); right; exists va'; split; reflexivity.
  - intro x; split; [reflexivity | right; exists (Inframes 0 x); split; reflexivity].
  - intros seg ur Hd; inversion Hd.
  - intros ? ? ? ? ? E; discriminate E.
  - intros dq l u Hd; inversion Hd.
  - intros pil vl pi t _ Hl Hr Hrel.
    apply wr_rel_root in Hrel; destruct Hrel as [(q & [[Epi ->] | (va' & Epi & ->)] & -> & [-> | (dq & Hvu & Hdo & Efp)]) | (k & s & q & Eold & _)].
    5: exfalso; apply Hol; rewrite Eold; reflexivity.
    + (* inside the moved value *)
      destruct pi as [va s]; simpl in Epi; subst va; simpl in Hr; apply fp_applies_anon0 in Hr.
      left; split; [reflexivity | intros W HW].
      destruct fp as [va d]; simpl in Hl |- *.
      rewrite write_anon0, (state_write_nest _ _ _ _ _ _ Hfp).
      pose proof (val_set_ty _ _ _ W Hr (eq_trans (expansion_ty _ _ HW) eq_refl)) as Ety.
      apply rt_step; unfold ob; rewrite <- (state_write_write (va, d) ov (val_set s v W) (VBot (ty_of v))), <- Ety.
      pose proof (state_map_applies _ _ _ (fun _ => val_set s v W) Hfp) as Hv'.
      apply (LeMoveValue (va, d) _ _ (val_set s v W) Hv'); [| | exact Hin | rewrite Ety; exact Hnp].
      * apply state_updates_write; split; [exists (val_set s v W); split; [exact Hv' | reflexivity] | reflexivity].
      * exact (leaf_set_no_outer_loan _ _ _ _ Hr Hol (no_locs_no_outer _ (expansion_no_locs _ _ HW))).
    + exfalso; destruct dq as [| s dq]; [inversion Hvu; subst; discriminate | exact (val_updates_leaf _ _ _ _ _ Hvu)].
    + (* elsewhere *)
      destruct pi as [va s]; simpl in Epi; subst va; simpl in Hl, Hr |- *; apply fp_applies_shift in Hr.
      left; split; [reflexivity | intros W HW].
      destruct (leaf_cases _ _ _ _ _ Hl Hfp) as [[s' E] | Hdis].
      * exfalso; destruct fp as [va d]; simpl in E; injection E as <- ->; destruct s' as [| seg s'].
        -- rewrite app_nil_r in Hr; unfold ob in Hr; discriminate (fp_applies_det _ _ _ _ Hr (state_map_applies _ _ _ (fun _ => VBot (ty_of v)) Hfp)).
        -- pose proof (fp_applies_below _ _ _ _ _ _ (state_map_applies _ _ _ (fun _ => VBot (ty_of v)) Hfp) Hr) as Hb; inversion Hb.
      * rewrite write_shift; unfold ob; rewrite (state_write_comm _ _ _ _ _ (fp_disjoint_sym _ _ Hdis)).
        apply rt_step; apply (LeMoveValue fp _ _ v); [exact (state_map_disjoint_applies _ _ _ _ _ (fp_disjoint_sym _ _ Hdis) Hfp) | | exact Hol | exact Hin | exact Hnp].
        apply Hob; exact (state_map_disjoint_applies _ _ _ _ _ (fp_disjoint_sym _ _ Hdis) Hfp).
    + exfalso; destruct dq as [| s dq]; [inversion Hvu; subst; discriminate | exact (val_updates_leaf _ _ _ _ _ Hvu)].
Qed.

(** * Reborrowing a mutable entry *)

Lemma expand_case_LeReborrowMutBorrow l0 l1 va d q v ob0 ob1 :
  not_nested ob0 ->
  ~ state_contains_loc l1 ob0 -> fea_applies (va, (d, q)) ob0 (BMut l0 v) -> state_updates_entry (va, (d, q)) ob0 (BMut l1 v) ob1 ->
  expand_case ob0 (push_anon (VBorrow (ty_of v) (SingleBorrow VPEpsilon (BMut l0 (VMutLoan l1 (ty_of v))))) ob1).
Proof.
  intros Hwf Hf Hb Hup.
  destruct (fea_applies_inv _ _ _ Hb) as (tb & bc & Hp & He); simpl in Hp, He.
  pose proof (proj1 (state_updates_entry_label _ _ _ l1 _ Hb) Hup) as Eob1; simpl in Eob1; subst ob1.
  unfold fea_path, fea_vp in *; cbn [fst snd] in *.
  set (x := VBorrow (ty_of v) (SingleBorrow VPEpsilon (BMut l0 (VMutLoan l1 (ty_of v))))).
  assert (Hty : ty_of (relabel_node q l1 (VBorrow tb bc)) = ty_of (VBorrow tb bc)) by (simpl; rewrite view_upd; reflexivity).
  assert (Hrule : forall o' v', ~ state_contains_loc l1 o' -> fea_applies (va, (d, q)) o' (BMut l0 v') -> ty_of v' = ty_of v ->
                    le_sharp o' (push_anon x (state_map (va, d) (relabel_node q l1) o'))).
  { intros o' v' H1 H2 H3; apply rt_step; unfold x; rewrite <- H3.
    apply (LeReborrowMutBorrow l0 l1 (va, (d, q)) v' o'); [exact H1 | exact H2 |].
    exact (proj2 (state_updates_entry_label _ _ _ l1 _ H2) eq_refl). }
  apply (expand_write ob0 _ (va, d) (VBorrow tb bc) (relabel_node q l1 (VBorrow tb bc))
           (at_root (fun va' q' => exists va0, va' = anon_shift va0 /\ q' = (va0, []))) Hwf Hp Hty).
  - apply at_root_rel; intros va' q' y (va0 & -> & ->) Hy; rewrite get_va_shift, (state_map_at _ _ _ _ Hp) in Hy.
    destruct (write_root_rel _ _ _ _ _ _ Hp Hty Hy) as (x0 & Hx0 & Hr); exists x0; split; [exact Hx0 | exact Hr].
  - apply at_root_total; intros va' dp l u Hfp'; destruct (val_addr_eq_dec va' (Anon 0)) as [-> | Hne].
    + exfalso; apply fp_applies_anon0 in Hfp'; exact (fresh_ref_no_loan _ _ _ _ _ _ _ Hfp').
    + destruct (anon_shift_total _ Hne) as [va0 ->]; exists (va0, []), va0; split; reflexivity.
  - intro y; split; [reflexivity | exists (Inframes 0 y); split; reflexivity].
  - intros seg ur Hd; left; inversion Hd; subst; match goal with Hn0 : dp_applies [] _ _ |- _ => inversion Hn0; subst end.
    match goal with He' : vp_applies ?q' (content_upd _ _ _) (BMut _ ur) |- _ =>
      destruct (viewpoint_eq_dec q' q) as [-> | Hne];
      [ destruct (content_upd_same _ _ _ _ He') as [b0 [Hb0 Eb]]; rewrite (vp_applies_det _ _ _ _ Hb0 He) in Eb;
        simpl in Eb; injection Eb as E1 E2; subst; eapply DPUnbor; [exact He | constructor]
      | eapply DPUnbor; [exact (content_upd_back _ _ _ _ _ Hne He') | constructor] ] end.
  - intros tb' bc' q' l u E He'; injection E as <- <-; left.
    destruct (viewpoint_eq_dec q' q) as [-> | Hne].
    + destruct (content_upd_same _ _ _ _ He') as [b0 [Hb0 Eb]]; rewrite (vp_applies_det _ _ _ _ Hb0 He) in Eb; discriminate Eb.
    + exists bc; split; [reflexivity | exact (content_upd_back _ _ _ _ _ Hne He')].
  - intros dq l u Hd; left; inversion Hd; subst.
    match goal with He' : vp_applies ?q' (content_upd _ _ _) (BMut _ _) |- _ =>
      destruct (viewpoint_eq_dec q' q) as [-> | Hne];
      [ destruct (content_upd_same _ _ _ _ He') as [b0 [Hb0 Eb]]; rewrite (vp_applies_det _ _ _ _ Hb0 He) in Eb;
        simpl in Eb; injection Eb as E1 E2; subst; eapply DPUnbor; [exact He | eassumption]
      | eapply DPUnbor; [exact (content_upd_back _ _ _ _ _ Hne He') | eassumption] ] end.
  - intros pil vl pi t _ Hl Hr Hrel.
    apply wr_rel_root in Hrel; destruct Hrel as [(q' & (va0 & Epi & ->) & -> & [-> | (dq & Hvu & Hdo & Efp)]) | (k & s & q' & Eold & _)].
    3: discriminate Eold.
    2: exfalso; destruct dq as [| s dq]; [inversion Hvu; subst; discriminate | exact (val_updates_leaf _ _ _ _ _ Hvu)].
    destruct pi as [va1 s]; simpl in Epi; subst va1; simpl in Hl, Hr |- *; apply fp_applies_shift in Hr.
    left; split; [reflexivity | intros W HW]; rewrite write_shift.
    assert (Hnc : forall o', state_write (va0, s) ob0 W = o' -> ~ state_contains_loc l1 o')
      by (intros o' <- C; exact (Hf (leaf_write_locs _ _ _ _ _ Hl (expansion_ty _ _ HW) (expansion_no_locs _ _ HW) C))).
    destruct (leaf_cases _ _ _ _ _ Hl Hp) as [[s' E] | Hdis].
    + simpl in E; injection E as <- ->; destruct s' as [| seg s'].
      * exfalso; rewrite app_nil_r in Hl; discriminate (fp_applies_det _ _ _ _ Hl Hp).
      * pose proof (fp_applies_below _ _ _ _ _ _ Hp Hl) as Hb'; inversion Hb' as [| | | | | | tb0 bc0 q1 l' c ? ? Hq1 Hc]; subst.
        assert (Hnp : ~ fp_is_prefix (va0, d ++ PiUnbor q1 :: s') (va0, d)) by (intros [_ Hpre]; exact (prefix_strict_contra _ _ _ Hpre)).
        rewrite (map_relabel_write _ _ _ _ _ _ _ Hnp).
        set (ol' := state_write (va0, d ++ PiUnbor q1 :: s') ob0 W).
        assert (Hol' : fp_applies (va0, d) ol' (VBorrow tb (content_map q1 (val_map s' (fun _ => W)) bc))).
        { unfold ol'; rewrite (state_write_nest _ _ _ _ _ _ Hp); exact (state_map_applies _ _ _ (fun _ => _) Hp). }
        destruct (viewpoint_eq_dec q q1) as [<- | Hne].
        -- pose proof (vp_applies_det _ _ _ _ He Hq1) as E; injection E as <- <-.
           apply (Hrule ol' (val_map s' (fun _ => W) v) (Hnc _ eq_refl)).
           ++ exact (fea_applies_at _ _ _ _ _ _ Hol' (content_upd_applies _ _ _ (entry_map (val_map s' (fun _ => W))) He)).
           ++ exact (val_set_ty _ _ _ W Hc (eq_trans (expansion_ty _ _ HW) eq_refl)).
        -- apply (Hrule ol' v (Hnc _ eq_refl)); [| reflexivity].
           exact (fea_applies_at _ _ _ _ _ _ Hol' (content_upd_other _ _ _ _ _ Hne He)).
    + rewrite (map_relabel_write _ _ _ _ _ _ _ (fun H => Hdis (or_intror H))).
      apply (Hrule _ v (Hnc _ eq_refl)); [| reflexivity].
      exact (fea_applies_at _ _ _ _ _ _ (state_map_disjoint_applies _ _ _ _ _ (fp_disjoint_sym _ _ Hdis) Hp) He).
Qed.

(** * Moving a mutable entry out of its reference *)

Lemma expand_case_LeMoveEntry va d q l v o o' :
  not_nested o -> ~ fp_inside_region_abs (va, d) -> ~ fp_inside_borrowed_val (va, d) ->
  fea_applies (va, (d, q)) o (BMut l v) -> state_updates_entry (va, (d, q)) o (BDead TMut) o' ->
  expand_case o (push_anon (VBorrow (ty_of v) (SingleBorrow VPEpsilon (BMut l v))) o').
Proof.
  intros Hwf Hna Hnb Hb Hup.
  destruct (fea_applies_inv _ _ _ Hb) as (tb & bc & Hp & He); simpl in Hp, He.
  pose proof (proj1 (state_updates_entry_kill _ _ _ _ _ Hb eq_refl) Hup) as Eo'; simpl in Eo'; subst o'.
  unfold fea_path, fea_vp in *; cbn [fst snd] in *.
  set (x := VBorrow (ty_of v) (SingleBorrow VPEpsilon (BMut l v))).
  assert (Hty : ty_of (kill_node q TMut (VBorrow tb bc)) = ty_of (VBorrow tb bc))
    by (simpl; rewrite (borrow_updates_view _ _ _ _ _ (borrow_updates_intro _ _ _ (BDead TMut) He) He); reflexivity).
  assert (Hrule : forall o1 v', fea_applies (va, (d, q)) o1 (BMut l v') -> ty_of v' = ty_of v ->
                    le_sharp o1 (push_anon (VBorrow (ty_of v) (SingleBorrow VPEpsilon (BMut l v'))) (state_map (va, d) (kill_node q TMut) o1))).
  { intros o1 v' H1 H2; apply rt_step; rewrite <- H2.
    apply (LeMoveEntry (va, (d, q)) l v' o1); [exact Hna | exact Hnb | exact H1 |].
    exact (proj2 (state_updates_entry_kill _ _ _ _ _ H1 eq_refl) eq_refl). }
  assert (Hq : forall q' b, vp_applies q' (content_upd q (fun _ => BDead TMut) bc) b -> (forall k, b <> BDead k) -> vp_applies q' bc b).
  { intros q' b Hq' Hnd; destruct (viewpoint_eq_dec q' q) as [-> | Hne];
      [destruct (content_upd_same _ _ _ _ Hq') as [b0 [_ ->]]; destruct (Hnd TMut eq_refl) | exact (content_upd_back _ _ _ _ _ Hne Hq')]. }
  apply (expand_write o _ (va, d) (VBorrow tb bc) (kill_node q TMut (VBorrow tb bc))
           (fun va' pre q' => (va' = Anon 0 /\ pre = [PiUnbor VPEpsilon] /\ q' = (va, d ++ [PiUnbor q])) \/
                              (pre = [] /\ exists va0, va' = anon_shift va0 /\ q' = (va0, []))) Hwf Hp Hty).
  - intros va' pre q' y [(-> & -> & ->) | (-> & va0 & -> & ->)] Hy.
    + simpl in Hy; injection Hy as <-; exists v, v; split; [eapply DPUnbor; [constructor | constructor] |].
      split; [| left; reflexivity]; apply (fp_applies_app (va, d) _ _ _ _ Hp); eapply DPUnbor; [exact He | constructor].
    + rewrite get_va_shift, (state_map_at _ _ _ _ Hp) in Hy.
      destruct (write_root_rel _ _ _ _ _ _ Hp Hty Hy) as (x0 & Hx0 & Hr); exists y, x0; split; [constructor | split; [exact Hx0 | exact Hr]].
  - intros va' dp l0 u Hfp'; destruct (val_addr_eq_dec va' (Anon 0)) as [-> | Hne].
    + apply fp_applies_anon0 in Hfp'; inversion Hfp'; subst.
      match goal with H : vp_applies _ (SingleBorrow _ _) _ |- _ => inversion H; subst end.
      eexists [_], _, _; split; [reflexivity | left; split; [reflexivity | split; reflexivity]].
    + destruct (anon_shift_total _ Hne) as [va0 ->]; exists [], dp, (va0, []).
      split; [reflexivity | right; split; [reflexivity | exists va0; split; reflexivity]].
  - intro y; right; split; [reflexivity | exists (Inframes 0 y); split; reflexivity].
  - unfold kill_node; intros seg ur Hd; left; inversion Hd; subst; match goal with Hn0 : dp_applies [] _ _ |- _ => inversion Hn0; subst end.
    eapply DPUnbor; [apply Hq; [eassumption | discriminate] | constructor].
  - intros tb' bc' q' l0 u E He'; injection E as <- <-; left; exists bc; split; [reflexivity | apply Hq; [exact He' | discriminate]].
  - unfold kill_node; intros dq l0 u Hd; left; inversion Hd; subst.
    eapply DPUnbor; [apply Hq; [eassumption | discriminate] | eassumption].
  - intros pil vl pi t _ Hl Hr Hrel.
    destruct Hrel as [(pre & s & q' & [(Eva & -> & ->) | (-> & va0 & Eva & ->)] & Epi & -> & [-> | (dq & Hvu & Hdo & Efp)])
                     | (k & s & pre & s' & q' & Eold & _)].
    5: discriminate Eold.
    + (* inside the moved entry *)
      destruct pi as [va1 s1]; simpl in Eva, Epi; subst va1 s1; simpl in Hl, Hr |- *.
      apply fp_applies_anon0 in Hr; destruct (dp_applies_split [PiUnbor VPEpsilon] s _ _ Hr) as (z & Hz & Hs).
      assert (Hx : dp_applies [PiUnbor VPEpsilon] x v) by (eapply DPUnbor; [constructor | constructor]).
      rewrite (dp_applies_det _ _ _ _ Hz Hx) in Hs; clear z Hz.
      left; split; [reflexivity | intros W HW]; rewrite write_anon0, <- app_assoc; simpl.
      set (ol' := state_write (va, d ++ PiUnbor q :: s) o W).
      assert (Hol' : fp_applies (va, d) ol' (VBorrow tb (content_map q (val_map s (fun _ => W)) bc))).
      { unfold ol'; rewrite (state_write_nest _ _ _ _ _ _ Hp); exact (state_map_applies _ _ _ (fun _ => _) Hp). }
      assert (Ek : state_map (va, d) (kill_node q TMut) ol' = state_map (va, d) (kill_node q TMut) o).
      { rewrite (state_map_at _ _ _ _ Hol'), (state_map_at _ _ _ _ Hp); unfold ol'.
        rewrite (state_write_nest _ _ _ _ _ _ Hp), state_write_write.
        unfold kill_node, content_map; rewrite content_upd_comp; reflexivity. }
      rewrite <- Ek; apply (Hrule ol' (val_map s (fun _ => W) v)).
      * exact (fea_applies_at _ _ _ _ _ _ Hol' (content_upd_applies _ _ _ (entry_map (val_map s (fun _ => W))) He)).
      * exact (val_set_ty _ _ _ W Hs (eq_trans (expansion_ty _ _ HW) eq_refl)).
    + exfalso; destruct pi as [va1 s1]; simpl in Efp; injection Efp as E.
      apply (f_equal (@length _)) in E; rewrite !length_app in E; simpl in E; lia.
    + (* elsewhere *)
      destruct pi as [va1 s1]; simpl in Eva, Epi; subst va1 s1; simpl in Hl, Hr |- *; apply fp_applies_shift in Hr.
      left; split; [reflexivity | intros W HW]; rewrite write_shift.
      destruct (leaf_cases _ _ _ _ _ Hl Hp) as [[s' E] | Hdis].
      * simpl in E; injection E as <- ->; destruct s' as [| seg s'].
        -- exfalso; rewrite app_nil_r in Hl; discriminate (fp_applies_det _ _ _ _ Hl Hp).
        -- pose proof (fp_applies_below _ _ _ _ _ _ Hp Hl) as Hb'; inversion Hb' as [| | | | | | tb0 bc0 q1 l' c ? ? Hq1 Hc]; subst.
           assert (Hnp : ~ fp_is_prefix (va0, d ++ PiUnbor q1 :: s') (va0, d)) by (intros [_ Hpre]; exact (prefix_strict_contra _ _ _ Hpre)).
           destruct (viewpoint_eq_dec q q1) as [<- | Hne].
           ++ exfalso; rewrite (state_map_at _ _ _ _ Hp) in Hr.
              pose proof (fp_applies_below _ _ _ _ _ _ (state_map_applies _ _ _ (fun _ => kill_node q TMut (VBorrow tb bc)) Hp) Hr) as Hk.
              inversion Hk; subst; match goal with H : vp_applies q (content_upd _ _ _) _ |- _ =>
                destruct (content_upd_same _ _ _ _ H) as [b0 [_ E]]; discriminate E end.
           ++ rewrite (map_kill_write _ _ _ _ _ _ _ Hnp).
              set (ol' := state_write (va0, d ++ PiUnbor q1 :: s') o W).
              assert (Hol' : fp_applies (va0, d) ol' (VBorrow tb (content_map q1 (val_map s' (fun _ => W)) bc))).
              { unfold ol'; rewrite (state_write_nest _ _ _ _ _ _ Hp); exact (state_map_applies _ _ _ (fun _ => _) Hp). }
              apply (Hrule ol' v); [| reflexivity].
              exact (fea_applies_at _ _ _ _ _ _ Hol' (content_upd_other _ _ _ _ _ Hne He)).
      * rewrite (map_kill_write _ _ _ _ _ _ _ (fun H => Hdis (or_intror H))).
        apply (Hrule _ v); [| reflexivity].
        exact (fea_applies_at _ _ _ _ _ _ (state_map_disjoint_applies _ _ _ _ _ (fp_disjoint_sym _ _ Hdis) Hp) He).
    + exfalso; destruct dq as [| s0 dq]; [inversion Hvu; subst; discriminate | exact (val_updates_leaf _ _ _ _ _ Hvu)].
Qed.

(** * Renaming a label *)

Lemma relabel_sym_inv l0 l1 vl t : relabel_val l0 l1 vl = VSymbolic t -> vl = VSymbolic t.
Proof. destruct vl; simpl; intro E; try discriminate E; injection E as ->; reflexivity. Qed.

Lemma expand_case_LeRename l0 l1 o :
  not_nested o ->
  state_contains_shr_loan l0 o \/ (state_contains_mut_loan l0 o /\ state_contains_mut_bor l0 o) ->
  ~ state_contains_loc l1 o ->
  expand_case o (relabel_state l0 l1 o).
Proof.
  intros Hwf Hpre Hf.
  apply (expand_sim o _ (fun pil vl pi vr => pil = pi /\ vr = relabel_val l0 l1 vl) (fun l' l => l' = ren l0 l1 l) Hwf).
  - intros pil vl pi vr seg ur _ _ [-> ->] Hd; left; exists (relabel_val l0 l1 ur).
    split; [exact (dp_relabel_inv _ _ _ _ _ Hd) | split; [reflexivity | rewrite relabel_val_invol; reflexivity]].
  - intros pil vl pi t bc q l u _ _ [-> Evr] He; left.
    destruct vl as [| | | | | | | t' bc' | |]; try (simpl in Evr; discriminate Evr); rewrite relabel_borrow in Evr; injection Evr as -> ->.
    pose proof (vp_relabel l0 l1 _ _ _ He) as He'; rewrite relabel_content_invol in He'; simpl in He'.
    exists t', bc', (ren l0 l1 l), u; split; [reflexivity | split; [exact He' | reflexivity]].
  - intros fp l v Hfp l' ->.
    pose proof (fp_applies_relabel l0 l1 _ _ _ Hfp) as H; rewrite relabel_state_invol in H; simpl in H.
    exists fp, (relabel_val l0 l1 v); split; [exact H | split; [reflexivity | simpl; rewrite ren_ren, relabel_val_invol; reflexivity]].
  - intros x b Hg; rewrite state_get_relabel in Hg.
    destruct (state_get x o) as [bl |] eqn:E; [| discriminate Hg]; injection Hg as <-.
    exists bl; split; [reflexivity | split; reflexivity].
  - intros pil vl pi t Hl Hr [-> Evr]; rewrite (relabel_sym_inv _ _ _ _ (eq_sym Evr)) in *.
    left; split; [reflexivity | intros W HW].
    rewrite <- (expansion_relabel _ _ l0 l1 HW) at 2; rewrite <- state_write_relabel.
    apply rt_step; apply LeRename.
    + destruct Hpre as [H | [H1 H2]]; [left; exact (leaf_write_shr_loan _ _ _ _ _ Hl (expansion_ty _ _ HW) H) |].
      right; split; [exact (leaf_write_mut_loan _ _ _ _ _ Hl (expansion_ty _ _ HW) H1) | exact (leaf_write_mut_bor _ _ _ _ _ Hl (expansion_ty _ _ HW) H2)].
    + intro C; exact (Hf (leaf_write_locs _ _ _ _ _ Hl (expansion_ty _ _ HW) (expansion_no_locs _ _ HW) C)).
Qed.

(** * Retargeting shared entries to a fresh abstraction

    The new abstraction holds [strip_outer_loans v], the loan's content as a reader
    sees it: the loans inside [v] are gone, so a path into [strip_outer_loans v] is
    the path into [v] without its [PiUnloan] steps ([strip_unloans]). *)
Definition strip_unloans (dq : direct_path) : direct_path :=
  filter (fun s => match s with PiUnloan => false | _ => true end) dq.

Lemma strip_unloans_app (dq1 dq2 : direct_path) : strip_unloans (dq1 ++ dq2) = strip_unloans dq1 ++ strip_unloans dq2.
Proof. apply filter_app. Qed.

Lemma strip_outer_loans_applies dq v x :
  no_mut_loans v -> no_borrows v -> dp_applies dq v x -> dp_applies (strip_unloans dq) (strip_outer_loans v) (strip_outer_loans x).
Proof.
  intros Hm Hb H; induction H as [v | v0 v1 v dp Hv IH | v0 v1 v dp Hv IH | v0 v tt dp Hv IH | v0 v tt dp Hv IH | v0 v l dp Hv IH
                                  | tb bc q l v0 v dp He Hv IH]; simpl.
  - constructor.
  - constructor; apply IH; [exact (no_mut_loans_sub _ _ _ (DPPair0 _ _ _ _ (DPNil _)) Hm) |].
    split; [intros (d & l' & w & Hd & Hw); apply (proj1 Hb); exists (PiProj 0 :: d), l', w; split; [constructor; exact Hd | exact Hw]
          | intros (d & l' & w & Hd & Hw); apply (proj2 Hb); exists (PiProj 0 :: d), l', w; split; [constructor; exact Hd | exact Hw]].
  - constructor; apply IH; [exact (no_mut_loans_sub _ _ _ (DPPair1 _ _ _ _ (DPNil _)) Hm) |].
    split; [intros (d & l' & w & Hd & Hw); apply (proj1 Hb); exists (PiProj 1 :: d), l', w; split; [constructor; exact Hd | exact Hw]
          | intros (d & l' & w & Hd & Hw); apply (proj2 Hb); exists (PiProj 1 :: d), l', w; split; [constructor; exact Hd | exact Hw]].
  - constructor; apply IH; [exact (no_mut_loans_sub _ _ _ (DPLeft _ _ _ _ (DPNil _)) Hm) |].
    split; [intros (d & l' & w & Hd & Hw); apply (proj1 Hb); exists (PiProj 0 :: d), l', w; split; [constructor; exact Hd | exact Hw]
          | intros (d & l' & w & Hd & Hw); apply (proj2 Hb); exists (PiProj 0 :: d), l', w; split; [constructor; exact Hd | exact Hw]].
  - constructor; apply IH; [exact (no_mut_loans_sub _ _ _ (DPRight _ _ _ _ (DPNil _)) Hm) |].
    split; [intros (d & l' & w & Hd & Hw); apply (proj1 Hb); exists (PiProj 1 :: d), l', w; split; [constructor; exact Hd | exact Hw]
          | intros (d & l' & w & Hd & Hw); apply (proj2 Hb); exists (PiProj 1 :: d), l', w; split; [constructor; exact Hd | exact Hw]].
  - apply IH; [exact (no_mut_loans_sub _ _ _ (DPUnloan _ _ _ _ (DPNil _)) Hm) |].
    split; [intros (d & l' & w & Hd & Hw); apply (proj1 Hb); exists (PiUnloan :: d), l', w; split; [constructor; exact Hd | exact Hw]
          | intros (d & l' & w & Hd & Hw); apply (proj2 Hb); exists (PiUnloan :: d), l', w; split; [constructor; exact Hd | exact Hw]].
  - exfalso; apply (proj1 Hb); exists [], l, (VBorrow tb bc); split; [constructor | exact (HasMutEntry _ _ _ _ _ He)].
Qed.

Lemma strip_outer_loans_set dq v t W :
  no_mut_loans v -> no_borrows v -> dp_applies dq v (VSymbolic t) -> strip_outer_loans W = W ->
  strip_outer_loans (val_set dq v W) = val_set (strip_unloans dq) (strip_outer_loans v) W.
Proof.
  intros Hm Hb H HW; remember (VSymbolic t) as x eqn:Ex; unfold val_set.
  induction H as [v | v0 v1 v dp Hv IH | v0 v1 v dp Hv IH | v0 v tt dp Hv IH | v0 v tt dp Hv IH | v0 v l dp Hv IH
                 | tb bc q l v0 v dp He Hv IH]; simpl.
  - exact HW.
  - rewrite IH; [reflexivity | exact (no_mut_loans_sub _ _ _ (DPPair0 _ _ _ _ (DPNil _)) Hm) | | exact Ex].
    split; [intros (d & l' & w & Hd & Hw); apply (proj1 Hb); exists (PiProj 0 :: d), l', w; split; [constructor; exact Hd | exact Hw]
          | intros (d & l' & w & Hd & Hw); apply (proj2 Hb); exists (PiProj 0 :: d), l', w; split; [constructor; exact Hd | exact Hw]].
  - rewrite IH; [reflexivity | exact (no_mut_loans_sub _ _ _ (DPPair1 _ _ _ _ (DPNil _)) Hm) | | exact Ex].
    split; [intros (d & l' & w & Hd & Hw); apply (proj1 Hb); exists (PiProj 1 :: d), l', w; split; [constructor; exact Hd | exact Hw]
          | intros (d & l' & w & Hd & Hw); apply (proj2 Hb); exists (PiProj 1 :: d), l', w; split; [constructor; exact Hd | exact Hw]].
  - rewrite IH; [reflexivity | exact (no_mut_loans_sub _ _ _ (DPLeft _ _ _ _ (DPNil _)) Hm) | | exact Ex].
    split; [intros (d & l' & w & Hd & Hw); apply (proj1 Hb); exists (PiProj 0 :: d), l', w; split; [constructor; exact Hd | exact Hw]
          | intros (d & l' & w & Hd & Hw); apply (proj2 Hb); exists (PiProj 0 :: d), l', w; split; [constructor; exact Hd | exact Hw]].
  - rewrite IH; [reflexivity | exact (no_mut_loans_sub _ _ _ (DPRight _ _ _ _ (DPNil _)) Hm) | | exact Ex].
    split; [intros (d & l' & w & Hd & Hw); apply (proj1 Hb); exists (PiProj 1 :: d), l', w; split; [constructor; exact Hd | exact Hw]
          | intros (d & l' & w & Hd & Hw); apply (proj2 Hb); exists (PiProj 1 :: d), l', w; split; [constructor; exact Hd | exact Hw]].
  - apply IH; [exact (no_mut_loans_sub _ _ _ (DPUnloan _ _ _ _ (DPNil _)) Hm) | | exact Ex].
    split; [intros (d & l' & w & Hd & Hw); apply (proj1 Hb); exists (PiUnloan :: d), l', w; split; [constructor; exact Hd | exact Hw]
          | intros (d & l' & w & Hd & Hw); apply (proj2 Hb); exists (PiUnloan :: d), l', w; split; [constructor; exact Hd | exact Hw]].
  - exfalso; apply (proj1 Hb); exists [], l, (VBorrow tb bc); split; [constructor | exact (HasMutEntry _ _ _ _ _ He)].
Qed.

Lemma get_va_abs_shift va A o : state_get_va (abs_shift va) (push_abs A o) = state_get_va va o.
Proof. destruct o, va; reflexivity. Qed.

Lemma write_abs_shift va d A o W : state_write (abs_shift va, d) (push_abs A o) W = push_abs A (state_write (va, d) o W).
Proof.
  unfold state_write, state_map; simpl; rewrite get_va_abs_shift; destruct (state_get_va va o); [| reflexivity].
  destruct o as [fr an ab]; destruct va as [n y | i | r i]; simpl; [destruct (nth_error fr n) | | unfold get_abs; simpl; destruct (nth_error ab r)]; reflexivity.
Qed.

Lemma fp_applies_abs_shift va d A o u : fp_applies (abs_shift va, d) (push_abs A o) u <-> fp_applies (va, d) o u.
Proof. unfold fp_applies; simpl; rewrite get_va_abs_shift; reflexivity. Qed.

Lemma write_abs01 d b l u o W :
  state_write (InAbs 0 1, PiUnloan :: d) (push_abs [b; VShrLoan l u] o) W = push_abs [b; VShrLoan l (val_set d u W)] o.
Proof. destruct o; reflexivity. Qed.

Lemma fp_applies_abs01 d b l u o x : fp_applies (InAbs 0 1, PiUnloan :: d) (push_abs [b; VShrLoan l u] o) x <-> dp_applies d u x.
Proof.
  split.
  - intros [y [Hy Hd]]; simpl in Hy; injection Hy as <-; inversion Hd; subst; assumption.
  - intro Hd; exists (VShrLoan l u); split; [reflexivity | constructor; exact Hd].
Qed.

(** Retargeting shared entries keeps a symbolic leaf where it is, and
    commutes with a write there. *)
Lemma entry_write_leaf o fea b pi t W :
  fea_applies fea o b -> (forall l v, b <> BMut l v) -> fp_applies pi o (VSymbolic t) -> ty_of W = t ->
  fea_applies fea (state_write pi o W) b.
Proof.
  intros Hfa Hnm Hpi Hty; destruct (fea_applies_inv _ _ _ Hfa) as (tb & bc & Hp & He).
  destruct fea as [va [d q]]; unfold fea_path, fea_vp in *; cbn [fst snd] in *.
  destruct (leaf_cases _ _ _ _ _ Hpi Hp) as [[s ->] | Hdis]; simpl in *.
  - destruct s as [| seg s]; [exfalso; rewrite app_nil_r in Hpi; discriminate (fp_applies_det _ _ _ _ Hpi Hp) |].
    pose proof (fp_applies_below _ _ _ _ _ _ Hp Hpi) as Hb; inversion Hb as [| | | | | | ? ? q' l' c ? ? Hq' Hc]; subst.
    rewrite (state_write_nest _ _ _ _ _ _ Hp); unfold val_set; simpl.
    apply (fea_applies_at (va, d) q _ _ _ _ (state_map_applies _ _ _ (fun _ => _) Hp)).
    destruct (viewpoint_eq_dec q q') as [-> | Hne].
    + exfalso; pose proof (vp_applies_det _ _ _ _ He Hq') as E; subst b; exact (Hnm _ _ eq_refl).
    + exact (content_upd_other _ _ _ _ _ Hne He).
  - exact (fea_applies_at (va, d) q _ _ _ _ (state_map_disjoint_applies _ _ _ _ _ (fp_disjoint_sym _ _ Hdis) Hp) He).
Qed.

Lemma replace_entries_write feas n l0 l1 t o o' pi t' W :
  replace_entries_at feas (repeat (BShared l0 t) n) (repeat (BShared l1 t) n) o o' ->
  fp_applies pi o (VSymbolic t') -> ty_of W = t' ->
  fp_applies pi o' (VSymbolic t') /\
  replace_entries_at feas (repeat (BShared l0 t) n) (repeat (BShared l1 t) n) (state_write pi o W) (state_write pi o' W).
Proof.
  intros H; remember (repeat (BShared l0 t) n) as olds eqn:Eo; remember (repeat (BShared l1 t) n) as news eqn:En.
  revert n Eo En; induction H as [o | feas bs bs' fea b b' o o1 o2 Hr IH Hfa Hup]; intros n Eo En Hpi Hty.
  - split; [exact Hpi | constructor].
  - destruct n as [| n]; [discriminate Eo |]; simpl in Eo, En; injection Eo as -> Eo; injection En as -> En.
    destruct (IH n Eo En Hpi Hty) as [Hpi1 IH'].
    pose proof (proj1 (state_updates_entry_label _ _ _ l1 _ Hfa) Hup) as E; simpl in E; subst o2.
    destruct (fea_applies_inv _ _ _ Hfa) as (tb & bc & Hp & He).
    destruct fea as [va [d q]]; unfold fea_path, fea_vp in *; cbn [fst snd] in *.
    assert (Hnp : ~ fp_is_prefix pi (va, d)) by (apply (leaf_not_prefix _ _ _ _ _ Hpi1 Hp); discriminate).
    split; [exact (map_relabel_applies _ _ _ _ _ _ _ _ Hnp Hp Hpi1) |].
    apply (ReplaceEntriesAtCons _ _ _ _ _ _ _ (state_write pi o1 W)); [exact IH' | |].
    + apply (entry_write_leaf _ _ _ pi t' W Hfa); [discriminate | exact Hpi1 | exact Hty].
    + rewrite (map_relabel_write _ _ _ _ _ _ _ Hnp).
      refine (proj2 (state_updates_entry_label (va, (d, q)) _ (BShared l0 t) l1 _ _) eq_refl).
      apply (entry_write_leaf _ _ _ pi t' W Hfa); [discriminate | exact Hpi1 | exact Hty].
Qed.

Lemma push_strip dl seg : seg <> PiUnloan -> push_backf seg (InAbs 0 1, PiUnloan :: strip_unloans dl) = (InAbs 0 1, PiUnloan :: strip_unloans (dl ++ [seg])).
Proof. intro H; unfold push_backf, push_back; simpl; rewrite strip_unloans_app; destruct seg; [exfalso; exact (H eq_refl) | reflexivity | reflexivity]. Qed.

Lemma strip_unloan dl : strip_unloans (dl ++ [PiUnloan]) = strip_unloans dl.
Proof. rewrite strip_unloans_app; simpl; apply app_nil_r. Qed.

Lemma push_in fp0 dl seg : push_backf seg (fst fp0, snd fp0 ++ PiUnloan :: dl) = (fst fp0, snd fp0 ++ PiUnloan :: (dl ++ [seg])).
Proof. unfold push_backf, push_back; simpl; rewrite <- app_assoc; reflexivity. Qed.

Lemma val_set_set d v w1 w2 : val_set d (val_set d v w1) w2 = val_set d v w2.
Proof. unfold val_set; apply val_map_comp. Qed.

Section SharedReborrow.
Variable n : nat.
Variable l0 l1 : loc.
Variable v : val.
Variable o o' : state.
Variable fp0 : full_path.
Variable feas : list full_entry_addr.
Hypothesis Hf : ~ state_contains_loc l1 o.
Hypothesis Hnb : no_bottoms v.
Hypothesis Hnm : no_mut_loans v.
Hypothesis Hnbr : no_borrows v.
Hypothesis Hc : fp_applies fp0 o (VShrLoan l0 v).
Hypothesis Hrv : replace_entries_at feas (repeat (BShared l0 (ty_of v)) n) (repeat (BShared l1 (ty_of v)) n) o o'.

Let bor := VBorrow (ty_of v) (SingleBorrow VPEpsilon (BShared l0 (ty_of v))).

(** Both sides write inside [v]; the right's copy of [v] keeps its leaf. *)
Lemma reborrow_shared_step dl t' W :
  dp_applies dl v (VSymbolic t') -> expansion t' W ->
  le1 (state_write (fst fp0, snd fp0 ++ PiUnloan :: dl) o W)
      (push_abs [bor; VShrLoan l1 (val_set (strip_unloans dl) (strip_outer_loans v) W)] (state_write (fst fp0, snd fp0 ++ PiUnloan :: dl) o' W)).
Proof.
  intros Hd HW; pose proof (expansion_ty _ _ HW) as Ety.
  assert (Hl : fp_applies (fst fp0, snd fp0 ++ PiUnloan :: dl) o (VSymbolic t')) by (apply (fp_applies_app _ _ _ _ _ Hc); constructor; exact Hd).
  destruct fp0 as [va d]; simpl in *.
  assert (Hnc : ~ state_contains_loc l1 (state_write (va, d ++ PiUnloan :: dl) o W))
    by (intro C; exact (Hf (leaf_write_locs _ _ _ _ _ Hl Ety (expansion_no_locs _ _ HW) C))).
  rewrite (state_write_nest _ _ _ _ _ _ Hc) in Hnc |- *; change (val_set (PiUnloan :: dl) (VShrLoan l0 v) W) with (VShrLoan l0 (val_set dl v W)) in Hnc |- *.
  pose proof (val_set_ty _ _ _ W Hd (eq_trans Ety eq_refl)) as Ety'.
  rewrite <- (strip_outer_loans_set _ _ _ _ Hnm Hnbr Hd (expansion_strip_outer_loans _ _ HW)).
  unfold bor; rewrite <- Ety'.
  apply (LeReborrowSharedBorrow n l0 l1 (val_set dl v W)).
  - exact Hnc.
  - exact (leaf_set_no_bottoms _ _ _ _ Hd Ety Hnb (proj2 (no_bottoms_clean _) (expansion_clean _ _ HW))).
  - exact (leaf_set_no_mut_loans _ _ _ _ Hd Ety Hnm (no_locs_no_mut_loans _ (expansion_no_locs _ _ HW))).
  - exact (leaf_set_no_borrows _ _ _ _ Hd Ety Hnbr (expansion_no_locs _ _ HW)).
  - exists (va, d); exact (state_map_applies _ _ _ (fun _ => VShrLoan l0 (val_set dl v W)) Hc).
  - exists feas; rewrite Ety'; change (VShrLoan l0 (val_set dl v W)) with (val_set (PiUnloan :: dl) (VShrLoan l0 v) W).
    rewrite <- (state_write_nest _ _ _ _ _ _ Hc).
    exact (proj2 (replace_entries_write _ _ _ _ _ _ _ _ _ _ Hrv Hl Ety)).
Qed.

(** The right writes in the copy; the left writes inside [v] and symbolises its leaf again. *)
Lemma reborrow_shared_copy dl t' W :
  dp_applies dl v (VSymbolic t') -> expansion t' W ->
  le_sharp (state_write (fst fp0, snd fp0 ++ PiUnloan :: dl) o W)
           (push_abs [bor; VShrLoan l1 (val_set (strip_unloans dl) (strip_outer_loans v) W)] o').
Proof.
  intros Hd HW; pose proof (expansion_ty _ _ HW) as Ety.
  assert (Hl : fp_applies (fst fp0, snd fp0 ++ PiUnloan :: dl) o (VSymbolic t')) by (apply (fp_applies_app _ _ _ _ _ Hc); constructor; exact Hd).
  destruct (replace_entries_write _ _ _ _ _ _ _ _ _ _ Hrv Hl Ety) as [Hl' _].
  apply rt_trans with (y := push_abs [bor; VShrLoan l1 (val_set (strip_unloans dl) (strip_outer_loans v) W)] (state_write (fst fp0, snd fp0 ++ PiUnloan :: dl) o' W));
    [apply rt_step; exact (reborrow_shared_step _ _ _ Hd HW) |].
  apply rt_step.
  set (A := [bor; VShrLoan l1 (val_set (strip_unloans dl) (strip_outer_loans v) W)]).
  apply (LeToSymbolic (abs_shift (fst fp0), snd fp0 ++ PiUnloan :: dl) W).
  - apply fp_applies_abs_shift; exact (state_map_applies _ _ _ (fun _ => W) Hl').
  - apply state_updates_write; split; [eexists; split; [apply fp_applies_abs_shift; exact (state_map_applies _ _ _ (fun _ => W) Hl') | reflexivity] |].
    rewrite write_abs_shift, state_write_write, Ety, (state_write_self _ _ _ Hl'); reflexivity.
  - exact (expansion_no_locs _ _ HW).
  - exact (proj2 (no_bottoms_clean _) (expansion_clean _ _ HW)).
  - exact (proj2 (no_ignored_nob _) (expansion_nob_ig _ _ HW)).
  - exact (expansion_not_pair _ _ HW).
Qed.

(** Both write inside [v]; the copy's leaf stays symbolic, so the left
    symbolises the leaf it wrote in the copy. *)
Lemma reborrow_shared_inside dl t' W :
  dp_applies dl v (VSymbolic t') -> expansion t' W ->
  le_sharp (state_write (fst fp0, snd fp0 ++ PiUnloan :: dl) o W)
           (push_abs [bor; VShrLoan l1 (strip_outer_loans v)] (state_write (fst fp0, snd fp0 ++ PiUnloan :: dl) o' W)).
Proof.
  intros Hd HW; pose proof (expansion_ty _ _ HW) as Ety.
  pose proof (strip_outer_loans_applies _ _ _ Hnm Hnbr Hd) as Hd'; simpl in Hd'.
  apply rt_trans with (y := push_abs [bor; VShrLoan l1 (val_set (strip_unloans dl) (strip_outer_loans v) W)] (state_write (fst fp0, snd fp0 ++ PiUnloan :: dl) o' W));
    [apply rt_step; exact (reborrow_shared_step _ _ _ Hd HW) |].
  apply rt_step.
  apply (LeToSymbolic (InAbs 0 1, PiUnloan :: strip_unloans dl) W).
  - apply fp_applies_abs01; exact (val_map_applies _ _ _ (fun _ => W) Hd').
  - apply state_updates_write; split; [eexists; split; [apply fp_applies_abs01; exact (val_map_applies _ _ _ (fun _ => W) Hd') | reflexivity] |].
    rewrite write_abs01, val_set_set, Ety, (val_set_self _ _ _ Hd'); reflexivity.
  - exact (expansion_no_locs _ _ HW).
  - exact (proj2 (no_bottoms_clean _) (expansion_clean _ _ HW)).
  - exact (proj2 (no_ignored_nob _) (expansion_nob_ig _ _ HW)).
  - exact (expansion_not_pair _ _ HW).
Qed.

End SharedReborrow.

(** A loan of the right state outside the new abstraction sits at the same
    address on the left, up to retargeted entries inside it. *)
Ltac reb_loan_case HRB Hy' Hd HLR Hf va0 dq :=
  destruct (HRB _ _ Hy') as [y [Hy HRy]];
  destruct (RB_sub _ _ _ _ _ _ _ HRy Hd) as [u'' [Hu'' HRu]];
  inversion HRu; subst;
  destruct HLR as [[Hl ->] | [-> ->]];
  try (exfalso; apply Hf; refine (SCL _ (va0, dq) _ _ (ex_intro _ y (conj Hy Hu'')) (IsShrLoan _ _)));
  (exists (va0, dq); eexists; split; [exists y; split; [exact Hy | exact Hu''] |
     left; exists va0, dq; split; [reflexivity | split; [reflexivity | first [apply RB_refl | apply RB_loan; assumption]]]]).

Lemma expand_case_LeReborrowSharedBorrow n l0 l1 v o o' :
  not_nested o ->
  ~ state_contains_loc l1 o -> no_bottoms v -> no_mut_loans v -> no_borrows v ->
  state_contains (VShrLoan l0 v) o ->
  replace_entries (repeat (BShared l0 (ty_of v)) n) (repeat (BShared l1 (ty_of v)) n) o o' ->
  expand_case o (push_abs [VBorrow (ty_of v) (SingleBorrow VPEpsilon (BShared l0 (ty_of v))); VShrLoan l1 (strip_outer_loans v)] o').
Proof.
  intros Hwf Hf Hnb Hnm Hnbr [fp0 Hc] [feas Hrv].
  set (t := ty_of v) in *.
  set (bor := VBorrow t (SingleBorrow VPEpsilon (BShared l0 t))) in *.
  assert (Hne : l0 <> l1) by (intros <-; apply Hf; exact (SCL _ _ _ _ Hc (IsShrLoan _ _))).
  pose proof (rea_RB l0 l1 t _ _ _ _ Hne Hrv) as HRB.
  apply (expand_sim o _
    (fun pil vl pi vr =>
       (exists va d, pi = (abs_shift va, d) /\ pil = (va, d) /\ RB l0 l1 t vl vr) \/
       (exists dl, pi = (InAbs 0 1, PiUnloan :: strip_unloans dl) /\ pil = (fst fp0, snd fp0 ++ PiUnloan :: dl) /\ vr = strip_outer_loans vl /\ no_mut_loans vl /\ no_borrows vl) \/
       (pi = (InAbs 0 1, []) /\ pil = fp0 /\ exists x, vl = VShrLoan l0 x /\ vr = VShrLoan l1 (strip_outer_loans x) /\ no_mut_loans x /\ no_borrows x))
    (fun l' l => (l <> l1 /\ l' = l) \/ (l = l1 /\ l' = l0)) Hwf).
  (* Hstep *)
  - intros pil vl pi vr seg ur Hpil Hpi [(va & d & -> & -> & HR) | [(dl & -> & -> & -> & Hnm' & Hnbr') | (-> & -> & x & -> & -> & Hnm' & Hnbr')]] Hd.
    + destruct (RB_sub _ _ _ _ _ _ _ HR Hd) as [ul [Hul Hr']]; left; exists ul; split; [exact Hul |].
      left; exists va, (d ++ [seg]); split; reflexivity || (split; [reflexivity | exact Hr']).
    + destruct vl as [| a b | a t0 | t0 a | t0 | k t0 | k x | t0 bc | t0 | t0]; simpl in Hd.
      1,5,9,10: inversion Hd.
      1: inversion Hd; subst; match goal with Hn0 : dp_applies [] _ _ |- _ => inversion Hn0; subst end;
         [left; exists a; split; [apply DPPair0; apply DPNil |] | left; exists b; split; [apply DPPair1; apply DPNil |]];
         (rewrite push_strip by discriminate; rewrite push_in; right; left; eexists; split; [reflexivity | split; [reflexivity | split; [reflexivity |]]]);
         [split; [exact (no_mut_loans_sub _ _ _ (DPPair0 _ _ _ _ (DPNil _)) Hnm') | exact (no_borrows_dp _ _ _ (DPPair0 _ _ _ _ (DPNil _)) Hnbr')] | split; [exact (no_mut_loans_sub _ _ _ (DPPair1 _ _ _ _ (DPNil _)) Hnm') | exact (no_borrows_dp _ _ _ (DPPair1 _ _ _ _ (DPNil _)) Hnbr')]].
      1: inversion Hd; subst; match goal with Hn0 : dp_applies [] _ _ |- _ => inversion Hn0; subst end;
         left; exists a; split; [apply DPLeft; apply DPNil |];
         rewrite push_strip by discriminate; rewrite push_in; right; left; eexists; split; [reflexivity | split; [reflexivity | split; [reflexivity |]]];
         split; [exact (no_mut_loans_sub _ _ _ (DPLeft _ _ _ _ (DPNil _)) Hnm') | exact (no_borrows_dp _ _ _ (DPLeft _ _ _ _ (DPNil _)) Hnbr')].
      1: inversion Hd; subst; match goal with Hn0 : dp_applies [] _ _ |- _ => inversion Hn0; subst end;
         left; exists a; split; [apply DPRight; apply DPNil |];
         rewrite push_strip by discriminate; rewrite push_in; right; left; eexists; split; [reflexivity | split; [reflexivity | split; [reflexivity |]]];
         split; [exact (no_mut_loans_sub _ _ _ (DPRight _ _ _ _ (DPNil _)) Hnm') | exact (no_borrows_dp _ _ _ (DPRight _ _ _ _ (DPNil _)) Hnbr')].
      1: exfalso; apply Hnm'; exists [], k, t0; constructor.
      right; exists k, x; split; [reflexivity |].
      rewrite push_in; right; left; exists (dl ++ [PiUnloan]); rewrite strip_unloan.
      split; [reflexivity | split; [reflexivity | split; [reflexivity | split; [exact (no_mut_loans_sub _ _ _ (DPUnloan _ _ _ _ (DPNil _)) Hnm') | exact (no_borrows_dp _ _ _ (DPUnloan _ _ _ _ (DPNil _)) Hnbr')]]]].
      all: inversion Hd; subst; exfalso; apply (proj1 Hnbr'); do 3 eexists; split; [apply DPNil | econstructor; eassumption].
    + inversion Hd; subst; match goal with Hn0 : dp_applies [] _ _ |- _ => inversion Hn0; subst end.
      left; exists x; split; [apply DPUnloan; apply DPNil |].
      right; left; exists []; destruct fp0; split; [reflexivity | split; [reflexivity | split; [reflexivity | split; [exact Hnm' | exact Hnbr']]]].
  (* Hbor *)
  - intros pil vl pi tb bc q l u Hpil _ [(va & d & -> & -> & HR) | [(dl & _ & _ & E & Hnm2 & Hnbr2) | (_ & _ & x & _ & E & _)]] He.
    + assert (Hl1 : forall bc0 q0 u0, vl = VBorrow tb bc0 -> vp_applies q0 bc0 (BShared l u0) -> l <> l1)
        by (intros bc0 q0 u0 -> He0 ->; apply Hf; exact (SCL _ _ _ _ Hpil (IsShrEntry _ _ (HasShrEntry _ _ _ _ _ He0)))).
      inversion HR; subst.
      * left; exists tb, bc, l, u; split; [reflexivity | split; [exact He |]]; left; split; [exact (Hl1 _ _ _ eq_refl He) | reflexivity].
      * inversion He; subst; match goal with HE : ERB _ _ _ _ (BShared _ _) |- _ => inversion HE; subst end.
        -- left; eexists _, _, l, u; split; [reflexivity | split; [constructor |]]; left; split; [| reflexivity].
           eapply Hl1; [reflexivity | constructor].
        -- left; eexists _, _, l0, t; split; [reflexivity | split; [constructor |]]; right; split; reflexivity.
      * inversion He; subst; match goal with HE : ERB _ _ _ _ (BShared l _) |- _ => inversion HE; subst end.
        all: try (left; eexists _, _, l, u; split; [reflexivity | split; [constructor |]]; left; split; [| reflexivity];
                  eapply Hl1; [reflexivity | constructor]).
        all: left; eexists _, _, l0, t; split; [reflexivity | split; [constructor |]]; right; split; reflexivity.
    + exfalso; pose proof (strip_outer_loans_not_borrow vl tb bc Hnbr2 (eq_sym E)) as Hd.
      destruct bc; inversion He; subst; simpl in Hd; try discriminate; apply Bool.andb_true_iff in Hd as [Hd0 Hd1]; discriminate.
    + discriminate E.
  (* Hloan *)
  - intros [va dq] l u Hfp l' HLR.
    destruct Hfp as [y' [Hy' Hd]]; simpl in Hd.
    destruct va as [m x | i | [| r] i].
    1: change (state_get_va (Inframes m x) o' = Some y') in Hy'; reb_loan_case HRB Hy' Hd HLR Hf (Inframes m x) dq.
    1: change (state_get_va (Anon i) o' = Some y') in Hy'; reb_loan_case HRB Hy' Hd HLR Hf (Anon i) dq.
    2: change (state_get_va (InAbs r i) o' = Some y') in Hy'; reb_loan_case HRB Hy' Hd HLR Hf (InAbs r i) dq.
    simpl in Hy'.
    destruct i as [| [| i]]; simpl in Hy'; [| | destruct i; discriminate Hy']; injection Hy' as <-.
    + exfalso; inversion Hd; subst; match goal with H : vp_applies _ _ _ |- _ => inversion H end.
    + inversion Hd; subst.
      * destruct HLR as [[Hl _] | [_ ->]]; [exfalso; exact (Hl eq_refl) |].
        exists fp0, v; split; [exact Hc |].
        right; right; split; [reflexivity | split; [reflexivity | exists v; split; [reflexivity | split; [reflexivity | split; [exact Hnm | exact Hnbr]]]]].
      * exfalso; eapply (strip_outer_loans_no_locs v Hnm Hnbr); eapply VCL; [eassumption | apply IsShrLoan].
  (* Hframes *)
  - intros x b Hg; rewrite state_get_va_root in Hg |- *.
    destruct (HRB (Inframes 0 x) b Hg) as [bl [Hbl HRb]]; exists bl; split; [exact Hbl |].
    left; exists (Inframes 0 x), []; split; [reflexivity | split; [reflexivity | exact HRb]].
  (* Hsym *)
  - intros pil vl pi t' Hl Hr [(va & d & -> & -> & HR) | [(dl & -> & -> & E & Hnm' & _) | (_ & _ & x & _ & E & _)]].
    3: discriminate E.
    + inversion HR; subst; left; split; [reflexivity | intros W HW].
      rewrite write_abs_shift.
      destruct (leaf_cases _ _ _ _ _ Hl Hc) as [[s E] | Hdis].
      * destruct fp0 as [va0 d0]; simpl in E; injection E as <- ->; destruct s as [| [| n' | q] s].
        -- exfalso; rewrite app_nil_r in Hl; discriminate (fp_applies_det _ _ _ _ Hl Hc).
        -- pose proof (fp_applies_below _ _ _ _ _ _ Hc Hl) as Hb; inversion Hb; subst.
           exact (reborrow_shared_inside n l0 l1 v o o' (va, d0) feas Hf Hnb Hnm Hnbr Hc Hrv s t' W ltac:(assumption) HW).
        -- exfalso; pose proof (fp_applies_below _ _ _ _ _ _ Hc Hl) as Hb; inversion Hb.
        -- exfalso; pose proof (fp_applies_below _ _ _ _ _ _ Hc Hl) as Hb; inversion Hb.
      * pose proof (expansion_ty _ _ HW) as Ety.
        destruct (replace_entries_write _ _ _ _ _ _ _ _ _ _ Hrv Hl Ety) as [_ Hrv'].
        apply rt_step; apply (LeReborrowSharedBorrow n l0 l1 v).
        -- intro C; exact (Hf (leaf_write_locs _ _ _ _ _ Hl Ety (expansion_no_locs _ _ HW) C)).
        -- exact Hnb.
        -- exact Hnm.
        -- exact Hnbr.
        -- exists fp0; exact (state_map_disjoint_applies _ _ _ _ _ (fp_disjoint_sym _ _ Hdis) Hc).
        -- exists feas; exact Hrv'.
    + destruct vl as [| | | | | k t0 | k x | tb bc | t0 |]; simpl in E; try discriminate E.
      * destruct x as [| | | | | k2 t0 | k2 y | tb bc | t0 |]; simpl in E; try discriminate E.
        -- exfalso; exact (Hwf _ _ _ _ Hl).
        -- injection E as <-; right; left; exists k; split; [reflexivity | intros W HW].
           rewrite push_in, write_abs01.
           pose proof (fp_applies_below _ _ _ _ _ _ Hc Hl) as Hb; inversion Hb; subst.
           match goal with H : dp_applies dl v (VShrLoan k (VSymbolic _)) |- _ =>
             pose proof (dp_applies_app _ _ _ _ _ H (DPUnloan _ _ _ _ (DPNil _))) as Hd' end.
           pose proof (reborrow_shared_copy n l0 l1 v o o' fp0 feas Hf Hnb Hnm Hnbr Hc Hrv (dl ++ [PiUnloan]) _ W Hd' HW) as H.
           rewrite strip_unloan in H; exact H.
      * injection E as ->; left; split; [reflexivity | intros W HW].
        rewrite write_abs01.
        pose proof (fp_applies_below _ _ _ _ _ _ Hc Hl) as Hb; inversion Hb; subst.
        exact (reborrow_shared_copy n l0 l1 v o o' fp0 feas Hf Hnb Hnm Hnbr Hc Hrv dl _ W ltac:(eassumption) HW).
Qed.

(** * The induction over [le_sharp] *)

Lemma expand_refl o : not_nested o -> expand_case o o.
Proof.
  intro Hwf; apply (expand_roots _ _ eq Hwf).
  - intros va va' x <- Hx; exact Hx.
  - intros va dp l u _; exists va; reflexivity.
  - reflexivity.
  - intros va va' r dp t W <- _ _ _; apply rt_refl.
Qed.

Lemma expand_mono ol or : le_sharp ol or -> loans_wf ol -> expand_case ol or.
Proof.
  intro Hle; induction Hle as [ol or Hle | o | ol om or H1 IH1 H2 IH2]; intro Hwf.
  2: exact (expand_refl _ (loans_wf_not_nested _ Hwf)).
  2:{ intros Hsf p pi pi' vr t Hr Hshape Hex.
      destruct (IH2 (le_sharp_loans_wf _ _ H1 Hwf) (le_sharp_sym_pair_free _ _ H1 Hsf) p pi pi' vr t Hr Hshape Hex)
        as (pim & pim' & vm & um & Hrm & Hshm & Htym & Hokm & [[-> Hrep] | (Hne & Hnim & Hcon)]).
      - assert (Hshm' : vm = VSymbolic t /\ pim' = pim \/ exists l, vm = VShrLoan l (VSymbolic t) /\ pim' = push_backf PiUnloan pim)
          by (destruct Hshm as [[-> ->] | [ll [-> ->]]]; [left; split; reflexivity | right; exists ll; split; reflexivity]).
        destruct (IH1 Hwf Hsf p pim pim' vm t Hrm Hshm' Hex) as (pil & pil' & vl & u & Hrl & Hshl & Hty & Hok & Hc).
        exists pil, pil', vl, u; split; [exact Hrl | split; [exact Hshl | split; [exact Hty | split; [exact Hok |]]]].
        destruct Hc as [[-> Hrepl] | (Hne & Hnil & Hconl)].
        + left; split; [reflexivity | intros W HW]; exact (rt_trans _ _ _ _ _ (Hrepl W HW) (Hrep W HW)).
        + right; split; [exact Hne | split; [exact Hnil | intros W HW Hsh]]; exact (rt_trans _ _ _ _ _ (Hconl W HW Hsh) (Hrep W HW)).
      - assert (HPs : forall x, same_head x um -> shape_ok x) by (intros x Hx; exact (same_head_shape_ok _ _ Hx Hokm)).
        assert (Hhd : forall x y, same_head x y -> same_head y um -> same_head x um) by (intros x y Hxy Hy; exact (same_head_trans _ _ _ Hxy Hy)).
        assert (Hsym : forall v, same_head (VSymbolic (ty_of v)) um -> val_has_no_locs v -> no_bottoms v -> under_loan (fun x => same_head x um) v).
        { intros v HPv _ _; exfalso; apply (same_head_not_sym _ _ _ HPv Htym Hne).
          f_equal; destruct HPv as [Hty' _]; simpl in Hty'; rewrite Hty'; exact Htym. }
        assert (Hb0 : under_loan (fun x => same_head x um) vm)
          by (destruct Hshm as [[-> _] | [ll [-> _]]]; [left; apply same_head_refl | right; exists ll, um; split; [reflexivity | apply same_head_refl]]).
        destruct (read_shape_mono ol om (fun x => same_head x um) p vm HPs Hhd Hsym H1 Hwf (ex_intro _ pim Hrm) Hb0) as [wl [[pil Hrl] Hb]].
        assert (Hu : forall u pil', same_head u um ->
                  ty_of u = t /\ shape_ok u /\
                  (u = VSymbolic t /\ (forall W, expansion t W -> le_sharp (state_write pil' ol W) (state_write pi' or W))
                   \/ u <> VSymbolic t /\ (forall t', u <> VIgnored t') /\
                      (forall W, expansion t W -> same_head u W -> le_sharp ol (state_write pi' or W)))).
        { intros u pil' Hsh; split; [rewrite (proj1 Hsh); exact Htym | split; [exact (same_head_shape_ok _ _ Hsh Hokm) |]].
          right; split; [exact (same_head_not_sym _ _ _ Hsh Htym Hne) | split].
          - intros t' ->; destruct Hsh as [_ Hh]; destruct um; simpl in Hh; try contradiction; exact (Hnim _ eq_refl).
          - intros W HW HshW; exact (rt_trans _ _ _ _ _ H1 (Hcon W HW (same_head_trans _ _ _ (same_head_sym _ _ Hsh) HshW))). }
        destruct Hb as [Hsh | [ll [u' [-> Hsh]]]].
        + exists pil, pil, wl, wl; split; [exact Hrl | split; [left; split; reflexivity | exact (Hu _ _ Hsh)]].
        + exists pil, (push_backf PiUnloan pil), (VShrLoan ll u'), u'.
          split; [exact Hrl | split; [right; exists ll; split; reflexivity | exact (Hu _ _ Hsh)]]. }
  pose proof (loans_wf_not_nested _ Hwf) as Hn.
  destruct Hle as [frame v anons' abs' a Hta | fp v ov os Hfp Hup Hnl Hnb Hni Hnp | fp ov ob v Hfp Hup Hol Hin Hnp | [va [d q]] l v o o' Hna Hnbv Hbe Hue
                  | frame anons' abs_tl a0 a1 a Hm | l0 l1 [va [d q]] v ob0 ob1 Hf Hb Hup | o o' fp l v Hin Hgb Hnc
                  | k l0 l1 v o o' Hf Hnb Hnm Hnbr Hc Hrep | frame anons' abs1 abs2 Hp | frame anons' a a' abs_tl Hp
                  | frame anons1 anons2 abs' Hp | frame anons' abs_tl a l t Hcov | frame anons' abs'
                  | t o | t bc o Had | o l v Hc | l0 l1 o Hpre Hf].
  - exact (expand_case_LeToAbs _ _ _ _ _ Hta Hn).
  - exact (expand_case_LeToSymbolic _ _ _ _ Hn Hfp Hup Hnl Hnb Hni Hnp).
  - apply state_updates_write in Hup as [_ ->]; exact (expand_case_LeMoveValue _ _ _ Hn Hfp Hol Hin Hnp).
  - exact (expand_case_LeMoveEntry _ _ _ _ _ _ _ Hn Hna Hnbv Hbe Hue).
  - exact (expand_case_LeMergeAbs _ _ _ _ _ _ Hm Hn).
  - exact (expand_case_LeReborrowMutBorrow _ _ _ _ _ _ _ _ Hn Hf Hb Hup).
  - inversion Hgb as [fp' w1 o0 w0 o0' Hnabs Hfp Hup | w0 e FR an abs_hd a_hd a_tl abs_tl Hnl]; subst.
    + apply state_updates_write in Hup as [_ ->]; exact (expand_case_end_loan_in_place _ _ _ _ Hn Hin Hfp Hnabs Hnc).
    + exact (expand_case_end_loan_abs _ _ _ _ _ _ _ _ Hn Hnl Hnc).
  - exact (expand_case_LeReborrowSharedBorrow _ _ _ _ _ _ Hn Hf Hnb Hnm Hnbr Hc Hrep).
  - exact (expand_case_LePermAbs _ _ _ _ Hp Hn).
  - exact (expand_case_LePermInAbs _ _ _ _ _ Hp Hn).
  - exact (expand_case_LePermAnons _ _ _ _ Hp Hn).
  - exact (expand_case_LeAbsDropCoveredBorrow _ _ _ _ _ _ Hn Hcov).
  - exact (expand_case_LeEmptyAbs _ _ _ Hn).
  - exact (expand_case_LeAnonValue _ _ Hn).
  - exact (expand_case_LeAnonDead _ _ _ Hn Had).
  - exact (expand_case_LeFreshSharedBorrow _ _ _ Hn Hc).
  - exact (expand_case_LeRename _ _ _ Hn Hpre Hf).
Qed.

(** The concrete side of a symbolic match either still holds the symbolic
    sum and splits in parallel, or already holds one injection, so only
    that branch runs; [o0] (resp. [o1]) is the right state with the
    matching injection written in, which the concrete state refines. *)
Lemma match_symbolic_mono ol or o0 o1 p pi pi' v l t0 t1 :
  le_sharp ol or -> loans_wf ol -> sym_pair_free ol ->
  read_at or p MImm pi v ->
  v = VSymbolic (TSum t0 t1) /\ pi' = pi \/
  v = VShrLoan l (VSymbolic (TSum t0 t1)) /\ pi' = push_backf PiUnloan pi ->
  state_updates pi' or (VLeft (sym_of t0) t1) o0 ->
  state_updates pi' or (VRight t0 (sym_of t1)) o1 ->
  (exists pil pil' vl ll o0l o1l,
     read_at ol p MImm pil vl /\
     (vl = VSymbolic (TSum t0 t1) /\ pil' = pil \/
      vl = VShrLoan ll (VSymbolic (TSum t0 t1)) /\ pil' = push_backf PiUnloan pil) /\
     state_updates pil' ol (VLeft (sym_of t0) t1) o0l /\ le_sharp o0l o0 /\
     state_updates pil' ol (VRight t0 (sym_of t1)) o1l /\ le_sharp o1l o1) \/
  (exists wl, read ol p MImm wl /\ match_branch (fun u => VLeft u t1) wl /\ le_sharp ol o0) \/
  (exists wl, read ol p MImm wl /\ match_branch (VRight t0) wl /\ le_sharp ol o1).
Proof.
  intros Hle Hwf Hsf Hr Hshape Hup0 Hup1.
  apply state_updates_write in Hup0 as [_ ->]; apply state_updates_write in Hup1 as [_ ->].
  assert (Hshape' : v = VSymbolic (TSum t0 t1) /\ pi' = pi \/
                    exists l', v = VShrLoan l' (VSymbolic (TSum t0 t1)) /\ pi' = push_backf PiUnloan pi)
    by (destruct Hshape as [H | H]; [left; exact H | right; exists l; exact H]).
  destruct (expand_mono ol or Hle Hwf Hsf p pi pi' v (TSum t0 t1) Hr Hshape' (ex_intro _ _ (ExpLeft t0 t1)))
    as (pil & pil' & vl & u & Hrl & Hshl & Hty & Hok & [[-> Hrep] | (Hne & Hni & Hcon)]).
  - left.
    assert (Hs : fp_applies pil' ol (VSymbolic (TSum t0 t1))).
    { destruct Hshl as [[-> ->] | [ll [-> ->]]]; [exact (proj2 Hrl) | exact (fp_applies_push _ _ _ _ _ (proj2 Hrl) (DPUnloan _ _ _ _ (DPNil _)))]. }
    assert (Hw : forall W, expansion (TSum t0 t1) W -> state_updates pil' ol W (state_write pil' ol W))
      by (intros W HW; apply state_updates_write; split; [exists (VSymbolic (TSum t0 t1)); split; [exact Hs | exact (expansion_ty _ _ HW)] | reflexivity]).
    destruct Hshl as [[-> ->] | [ll [-> ->]]].
    + exists pil, pil, (VSymbolic (TSum t0 t1)), 0, (state_write pil ol (VLeft (sym_of t0) t1)), (state_write pil ol (VRight t0 (sym_of t1))).
      split; [exact Hrl | split; [left; split; reflexivity |]].
      split; [exact (Hw _ (ExpLeft t0 t1)) | split; [exact (Hrep _ (ExpLeft t0 t1)) |]].
      split; [exact (Hw _ (ExpRight t0 t1)) | exact (Hrep _ (ExpRight t0 t1))].
    + exists pil, (push_backf PiUnloan pil), (VShrLoan ll (VSymbolic (TSum t0 t1))), ll,
        (state_write (push_backf PiUnloan pil) ol (VLeft (sym_of t0) t1)), (state_write (push_backf PiUnloan pil) ol (VRight t0 (sym_of t1))).
      split; [exact Hrl | split; [right; split; reflexivity |]].
      split; [exact (Hw _ (ExpLeft t0 t1)) | split; [exact (Hrep _ (ExpLeft t0 t1)) |]].
      split; [exact (Hw _ (ExpRight t0 t1)) | exact (Hrep _ (ExpRight t0 t1))].
  - right.
    assert (Hbr : forall C : val -> val, (exists x, u = C x) -> match_branch C vl)
      by (intros C Hu; destruct Hshl as [[-> _] | [ll [-> _]]]; [left; exact Hu | right; exists ll, u; split; [reflexivity | exact Hu]]).
    destruct u as [| | x t1' | t0' x | | | | | t' | t'']; simpl in Hok; try contradiction; simpl in Hty; try discriminate Hty.
    + injection Hty as Ex ->; left; exists vl; split; [exists pil; exact Hrl |].
      split; [apply Hbr; exists x; reflexivity |].
      refine (Hcon _ (ExpLeft t0 t1) _); split; [simpl; rewrite Ex, ty_of_sym_of; reflexivity | simpl; exact I].
    + injection Hty as -> Ex; right; exists vl; split; [exists pil; exact Hrl |].
      split; [apply Hbr; exists x; reflexivity |].
      refine (Hcon _ (ExpRight t0 t1) _); split; [simpl; rewrite Ex, ty_of_sym_of; reflexivity | simpl; exact I].
    + exfalso; apply Hne; rewrite Hty; reflexivity.
    + exfalso; exact (Hni _ eq_refl).
Qed.
