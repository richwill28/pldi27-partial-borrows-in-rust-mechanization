(*! A shared borrow on the right of [le_sharp] is answered by one on the
    left, its entry seated in the reference the top frame holds.  The
    statement is over states with that frame pushed, so a borrow reads from
    frame 1 ([read1]) and seats its entry in frame 0 ([shr_seat]); the
    induction runs over the refinement of the pushed states, one lemma per
    refinement rule, as vanilla's [shr_borrow_mono]
    (proofs/vanilla/simulation/AssignRefinement.v). *)

From Stdlib Require Import List Relations.Relation_Operators Permutation Lia PeanoNat.
Require Import Mechanization.semantics.views.combined.PlusSemantics.
Require Import Mechanization.semantics.common.data.Base Mechanization.proofs.common.lib Mechanization.proofs.common.operations.CommonOperations.
Require Import Mechanization.proofs.views.spec.StateWF.
Require Import Mechanization.proofs.views.common.operations.ViewsOperations.
Require Import Mechanization.proofs.views.symbolic.operations.ValueOperations.
Require Import Mechanization.proofs.views.combined.PlusSemantics.
Require Import Mechanization.proofs.views.combined.LeVarPred.
Require Import Mechanization.proofs.views.combined.Relocation.
Require Import Mechanization.proofs.views.combined.Relabel.
Require Import Mechanization.proofs.views.combined.FreshLabel.
Require Import Mechanization.proofs.views.invariants.StateLabels.
Require Import Mechanization.proofs.views.invariants.RefsFit.
Require Import Mechanization.proofs.views.invariants.TypingEval.
Require Import Mechanization.proofs.views.invariants.VanillaWF.
Require Import Mechanization.proofs.views.invariants.LabelsTyped.
Require Import Mechanization.proofs.views.simulation.MatchRefinement.
Require Import Mechanization.proofs.views.simulation.SymExpansion.
Require Import Mechanization.proofs.views.simulation.Mint.
Import ListNotations.

Notation hp := (Inframes 0 InVar, @nil dp_segment).

(** * The top frame holds no shared loan

    So a read that starts at frame 1 never enters frame 0. *)

Definition top_noshr (o : state) : Prop := forall x dp l u, ~ fp_applies (Inframes 0 x, dp) o (VShrLoan l u).

Lemma map_loan_above dp seg s f v l u :
  dp_applies dp (val_map (dp ++ seg :: s) f v) (VShrLoan l u) -> exists u', dp_applies dp v (VShrLoan l u').
Proof.
  revert v; induction dp as [| a dp IH]; intros v H; simpl in H.
  - assert (E : val_map (seg :: s) f v = VShrLoan l u) by (inversion H; reflexivity).
    destruct seg as [| n | q]; [| destruct n as [| [| n]] |]; destruct v; simpl in E; try discriminate;
      injection E; intros; subst; eexists; constructor.
  - destruct a as [| n | q]; [| destruct n as [| [| n]] |]; destruct v; simpl in H; try (exists u; exact H);
      try (inversion H; subst; destruct (IH _ ltac:(eassumption)) as [u' Hu']; exists u'; constructor; exact Hu').
    inversion H as [| | | | | | t' bc' q' l' a' ? ? He Hd]; subst.
    unfold content_map in He; destruct (content_upd_same _ _ _ _ He) as [b0 [Hb0 E]].
    destruct b0 as [l0 a0 | l0 a0 | k0]; simpl in E; try discriminate; injection E as E1 E2; subst l'; rewrite E2 in Hd.
    destruct (IH _ Hd) as [u' Hu']; exists u'; eapply DPUnbor; [exact Hb0 | exact Hu'].
Qed.

Lemma top_noshr_map fp f o u0 :
  top_noshr o -> fp_applies fp o u0 -> (forall x, fst fp = Inframes 0 x -> ~ has_shr_loan (f u0)) -> top_noshr (state_map fp f o).
Proof.
  intros H Hu Hf x dp l u Hc; destruct fp as [va d]; cbn [fst snd] in Hf.
  destruct Hu as [r [Hr Hdu]]; destruct Hc as [r' [Hr' Hdc]]; cbn [fst snd] in Hr, Hdu, Hr', Hdc.
  destruct (val_addr_eq_dec va (Inframes 0 x)) as [-> | Hne].
  - rewrite (state_map_get_same _ _ _ _ _ Hr) in Hr'; injection Hr' as <-.
    destruct (dp_cases d dp) as [[s' ->] | [(seg & s' & ->) | Hdis]].
    + apply (Hf x eq_refl); exists s', l, u; exact (val_map_below _ _ _ _ _ _ Hdu Hdc).
    + destruct (map_loan_above _ _ _ _ _ _ _ Hdc) as [u' Hu']; exact (H x dp l u' (ex_intro _ r (conj Hr Hu'))).
    + apply (H x dp l u); exists r; split; [exact Hr |].
      pose proof (val_map_disjoint_applies _ _ (fun _ => u0) _ _ Hdis Hdc) as Hz.
      rewrite val_map_comp in Hz; change (dp_applies dp (val_set d r u0) (VShrLoan l u)) in Hz.
      rewrite (val_set_self _ _ _ Hdu) in Hz; exact Hz.
  - rewrite (state_map_get_other (va, d) (Inframes 0 x) o f (fun E => Hne (eq_sym E))) in Hr'.
    exact (H x dp l u (ex_intro _ r' (conj Hr' Hdc))).
Qed.

Lemma top_noshr_frames o o' : frames o' = frames o -> top_noshr o -> top_noshr o'.
Proof. intros E H x dp l u Hc; exact (H x dp l u (frames_same _ _ _ _ _ _ E Hc)). Qed.

Lemma noshr_relabel_node q l u : has_shr_loan (relabel_node q l u) -> has_shr_loan u.
Proof.
  intros (dp & l' & w & Hd); destruct dp as [| seg s].
  - assert (E : relabel_node q l u = VShrLoan l' w) by (inversion Hd; reflexivity).
    destruct u; simpl in E; try discriminate; injection E as -> ->; exists [], l', w; constructor.
  - exists (seg :: s), l', w; exact (proj1 (relabel_node_applies_any _ _ _ _ _ _) Hd).
Qed.

Lemma upd_node_back q h t bc seg s w :
  (forall b l a, vp_applies q bc b -> h b = BMut l a -> exists l', b = BMut l' a) ->
  dp_applies (seg :: s) (VBorrow t (content_upd q h bc)) w -> dp_applies (seg :: s) (VBorrow t bc) w.
Proof.
  intros Hh Hd; inversion Hd as [| | | | | | t' bc' q' l a ? ? He Hs]; subst.
  destruct (viewpoint_eq_dec q' q) as [-> | Hne].
  - destruct (content_upd_same _ _ _ _ He) as [b0 [Hb0 E]]; destruct (Hh _ _ _ Hb0 (eq_sym E)) as [l' ->].
    eapply DPUnbor; [exact Hb0 | exact Hs].
  - eapply DPUnbor; [exact (content_upd_back _ _ _ _ _ Hne He) | exact Hs].
Qed.

Lemma noshr_kill_node q k u : has_shr_loan (kill_node q k u) -> has_shr_loan u.
Proof.
  intros (dp & l' & w & Hd); exists dp, l', w; destruct u; try exact Hd; destruct dp as [| seg s]; [inversion Hd |].
  refine (upd_node_back q (fun _ => BDead k) _ _ _ _ _ _ Hd); intros ? ? ? _ E; discriminate E.
Qed.

Lemma top_noshr_relabel_node fea o b :
  top_noshr o -> fea_applies fea o b -> forall l, top_noshr (state_map (fea_path fea) (relabel_node (fea_vp fea) l) o).
Proof.
  intros H Hb l; destruct (fea_applies_inv _ _ _ Hb) as (t & bc & Hp & _).
  apply (top_noshr_map _ _ _ _ H Hp); intros x Ex Hs; apply noshr_relabel_node in Hs as (dp & l' & w & Hd).
  destruct fea as [va [d q]]; simpl in Ex, Hp; subst va.
  exact (H x (d ++ dp) l' w (fp_applies_app _ _ _ _ _ Hp Hd)).
Qed.

Lemma top_noshr_replace feas olds news o o' :
  replace_entries_at feas olds news o o' -> Forall2 (fun b b' => exists l, b' = set_label l b) olds news -> top_noshr o -> top_noshr o'.
Proof.
  induction 1 as [o | feas bs bs' fea b b' o o' o'' Hr IH Hfa Hup]; intros HF H; [exact H |].
  inversion HF as [| ? ? ? ? [l ->] HF']; subst.
  apply (state_updates_entry_label _ _ _ _ _ Hfa) in Hup; subst o''.
  exact (top_noshr_relabel_node _ _ _ (IH HF' H) Hfa l).
Qed.

Lemma le1_top_noshr o o' : le1 o o' -> top_noshr o -> top_noshr o'.
Proof.
  intros Hle H; destruct Hle as [frame v anons' abs' a Hta | fp v ov os Hfp Hup Hnl Hnb Hni Hnp | fp ov ob v Hfp Hup Hol Hin Hnp | fea l v o o' Hna Hnbv Hbe Hue
                  | frame anons' abs_tl a0 a1 a Hm | l0 l1 fea v ob0 ob1 Hf Hb Hup | o o' fp l v Hin Hgb Hnc
                  | k l0 l1 v o o' Hf Hnb Hnm Hnbr Hc [feas Hrep] | frame anons' abs1 abs2 Hp | frame anons' a a' abs_tl Hp
                  | frame anons1 anons2 abs' Hp | frame anons' abs_tl a l t Hcov | frame anons' abs'
                  | t o | t bc o Had | o l v Hc | l0 l1 o Hpre Hf]; try (apply (top_noshr_frames _ _ eq_refl H); fail).
  - apply state_updates_write in Hup as [_ ->]; apply (top_noshr_map _ _ _ _ H Hfp).
    intros x _ (dp & l & u & Hd); inversion Hd.
  - apply (top_noshr_frames _ ob eq_refl); apply state_updates_write in Hup as [_ ->]; apply (top_noshr_map _ _ _ _ H Hfp).
    intros x _ (dp & l & u & Hd); inversion Hd.
  - apply (top_noshr_frames _ o' eq_refl); apply (state_updates_entry_kill _ _ _ _ _ Hbe eq_refl) in Hue; subst o'.
    destruct (fea_applies_inv _ _ _ Hbe) as (t & bc & Hp & _); apply (top_noshr_map _ _ _ _ H Hp).
    intros x Ex Hs; apply noshr_kill_node in Hs as (dp & l' & w & Hd).
    destruct fea as [va [d q]]; simpl in Ex, Hp; subst va; exact (H x (d ++ dp) l' w (fp_applies_app _ _ _ _ _ Hp Hd)).
  - apply (top_noshr_frames _ ob1 eq_refl); apply (state_updates_entry_label _ _ _ _ _ Hb) in Hup; subst ob1.
    exact (top_noshr_relabel_node _ _ _ H Hb l1).
  - inversion Hgb as [fp' w1 o0 w0 o0' Hni Hfp Hu | w0 e FR an abs_hd a_hd a_tl abs_tl Hnl]; subst; [| exact (top_noshr_frames _ _ eq_refl H)].
    apply state_updates_write in Hu as [_ ->]; apply (top_noshr_map _ _ _ _ H Hfp).
    intros x Ex _; destruct fp as [va d]; simpl in Ex; subst va; exact (H x d l v Hfp).
  - apply (top_noshr_frames _ o' eq_refl); refine (top_noshr_replace _ _ _ _ _ Hrep _ H).
    clear; induction k; simpl; constructor; [exists l1; reflexivity | exact IHk].
  - intros x dp l u Hc; apply (fp_applies_relabel l0 l1) in Hc; rewrite relabel_state_invol in Hc.
    exact (H x dp _ _ Hc).
Qed.

(** The invariants the shared case reads. *)
Definition swf (o : state) : Prop := loans_wf o /\ ignored_wf o /\ abs_locs_wf o /\ sym_pair_free o /\ top_noshr o.

Lemma le1_swf o o' : le1 o o' -> swf o -> swf o'.
Proof.
  intros H (H1 & H2 & H3 & H4 & H5); split; [exact (le1_loans_wf _ _ H H1) |].
  split; [exact (le1_ignored_wf _ _ H H2) |]; split; [exact (le1_abs_locs_wf _ _ H H3) |].
  split; [exact (le1_sym_pair_free _ _ H H4) | exact (le1_top_noshr _ _ H H5)].
Qed.

Lemma le_sharp_swf o o' : le_sharp o o' -> swf o -> swf o'.
Proof. induction 1 as [o o' H | o | o1 o2 o3 _ IH1 _ IH2]; [exact (le1_swf _ _ H) | exact (fun H => H) | intro H; exact (IH2 (IH1 H))]. Qed.

(** * Borrowing from frame 1 into frame 0 *)

Definition read1 (o : state) (p : place) (pi : full_path) (v : val) : Prop :=
  exists bigv, state_get_va (Inframes 1 (snd p)) o = Some bigv /\
    place_address_aux o (Inframes 1 (snd p), []) bigv (fst p) MImm pi /\ fp_applies pi o v.

Definition shr_seat (q : viewpoint) (p : place) (o : state) (l : loc) (o' : state) : Prop :=
  exists pi v om t bc,
    read1 o p pi v /\ no_bottoms v /\ no_mut_loans v /\ shr_borrow_at pi v o l om /\
    fp_applies hp om (VBorrow t bc) /\ vp_applies q bc (BDead TShr) /\
    o' = state_write hp om (VBorrow t (seat q (BShared l (ty_of v)) bc)).

Definition shr_case (A B : state) : Prop :=
  swf A -> forall q p l B', shr_seat q p B l B' -> exists l' A', shr_seat q p A l' A' /\ le_sharp A' B'.

(** * The right's fresh label may be taken fresh on the left too

    A label the right mints is renamed to one fresh on both sides by
    [LeRename]; a per-rule lemma ([shr_case']) then sees the right's label
    fresh in the left state whenever it is fresh in the right one. *)

Definition shr_case' (A B : state) : Prop :=
  swf A -> forall q p l B', shr_seat q p B l B' -> (~ state_contains_loc l B -> ~ state_contains_loc l A) ->
  exists l' A', shr_seat q p A l' A' /\ le_sharp A' B'.

Definition top_frame (va : val_addr) : Prop := exists x, va = Inframes 0 x.

Lemma pa_not_top o pi v pc k pi' :
  top_noshr o -> place_address_aux o pi v pc k pi' -> ~ top_frame (fst pi) -> ~ top_frame (fst pi').
Proof.
  intros H0 Hpa; induction Hpa as [o pi v k | o pi v t p k pi' H IH | o pi v t p k pi' H IH | o pi v0 v1 p k pi' H IH
                 | o pi v0 v1 p k pi' H IH | o pi v p l pi' Hp H IH | o pi t bc q l v p k pi' He Hk H IH
                 | o pi pi' t bc q l u v p pi'' He Hv H IH]; intro Hn; auto.
  apply IH; [exact H0 |]; destruct pi' as [va d]; intros (x & Ex); simpl in Ex; subst va; exact (H0 x d l v Hv).
Qed.

Lemma read1_not_top o p pi v : top_noshr o -> read1 o p pi v -> ~ top_frame (fst pi).
Proof. intros H0 (bigv & _ & Hpa & _); apply (pa_not_top _ _ _ _ _ _ H0 Hpa); intros (x & E); discriminate E. Qed.

Lemma not_top_disjoint pi : ~ top_frame (fst pi) -> fp_disjoint hp pi.
Proof. destruct pi as [va d]; intros Hn [[E _] | [E _]]; cbn [fst] in E; apply Hn; exists InVar; [symmetry |]; exact E. Qed.

Lemma scl_push_abs x C o :
  state_contains_loc x (push_abs C o) -> state_contains_loc x o \/ exists e, In e C /\ val_contains_loc x e.
Proof.
  intro Hc; inversion Hc as [? [va d] v ? [b [Hg Hd]] Hb]; subst; cbn [fst snd] in Hg, Hd.
  destruct va as [n y | i | [| r] i].
  - left; refine (SCL _ (Inframes n y, d) _ _ _ Hb); exists b; split; [exact Hg | exact Hd].
  - left; refine (SCL _ (Anon i, d) _ _ _ Hb); exists b; split; [exact Hg | exact Hd].
  - right; exists b; split; [exact (nth_error_In _ _ Hg) | exact (VCL _ _ _ _ Hd Hb)].
  - left; refine (SCL _ (InAbs r i, d) _ _ _ Hb); exists b; split; [exact Hg | exact Hd].
Qed.

Lemma seat_relabel q p B l l' B' :
  top_noshr B -> shr_seat q p B l B' -> ~ state_contains_loc l B -> ~ state_contains_loc l' B -> l <> l' ->
  shr_seat q p B l' (relabel_state l l' B') /\ le1 (relabel_state l l' B') B'.
Proof.
  intros Hfr (pi & v & om & t & bc & Hr & Hnb & Hnm & Hs & Hh & Hq & ->) Hl Hl' Hne.
  pose proof (read1_not_top _ _ _ _ Hfr Hr) as Hnt.
  pose proof Hr as (bigv & Hg & Hpa & Hv).
  assert (Hvr : relabel_val l l' v = v)
    by (apply relabel_val_absent; intro C; [exact (Hl (fp_applies_locs _ _ _ _ Hv C)) | exact (Hl' (fp_applies_locs _ _ _ _ Hv C))]).
  assert (HB : relabel_state l l' B = B) by exact (relabel_state_absent _ _ _ Hl Hl').
  assert (Erl : ren l l' l = l') by (unfold ren; rewrite Nat.eqb_refl; reflexivity).
  (* the borrow, the labels it brings in, and the loan it mints after relabelling *)
  assert (Hom : (forall x, state_contains_loc x om -> state_contains_loc x B \/ x = l) /\
                shr_borrow_at pi v B l' (relabel_state l l' om) /\
                exists fp, fp_applies fp (relabel_state l l' om) (VShrLoan l' (match fp with (InAbs _ _, _) => sym_of (ty_of v) | _ => v end)) /\
                  ~ top_frame (fst fp)).
  { inversion Hs as [pi0 l0 v0 o0 | pi0 v0 l0 o0 o1 Hna Hnl Hfr' Hu | pi0 v0 l0 o0 r i dp2 lk vk Ea Hnl Hfr' Ed Hlk]; subst.
    - exfalso; exact (Hl (fp_applies_locs _ _ _ _ Hv (VCL _ [] _ _ (DPNil _) (IsShrLoan _ _)))).
    - apply state_updates_write in Hu as [[u [Hu Ht]] ->].
      assert (ER : relabel_state l l' (state_write pi B (VShrLoan l v)) = state_write pi B (VShrLoan l' v))
        by (rewrite state_write_relabel, HB; simpl; rewrite Erl, Hvr; reflexivity).
      rewrite ER; split; [| split].
      + intros x Hc.
        destruct (state_updates_locs _ _ _ _ _ (proj2 (state_updates_write _ _ _ _) (conj (ex_intro _ u (conj Hu Ht)) eq_refl)) Hc) as [C | C];
          [left; exact C |].
        apply vcl_shr_loan in C as [-> | C]; [right; reflexivity | left; exact (fp_applies_locs _ _ _ _ Hv C)].
      + apply ShrBorrowWrap; [exact Hna | exact Hnl | exact Hl' | apply state_updates_write; split; [exists u; split; [exact Hu | exact Ht] | reflexivity]].
      + exists pi; split; [| exact Hnt].
        destruct pi as [[n y | i | r i] d]; [| | exfalso; exact (Hna r i eq_refl)];
          exact (state_map_applies _ _ _ (fun _ => VShrLoan l' v) Hu).
    - destruct pi as [va d]; simpl in Ea; subst va.
      assert (Hlk' : state_contains_loc lk B) by exact (SCL _ _ _ _ Hlk (IsShrLoan _ _)).
      assert (Hlkr : ren l l' lk = lk) by (apply ren_absent; intros ->; [exact (Hl Hlk') | exact (Hl' Hlk')]).
      rewrite push_abs_relabel, HB; simpl; rewrite Hlkr, Erl, relabel_sym; split; [| split].
      + intros x Hc; destruct (scl_push_abs _ _ _ Hc) as [C | (e & [<- | [<- | []]] & C)]; [left; exact C | |].
        * left; apply vcl_borrow in C as (q' & b & He & C); inversion He; subst; simpl in C; subst x; exact Hlk'.
        * apply vcl_shr_loan in C as [-> | C]; [right; reflexivity | exfalso; exact (sym_of_no_locs _ _ C)].
      + exact (ShrBorrowAbs (InAbs r i, d) v l' B r i dp2 lk vk eq_refl Hnl Hl' Ed Hlk).
      + exists (InAbs 0 1, []); split; [exists (VShrLoan l' (sym_of (ty_of v))); split; [reflexivity | constructor] | intros (y & E); discriminate E]. }
  destruct Hom as (Hlocs & Hs' & fp & Hfp & Hfpt).
  assert (Hty : forall l0, ty_of (VBorrow t (seat q (BShared l0 (ty_of v)) bc)) = ty_of (VBorrow t bc))
    by (intro l0; simpl; rewrite (view_of_seat q TShr (BShared l0 (ty_of v)) bc Hq eq_refl); reflexivity).
  split.
  - exists pi, v, (relabel_state l l' om), t, (relabel_content l l' bc).
    split; [exact Hr |]; split; [exact Hnb |]; split; [exact Hnm |]; split; [exact Hs' |].
    split; [exact (fp_applies_relabel _ _ _ _ _ Hh) |]; split; [exact (vp_relabel _ _ _ _ _ Hq) |].
    rewrite state_write_relabel, relabel_borrow; f_equal; f_equal; unfold seat; rewrite relabel_content_upd; simpl; rewrite Erl; reflexivity.
  - set (B0 := state_write hp om (VBorrow t (seat q (BShared l (ty_of v)) bc))).
    assert (E : B0 = relabel_state l' l (relabel_state l l' B0)) by (rewrite relabel_state_sym, relabel_state_invol; reflexivity).
    assert (H : le1 (relabel_state l l' B0) (relabel_state l' l (relabel_state l l' B0))).
    { apply LeRename.
      + left; refine (SCSL _ _ fp _ _ (IsShrLoan_ _ _)).
        unfold B0; rewrite state_write_relabel; apply state_map_disjoint_applies; [exact (not_top_disjoint _ Hfpt) | exact Hfp].
      + rewrite scl_relabel, Erl; intro Hc.
        assert (Hu : state_updates hp om (VBorrow t (seat q (BShared l (ty_of v)) bc)) B0)
          by (apply state_updates_write; split; [exists (VBorrow t bc); split; [exact Hh | apply Hty] | reflexivity]).
        destruct (state_updates_locs _ _ _ _ _ Hu Hc) as [C | C].
        * destruct (Hlocs _ C) as [C' | C']; [exact (Hl' C') | exact (Hne (eq_sym C'))].
        * apply vcl_borrow in C as (q' & b & He & C).
          destruct (viewpoint_eq_dec q' q) as [-> | Hneq].
          -- destruct (content_upd_same _ _ _ _ He) as [b0 [_ ->]]; simpl in C; exact (Hne (eq_sym C)).
          -- destruct (Hlocs _ (fp_applies_locs _ _ _ _ Hh (entry_contains_in _ _ _ _ _ (content_upd_back _ _ _ _ _ Hneq He) C))) as [C' | C'];
               [exact (Hl' C') | exact (Hne (eq_sym C'))]. }
    rewrite <- E in H; exact H.
Qed.

Lemma shr_borrow_label pi v o l o' : shr_borrow_at pi v o l o' -> ~ state_contains_loc l o \/ exists x, v = VShrLoan l x.
Proof.
  destruct 1 as [pi l0 v0 o | pi v l o o' _ _ Hfr _ | pi v l o r i dp2 lk vk _ _ Hfr _ _];
    [right; exists v0; reflexivity | left; exact Hfr | left; exact Hfr].
Qed.

Lemma shr_case_of A B : (swf A -> top_noshr B) -> shr_case' A B -> shr_case A B.
Proof.
  intros HB H Hw q p l B' Hs.
  pose proof Hs as (pi & v & om & t & bc & Hr & _ & _ & Hsb & _).
  destruct (shr_borrow_label _ _ _ _ _ Hsb) as [Hf | [x ->]].
  - destruct (fresh_label [A; B] l) as (l' & Hgt & Hfr).
    destruct (seat_relabel _ _ _ _ _ _ (HB Hw) Hs Hf (Hfr B (or_intror (or_introl eq_refl))) ltac:(lia)) as [Hs' Hle1].
    destruct (H Hw _ _ _ _ Hs' (fun _ => Hfr A (or_introl eq_refl))) as (l'' & A' & Ha & Hle).
    exists l'', A'; split; [exact Ha | exact (rt_trans _ _ _ _ _ Hle (rt_step _ _ _ _ Hle1))].
  - apply (H Hw _ _ _ _ Hs); intro C; exfalso; apply C.
    destruct Hr as (bigv & _ & _ & Hv); exact (SCL _ _ _ _ Hv (IsShrLoan _ _)).
Qed.

(** * The left wraps where the right mints through an abstraction

    The right reads [v] below the loan [lk] of an abstraction element and
    mints an abstraction [[shared borrow of lk; loan l of sym_of v]]; the
    left holds [lk]'s loan outside the abstractions and wraps [v] in place.
    The left's borrow of [l] is retargeted to a fresh [m]
    ([LeReborrowSharedBorrow]), the borrow of [l] left in that abstraction
    is covered by a fresh borrow of [lk] and dropped, the loan [l] ends
    inside [lk], and [m]'s copy is symbolized and renamed [l]. *)

Lemma write_hp_push_abs C X W : state_write hp (push_abs C X) W = push_abs C (state_write hp X W).
Proof. destruct X as [[| f fr] an ab]; reflexivity. Qed.

Lemma hp_nonabs r i : Inframes 0 InVar <> InAbs r i.
Proof. discriminate. Qed.

Lemma get_push_abs_nonabs va C X : (forall r i, va <> InAbs r i) -> state_get_va va (push_abs C X) = state_get_va va X.
Proof. destruct va as [n x | i | r i]; intro H; [reflexivity | reflexivity | exfalso; exact (H r i eq_refl)]. Qed.

Lemma fp_push_abs_nonabs va d C X v : (forall r i, va <> InAbs r i) -> fp_applies (va, d) (push_abs C X) v <-> fp_applies (va, d) X v.
Proof. intro H; unfold fp_applies; simpl; rewrite (get_push_abs_nonabs _ _ _ H); reflexivity. Qed.

Lemma write_push_abs_nonabs va d C X w :
  (forall r i, va <> InAbs r i) -> state_write (va, d) (push_abs C X) w = push_abs C (state_write (va, d) X w).
Proof.
  intro H; destruct X as [fr an ab]; destruct va as [n x | i | r i]; [| | exfalso; exact (H r i eq_refl)];
    unfold state_write, state_map; simpl; [destruct (nth_error fr n) | destruct (nth_error an i)]; reflexivity.
Qed.

Lemma hold_locs A t bc q b x :
  fp_applies hp A (VBorrow t bc) -> state_contains_loc x (state_write hp A (VBorrow t (seat q b bc))) ->
  vp_applies q bc (BDead TShr) -> entry_mode b = TShr ->
  state_contains_loc x A \/ entry_contains_loc x b.
Proof.
  intros Hh Hc Hq Hm.
  assert (Hu : state_updates hp A (VBorrow t (seat q b bc)) (state_write hp A (VBorrow t (seat q b bc))))
    by (apply state_updates_write; split; [exists (VBorrow t bc); split; [exact Hh | simpl; rewrite (view_of_seat q TShr b bc Hq Hm); reflexivity] | reflexivity]).
  destruct (state_updates_locs _ _ _ _ _ Hu Hc) as [C | C]; [left; exact C |].
  apply vcl_borrow in C as (q' & b' & He & C); destruct (viewpoint_eq_dec q' q) as [-> | Hne].
  - destruct (content_upd_same _ _ _ _ He) as [b0 [_ ->]]; right; exact C.
  - left; exact (fp_applies_locs _ _ _ _ Hh (entry_contains_in _ _ _ _ _ (content_upd_back _ _ _ _ _ Hne He) C)).
Qed.

Lemma wrap_vs_abs A va d1 dp2 lk vk v l t bc q :
  sym_pair_free A -> fp_applies (va, d1) A (VShrLoan lk vk) -> dp_applies dp2 vk v ->
  (forall r i, va <> InAbs r i) -> ~ top_frame va ->
  no_mut_loans v -> no_borrows v -> no_bottoms v -> no_ignored v ->
  ~ state_contains_loc l A -> fp_applies hp A (VBorrow t bc) -> vp_applies q bc (BDead TShr) ->
  le_sharp (state_write hp (state_write (va, d1 ++ PiUnloan :: dp2) A (VShrLoan l v)) (VBorrow t (seat q (BShared l (ty_of v)) bc)))
           (state_write hp (push_abs [VBorrow (ty_of vk) (SingleBorrow VPEpsilon (BShared lk (ty_of vk))); VShrLoan l (sym_of (ty_of v))] A)
              (VBorrow t (seat q (BShared l (ty_of v)) bc))).
Proof.
  intros Hsp Hlk Hd2 Hna Hnt Hnm Hnbor Hnb Hni Hfl Hh Hq.
  set (vk' := val_set dp2 vk (VShrLoan l v)).
  assert (Hty' : ty_of vk' = ty_of vk) by exact (val_set_ty dp2 vk v (VShrLoan l v) Hd2 eq_refl).
  assert (Hpil : fp_applies (va, d1 ++ PiUnloan :: dp2) A v) by exact (fp_applies_app (va, d1) (PiUnloan :: dp2) _ _ _ Hlk (DPUnloan _ _ _ _ Hd2)).
  assert (Hdpil : fp_disjoint hp (va, d1 ++ PiUnloan :: dp2)) by exact (not_top_disjoint (va, d1 ++ PiUnloan :: dp2) Hnt).
  assert (Hdk : fp_disjoint hp (va, d1)) by exact (not_top_disjoint (va, d1) Hnt).
  assert (Hlkl : lk <> l) by (intros ->; exact (Hfl (SCL _ _ _ _ Hlk (IsShrLoan _ _)))).
  set (A1 := state_write (va, d1 ++ PiUnloan :: dp2) A (VShrLoan l v)).
  assert (EA1 : A1 = state_write (va, d1) A (VShrLoan lk vk')) by exact (state_write_nest va d1 (PiUnloan :: dp2) _ _ _ Hlk).
  assert (Hk1 : fp_applies (va, d1) A1 (VShrLoan lk vk')) by (rewrite EA1; exact (state_map_applies _ _ _ (fun _ => VShrLoan lk vk') Hlk)).
  assert (Hl1 : fp_applies (va, d1 ++ PiUnloan :: dp2) A1 (VShrLoan l v)) by exact (state_map_applies _ _ _ (fun _ => VShrLoan l v) Hpil).
  assert (Hh1 : fp_applies hp A1 (VBorrow t bc)) by exact (state_map_disjoint_applies _ _ _ _ _ (fp_disjoint_sym _ _ Hdpil) Hh).
  assert (Hlocs1 : forall x, state_contains_loc x A1 -> state_contains_loc x A \/ x = l).
  { intros x Hc.
    destruct (state_updates_locs _ _ _ _ _ (proj2 (state_updates_write (va, d1 ++ PiUnloan :: dp2) A (VShrLoan l v) A1) (conj (ex_intro _ v (conj Hpil eq_refl)) eq_refl)) Hc) as [C | C];
      [left; exact C |].
    apply vcl_shr_loan in C as [-> | C]; [right; reflexivity | left; exact (fp_applies_locs _ _ _ _ Hpil C)]. }
  destruct (fresh_label [A] l) as (m & Hlm & Hmf); specialize (Hmf A (or_introl eq_refl)).
  assert (Hml : m <> l) by lia.
  set (Wl := VBorrow t (seat q (BShared l (ty_of v)) bc)); set (Wm := VBorrow t (seat q (BShared m (ty_of v)) bc)).
  set (L1 := state_write hp A1 Wm).
  set (C1 := [VBorrow (ty_of v) (SingleBorrow VPEpsilon (BShared l (ty_of v))); VShrLoan m (strip_outer_loans v)]).
  set (R := VBorrow (ty_of vk') (SingleBorrow VPEpsilon (BShared lk (ty_of vk')))).
  (* the left's borrow moves to the fresh label [m] *)
  eapply rt_trans.
  { apply rt_step, (LeReborrowSharedBorrow 1 l m v _ L1).
    - intro Hc; destruct (hold_locs _ _ _ _ _ _ Hh1 Hc Hq eq_refl) as [C | C]; simpl in C; [| exact (Hml C)].
      destruct (Hlocs1 _ C) as [C' | C']; [exact (Hmf C') | exact (Hml C')].
    - exact Hnb.
    - exact Hnm.
    - exact Hnbor.
    - exists (va, d1 ++ PiUnloan :: dp2); exact (state_map_disjoint_applies _ _ _ _ _ Hdpil Hl1).
    - exists [fea_of hp q]; simpl.
      assert (Hf : fea_applies (fea_of hp q) (state_write hp A1 Wl) (BShared l (ty_of v)))
        by exact (fea_applies_at _ _ _ _ _ _ (state_map_applies _ _ _ (fun _ => Wl) Hh1) (content_upd_applies _ _ _ (fun _ => BShared l (ty_of v)) Hq)).
      apply (ReplaceEntriesAtCons [] [] [] (fea_of hp q) (BShared l (ty_of v)) (BShared m (ty_of v)) _ (state_write hp A1 Wl)); [constructor | exact Hf |].
      apply (state_updates_entry_label _ _ _ m _ Hf); rewrite fea_path_of, fea_vp_of.
      assert (Hw : fp_applies hp (state_write hp A1 Wl) Wl) by exact (state_map_applies _ _ _ (fun _ => Wl) Hh1).
      rewrite (state_map_at _ _ _ _ Hw), state_write_write.
      unfold L1; f_equal; unfold Wm, Wl, seat, relabel_node; rewrite content_upd_comp; reflexivity. }
  fold C1.
  (* a fresh borrow of [lk], moved into its own abstraction and merged with [C1] *)
  assert (Hk2 : fp_applies (va, d1) (push_abs C1 L1) (VShrLoan lk vk'))
    by (apply fp_push_abs_nonabs; [exact Hna | exact (state_map_disjoint_applies _ _ _ _ _ Hdk Hk1)]).
  eapply rt_trans; [apply rt_step, (LeFreshSharedBorrow _ lk vk'); exists (va, d1); exact Hk2 |]; fold R.
  change (push_anon R (push_abs C1 L1)) with {| frames := frames L1; anons := R :: anons L1; abs := C1 :: abs L1 |}.
  eapply rt_trans; [apply rt_step, (LeToAbs _ R _ _ [[R]]); exact (ToAbsBorrow _ _ _ (ContentToAbsSingle _ _ _ (EntryToAbsShared _ _))) |]; simpl.
  eapply rt_trans; [apply rt_step, (LeMergeAbs _ _ _ [R] C1 _ (MergeAbsUnion _ _)) |]; simpl.
  eapply rt_trans; [apply rt_step, LePermInAbs, perm_swap |].
  (* the borrow of [l] is covered by the one of [lk] *)
  eapply rt_trans.
  { apply rt_step, LeAbsDropCoveredBorrow; apply (CoversUnder _ _ _ lk (ty_of vk') vk'); [left; reflexivity | |].
    - exists (va, d1); exact (proj2 (fp_push_abs_nonabs _ _ [R; VShrLoan m (strip_outer_loans v)] L1 _ Hna) (state_map_disjoint_applies _ _ _ _ _ Hdk Hk1)).
    - exists dp2, v; exact (val_map_applies _ _ _ (fun _ => VShrLoan l v) Hd2). }
  change {| frames := frames L1; anons := anons L1; abs := [R; VShrLoan m (strip_outer_loans v)] :: abs L1 |} with (push_abs [R; VShrLoan m (strip_outer_loans v)] L1).
  (* the loan [l] ends inside [lk] *)
  assert (EL8 : state_write (va, d1 ++ PiUnloan :: dp2) (push_abs [R; VShrLoan m (strip_outer_loans v)] L1) v = push_abs [R; VShrLoan m (strip_outer_loans v)] (state_write hp A Wm)).
  { rewrite write_push_abs_nonabs by exact Hna; f_equal; unfold L1.
    rewrite (state_write_comm (va, d1 ++ PiUnloan :: dp2) hp _ _ _ (fp_disjoint_sym _ _ Hdpil)); f_equal; unfold A1.
    rewrite state_write_write; exact (state_write_self _ _ _ Hpil). }
  assert (Hloc8 : forall x, state_contains_loc x (push_abs [R; VShrLoan m (strip_outer_loans v)] (state_write hp A Wm)) -> x <> m -> x <> l).
  { intros x Hc Hxm ->; destruct (scl_push_abs _ _ _ Hc) as [C | (e & He & C)].
    - destruct (hold_locs _ _ _ _ _ _ Hh C Hq eq_refl) as [C' | C']; [exact (Hfl C') | simpl in C'; exact (Hml (eq_sym C'))].
    - destruct He as [<- | [<- | []]].
      + apply vcl_borrow in C as (q' & b & He & C); inversion He; subst; simpl in C; exact (Hlkl (eq_sym C)).
      + apply vcl_shr_loan in C as [C | C]; [exact (Hml (eq_sym C)) | refine (strip_outer_loans_no_locs _ _ _ _ C); assumption]. }
  eapply rt_trans.
  { apply rt_step, (LeEndSharedLoan _ (push_abs [R; VShrLoan m (strip_outer_loans v)] (state_write hp A Wm)) (va, d1 ++ PiUnloan :: dp2) l v).
    - right; unfold fp_inside_shared_loan, dp_inside_shared_loan; simpl; apply in_or_app; right; left; reflexivity.
    - rewrite <- EL8; apply GiveBackInPlace; [intros (r & i & E); exact (Hna r i E) | |].
      { apply fp_push_abs_nonabs; [exact Hna | exact (state_map_disjoint_applies _ _ _ _ _ Hdpil Hl1)]. }
      apply state_updates_write; split; [exists (VShrLoan l v); split; [apply fp_push_abs_nonabs; [exact Hna | exact (state_map_disjoint_applies _ _ _ _ _ Hdpil Hl1)] | reflexivity] | reflexivity].
    - intro Hc; exact (Hloc8 l Hc (fun E => Hml (eq_sym E)) eq_refl). }
  (* [m]'s copy is symbolized and renamed [l] *)
  eapply rt_trans.
  { apply (symbolize_tree (strip_outer_loans v) (InAbs 0 1, [PiUnloan])).
    - exists (VShrLoan m (strip_outer_loans v)); split; [reflexivity | constructor; constructor].
    - exact ltac:(apply (strip_outer_loans_no_locs v); assumption).
    - apply clean_strip_outer_loans; [assumption .. | exact (proj1 (no_bottoms_clean _) Hnb)].
    - apply ig_strip_outer_loans; [assumption .. | exact (proj1 (no_ignored_nob _) Hni)].
    - exact ltac:(apply sp_shr; [assumption .. | exact (fp_applies_nob _ _ _ _ Hpil (proj1 (sym_pair_free_snob _) Hsp))]). }
  rewrite ty_of_strip_outer_loans.
  change (state_write (InAbs 0 1, [PiUnloan]) (push_abs [R; VShrLoan m (strip_outer_loans v)] (state_write hp A Wm)) (sym_of (ty_of v)))
    with (push_abs [R; VShrLoan m (sym_of (ty_of v))] (state_write hp A Wm)).
  rewrite write_hp_push_abs.
  replace (VBorrow (ty_of vk) (SingleBorrow VPEpsilon (BShared lk (ty_of vk)))) with R by (unfold R; rewrite Hty'; reflexivity).
  assert (Hlkm : lk <> m) by (intros ->; exact (Hmf (SCL _ _ _ _ Hlk (IsShrLoan _ _)))).
  assert (Erm : ren m l m = l) by (unfold ren; rewrite Nat.eqb_refl; reflexivity).
  assert (ER : relabel_state m l (push_abs [R; VShrLoan m (sym_of (ty_of v))] (state_write hp A Wm)) = push_abs [R; VShrLoan l (sym_of (ty_of v))] (state_write hp A Wl)).
  { assert (Hbc : relabel_content m l bc = bc).
    { pose proof (relabel_val_absent m l (VBorrow t bc)
                    (fun C => Hmf (fp_applies_locs _ _ _ _ Hh C)) (fun C => Hfl (fp_applies_locs _ _ _ _ Hh C))) as E.
      rewrite relabel_borrow in E; injection E as E; exact E. }
    assert (HR : relabel_val m l R = R).
    { apply relabel_val_absent; intro C; apply vcl_borrow in C as (q' & b & He & C); inversion He; subst; simpl in C; congruence. }
    rewrite push_abs_relabel, state_write_relabel, (relabel_state_absent _ _ _ Hmf Hfl); cbn [map]; rewrite HR.
    f_equal; [simpl; rewrite Erm, relabel_sym; reflexivity |].
    f_equal; unfold Wm, Wl, seat; rewrite relabel_borrow, relabel_content_upd, Hbc; simpl; rewrite Erm; reflexivity. }
  rewrite <- ER; apply rt_step, LeRename.
  - left; refine (SCSL _ _ (InAbs 0 1, []) _ _ (IsShrLoan_ _ _)); exists (VShrLoan m (sym_of (ty_of v))); split; [reflexivity | constructor].
  - intro Hc; destruct (scl_push_abs _ _ _ Hc) as [C | (e & He & C)].
    + destruct (hold_locs _ _ _ _ _ _ Hh C Hq eq_refl) as [C' | C']; [exact (Hfl C') | simpl in C'; exact (Hml (eq_sym C'))].
    + destruct He as [<- | [<- | []]].
      * apply vcl_borrow in C as (q' & b & He & C); inversion He; subst; simpl in C; exact (Hlkl (eq_sym C)).
      * apply vcl_shr_loan in C as [C | C]; [exact (Hml (eq_sym C)) | exact (sym_of_no_locs _ _ C)].
Qed.

(** An abstraction element holds no location below a shared loan. *)
Lemma abs_loan_plain B r i e dp1 lk vk :
  abs_locs_wf B -> state_get_va (InAbs r i) B = Some e -> dp_applies dp1 e (VShrLoan lk vk) -> val_has_no_locs vk.
Proof.
  intros Hw Hg Hd; simpl in Hg; unfold get_abs in Hg; destruct (nth_error (abs B) r) as [a |] eqn:Ea; [| discriminate].
  pose proof (Hw a e (nth_error_In _ _ Ea) (nth_error_In _ _ Hg)) as Hs.
  inversion Hs as [l t | l c Hc | l t u | l t c Hc]; subst; inversion Hd as [| | | | | ? ? ? ? Hd' | ? ? ? ? ? ? ? He Hd']; subst;
    first [exact Hc | exfalso; exact (Hc lk (VCL _ _ _ _ Hd' (IsShrLoan _ _))) | inversion He; subst; exfalso; exact (Hc lk (VCL _ _ _ _ Hd' (IsShrLoan _ _)))].
Qed.


(** A shared loan inside an abstraction element is the element itself. *)
Lemma abs_loan_root B r i d lk vk :
  abs_locs_wf B -> fp_applies (InAbs r i, d) B (VShrLoan lk vk) -> d = [].
Proof.
  intros Hw (e & Hg & Hd); cbn [fst snd] in Hg, Hd; simpl in Hg; unfold get_abs in Hg.
  destruct (nth_error (abs B) r) as [a |] eqn:Ea; [| discriminate].
  pose proof (Hw a e (nth_error_In _ _ Ea) (nth_error_In _ _ Hg)) as Hs.
  inversion Hs as [l t | l c Hc | l t u | l t c Hc]; subst; inversion Hd as [| | | | | ? ? ? ? Hd' | ? ? ? ? ? ? ? He Hd']; subst;
    first [reflexivity | exfalso; exact (Hc lk (VCL _ _ _ _ Hd' (IsShrLoan _ _))) | inversion He; subst; exfalso; exact (Hc lk (VCL _ _ _ _ Hd' (IsShrLoan _ _)))].
Qed.

Lemma loan_noig o fp l v : ignored_wf o -> fp_applies fp o (VShrLoan l v) -> no_ignored v.
Proof.
  intros Hw Hf; apply no_ignored_nob.
  refine (nob_sub ig [PiUnloan] _ _ (DPUnloan _ _ _ _ (DPNil _)) (fp_ig _ _ _ Hf (proj1 (ignored_wf_spos _) Hw) (or_intror (conj _ _)))).
  - intros t E; discriminate E.
  - intros (l' & t & u & E); discriminate E.
Qed.

Lemma loan_sp o fp l v : sym_pair_free o -> fp_applies fp o (VShrLoan l v) -> nob sym_pair v.
Proof.
  intros Hs Hf; exact (nob_sub sym_pair [PiUnloan] _ _ (DPUnloan _ _ _ _ (DPNil _)) (fp_applies_nob _ _ _ _ Hf (proj1 (sym_pair_free_snob _) Hs))).
Qed.
(** ... nor any ignored value. *)
Lemma top_noshr_same A B : (forall x v, state_get_va (Inframes 0 x) B = Some v -> fp_applies (Inframes 0 x, []) A v) ->
  top_noshr A -> top_noshr B.
Proof.
  intros H H0 x dp l u [b [Hg Hd]]; destruct (H x b Hg) as [b' [Hg' Hd']]; inversion Hd'; subst.
  exact (H0 x dp l u (ex_intro _ b (conj Hg' Hd))).
Qed.

(** ** Rules that move values without changing them

    A root of the right ([AR]) sits at a path of the left holding the same
    value; every path below a root follows it.  The three replays are the
    rule with the top frame's reference rewritten, after a wrap outside the
    abstractions, and under a pushed abstraction. *)
Section MoveCase.
Variables (A B : state) (AR : val_addr -> full_path -> Prop).
Hypothesis HAR_get : forall va q x, AR va q -> state_get_va va B = Some x -> fp_applies q A x.
Hypothesis HAR_total : forall va x d l u, state_get_va va B = Some x -> dp_applies d x (VShrLoan l u) -> exists q, AR va q.
Hypothesis HAR_frame : forall n x, AR (Inframes n x) (Inframes n x, []).
Hypothesis HAR_nonabs : forall va q, AR va q -> (forall r i, va <> InAbs r i) -> forall r i, fst q <> InAbs r i.
Hypothesis HAR_nontop : forall va q, AR va q -> ~ top_frame va -> ~ top_frame (fst q).
Hypothesis HBabs : abs_locs_wf B.
Hypothesis HBig : ignored_wf B.
(** The right's state after the borrow brings in no label of the left that
    the right lacks. *)
Definition post_ok (B' : state) : Prop := forall x, state_contains_loc x B' -> state_contains_loc x B \/ ~ state_contains_loc x A.

Hypothesis Hseat : forall W, post_ok (state_write hp B W) -> le_sharp (state_write hp A W) (state_write hp B W).
Hypothesis Hwrap : forall va q dp l' u A1 B1 W, AR va q -> (forall r i, va <> InAbs r i) -> ~ top_frame va ->
  fp_applies (fst q, snd q ++ dp) A u -> (forall l0 v0, u <> VShrLoan l0 v0) ->
  state_updates (fst q, snd q ++ dp) A (VShrLoan l' u) A1 -> state_updates (va, dp) B (VShrLoan l' u) B1 -> post_ok (state_write hp B1 W) ->
  le_sharp (state_write hp A1 W) (state_write hp B1 W).
Hypothesis Habs : forall C W, post_ok (state_write hp (push_abs C B) W) -> le_sharp (state_write hp (push_abs C A) W) (state_write hp (push_abs C B) W).

Definition mrel (pil : full_path) (vl : val) (pi : full_path) (vr : val) : Prop :=
  vl = vr /\ exists q0, AR (fst pi) q0 /\ pil = (fst q0, snd q0 ++ snd pi).

Lemma mrel_at q0 pi : AR (fst pi) q0 -> forall x, fp_applies pi B x -> fp_applies (fst q0, snd q0 ++ snd pi) A x.
Proof.
  intros H x [b [Hg Hd]]; exact (fp_applies_app _ _ _ _ _ (HAR_get _ _ _ H Hg) Hd).
Qed.

Lemma move_read p pi v : not_nested A -> read1 B p pi v ->
  exists q0, AR (fst pi) q0 /\ read1 A p (fst q0, snd q0 ++ snd pi) v.
Proof.
  intros Hn (bigv & Hg & Hpa & Hv).
  assert (Hroot : fp_applies (Inframes 1 (snd p), []) A bigv) by exact (HAR_get _ _ _ (HAR_frame 1 (snd p)) Hg).
  destruct (read_sim_aux A B mrel eq Hn) with (pi := (Inframes 1 (snd p), @nil dp_segment)) (vr := bigv) (pc := fst p) (pi' := pi)
              (pil := (Inframes 1 (snd p), @nil dp_segment)) (vl := bigv) as (pil' & vl' & Hpal & Hfpl & Hrel).
  - intros pil vl pi0 vr seg ur _ _ [-> (q0 & H0 & ->)] Hd; left; exists ur; split; [exact Hd |].
    split; [reflexivity | exists q0; split; [exact H0 |]; unfold push_backf, push_back; simpl; rewrite app_assoc; reflexivity].
  - intros pil vl pi0 t bc q l u _ _ [-> _] He; left; exists t, bc, l, u; split; [reflexivity | split; [exact He | reflexivity]].
  - intros [va d] l w Hf l' <-; destruct Hf as [b [Hb Hd]].
    destruct (HAR_total _ _ _ _ _ Hb Hd) as [q0 H0]; exists (fst q0, snd q0 ++ d), w; split.
    + exact (mrel_at q0 (va, d) H0 _ (ex_intro _ b (conj Hb Hd))).
    + split; [reflexivity | exists q0; split; [exact H0 | reflexivity]].
  - exact Hpa.
  - exists bigv; split; [exact Hg | constructor].
  - exact Hroot.
  - split; [reflexivity | exists (Inframes 1 (snd p), []); split; [apply HAR_frame | reflexivity]].
  - destruct (Hrel _ Hv) as [-> (q0 & H0 & ->)]; exists q0; split; [exact H0 |].
    exists bigv; split; [destruct Hroot as [b [Hb Hd]]; inversion Hd; subst; exact Hb |]; split; [exact Hpal | exact Hfpl].
Qed.

Lemma move_case : shr_case' A B.
Proof.
  intros Hw q p l B' Hs Hfresh; pose proof Hw as (Hlw & _ & _ & Hsp & H0).
  assert (H0B : top_noshr B) by (apply (top_noshr_same A B); [intros x v Hg; exact (HAR_get _ _ _ (HAR_frame 0 x) Hg) | exact H0]).
  destruct Hs as (pi & v & om & t & bc & Hr & Hnb & Hnm & Hsb & Hh & Hq & ->).
  pose proof (read1_not_top _ _ _ _ H0B Hr) as Hnt.
  destruct (move_read _ _ _ (loans_wf_not_nested _ Hlw) Hr) as (q0 & H0q & Hrl).
  pose proof (HAR_nontop _ _ H0q Hnt) as Hntl.
  assert (Hhold : forall o, fp_applies hp o (VBorrow t bc) -> fp_applies hp B (VBorrow t bc) -> fp_applies hp A (VBorrow t bc)).
  { intros _ _ [b [Hb Hd]]; inversion Hd; subst; exact (HAR_get _ _ _ (HAR_frame 0 InVar) Hb). }
  inversion Hsb as [pi0 l0 v0 o0 | pi0 v0 l0 o0 o1 Hna Hnl Hfr Hu | pi0 v0 l0 o0 r i dp2 lk vk Ea Hnl Hfr Ed Hlk]; subst.
  - (* the right reuses a loan: so does the left *)
    exists l, (state_write hp A (VBorrow t (seat q (BShared l (ty_of (VShrLoan l v0))) bc))); split.
    2:{ apply Hseat; intros x Hc; left; destruct (hold_locs _ _ _ _ _ _ Hh Hc Hq eq_refl) as [C | C]; [exact C |].
        simpl in C; subst x; destruct Hr as (bg & _ & _ & Hv); exact (SCL _ _ _ _ Hv (IsShrLoan _ _)). }
    exists (fst q0, snd q0 ++ snd pi), (VShrLoan l v0), A, t, bc; repeat split; try assumption.
    + apply ShrBorrowReuse.
    + exact (Hhold _ Hh Hh).
  - (* the right wraps in place: so does the left *)
    apply state_updates_write in Hu as [[u [Hu Ht]] ->].
    pose proof Hrl as (bg & _ & _ & Hvl).
    assert (Hhb : fp_applies hp B (VBorrow t bc))
      by (destruct Hh as [b [Hb Hd]]; exists b; split; [| exact Hd]; rewrite <- Hb; symmetry;
          apply (state_map_get_other pi); intro E; apply Hnt; exists InVar; rewrite <- E; reflexivity).
    pose proof (Hhold _ Hhb Hhb) as Hha.
    exists l, (state_write hp (state_write (fst q0, snd q0 ++ snd pi) A (VShrLoan l v)) (VBorrow t (seat q (BShared l (ty_of v)) bc))); split.
    + exists (fst q0, snd q0 ++ snd pi), v, (state_write (fst q0, snd q0 ++ snd pi) A (VShrLoan l v)), t, bc.
      split; [exact Hrl |]; split; [exact Hnb |]; split; [exact Hnm |]; split.
      * apply ShrBorrowWrap; [exact (HAR_nonabs _ _ H0q Hna) | exact Hnl | exact (Hfresh Hfr) |].
        apply state_updates_write; split; [exists v; split; [exact Hvl | reflexivity] | reflexivity].
      * split; [exact (state_map_disjoint_applies (fst q0, snd q0 ++ snd pi) hp A _ (fun _ => VShrLoan l v) (fp_disjoint_sym _ _ (not_top_disjoint (fst q0, snd q0 ++ snd pi) Hntl)) Hha) | split; [exact Hq | reflexivity]].
    + destruct pi as [va d]; apply (Hwrap va q0 d l v); [exact H0q | exact Hna | exact Hnt | exact Hvl | exact Hnl | | |].
      * apply state_updates_write; split; [exists v; split; [exact Hvl | reflexivity] | reflexivity].
      * apply state_updates_write; split; [exists u; split; [exact Hu | exact Ht] | reflexivity].
      * intros x Hc; destruct (hold_locs _ _ _ _ _ _ Hh Hc Hq eq_refl) as [C | C]; [| simpl in C; subst x; right; exact (Hfresh Hfr)].
        destruct (state_updates_locs _ _ _ _ _ (proj2 (state_updates_write _ B (VShrLoan l v) _) (conj (ex_intro _ u (conj Hu Ht)) eq_refl)) C) as [C' | C'];
          [left; exact C' |].
        apply vcl_shr_loan in C' as [-> | C']; [right; exact (Hfresh Hfr) | left; destruct Hr as (bg' & _ & _ & Hv); exact (fp_applies_locs _ _ _ _ Hv C')].
  - (* the right mints through an abstraction *)
    destruct pi as [va d]; cbn [fst snd] in Ea, Ed, Hlk, H0q, Hrl, Hnt, Hntl |- *; subst va d.
    pose proof Hrl as (bg & _ & _ & Hvl).
    pose proof (mrel_at q0 (InAbs r i, []) H0q _ Hlk) as Hlkl; cbn [fst snd] in Hlkl; rewrite app_nil_r in Hlkl.
    assert (Hhb : fp_applies hp B (VBorrow t bc)) by exact (proj1 (fp_push_abs_nonabs _ _ _ B _ hp_nonabs) Hh).
    pose proof (Hhold _ Hhb Hhb) as Hha.
    destruct q0 as [va0 d0]; cbn [fst snd] in *.
    set (Cl := [VBorrow (ty_of vk) (SingleBorrow VPEpsilon (BShared lk (ty_of vk))); VShrLoan l (sym_of (ty_of v))]).
    assert (Hpost : post_ok (state_write hp (push_abs Cl B) (VBorrow t (seat q (BShared l (ty_of v)) bc)))).
    { intros x Hc; destruct (hold_locs _ _ _ _ _ _ Hh Hc Hq eq_refl) as [C | C]; [| simpl in C; subst x; right; exact (Hfresh Hfr)].
      destruct (scl_push_abs _ _ _ C) as [C' | (e & He & C')]; [left; exact C' |].
      destruct He as [<- | [<- | []]].
      - left; apply vcl_borrow in C' as (q' & b & He & C'); inversion He; subst; simpl in C'; subst x; exact (SCL _ _ _ _ Hlk (IsShrLoan _ _)).
      - apply vcl_shr_loan in C' as [-> | C']; [right; exact (Hfresh Hfr) | exfalso; exact (sym_of_no_locs _ _ C')]. }
    assert (Hwrapcase : (forall r' i', va0 <> InAbs r' i') -> exists l' A',
              shr_seat q p A l' A' /\ le_sharp A' (state_write hp (push_abs Cl B) (VBorrow t (seat q (BShared l (ty_of v)) bc)))).
    { intro Hnva.
      destruct Hlk as [e [He Hde]]; cbn [fst snd] in He, Hde.
      assert (Hdv : dp_applies dp2 vk v).
      { destruct Hvl as [b [Hb Hd]]; destruct Hlkl as [b' [Hb' Hd']]; cbn [fst snd] in *; rewrite Hb in Hb'; injection Hb' as <-.
        destruct (dp_applies_split _ _ _ _ Hd) as (y & Hy & Hs).
        rewrite (dp_applies_det _ _ _ _ Hy Hd') in Hs; inversion Hs; subst; assumption. }
      pose proof (abs_loan_plain _ _ _ _ _ _ _ HBabs He Hde) as Hvkn.
      pose proof (loan_noig _ (InAbs _ _, _) _ _ HBig (ex_intro _ _ (conj He Hde))) as Hvki.
      assert (Hvn : val_has_no_locs v) by (intros x C; inversion C as [? dq ? sv Hd Hb]; subst; exact (Hvkn x (VCL _ _ _ _ (dp_applies_app _ _ _ _ _ Hdv Hd) Hb))).
      assert (Hvi : no_ignored v) by (intros (dq & t' & Hd); apply Hvki; exists (dp2 ++ dq), t'; exact (dp_applies_app _ _ _ _ _ Hdv Hd)).
      exists l, (state_write hp (state_write (va0, d0 ++ PiUnloan :: dp2) A (VShrLoan l v)) (VBorrow t (seat q (BShared l (ty_of v)) bc))); split.
      - exists (va0, d0 ++ PiUnloan :: dp2), v, (state_write (va0, d0 ++ PiUnloan :: dp2) A (VShrLoan l v)), t, bc.
        split; [exact Hrl |]; split; [exact Hnb |]; split; [exact Hnm |]; split.
        + apply ShrBorrowWrap; [exact Hnva | exact Hnl | exact (Hfresh Hfr) |].
          apply state_updates_write; split; [exists v; split; [exact Hvl | reflexivity] | reflexivity].
        + split; [exact (state_map_disjoint_applies (va0, d0 ++ PiUnloan :: dp2) hp A _ (fun _ => VShrLoan l v)
                           (fp_disjoint_sym _ _ (not_top_disjoint (va0, d0 ++ PiUnloan :: dp2) Hntl)) Hha) | split; [exact Hq | reflexivity]].
      - eapply rt_trans; [| apply Habs; exact Hpost].
        exact (wrap_vs_abs A va0 d0 dp2 lk vk v l t bc q Hsp Hlkl Hdv Hnva Hntl Hnm (no_locs_no_borrows _ Hvn) Hnb Hvi (Hfresh Hfr) Hha Hq). }
    destruct va0 as [n0 x0 | j0 | r' i'];
      [apply Hwrapcase; intros ? ? E; discriminate E | apply Hwrapcase; intros ? ? E; discriminate E |].
    (* the left mints through an abstraction too *)
    pose proof Hw as (_ & _ & Haw & _); pose proof (abs_loan_root _ _ _ _ _ _ Haw Hlkl) as ->.
    exists l, (state_write hp (push_abs Cl A) (VBorrow t (seat q (BShared l (ty_of v)) bc))); split; [| apply Habs; exact Hpost].
    exists (InAbs r' i', PiUnloan :: dp2), v, (push_abs Cl A), t, bc.
    split; [exact Hrl |]; split; [exact Hnb |]; split; [exact Hnm |]; split.
    + exact (ShrBorrowAbs (InAbs r' i', PiUnloan :: dp2) v l A r' i' dp2 lk vk eq_refl Hnl (Hfresh Hfr) eq_refl Hlkl).
    + split; [exact (proj2 (fp_push_abs_nonabs _ _ _ A _ hp_nonabs) Hha) | split; [exact Hq | reflexivity]].
Qed.

End MoveCase.

Lemma state_eta X : X = {| frames := frames X; anons := anons X; abs := abs X |}.
Proof. destruct X; reflexivity. Qed.

Lemma write_nonabs_parts va d o o' w :
  (forall r i, va <> InAbs r i) -> frames o = frames o' -> anons o = anons o' ->
  frames (state_write (va, d) o w) = frames (state_write (va, d) o' w) /\
  anons (state_write (va, d) o w) = anons (state_write (va, d) o' w) /\ abs (state_write (va, d) o w) = abs o.
Proof.
  intros Hna Ef Ea; destruct o as [fr an ab], o' as [fr' an' ab']; simpl in Ef, Ea; subst fr' an'.
  destruct va as [n x | i | r i]; [| | exfalso; exact (Hna r i eq_refl)];
    unfold state_write, state_map; simpl; [destruct (nth_error fr n) | destruct (nth_error an i)]; simpl; auto.
Qed.

(** * Loans the left keeps

    A state keeps a loan of another if it holds a loan of the same label
    whose content has the same type. *)
Definition keeps (A Y : state) : Prop :=
  forall l v, state_contains (VShrLoan l v) A ->
    exists v', state_contains (VShrLoan l v') Y /\ ty_of v' = ty_of v /\ forall l2, loan_inside l2 v -> loan_inside l2 v'.

Lemma keeps_trans A Y Z : keeps A Y -> keeps Y Z -> keeps A Z.
Proof.
  intros H1 H2 l v H; destruct (H1 l v H) as (v1 & Hv1 & E1 & I1); destruct (H2 l v1 Hv1) as (v2 & Hv2 & E2 & I2).
  exists v2; split; [exact Hv2 | split; [congruence | auto]].
Qed.

Lemma keeps_hold Y W : top_noshr Y -> keeps Y (state_write hp Y W).
Proof.
  intros H0 l v [[va d] Hf]; exists v; split; [| split; [reflexivity | auto]]; exists (va, d).
  apply state_map_disjoint_applies; [| exact Hf].
  apply not_top_disjoint; intros (x & E); simpl in E; subst va; exact (H0 x d l v Hf).
Qed.

Lemma keeps_push_abs Y C : keeps Y (push_abs C Y).
Proof.
  intros l v [[va d] Hf]; exists v; split; [| split; [reflexivity | auto]].
  destruct va as [n x | i | r i]; [exists (Inframes n x, d) | exists (Anon i, d) | exists (InAbs (S r) i, d)];
    destruct Hf as [b [Hb Hd]]; exists b; split; assumption.
Qed.

(** Wrapping a non-loan subvalue keeps every loan inside a value. *)
Lemma inside_wrap s v u l' l2 :
  dp_applies s v u -> (forall l0 v0, u <> VShrLoan l0 v0) -> loan_inside l2 v -> loan_inside l2 (val_map s (fun _ => VShrLoan l' u) v).
Proof.
  intros Hu Hnl (dq & w & Hd); destruct (dp_cases s dq) as [[t ->] | [(seg & r & ->) | Hdis]].
  - pose proof (dp_applies_split _ _ _ _ Hd) as (y & Hy & Ht); rewrite (dp_applies_det _ _ _ _ Hy Hu) in Ht.
    destruct t as [| seg t]; [inversion Ht; subst; exfalso; exact (Hnl _ _ eq_refl) |].
    exists (s ++ PiUnloan :: seg :: t), w; apply (dp_applies_app _ _ _ _ _ (val_map_applies _ _ _ (fun _ => VShrLoan l' u) Hu)).
    constructor; exact Ht.
  - exists dq, (val_map r (fun _ => VShrLoan l' u) w).
    destruct (dp_applies_split _ _ _ _ Hu) as (y & Hy & Hs); rewrite (dp_applies_det _ _ _ _ Hy Hd) in Hs.
    inversion Hs as [| | | | | ? ? ? ? Hr |]; subst.
    rewrite val_map_app; exact (val_map_applies _ _ _ (val_map (PiUnloan :: r) (fun _ => VShrLoan l' u)) Hd).
  - exists dq, w; exact (val_map_disjoint_applies _ _ _ _ _ Hdis Hd).
Qed.

Lemma keeps_wrap Y pi u l' : fp_applies pi Y u -> (forall l0 v0, u <> VShrLoan l0 v0) -> keeps Y (state_write pi Y (VShrLoan l' u)).
Proof.
  intros Hu Hnl l v [[va d] Hf]; destruct pi as [vb e].
  destruct (val_addr_eq_dec va vb) as [<- | Hne].
  2: exists v; split; [exists (va, d); apply state_map_disjoint_applies; [intros [[E _] | [E _]]; simpl in E; congruence | exact Hf] | split; [reflexivity | auto]].
  destruct (dp_cases e d) as [[s' ->] | [(seg & s' & ->) | Hdis]].
  - pose proof (fp_applies_below _ _ _ _ _ _ Hu Hf) as Hs.
    destruct s' as [| seg s'']; [inversion Hs; subst; exfalso; exact (Hnl l v eq_refl) |].
    exists v; split; [| split; [reflexivity | auto]]; exists (va, e ++ PiUnloan :: seg :: s'').
    apply (fp_applies_app (va, e) (PiUnloan :: seg :: s'') _ (VShrLoan l' u)); [exact (state_map_applies _ _ _ (fun _ => VShrLoan l' u) Hu) |].
    constructor; exact Hs.
  - pose proof (fp_applies_below _ _ _ _ _ _ Hf Hu) as Hs.
    inversion Hs as [| | | | | ? ? ? ? Hs' |]; subst.
    exists (val_map s' (fun _ => VShrLoan l' u) v); split.
    + exists (va, d); unfold state_write; rewrite state_map_app.
      exact (state_map_applies (va, d) Y (VShrLoan l v) (val_map (PiUnloan :: s') (fun _ => VShrLoan l' u)) Hf).
    + split; [exact (val_map_ty s' v u (fun _ => VShrLoan l' u) Hs' eq_refl) | intros l2 Hl2; exact (inside_wrap _ _ _ _ _ Hs' Hnl Hl2)].
  - exists v; split; [| split; [reflexivity | auto]]; exists (va, d); apply state_map_disjoint_applies; [| exact Hf].
    intros [[_ P] | [_ P]]; apply Hdis; [left | right]; exact P.
Qed.

Lemma top_noshr_wrap Y pi u w : top_noshr Y -> fp_applies pi Y u -> ~ top_frame (fst pi) -> top_noshr (state_write pi Y w).
Proof. intros H0 Hu Hnt; apply (top_noshr_map _ _ _ _ H0 Hu); intros x E; exfalso; apply Hnt; exists x; exact E. Qed.

(** ** Rules that change only the abstractions *)
Section AbsRule.
Variables (fr : list frame) (an : list val) (ab1 ab2 : list region_abs).
Notation A := {| frames := fr; anons := an; abs := ab1 |}.
Notation B := {| frames := fr; anons := an; abs := ab2 |}.
Hypothesis Hsub : forall e, In e (concat ab2) -> In e (concat ab1).
Hypothesis Hrule : forall X Y, frames X = frames Y -> anons X = anons Y ->
  ((abs X = ab1 /\ abs Y = ab2) \/ exists C, abs X = C :: ab1 /\ abs Y = C :: ab2) ->
  post_ok A B Y -> keeps B Y -> le_sharp X Y.

Definition abs_ar (va : val_addr) (q : full_path) : Prop :=
  ((forall r i, va <> InAbs r i) /\ q = (va, [])) \/
  (exists r i r' i', va = InAbs r i /\ q = (InAbs r' i', []) /\ state_get_va (InAbs r' i') A = state_get_va va B).

Lemma abs_rule_case : (swf A -> abs_locs_wf B /\ ignored_wf B) -> shr_case' A B.
Proof.
  intros HB Hw; destruct (HB Hw) as [Hab Hig]; pose proof Hw as (_ & _ & _ & _ & H0A).
  assert (H0 : top_noshr B) by (intros x dp l u Hc; exact (H0A x dp l u Hc)).
  revert Hw.
  apply (move_case A B abs_ar).
  - intros va q x [[Hna ->] | (r & i & r' & i' & -> & -> & E)] Hg; exists x; split; [| apply DPNil | | apply DPNil]; cbn [fst].
    + destruct va as [n y | j | r i]; [exact Hg | exact Hg | exfalso; exact (Hna r i eq_refl)].
    + rewrite E; exact Hg.
  - intros va x d l u Hg _; destruct va as [n y | j | r i].
    1-2: eexists; left; split; [intros ? ? E; discriminate E | reflexivity].
    simpl in Hg; unfold get_abs in Hg; simpl in Hg; destruct (nth_error ab2 r) as [a |] eqn:Ea; [| discriminate].
    destruct (proj1 (in_concat ab1 x) (Hsub x (proj2 (in_concat ab2 x) (ex_intro _ a (conj (nth_error_In _ _ Ea) (nth_error_In _ _ Hg))))))
      as (a' & Ha' & Hx).
    destruct (In_nth_error _ _ Ha') as [r' Hr']; destruct (In_nth_error _ _ Hx) as [i' Hi'].
    exists (InAbs r' i', []); right; exists r, i, r', i'; split; [reflexivity | split; [reflexivity |]].
    change (match nth_error ab1 r' with Some a0 => nth_error a0 i' | None => None end =
            match nth_error ab2 r with Some a0 => nth_error a0 i | None => None end).
    change (@nth_error region_abs ab1 r' = Some a') in Hr'; rewrite Hr', Ea, Hi', Hg; reflexivity.
  - intros n x; left; split; [intros ? ? E; discriminate E | reflexivity].
  - intros va q [[_ ->] | (r & i & r' & i' & -> & _)] Hna; [exact Hna | exfalso; exact (Hna r i eq_refl)].
  - intros va q [[_ ->] | (r & i & r' & i' & -> & -> & _)] Hnt; [exact Hnt | intros (x & E); discriminate E].
  - exact Hab.
  - exact Hig.
  - intros W Hp.
    destruct (write_nonabs_parts (Inframes 0 InVar) [] A B W hp_nonabs eq_refl eq_refl) as (E1 & E2 & E3).
    destruct (write_nonabs_parts (Inframes 0 InVar) [] B A W hp_nonabs eq_refl eq_refl) as (_ & _ & E4).
    apply Hrule; [exact E1 | exact E2 | left; split; [exact E3 | exact E4] | exact Hp | exact (keeps_hold _ _ H0)].
  - intros va q dp l' u A1 B1 W [[Hna ->] | (r & i & r' & i' & -> & _)] Hna' Hnt Hu Hnl HuA HuB Hp; [| exfalso; exact (Hna' r i eq_refl)].
    assert (HuB' : fp_applies (va, dp) B u).
    { destruct Hu as [b [Hb Hd]]; cbn [fst snd app] in Hb, Hd; exists b; split; [| exact Hd].
      destruct va as [n x | i | r i]; [exact Hb | exact Hb | exfalso; exact (Hna r i eq_refl)]. }
    simpl in HuA; apply state_updates_write in HuA as [_ ->]; apply state_updates_write in HuB as [_ ->].
    destruct (write_nonabs_parts va dp A B (VShrLoan l' u) Hna eq_refl eq_refl) as (Ef & Ea & EbA).
    destruct (write_nonabs_parts va dp B A (VShrLoan l' u) Hna eq_refl eq_refl) as (_ & _ & EbB).
    destruct (write_nonabs_parts (Inframes 0 InVar) [] _ _ W hp_nonabs Ef Ea) as (F1 & F2 & F3).
    destruct (write_nonabs_parts (Inframes 0 InVar) [] _ _ W hp_nonabs (eq_sym Ef) (eq_sym Ea)) as (_ & _ & F4).
    refine (Hrule _ _ F1 F2 (or_introl (conj (eq_trans F3 EbA) (eq_trans F4 EbB))) Hp _).
    apply (keeps_trans _ _ _ (keeps_wrap _ _ _ l' HuB' Hnl)), keeps_hold, (top_noshr_wrap _ _ _ _ H0 HuB' Hnt).
  - intros C W Hp.
    destruct (write_nonabs_parts (Inframes 0 InVar) [] (push_abs C A) (push_abs C B) W hp_nonabs eq_refl eq_refl) as (E1 & E2 & E3).
    destruct (write_nonabs_parts (Inframes 0 InVar) [] (push_abs C B) (push_abs C A) W hp_nonabs eq_refl eq_refl) as (_ & _ & E4).
    apply Hrule; [exact E1 | exact E2 | right; exists C; split; [exact E3 | exact E4] | exact Hp |].
    apply (keeps_trans _ _ _ (keeps_push_abs B C)), keeps_hold.
    intros y dp l u Hc; apply (H0 y dp l u); destruct Hc as [b [Hb Hd]]; exists b; split; assumption.
Qed.

End AbsRule.

(** ** Rules that push a value without shared loans in front of the anons *)
Section AnonPush.
Variables (A : state) (x : val).
Hypothesis Hx : forall d l u, ~ dp_applies d x (VShrLoan l u).
Hypothesis Hrep : forall Y, keeps A Y -> le_sharp Y (push_anon x Y).

Definition anon_ar (va : val_addr) (q : full_path) : Prop := exists va', va = anon_shift va' /\ q = (va', []).

Lemma hold_shift o W : state_write hp (push_anon x o) W = push_anon x (state_write hp o W).
Proof. exact (write_shift (Inframes 0 InVar) [] x o W). Qed.

Lemma anon_push_case : (swf A -> abs_locs_wf (push_anon x A) /\ ignored_wf (push_anon x A)) -> shr_case' A (push_anon x A).
Proof.
  intros HB Hw; destruct (HB Hw) as [Hab Hig]; pose proof Hw as (_ & _ & _ & _ & H0); revert Hw.
  apply (move_case A (push_anon x A) anon_ar).
  - intros va q y (va' & -> & ->) Hg; rewrite get_va_shift in Hg; exists y; split; [exact Hg | constructor].
  - intros va y d l u Hg Hd; destruct (val_addr_eq_dec va (Anon 0)) as [-> | Hne].
    + simpl in Hg; injection Hg as <-; exfalso; exact (Hx _ _ _ Hd).
    + destruct (anon_shift_total _ Hne) as [va' ->]; exists (va', []), va'; split; reflexivity.
  - intros n y; exists (Inframes n y); split; reflexivity.
  - intros va q (va' & -> & ->) Hna r i E; apply (Hna r i); simpl in E; subst va'; reflexivity.
  - intros va q (va' & -> & ->) Hnt (y & E); apply Hnt; simpl in E; subst va'; exists y; reflexivity.
  - exact Hab.
  - exact Hig.
  - intros W _; rewrite hold_shift; apply Hrep, keeps_hold, H0.
  - intros va q dp l' u A1 B1 W (va' & -> & ->) _ Hnt Hu Hnl HuA HuB _; cbn [fst snd app] in *.
    apply state_updates_write in HuA as [_ ->]; apply state_updates_write in HuB as [_ ->].
    rewrite write_shift, hold_shift; apply Hrep.
    apply (keeps_trans _ _ _ (keeps_wrap _ _ _ l' Hu Hnl)), keeps_hold.
    apply (top_noshr_wrap _ _ _ _ H0 Hu); intro C; apply Hnt; destruct C as (y & E); simpl in E; subst va'; exists y; reflexivity.
  - intros C W _; change (push_abs C (push_anon x A)) with (push_anon x (push_abs C A)).
    rewrite hold_shift; apply Hrep.
    apply (keeps_trans _ _ _ (keeps_push_abs A C)), keeps_hold.
    intros y dp l u Hc; apply (H0 y dp l u); destruct Hc as [b [Hb Hd]]; exists b; split; assumption.
Qed.

End AnonPush.

(** * What a shared borrow keeps and brings in *)

Lemma borrow_locs pi v o l om x :
  shr_borrow_at pi v o l om -> fp_applies pi o v -> state_contains_loc x om -> state_contains_loc x o \/ x = l.
Proof.
  intros Hs Hv Hc.
  inversion Hs as [pi0 l0 v0 o0 | pi0 v0 l0 o0 o1 Hna Hnl Hfr Hu | pi0 v0 l0 o0 r i dp2 lk vk Ea Hnl Hfr Ed Hlk]; subst.
  - left; exact Hc.
  - destruct (state_updates_locs _ _ _ _ _ Hu Hc) as [C | C]; [left; exact C |].
    apply vcl_shr_loan in C as [-> | C]; [right; reflexivity | left; exact (fp_applies_locs _ _ _ _ Hv C)].
  - destruct (scl_push_abs _ _ _ Hc) as [C | (e & He & C)]; [left; exact C |].
    destruct He as [<- | [<- | []]].
    + left; apply vcl_borrow in C as (q' & b & He & C); inversion He; subst; simpl in C; subst x; exact (SCL _ _ _ _ Hlk (IsShrLoan _ _)).
    + apply vcl_shr_loan in C as [-> | C]; [right; reflexivity | exfalso; exact (sym_of_no_locs _ _ C)].
Qed.

Definition kind_closed (K : val -> Prop) : Prop := forall x seg s f, K x -> K (val_map (seg :: s) f x).

Lemma wrap_keeps_node (K : val -> Prop) Y pi u l fp x :
  kind_closed K -> fp_applies pi Y u -> fp_applies fp Y x -> K x ->
  exists fp' x', fp_applies fp' (state_write pi Y (VShrLoan l u)) x' /\ K x'.
Proof.
  intros HK Hu Hf Hx; destruct pi as [vb e], fp as [va d].
  destruct (val_addr_eq_dec va vb) as [<- | Hne].
  2: exists (va, d), x; split; [apply state_map_disjoint_applies; [intros [[E _] | [E _]]; simpl in E; congruence | exact Hf] | exact Hx].
  destruct (dp_cases e d) as [[s' ->] | [(seg & s' & ->) | Hdis]].
  - exists (va, e ++ PiUnloan :: s'), x; split; [| exact Hx].
    apply (fp_applies_app (va, e) (PiUnloan :: s') _ (VShrLoan l u)); [exact (state_map_applies _ _ _ (fun _ => VShrLoan l u) Hu) |].
    constructor; exact (fp_applies_below _ _ _ _ _ _ Hu Hf).
  - exists (va, d), (val_map (seg :: s') (fun _ => VShrLoan l u) x); split; [| exact (HK _ _ _ _ Hx)].
    unfold state_write; rewrite state_map_app; exact (state_map_applies (va, d) Y x _ Hf).
  - exists (va, d), x; split; [| exact Hx]; apply state_map_disjoint_applies; [| exact Hf].
    intros [[_ P] | [_ P]]; apply Hdis; [left | right]; exact P.
Qed.

Lemma seat_keeps_node (K : val -> Prop) q p A l A' fp x :
  kind_closed K -> (forall t bc b, vp_applies q bc (BDead TShr) -> K (VBorrow t bc) -> K (VBorrow t (seat q b bc))) ->
  shr_seat q p A l A' -> fp_applies fp A x -> K x -> exists fp' x', fp_applies fp' A' x' /\ K x'.
Proof.
  intros HK Hseat (pi & v & om & t & bc & Hr & _ & _ & Hsb & Hh & Hq & ->) Hf Hx.
  pose proof Hr as (bg & _ & _ & Hv).
  assert (Hom : exists fp1 x1, fp_applies fp1 om x1 /\ K x1).
  { inversion Hsb as [pi0 l0 v0 o0 | pi0 v0 l0 o0 o1 Hna Hnl Hfr Hu | pi0 v0 l0 o0 r i dp2 lk vk Ea Hnl Hfr Ed Hlk]; subst.
    - exists fp, x; split; assumption.
    - apply state_updates_write in Hu as [_ ->]; exact (wrap_keeps_node _ _ _ _ _ _ _ HK Hv Hf Hx).
    - destruct fp as [[n y | k | r' k] d]; [exists (Inframes n y, d) | exists (Anon k, d) | exists (InAbs (S r') k, d)];
        exists x; (split; [destruct Hf as [b [Hb Hd]]; exists b; split; assumption | exact Hx]). }
  destruct Hom as (fp1 & x1 & Hf1 & Hx1); destruct fp1 as [va d].
  destruct (val_addr_eq_dec va (Inframes 0 InVar)) as [-> | Hne].
  - destruct d as [| seg s'].
    + rewrite (fp_applies_det _ _ _ _ Hf1 Hh) in Hx1.
      exists hp, (VBorrow t (seat q (BShared l (ty_of v)) bc)); split; [exact (state_map_applies _ _ _ (fun _ => _) Hh) | exact (Hseat _ _ _ Hq Hx1)].
    + destruct (below_seat _ _ (fun _ => BShared l (ty_of v)) _ _ _ _ _ Hq (fp_applies_below _ [] _ _ _ _ Hh Hf1)) as (q' & l' & a & _ & _ & _ & Hd').
      exists (Inframes 0 InVar, seg :: s'), x1; split; [| exact Hx1].
      exact (fp_applies_app hp (seg :: s') _ _ _ (state_map_applies _ _ _ (fun _ => VBorrow t (seat q (BShared l (ty_of v)) bc)) Hh) Hd').
  - exists (va, d), x1; split; [| exact Hx1].
    apply state_map_disjoint_applies; [intros [[E _] | [E _]]; simpl in E; congruence | exact Hf1].
Qed.

Lemma closed_shr_loan k : kind_closed (is_shr_loan k).
Proof. intros x seg s f Hx; inversion Hx; subst; destruct seg as [| [| [| n]] | q]; simpl; constructor. Qed.

Lemma closed_mut_loan k : kind_closed (fun x => exists t, x = VMutLoan k t).
Proof. intros x seg s f (t & ->); exists t; destruct seg as [| [| [| n]] | q]; reflexivity. Qed.

Lemma closed_mut_bor k : kind_closed (has_mut_entry k).
Proof.
  intros x seg s f Hx; inversion Hx as [? t bc q' a He]; subst.
  destruct seg as [| [| [| n]] | q]; simpl; try exact Hx.
  unfold content_map; destruct (viewpoint_eq_dec q' q) as [-> | Hne].
  - exact (HasMutEntry _ _ _ _ _ (content_upd_applies _ _ _ (entry_map (val_map s f)) He)).
  - exact (HasMutEntry _ _ _ _ _ (content_upd_other _ _ _ _ _ Hne He)).
Qed.

Lemma seat_keeps_labels q p A l A' k :
  shr_seat q p A l A' ->
  (state_contains_shr_loan k A -> state_contains_shr_loan k A') /\
  (state_contains_mut_loan k A -> state_contains_mut_loan k A') /\
  (state_contains_mut_bor k A -> state_contains_mut_bor k A').
Proof.
  intro Hs; split; [| split].
  - intro H; inversion H as [? ? fp x Hf Hx]; subst; destruct (seat_keeps_node _ _ _ _ _ _ _ _ (closed_shr_loan k) ltac:(intros t bc b _ C; inversion C) Hs Hf Hx)
      as (fp' & x' & Hf' & Hx'); exact (SCSL _ _ _ _ Hf' Hx').
  - intro H; inversion H as [? ? fp t Hf]; subst; destruct (seat_keeps_node _ _ _ _ _ _ _ _ (closed_mut_loan k) ltac:(intros t' bc b _ (t0 & E); discriminate E) Hs Hf (ex_intro _ t eq_refl))
      as (fp' & x' & Hf' & t' & ->); exact (SCML _ _ _ _ Hf').
  - assert (Hk : forall t bc b, vp_applies q bc (BDead TShr) -> has_mut_entry k (VBorrow t bc) -> has_mut_entry k (VBorrow t (seat q b bc))).
    { intros t bc b Hq C; inversion C as [? ? ? q' a He]; subst.
      assert (Hne : q' <> q) by (intros ->; pose proof (vp_applies_det _ _ _ _ He Hq) as E; discriminate E).
      exact (HasMutEntry _ _ _ _ _ (content_upd_other _ _ _ _ _ Hne He)). }
    intro H; inversion H as [? ? fp x Hf Hx]; subst.
    destruct (seat_keeps_node _ _ _ _ _ _ _ _ (closed_mut_bor k) Hk Hs Hf Hx) as (fp' & x' & Hf' & Hx'); exact (SCMB _ _ _ _ Hf' Hx').
Qed.

(** ** Rules that change values in place

    As [MoveCase], with the left value related to the right one by [R]
    instead of equal; abstraction roots map to abstraction roots.  The
    seat is stated per side ([seated]): the two top-frame references may
    differ. *)

(** Where a read from frame 1 lands: in frame 1's value, or below a shared
    loan it jumped to. *)
Definition landed (o : state) (va : val_addr) (dp : direct_path) : Prop :=
  (exists x, va = Inframes 1 x) \/ exists dq1 dq2 l u, dp = dq1 ++ PiUnloan :: dq2 /\ fp_applies (va, dq1) o (VShrLoan l u).

Lemma landed_push o pi seg : landed o (fst pi) (snd pi) -> landed o (fst (push_backf seg pi)) (snd (push_backf seg pi)).
Proof.
  destruct pi as [va d]; unfold push_backf, push_back; cbn [fst snd].
  intros [(x & Ex) | (dq1 & dq2 & l & u & Ed & Hd)]; [left; exists x; exact Ex |].
  right; exists dq1, (dq2 ++ [seg]), l, u; split; [rewrite Ed, <- app_assoc; reflexivity | exact Hd].
Qed.

Lemma pa_landed o pi v0 pc pi' :
  place_address_aux o pi v0 pc MImm pi' -> fp_applies pi o v0 ->
  (landed o (fst pi) (snd pi) \/ exists l u, v0 = VShrLoan l u) ->
  landed o (fst pi') (snd pi') \/ exists l u, fp_applies pi' o (VShrLoan l u).
Proof.
  intro H; remember MImm as k eqn:Ek; induction H as [o pi v k | o pi v t p k pi' H IH | o pi v t p k pi' H IH | o pi v0 v1 p k pi' H IH
                 | o pi v0 v1 p k pi' H IH | o pi v p l pi' Hp H IH | o pi t bc q l v p k pi' He Hk H IH
                 | o pi pi' t bc q l u v p pi'' He Hv H IH]; intros Hf Hl; subst.
  - destruct Hl as [Hl | (l & u & ->)]; [left; exact Hl | right; exists l, u; exact Hf].
  - apply IH; [reflexivity | apply (fp_applies_push _ _ _ _ _ Hf); repeat constructor |].
    destruct Hl as [Hl | (l & u & E)]; [left; exact (landed_push _ _ _ Hl) | discriminate E].
  - apply IH; [reflexivity | apply (fp_applies_push _ _ _ _ _ Hf); repeat constructor |].
    destruct Hl as [Hl | (l & u & E)]; [left; exact (landed_push _ _ _ Hl) | discriminate E].
  - apply IH; [reflexivity | apply (fp_applies_push _ _ _ _ _ Hf); repeat constructor |].
    destruct Hl as [Hl | (l & u & E)]; [left; exact (landed_push _ _ _ Hl) | discriminate E].
  - apply IH; [reflexivity | apply (fp_applies_push _ _ _ _ _ Hf); repeat constructor |].
    destruct Hl as [Hl | (l & u & E)]; [left; exact (landed_push _ _ _ Hl) | discriminate E].
  - apply IH; [reflexivity | apply (fp_applies_push _ _ _ _ _ Hf); repeat constructor |].
    left; destruct Hl as [Hl | (l' & u & E)]; [exact (landed_push _ _ _ Hl) |].
    destruct pi as [va d]; right; exists d, [], l', u; split; [reflexivity | rewrite <- E; exact Hf].
  - apply IH; [reflexivity | apply (fp_applies_push _ _ _ _ _ Hf); eapply DPUnbor; [exact He | constructor] |].
    destruct Hl as [Hl | (l' & u & E)]; [left; exact (landed_push _ _ _ Hl) | discriminate E].
  - apply IH; [reflexivity | exact Hv | right; exists l, v; reflexivity].
Qed.

Lemma read1_landed o p pi v : read1 o p pi v -> (forall l u, v <> VShrLoan l u) -> landed o (fst pi) (snd pi).
Proof.
  intros (bigv & Hg & Hpa & Hv) Hnl.
  destruct (pa_landed _ _ _ _ _ Hpa (ex_intro _ bigv (conj Hg (DPNil _))) (or_introl (or_introl (ex_intro _ (snd p) eq_refl))))
    as [H | (l & u & Hu)]; [exact H | exfalso; exact (Hnl l u (fp_applies_det _ _ _ _ Hv Hu))].
Qed.

Definition seated (q : viewpoint) (b : borrow_entry) (o o' : state) : Prop :=
  exists t bc, fp_applies hp o (VBorrow t bc) /\ vp_applies q bc (BDead TShr) /\ o' = state_write hp o (VBorrow t (seat q b bc)).

Section GenCase.
Variables (A B : state) (AR : val_addr -> list dp_segment -> full_path -> Prop) (R : val -> val -> Prop).
Hypothesis HAR_get : forall va pre q x, AR va pre q -> state_get_va va B = Some x ->
  exists x' y, dp_applies pre x x' /\ fp_applies q A y /\ R y x'.
Hypothesis HAR_total : forall va x d l u, state_get_va va B = Some x -> dp_applies d x (VShrLoan l u) ->
  exists pre s q, d = pre ++ s /\ AR va pre q.
Hypothesis HAR_frame : forall n x, AR (Inframes n x) [] (Inframes n x, []).
Hypothesis HAR_nonabs : forall va pre q, AR va pre q -> (forall r i, va <> InAbs r i) -> forall r i, fst q <> InAbs r i.
Hypothesis HAR_abs : forall r i pre q, AR (InAbs r i) pre q -> pre = [] /\ exists r' i', fst q = InAbs r' i'.
Hypothesis HAR_nontop : forall va pre q, AR va pre q -> ~ top_frame va -> ~ top_frame (fst q).
Hypothesis R_ty : forall x y, R x y -> ty_of x = ty_of y.
Hypothesis R_step : forall vl vr seg ur, R vl vr -> dp_applies [seg] vr ur -> exists ul, dp_applies [seg] vl ul /\ R ul ur.
Hypothesis R_bor : forall vl t bc q l u, R vl (VBorrow t bc) -> vp_applies q bc (BShared l u) ->
  exists t' bc' u', vl = VBorrow t' bc' /\ vp_applies q bc' (BShared l u').
Hypothesis R_loan : forall vl l u, R vl (VShrLoan l u) -> exists u', vl = VShrLoan l u'.
Hypothesis R_notloan : forall vl vr, R vl vr -> (forall l u, vr <> VShrLoan l u) -> forall l u, vl <> VShrLoan l u.
Hypothesis R_clean : forall vl vr, R vl vr -> no_bottoms vr -> no_mut_loans vr -> no_bottoms vl /\ no_mut_loans vl.
Hypothesis R_dead : forall vl t bc q, R vl (VBorrow t bc) -> vp_applies q bc (BDead TShr) ->
  exists t' bc', vl = VBorrow t' bc' /\ vp_applies q bc' (BDead TShr).
(** The seated label is a shared loan of both states, or fresh in both. *)
Definition lab_ok (l : loc) : Prop :=
  (state_contains_shr_loan l A /\ state_contains_shr_loan l B) \/ (~ state_contains_loc l A /\ ~ state_contains_loc l B).

Hypothesis Hseat : forall q l T A' B', lab_ok l -> seated q (BShared l T) A A' -> seated q (BShared l T) B B' -> post_ok A B B' -> le_sharp A' B'.
Hypothesis Hwrap : forall q l T va pre dp q0 ul ur A1 B1 A' B', lab_ok l -> AR va pre q0 -> (forall r i, va <> InAbs r i) -> ~ top_frame va ->
  landed B va (pre ++ dp) -> no_bottoms ur ->
  fp_applies (fst q0, snd q0 ++ dp) A ul -> fp_applies (va, pre ++ dp) B ur -> R ul ur -> (forall l0 v0, ur <> VShrLoan l0 v0) ->
  state_updates (fst q0, snd q0 ++ dp) A (VShrLoan l ul) A1 -> state_updates (va, pre ++ dp) B (VShrLoan l ur) B1 ->
  seated q (BShared l T) A1 A' -> seated q (BShared l T) B1 B' -> post_ok A B B' -> le_sharp A' B'.
Hypothesis Habs : forall q l T C A' B', lab_ok l -> (forall x e, In e C -> val_contains_loc x e -> state_contains_loc x A \/ x = l) ->
  seated q (BShared l T) (push_abs C A) A' -> seated q (BShared l T) (push_abs C B) B' -> post_ok A B B' -> le_sharp A' B'.

Lemma R_path d vl vr ur : R vl vr -> dp_applies d vr ur -> exists ul, dp_applies d vl ul /\ R ul ur.
Proof.
  revert vl vr; induction d as [| seg d IH]; intros vl vr H Hd; [inversion Hd; subst; exists vl; split; [constructor | exact H] |].
  change (seg :: d) with ([seg] ++ d) in Hd; destruct (dp_applies_split _ _ _ _ Hd) as (y & Hy & Hd').
  destruct (R_step _ _ _ _ H Hy) as (yl & Hyl & Ry); destruct (IH yl y Ry Hd') as (ul & Hul & Ru).
  exists ul; split; [exact (dp_applies_app [seg] d _ _ _ Hyl Hul) | exact Ru].
Qed.

Lemma gen_at pre s q0 pi x : AR (fst pi) pre q0 -> snd pi = pre ++ s -> fp_applies pi B x ->
  exists y, fp_applies (fst q0, snd q0 ++ s) A y /\ R y x.
Proof.
  destruct pi as [va d]; simpl; intros H -> [b [Hg Hd]]; simpl in Hg, Hd; destruct (HAR_get _ _ _ _ H Hg) as (x' & y0 & Hx' & Hy0 & R0).
  destruct (dp_applies_split _ _ _ _ Hd) as (z & Hz & Hs); rewrite (dp_applies_det _ _ _ _ Hz Hx') in Hs.
  destruct (R_path _ _ _ _ R0 Hs) as (y & Hy & Ry); exists y; split; [exact (fp_applies_app _ _ _ _ _ Hy0 Hy) | exact Ry].
Qed.

Lemma gen_root n x b : state_get_va (Inframes n x) B = Some b -> exists y, fp_applies (Inframes n x, []) A y /\ R y b.
Proof. intro Hg; destruct (HAR_get _ _ _ _ (HAR_frame n x) Hg) as (x' & y & Hx' & Hy & Ry); apply dp_nil_eq in Hx'; subst x'; exists y; split; assumption. Qed.

Lemma gen_read p pi v : not_nested A -> read1 B p pi v ->
  exists pre s q0 vl, AR (fst pi) pre q0 /\ snd pi = pre ++ s /\ read1 A p (fst q0, snd q0 ++ s) vl /\ R vl v.
Proof.
  intros Hn (bigv & Hg & Hpa & Hv).
  destruct (gen_root _ _ _ Hg) as (bl & Hroot & R0).
  set (VR := fun pil vl pi0 vr => R vl vr /\ exists pre s q0, AR (fst pi0) pre q0 /\ snd pi0 = pre ++ s /\ pil = (fst q0, snd q0 ++ s)).
  destruct (read_sim_aux A B VR eq Hn) with (pi := (Inframes 1 (snd p), @nil dp_segment)) (vr := bigv) (pc := fst p) (pi' := pi)
              (pil := (Inframes 1 (snd p), @nil dp_segment)) (vl := bl) as (pil' & vl' & Hpal & Hfpl & Hrel).
  - intros pil vl pi0 vr seg ur _ _ [Rv (pre & s & q0 & H0 & E0 & ->)] Hd; left.
    destruct (R_step _ _ _ _ Rv Hd) as (ul & Hul & Ru); exists ul; split; [exact Hul |].
    split; [exact Ru | exists pre, (s ++ [seg]), q0; split; [exact H0 | split; [exact (push_snd _ _ _ _ E0) |]]].
    unfold push_backf, push_back; simpl; rewrite app_assoc; reflexivity.
  - intros pil vl pi0 t bc q l u _ _ [Rv _] He; left; destruct (R_bor _ _ _ _ _ _ Rv He) as (t' & bc' & u' & -> & He').
    exists t', bc', l, u'; split; [reflexivity | split; [exact He' | reflexivity]].
  - intros [va d] l w Hf l' <-; pose proof Hf as [b [Hb Hd]]; cbn [fst snd] in Hb, Hd.
    destruct (HAR_total _ _ _ _ _ Hb Hd) as (pre & s & q0 & -> & H0).
    destruct (gen_at pre s q0 (va, pre ++ s) _ H0 eq_refl Hf) as (y & Hy & Ry); destruct (R_loan _ _ _ Ry) as [u' ->].
    exists (fst q0, snd q0 ++ s), u'; split; [exact Hy | split; [exact Ry | exists pre, s, q0; split; [exact H0 | split; reflexivity]]].
  - exact Hpa.
  - exists bigv; split; [exact Hg | constructor].
  - exact Hroot.
  - split; [exact R0 | exists [], [], (Inframes 1 (snd p), []); split; [apply HAR_frame | split; reflexivity]].
  - destruct (Hrel _ Hv) as [Rv (pre & s & q0 & H0 & E0 & ->)]; exists pre, s, q0, vl'; split; [exact H0 | split; [exact E0 | split; [| exact Rv]]].
    exists bl; split; [destruct Hroot as [b [Hb Hd]]; inversion Hd; subst; exact Hb |]; split; [exact Hpal | exact Hfpl].
Qed.

Lemma gen_hold q t bc : fp_applies hp B (VBorrow t bc) -> vp_applies q bc (BDead TShr) ->
  exists t' bc', fp_applies hp A (VBorrow t' bc') /\ vp_applies q bc' (BDead TShr).
Proof.
  intros [b [Hb Hd]] Hq; inversion Hd; subst.
  destruct (gen_root _ _ _ Hb) as (y & Hy & Ry).
  destruct (R_dead _ _ _ _ Ry Hq) as (t' & bc' & -> & Hq'); exists t', bc'; split; assumption.
Qed.

Lemma gen_case : shr_case' A B.
Proof.
  intros Hw q p l B' Hs Hfresh; pose proof Hw as (Hlw & _ & _ & _ & H0).
  assert (H0B : top_noshr B).
  { intros x dp l0 u [b [Hb Hd]]; destruct (gen_root _ _ _ Hb) as (y & Hy & Ry).
    destruct Hy as [b' [Hb' Hd']]; cbn [fst snd] in Hb', Hd'; inversion Hd'; subst.
    destruct (R_path _ _ _ _ Ry Hd) as (ul & Hul & Ru); destruct (R_loan _ _ _ Ru) as [u' ->].
    exact (H0 x dp l0 u' (ex_intro _ _ (conj Hb' Hul))). }
  destruct Hs as (pi & v & om & t & bc & Hr & Hnb & Hnm & Hsb & Hh & Hq & ->).
  pose proof (read1_not_top _ _ _ _ H0B Hr) as Hnt.
  destruct (gen_read _ _ _ (loans_wf_not_nested _ Hlw) Hr) as (pre & s & q0 & vl & H0q & Epi & Hrl & Rv).
  pose proof (HAR_nontop _ _ _ H0q Hnt) as Hntl.
  destruct (R_clean _ _ Rv Hnb Hnm) as [Hnbl Hnml].
  pose proof (R_ty _ _ Rv) as Ety.
  pose proof Hrl as (bg & _ & _ & Hvl).
  pose proof Hr as (bg' & _ & _ & Hv).
  set (b := BShared l (ty_of v)).
  assert (Hpost : (forall x, state_contains_loc x om -> state_contains_loc x B \/ ~ state_contains_loc x A) ->
            (state_contains_loc l B \/ ~ state_contains_loc l A) ->
            post_ok A B (state_write hp om (VBorrow t (seat q b bc)))).
  { intros Hom Hl x Hc; destruct (hold_locs _ _ _ _ _ _ Hh Hc Hq eq_refl) as [C | C]; [exact (Hom _ C) | simpl in C; subst x; exact Hl]. }
  assert (Hhb : fp_applies hp B (VBorrow t bc) ->
            exists t' bc', fp_applies hp A (VBorrow t' bc') /\ vp_applies q bc' (BDead TShr)) by (intro H; exact (gen_hold _ _ _ H Hq)).
  inversion Hsb as [pi0 l0 v0 o0 | pi0 v0 l0 o0 o1 Hna Hnl Hfr Hu | pi0 v0 l0 o0 r i dp2 lk vk Ea Hnl Hfr Ed Hlk]; subst.
  - (* the right reuses a loan: so does the left *)
    destruct (R_loan _ _ _ Rv) as [u' ->].
    destruct (Hhb Hh) as (t' & bc' & Hha & Hq').
    exists l, (state_write hp A (VBorrow t' (seat q (BShared l (ty_of (VShrLoan l u'))) bc'))); split.
    + exists (fst q0, snd q0 ++ s), (VShrLoan l u'), A, t', bc'; repeat split; try assumption; apply ShrBorrowReuse.
    + apply (Hseat q l (ty_of (VShrLoan l v0))); [left; split; [exact (SCSL _ _ _ _ Hvl (IsShrLoan_ _ _)) | exact (SCSL _ _ _ _ Hv (IsShrLoan_ _ _))] | exists t', bc'; split; [exact Hha | split; [exact Hq' | rewrite Ety; reflexivity]] | exists t, bc; split; [exact Hh | split; [exact Hq | reflexivity]] |].
      apply Hpost; [intros x C; left; exact C | left; exact (SCL _ _ _ _ Hv (IsShrLoan _ _))].
  - (* the right wraps in place: so does the left *)
    apply state_updates_write in Hu as [[u [Hu Ht]] ->].
    assert (Hhb' : fp_applies hp B (VBorrow t bc))
      by (destruct Hh as [b0 [Hb0 Hd0]]; exists b0; split; [| exact Hd0]; rewrite <- Hb0; symmetry;
          apply (state_map_get_other pi); intro E; apply Hnt; exists InVar; rewrite <- E; reflexivity).
    destruct (Hhb Hhb') as (t' & bc' & Hha & Hq').
    set (A1 := state_write (fst q0, snd q0 ++ s) A (VShrLoan l vl)).
    assert (Hha1 : fp_applies hp A1 (VBorrow t' bc'))
      by exact (state_map_disjoint_applies (fst q0, snd q0 ++ s) hp A _ (fun _ => VShrLoan l vl) (fp_disjoint_sym _ _ (not_top_disjoint (fst q0, snd q0 ++ s) Hntl)) Hha).
    exists l, (state_write hp A1 (VBorrow t' (seat q b bc'))); split.
    + exists (fst q0, snd q0 ++ s), vl, A1, t', bc'.
      split; [exact Hrl |]; split; [exact Hnbl |]; split; [exact Hnml |]; split.
      * apply ShrBorrowWrap; [exact (HAR_nonabs _ _ _ H0q Hna) | exact (R_notloan _ _ Rv Hnl) | exact (Hfresh Hfr) |].
        apply state_updates_write; split; [exists vl; split; [exact Hvl | reflexivity] | reflexivity].
      * split; [exact Hha1 | split; [exact Hq' | unfold b; rewrite Ety; reflexivity]].
    + destruct pi as [va d]; simpl in Epi; subst d.
      apply (Hwrap q l (ty_of v) va pre s q0 vl v A1 (state_write (va, pre ++ s) B (VShrLoan l v))); try assumption.
      * right; split; [exact (Hfresh Hfr) | exact Hfr].
      * exact (read1_landed _ _ _ _ Hr Hnl).
      * apply state_updates_write; split; [exists vl; split; [exact Hvl | reflexivity] | reflexivity].
      * apply state_updates_write; split; [exists u; split; [exact Hu | exact Ht] | reflexivity].
      * exists t', bc'; split; [exact Hha1 | split; [exact Hq' | reflexivity]].
      * exists t, bc; split; [exact Hh | split; [exact Hq | reflexivity]].
      * apply Hpost; [| right; exact (Hfresh Hfr)].
        intros x C.
        destruct (state_updates_locs _ _ _ _ _ (proj2 (state_updates_write _ B (VShrLoan l v) _) (conj (ex_intro _ u (conj Hu Ht)) eq_refl)) C) as [C' | C'];
          [left; exact C' |].
        apply vcl_shr_loan in C' as [-> | C']; [right; exact (Hfresh Hfr) | left; exact (fp_applies_locs _ _ _ _ Hv C')].
  - (* the right mints through an abstraction: so does the left *)
    destruct pi as [va d]; cbn [fst snd] in Ea, Ed, Epi, Hlk, H0q, Hrl, Hnt, Hntl, Hvl |- *; subst va d.
    destruct (HAR_abs _ _ _ _ H0q) as [-> (r' & i' & Eq0)]; cbn [app] in Ed |- *; subst s.
    assert (Hhb' : fp_applies hp B (VBorrow t bc)) by exact (proj1 (fp_push_abs_nonabs _ _ _ B _ hp_nonabs) Hh).
    destruct (Hhb Hhb') as (t' & bc' & Hha & Hq').
    destruct (gen_at [] [] q0 (InAbs r i, []) _ H0q eq_refl Hlk) as (y & Hy & Ry); destruct (R_loan _ _ _ Ry) as [vk' ->].
    pose proof (R_ty _ _ Ry) as Etk; simpl in Etk.
    destruct q0 as [va0 d0]; cbn [fst snd] in *; subst va0; rewrite app_nil_r in Hy.
    pose proof Hw as (_ & _ & Haw & _); pose proof (abs_loan_root _ _ _ _ _ _ Haw Hy) as ->.
    set (Cl := [VBorrow (ty_of vk) (SingleBorrow VPEpsilon (BShared lk (ty_of vk))); VShrLoan l (sym_of (ty_of v))]).
    exists l, (state_write hp (push_abs Cl A) (VBorrow t' (seat q b bc'))); split.
    + exists (InAbs r' i', PiUnloan :: dp2), vl, (push_abs Cl A), t', bc'.
      split; [exact Hrl |]; split; [exact Hnbl |]; split; [exact Hnml |]; split.
      * unfold Cl; rewrite <- Etk, <- Ety.
        exact (ShrBorrowAbs (InAbs r' i', PiUnloan :: dp2) vl l A r' i' dp2 lk vk' eq_refl (R_notloan _ _ Rv Hnl) (Hfresh Hfr) eq_refl Hy).
      * split; [exact (proj2 (fp_push_abs_nonabs _ _ _ A _ hp_nonabs) Hha) | split; [exact Hq' | unfold b; rewrite Ety; reflexivity]].
    + apply (Habs q l (ty_of v) Cl); [right; split; [exact (Hfresh Hfr) | exact Hfr] | | | |].
      * intros x e [<- | [<- | []]] C.
        -- left; apply vcl_borrow in C as (q' & b' & He' & C); inversion He'; subst; simpl in C; subst x; exact (SCL _ _ _ _ Hy (IsShrLoan _ _)).
        -- apply vcl_shr_loan in C as [-> | C]; [right; reflexivity | exfalso; exact (sym_of_no_locs _ _ C)].
      * exists t', bc'; split; [exact (proj2 (fp_push_abs_nonabs _ _ _ A _ hp_nonabs) Hha) | split; [exact Hq' | reflexivity]].
      * exists t, bc; split; [exact Hh | split; [exact Hq | reflexivity]].
      * apply Hpost; [| right; exact (Hfresh Hfr)].
        intros x C; destruct (scl_push_abs _ _ _ C) as [C' | (e & He & C')]; [left; exact C' |].
        destruct He as [<- | [<- | []]].
        -- left; apply vcl_borrow in C' as (q' & b' & He & C'); inversion He; subst; simpl in C'; subst x; exact (SCL _ _ _ _ Hlk (IsShrLoan _ _)).
        -- apply vcl_shr_loan in C' as [-> | C']; [right; exact (Hfresh Hfr) | exfalso; exact (sym_of_no_locs _ _ C')].
Qed.

End GenCase.

Lemma gen_root_get A B (AR : val_addr -> full_path -> Prop) (R : val -> val -> Prop) :
  (forall va q x, AR va q -> state_get_va va B = Some x -> exists y, fp_applies q A y /\ R y x) ->
  forall va pre q x, at_root AR va pre q -> state_get_va va B = Some x -> exists x' y, dp_applies pre x x' /\ fp_applies q A y /\ R y x'.
Proof. intros H va pre q x [-> Hq] Hg; destruct (H _ _ _ Hq Hg) as (y & Hy & Ry); exists x, y; split; [constructor | split; assumption]. Qed.

Lemma gen_root_total B (AR : val_addr -> full_path -> Prop) :
  (forall va x d l u, state_get_va va B = Some x -> dp_applies d x (VShrLoan l u) -> exists q, AR va q) ->
  forall va x d l u, state_get_va va B = Some x -> dp_applies d x (VShrLoan l u) -> exists pre s q, d = pre ++ s /\ at_root AR va pre q.
Proof. intros H va x d l u Hg Hd; destruct (H _ _ _ _ _ Hg Hd) as [q Hq]; exists [], d, q; split; [reflexivity | split; [reflexivity | exact Hq]]. Qed.

Lemma seated_det q b Y Y1 Y2 : seated q b Y Y1 -> seated q b Y Y2 -> Y1 = Y2.
Proof. intros (t & bc & H & _ & ->) (t' & bc' & H' & _ & ->); pose proof (fp_applies_det _ _ _ _ H H') as E; injection E as -> ->; reflexivity. Qed.

(** A write below the top frame's reference, outside its seated entry,
    commutes with seating it. *)
Lemma seated_write q b Y Y' g w u :
  seated q b Y Y' -> fp_applies g Y u -> (fst g <> Inframes 0 InVar \/ snd g <> []) -> ty_of w = ty_of u ->
  seated q b (state_write g Y w) (state_write g Y' w) /\ fp_applies g Y' u.
Proof.
  intros (t & bc & Hh & Hq & ->) Hu Hg Ht; destruct g as [va d]; cbn [fst snd] in Hg.
  destruct (val_addr_eq_dec va (Inframes 0 InVar)) as [-> | Hne].
  - destruct d as [| seg s]; [destruct Hg as [C | C]; exfalso; apply C; reflexivity |].
    destruct (below_seat _ _ (fun _ => b) _ _ _ _ _ Hq (fp_applies_below _ [] _ _ _ _ Hh Hu)) as (q' & l' & a & -> & Hne & Ha & Hd').
    set (bc2 := content_upd q' (entry_map (val_map s (fun _ => w))) bc).
    assert (Hq2 : vp_applies q bc2 (BDead TShr)) by exact (content_upd_other _ _ _ _ _ (fun C => Hne (eq_sym C)) Hq).
    assert (EY : state_write (@pair val_addr direct_path (Inframes 0 InVar) (PiUnbor q' :: s)) Y w = state_write hp Y (VBorrow t bc2))
      by exact (state_write_nest _ [] (PiUnbor q' :: s) _ _ _ Hh).
    split.
    + unfold seated; exists t, bc2; rewrite EY.
      assert (Hw0 : fp_applies hp (state_write hp Y (VBorrow t (seat q b bc))) (VBorrow t (seat q b bc)))
        by exact (state_map_applies _ _ _ (fun _ => VBorrow t (seat q b bc)) Hh).
      assert (Hw2 : fp_applies hp (state_write hp Y (VBorrow t bc2)) (VBorrow t bc2)) by exact (state_map_applies _ _ _ (fun _ => VBorrow t bc2) Hh).
      split; [exact Hw2 | split; [exact Hq2 |]].
      rewrite (state_write_nest _ [] (PiUnbor q' :: s) _ _ _ Hw0), !state_write_write.
      f_equal; unfold val_set; simpl; unfold content_map, seat, bc2; f_equal; apply content_upd_comm; congruence.
    + exact (fp_applies_app hp (PiUnbor q' :: s) _ _ _ (state_map_applies _ _ _ (fun _ => VBorrow t (seat q b bc)) Hh) Hd').
  - assert (Hdis : fp_disjoint hp (va, d)) by (intros [[E _] | [E _]]; simpl in E; congruence).
    split.
    + exists t, bc; split; [exact (state_map_disjoint_applies _ _ _ _ _ (fp_disjoint_sym _ _ Hdis) Hh) | split; [exact Hq |]].
      apply state_write_comm; exact (fp_disjoint_sym _ _ Hdis).
    + exact (state_map_disjoint_applies _ _ _ _ _ Hdis Hu).
Qed.

(** ** One value replaced by a leaf

    [leafrel f P x y]: [y] is [x], or [x] with a subvalue [u] satisfying [P]
    replaced by the leaf [f u]. *)
Section LeafRel.
Variables (f : val -> val) (P : val -> Prop).
Hypothesis Hf_leaf : forall u seg y, ~ dp_applies [seg] (f u) y.
Hypothesis Hf_ty : forall u, ty_of (f u) = ty_of u.
Hypothesis Hf_loan : forall u l w, f u <> VShrLoan l w.
Hypothesis Hf_bor : forall u t bc, f u <> VBorrow t bc.
Hypothesis HP_loan : forall u l w, P u -> u <> VShrLoan l w.
Hypothesis HP_clean : forall u, P u -> bt (f u) \/ (nob bt u /\ nob mut_loan u).

Definition leafrel (x y : val) : Prop := x = y \/ exists dq u, dp_applies dq x u /\ P u /\ y = val_set dq x (f u).

Lemma leaf_updates dq x u : dp_applies dq x u -> val_updates dq x (f u) (val_set dq x (f u)).
Proof. intro H; apply val_updates_set; split; [exists u; split; [exact H | apply Hf_ty] | reflexivity]. Qed.

Lemma leafrel_ty x y : leafrel x y -> ty_of x = ty_of y.
Proof. intros [-> | (dq & u & Hd & _ & ->)]; [reflexivity | symmetry; exact (val_set_ty dq x u (f u) Hd (Hf_ty u))]. Qed.

Lemma leafrel_step vl vr seg ur : leafrel vl vr -> dp_applies [seg] vr ur -> exists ul, dp_applies [seg] vl ul /\ leafrel ul ur.
Proof.
  intros [-> | (dq & u & Hd & Hp & ->)] Hs; [exists ur; split; [exact Hs | left; reflexivity] |].
  destruct dq as [| s0 dq]; [inversion Hd; subst; exfalso; exact (Hf_leaf _ _ _ Hs) |].
  destruct (val_updates_child _ _ _ _ _ _ _ (leaf_updates _ _ _ Hd) Hs) as (ul & Hul & [[-> Hu] | [_ ->]]).
  - exists ul; split; [exact Hul |]; right; exists dq, u; pose proof (dp_applies_cons_step _ _ _ _ _ Hd Hul) as Hd'.
    split; [exact Hd' | split; [exact Hp |]]; apply val_updates_set in Hu as [_ ->]; reflexivity.
  - exists ur; split; [exact Hul | left; reflexivity].
Qed.

Lemma leafrel_nonleaf x y : leafrel x y -> (forall u, y <> f u) -> x = y \/ exists s0 dq w, val_updates (s0 :: dq) x w y.
Proof.
  intros [-> | (dq & u & Hd & _ & ->)] Hy; [left; reflexivity | right].
  destruct dq as [| s0 dq]; [inversion Hd; subst; exfalso; exact (Hy _ eq_refl) |].
  exists s0, dq, (f u); exact (leaf_updates _ _ _ Hd).
Qed.

Lemma leafrel_bor vl t bc q l u : leafrel vl (VBorrow t bc) -> vp_applies q bc (BShared l u) ->
  exists t' bc' u', vl = VBorrow t' bc' /\ vp_applies q bc' (BShared l u').
Proof.
  intros H He; destruct (leafrel_nonleaf _ _ H (fun u0 E => Hf_bor u0 t bc (eq_sym E))) as [-> | (s0 & dq & w & Hu)];
    [exists t, bc, u; split; [reflexivity | exact He] |].
  inversion Hu; subst.
  match goal with Hb : borrow_updates ?q0 _ _ _ |- _ =>
    destruct (viewpoint_eq_dec q q0) as [-> | Hne];
    [pose proof (vp_applies_det _ _ _ _ He (borrow_updates_new _ _ _ _ Hb)) as E; discriminate E |];
    eexists _, _, u; split; [reflexivity | exact (borrow_updates_back _ _ _ _ _ _ Hb Hne He)] end.
Qed.

Lemma leafrel_loan vl l u : leafrel vl (VShrLoan l u) -> exists u', vl = VShrLoan l u'.
Proof.
  intro H; destruct (leafrel_nonleaf _ _ H (fun u0 E => Hf_loan u0 l u (eq_sym E))) as [-> | (s0 & dq & w & Hu)]; [exists u; reflexivity |].
  inversion Hu; subst; eexists; reflexivity.
Qed.

Lemma leafrel_notloan vl vr : leafrel vl vr -> (forall l u, vr <> VShrLoan l u) -> forall l u, vl <> VShrLoan l u.
Proof.
  intros [-> | (dq & u & Hd & Hp & ->)] Hv l' u' E; [exact (Hv _ _ E) | subst vl].
  destruct dq as [| s0 dq].
  - inversion Hd; subst; exact (HP_loan _ _ _ Hp eq_refl).
  - inversion Hd; subst; exact (Hv l' _ eq_refl).
Qed.

Lemma leafrel_clean vl vr : leafrel vl vr -> no_bottoms vr -> no_mut_loans vr -> no_bottoms vl /\ no_mut_loans vl.
Proof.
  intros [-> | (dq & u & Hd & Hp & ->)] Hb Hm; [split; assumption |].
  pose proof (val_updates_applies _ _ _ _ (leaf_updates _ _ _ Hd)) as Hfu.
  destruct (HP_clean u Hp) as [Hf | [Hnb Hnm]].
  - exfalso; apply Hb; destruct Hf as [(t & Et) | (t & bc & Et & Hdead)];
      [left; exists dq, t; rewrite <- Et; exact Hfu | right; exists dq, t, bc; split; [rewrite <- Et; exact Hfu | exact Hdead]].
  - split.
    + apply no_bottoms_clean; exact (unset_nob bt dq vl u (f u) bt_shape Hd (Hf_ty u) (proj1 (no_bottoms_clean _) Hb) Hnb).
    + apply no_mut_loans_nob; exact (unset_nob mut_loan dq vl u (f u) mut_loan_shape' Hd (Hf_ty u) (proj1 (no_mut_loans_nob _) Hm) Hnm).
Qed.

Lemma leafrel_dead vl t bc q k : leafrel vl (VBorrow t bc) -> vp_applies q bc (BDead k) ->
  exists t' bc', vl = VBorrow t' bc' /\ vp_applies q bc' (BDead k).
Proof.
  intros [-> | (dq & u & Hd & _ & E)] He; [exists t, bc; split; [reflexivity | exact He] |].
  destruct dq as [| s0 dq]; [inversion Hd; subst; exfalso; exact (Hf_bor _ _ _ (eq_sym E)) |].
  assert (Hdr : dead_ref q k (val_map (s0 :: dq) (fun _ => f u) vl)) by (unfold val_set in E; rewrite <- E; exact He).
  apply dead_ref_map in Hdr; destruct vl; try contradiction; eexists _, _; split; [reflexivity | exact Hdr].
Qed.

End LeafRel.

Definition symrel := leafrel (fun u => VSymbolic (ty_of u)) (fun u => val_has_no_locs u /\ no_bottoms u).

Ltac leaf_args := first
  [ exact sym_leaf | intro; reflexivity | intros ? ? ? E; discriminate E
  | intros u ? ? [Hn _] E; subst u; exact (Hn _ (VCL _ [] _ _ (DPNil _) (IsShrLoan _ _)))
  | intros u [Hn Hb]; right; split; [exact (proj1 (no_bottoms_clean _) Hb) | exact (proj1 (no_mut_loans_nob _) (no_locs_no_mut_loans _ Hn))] ].

Definition abs_shift_path (fp : full_path) : full_path :=
  match fst fp with InAbs r i => (InAbs (S r) i, snd fp) | _ => fp end.

Lemma push_abs_shift_applies C o fp v : fp_applies fp o v -> fp_applies (abs_shift_path fp) (push_abs C o) v.
Proof. destruct fp as [[n x | i | r i] d]; intros [b [Hb Hd]]; exists b; split; assumption. Qed.

Lemma push_abs_shift_write C o fp w : state_write (abs_shift_path fp) (push_abs C o) w = push_abs C (state_write fp o w).
Proof.
  destruct fp as [[n x | i | r i] d]; [apply write_push_abs_nonabs; intros ? ? E; discriminate E .. |].
  destruct o as [fr an ab]; unfold state_write, state_map, abs_shift_path; simpl; unfold get_abs; simpl.
  destruct (nth_error ab r) as [a |]; simpl; [destruct (nth_error a i) |]; reflexivity.
Qed.

Lemma hold_not_plain Y q b Y' g u :
  seated q b Y Y' -> fp_applies g Y u -> no_bottoms u -> fst g <> Inframes 0 InVar \/ snd g <> [].
Proof.
  intros (t & bc & Hh & Hq & _) Hu Hb; destruct g as [va [| s0 d]]; [| right; discriminate].
  destruct (val_addr_eq_dec va (Inframes 0 InVar)) as [-> | Hne]; [| left; exact Hne].
  rewrite (fp_applies_det _ _ _ _ Hu Hh) in Hb; exfalso; apply Hb; right; exists [], t, bc; split; [constructor | exists q, TShr; exact Hq].
Qed.

(** ** One value moved to the anons *)

Lemma outer_below_unbor a q b v f : has_outer_loan_b (val_map (a ++ PiUnbor q :: b) f v) = has_outer_loan_b v.
Proof.
  revert v; induction a as [| s0 a IH]; intro v; simpl.
  - destruct v; reflexivity.
  - destruct s0 as [| [| [| n]] | q']; destruct v; simpl; rewrite ?IH; reflexivity.
Qed.

Lemma seated_push_anon q b x Y Y' : seated q b Y Y' -> seated q b (push_anon x Y) (push_anon x Y').
Proof.
  intros (t & bc & Hh & Hq & ->); exists t, bc; split; [exact Hh | split; [exact Hq |]].
  symmetry; exact (write_shift (Inframes 0 InVar) [] x _ _).
Qed.

Lemma hold_bot_contra q b x Y t Z u : seated q b (push_anon x (state_write hp Y (VBot t))) Z -> fp_applies hp Y u -> False.
Proof.
  intros (t' & bc & Hh & _ & _) Hu.
  assert (H1 : fp_applies hp (push_anon x (state_write hp Y (VBot t))) (VBot t))
    by exact (proj2 (fp_applies_shift (Inframes 0 InVar) [] x _ _) (state_write_applies _ _ _ (VBot t) Hu)).
  pose proof (fp_applies_det _ _ _ _ Hh H1) as E; discriminate E.
Qed.

(** ** One entry of a reference updated *)

Definition upd_node (q : viewpoint) (h : borrow_entry -> borrow_entry) (u : val) : val :=
  match u with VBorrow t bc => VBorrow t (content_upd q h bc) | _ => u end.

Lemma upd_node_ty q h t bc b : vp_applies q bc b -> entry_mode (h b) = entry_mode b ->
  ty_of (upd_node q h (VBorrow t bc)) = ty_of (VBorrow t bc).
Proof.
  intros He Hm; simpl; rewrite (content_upd_ext_at q bc b h (fun _ => h b) He eq_refl).
  rewrite (borrow_updates_view _ _ _ _ _ (borrow_updates_intro _ _ _ (h b) He) He Hm); reflexivity.
Qed.

Section EntRel.
Variables (qf : viewpoint) (h : borrow_entry -> borrow_entry) (Pe : borrow_entry -> Prop).
Hypothesis Hh_mode : forall b, Pe b -> entry_mode (h b) = entry_mode b.
Hypothesis Hh_mut : forall b l a, Pe b -> h b = BMut l a -> exists l', b = BMut l' a.
Hypothesis Hh_shr : forall b l u, Pe b -> h b <> BShared l u.
Hypothesis Hh_dead : forall b, Pe b -> h b <> BDead TShr.
Notation g := (upd_node qf h).

Definition entrel (x y : val) : Prop :=
  x = y \/ exists dq t bc b, dp_applies dq x (VBorrow t bc) /\ vp_applies qf bc b /\ Pe b /\ y = val_map dq g x.

Lemma entrel_updates dq x t bc b : dp_applies dq x (VBorrow t bc) -> vp_applies qf bc b -> Pe b ->
  val_updates dq x (g (VBorrow t bc)) (val_map dq g x).
Proof.
  intros H He Hp; rewrite (val_map_at _ _ _ _ H); apply val_updates_set.
  split; [exists (VBorrow t bc); split; [exact H | exact (upd_node_ty _ _ _ _ _ He (Hh_mode _ Hp))] | reflexivity].
Qed.

Lemma entrel_ty x y : entrel x y -> ty_of x = ty_of y.
Proof.
  intros [-> | (dq & t & bc & b & Hd & He & Hp & ->)]; [reflexivity |].
  symmetry; exact (val_map_ty _ _ _ _ Hd (upd_node_ty _ _ _ _ _ He (Hh_mode _ Hp))).
Qed.

Lemma entrel_step vl vr seg ur : entrel vl vr -> dp_applies [seg] vr ur -> exists ul, dp_applies [seg] vl ul /\ entrel ul ur.
Proof.
  intros [-> | (dq & t & bc & b & Hd & He & Hp & ->)] Hs; [exists ur; split; [exact Hs | left; reflexivity] |].
  destruct dq as [| s0 dq].
  - inversion Hd; subst; exists ur; split; [| left; reflexivity].
    refine (upd_node_back qf h _ _ _ _ _ _ Hs); intros b' l a Hb' E.
    rewrite (vp_applies_det _ _ _ _ Hb' He) in E |- *; exact (Hh_mut _ _ _ Hp E).
  - destruct (val_updates_child _ _ _ _ _ _ _ (entrel_updates _ _ _ _ _ Hd He Hp) Hs) as (ul & Hul & [[-> Hu] | [_ ->]]).
    + exists ul; split; [exact Hul |]; right; pose proof (dp_applies_cons_step _ _ _ _ _ Hd Hul) as Hd'.
      exists dq, t, bc, b; split; [exact Hd' | split; [exact He | split; [exact Hp |]]].
      apply val_updates_set in Hu as [_ ->]; symmetry; exact (val_map_at _ _ _ _ Hd').
    + exists ur; split; [exact Hul | left; reflexivity].
Qed.

Lemma entrel_bor vl t bc q l u : entrel vl (VBorrow t bc) -> vp_applies q bc (BShared l u) ->
  exists t' bc' u', vl = VBorrow t' bc' /\ vp_applies q bc' (BShared l u').
Proof.
  intros [-> | (dq & t0 & bc0 & b & Hd & He0 & Hp & E)] He; [exists t, bc, u; split; [reflexivity | exact He] |].
  destruct dq as [| s0 dq].
  - inversion Hd; subst; simpl in E; injection E as -> ->.
    destruct (viewpoint_eq_dec q qf) as [-> | Hne].
    + destruct (content_upd_same _ _ _ _ He) as [b0 [Hb0 Eb]]; rewrite (vp_applies_det _ _ _ _ Hb0 He0) in Eb.
      destruct (Hh_shr _ _ _ Hp (eq_sym Eb)).
    + exists t0, bc0, u; split; [reflexivity | exact (content_upd_back _ _ _ _ _ Hne He)].
  - pose proof (entrel_updates _ _ _ _ _ Hd He0 Hp) as Hu; rewrite <- E in Hu; inversion Hu; subst.
    match goal with Hb : borrow_updates ?q0 _ _ _ |- _ =>
      destruct (viewpoint_eq_dec q q0) as [-> | Hne];
      [pose proof (vp_applies_det _ _ _ _ He (borrow_updates_new _ _ _ _ Hb)) as E'; discriminate E' |];
      eexists _, _, u; split; [reflexivity | exact (borrow_updates_back _ _ _ _ _ _ Hb Hne He)] end.
Qed.

Lemma entrel_loan vl l u : entrel vl (VShrLoan l u) -> exists u', vl = VShrLoan l u'.
Proof.
  intros [-> | (dq & t & bc & b & Hd & He & Hp & E)]; [exists u; reflexivity |].
  destruct dq as [| s0 dq]; [inversion Hd; subst; discriminate E |].
  pose proof (entrel_updates _ _ _ _ _ Hd He Hp) as Hu; rewrite <- E in Hu; inversion Hu; subst; eexists; reflexivity.
Qed.

Lemma entrel_notloan vl vr : entrel vl vr -> (forall l u, vr <> VShrLoan l u) -> forall l u, vl <> VShrLoan l u.
Proof.
  intros [-> | (dq & t & bc & b & Hd & _ & _ & ->)] Hv l' u' E; [exact (Hv _ _ E) | subst vl].
  destruct dq as [| s0 dq]; inversion Hd; subst; exact (Hv l' _ eq_refl).
Qed.

Lemma entrel_dead vl t bc q : entrel vl (VBorrow t bc) -> vp_applies q bc (BDead TShr) ->
  exists t' bc', vl = VBorrow t' bc' /\ vp_applies q bc' (BDead TShr).
Proof.
  intros [-> | (dq & t0 & bc0 & b & Hd & He0 & Hp & E)] He; [exists t, bc; split; [reflexivity | exact He] |].
  destruct dq as [| s0 dq].
  - inversion Hd; subst; simpl in E; injection E as -> ->.
    destruct (viewpoint_eq_dec q qf) as [-> | Hne].
    + destruct (content_upd_same _ _ _ _ He) as [b0 [Hb0 Eb]]; rewrite (vp_applies_det _ _ _ _ Hb0 He0) in Eb.
      destruct (Hh_dead _ Hp (eq_sym Eb)).
    + exists t0, bc0; split; [reflexivity | exact (content_upd_back _ _ _ _ _ Hne He)].
  - assert (Hdr : dead_ref q TShr (val_map (s0 :: dq) g vl)) by (rewrite <- E; exact He).
    apply dead_ref_map in Hdr; destruct vl; try contradiction; eexists _, _; split; [reflexivity | exact Hdr].
Qed.

End EntRel.

(** ** One mutable entry relabelled *)

Section RelRel.
Variables (qf : viewpoint) (l0 l1 : loc).
Notation g := (relabel_node qf l1).
Notation relrel := (entrel qf (set_label l1) (fun b => exists a, b = BMut l0 a)).

Lemma relabel_node_ty u : ty_of (g u) = ty_of u.
Proof. destruct u; simpl; try reflexivity; rewrite view_upd; reflexivity. Qed.

Lemma relrel_nob_at (Bp : val -> Prop) dq x t bc :
  (forall x y, node_shape y = node_shape x -> Bp x -> Bp y) ->
  dp_applies dq x (VBorrow t bc) -> (Bp (VBorrow t bc) -> Bp (g (VBorrow t bc))) ->
  nob Bp (val_map dq g x) -> nob Bp x.
Proof.
  intros Hshape Hd Hg Hr; rewrite (val_map_at _ _ _ _ Hd) in Hr; change (nob Bp (val_set dq x (g (VBorrow t bc)))) in Hr.
  intros d z Hz Bz; destruct (dp_cases dq d) as [[s' ->] | [(seg & s' & ->) | Hdis]].
  - destruct (dp_applies_split _ _ _ _ Hz) as (y & Hy & Hs); rewrite (dp_applies_det _ _ _ _ Hy Hd) in Hs.
    assert (Hy' : dp_applies dq (val_set dq x (g (VBorrow t bc))) (g (VBorrow t bc)))
      by (apply val_updates_applies with x; apply val_updates_set; split; [exists (VBorrow t bc); split; [exact Hd | apply relabel_node_ty] | reflexivity]).
    destruct s' as [| seg s''].
    + inversion Hs; subst; exact (Hr _ _ Hy' (Hg Bz)).
    + exact (Hr _ _ (dp_applies_app _ _ _ _ _ Hy' (proj2 (relabel_node_applies_any _ _ _ _ _ _) Hs)) Bz).
  - destruct (dp_applies_split _ _ _ _ Hd) as (y & Hy & Hs); rewrite (dp_applies_det _ _ _ _ Hy Hz) in Hs.
    apply (Hr d (val_map (seg :: s') (fun _ => g (VBorrow t bc)) z)).
    + unfold val_set; rewrite val_map_app; exact (val_map_applies _ _ _ _ Hz).
    + apply (Hshape z); [exact (node_shape_map seg s' (fun _ => g (VBorrow t bc)) z _ Hs (relabel_node_ty _)) | exact Bz].
  - exact (Hr _ _ (val_map_disjoint_applies _ _ _ _ _ Hdis Hz) Bz).
Qed.

Lemma relrel_clean vl vr : relrel vl vr -> no_bottoms vr -> no_mut_loans vr -> no_bottoms vl /\ no_mut_loans vl.
Proof.
  intros [-> | (dq & t & bc & b & Hd & He & [a ->] & ->)] Hb Hm; [split; assumption |].
  split.
  - apply no_bottoms_clean; refine (relrel_nob_at bt _ _ _ _ bt_shape Hd _ (proj1 (no_bottoms_clean _) Hb)).
    intros [(t' & E) | (t' & bc' & E & (q' & k & Hdq))]; [discriminate E | injection E as <- <-].
    right; exists t, (content_upd qf (set_label l1) bc); split; [reflexivity |].
    destruct (viewpoint_eq_dec q' qf) as [-> | Hne]; [pose proof (vp_applies_det _ _ _ _ Hdq He) as E'; discriminate E' |].
    exists q', k; exact (content_upd_other _ _ _ _ _ Hne Hdq).
  - apply no_mut_loans_nob; refine (relrel_nob_at mut_loan _ _ _ _ mut_loan_shape' Hd _ (proj1 (no_mut_loans_nob _) Hm)).
    intros (l & t' & E); discriminate E.
Qed.

End RelRel.

Lemma seated_upd_any q b qf h b0 Y Y' fp' :
  seated q b Y Y' -> fea_applies (fea_of fp' qf) Y b0 -> b0 <> BDead TShr -> entry_mode (h b0) = entry_mode b0 ->
  seated q b (state_map fp' (upd_node qf h) Y) (state_map fp' (upd_node qf h) Y') /\ fea_applies (fea_of fp' qf) Y' b0.
Proof.
  intros HY Hf Hb0 Hm; destruct (fea_applies_inv _ _ _ Hf) as (t0 & bc0 & Hp & He); rewrite fea_path_of in Hp; rewrite fea_vp_of in He.
  assert (Hcase : fp' = hp \/ (fst fp' <> Inframes 0 InVar \/ snd fp' <> [])).
  { destruct fp' as [va [| s0 d]]; [| right; right; discriminate].
    destruct (val_addr_eq_dec va (Inframes 0 InVar)) as [-> | Hne]; [left; reflexivity | right; left; exact Hne]. }
  destruct Hcase as [-> | Hne].
  - destruct HY as (t & bc & Hh & Hq & ->); pose proof (fp_applies_det _ _ _ _ Hp Hh) as E; injection E as -> ->.
    assert (Hqq : qf <> q) by (intros ->; exact (Hb0 (vp_applies_det _ _ _ _ He Hq))).
    pose proof (state_write_applies _ _ _ (VBorrow t (seat q b bc)) Hh) as Hh'.
    rewrite (state_map_at _ _ _ _ Hh), (state_map_at _ _ _ _ Hh'), state_write_write.
    split.
    + exists t, (content_upd qf h bc); split; [exact (state_write_applies _ _ _ _ Hh) |].
      split; [exact (content_upd_other _ _ _ _ _ (fun E => Hqq (eq_sym E)) Hq) |].
      rewrite state_write_write; f_equal; simpl; unfold seat; f_equal; apply content_upd_comm; exact Hqq.
    + exact (fea_applies_at _ _ _ _ _ _ Hh' (content_upd_other _ _ _ _ _ Hqq He)).
  - destruct (seated_write _ _ _ _ fp' (upd_node qf h (VBorrow t0 bc0)) _ HY Hp Hne (upd_node_ty _ _ _ _ _ He Hm)) as [HW Hp'].
    rewrite (state_map_at _ _ _ _ Hp), (state_map_at _ _ _ _ Hp'); split; [exact HW | exact (fea_applies_at _ _ _ _ _ _ Hp' He)].
Qed.

Lemma push_abs_shift_map C o fp f : state_map (abs_shift_path fp) f (push_abs C o) = push_abs C (state_map fp f o).
Proof.
  destruct o as [fr an ab]; destruct fp as [[n x | i | r i] d]; unfold state_map, abs_shift_path; simpl.
  - destruct (nth_error fr n); reflexivity.
  - destruct (nth_error an i); reflexivity.
  - unfold get_abs; simpl; destruct (nth_error ab r) as [a |]; simpl; [destruct (nth_error a i) |]; reflexivity.
Qed.

(** * One lemma per refinement rule *)

Ltac abs_inv Hw r := pose proof Hw as (Hlw & Hiw & Haw & Hsp & H0);
  split; [exact (le1_abs_locs_wf _ _ r Haw) | exact (le1_ignored_wf _ _ r Hiw)].


Definition prepend (a : list region_abs) (Y : state) : state := {| frames := frames Y; anons := anons Y; abs := a ++ abs Y |}.

Lemma write_prepend va d a Y w :
  (forall r i, va <> InAbs r i) -> state_write (va, d) (prepend a Y) w = prepend a (state_write (va, d) Y w).
Proof.
  intro H; destruct Y as [fr an ab]; destruct va as [n x | i | r i]; [| | exfalso; exact (H r i eq_refl)];
    unfold state_write, state_map, prepend; simpl; [destruct (nth_error fr n) | destruct (nth_error an i)]; reflexivity.
Qed.

Lemma get_prepend_nonabs va a Y : (forall r i, va <> InAbs r i) -> state_get_va va (prepend a Y) = state_get_va va Y.
Proof. destruct va as [n x | i | r i]; intro H; [reflexivity | reflexivity | exfalso; exact (H r i eq_refl)]. Qed.

Lemma to_abs_le Y v a : to_abs v a -> le1 (push_anon v Y) (prepend a Y).
Proof. intro H; rewrite (state_eta Y); exact (LeToAbs _ _ _ _ _ H). Qed.

Lemma shr_case_LeToAbs frame v anons' abs' (a : list region_abs) :
  to_abs v a ->
  shr_case' {| frames := frame; anons := v :: anons'; abs := abs' |} {| frames := frame; anons := anons'; abs := a ++ abs' |}.
Proof.
  intros Hta.
  set (Y := {| frames := frame; anons := anons'; abs := abs' |}).
  change {| frames := frame; anons := v :: anons'; abs := abs' |} with (push_anon v Y).
  change {| frames := frame; anons := anons'; abs := a ++ abs' |} with (prepend a Y).
  intro Hw.
  assert (HB : abs_locs_wf (prepend a Y) /\ ignored_wf (prepend a Y))
    by (pose proof Hw as (_ & Hiw & Haw & _ & _); split; [exact (le1_abs_locs_wf _ _ (to_abs_le Y v a Hta) Haw) | exact (le1_ignored_wf _ _ (to_abs_le Y v a Hta) Hiw)]).
  destruct HB as [Hab Hig]; revert Hw.
  set (AR := fun (va : val_addr) (q : full_path) =>
    ((forall r i, va <> InAbs r i) /\ q = (anon_shift va, [])) \/
    (exists r i e, va = InAbs r i /\ state_get_va va (prepend a Y) = Some e /\
       ((r < length a /\ exists dq, dp_applies dq v e /\ q = (Anon 0, dq)) \/ (length a <= r /\ q = (InAbs (r - length a) i, []))))).
  apply (move_case (push_anon v Y) (prepend a Y) AR).
  - intros va q x [[Hna ->] | (r & i & e & -> & Hg & [(Hr & dq & Hd & ->) | (Hr & ->)])] Hg'.
    + exists x; split; [cbn [fst]; rewrite get_va_shift, <- (get_prepend_nonabs _ a Y Hna); exact Hg' | constructor].
    + rewrite Hg in Hg'; injection Hg' as <-; exists v; split; [reflexivity | exact Hd].
    + exists x; split; [| constructor]; rewrite Hg in Hg'; injection Hg' as <-; cbn [fst].
      change (match @nth_error region_abs (a ++ abs') r with Some ab => nth_error ab i | None => None end = Some e) in Hg.
      rewrite nth_error_app2 in Hg by exact Hr; exact Hg.
  - intros va x d l u Hg Hd; destruct va as [n y | j | r i].
    1: exists (Inframes n y, []); left; split; [intros ? ? E; discriminate E | reflexivity].
    1: exists (Anon (S j), []); left; split; [intros ? ? E; discriminate E | reflexivity].
    destruct (Nat.lt_ge_cases r (length a)) as [Hr | Hr].
    + pose proof Hg as Hg0.
      change (match @nth_error region_abs (a ++ abs') r with Some ab => nth_error ab i | None => None end = Some x) in Hg.
      rewrite nth_error_app1 in Hg by exact Hr.
      destruct (nth_error a r) as [ar |] eqn:Ear; [| discriminate].
      destruct (to_abs_from _ _ Hta _ _ (nth_error_In _ _ Ear) (nth_error_In _ _ Hg)) as [[dq Hdq] | Hno].
      * exists (Anon 0, dq); right; exists r, i, x; split; [reflexivity | split; [| left; split; [exact Hr | exists dq; split; [exact Hdq | reflexivity]]]].
        exact Hg0.
      * exfalso; apply Hno; exists d, l, u; exact Hd.
    + exists (InAbs (r - length a) i, []); right; exists r, i, x; split; [reflexivity | split; [exact Hg | right; split; [exact Hr | reflexivity]]].
  - intros n y; left; split; [intros ? ? E; discriminate E | reflexivity].
  - intros va q [[_ ->] | (r & i & e & -> & _)] Hna; [destruct va; simpl; intros r i E; [discriminate E | discriminate E | exact (Hna r i E)] | exfalso; exact (Hna r i eq_refl)].
  - intros va q [[_ ->] | (r & i & e & -> & _ & [(_ & dq & _ & ->) | (_ & ->)])] Hnt; simpl;
      [destruct va; simpl; [exact Hnt | intros (y & E); discriminate E | intros (y & E); discriminate E] | intros (y & E); discriminate E | intros (y & E); discriminate E].
  - exact Hab.
  - exact Hig.
  - intros W _.
    assert (E1 : state_write hp (push_anon v Y) W = push_anon v (state_write hp Y W)) by exact (write_shift (Inframes 0 InVar) [] v Y W).
    rewrite E1, (write_prepend _ _ _ _ _ hp_nonabs); apply rt_step; exact (to_abs_le _ _ _ Hta).
  - intros va q dp l' u A1 B1 W [[Hna ->] | (r & i & e & -> & _)] Hna' _ _ _ HuA HuB _; [| exfalso; exact (Hna' r i eq_refl)].
    apply state_updates_write in HuA as [_ ->]; apply state_updates_write in HuB as [_ ->]; cbn [fst snd app] in *.
    rewrite write_shift, (write_prepend _ _ _ _ _ Hna).
    assert (E1 : forall Z, state_write hp (push_anon v Z) W = push_anon v (state_write hp Z W)) by (intro Z; exact (write_shift (Inframes 0 InVar) [] v Z W)).
    rewrite E1, (write_prepend _ _ _ _ _ hp_nonabs); apply rt_step; exact (to_abs_le _ _ _ Hta).
  - intros C W _.
    assert (E1 : state_write hp (push_abs C (push_anon v Y)) W = push_anon v (state_write hp (push_abs C Y) W))
      by exact (write_shift (Inframes 0 InVar) [] v (push_abs C Y) W).
    rewrite E1, write_hp_push_abs, write_hp_push_abs, (write_prepend _ _ _ _ _ hp_nonabs).
    set (Z := state_write hp Y W).
    eapply rt_trans; [apply rt_step; exact (to_abs_le (push_abs C Z) _ _ Hta) |].
    unfold prepend, push_abs; cbn [frames anons abs].
    apply rt_step, LePermAbs, Permutation_sym, Permutation_middle.
Qed.

Lemma shr_case_LeToSymbolic fp v ov os :
  fp_applies fp ov v -> state_updates fp ov (VSymbolic (ty_of v)) os ->
  val_has_no_locs v -> no_bottoms v -> no_ignored v -> (forall ta tb, ty_of v <> TPair ta tb) ->
  shr_case' ov os.
Proof.
  intros Hfp Hup Hnl Hnb Hni Hnp; apply state_updates_write in Hup as [_ ->].
  set (w := VSymbolic (ty_of v)).
  assert (Hrule : forall g Y, fp_applies g Y v -> le_sharp Y (state_write g Y w)).
  { intros g Y Hg; apply rt_step, (LeToSymbolic g v); try assumption.
    apply state_updates_write; split; [exists v; split; [exact Hg | reflexivity] | reflexivity]. }
  assert (Hrep : forall q b g Y Y' Z, seated q b Y Y' -> fp_applies g Y v -> seated q b (state_write g Y w) Z -> le_sharp Y' Z).
  { intros q b g Y Y' Z HY Hg HZ.
    destruct (seated_write _ _ _ _ g w v HY Hg (hold_not_plain _ _ _ _ _ _ HY Hg Hnb) eq_refl) as [HY' Hg'].
    rewrite (seated_det _ _ _ _ _ HZ HY'); exact (Hrule _ _ Hg'). }
  apply (gen_case ov (state_write fp ov w) (at_root (fun va q => q = (va, []))) symrel).
  - apply gen_root_get; intros va q x -> Hg; destruct fp as [vf df]; pose proof Hfp as [r [Hr Hdr]]; cbn [fst snd] in Hr, Hdr.
    destruct (val_addr_eq_dec va vf) as [-> | Hne].
    + rewrite (state_write_get_same (vf, df) _ _ _ Hr) in Hg; injection Hg as <-.
      exists r; split; [exists r; split; [exact Hr | apply DPNil] |]; right; exists df, v; repeat split; assumption.
    + unfold state_write in Hg; rewrite (state_map_get_other (vf, df) va ov _ Hne) in Hg.
      exists x; split; [exists x; split; [exact Hg | apply DPNil] | left; reflexivity].
  - apply gen_root_total; intros va x d l u _ _; exists (va, []); reflexivity.
  - intros n x; split; reflexivity.
  - intros va pre q [_ ->] H; exact H.
  - intros r i pre q [-> ->]; split; [reflexivity | exists r, i; reflexivity].
  - intros va pre q [_ ->] H; exact H.
  - apply leafrel_ty; leaf_args.
  - apply leafrel_step; leaf_args.
  - apply leafrel_bor; leaf_args.
  - apply leafrel_loan; leaf_args.
  - apply leafrel_notloan; leaf_args.
  - apply leafrel_clean; leaf_args.
  - intros ? ? ? ?; apply leafrel_dead; leaf_args.
  - intros q l T0 A' B' _ HA HB _; exact (Hrep q _ fp ov A' B' HA Hfp HB).
  - intros q l' T0 va pre dp q0 ul ur A1 B1 A' B' _ [-> ->] Hna Hnt _ _ Hul Hur Rv Hnlr HuA HuB HA HB _; cbn [fst snd app] in *.
    set (b := BShared l' T0).
    apply state_updates_write in HuA as [_ ->]; apply state_updates_write in HuB as [_ ->].
    destruct fp as [vf df]; pose proof Hfp as [r [Hr Hdr]]; cbn [fst snd] in Hr, Hdr.
    assert (Hdisj : fp_disjoint (va, dp) (vf, df) ->
              le_sharp A' B').
    { intro Hdis.
      assert (Eur : ur = ul) by exact (fp_applies_det _ _ _ _ Hur (state_map_disjoint_applies _ _ _ _ _ (fp_disjoint_sym _ _ Hdis) Hul)).
      subst ur; rewrite (state_write_comm (va, dp) (vf, df) _ _ _ Hdis) in HB.
      exact (Hrep q b (vf, df) _ A' B' HA (state_map_disjoint_applies _ _ _ _ _ Hdis Hfp) HB). }
    destruct (val_addr_eq_dec va vf) as [<- | Hne]; [| apply Hdisj; intros [[E _] | [E _]]; simpl in E; congruence].
    destruct (dp_cases df dp) as [[s' ->] | [(seg & s' & ->) | Hdis]].
    + destruct s' as [| seg s'].
      * rewrite app_nil_r in *; assert (Eur : ur = w) by exact (fp_applies_det _ _ _ _ Hur (state_write_applies _ _ _ w Hfp)).
        rewrite (fp_applies_det _ _ _ _ Hul Hfp) in *; subst ur.
        assert (Hg : fp_applies (va, df ++ [PiUnloan]) (state_write (va, df) ov (VShrLoan l' v)) v)
          by exact (fp_applies_app (va, df) [PiUnloan] _ _ _ (state_write_applies _ _ _ (VShrLoan l' v) Hfp) (DPUnloan _ _ _ _ (DPNil _))).
        refine (Hrep q b _ _ A' B' HA Hg _).
        rewrite (state_write_nest _ _ _ _ _ _ (state_write_applies _ _ _ (VShrLoan l' v) Hfp)), !state_write_write.
        rewrite state_write_write in HB; unfold val_set; simpl; exact HB.
      * exfalso; destruct Hur as [b0 [Hb0 Hd0]]; cbn [fst snd] in Hb0, Hd0; rewrite (state_write_get_same (va, df) _ _ _ Hr) in Hb0; injection Hb0 as <-.
        pose proof (val_map_below _ _ _ _ _ _ Hdr Hd0) as Hs; inversion Hs.
    + pose proof (fp_applies_below _ _ _ _ _ _ Hul Hfp) as Hs.
      assert (Eur : ur = val_set (seg :: s') ul w).
      { apply (fp_applies_det _ _ _ _ Hur); unfold state_write; rewrite state_map_app; exact (state_map_applies (va, dp) ov ul _ Hul). }
      subst ur.
      assert (Hg : fp_applies (va, dp ++ PiUnloan :: seg :: s') (state_write (va, dp) ov (VShrLoan l' ul)) v)
        by exact (fp_applies_app (va, dp) (PiUnloan :: seg :: s') _ _ _ (state_write_applies _ _ _ (VShrLoan l' ul) Hul) (DPUnloan _ _ _ _ Hs)).
      refine (Hrep q b _ _ A' B' HA Hg _).
      rewrite (state_write_nest _ _ _ _ _ _ (state_write_applies _ _ _ (VShrLoan l' ul) Hul)), state_write_write.
      rewrite (state_write_nest va dp (seg :: s') _ _ _ Hul), state_write_write in HB; exact HB.
    + apply Hdisj; intros [[_ P] | [_ P]]; apply Hdis; [right | left]; exact P.
  - intros q l T0 C A' B' _ _ HA HB _; set (b := BShared l T0).
    assert (E : push_abs C (state_write fp ov w) = state_write (abs_shift_path fp) (push_abs C ov) w) by (symmetry; apply push_abs_shift_write).
    rewrite E in HB.
    exact (Hrep q b (abs_shift_path fp) (push_abs C ov) A' B' HA (push_abs_shift_applies _ _ _ _ Hfp) HB).
Qed.

Lemma shr_case_LeMoveValue fp ov ob v :
  fp_applies fp ov v -> state_updates fp ov (VBot (ty_of v)) ob -> ~ has_outer_loan v ->
  ~ (fp_inside_region_abs fp \/ fp_inside_borrowed_val fp) -> (forall ta tb, ty_of v <> TPair ta tb) ->
  shr_case' ov (push_anon v ob).
Proof.
  intros Hfp Hup Hol Hin Hnp; apply state_updates_write in Hup as [_ ->].
  set (T := ty_of v).
  assert (Hfa : forall r i, fst fp <> InAbs r i) by (intros r i E; apply Hin; left; exists r, i; exact E).
  assert (Hvl : forall l w, v <> VShrLoan l w) by (intros l w ->; apply Hol; reflexivity).
  (* the rule replayed: the left moves the same place *)
  assert (Hrep : forall q b Y Y' Z u, seated q b Y Y' -> fp_applies fp Y u -> ~ has_outer_loan u -> ty_of u = T ->
            seated q b (push_anon u (state_write fp Y (VBot T))) Z -> le_sharp Y' Z).
  { intros q b Y Y' Z u HY Hu Hou Htu HZ.
    assert (Hg : fst fp <> Inframes 0 InVar \/ snd fp <> []).
    { destruct fp as [va [| s0 d]]; [| right; discriminate].
      destruct (val_addr_eq_dec va (Inframes 0 InVar)) as [-> | Hne]; [| left; exact Hne].
      exfalso; exact (hold_bot_contra _ _ _ _ _ _ _ HZ Hu). }
    destruct (seated_write _ _ _ _ fp (VBot T) u HY Hu Hg (eq_sym Htu)) as [HW Hu'].
    rewrite (seated_det _ _ _ _ _ HZ (seated_push_anon _ _ u _ _ HW)).
    rewrite <- Htu; apply rt_step, (LeMoveValue fp Y' _ u Hu'); [| exact Hou | exact Hin | rewrite Htu; exact Hnp].
    apply state_updates_write; split; [exists u; split; [exact Hu' | reflexivity] | reflexivity]. }
  intro Hw; pose proof Hw as (_ & _ & _ & _ & H0); revert Hw.
  set (AR := fun (va : val_addr) (q : full_path) =>
    (va = Anon 0 /\ q = fp /\ ~ top_frame (fst fp)) \/ (exists va', va = anon_shift va' /\ q = (va', []))).
  set (bot := fun u : val => VBot (ty_of u)).
  set (Pb := fun u : val => forall l w, u <> VShrLoan l w).
  assert (Hleaf : forall u seg y, ~ dp_applies [seg] (bot u) y) by (intros u seg y H; inversion H).
  apply (gen_case ov (push_anon v (state_write fp ov (VBot T))) (at_root AR) (leafrel bot Pb)).
  - apply gen_root_get; intros va q x [(-> & -> & _) | (va' & -> & ->)] Hg.
    + simpl in Hg; injection Hg as <-; exists v; split; [exact Hfp | left; reflexivity].
    + rewrite get_va_shift in Hg; destruct fp as [vf df]; pose proof Hfp as [r [Hr Hdr]]; cbn [fst snd] in Hr, Hdr.
      destruct (val_addr_eq_dec va' vf) as [-> | Hne].
      * rewrite (state_write_get_same (vf, df) _ _ _ Hr) in Hg; injection Hg as <-.
        exists r; split; [exists r; split; [exact Hr | apply DPNil] |]; right; exists df, v; split; [exact Hdr | split; [exact Hvl | reflexivity]].
      * unfold state_write in Hg; rewrite (state_map_get_other (vf, df) va' ov _ Hne) in Hg.
        exists x; split; [exists x; split; [exact Hg | apply DPNil] | left; reflexivity].
  - apply gen_root_total; intros va x d l u Hg Hd; destruct (val_addr_eq_dec va (Anon 0)) as [-> | Hne].
    + exists fp; left; split; [reflexivity | split; [reflexivity |]].
      simpl in Hg; injection Hg as <-; intros (y & Ey); destruct fp as [vf df]; simpl in Ey; subst vf.
      exact (H0 y (df ++ d) l u (fp_applies_app _ _ _ _ _ Hfp Hd)).
    + destruct (anon_shift_total _ Hne) as [va' ->]; exists (va', []); right; exists va'; split; reflexivity.
  - intros n x; split; [reflexivity | right; exists (Inframes n x); split; reflexivity].
  - intros va pre q [_ [(-> & -> & _) | (va' & -> & ->)]] Hna; [exact Hfa | intros r i E; apply (Hna r i); simpl in E; subst va'; reflexivity].
  - intros r i pre q [-> Hq]; split; [reflexivity |]; destruct Hq as [(E & _) | (va' & E & ->)];
      [discriminate E | destruct va'; simpl in E; try discriminate E; injection E as E1 E2; subst; eexists _, _; reflexivity].
  - intros va pre q [_ [(-> & -> & Hnt) | (va' & -> & ->)]] Hnt'; [exact Hnt | intros (y & E); apply Hnt'; simpl in E; subst va'; exists y; reflexivity].
  - apply leafrel_ty; intro; reflexivity.
  - apply leafrel_step; first [exact Hleaf | intro; reflexivity].
  - apply leafrel_bor; first [exact Hleaf | intro; reflexivity | intros ? ? ? E; discriminate E].
  - apply leafrel_loan; first [exact Hleaf | intro; reflexivity | intros ? ? ? E; discriminate E].
  - apply leafrel_notloan; first [exact Hleaf | intro; reflexivity | intros ? ? ? E; discriminate E | intros u l w Hp; exact (Hp l w)].
  - apply leafrel_clean; first [exact Hleaf | intro; reflexivity | intros ? ? ? E; discriminate E | intros u l w Hp; exact (Hp l w)
                               | intros u _; left; left; eexists; reflexivity].
  - intros ? ? ? ?; apply leafrel_dead; first [exact Hleaf | intro; reflexivity | intros ? ? ? E; discriminate E].
  - intros q l T0 A' B' _ HA HB _; exact (Hrep q _ ov A' B' v HA Hfp Hol eq_refl HB).
  - intros q l' T0 va pre dp q0 ul ur A1 B1 A' B' _ [-> [(-> & -> & Hfnt) | (va' & -> & ->)]] Hna Hnt Hland Hnbr Hul Hur Rv Hnlr HuA HuB HA HB _;
      cbn [app] in Hland, Hur, HuB; set (b := BShared l' T0).
    + (* the wrap sits inside the moved value *)
      apply state_updates_write in HuA as [_ ->]; apply state_updates_write in HuB as [_ ->].
      destruct Hland as [(x & E) | (dq1 & dq2 & l0 & u0 & -> & Hlk)]; [discriminate E |].
      apply fp_applies_anon0 in Hlk; destruct (no_outer_loan_path _ _ _ _ Hol Hlk) as (a & q' & b' & ->).
      apply fp_applies_anon0 in Hur.
      pose proof (fp_applies_below _ _ _ _ _ _ Hfp Hul) as Hul'.
      rewrite (dp_applies_det _ _ _ _ Hul' Hur) in *.
      set (v1 := val_set ((a ++ PiUnbor q' :: b') ++ PiUnloan :: dq2) v (VShrLoan l' ur)).
      assert (Hty1 : ty_of v1 = T) by exact (val_set_ty _ v ur (VShrLoan l' ur) Hur eq_refl).
      assert (Hou1 : ~ has_outer_loan v1).
      { unfold has_outer_loan, v1, val_set; rewrite <- app_assoc; simpl; rewrite outer_below_unbor; exact Hol. }
      destruct fp as [vf df]; cbn [fst snd] in *.
      rewrite (state_write_nest vf df _ ov v (VShrLoan l' ur) Hfp) in HA; fold v1 in HA.
      refine (Hrep q b _ A' B' v1 HA (state_write_applies _ _ _ _ Hfp) Hou1 Hty1 _).
      rewrite state_write_write; rewrite write_anon0 in HB; exact HB.
    + apply state_updates_write in HuA as [_ ->]; apply state_updates_write in HuB as [_ ->]; cbn [fst snd app] in *.
      rewrite write_shift in HB.
      destruct fp as [vf df]; pose proof Hfp as [r [Hr Hdr]]; cbn [fst snd] in Hr, Hdr.
      assert (Hdisj : fp_disjoint (va', dp) (vf, df) -> le_sharp A' B').
      { intro Hdis; apply fp_applies_shift in Hur.
        assert (Eur : ur = ul) by exact (fp_applies_det _ _ _ _ Hur (state_map_disjoint_applies _ _ _ _ _ (fp_disjoint_sym _ _ Hdis) Hul)).
        subst ur; rewrite (state_write_comm (va', dp) (vf, df) _ _ _ Hdis) in HB.
        exact (Hrep q b _ A' B' v HA (state_map_disjoint_applies _ _ _ _ _ Hdis Hfp) Hol eq_refl HB). }
      destruct (val_addr_eq_dec va' vf) as [<- | Hne]; [| apply Hdisj; intros [[E _] | [E _]]; simpl in E; congruence].
      apply fp_applies_shift in Hur.
      destruct (dp_cases dp df) as [[s' ->] | [(seg & s' & ->) | Hdis]].
      * exfalso; apply Hnbr; left; exists s', T; exact (fp_applies_below _ _ _ _ _ _ Hur (state_write_applies _ _ _ (VBot T) Hfp)).
      * exfalso; pose proof (fp_applies_below _ _ _ _ _ _ (state_write_applies _ _ _ (VBot T) Hfp) Hur) as Hz; inversion Hz.
      * apply Hdisj; intros [[_ P] | [_ P]]; apply Hdis; [left | right]; exact P.
  - intros q l T0 C A' B' _ _ HA HB _; set (b := BShared l T0).
    assert (E : push_abs C (push_anon v (state_write fp ov (VBot T))) = push_anon v (state_write fp (push_abs C ov) (VBot T)))
      by (destruct fp as [vf df]; rewrite (write_push_abs_nonabs _ _ _ _ _ Hfa); reflexivity).
    rewrite E in HB; destruct fp as [vf df].
    exact (Hrep q b _ A' B' v HA (proj2 (fp_push_abs_nonabs _ _ _ _ _ Hfa) Hfp) Hol eq_refl HB).
Qed.

Lemma shr_case_LeMoveEntry va d qf l v o o' :
  ~ fp_inside_region_abs (va, d) -> ~ fp_inside_borrowed_val (va, d) ->
  fea_applies (va, (d, qf)) o (BMut l v) -> state_updates_entry (va, (d, qf)) o (BDead TMut) o' ->
  shr_case' o (push_anon (VBorrow (ty_of v) (SingleBorrow VPEpsilon (BMut l v))) o').
Proof.
  intros Hna Hnb Hb Hup.
  destruct (fea_applies_inv _ _ _ Hb) as (tb & bcb & Hp & He).
  change (fp_applies (va, d) o (VBorrow tb bcb)) in Hp; change (vp_applies qf bcb (BMut l v)) in He.
  pose proof (proj1 (state_updates_entry_kill _ _ _ _ _ Hb eq_refl) Hup) as Eo'; cbn [fea_path fea_vp fst snd] in Eo'; subst o'.
  set (Mv := fun w => VBorrow (ty_of v) (SingleBorrow VPEpsilon (BMut l w))).
  assert (Hfa : forall r i, va <> InAbs r i) by (intros r i E; apply Hna; exists r, i; exact E).
  assert (Hrep : forall qs b Y Y' Z va' d' v', ~ fp_inside_region_abs (va', d') -> ~ fp_inside_borrowed_val (va', d') ->
            seated qs b Y Y' -> fea_applies (va', (d', qf)) Y (BMut l v') -> ty_of v' = ty_of v ->
            seated qs b (push_anon (Mv v') (state_map (va', d') (kill_node qf TMut) Y)) Z -> le_sharp Y' Z).
  { intros qs b Y Y' Z va' d' v' Hna' Hnb' HY Hf' Ht HZ.
    destruct (seated_upd_any _ _ _ (fun _ => BDead TMut) _ _ _ (va', d') HY Hf' ltac:(discriminate) eq_refl) as [HM Hf''].
    rewrite (seated_det _ _ _ _ _ HZ (seated_push_anon _ _ (Mv v') _ _ HM)).
    unfold Mv; rewrite <- Ht; apply rt_step.
    exact (LeMoveEntry (va', (d', qf)) l v' Y' _ Hna' Hnb' Hf'' (proj2 (state_updates_entry_kill _ _ _ _ _ Hf'' eq_refl) eq_refl)). }
  intro Hw; pose proof Hw as (_ & _ & _ & _ & H0); revert Hw.
  set (AR := fun va' pre q' => (va' = Anon 0 /\ pre = [PiUnbor VPEpsilon] /\ q' = (va, d ++ [PiUnbor qf]) /\ ~ top_frame va) \/
                              (pre = [] /\ exists va0, va' = anon_shift va0 /\ q' = (va0, []))).
  set (Pe := fun b => entry_mode b = TMut).
  assert (Hhm : forall b, Pe b -> entry_mode ((fun _ => BDead TMut) b) = entry_mode b) by (intros b E; exact (eq_sym E)).
  assert (Hhu : forall b l0 a, Pe b -> (fun _ => BDead TMut) b = BMut l0 a -> exists l', b = BMut l' a) by (intros ? ? ? _ E; discriminate E).
  assert (Hhs : forall b l0 u, Pe b -> (fun _ => BDead TMut) b <> BShared l0 u) by (intros ? ? ? _ E; discriminate E).
  assert (Hhd : forall b, Pe b -> (fun _ => BDead TMut) b <> BDead TShr) by (intros ? _ E; discriminate E).
  assert (Hx : dp_applies [PiUnbor VPEpsilon] (Mv v) v) by (eapply DPUnbor; [constructor | constructor]).
  apply (gen_case o (push_anon (Mv v) (state_map (va, d) (kill_node qf TMut) o)) AR (entrel qf (fun _ => BDead TMut) Pe)).
  - intros va' pre q' x [(-> & -> & -> & _) | (-> & va0 & -> & ->)] Hg.
    + simpl in Hg; injection Hg as <-; exists v, v; split; [exact Hx |]; split; [| left; reflexivity].
      apply (fp_applies_app (va, d) _ _ _ _ Hp); eapply DPUnbor; [exact He | constructor].
    + rewrite get_va_shift in Hg; pose proof Hp as [r [Hr Hdr]]; cbn [fst snd] in Hr, Hdr.
      destruct (val_addr_eq_dec va0 va) as [-> | Hne].
      * rewrite (state_map_get_same _ _ _ _ _ Hr) in Hg; injection Hg as <-.
        eexists _, r; split; [constructor |]; split; [exists r; split; [exact Hr | apply DPNil] |].
        right; exists d, tb, bcb, (BMut l v); split; [exact Hdr | split; [exact He | split; reflexivity]].
      * rewrite (state_map_get_other (va, d) va0 o _ Hne) in Hg.
        exists x, x; split; [constructor | split; [exists x; split; [exact Hg | apply DPNil] | left; reflexivity]].
  - intros va' x dp l0 u Hg Hd; destruct (val_addr_eq_dec va' (Anon 0)) as [-> | Hne].
    + simpl in Hg; injection Hg as <-; destruct dp as [| seg rest]; [inversion Hd |].
      assert (Es : seg = PiUnbor VPEpsilon /\ dp_applies rest v (VShrLoan l0 u)).
      { inversion Hd; subst; match goal with H : vp_applies _ (SingleBorrow _ _) _ |- _ => inversion H; subst end; split; [reflexivity | assumption]. }
      destruct Es as [-> Hs]; exists [PiUnbor VPEpsilon], rest, (va, d ++ [PiUnbor qf]).
      split; [reflexivity | left; split; [reflexivity | split; [reflexivity | split; [reflexivity |]]]].
      intros (y & Ey); subst va; apply (H0 y (d ++ PiUnbor qf :: rest) l0 u).
      exact (fp_applies_app _ (PiUnbor qf :: rest) _ _ _ Hp (DPUnbor _ _ _ _ _ _ _ He Hs)).
    + destruct (anon_shift_total _ Hne) as [va0 ->]; exists [], dp, (va0, []).
      split; [reflexivity | right; split; [reflexivity | exists va0; split; reflexivity]].
  - intros n x; right; split; [reflexivity | exists (Inframes n x); split; reflexivity].
  - intros va' pre q' [(-> & -> & -> & _) | (-> & va0 & -> & ->)] Hna'; [exact Hfa | intros r i E; apply (Hna' r i); simpl in E; subst va0; reflexivity].
  - intros r i pre q' [(E & _) | (-> & va0 & E & ->)]; [discriminate E | split; [reflexivity |]].
    destruct va0; simpl in E; try discriminate E; injection E as E1 E2; subst; eexists _, _; reflexivity.
  - intros va' pre q' [(-> & -> & -> & Hnt) | (-> & va0 & -> & ->)] Hnt'; [exact Hnt | intros (y & E); apply Hnt'; simpl in E; subst va0; exists y; reflexivity].
  - apply entrel_ty; assumption.
  - apply entrel_step; assumption.
  - apply entrel_bor; assumption.
  - apply entrel_loan; assumption.
  - apply entrel_notloan.
  - intros vl vr [-> | (dq & t & bc & b & Hd & He' & Hpe & ->)] Hnb' Hnm'; [split; assumption | exfalso; apply Hnb'; right].
    exists dq, t, (content_upd qf (fun _ => BDead TMut) bc); split; [| exists qf, TMut; exact (content_upd_applies _ _ _ (fun _ => BDead TMut) He')].
    rewrite (val_map_at _ _ _ _ Hd); change (dp_applies dq (val_set dq vl (upd_node qf (fun _ => BDead TMut) (VBorrow t bc))) (upd_node qf (fun _ => BDead TMut) (VBorrow t bc))).
    apply val_updates_applies with vl; apply val_updates_set.
    split; [exists (VBorrow t bc); split; [exact Hd | exact (upd_node_ty qf (fun _ => BDead TMut) _ _ _ He' (eq_sym Hpe))] | reflexivity].
  - apply entrel_dead; assumption.
  - intros qs l' T A' B' _ HA HB _; exact (Hrep qs _ o A' B' va d v Hna Hnb HA Hb eq_refl HB).
  - intros qs l' T va' pre dp q0 ul ur A1 B1 A' B' _ [(-> & -> & -> & _) | (-> & va0 & -> & ->)] _ _ Hland Hnbr Hul Hur _ _ HuA HuB HA HB _;
      set (b := BShared l' T); apply state_updates_write in HuA as [_ ->]; apply state_updates_write in HuB as [_ ->]; cbn [fst snd app] in *.
    + (* the wrap sits inside the moved entry *)
      apply fp_applies_anon0 in Hur; destruct (dp_applies_split [PiUnbor VPEpsilon] dp _ _ Hur) as (z & Hz & Hs).
      rewrite (dp_applies_det _ _ _ _ Hz Hx) in Hs; clear z Hz Hur.
      rewrite <- app_assoc in Hul; simpl in Hul.
      destruct (dp_applies_split [PiUnbor qf] dp _ _ (fp_applies_below _ _ _ _ _ _ Hp Hul)) as (z & Hz & Hs').
      rewrite (dp_applies_det _ _ _ _ Hz (DPUnbor _ _ _ _ _ _ _ He (DPNil _))) in Hs'; clear z Hz.
      rewrite (dp_applies_det _ _ _ _ Hs' Hs) in *; clear Hs'.
      set (v1 := val_set dp v (VShrLoan l' ur)).
      rewrite <- app_assoc in HA; simpl in HA; rewrite (state_write_nest _ _ _ _ _ _ Hp) in HA.
      set (node1 := val_set (PiUnbor qf :: dp) (VBorrow tb bcb) (VShrLoan l' ur)) in HA.
      assert (Hn1 : fp_applies (va, d) (state_write (va, d) o node1) (VBorrow tb (content_upd qf (entry_map (val_map dp (fun _ => VShrLoan l' ur))) bcb)))
        by exact (state_write_applies _ _ _ node1 Hp).
      refine (Hrep qs b _ A' B' va d v1 Hna Hnb HA (fea_applies_at _ _ _ _ _ _ Hn1 (content_upd_applies _ _ _ _ He)) (val_set_ty _ v ur (VShrLoan l' ur) Hs eq_refl) _).
      replace (state_map (va, d) (kill_node qf TMut) (state_write (va, d) o node1)) with (state_map (va, d) (kill_node qf TMut) o).
      * rewrite write_anon0 in HB; exact HB.
      * rewrite (state_map_at _ _ _ _ Hn1), (state_map_at _ _ _ _ Hp), state_write_write.
        unfold kill_node; rewrite content_upd_comp; reflexivity.
    + rewrite write_shift in HB; apply fp_applies_shift in Hur.
      assert (Hdisj : fp_disjoint (va0, dp) (va, d) -> le_sharp A' B').
      { intro Hdis.
        assert (Eur : ur = ul) by exact (fp_applies_det _ _ _ _ Hur (state_map_disjoint_applies _ _ _ _ _ (fp_disjoint_sym _ _ Hdis) Hul)).
        subst ur; unfold state_write in HB; rewrite (state_map_comm (va0, dp) (va, d) _ _ _ Hdis) in HB.
        refine (Hrep qs b _ A' B' va d v Hna Hnb HA _ eq_refl HB).
        exact (fea_applies_at _ _ _ _ _ _ (state_map_disjoint_applies _ _ _ _ _ Hdis Hp) He). }
      destruct (val_addr_eq_dec va0 va) as [<- | Hne]; [| apply Hdisj; intros [[E _] | [E _]]; simpl in E; congruence].
      destruct (dp_cases dp d) as [[s' ->] | [(seg & s' & ->) | Hdis]].
      * (* the wrap holds the dead entry *)
        exfalso; apply Hnbr; right; exists s', tb, (content_upd qf (fun _ => BDead TMut) bcb).
        split; [exact (fp_applies_below _ _ _ _ _ _ Hur (state_map_applies _ _ _ (kill_node qf TMut) Hp)) |].
        exists qf, TMut; exact (content_upd_applies _ _ _ (fun _ => BDead TMut) He).
      * (* the wrap sits below the reference, outside the moved entry *)
        pose proof (fp_applies_below _ _ _ _ _ _ Hp Hul) as Hs.
        inversion Hs as [| | | | | | t' bc' q'' l'' a'' ? ? He'' Hs'']; subst.
        assert (Hnp : ~ fp_is_prefix (va0, d ++ PiUnbor q'' :: s') (va0, d)) by (intros [_ Hpre]; exact (prefix_strict_contra _ _ _ Hpre)).
        destruct (viewpoint_eq_dec q'' qf) as [-> | Hneq].
        -- exfalso; pose proof (fp_applies_below _ _ _ _ _ _ (state_map_applies _ _ _ (kill_node qf TMut) Hp) Hur) as Hk.
           inversion Hk; subst; match goal with H : vp_applies qf (content_upd _ _ _) _ |- _ =>
             destruct (content_upd_same _ _ _ _ H) as [b0 [_ E]]; discriminate E end.
        -- pose proof (fp_applies_det _ _ _ _ (map_kill_back _ _ _ _ _ _ _ Hp Hnp Hur) Hul) as Eur; subst ur.
           rewrite (map_kill_write _ _ _ _ _ _ _ Hnp), (state_write_nest _ _ _ _ _ _ Hp) in HB.
           rewrite (state_write_nest _ _ _ _ _ _ Hp) in HA.
           refine (Hrep qs b _ A' B' va0 d v Hna Hnb HA _ eq_refl HB).
           exact (fea_applies_at _ _ _ _ _ _ (state_write_applies _ _ _ _ Hp) (content_upd_other _ _ _ _ _ (fun E => Hneq (eq_sym E)) He)).
      * apply Hdisj; intros [[_ P] | [_ P]]; apply Hdis; [left | right]; exact P.
  - intros qs l' T C A' B' _ _ HA HB _.
    assert (Es : abs_shift_path (va, d) = (va, d)) by (destruct va as [n x | i | r i]; [reflexivity | reflexivity | destruct (Hfa r i eq_refl)]).
    assert (E : push_abs C (push_anon (Mv v) (state_map (va, d) (kill_node qf TMut) o)) =
                push_anon (Mv v) (state_map (va, d) (kill_node qf TMut) (push_abs C o)))
      by (pose proof (push_abs_shift_map C o (va, d) (kill_node qf TMut)) as E'; rewrite Es in E'; rewrite E'; reflexivity).
    rewrite E in HB; pose proof (push_abs_shift_applies C _ _ _ Hp) as Hp'; rewrite Es in Hp'.
    exact (Hrep qs _ _ A' B' va d v Hna Hnb HA (fea_applies_at _ _ _ _ _ _ Hp' He) eq_refl HB).
Qed.

Lemma shr_case_LeMergeAbs frame anons' abs_tl a0 a1 a :
  merge_abs a0 a1 a ->
  shr_case' {| frames := frame; anons := anons'; abs := a0 :: a1 :: abs_tl |} {| frames := frame; anons := anons'; abs := a :: abs_tl |}.
Proof.
  intro Hm; apply abs_rule_case.
  - intros e He; apply in_concat in He as (b & [<- | Hb] & Heb); apply in_concat.
    + destruct (merge_abs_in _ _ _ Hm _ Heb) as [H | H]; [exists a0 | exists a1]; split; simpl; auto.
    + exists b; split; [right; right; exact Hb | exact Heb].
  - intros X Y Ef Ea [[Ex Ey] | (C & Ex & Ey)] _ _; rewrite (state_eta X), (state_eta Y), Ef, Ea, Ex, Ey.
    + apply rt_step, LeMergeAbs, Hm.
    + eapply rt_trans; [apply rt_step, LePermAbs, (perm_trans (perm_swap a0 C _) (perm_skip a0 (perm_swap a1 C abs_tl))) |].
      eapply rt_trans; [apply rt_step, LeMergeAbs, Hm |]; apply rt_step, LePermAbs, perm_swap.
  - intro Hw; abs_inv Hw (LeMergeAbs frame anons' abs_tl a0 a1 a Hm).
Qed.

Lemma shr_case_LeReborrowMutBorrow l0 l1 fea v ob0 ob1 :
  ~ state_contains_loc l1 ob0 -> fea_applies fea ob0 (BMut l0 v) -> state_updates_entry fea ob0 (BMut l1 v) ob1 ->
  shr_case' ob0 (push_anon (VBorrow (ty_of v) (SingleBorrow VPEpsilon (BMut l0 (VMutLoan l1 (ty_of v))))) ob1).
Proof.
  intros Hf Hb Hup; destruct fea as [vf [df qf]].
  destruct (fea_applies_inv _ _ _ Hb) as (tb & bcb & Hp & He); cbn [fea_path fea_vp fst snd] in Hp, He.
  assert (Eob1 : ob1 = state_map (vf, df) (relabel_node qf l1) ob0) by exact (proj1 (state_updates_entry_label _ _ _ l1 _ Hb) Hup).
  subst ob1.
  set (Rv := VBorrow (ty_of v) (SingleBorrow VPEpsilon (BMut l0 (VMutLoan l1 (ty_of v))))).
  set (g := relabel_node qf l1).
  assert (HRv : forall d l u, ~ dp_applies d Rv (VShrLoan l u)).
  { intros d l u Hd; inversion Hd as [| | | | | | ? ? ? ? ? ? ? He' Hd']; subst; inversion He'; subst; inversion Hd'. }
  (* the rule replayed on a state holding the same entry, and the states it reaches *)
  assert (Hrep : forall q l T Y Y' Z fp' v', l <> l1 -> ~ state_contains_loc l1 Y -> seated q (BShared l T) Y Y' ->
            fea_applies (fea_of fp' qf) Y (BMut l0 v') -> ty_of v' = ty_of v ->
            seated q (BShared l T) (push_anon Rv (state_map fp' g Y)) Z -> le_sharp Y' Z).
  { intros q l T Y Y' Z fp' v' Hl Hl1 HY Hf' Ht HZ.
    destruct (seated_upd_any _ _ _ (set_label l1) _ _ _ _ HY Hf' ltac:(discriminate) eq_refl) as [HM Hf''].
    rewrite (seated_det _ _ _ _ _ HZ (seated_push_anon _ _ Rv _ _ HM)).
    assert (Hl1' : ~ state_contains_loc l1 Y').
    { destruct HY as (t & bc & Hh & Hq & ->); intro Hc; destruct (hold_locs _ _ _ _ _ _ Hh Hc Hq eq_refl) as [C | C];
        [exact (Hl1 C) | simpl in C; exact (Hl (eq_sym C))]. }
    pose proof (LeReborrowMutBorrow l0 l1 (fea_of fp' qf) v' Y' (state_map fp' g Y') Hl1' Hf''
                  (proj2 (state_updates_entry_label _ _ _ l1 _ Hf'') eq_refl)) as H.
    unfold Rv; rewrite <- Ht; apply rt_step; exact H. }
  assert (Hl1B : state_contains_loc l1 (push_anon Rv (state_map (vf, df) g ob0))).
  { refine (SCL _ (Anon 0, [PiUnbor VPEpsilon]) (VMutLoan l1 (ty_of v)) _ _ (IsMutLoan _ _)).
    exists Rv; split; [reflexivity | eapply DPUnbor; [constructor | constructor]]. }
  assert (Hlab : forall l, lab_ok ob0 (push_anon Rv (state_map (vf, df) g ob0)) l -> l <> l1).
  { intros l [[HlA _] | [_ HlB]] ->; [| exact (HlB Hl1B)].
    inversion HlA as [? ? fp x Hfx Hx]; subst; inversion Hx; subst; exact (Hf (SCL _ _ _ _ Hfx (IsShrLoan _ _))). }
  assert (Hwl1 : forall l P u, l <> l1 -> fp_applies P ob0 u -> ~ state_contains_loc l1 (state_write P ob0 (VShrLoan l u))).
  { intros l P u Hl Hu Hc.
    destruct (state_updates_locs _ _ _ _ _ (proj2 (state_updates_write P ob0 (VShrLoan l u) _) (conj (ex_intro _ u (conj Hu eq_refl)) eq_refl)) Hc) as [C | C];
      [exact (Hf C) |].
    apply vcl_shr_loan in C as [C | C]; [exact (Hl (eq_sym C)) | exact (Hf (fp_applies_locs _ _ _ _ Hu C))]. }
  intro Hw; pose proof Hw as (_ & _ & _ & _ & H0); revert Hw.
  assert (Hhm : forall b, (exists a, b = BMut l0 a) -> entry_mode (set_label l1 b) = entry_mode b) by (intros b [a ->]; reflexivity).
  assert (Hhu : forall b l a, (exists a', b = BMut l0 a') -> set_label l1 b = BMut l a -> exists l', b = BMut l' a)
    by (intros b l a [a' ->] E; simpl in E; injection E as _ <-; exists l0; reflexivity).
  assert (Hhs : forall b l u, (exists a, b = BMut l0 a) -> set_label l1 b <> BShared l u) by (intros b l u [a ->] E; discriminate E).
  assert (Hhd : forall b, (exists a, b = BMut l0 a) -> set_label l1 b <> BDead TShr) by (intros b [a ->] E; discriminate E).
  apply (gen_case ob0 (push_anon Rv (state_map (vf, df) g ob0)) (at_root anon_ar) (entrel qf (set_label l1) (fun b => exists a, b = BMut l0 a))).
  - apply gen_root_get; intros va q x (va' & -> & ->) Hg; rewrite get_va_shift in Hg; pose proof Hp as [r [Hr Hdr]]; cbn [fst snd] in Hr, Hdr.
    destruct (val_addr_eq_dec va' vf) as [-> | Hne].
    + rewrite (state_map_get_same _ _ _ _ _ Hr) in Hg; injection Hg as <-.
      exists r; split; [exists r; split; [exact Hr | apply DPNil] |]; right; exists df, tb, bcb, (BMut l0 v).
      split; [exact Hdr | split; [exact He | split; [exists v; reflexivity | reflexivity]]].
    + rewrite (state_map_get_other (vf, df) va' ob0 _ Hne) in Hg.
      exists x; split; [exists x; split; [exact Hg | apply DPNil] | left; reflexivity].
  - apply gen_root_total; intros va x d l u Hg Hd; destruct (val_addr_eq_dec va (Anon 0)) as [-> | Hne].
    + simpl in Hg; injection Hg as <-; exfalso; exact (HRv _ _ _ Hd).
    + destruct (anon_shift_total _ Hne) as [va' ->]; exists (va', []), va'; split; reflexivity.
  - intros n x; split; [reflexivity | exists (Inframes n x); split; reflexivity].
  - intros va pre q [_ (va' & -> & ->)] Hna r i E; apply (Hna r i); simpl in E; subst va'; reflexivity.
  - intros r i pre q [-> (va' & E & ->)]; split; [reflexivity |].
    destruct va'; simpl in E; try discriminate E; injection E as E1 E2; subst; eexists _, _; reflexivity.
  - intros va pre q [_ (va' & -> & ->)] Hnt (y & E); apply Hnt; simpl in E; subst va'; exists y; reflexivity.
  - apply entrel_ty; assumption.
  - apply entrel_step; assumption.
  - apply entrel_bor; assumption.
  - apply entrel_loan; assumption.
  - apply entrel_notloan.
  - apply relrel_clean.
  - apply entrel_dead; assumption.
  - intros q l T A' B' Hlb HA HB _; exact (Hrep q l T ob0 A' B' (vf, df) v (Hlab l Hlb) Hf HA Hb eq_refl HB).
  - intros q l T va pre dp q0 ul ur A1 B1 A' B' Hlb [-> (va' & -> & ->)] Hna Hnt _ _ Hul Hur _ _ HuA HuB HA HB _; cbn [fst snd app] in *.
    pose proof (Hlab l Hlb) as Hl.
    apply state_updates_write in HuA as [_ ->]; apply state_updates_write in HuB as [_ ->].
    rewrite write_shift in HB; apply fp_applies_shift in Hur.
    pose proof (Hwl1 l _ _ Hl Hul) as Hl1A1.
    assert (Hdisj : fp_disjoint (va', dp) (vf, df) -> le_sharp A' B').
    { intro Hdis.
      assert (Eur : ur = ul) by exact (fp_applies_det _ _ _ _ Hur (state_map_disjoint_applies _ _ _ _ _ (fp_disjoint_sym _ _ Hdis) Hul)).
      subst ur; unfold state_write in HB; rewrite (state_map_comm (va', dp) (vf, df) _ _ _ Hdis) in HB.
      refine (Hrep q l T _ A' B' (vf, df) v Hl Hl1A1 HA _ eq_refl HB).
      exact (fea_applies_at _ _ _ _ _ _ (state_map_disjoint_applies _ _ _ _ _ Hdis Hp) He). }
    destruct (val_addr_eq_dec va' vf) as [<- | Hne]; [| apply Hdisj; intros [[E _] | [E _]]; simpl in E; congruence].
    destruct (dp_cases dp df) as [[s' ->] | [(seg & s' & ->) | Hdis]].
    + (* the relabelled entry sits at or below the wrap *)
      pose proof (fp_applies_below _ _ _ _ _ _ Hul Hp) as Hnode.
      assert (Eur : ur = val_map s' g ul).
      { apply (fp_applies_det _ _ _ _ Hur); rewrite state_map_app; exact (state_map_applies _ _ _ _ Hul). }
      subst ur.
      assert (Hfea : fea_applies (fea_of (va', dp ++ PiUnloan :: s') qf) (state_write (va', dp) ob0 (VShrLoan l ul)) (BMut l0 v)).
      { refine (fea_applies_at _ _ _ tb bcb _ _ He).
        exact (fp_applies_app (va', dp) (PiUnloan :: s') _ _ _ (state_write_applies _ _ _ _ Hul) (DPUnloan _ _ _ _ Hnode)). }
      refine (Hrep q l T _ A' B' (va', dp ++ PiUnloan :: s') v Hl Hl1A1 HA Hfea eq_refl _).
      rewrite state_map_app, (state_map_at _ _ _ _ (state_write_applies _ _ _ (VShrLoan l ul) Hul)), state_write_write; simpl.
      rewrite state_map_app, (state_map_at _ _ _ _ Hul), state_write_write in HB; exact HB.
    + (* the wrap sits below the relabelled reference *)
      pose proof (fp_applies_below _ _ _ _ _ _ Hp Hul) as Hs.
      assert (Eur : ur = ul).
      { pose proof (state_map_below _ _ _ _ _ _ _ Hp Hur) as Hs'; apply (proj1 (relabel_node_applies_any _ _ _ _ _ _)) in Hs'.
        exact (dp_applies_det _ _ _ _ Hs' Hs). }
      subst ur.
      set (f := fun _ : val => VShrLoan l ul).
      inversion Hs as [| | | | | | t' bc' q'' l'' a'' ? ? He'' Hs'']; subst.
      set (node' := VBorrow tb (content_upd q'' (entry_map (val_map s' f)) bcb)).
      assert (EA1 : state_write (va', df ++ PiUnbor q'' :: s') ob0 (VShrLoan l ul) = state_write (va', df) ob0 node')
        by exact (state_write_nest _ _ _ _ _ _ Hp).
      assert (Hv' : exists v', vp_applies qf (content_upd q'' (entry_map (val_map s' f)) bcb) (BMut l0 v') /\ ty_of v' = ty_of v).
      { destruct (viewpoint_eq_dec q'' qf) as [-> | Hneq].
        - pose proof (vp_applies_det _ _ _ _ He'' He) as E; injection E as -> ->.
          exists (val_map s' f v); split; [exact (content_upd_applies _ _ _ (entry_map (val_map s' f)) He) |].
          exact (val_map_ty _ _ _ f Hs'' eq_refl).
        - exists v; split; [exact (content_upd_other _ _ _ _ _ (fun E => Hneq (eq_sym E)) He) | reflexivity]. }
      destruct Hv' as (v' & He' & Ht').
      assert (Hfea : fea_applies (fea_of (va', df) qf) (state_write (va', df) ob0 node') (BMut l0 v'))
        by exact (fea_applies_at _ _ _ _ _ _ (state_write_applies _ _ _ node' Hp) He').
      rewrite EA1 in HA, Hl1A1.
      refine (Hrep q l T _ A' B' (va', df) v' Hl Hl1A1 HA Hfea Ht' _).
      rewrite (state_map_at _ _ _ _ (state_write_applies _ _ _ node' Hp)), state_write_write.
      rewrite (state_write_nest _ _ _ _ _ _ (state_map_applies _ _ _ g Hp)) in HB.
      rewrite (state_map_at _ _ _ g Hp), state_write_write in HB.
      unfold val_set, g in HB; rewrite relabel_node_map in HB; exact HB.
    + apply Hdisj; intros [[_ P] | [_ P]]; apply Hdis; [left | right]; exact P.
  - intros q l T C A' B' Hlb HC HA HB _.
    pose proof (Hlab l Hlb) as Hl.
    assert (E : push_abs C (push_anon Rv (state_map (vf, df) g ob0)) = push_anon Rv (state_map (abs_shift_path (vf, df)) g (push_abs C ob0)))
      by (rewrite push_abs_shift_map; reflexivity).
    rewrite E in HB.
    assert (Hl1C : ~ state_contains_loc l1 (push_abs C ob0)).
    { intro Hc; destruct (scl_push_abs _ _ _ Hc) as [C' | (e & Hin & C')]; [exact (Hf C') |].
      destruct (HC _ _ Hin C') as [C'' | C'']; [exact (Hf C'') | exact (Hl (eq_sym C''))]. }
    refine (Hrep q l T _ A' B' (abs_shift_path (vf, df)) v Hl Hl1C HA _ eq_refl HB).
    exact (fea_applies_at _ _ _ _ _ _ (push_abs_shift_applies _ _ _ _ Hp) He).
Qed.

(** ** [LeEndSharedLoan] *)

Lemma shr_case_end_loan_abs FR an abs_hd a_hd a_tl abs_tl e l v :
  fp_applies (InAbs (length abs_hd) (length a_hd), []) {| frames := FR; anons := an; abs := abs_hd ++ [a_hd ++ [e] ++ a_tl] ++ abs_tl |} (VShrLoan l v) ->
  val_has_no_locs v -> ~ state_contains_loc l {| frames := FR; anons := an; abs := abs_hd ++ [a_hd ++ a_tl] ++ abs_tl |} ->
  shr_case' {| frames := FR; anons := an; abs := abs_hd ++ [a_hd ++ [e] ++ a_tl] ++ abs_tl |}
            {| frames := FR; anons := an; abs := abs_hd ++ [a_hd ++ a_tl] ++ abs_tl |}.
Proof.
  intros Hfp Hnl Hnc.
  assert (Ee : e = VShrLoan l v).
  { destruct Hfp as [b [Hb Hd]]; inversion Hd; subst; simpl in Hb; unfold get_abs in Hb; simpl in Hb.
    rewrite nth_error_app2, Nat.sub_diag in Hb by lia; simpl in Hb.
    rewrite nth_error_app2, Nat.sub_diag in Hb by lia; simpl in Hb; injection Hb as ->; reflexivity. }
  subst e.
  assert (Hle : forall X Y hd, frames X = frames Y -> anons X = anons Y -> abs X = hd ++ [a_hd ++ [VShrLoan l v] ++ a_tl] ++ abs_tl ->
             abs Y = hd ++ [a_hd ++ a_tl] ++ abs_tl -> ~ state_contains_loc l Y -> le_sharp X Y).
  { intros X Y hd Ef Ea Ex Ey Hc; rewrite (state_eta X), (state_eta Y), Ef, Ea, Ex, Ey; rewrite (state_eta Y), Ey in Hc.
    apply rt_step, (LeEndSharedLoan _ _ (InAbs (length hd) (length a_hd), []) l v).
    - left; eexists _, _; reflexivity.
    - exact (GiveBackAbs v (VShrLoan l v) (frames Y) (anons Y) hd a_hd a_tl abs_tl Hnl).
    - exact Hc. }
  assert (HlA : state_contains_loc l {| frames := FR; anons := an; abs := abs_hd ++ [a_hd ++ [VShrLoan l v] ++ a_tl] ++ abs_tl |})
    by exact (SCL _ _ _ _ Hfp (IsShrLoan _ _)).
  apply abs_rule_case.
  - intros x Hx; apply in_concat in Hx as (b & Hb & Hxb); apply in_concat.
    apply in_app_or in Hb as [Hb | [<- | Hb]].
    + exists b; split; [apply in_or_app; left; exact Hb | exact Hxb].
    + exists (a_hd ++ [VShrLoan l v] ++ a_tl); split; [apply in_or_app; right; left; reflexivity |].
      apply in_app_or in Hxb as [H | H]; apply in_or_app; [left; exact H | right; right; exact H].
    + exists b; split; [apply in_or_app; right; right; exact Hb | exact Hxb].
  - intros X Y Ef Ea Hab Hp _.
    assert (Hc : ~ state_contains_loc l Y) by (intro C'; destruct (Hp _ C') as [C'' | C'']; [exact (Hnc C'') | exact (C'' HlA)]).
    destruct Hab as [[Ex Ey] | (C & Ex & Ey)]; [exact (Hle X Y abs_hd Ef Ea Ex Ey Hc) | exact (Hle X Y (C :: abs_hd) Ef Ea Ex Ey Hc)].
  - intro Hw; abs_inv Hw (LeEndSharedLoan _ _ (InAbs (length abs_hd) (length a_hd), []) l v (or_introl (ex_intro _ _ (ex_intro _ _ eq_refl)))
                          (GiveBackAbs v (VShrLoan l v) FR an abs_hd a_hd a_tl abs_tl Hnl) Hnc).
Qed.

Lemma insert_clean dq vl vr k u : val_updates dq vl u vr -> dp_applies dq vl (VShrLoan k u) ->
  no_bottoms vr -> no_mut_loans vr -> no_bottoms vl /\ no_mut_loans vl.
Proof.
  intros Hvu Hd Hb Hm; apply val_updates_set in Hvu as [_ ->].
  pose proof (val_map_applies _ _ _ (fun _ => u) Hd) as Hu; split.
  - apply no_bottoms_clean; apply no_bottoms_clean in Hb.
    refine (unset_nob bt _ _ _ u bt_shape Hd eq_refl Hb (nob_loan_any _ _ _ _ (nob_sub _ _ _ _ Hu Hb))).
    intros [(t & E) | (t & bc & E & _)]; discriminate E.
  - apply no_mut_loans_nob; apply no_mut_loans_nob in Hm.
    refine (unset_nob mut_loan _ _ _ u mut_loan_shape' Hd eq_refl Hm (nob_loan_any _ _ _ _ (nob_sub _ _ _ _ Hu Hm))).
    intros (? & ? & E); discriminate E.
Qed.

(** In place: the right holds [v] at [(va, d)] where the left holds
    [VShrLoan l v].  [ur_rel] relates a left path and value to a right
    one: one more [PiUnloan] at or below [(va, d)], the loan put back
    above it.  The left answers with the same borrow and ends [l] again;
    where the right wraps [v] itself, the left reuses [l] and renames it. *)
Section EndLoan.
Variables (A : state) (va : val_addr) (d : direct_path) (l : loc) (v : val).
Hypothesis Hfp : fp_applies (va, d) A (VShrLoan l v).
Hypothesis Hnl : forall l2 w, v <> VShrLoan l2 w.
Local Notation B := (state_write (va, d) A v).

Definition ur_rel (pil : full_path) (vl : val) (pi : full_path) (vr : val) : Prop :=
  (vl = vr /\ ((exists s, pi = (va, d ++ s) /\ pil = (va, d ++ PiUnloan :: s)) \/ (pil = pi /\ fp_disjoint pi (va, d)))) \/
  (pil = pi /\ exists dq, fst pi = va /\ d = snd pi ++ dq /\ val_updates dq vl v vr /\ dp_applies dq vl (VShrLoan l v)).

Lemma end_A : A = state_write (va, d) B (VShrLoan l v).
Proof. rewrite state_write_write; symmetry; exact (state_write_self _ _ _ Hfp). Qed.

Lemma end_disj pi x : fp_disjoint pi (va, d) -> fp_applies pi B x -> fp_applies pi A x.
Proof. intros H Hx; rewrite end_A; exact (state_map_disjoint_applies _ _ _ _ _ (fp_disjoint_sym _ _ H) Hx). Qed.

Lemma end_above d0 dq y : d = d0 ++ dq -> fp_applies (va, d0) A y ->
  fp_applies (va, d0) B (val_set dq y v) /\ val_updates dq y v (val_set dq y v) /\ dp_applies dq y (VShrLoan l v).
Proof.
  intros Ed Hy; pose proof Hfp as Hf; rewrite Ed in Hf |- *.
  pose proof (fp_applies_below _ _ _ _ _ _ Hy Hf) as Hd.
  split; [| split; [apply val_updates_set; split; [exists (VShrLoan l v); split; [exact Hd | reflexivity] | reflexivity] | exact Hd]].
  rewrite (state_write_nest _ _ _ _ _ _ Hy); exact (state_write_applies _ _ _ _ Hy).
Qed.

Lemma end_step pil vl pi vr seg ur :
  fp_applies pil A vl -> fp_applies pi B vr -> ur_rel pil vl pi vr -> dp_applies [seg] vr ur ->
  (exists ul, dp_applies [seg] vl ul /\ ur_rel (push_backf seg pil) ul (push_backf seg pi) ur) \/
  (exists k vl', vl = VShrLoan k vl' /\ ur_rel (push_backf PiUnloan pil) vl' pi vr).
Proof.
  intros _ _ Hr Hd; unfold ur_rel in Hr |- *.
  destruct Hr as [[-> [(s & -> & ->) | (-> & Hdis)]] | (-> & dq & Ev & Ed & Hvu & Hdq)].
  - left; exists ur; split; [exact Hd |]; left; split; [reflexivity |]; left; exists (s ++ [seg]).
    unfold push_backf, push_back; simpl; rewrite <- !app_assoc; split; reflexivity.
  - left; exists ur; split; [exact Hd |]; left; split; [reflexivity |]; right; split; [reflexivity | exact (fp_disjoint_push _ _ _ Hdis)].
  - destruct pi as [va' d']; cbn [fst snd] in Ev, Ed; subst va'.
    destruct dq as [| s0 dq].
    + pose proof (val_updates_nil _ _ _ Hvu) as Er; pose proof (dp_nil_eq _ _ Hdq) as Evl; subst vr vl.
      right; exists l, v; split; [reflexivity |]; left; split; [reflexivity |]; left; exists [].
      rewrite Ed, !app_nil_r; unfold push_backf, push_back; simpl; split; reflexivity.
    + destruct (val_updates_child _ _ _ _ _ _ _ Hvu Hd) as (ul & Hul & [[-> Hvu'] | [Hne ->]]).
      * left; exists ul; split; [exact Hul |]; right; split; [reflexivity |]; exists dq.
        unfold push_backf, push_back; cbn [fst snd]; rewrite <- app_assoc.
        split; [reflexivity | split; [exact Ed | split; [exact Hvu' | exact (dp_applies_cons_step _ _ _ _ _ Hdq Hul)]]].
      * left; exists ur; split; [exact Hul |]; left; split; [reflexivity |]; right; split; [reflexivity |].
        unfold push_backf, push_back; cbn [fst snd]; rewrite Ed; exact (fp_sibling_disjoint _ _ _ _ _ Hne).
Qed.

Lemma end_bor pil vl pi t bc q k u :
  fp_applies pil A vl -> fp_applies pi B (VBorrow t bc) -> ur_rel pil vl pi (VBorrow t bc) -> vp_applies q bc (BShared k u) ->
  (exists t' bc' k' u', vl = VBorrow t' bc' /\ vp_applies q bc' (BShared k' u') /\ k' = k) \/
  (exists k0 vl', vl = VShrLoan k0 vl' /\ ur_rel (push_backf PiUnloan pil) vl' pi (VBorrow t bc)).
Proof.
  intros _ _ Hr He; unfold ur_rel in Hr |- *.
  destruct Hr as [[-> _] | (-> & dq & Ev & Ed & Hvu & Hdq)]; [left; exists t, bc, k, u; split; [reflexivity | split; [exact He | reflexivity]] |].
  destruct pi as [va' d']; cbn [fst snd] in Ev, Ed; subst va'.
  destruct dq as [| s0 dq].
  - pose proof (val_updates_nil _ _ _ Hvu) as Er; pose proof (dp_nil_eq _ _ Hdq) as Evl; subst vl.
    right; exists l, v; split; [reflexivity |]; left; split; [exact (eq_sym Er) |]; left; exists [].
    rewrite Ed, !app_nil_r; unfold push_backf, push_back; simpl; split; reflexivity.
  - inversion Hvu; subst.
    match goal with Hb : borrow_updates ?q0 _ _ _ |- _ =>
      destruct (viewpoint_eq_dec q q0) as [-> | Hne];
      [pose proof (vp_applies_det _ _ _ _ He (borrow_updates_new _ _ _ _ Hb)) as E; discriminate E |];
      left; eexists _, _, k, u; split; [reflexivity | split; [exact (borrow_updates_back _ _ _ _ _ _ Hb Hne He) | reflexivity]] end.
Qed.

Lemma end_loan fp0 k u : fp_applies fp0 B (VShrLoan k u) -> forall k', k' = k ->
  exists fpl u', fp_applies fpl A (VShrLoan k' u') /\ ur_rel fpl (VShrLoan k' u') fp0 (VShrLoan k u).
Proof.
  intros H0 k' ->; unfold ur_rel; destruct fp0 as [va0 d0].
  assert (Hdj : fp_disjoint (va0, d0) (va, d) ->
           exists fpl u', fp_applies fpl A (VShrLoan k u') /\ ((VShrLoan k u' = VShrLoan k u /\
             ((exists s, (va0, d0) = (va, d ++ s) /\ fpl = (va, d ++ PiUnloan :: s)) \/ (fpl = (va0, d0) /\ fp_disjoint (va0, d0) (va, d)))) \/
             (fpl = (va0, d0) /\ exists dq, fst (va0, d0) = va /\ d = snd (va0, d0) ++ dq /\ val_updates dq (VShrLoan k u') v (VShrLoan k u) /\
               dp_applies dq (VShrLoan k u') (VShrLoan l v)))).
  { intro Hd; exists (va0, d0), u; split; [exact (end_disj _ _ Hd H0) | left; split; [reflexivity | right; split; [reflexivity | exact Hd]]]. }
  destruct (val_addr_eq_dec va0 va) as [-> | Hne]; [| apply Hdj; intros [[E _] | [E _]]; simpl in E; congruence].
  destruct (dp_cases d d0) as [[s ->] | [(seg & s & Ed) | Hdd]].
  - pose proof (fp_applies_below _ _ _ _ _ _ (state_write_applies _ _ _ v Hfp) H0) as Hs.
    destruct s as [| s0 s]; [apply dp_nil_eq in Hs; exfalso; exact (Hnl _ _ Hs) |].
    exists (va, d ++ PiUnloan :: s0 :: s), u; split.
    + exact (fp_applies_app (va, d) (PiUnloan :: s0 :: s) _ _ _ Hfp (DPUnloan _ _ _ _ Hs)).
    + left; split; [reflexivity | left; exists (s0 :: s); split; reflexivity].
  - pose proof Hfp as Hf; rewrite Ed in Hf; destruct Hf as [r [Hr Hdr]]; destruct (dp_applies_split _ _ _ _ Hdr) as (y & Hy & _).
    assert (Hy' : fp_applies (va, d0) A y) by (exists r; split; [exact Hr | exact Hy]).
    destruct (end_above d0 (seg :: s) y Ed Hy') as (HyB & Hvu & Hdq).
    rewrite (fp_applies_det _ _ _ _ HyB H0) in Hvu.
    destruct (val_updates_loan_in _ _ _ _ _ _ Hvu) as [y' ->].
    exists (va, d0), y'; split; [exact Hy' |]; right; split; [reflexivity |].
    exists (seg :: s); split; [reflexivity | split; [exact Ed | split; [exact Hvu | exact Hdq]]].
  - apply Hdj; intros [[_ P] | [_ P]]; apply Hdd; [right | left]; exact P.
Qed.

Lemma end_read p pi vr : not_nested A -> read1 B p pi vr -> exists pil vl, read1 A p pil vl /\ ur_rel pil vl pi vr.
Proof.
  intros Hn (bigv & Hg & Hpa & Hv).
  assert (Hroot : exists bl, state_get_va (Inframes 1 (snd p)) A = Some bl /\ ur_rel (Inframes 1 (snd p), []) bl (Inframes 1 (snd p), []) bigv).
  { unfold ur_rel; destruct (val_addr_eq_dec (Inframes 1 (snd p)) va) as [E | Hne].
    - pose proof Hfp as [bl [Hbl _]]; rewrite <- E in Hbl.
      destruct (end_above [] d bl eq_refl ltac:(exists bl; split; [rewrite <- E; exact Hbl | constructor])) as (HB & Hvu & Hdq).
      assert (Eb : bigv = val_set d bl v)
        by (apply (fp_applies_det (va, []) B); [exists bigv; split; [cbn [fst]; rewrite <- E at 1; exact Hg | constructor] | exact HB]).
      exists bl; split; [exact Hbl | right; split; [reflexivity | exists d; split; [exact E | split; [reflexivity | rewrite Eb; split; [exact Hvu | exact Hdq]]]]].
    - assert (Hd : fp_disjoint (Inframes 1 (snd p), []) (va, d)) by (intros [[E _] | [E _]]; simpl in E; congruence).
      pose proof (end_disj _ bigv Hd (ex_intro _ bigv (conj Hg (DPNil _)))) as [bl [Hbl Hdl]]; inversion Hdl; subst.
      exists bigv; split; [exact Hbl | left; split; [reflexivity | right; split; [reflexivity | exact Hd]]]. }
  destruct Hroot as (bl & Hgl & Hrel0).
  destruct (read_sim_aux A B ur_rel eq Hn) with (pi := (Inframes 1 (snd p), @nil dp_segment)) (vr := bigv) (pc := fst p) (pi' := pi)
              (pil := (Inframes 1 (snd p), @nil dp_segment)) (vl := bl) as (pil' & vl' & Hpal & Hfpl & Hrel).
  - exact end_step.
  - intros pil vl pi0 t bc q k u H1 H2 H3 H4; destruct (end_bor _ _ _ _ _ _ _ _ H1 H2 H3 H4) as [(t' & bc' & k' & u' & E1 & E2 & E3) | H]; [left | right; exact H].
    exists t', bc', k', u'; split; [exact E1 | split; [exact E2 | exact E3]].
  - exact end_loan.
  - exact Hpa.
  - exists bigv; split; [exact Hg | constructor].
  - exists bl; split; [exact Hgl | constructor].
  - exact Hrel0.
  - exists pil', vl'; split; [exists bl; split; [exact Hgl | split; [exact Hpal | exact Hfpl]] | exact (Hrel _ Hv)].
Qed.

Lemma end_case : ~ fp_inside_region_abs (va, d) -> fp_inside_shared_loan (va, d) -> ~ state_contains_loc l B -> shr_case' A B.
Proof.
  intros Hna Hin Hnc Hw q p lr B' Hs Hfresh; pose proof Hw as (Hlw & _ & _ & _ & H0).
  assert (Hna' : forall r i, va <> InAbs r i) by (intros r i E; apply Hna; exists r, i; exact E).
  assert (Hnt : ~ top_frame va) by (intros (x & ->); exact (H0 x d l v Hfp)).
  assert (HlA : state_contains_loc l A) by exact (SCL _ _ _ _ Hfp (IsShrLoan _ _)).
  assert (HvB : fp_applies (va, d) B v) by exact (state_write_applies _ _ _ _ Hfp).
  assert (H0B : top_noshr B) by (apply (top_noshr_map _ _ _ _ H0 Hfp); intros x E; exfalso; apply Hnt; exists x; exact E).
  assert (HhA : forall x, fp_applies hp B x -> fp_applies hp A x) by (intros x Hx; exact (end_disj _ _ (not_top_disjoint (va, d) Hnt) Hx)).
  assert (Hdh : forall d', fp_disjoint (va, d') hp) by (intro d'; exact (fp_disjoint_sym _ _ (not_top_disjoint (va, d') Hnt))).
  assert (Hlbl : forall P u k, fp_applies P B u -> k <> l -> ~ state_contains_loc l (state_write P B (VShrLoan k u))).
  { intros P u k Hu Hk Hc.
    destruct (state_updates_locs _ _ _ _ _ (proj2 (state_updates_write P B (VShrLoan k u) _) (conj (ex_intro _ u (conj Hu eq_refl)) eq_refl)) Hc) as [C | C];
      [exact (Hnc C) |].
    apply vcl_shr_loan in C as [C | C]; [exact (Hk (eq_sym C)) | exact (Hnc (fp_applies_locs _ _ _ _ Hu C))]. }
  assert (Hend : forall A1 B1 fp1 w1 k T, fp_applies fp1 A1 (VShrLoan l w1) -> B1 = state_write fp1 A1 w1 ->
            fp_inside_shared_loan fp1 -> ~ fp_inside_region_abs fp1 -> ~ top_frame (fst fp1) ->
            ~ state_contains_loc l B1 -> k <> l ->
            forall A2 B2, seated q (BShared k T) A1 A2 -> seated q (BShared k T) B1 B2 -> le_sharp A2 B2).
  { intros A1 B1 fp1 w1 k T H1 -> Hi1 Ha1 Ht1 Hc1 Hk A2 B2 (ta & bca & Hha & Hqa & ->) (tb & bcb & Hhb & Hqb & ->).
    pose proof (state_map_disjoint_applies _ _ _ _ (fun _ => w1) (fp_disjoint_sym _ _ (not_top_disjoint fp1 Ht1)) Hha) as Hhb'.
    injection (fp_applies_det _ _ _ _ Hhb Hhb') as -> ->.
    apply rt_step, (LeEndSharedLoan _ _ fp1 l w1).
    - right; exact Hi1.
    - apply GiveBackInPlace; [exact Ha1 | exact (state_map_disjoint_applies _ _ _ _ _ (not_top_disjoint fp1 Ht1) H1) |].
      apply state_updates_write; split; [exists (VShrLoan l w1); split; [exact (state_map_disjoint_applies _ _ _ _ _ (not_top_disjoint fp1 Ht1) H1) | reflexivity] |].
      unfold state_write; apply state_map_comm; exact (not_top_disjoint fp1 Ht1).
    - intro Hc; destruct (hold_locs _ _ _ _ _ _ Hhb Hc Hqb eq_refl) as [C | C]; [exact (Hc1 C) | simpl in C; congruence]. }
  destruct Hs as (pi & vr & om & t & bc & Hr & Hnb & Hnm & Hsb & Hh & Hq & ->).
  pose proof (read1_not_top _ _ _ _ H0B Hr) as Hntr.
  destruct (end_read _ _ _ (loans_wf_not_nested _ Hlw) Hr) as (pil & vl & Hrl & Hrel).
  pose proof Hrl as (bg & Hgl & Hpal & Hvl); pose proof Hr as (bg' & _ & _ & Hv).
  assert (Hcl : no_bottoms vl /\ no_mut_loans vl /\ ty_of vl = ty_of vr).
  { destruct Hrel as [[-> _] | (_ & dq & _ & _ & Hvu & Hdq)]; [split; [exact Hnb | split; [exact Hnm | reflexivity]] |].
    destruct (insert_clean _ _ _ _ _ Hvu Hdq Hnb Hnm) as [H1 H2]; split; [exact H1 | split; [exact H2 | symmetry; exact (val_updates_ty _ _ _ _ Hvu)]]. }
  destruct Hcl as (Hnbl & Hnml & Ety).
  inversion Hsb as [pi0 l0 v0 o0 | pi0 v0 l0 o0 o1 Hnap Hnlr Hfr Hu | pi0 v0 l0 o0 r i dp2 lk vk Ea Hnlr Hfr Ed Hlk]; subst.
  - (* the right reuses a loan: so does the left *)
    assert (Hvl' : exists u', vl = VShrLoan lr u').
    { destruct Hrel as [[-> _] | (_ & dq & _ & _ & Hvu & _)]; [exists v0; reflexivity |].
      destruct dq as [| s0 dq]; [exfalso; exact (Hnl lr v0 (eq_sym (val_updates_nil _ _ _ Hvu))) |].
      exact (val_updates_loan_in _ _ _ _ _ _ Hvu). }
    destruct Hvl' as [u' ->].
    pose proof (HhA _ Hh) as HhA'.
    assert (Hlr : lr <> l) by (intros ->; exact (Hnc (SCL _ _ _ _ Hv (IsShrLoan _ _)))).
    exists lr, (state_write hp A (VBorrow t (seat q (BShared lr (ty_of (VShrLoan lr v0))) bc))); split.
    + exists pil, (VShrLoan lr u'), A, t, bc; split; [exact Hrl |]; split; [exact Hnbl |]; split; [exact Hnml |]; split; [apply ShrBorrowReuse |].
      split; [exact HhA' | split; [exact Hq | rewrite Ety; reflexivity]].
    + refine (Hend A B (va, d) v lr _ Hfp eq_refl Hin Hna Hnt Hnc Hlr _ _ _ _).
      * exists t, bc; split; [exact HhA' | split; [exact Hq | reflexivity]].
      * exists t, bc; split; [exact Hh | split; [exact Hq | reflexivity]].
  - (* the right wraps *)
    apply state_updates_write in Hu as [_ ->].
    assert (HlrA : ~ state_contains_loc lr A) by exact (Hfresh Hfr).
    assert (Hlr : lr <> l) by (intros ->; exact (HlrA HlA)).
    assert (HhB : fp_applies hp B (VBorrow t bc)).
    { destruct Hh as [b0 [Hb0 Hd0]]; exists b0; split; [| exact Hd0]; rewrite <- Hb0; symmetry; apply (state_map_get_other pi).
      intro E; apply Hntr; exists InVar; rewrite <- E; reflexivity. }
    pose proof (HhA _ HhB) as HhA'.
    pose proof (Hlbl _ _ _ Hv Hlr) as HB1.
    destruct Hrel as [[-> [(s & -> & ->) | (-> & Hdis)]] | (-> & dq & Ev & Ed & Hvu & Hdq)].
    + (* at or below the ended loan *)
      destruct s as [| s0 s].
      * exfalso; refine (pa_last_unloan _ _ _ _ _ _ Hpal (proj1 (loans_wf_sall _) Hlw) (ex_intro _ bg (conj Hgl (DPNil _))) (or_introl _) (ex_intro _ d eq_refl)).
        intros [d' E]; destruct d'; discriminate E.
      * set (X := VShrLoan lr vr).
        set (w1 := val_set (s0 :: s) v X).
        assert (EA1 : state_write (va, d ++ PiUnloan :: s0 :: s) A X = state_write (va, d) A (VShrLoan l w1))
          by exact (state_write_nest _ _ _ _ _ _ Hfp).
        assert (EB1 : state_write (va, d ++ s0 :: s) B X = state_write (va, d) A w1)
          by (rewrite (state_write_nest _ _ _ _ _ _ HvB), state_write_write; reflexivity).
        exists lr, (state_write hp (state_write (va, d ++ PiUnloan :: s0 :: s) A X) (VBorrow t (seat q (BShared lr (ty_of vr)) bc))); split.
        -- exists (va, d ++ PiUnloan :: s0 :: s), vr, (state_write (va, d ++ PiUnloan :: s0 :: s) A X), t, bc.
           split; [exact Hrl |]; split; [exact Hnbl |]; split; [exact Hnml |]; split.
           ++ apply ShrBorrowWrap; [exact Hna' | exact Hnlr | exact HlrA |].
              apply state_updates_write; split; [exists vr; split; [exact Hvl | reflexivity] | reflexivity].
           ++ split; [exact (state_map_disjoint_applies _ _ _ _ _ (Hdh _) HhA') | split; [exact Hq | reflexivity]].
        -- refine (Hend (state_write (va, d ++ PiUnloan :: s0 :: s) A X) (state_write (va, d ++ s0 :: s) B X) (va, d) w1 lr (ty_of vr) _ _ Hin Hna Hnt HB1 Hlr _ _ _ _).
           ++ rewrite EA1; exact (state_write_applies _ _ _ _ Hfp).
           ++ rewrite EB1, EA1, state_write_write; reflexivity.
           ++ exists t, bc; split; [exact (state_map_disjoint_applies _ _ _ _ _ (Hdh _) HhA') | split; [exact Hq | reflexivity]].
           ++ exists t, bc; split; [exact Hh | split; [exact Hq | reflexivity]].
    + (* away from the ended loan *)
      set (X := VShrLoan lr vr).
      assert (HhA1 : fp_applies hp (state_write pi A X) (VBorrow t bc))
        by exact (state_map_disjoint_applies _ _ _ _ _ (fp_disjoint_sym _ _ (not_top_disjoint pi Hntr)) HhA').
      exists lr, (state_write hp (state_write pi A X) (VBorrow t (seat q (BShared lr (ty_of vr)) bc))); split.
      * exists pi, vr, (state_write pi A X), t, bc; split; [exact Hrl |]; split; [exact Hnbl |]; split; [exact Hnml |]; split.
        -- apply ShrBorrowWrap; [exact Hnap | exact Hnlr | exact HlrA |].
           apply state_updates_write; split; [exists vr; split; [exact Hvl | reflexivity] | reflexivity].
        -- split; [exact HhA1 | split; [exact Hq | reflexivity]].
      * refine (Hend (state_write pi A X) (state_write pi B X) (va, d) v lr (ty_of vr) _ _ Hin Hna Hnt HB1 Hlr _ _ _ _).
        -- exact (state_map_disjoint_applies _ _ _ _ _ Hdis Hfp).
        -- unfold state_write; apply state_map_comm; exact Hdis.
        -- exists t, bc; split; [exact HhA1 | split; [exact Hq | reflexivity]].
        -- exists t, bc; split; [exact Hh | split; [exact Hq | reflexivity]].
    + destruct pi as [va' d']; cbn [fst snd] in Ev, Ed; subst va'.
      destruct dq as [| s0 dq].
      * (* the right wraps [v] itself: the left reuses [l], renamed *)
        pose proof (val_updates_nil _ _ _ Hvu) as Er; pose proof (dp_nil_eq _ _ Hdq) as Evl; subst vr vl.
        rewrite app_nil_r in Ed; subst d'.
        set (W := VBorrow t (seat q (BShared l (ty_of (VShrLoan l v))) bc)).
        exists l, (state_write hp A W); split.
        -- exists (va, d), (VShrLoan l v), A, t, bc; split; [exact Hrl |]; split; [exact Hnbl |]; split; [exact Hnml |]; split; [apply ShrBorrowReuse |].
           split; [exact HhA' | split; [exact Hq | reflexivity]].
        -- assert (Erl : ren l lr l = lr) by (unfold ren; rewrite Nat.eqb_refl; reflexivity).
           assert (Hrv : relabel_val l lr v = v)
             by (apply relabel_val_absent; intro C; [exact (Hnc (fp_applies_locs _ _ _ _ HvB C)) | exact (Hfr (fp_applies_locs _ _ _ _ HvB C))]).
           assert (Hrbc : relabel_content l lr bc = bc).
           { assert (H : relabel_val l lr (VBorrow t bc) = VBorrow t bc)
               by (apply relabel_val_absent; intro C; [exact (Hnc (fp_applies_locs _ _ _ _ HhB C)) | exact (Hfr (fp_applies_locs _ _ _ _ HhB C))]).
             rewrite relabel_borrow in H; injection H as H; exact H. }
           assert (E : relabel_state l lr (state_write hp A W) =
                       state_write hp (state_write (va, d) B (VShrLoan lr v)) (VBorrow t (seat q (BShared lr (ty_of v)) bc))).
           { rewrite state_write_relabel; f_equal.
             - rewrite end_A at 1; rewrite state_write_relabel, (relabel_state_absent _ _ _ Hnc Hfr); cbn [relabel_val]; rewrite Erl, Hrv; reflexivity.
             - unfold W; rewrite relabel_borrow; unfold seat; rewrite relabel_content_upd, Hrbc; simpl; rewrite Erl; reflexivity. }
           rewrite <- E; apply rt_step, LeRename.
           ++ left; refine (SCSL _ _ (va, d) _ _ (IsShrLoan_ _ _)); exact (state_map_disjoint_applies _ _ _ _ _ (not_top_disjoint (va, d) Hnt) Hfp).
           ++ intro Hc; destruct (hold_locs _ _ _ _ _ _ HhA' Hc Hq eq_refl) as [C | C]; [exact (HlrA C) | simpl in C; congruence].
      * (* above the ended loan *)
        assert (Hvl1 : forall k u, vl <> VShrLoan k u)
          by (intros k u ->; destruct (val_updates_loan_out _ _ _ _ _ _ Hvu) as [u' ->]; exact (Hnlr _ _ eq_refl)).
        set (X := VShrLoan lr vl).
        assert (HA1 : fp_applies (va, d' ++ PiUnloan :: s0 :: dq) (state_write (va, d') A X) (VShrLoan l v))
          by exact (fp_applies_app (va, d') (PiUnloan :: s0 :: dq) _ _ _ (state_write_applies _ _ _ X Hvl) (DPUnloan _ _ _ _ Hdq)).
        assert (EB1 : state_write (va, d') B (VShrLoan lr vr) = state_write (va, d' ++ PiUnloan :: s0 :: dq) (state_write (va, d') A X) v).
        { rewrite (state_write_nest _ _ _ _ _ _ (state_write_applies _ _ _ X Hvl)), state_write_write.
          rewrite Ed, (state_write_nest _ _ _ _ _ _ Hvl), state_write_write.
          apply val_updates_set in Hvu as [_ ->]; reflexivity. }
        assert (HhA1 : fp_applies hp (state_write (va, d') A X) (VBorrow t bc)) by exact (state_map_disjoint_applies _ _ _ _ _ (Hdh d') HhA').
        exists lr, (state_write hp (state_write (va, d') A X) (VBorrow t (seat q (BShared lr (ty_of vl)) bc))); split.
        -- exists (va, d'), vl, (state_write (va, d') A X), t, bc; split; [exact Hrl |]; split; [exact Hnbl |]; split; [exact Hnml |]; split.
           ++ apply ShrBorrowWrap; [exact Hna' | exact Hvl1 | exact HlrA |].
              apply state_updates_write; split; [exists vl; split; [exact Hvl | reflexivity] | reflexivity].
           ++ split; [exact HhA1 | split; [exact Hq | reflexivity]].
        -- rewrite <- Ety.
           refine (Hend _ _ (va, d' ++ PiUnloan :: s0 :: dq) v lr (ty_of vl) HA1 EB1 _ Hna Hnt HB1 Hlr _ _ _ _).
           ++ apply in_or_app; right; left; reflexivity.
           ++ exists t, bc; split; [exact HhA1 | split; [exact Hq | reflexivity]].
           ++ exists t, bc; split; [exact Hh | split; [exact Hq | reflexivity]].
  - (* the right mints through an abstraction: so does the left *)
    destruct pi as [va0 d0]; cbn [fst snd] in Ea, Ed, Hlk, Hntr |- *; subst va0 d0.
    destruct Hrel as [[-> [(s & E & ->) | (-> & Hdis)]] | (-> & dq & Ev & _)];
      [injection E as E _; exfalso; exact (Hna' r i (eq_sym E)) | | exfalso; exact (Hna' r i (eq_sym Ev))].
    assert (HlkA : fp_applies (InAbs r i, []) A (VShrLoan lk vk)).
    { apply end_disj; [intros [[E _] | [E _]]; simpl in E; [exact (Hna' r i (eq_sym E)) | exact (Hna' r i E)] | exact Hlk]. }
    set (Cl := [VBorrow (ty_of vk) (SingleBorrow VPEpsilon (BShared lk (ty_of vk))); VShrLoan lr (sym_of (ty_of vr))]).
    assert (HlrA : ~ state_contains_loc lr A) by exact (Hfresh Hfr).
    assert (Hlr : lr <> l) by (intros ->; exact (HlrA HlA)).
    assert (HhB : fp_applies hp B (VBorrow t bc)) by exact (proj1 (fp_push_abs_nonabs _ _ _ B _ hp_nonabs) Hh).
    pose proof (HhA _ HhB) as HhA'.
    assert (HhA1 : fp_applies hp (push_abs Cl A) (VBorrow t bc)) by exact (proj2 (fp_push_abs_nonabs _ _ _ A _ hp_nonabs) HhA').
    exists lr, (state_write hp (push_abs Cl A) (VBorrow t (seat q (BShared lr (ty_of vr)) bc))); split.
    + exists (InAbs r i, PiUnloan :: dp2), vr, (push_abs Cl A), t, bc.
      split; [exact Hrl |]; split; [exact Hnbl |]; split; [exact Hnml |]; split.
      * exact (ShrBorrowAbs (InAbs r i, PiUnloan :: dp2) vr lr A r i dp2 lk vk eq_refl Hnlr HlrA eq_refl HlkA).
      * split; [exact HhA1 | split; [exact Hq | reflexivity]].
    + refine (Hend (push_abs Cl A) (push_abs Cl B) (va, d) v lr (ty_of vr) _ _ Hin Hna Hnt _ Hlr _ _ _ _).
      * exact (proj2 (fp_push_abs_nonabs _ _ _ A _ Hna') Hfp).
      * exact (eq_sym (write_push_abs_nonabs va d Cl A v Hna')).
      * intro Hc; destruct (scl_push_abs _ _ _ Hc) as [C | (e & He & C)]; [exact (Hnc C) |].
        destruct He as [<- | [<- | []]].
        -- apply vcl_borrow in C as (q' & b' & He' & C); inversion He'; subst; simpl in C.
           apply Hnc; first [rewrite C | rewrite <- C]; exact (SCL _ _ _ _ Hlk (IsShrLoan _ _)).
        -- apply vcl_shr_loan in C as [C | C]; [exact (Hlr (eq_sym C)) | exact (sym_of_no_locs _ _ C)].
      * exists t, bc; split; [exact HhA1 | split; [exact Hq | reflexivity]].
      * exists t, bc; split; [exact Hh | split; [exact Hq | reflexivity]].
Qed.

End EndLoan.

Lemma shr_case_LeEndSharedLoan o o' fp l v :
  fp_inside_region_abs fp \/ fp_inside_shared_loan fp -> give_back fp (VShrLoan l v) o v o' ->
  ~ state_contains_loc l o' -> shr_case' o o'.
Proof.
  intros Hin Hgb Hnc Hw; pose proof (give_back_applies _ _ _ _ _ Hgb) as Hfp.
  assert (Hns : forall l2 w, v <> VShrLoan l2 w) by (intros l2 w ->; exact (loans_wf_not_nested _ (proj1 Hw) _ _ _ _ Hfp)).
  revert Hw.
  inversion Hgb as [fp' w1 o0 w0 o0' Hni _ Hup | w0 e FR an abs_hd a_hd a_tl abs_tl Hnl]; subst.
  - apply state_updates_write in Hup as [_ ->]; destruct fp as [va d].
    destruct Hin as [Hin | Hin]; [exfalso; exact (Hni Hin) |].
    exact (end_case o va d l v Hfp Hns Hni Hin Hnc).
  - exact (shr_case_end_loan_abs FR an abs_hd a_hd a_tl abs_tl _ l v Hfp Hnl Hnc).
Qed.

(** ** [LeReborrowSharedBorrow] *)

Lemma strip_snoc d seg : seg <> PiUnloan -> strip_unloans (d ++ [seg]) = strip_unloans d ++ [seg].
Proof. intro H; rewrite strip_unloans_app; destruct seg; [congruence | reflexivity | reflexivity]. Qed.

Definition abs_unshift (va : val_addr) : val_addr := match va with InAbs (S r) i => InAbs r i | _ => va end.

Section CopyRead.
Variables (n : nat) (l0 l1 : loc) (v : val) (A O : state) (feas : list full_entry_addr) (fp0 : full_path).
Hypothesis Hl1 : ~ state_contains_loc l1 A.
Hypothesis Hnml : no_mut_loans v.
Hypothesis Hnbv : no_borrows v.
Hypothesis Hrea : replace_entries_at feas (repeat (BShared l0 (ty_of v)) n) (repeat (BShared l1 (ty_of v)) n) A O.
Hypothesis Hfp0 : fp_applies fp0 A (VShrLoan l0 v).
Local Notation B := (push_abs [VBorrow (ty_of v) (SingleBorrow VPEpsilon (BShared l0 (ty_of v))); VShrLoan l1 (strip_outer_loans v)] O).

(** Outside the new abstraction the two walk in lockstep, the left at the
    unshifted address; at its loan the left is at [l0]'s loan; below it the
    right reads [strip_outer_loans] of what the left reads below [l0]. *)
Definition cr_rel (pil : full_path) (vl : val) (pi : full_path) (vr : val) : Prop :=
  ((forall i, fst pi <> InAbs 0 i) /\ pil = (abs_unshift (fst pi), snd pi) /\ RB l0 l1 (ty_of v) vl vr) \/
  (pi = (InAbs 0 1, []) /\ pil = fp0 /\ vl = VShrLoan l0 v /\ vr = VShrLoan l1 (strip_outer_loans v)) \/
  (exists dq, pi = (InAbs 0 1, PiUnloan :: strip_unloans dq) /\ pil = (fst fp0, snd fp0 ++ PiUnloan :: dq) /\ dp_applies dq v vl /\ vr = strip_outer_loans vl).

Lemma cr_get va y : (forall i, va <> InAbs 0 i) -> state_get_va va B = Some y ->
  exists yl, state_get_va (abs_unshift va) A = Some yl /\ RB l0 l1 (ty_of v) yl y.
Proof.
  intros Hn Hy; apply (rea_RB _ _ _ _ _ _ _ (fun E : l0 = l1 => Hl1 (eq_ind l0 (fun x => state_contains_loc x A) (SCL _ _ _ _ Hfp0 (IsShrLoan _ _)) l1 E)) Hrea).
  destruct va as [m x | j | [| r] i]; [exact Hy | exact Hy | exfalso; exact (Hn i eq_refl) | exact Hy].
Qed.

Lemma cr_step pil vl pi vr seg ur :
  fp_applies pil A vl -> fp_applies pi B vr -> cr_rel pil vl pi vr -> dp_applies [seg] vr ur ->
  (exists ul, dp_applies [seg] vl ul /\ cr_rel (push_backf seg pil) ul (push_backf seg pi) ur) \/
  (exists k vl', vl = VShrLoan k vl' /\ cr_rel (push_backf PiUnloan pil) vl' pi vr).
Proof.
  intros _ _ Hr Hd; unfold cr_rel in Hr |- *.
  destruct Hr as [(Hn & -> & HR) | [(-> & -> & -> & ->) | (dq & -> & -> & Hdq & ->)]].
  - destruct (RB_sub _ _ _ _ _ _ _ HR Hd) as (ul & Hul & HR'); left; exists ul; split; [exact Hul |].
    left; split; [exact Hn | split; [reflexivity | exact HR']].
  - inversion Hd; subst; match goal with H : dp_applies [] _ _ |- _ => inversion H; subst end.
    left; exists v; split; [constructor; constructor |]; right; right; exists []; split; [reflexivity |].
    split; [reflexivity | split; [constructor | reflexivity]].
  - assert (Hgo : forall seg' ul, seg' <> PiUnloan -> dp_applies [seg'] vl ul ->
              exists dq', push_backf seg' (InAbs 0 1, PiUnloan :: strip_unloans dq) = (InAbs 0 1, PiUnloan :: strip_unloans dq') /\
                push_backf seg' (fst fp0, snd fp0 ++ PiUnloan :: dq) = (fst fp0, snd fp0 ++ PiUnloan :: dq') /\ dp_applies dq' v ul).
    { intros seg' ul Hs Hu; exists (dq ++ [seg']); unfold push_backf, push_back; simpl; rewrite strip_snoc by exact Hs.
      split; [reflexivity | split; [rewrite <- app_assoc; reflexivity | exact (dp_applies_app _ _ _ _ _ Hdq Hu)]]. }
    pose proof (no_borrows_dp _ _ _ Hdq Hnbv) as Hnbl.
    destruct vl as [| a b | a t0 | t0 a | t0 | k t0 | k x | t0 bc | t0 | t0]; simpl in Hd.
    1,5,9,10: inversion Hd.
    + inversion Hd; subst; match goal with H : dp_applies [] _ _ |- _ => inversion H; subst end;
        [destruct (Hgo (PiProj 0) a ltac:(discriminate) ltac:(constructor; constructor)) as (dq' & E1 & E2 & E3)
        | destruct (Hgo (PiProj 1) b ltac:(discriminate) ltac:(constructor; constructor)) as (dq' & E1 & E2 & E3)];
        left; eexists; (split; [constructor; constructor |]); right; right; exists dq'; rewrite E1, E2; repeat split; assumption.
    + inversion Hd; subst; match goal with H : dp_applies [] _ _ |- _ => inversion H; subst end.
      destruct (Hgo (PiProj 0) a ltac:(discriminate) ltac:(constructor; constructor)) as (dq' & E1 & E2 & E3).
      left; eexists; (split; [constructor; constructor |]); right; right; exists dq'; rewrite E1, E2; repeat split; assumption.
    + inversion Hd; subst; match goal with H : dp_applies [] _ _ |- _ => inversion H; subst end.
      destruct (Hgo (PiProj 1) a ltac:(discriminate) ltac:(constructor; constructor)) as (dq' & E1 & E2 & E3).
      left; eexists; (split; [constructor; constructor |]); right; right; exists dq'; rewrite E1, E2; repeat split; assumption.
    + exfalso; apply Hnml; exists dq, k, t0; exact Hdq.
    + right; exists k, x; split; [reflexivity |]; right; right; exists (dq ++ [PiUnloan]).
      unfold push_backf, push_back; simpl; rewrite strip_unloan, <- app_assoc.
      split; [reflexivity | split; [reflexivity | split; [exact (dp_applies_app _ _ _ _ _ Hdq (DPUnloan _ _ _ _ (DPNil _))) | reflexivity]]].
    + inversion Hd; subst; exfalso; apply (proj1 Hnbl); do 3 eexists; split; [apply DPNil | econstructor; eassumption].
Qed.

Definition cr_lab (l' l : loc) : Prop := (l <> l1 /\ l' = l) \/ (l = l1 /\ l' = l0).

Lemma cr_bor pil vl pi tb bc q l u :
  fp_applies pil A vl -> fp_applies pi B (VBorrow tb bc) -> cr_rel pil vl pi (VBorrow tb bc) -> vp_applies q bc (BShared l u) ->
  (exists t' bc' l' u', vl = VBorrow t' bc' /\ vp_applies q bc' (BShared l' u') /\ cr_lab l' l) \/
  (exists k vl', vl = VShrLoan k vl' /\ cr_rel (push_backf PiUnloan pil) vl' pi (VBorrow tb bc)).
Proof.
  intros Hpil _ Hr He; unfold cr_rel in Hr.
  destruct Hr as [(_ & _ & HR) | [(_ & _ & _ & E) | (dq & _ & _ & Hdq & E)]];
    [| discriminate E | exfalso; pose proof (strip_outer_loans_not_borrow vl tb bc (no_borrows_dp _ _ _ Hdq Hnbv) (eq_sym E)) as Hd;
       destruct bc; inversion He; subst; simpl in Hd; try discriminate; apply Bool.andb_true_iff in Hd as [Hd0 Hd1]; discriminate].
  assert (Hl : forall bc0 q0 u0, vl = VBorrow tb bc0 -> vp_applies q0 bc0 (BShared l u0) -> l <> l1)
    by (intros bc0 q0 u0 -> He0 ->; apply Hl1; exact (SCL _ _ _ _ Hpil (IsShrEntry _ _ (HasShrEntry _ _ _ _ _ He0)))).
  left; inversion HR; subst.
  - exists tb, bc, l, u; split; [reflexivity | split; [exact He |]]; left; split; [exact (Hl _ _ _ eq_refl He) | reflexivity].
  - inversion He; subst; match goal with HE : ERB _ _ _ _ (BShared _ _) |- _ => inversion HE; subst end.
    + eexists _, _, l, u; split; [reflexivity | split; [constructor |]]; left; split; [| reflexivity]; eapply Hl; [reflexivity | constructor].
    + eexists _, _, l0, (ty_of v); split; [reflexivity | split; [constructor |]]; right; split; reflexivity.
  - inversion He; subst; match goal with HE : ERB _ _ _ _ (BShared l _) |- _ => inversion HE; subst end.
    all: try (eexists _, _, l, u; split; [reflexivity | split; [constructor |]]; left; split; [| reflexivity]; eapply Hl; [reflexivity | constructor]).
    all: eexists _, _, l0, (ty_of v); split; [reflexivity | split; [constructor |]]; right; split; reflexivity.
Qed.

Lemma cr_loan fp l u : fp_applies fp B (VShrLoan l u) -> forall l', cr_lab l' l ->
  exists fpl u', fp_applies fpl A (VShrLoan l' u') /\ cr_rel fpl (VShrLoan l' u') fp (VShrLoan l u).
Proof.
  intros [y [Hy Hd]] l' HL; destruct fp as [va dq]; cbn [fst snd] in Hy, Hd; unfold cr_rel.
  assert (Hout : (forall i, va <> InAbs 0 i) ->
            exists fpl u', fp_applies fpl A (VShrLoan l' u') /\
              ((forall i, fst (va, dq) <> InAbs 0 i) /\ fpl = (abs_unshift (fst (va, dq)), snd (va, dq)) /\ RB l0 l1 (ty_of v) (VShrLoan l' u') (VShrLoan l u) \/
               (va, dq) = (InAbs 0 1, []) /\ fpl = fp0 /\ VShrLoan l' u' = VShrLoan l0 v /\ VShrLoan l u = VShrLoan l1 (strip_outer_loans v) \/
               (exists dq', (va, dq) = (InAbs 0 1, PiUnloan :: strip_unloans dq') /\ fpl = (fst fp0, snd fp0 ++ PiUnloan :: dq') /\
                  dp_applies dq' v (VShrLoan l' u') /\ VShrLoan l u = strip_outer_loans (VShrLoan l' u')))).
  { intro Hn; destruct (cr_get va y Hn Hy) as (yl & Hyl & HR).
    destruct (RB_sub _ _ _ _ _ _ _ HR Hd) as (u'' & Hu'' & HRu).
    assert (Hu3 : exists a, u'' = VShrLoan l a /\ RB l0 l1 (ty_of v) (VShrLoan l a) (VShrLoan l u))
      by (inversion HRu; subst; eexists; (split; [reflexivity | first [apply RB_refl | apply RB_loan; assumption]])).
    destruct Hu3 as (a & -> & HRa).
    assert (Hl : l <> l1) by (intros ->; apply Hl1; exact (SCL _ (abs_unshift va, dq) _ _ (ex_intro _ yl (conj Hyl Hu'')) (IsShrLoan _ _))).
    destruct HL as [[_ ->] | [E _]]; [| exfalso; exact (Hl E)].
    exists (abs_unshift va, dq), a; split; [exists yl; split; [exact Hyl | exact Hu''] | left; split; [exact Hn | split; [reflexivity | exact HRa]]]. }
  destruct va as [m x | j | [| r] i]; try (apply Hout; intros i0 E; discriminate E).
  simpl in Hy; destruct i as [| [| i]]; simpl in Hy; [| | destruct i; discriminate Hy]; injection Hy as <-.
  - exfalso; inversion Hd; subst; match goal with H : vp_applies _ _ _ |- _ => inversion H end.
  - inversion Hd; subst.
    + destruct HL as [[Hl _] | [_ ->]]; [exfalso; exact (Hl eq_refl) |].
      exists fp0, v; split; [exact Hfp0 | right; left; repeat split].
    + exfalso; eapply (strip_outer_loans_no_locs v Hnml Hnbv); eapply VCL; [eassumption | apply IsShrLoan].
Qed.

Lemma cr_read p pi vr : not_nested A -> read1 B p pi vr -> exists pil vl, read1 A p pil vl /\ cr_rel pil vl pi vr.
Proof.
  intros Hn (bigv & Hg & Hpa & Hv).
  assert (Hn1 : forall i, Inframes 1 (snd p) <> InAbs 0 i) by (intros i E; discriminate E).
  destruct (cr_get _ _ Hn1 Hg) as (bl & Hgl & HR0).
  destruct (read_sim_aux A B cr_rel cr_lab Hn) with (pi := (Inframes 1 (snd p), @nil dp_segment)) (vr := bigv) (pc := fst p) (pi' := pi)
              (pil := (Inframes 1 (snd p), @nil dp_segment)) (vl := bl) as (pil' & vl' & Hpal & Hfpl & Hrel).
  - exact cr_step.
  - exact cr_bor.
  - exact cr_loan.
  - exact Hpa.
  - exists bigv; split; [exact Hg | constructor].
  - exists bl; split; [exact Hgl | constructor].
  - left; split; [exact Hn1 | split; [reflexivity | exact HR0]].
  - exists pil', vl'; split; [exists bl; split; [exact Hgl | split; [exact Hpal | exact Hfpl]] | exact (Hrel _ Hv)].
Qed.

End CopyRead.

Definition rel1 (l1 : loc) (fea : full_entry_addr) (X : state) : state := state_map (fea_path fea) (relabel_node (fea_vp fea) l1) X.

Lemma rea_transport l0 l1 T (P : state -> Prop) (F : state -> state) feas n X X' :
  P X ->
  (forall Y fea, P Y -> fea_applies fea Y (BShared l0 T) ->
     P (rel1 l1 fea Y) /\ exists fea', fea_applies fea' (F Y) (BShared l0 T) /\ F (rel1 l1 fea Y) = rel1 l1 fea' (F Y)) ->
  replace_entries_at feas (repeat (BShared l0 T) n) (repeat (BShared l1 T) n) X X' ->
  P X' /\ exists feas', replace_entries_at feas' (repeat (BShared l0 T) n) (repeat (BShared l1 T) n) (F X) (F X').
Proof.
  intros HP HF H; remember (repeat (BShared l0 T) n) as olds eqn:Eo; remember (repeat (BShared l1 T) n) as news eqn:En.
  revert n Eo En; induction H as [o | feas bs bs' fea b b' o o1 o2 Hr IH Hfa Hup]; intros n Eo En.
  - split; [exact HP | exists []; constructor].
  - destruct n as [| n]; [discriminate Eo |]; simpl in Eo, En; injection Eo as -> Eo; injection En as -> En.
    destruct (IH HP n Eo En) as [HP1 (feas' & Hr')].
    pose proof (proj1 (state_updates_entry_label _ _ _ l1 _ Hfa) Hup) as E2; subst o2.
    destruct (HF _ _ HP1 Hfa) as [HP2 (fea' & Hfa' & EF)].
    split; [exact HP2 |]; exists (fea' :: feas').
    apply (ReplaceEntriesAtCons feas' _ _ fea' (BShared l0 T) (BShared l1 T) (F o) (F o1)); [exact Hr' | exact Hfa' |].
    unfold rel1 in EF; rewrite EF; exact (proj2 (state_updates_entry_label _ _ _ l1 _ Hfa') eq_refl).
Qed.

Definition seatf (q : viewpoint) (b : borrow_entry) (u : val) : val :=
  match u with VBorrow t bc => VBorrow t (seat q b bc) | _ => u end.

Lemma seated_map q b Y Y' : seated q b Y Y' <->
  (exists t bc, fp_applies hp Y (VBorrow t bc) /\ vp_applies q bc (BDead TShr)) /\ Y' = state_map hp (seatf q b) Y.
Proof.
  split.
  - intros (t & bc & Hh & Hq & ->); split; [exists t, bc; split; assumption | rewrite (state_map_at _ _ _ _ Hh); reflexivity].
  - intros [(t & bc & Hh & Hq) ->]; exists t, bc; split; [exact Hh | split; [exact Hq | rewrite (state_map_at _ _ _ _ Hh); reflexivity]].
Qed.

Lemma rea_seat q b l0 l1 T feas n X X' Y :
  replace_entries_at feas (repeat (BShared l0 T) n) (repeat (BShared l1 T) n) X X' -> seated q b X Y ->
  exists Y' feas', seated q b X' Y' /\ replace_entries_at feas' (repeat (BShared l0 T) n) (repeat (BShared l1 T) n) Y Y'.
Proof.
  intros H HY; apply seated_map in HY as [HP ->].
  destruct (rea_transport l0 l1 T (fun Z => exists t bc, fp_applies hp Z (VBorrow t bc) /\ vp_applies q bc (BDead TShr))
              (state_map hp (seatf q b)) feas n X X' HP) as [HP' (feas' & Hr')]; [| exact H |].
  - intros Y0 [va [d qf]] HP0 Hfa.
    assert (HY0 : seated q b Y0 (state_map hp (seatf q b) Y0)) by (apply seated_map; split; [exact HP0 | reflexivity]).
    destruct (seated_upd_any q b qf (set_label l1) (BShared l0 T) Y0 _ (va, d) HY0 Hfa ltac:(discriminate) eq_refl) as [HS Hfa'].
    apply seated_map in HS as [HP1 E]; split; [exact HP1 |].
    exists (va, (d, qf)); split; [exact Hfa' | exact (eq_sym E)].
  - exists (state_map hp (seatf q b) X'), feas'; split; [apply seated_map; split; [exact HP' | reflexivity] | exact Hr'].
Qed.

Lemma rea_push_abs C l0 l1 T feas n X X' :
  replace_entries_at feas (repeat (BShared l0 T) n) (repeat (BShared l1 T) n) X X' ->
  exists feas', replace_entries_at feas' (repeat (BShared l0 T) n) (repeat (BShared l1 T) n) (push_abs C X) (push_abs C X').
Proof.
  intro H; destruct (rea_transport l0 l1 T (fun _ => True) (push_abs C) feas n X X' I) as [_ HR]; [| exact H | exact HR].
  intros Y fea _ Hfa; split; [exact I |].
  destruct (fea_applies_inv _ _ _ Hfa) as (t & bc & Hp & He).
  exists (fea_of (abs_shift_path (fea_path fea)) (fea_vp fea)); split.
  - exact (fea_applies_at _ _ _ _ _ _ (push_abs_shift_applies _ _ _ _ Hp) He).
  - unfold rel1; rewrite fea_path_of, fea_vp_of; symmetry; apply push_abs_shift_map.
Qed.

Definition wrapf (lw : loc) (u : val) : val := VShrLoan lw u.

Lemma rea_wrap pi lw l0 l1 T feas n X X' :
  replace_entries_at feas (repeat (BShared l0 T) n) (repeat (BShared l1 T) n) X X' ->
  exists feas', replace_entries_at feas' (repeat (BShared l0 T) n) (repeat (BShared l1 T) n) (state_map pi (wrapf lw) X) (state_map pi (wrapf lw) X').
Proof.
  intro H; destruct (rea_transport l0 l1 T (fun _ => True) (state_map pi (wrapf lw)) feas n X X' I) as [_ HR]; [| exact H | exact HR].
  intros Y [va [d q]] _ Hfa; split; [exact I |].
  destruct (fea_applies_inv _ _ _ Hfa) as (tb & bc & Hp & He); unfold fea_path, fea_vp; cbn [fst snd] in Hp, He.
  unfold rel1; unfold fea_path, fea_vp; cbn [fst snd].
  destruct pi as [vp dp].
  assert (Hdj : fp_disjoint (va, d) (vp, dp) ->
           exists fea', fea_applies fea' (state_map (vp, dp) (wrapf lw) Y) (BShared l0 T) /\
             state_map (vp, dp) (wrapf lw) (state_map (va, d) (relabel_node q l1) Y) = state_map (fea_path fea') (relabel_node (fea_vp fea') l1) (state_map (vp, dp) (wrapf lw) Y)).
  { intro Hd; exists (va, (d, q)); split.
    - exact (fea_applies_at (va, d) _ _ _ _ _ (state_map_disjoint_applies _ _ _ _ _ (fp_disjoint_sym _ _ Hd) Hp) He).
    - unfold fea_path, fea_vp; cbn [fst snd]; apply state_map_comm; exact (fp_disjoint_sym _ _ Hd). }
  destruct (val_addr_eq_dec va vp) as [<- | Hne]; [| apply Hdj; intros [[E _] | [E _]]; simpl in E; congruence].
  destruct (dp_cases dp d) as [[s ->] | [(seg & s & ->) | Hdis]].
  - destruct Hp as [r [Hr Hd]]; destruct (dp_applies_split _ _ _ _ Hd) as (u0 & Hu0 & Hs).
    exists (va, (dp ++ PiUnloan :: s, q)); split.
    + refine (fea_applies_at (va, dp ++ PiUnloan :: s) _ _ _ _ _ _ He).
      assert (Hu : fp_applies (va, dp) Y u0) by (exists r; split; [exact Hr | exact Hu0]).
      exact (fp_applies_app (va, dp) (PiUnloan :: s) _ _ _ (state_map_applies (va, dp) Y u0 (wrapf lw) Hu) (DPUnloan _ _ _ _ Hs)).
    + unfold fea_path, fea_vp; cbn [fst snd]; rewrite !state_map_app, !state_map_comp; reflexivity.
  - destruct (map_keeps_shared seg s (wrapf lw) tb bc q l0 T He) as (bc' & Ebc & He').
    exists (va, (d, q)); split.
    + refine (fea_applies_at (va, d) _ _ _ _ _ _ He'); rewrite state_map_app, <- Ebc; exact (state_map_applies _ _ _ _ Hp).
    + unfold fea_path, fea_vp; cbn [fst snd]; rewrite !state_map_app, !state_map_comp; apply state_map_ext; intro x; apply relabel_node_map.
  - apply Hdj; intros [[_ P] | [_ P]]; apply Hdis; [right | left]; exact P.
Qed.

(** An abstraction's borrow of a loan inside [v0] is replaced by a borrow
    of [v0]'s loan [l0]. *)
Lemma edge_lift Z C k Tk l0 v0 :
  state_contains (VShrLoan l0 v0) Z -> loan_inside k v0 ->
  le_sharp (push_abs (VBorrow Tk (SingleBorrow VPEpsilon (BShared k Tk)) :: C) Z)
           (push_abs (VBorrow (ty_of v0) (SingleBorrow VPEpsilon (BShared l0 (ty_of v0))) :: C) Z).
Proof.
  intros [fp0 Hfp0] Hli.
  set (R := VBorrow (ty_of v0) (SingleBorrow VPEpsilon (BShared l0 (ty_of v0)))); set (K := VBorrow Tk (SingleBorrow VPEpsilon (BShared k Tk))).
  eapply rt_trans; [apply rt_step, (LeFreshSharedBorrow _ l0 v0); exists (abs_shift_path fp0); exact (push_abs_shift_applies _ _ _ _ Hfp0) |]; fold R.
  change (push_anon R (push_abs (K :: C) Z)) with {| frames := frames Z; anons := R :: anons Z; abs := (K :: C) :: abs Z |}.
  eapply rt_trans; [apply rt_step, (LeToAbs _ R _ _ [[R]]); exact (ToAbsBorrow _ _ _ (ContentToAbsSingle _ _ _ (EntryToAbsShared _ _))) |]; simpl.
  eapply rt_trans; [apply rt_step, (LeMergeAbs _ _ _ [R] (K :: C) _ (MergeAbsUnion _ _)) |]; simpl.
  eapply rt_trans; [apply rt_step, LePermInAbs, perm_swap |].
  apply rt_step, LeAbsDropCoveredBorrow; apply (CoversUnder _ _ _ l0 (ty_of v0) v0); [left; reflexivity | | exact Hli].
  exists (abs_shift_path fp0); exact (push_abs_shift_applies (R :: C) _ _ _ Hfp0).
Qed.

Lemma seatf_relabel q k l T X :
  state_map hp (relabel_node q l) (state_map hp (seatf q (BShared k T)) X) = state_map hp (seatf q (BShared l T)) X.
Proof.
  rewrite state_map_comp; apply state_map_ext; intros [| | | | | | | t bc | |]; try reflexivity.
  simpl; unfold seat; rewrite content_upd_comp; reflexivity.
Qed.

(** The left reuses the loan [k] the right reads through: its borrow is
    retargeted to [lw] and the copy symbolized. *)
Lemma retarget_sym q k u lw X fpk :
  fp_applies fpk X (VShrLoan k u) -> ~ top_frame (fst fpk) -> ~ state_contains_loc lw X -> lw <> k ->
  no_bottoms u -> no_mut_loans u -> no_borrows u -> no_ignored u -> nob sym_pair u ->
  forall X1 X2, seated q (BShared k (ty_of u)) X X1 -> seated q (BShared lw (ty_of u)) X X2 ->
  le_sharp X1 (push_abs [VBorrow (ty_of u) (SingleBorrow VPEpsilon (BShared k (ty_of u))); VShrLoan lw (sym_of (ty_of u))] X2).
Proof.
  intros Hk Hnt Hlw Hne Hnb Hnm Hnbor Hni Hsp X1 X2 H1 H2.
  pose proof H1 as (t & bc & Hh & Hq & _).
  apply seated_map in H1 as [_ ->]; apply seated_map in H2 as [_ ->].
  set (b := BShared k (ty_of u)).
  assert (Hf : fea_applies (fea_of hp q) (state_map hp (seatf q b) X) b).
  { refine (fea_applies_at _ _ _ t (seat q b bc) _ _ (content_upd_applies _ _ _ (fun _ => b) Hq)).
    exact (state_map_applies _ _ _ (seatf q b) Hh). }
  eapply rt_trans.
  { apply rt_step, (LeReborrowSharedBorrow 1 k lw u _ (state_map hp (seatf q (BShared lw (ty_of u))) X)).
    - intro Hc; destruct (hold_locs _ _ _ _ _ _ Hh (eq_ind _ (state_contains_loc lw) Hc _ (state_map_at _ _ _ _ Hh)) Hq eq_refl) as [C | C];
        [exact (Hlw C) | simpl in C; exact (Hne C)].
    - exact Hnb.
    - exact Hnm.
    - exact Hnbor.
    - exists fpk; exact (state_map_disjoint_applies _ _ _ _ _ (not_top_disjoint fpk Hnt) Hk).
    - exists [fea_of hp q]; simpl.
      apply (ReplaceEntriesAtCons [] [] [] (fea_of hp q) b (BShared lw (ty_of u)) _ (state_map hp (seatf q b) X)); [constructor | exact Hf |].
      apply (state_updates_entry_label _ _ _ lw _ Hf); rewrite fea_path_of, fea_vp_of; symmetry; apply seatf_relabel. }
  set (Y := state_map hp (seatf q (BShared lw (ty_of u))) X).
  pose proof (symbolize_tree (strip_outer_loans u) (InAbs 0 1, [PiUnloan])
                (push_abs [VBorrow (ty_of u) (SingleBorrow VPEpsilon (BShared k (ty_of u))); VShrLoan lw (strip_outer_loans u)] Y)
                ltac:(exists (VShrLoan lw (strip_outer_loans u)); split; [reflexivity | constructor; constructor])
                ltac:(apply (strip_outer_loans_no_locs u); assumption) ltac:(apply clean_strip_outer_loans; [assumption .. | exact (proj1 (no_bottoms_clean _) Hnb)])
                ltac:(apply ig_strip_outer_loans; [assumption .. | exact (proj1 (no_ignored_nob _) Hni)]) ltac:(apply sp_shr; [assumption .. | exact Hsp])) as H.
  rewrite ty_of_strip_outer_loans in H; exact H.
Qed.

Lemma strip_outer_loans_wrap s v u lw : dp_applies s v u -> no_borrows v -> strip_outer_loans (val_map s (wrapf lw) v) = strip_outer_loans v.
Proof.
  induction 1 as [v | v0 v1 v dp Hv IH | v0 v1 v dp Hv IH | v0 v tt dp Hv IH | v0 v tt dp Hv IH | v0 v l dp Hv IH
                 | tb bc q l v0 v dp He Hv IH]; intro Hn; simpl; try reflexivity.
  - rewrite IH; [reflexivity | exact (no_borrows_dp [PiProj 0] _ _ (DPPair0 _ _ _ _ (DPNil _)) Hn)].
  - rewrite IH; [reflexivity | exact (no_borrows_dp [PiProj 1] _ _ (DPPair1 _ _ _ _ (DPNil _)) Hn)].
  - rewrite IH; [reflexivity | exact (no_borrows_dp [PiProj 0] _ _ (DPLeft _ _ _ _ (DPNil _)) Hn)].
  - rewrite IH; [reflexivity | exact (no_borrows_dp [PiProj 1] _ _ (DPRight _ _ _ _ (DPNil _)) Hn)].
  - exact (IH (no_borrows_dp [PiUnloan] _ _ (DPUnloan _ _ _ _ (DPNil _)) Hn)).
  - exfalso; apply (proj1 Hn); exists [], l, (VBorrow tb bc); split; [constructor | econstructor; exact He].
Qed.

(** The loan [l0] after the left wraps a value: moved below the wrap, or
    holding the wrap, which [strip_outer_loans] erases. *)
Lemma wrap_loan pi lw u o fp0 l0 v :
  fp_applies pi o u -> (forall k w, u <> VShrLoan k w) -> fp_applies fp0 o (VShrLoan l0 v) ->
  no_bottoms v -> no_mut_loans v -> no_borrows v ->
  exists fp1 v', fp_applies fp1 (state_map pi (wrapf lw) o) (VShrLoan l0 v') /\ fst fp1 = fst fp0 /\ ty_of v' = ty_of v /\
    strip_outer_loans v' = strip_outer_loans v /\ no_bottoms v' /\ no_mut_loans v' /\ no_borrows v'.
Proof.
  destruct pi as [va d], fp0 as [va0 d0]; intros Hu Hnl Hf Hnb Hnm Hnbor.
  assert (Hsame : fp_disjoint (va0, d0) (va, d) ->
           exists fp1 v', fp_applies fp1 (state_map (va, d) (wrapf lw) o) (VShrLoan l0 v') /\ fst fp1 = fst (va0, d0) /\ ty_of v' = ty_of v /\
             strip_outer_loans v' = strip_outer_loans v /\ no_bottoms v' /\ no_mut_loans v' /\ no_borrows v').
  { intro Hd; exists (va0, d0), v; split; [exact (state_map_disjoint_applies _ _ _ _ _ (fp_disjoint_sym _ _ Hd) Hf) |].
    split; [reflexivity | split; [reflexivity | split; [reflexivity | split; [exact Hnb | split; [exact Hnm | exact Hnbor]]]]]. }
  destruct (val_addr_eq_dec va0 va) as [-> | Hne]; [| apply Hsame; intros [[E _] | [E _]]; simpl in E; congruence].
  destruct (dp_cases d d0) as [[s ->] | [(seg & s & ->) | Hdis]].
  - pose proof (fp_applies_below _ _ _ _ _ _ Hu Hf) as Hs.
    destruct s as [| s0 s]; [apply dp_nil_eq in Hs; exfalso; exact (Hnl _ _ Hs) |].
    exists (va, d ++ PiUnloan :: s0 :: s), v; split.
    + exact (fp_applies_app (va, d) (PiUnloan :: s0 :: s) _ _ _ (state_map_applies _ _ _ (wrapf lw) Hu) (DPUnloan _ _ _ _ Hs)).
    + split; [reflexivity | split; [reflexivity | split; [reflexivity | split; [exact Hnb | split; [exact Hnm | exact Hnbor]]]]].
  - pose proof (fp_applies_below _ _ _ _ _ _ Hf Hu) as Hs.
    inversion Hs as [| | | | | ? ? ? ? Hs' |]; subst.
    exists (va, d0), (val_map s (wrapf lw) v); split.
    + rewrite state_map_app; exact (state_map_applies _ _ _ (val_map (PiUnloan :: s) (wrapf lw)) Hf).
    + split; [reflexivity |]; split; [exact (val_map_ty _ _ _ (wrapf lw) Hs' eq_refl) |]; split; [exact (strip_outer_loans_wrap _ _ _ _ Hs' Hnbor) |].
      rewrite (val_map_at _ _ _ (wrapf lw) Hs'); change (val_map s (fun _ => wrapf lw u) v) with (val_set s v (VShrLoan lw u)).
      split; [| split].
      * apply no_bottoms_clean; apply no_bottoms_clean in Hnb; apply (set_nob bt s v u (VShrLoan lw u) bt_shape Hs' eq_refl Hnb).
        apply nob_loan_any; [intros [(t & E) | (t & bc & E & _)]; discriminate E | exact (nob_sub _ _ _ _ Hs' Hnb)].
      * apply no_mut_loans_nob; apply no_mut_loans_nob in Hnm; apply (set_nob mut_loan s v u (VShrLoan lw u) mut_loan_shape' Hs' eq_refl Hnm).
        apply nob_loan_any; [intros (k & t & E); discriminate E | exact (nob_sub _ _ _ _ Hs' Hnm)].
      * apply no_borrows_nob; apply no_borrows_nob in Hnbor as [Hm Hb]; split.
        -- apply (set_nob _ s v u (VShrLoan lw u) mb_shape Hs' eq_refl Hm); apply nob_loan_any; [intros [k Hk]; inversion Hk | exact (nob_sub _ _ _ _ Hs' Hm)].
        -- apply (set_nob _ s v u (VShrLoan lw u) sb_shape Hs' eq_refl Hb); apply nob_loan_any; [intros [k Hk]; inversion Hk | exact (nob_sub _ _ _ _ Hs' Hb)].
  - apply Hsame; intros [[_ P] | [_ P]]; apply Hdis; [right | left]; exact P.
Qed.

Lemma not_top_shift fp : ~ top_frame (fst fp) -> ~ top_frame (fst (abs_shift_path fp)).
Proof. destruct fp as [[m x | j | r i] d]; simpl; [exact (fun H => H) | exact (fun H => H) | intros _ (x & E); discriminate E]. Qed.

Lemma seated_push_abs q b C X Y : seated q b X Y -> seated q b (push_abs C X) (push_abs C Y).
Proof.
  intros (t & bc & Hh & Hq & ->); exists t, bc; split; [exact (proj2 (fp_push_abs_nonabs _ _ _ _ _ hp_nonabs) Hh) |].
  split; [exact Hq | rewrite write_hp_push_abs; reflexivity].
Qed.

Lemma perm_abs_seated q b C D X Y Z : seated q b (push_abs C (push_abs D X)) Y -> seated q b (push_abs D (push_abs C X)) Z -> le_sharp Y Z.
Proof.
  intros (t & bc & Hh & Hq & ->) (t' & bc' & Hh' & Hq' & ->).
  assert (Hh2 : fp_applies hp (push_abs C (push_abs D X)) (VBorrow t' bc')).
  { apply (proj2 (fp_push_abs_nonabs _ _ _ _ _ hp_nonabs)), (proj2 (fp_push_abs_nonabs _ _ _ _ _ hp_nonabs)).
    exact (proj1 (fp_push_abs_nonabs _ _ _ _ _ hp_nonabs) (proj1 (fp_push_abs_nonabs _ _ _ _ _ hp_nonabs) Hh')). }
  pose proof (fp_applies_det _ _ _ _ Hh Hh2) as E; injection E as -> ->.
  rewrite !write_hp_push_abs; apply rt_step, (LePermAbs _ _ (C :: D :: _) (D :: C :: _)), perm_swap.
Qed.

Lemma shr_case_LeReborrowSharedBorrow n l0 l1 v o o' :
  ~ state_contains_loc l1 o -> no_bottoms v -> no_mut_loans v -> no_borrows v -> state_contains (VShrLoan l0 v) o ->
  replace_entries (repeat (BShared l0 (ty_of v)) n) (repeat (BShared l1 (ty_of v)) n) o o' ->
  shr_case' o (push_abs [VBorrow (ty_of v) (SingleBorrow VPEpsilon (BShared l0 (ty_of v))); VShrLoan l1 (strip_outer_loans v)] o').
Proof.
  intros Hl1 Hnb Hnml Hnbor [fp0 Hfp0] [feas Hrea] Hw q p lr B' Hs Hfresh.
  pose proof Hw as (Hlw & Hig & Hab & Hsp & H0).
  set (Ab := [VBorrow (ty_of v) (SingleBorrow VPEpsilon (BShared l0 (ty_of v))); VShrLoan l1 (strip_outer_loans v)]) in *.
  assert (Hne : l0 <> l1) by (intros <-; exact (Hl1 (SCL _ _ _ _ Hfp0 (IsShrLoan _ _)))).
  assert (Hnt0 : ~ top_frame (fst fp0)) by (intros (x & E); destruct fp0 as [va0 d0]; simpl in E; subst va0; exact (H0 x d0 l0 v Hfp0)).
  assert (HlB : le1 o (push_abs Ab o')) by exact (LeReborrowSharedBorrow n l0 l1 v o o' Hl1 Hnb Hnml Hnbor (ex_intro _ fp0 Hfp0) (ex_intro _ feas Hrea)).
  assert (H0B : top_noshr (push_abs Ab o')) by exact (le1_top_noshr _ _ HlB H0).
  assert (Hl1B : state_contains_loc l1 (push_abs Ab o')).
  { refine (SCL _ (InAbs 0 1, []) (VShrLoan l1 (strip_outer_loans v)) _ _ (IsShrLoan _ _)); exists (VShrLoan l1 (strip_outer_loans v)); split; [reflexivity | constructor]. }
  assert (Hhold : forall t bc, fp_applies hp (push_abs Ab o') (VBorrow t bc) -> vp_applies q bc (BDead TShr) ->
            exists bcl, fp_applies hp o (VBorrow t bcl) /\ vp_applies q bcl (BDead TShr)).
  { intros t bc [y [Hy Hd]] Hq; inversion Hd; subst.
    destruct (cr_get n l0 l1 v o o' feas fp0 Hl1 Hrea Hfp0 (Inframes 0 InVar) _ ltac:(intros i E; discriminate E) Hy) as (yl & Hyl & HR).
    destruct (RB_dead _ _ _ _ _ _ _ _ HR Hq) as (bcl & -> & Hq'); exists bcl; split; [exists (VBorrow t bcl); split; [exact Hyl | constructor] | exact Hq']. }
  assert (Hrep : forall m X Xr feas' v' fp1 k Tk A2 B2,
            replace_entries_at feas' (repeat (BShared l0 (ty_of v)) m) (repeat (BShared l1 (ty_of v)) m) X Xr ->
            fp_applies fp1 X (VShrLoan l0 v') -> ~ top_frame (fst fp1) -> ty_of v' = ty_of v -> strip_outer_loans v' = strip_outer_loans v ->
            no_bottoms v' -> no_mut_loans v' -> no_borrows v' -> ~ state_contains_loc l1 X -> k <> l1 ->
            seated q (BShared k Tk) X A2 -> seated q (BShared k Tk) (push_abs Ab Xr) B2 -> le_sharp A2 B2).
  { intros m X Xr feas' v' fp1 k Tk A2 B2 Hr Hf1 Ht1 Ety Esp Hnb' Hnm' Hnbor' HlX Hk HA HB.
    destruct (rea_seat _ _ _ _ _ _ _ _ _ _ Hr HA) as (Y' & feas'' & HY & Hr2).
    rewrite (seated_det _ _ _ _ _ HB (seated_push_abs _ _ Ab _ _ HY)).
    pose proof HA as (ta & bca & Hha & Hqa & EA).
    rewrite <- Ety in Hr2.
    unfold Ab; rewrite <- Ety, <- Esp; apply rt_step, (LeReborrowSharedBorrow m l0 l1 v' A2 Y').
    - intro Hc; rewrite EA in Hc; destruct (hold_locs _ _ _ _ _ _ Hha Hc Hqa eq_refl) as [C | C]; [exact (HlX C) | simpl in C; congruence].
    - exact Hnb'.
    - exact Hnm'.
    - exact Hnbor'.
    - exists fp1; rewrite EA; exact (state_map_disjoint_applies _ _ _ _ _ (not_top_disjoint fp1 Ht1) Hf1).
    - exists feas''; exact Hr2. }
  destruct Hs as (pi & vr & om & t & bc & Hr & Hnbr & Hnmr & Hsb & Hh & Hq & ->).
  pose proof (read1_not_top _ _ _ _ H0B Hr) as Hntr.
  destruct (cr_read n l0 l1 v o o' feas fp0 Hl1 Hnml Hnbor Hrea Hfp0 p pi vr (loans_wf_not_nested _ Hlw) Hr) as (pil & vl & Hrl & Hrel).
  pose proof Hrl as (bg & Hgl & Hpal & Hvl); pose proof Hr as (bg' & _ & _ & Hv).
  destruct Hrel as [(Hn0 & -> & HR) | [(-> & -> & -> & ->) | (dq & -> & -> & Hdq & ->)]].
  - (* outside the copy: the same borrow, then the rule *)
    destruct (RB_clean _ _ _ _ _ HR Hnbr Hnmr) as [Hnbl Hnml'].
    pose proof (RB_ty _ _ _ _ _ HR) as Ety.
    inversion Hsb as [pi0 l2 v0 o0 | pi0 v0 l2 o0 o1 Hnap Hnlr Hfr Hu | pi0 v0 l2 o0 r i dp2 lk vk Ea Hnlr Hfr Ed Hlk]; subst.
    + assert (Hvl' : exists u', vl = VShrLoan lr u') by (inversion HR; subst; eexists; reflexivity).
      destruct Hvl' as [u' ->].
      destruct (Hhold _ _ Hh Hq) as (bcl & Hhl & Hql).
      assert (Hlr1 : lr <> l1) by (intros ->; exact (Hl1 (SCL _ _ _ _ Hvl (IsShrLoan _ _)))).
      exists lr, (state_write hp o (VBorrow t (seat q (BShared lr (ty_of (VShrLoan lr v0))) bcl))); split.
      * exists (abs_unshift (fst pi), snd pi), (VShrLoan lr u'), o, t, bcl; split; [exact Hrl |]; split; [exact Hnbl |]; split; [exact Hnml' |].
        split; [apply ShrBorrowReuse |]; split; [exact Hhl | split; [exact Hql | rewrite Ety; reflexivity]].
      * exact (Hrep n o o' feas v fp0 lr _ _ _ Hrea Hfp0 Hnt0 eq_refl eq_refl Hnb Hnml Hnbor Hl1 Hlr1
                 (ex_intro _ t (ex_intro _ bcl (conj Hhl (conj Hql eq_refl)))) (ex_intro _ t (ex_intro _ bc (conj Hh (conj Hq eq_refl))))).
    + apply state_updates_write in Hu as [_ ->].
      destruct pi as [va d]; cbn [fst snd] in *.
      assert (Eva : abs_unshift va = va) by (destruct va as [| | [| r] i]; [reflexivity | reflexivity | exfalso; exact (Hnap 0 i eq_refl) | exfalso; exact (Hnap (S r) i eq_refl)]).
      rewrite Eva in Hrl, Hvl.
      assert (Hvn : forall k w, vl <> VShrLoan k w) by exact (RB_notloan _ _ _ _ _ HR Hnlr).
      pose proof (Hfresh Hfr) as HlrA.
      assert (Hlr1 : lr <> l1) by (intros ->; exact (Hfr Hl1B)).
      assert (HvrO : fp_applies (va, d) o' vr) by exact (proj1 (fp_push_abs_nonabs _ _ _ _ _ Hnap) Hv).
      assert (Eom : state_write (va, d) (push_abs Ab o') (VShrLoan lr vr) = push_abs Ab (state_map (va, d) (wrapf lr) o'))
        by (rewrite (write_push_abs_nonabs _ _ _ _ _ Hnap), (state_map_at _ _ _ (wrapf lr) HvrO); reflexivity).
      assert (EX : state_write (va, d) o (VShrLoan lr vl) = state_map (va, d) (wrapf lr) o) by (rewrite (state_map_at _ _ _ (wrapf lr) Hvl); reflexivity).
      assert (HhB : fp_applies hp (push_abs Ab o') (VBorrow t bc)).
      { destruct Hh as [b0 [Hb0 Hd0]]; exists b0; split; [| exact Hd0]; rewrite <- Hb0; symmetry; apply (state_map_get_other (va, d)).
        intro E; apply Hntr; exists InVar; simpl in E; congruence. }
      destruct (Hhold _ _ HhB Hq) as (bcl & Hhl & Hql).
      assert (Hhl1 : fp_applies hp (state_write (va, d) o (VShrLoan lr vl)) (VBorrow t bcl))
        by exact (state_map_disjoint_applies _ _ _ _ _ (fp_disjoint_sym _ _ (not_top_disjoint (va, d) Hntr)) Hhl).
      exists lr, (state_write hp (state_write (va, d) o (VShrLoan lr vl)) (VBorrow t (seat q (BShared lr (ty_of vr)) bcl))); split.
      * exists (va, d), vl, (state_write (va, d) o (VShrLoan lr vl)), t, bcl; split; [exact Hrl |]; split; [exact Hnbl |]; split; [exact Hnml' |]; split.
        -- apply ShrBorrowWrap; [exact Hnap | exact Hvn | exact HlrA | apply state_updates_write; split; [exists vl; split; [exact Hvl | reflexivity] | reflexivity]].
        -- split; [exact Hhl1 | split; [exact Hql | rewrite Ety; reflexivity]].
      * destruct (rea_wrap (va, d) lr l0 l1 (ty_of v) feas n o o' Hrea) as (feas' & Hr').
        destruct (wrap_loan (va, d) lr vl o fp0 l0 v Hvl Hvn Hfp0 Hnb Hnml Hnbor) as (fp1 & v' & Hf1 & Efst & Ety' & Esp & Hnb' & Hnm' & Hnbor').
        refine (Hrep n _ _ feas' v' fp1 lr (ty_of vr) _ _ Hr' Hf1 _ Ety' Esp Hnb' Hnm' Hnbor' _ Hlr1 _ _).
        -- rewrite Efst; exact Hnt0.
        -- rewrite <- EX; intro Hc.
           destruct (state_updates_locs _ _ _ _ _ (proj2 (state_updates_write (va, d) o (VShrLoan lr vl) _) (conj (ex_intro _ vl (conj Hvl eq_refl)) eq_refl)) Hc) as [C | C];
             [exact (Hl1 C) |].
           apply vcl_shr_loan in C as [C | C]; [exact (Hlr1 (eq_sym C)) | exact (Hl1 (fp_applies_locs _ _ _ _ Hvl C))].
        -- rewrite <- EX; exists t, bcl; split; [exact Hhl1 | split; [exact Hql | reflexivity]].
        -- rewrite <- Eom; exists t, bc; split; [exact Hh | split; [exact Hq | reflexivity]].
    + destruct pi as [va d]; cbn [fst snd] in Ea, Ed, Hlk, Hn0 |- *; subst va d.
      destruct r as [| r]; [exfalso; exact (Hn0 i eq_refl) |]; cbn [abs_unshift fst snd] in Hrl, Hvl |- *.
      destruct Hlk as [yk [Hyk Hdk]].
      destruct (cr_get n l0 l1 v o o' feas fp0 Hl1 Hrea Hfp0 (InAbs (S r) i) yk ltac:(intros i' E; discriminate E) Hyk) as (ykl & Hykl & HRk).
      destruct (RB_sub _ _ _ _ _ _ _ HRk Hdk) as (uk & Huk & HRu).
      assert (Huk' : exists vkl, uk = VShrLoan lk vkl /\ RB l0 l1 (ty_of v) vkl vk)
        by (inversion HRu; subst; eexists; (split; [reflexivity | first [apply RB_refl | assumption]])).
      destruct Huk' as (vkl & -> & HRvk).
      assert (HlkA : fp_applies (InAbs r i, []) o (VShrLoan lk vkl)) by (exists ykl; split; [exact Hykl | exact Huk]).
      pose proof (RB_ty _ _ _ _ _ HRvk) as Etk.
      pose proof (Hfresh Hfr) as HlrA.
      assert (Hlr1 : lr <> l1) by (intros ->; exact (Hfr Hl1B)).
      set (Cl := [VBorrow (ty_of vk) (SingleBorrow VPEpsilon (BShared lk (ty_of vk))); VShrLoan lr (sym_of (ty_of vr))]).
      assert (HhB : fp_applies hp (push_abs Ab o') (VBorrow t bc)) by exact (proj1 (fp_push_abs_nonabs _ _ _ _ _ hp_nonabs) Hh).
      destruct (Hhold _ _ HhB Hq) as (bcl & Hhl & Hql).
      assert (Hhl1 : fp_applies hp (push_abs Cl o) (VBorrow t bcl)) by exact (proj2 (fp_push_abs_nonabs _ _ _ _ _ hp_nonabs) Hhl).
      exists lr, (state_write hp (push_abs Cl o) (VBorrow t (seat q (BShared lr (ty_of vr)) bcl))); split.
      * exists (InAbs r i, PiUnloan :: dp2), vl, (push_abs Cl o), t, bcl; split; [exact Hrl |]; split; [exact Hnbl |]; split; [exact Hnml' |]; split.
        -- unfold Cl; rewrite <- Etk, <- Ety.
           exact (ShrBorrowAbs (InAbs r i, PiUnloan :: dp2) vl lr o r i dp2 lk vkl eq_refl (RB_notloan _ _ _ _ _ HR Hnlr) HlrA eq_refl HlkA).
        -- split; [exact Hhl1 | split; [exact Hql | rewrite Ety; reflexivity]].
      * destruct (rea_push_abs Cl l0 l1 (ty_of v) feas n o o' Hrea) as (feas' & Hr').
        assert (HhB2 : fp_applies hp (push_abs Ab (push_abs Cl o')) (VBorrow t bc)).
        { apply (proj2 (fp_push_abs_nonabs _ _ _ _ _ hp_nonabs)), (proj2 (fp_push_abs_nonabs _ _ _ _ _ hp_nonabs)).
          exact (proj1 (fp_push_abs_nonabs _ _ _ _ _ hp_nonabs) HhB). }
        assert (HB2 : seated q (BShared lr (ty_of vr)) (push_abs Ab (push_abs Cl o')) (state_map hp (seatf q (BShared lr (ty_of vr))) (push_abs Ab (push_abs Cl o'))))
          by (apply seated_map; split; [exists t, bc; split; [exact HhB2 | exact Hq] | reflexivity]).
        eapply rt_trans.
        { refine (Hrep n _ _ feas' v (abs_shift_path fp0) lr (ty_of vr) _ _ Hr' (push_abs_shift_applies _ _ _ _ Hfp0) (not_top_shift _ Hnt0)
                    eq_refl eq_refl Hnb Hnml Hnbor _ Hlr1 _ HB2).
          - intro Hc; destruct (scl_push_abs _ _ _ Hc) as [C | (e & He & C)]; [exact (Hl1 C) |].
            destruct He as [<- | [<- | []]].
            + apply vcl_borrow in C as (q' & b' & He' & C); inversion He'; subst; simpl in C.
              apply Hl1; first [rewrite C | rewrite <- C]; exact (SCL _ _ _ _ HlkA (IsShrLoan _ _)).
            + apply vcl_shr_loan in C as [C | C]; [exact (Hlr1 (eq_sym C)) | exact (sym_of_no_locs _ _ C)].
          - exists t, bcl; split; [exact Hhl1 | split; [exact Hql | reflexivity]]. }
        exact (perm_abs_seated _ _ _ _ _ _ _ HB2 (ex_intro _ t (ex_intro _ bc (conj Hh (conj Hq eq_refl))))).
  - (* the right reuses the copy's loan: the left reuses [l0], one more entry retargeted *)
    inversion Hsb as [pi0 l2 v0 o0 | pi0 v0 l2 o0 o1 Hnap Hnlr Hfr Hu | pi0 v0 l2 o0 r i dp2 lk vk Ea Hnlr Hfr Ed Hlk]; subst;
      [| exfalso; exact (Hnap 0 1 eq_refl) | exfalso; discriminate Ed].
    rename lr into l1.
    destruct (Hhold _ _ Hh Hq) as (bcl & Hhl & Hql).
    set (A2 := state_write hp o (VBorrow t (seat q (BShared l0 (ty_of v)) bcl))).
    assert (HA : seated q (BShared l0 (ty_of v)) o A2) by (exists t, bcl; split; [exact Hhl | split; [exact Hql | reflexivity]]).
    exists l0, A2; split.
    + exists fp0, (VShrLoan l0 v), o, t, bcl; split; [exact Hrl |].
      split; [apply no_bottoms_clean; apply nob_loan_any; [intros [(t' & E) | (t' & bc' & E & _)]; discriminate E | exact (proj1 (no_bottoms_clean _) Hnb)] |].
      split; [apply no_mut_loans_nob; exact (nob_shr_loan mut_loan mut_loan_leafy l0 v (proj1 (no_mut_loans_nob _) Hnml)) |].
      split; [apply ShrBorrowReuse | split; [exact Hhl | split; [exact Hql | reflexivity]]].
    + destruct (rea_seat _ _ _ _ _ _ _ _ _ _ Hrea HA) as (Y' & feas'' & HY & Hr2).
      pose proof HY as HY'; apply seated_map in HY' as [(t' & bc' & Hh' & Hq') EY].
      assert (Hfa : fea_applies (fea_of hp q) Y' (BShared l0 (ty_of v))).
      { rewrite EY; refine (fea_applies_at _ _ _ t' (seat q (BShared l0 (ty_of v)) bc') _ _ (content_upd_applies _ _ _ (fun _ => BShared l0 (ty_of v)) Hq')).
        exact (state_map_applies _ _ _ (seatf q (BShared l0 (ty_of v))) Hh'). }
      assert (Hr3 : replace_entries_at (fea_of hp q :: feas'') (repeat (BShared l0 (ty_of v)) (S n)) (repeat (BShared l1 (ty_of v)) (S n))
                      A2 (state_map hp (seatf q (BShared l1 (ty_of v))) o')).
      { apply (ReplaceEntriesAtCons feas'' _ _ (fea_of hp q) (BShared l0 (ty_of v)) (BShared l1 (ty_of v)) _ Y'); [exact Hr2 | exact Hfa |].
        apply (state_updates_entry_label _ _ _ l1 _ Hfa); rewrite fea_path_of, fea_vp_of, EY; symmetry; apply seatf_relabel. }
      assert (HB1 : seated q (BShared l1 (ty_of v)) o' (state_map hp (seatf q (BShared l1 (ty_of v))) o'))
        by (apply seated_map; split; [exists t', bc'; split; assumption | reflexivity]).
      change (ty_of (VShrLoan l1 (strip_outer_loans v))) with (ty_of (strip_outer_loans v)); rewrite ty_of_strip_outer_loans.
      rewrite (seated_det _ _ _ _ _ (ex_intro _ t (ex_intro _ bc (conj Hh (conj Hq eq_refl)))) (seated_push_abs _ _ Ab _ _ HB1)).
      apply rt_step, (LeReborrowSharedBorrow (S n) l0 l1 v A2 _ ); [| exact Hnb | exact Hnml | exact Hnbor | | exists (fea_of hp q :: feas''); exact Hr3].
      * intro Hc; destruct (hold_locs _ _ _ _ _ _ Hhl Hc Hql eq_refl) as [C | C]; [exact (Hl1 C) | simpl in C; congruence].
      * exists fp0; exact (state_map_disjoint_applies _ _ _ _ _ (not_top_disjoint fp0 Hnt0) Hfp0).
  - (* inside the copy: the right mints through [l1] *)
    inversion Hsb as [pi0 l2 v0 o0 | pi0 v0 l2 o0 o1 Hnap Hnlr Hfr Hu | pi0 v0 l2 o0 r i dp2 lk vk Ea Hnlr Hfr Ed Hlk]; subst;
      [exfalso; match goal with H : _ = strip_outer_loans _ |- _ => exact (strip_outer_loans_not_loan _ _ _ (eq_sym H)) | H : strip_outer_loans _ = _ |- _ => exact (strip_outer_loans_not_loan _ _ _ H) end
       | exfalso; exact (Hnap 0 1 eq_refl) |].
    cbn [fst snd] in Ea, Ed, Hlk; injection Ea as <- <-.
    destruct Hlk as [yk [Hyk Hdk]]; simpl in Hyk; injection Hyk as <-; inversion Hdk; subst.
    rename lk into l1.
    pose proof (Hfresh Hfr) as HlrA.
    assert (Hlr1 : lr <> l1) by (intros ->; exact (Hfr Hl1B)).
    assert (Hnbl : no_bottoms vl) by (apply no_bottoms_clean; exact (clean_sub _ _ _ Hdq (proj1 (no_bottoms_clean _) Hnb))).
    assert (Hnml' : no_mut_loans vl) by exact (no_mut_loans_sub _ _ _ Hdq Hnml).
    assert (Hnborl : no_borrows vl) by exact (no_borrows_dp _ _ _ Hdq Hnbor).
    assert (Hniv : no_ignored v) by exact (loan_noig _ _ _ _ Hig Hfp0).
    assert (Hnil : no_ignored vl) by (apply no_ignored_nob; exact (nob_sub _ _ _ _ Hdq (proj1 (no_ignored_nob _) Hniv))).
    assert (HhB : fp_applies hp (push_abs Ab o') (VBorrow t bc)) by exact (proj1 (fp_push_abs_nonabs _ _ _ _ _ hp_nonabs) Hh).
    destruct (Hhold _ _ HhB Hq) as (bcl & Hhl & Hql).
    set (Tl := ty_of vl).
    set (Cm := [VBorrow (ty_of v) (SingleBorrow VPEpsilon (BShared l0 (ty_of v))); VShrLoan lr (sym_of Tl)]).
    (* the left as if minted through [l0], answered by the rule with one more entry *)
    assert (HM : le_sharp (state_write hp (push_abs Cm o) (VBorrow t (seat q (BShared lr Tl) bcl)))
                          (state_write hp (push_abs [VBorrow (ty_of (strip_outer_loans v)) (SingleBorrow VPEpsilon (BShared l1 (ty_of (strip_outer_loans v))));
                                                     VShrLoan lr (sym_of (ty_of (strip_outer_loans vl)))] (push_abs Ab o'))
                             (VBorrow t (seat q (BShared lr (ty_of (strip_outer_loans vl))) bc)))).
    { rewrite !ty_of_strip_outer_loans; fold Tl.
      destruct (rea_push_abs Cm l0 l1 (ty_of v) feas n o o' Hrea) as (feas1 & Hr1).
      set (Cm1 := [VBorrow (ty_of v) (SingleBorrow VPEpsilon (BShared l1 (ty_of v))); VShrLoan lr (sym_of Tl)]).
      assert (Hfa : fea_applies (InAbs 0 0, ([], VPEpsilon)) (push_abs Cm o') (BShared l0 (ty_of v))).
      { exists (VBorrow (ty_of v) (SingleBorrow VPEpsilon (BShared l0 (ty_of v)))); split; [reflexivity |].
        exists (ty_of v), (SingleBorrow VPEpsilon (BShared l0 (ty_of v))); split; constructor. }
      assert (Hr2 : replace_entries_at ((InAbs 0 0, ([], VPEpsilon)) :: feas1) (repeat (BShared l0 (ty_of v)) (S n)) (repeat (BShared l1 (ty_of v)) (S n))
                      (push_abs Cm o) (push_abs Cm1 o')).
      { apply (ReplaceEntriesAtCons feas1 _ _ _ (BShared l0 (ty_of v)) (BShared l1 (ty_of v)) _ (push_abs Cm o')); [exact Hr1 | exact Hfa |].
        apply (state_updates_entry_label _ _ _ l1 _ Hfa); reflexivity. }
      assert (HhB2 : fp_applies hp (push_abs Ab (push_abs Cm1 o')) (VBorrow t bc)).
      { apply (proj2 (fp_push_abs_nonabs _ _ _ _ _ hp_nonabs)), (proj2 (fp_push_abs_nonabs _ _ _ _ _ hp_nonabs)).
        exact (proj1 (fp_push_abs_nonabs _ _ _ _ _ hp_nonabs) HhB). }
      assert (HB2 : seated q (BShared lr Tl) (push_abs Ab (push_abs Cm1 o')) (state_map hp (seatf q (BShared lr Tl)) (push_abs Ab (push_abs Cm1 o'))))
        by (apply seated_map; split; [exists t, bc; split; [exact HhB2 | exact Hq] | reflexivity]).
      eapply rt_trans.
      { refine (Hrep (S n) _ _ _ v (abs_shift_path fp0) lr Tl _ _ Hr2 (push_abs_shift_applies _ _ _ _ Hfp0) (not_top_shift _ Hnt0)
                  eq_refl eq_refl Hnb Hnml Hnbor _ Hlr1 _ HB2).
        - intro Hc; destruct (scl_push_abs _ _ _ Hc) as [C | (e & He & C)]; [exact (Hl1 C) |].
          destruct He as [<- | [<- | []]].
          + apply vcl_borrow in C as (q' & b' & He' & C); inversion He'; subst; simpl in C; congruence.
          + apply vcl_shr_loan in C as [C | C]; [exact (Hlr1 (eq_sym C)) | exact (sym_of_no_locs _ _ C)].
        - exists t, bcl; split; [exact (proj2 (fp_push_abs_nonabs _ _ _ _ _ hp_nonabs) Hhl) | split; [exact Hql | reflexivity]]. }
      exact (perm_abs_seated _ _ _ _ _ _ _ HB2 (ex_intro _ t (ex_intro _ bc (conj Hh (conj Hq eq_refl))))). }
    destruct (loan_dec vl) as [(k & u & ->) | Hvn].
    + (* the left reuses a loan inside [v] *)
      set (A2 := state_write hp o (VBorrow t (seat q (BShared k (ty_of u)) bcl))).
      exists k, A2; split.
      * exists (fst fp0, snd fp0 ++ PiUnloan :: dq), (VShrLoan k u), o, t, bcl; split; [exact Hrl |]; split; [exact Hnbl |]; split; [exact Hnml' |].
        split; [apply ShrBorrowReuse | split; [exact Hhl | split; [exact Hql | reflexivity]]].
      * eapply rt_trans; [| exact HM].
        assert (Hdu : dp_applies [PiUnloan] (VShrLoan k u) u) by (constructor; constructor).
        assert (Hlrk : lr <> k) by (intros ->; exact (HlrA (SCL _ _ _ _ Hvl (IsShrLoan _ _)))).
        set (X2 := state_write hp o (VBorrow t (seat q (BShared lr (ty_of u)) bcl))).
        eapply rt_trans.
        { refine (retarget_sym q k u lr o _ Hvl Hnt0 HlrA Hlrk _ _ _ (loan_noig _ _ _ _ Hig Hvl) (loan_sp _ _ _ _ Hsp Hvl) A2 X2 _ _).
          - apply no_bottoms_clean; exact (clean_sub _ _ _ Hdu (proj1 (no_bottoms_clean _) Hnbl)).
          - exact (no_mut_loans_sub _ _ _ Hdu Hnml').
          - exact (no_borrows_dp _ _ _ Hdu Hnborl).
          - exists t, bcl; split; [exact Hhl | split; [exact Hql | reflexivity]].
          - exists t, bcl; split; [exact Hhl | split; [exact Hql | reflexivity]]. }
        unfold Cm, Tl; cbn [ty_of]; rewrite write_hp_push_abs; fold X2.
        apply (edge_lift X2 _ k (ty_of u) l0 v); [| exists dq, u; exact Hdq].
        exists fp0; exact (state_map_disjoint_applies _ _ _ _ _ (not_top_disjoint fp0 Hnt0) Hfp0).
    + destruct fp0 as [va0 d0]; cbn [fst snd] in *.
      assert (HS1 : (forall r i, va0 <> InAbs r i) ->
                exists l' A', shr_seat q p o l' A' /\
                  le_sharp A' (state_write hp (push_abs [VBorrow (ty_of (strip_outer_loans v)) (SingleBorrow VPEpsilon (BShared l1 (ty_of (strip_outer_loans v))));
                                                         VShrLoan lr (sym_of (ty_of (strip_outer_loans vl)))] (push_abs Ab o'))
                                 (VBorrow t (seat q (BShared lr (ty_of (strip_outer_loans vl))) bc)))).
      { (* outside the abstractions the left wraps in place *)
        intro Hna0.
        assert (Hhl1 : fp_applies hp (state_write (va0, d0 ++ PiUnloan :: dq) o (VShrLoan lr vl)) (VBorrow t bcl))
          by exact (state_map_disjoint_applies _ _ _ _ _ (fp_disjoint_sym _ _ (not_top_disjoint (va0, d0 ++ PiUnloan :: dq) Hnt0)) Hhl).
        exists lr, (state_write hp (state_write (va0, d0 ++ PiUnloan :: dq) o (VShrLoan lr vl)) (VBorrow t (seat q (BShared lr Tl) bcl))); split.
        - exists (va0, d0 ++ PiUnloan :: dq), vl, (state_write (va0, d0 ++ PiUnloan :: dq) o (VShrLoan lr vl)), t, bcl.
          split; [exact Hrl |]; split; [exact Hnbl |]; split; [exact Hnml' |]; split.
          + apply ShrBorrowWrap; [exact Hna0 | exact Hvn | exact HlrA | apply state_updates_write; split; [exists vl; split; [exact Hvl | reflexivity] | reflexivity]].
          + split; [exact Hhl1 | split; [exact Hql | reflexivity]].
        - eapply rt_trans; [exact (wrap_vs_abs o va0 d0 dq l0 v vl lr t bcl q Hsp Hfp0 Hdq Hna0 Hnt0 Hnml' Hnborl Hnbl Hnil HlrA Hhl Hql) | exact HM]. }
      destruct va0 as [m x | j | r0 i0]; [apply HS1; intros ? ? E; discriminate E | apply HS1; intros ? ? E; discriminate E |].
      (* inside an abstraction the left mints through [l0], the element itself *)
      pose proof (abs_loan_root _ _ _ _ _ _ Hab Hfp0) as ->.
      exists lr, (state_write hp (push_abs Cm o) (VBorrow t (seat q (BShared lr Tl) bcl))); split; [| exact HM].
      exists (InAbs r0 i0, PiUnloan :: dq), vl, (push_abs Cm o), t, bcl; split; [exact Hrl |]; split; [exact Hnbl |]; split; [exact Hnml' |]; split.
      * exact (ShrBorrowAbs (InAbs r0 i0, PiUnloan :: dq) vl lr o r0 i0 dq l0 v eq_refl Hvn HlrA eq_refl Hfp0).
      * split; [exact (proj2 (fp_push_abs_nonabs _ _ _ _ _ hp_nonabs) Hhl) | split; [exact Hql | reflexivity]].
Qed.

Lemma shr_case_LePermAbs frame anons' abs1 abs2 :
  Permutation abs1 abs2 ->
  shr_case' {| frames := frame; anons := anons'; abs := abs1 |} {| frames := frame; anons := anons'; abs := abs2 |}.
Proof.
  intro Hp; apply abs_rule_case.
  - intros e He; apply in_concat in He as (a & Ha & Hea); apply in_concat; exists a; split; [exact (Permutation_in _ (Permutation_sym Hp) Ha) | exact Hea].
  - intros X Y Ef Ea [[Ex Ey] | (C & Ex & Ey)] _ _; rewrite (state_eta X), (state_eta Y), Ef, Ea, Ex, Ey;
      apply rt_step, LePermAbs; [exact Hp | apply perm_skip, Hp].
  - intro Hw; abs_inv Hw (LePermAbs frame anons' abs1 abs2 Hp).
Qed.

Lemma shr_case_LePermInAbs frame anons' a a' abs_tl :
  Permutation a a' ->
  shr_case' {| frames := frame; anons := anons'; abs := a :: abs_tl |} {| frames := frame; anons := anons'; abs := a' :: abs_tl |}.
Proof.
  intro Hp; apply abs_rule_case.
  - intros e He; apply in_concat in He as (b & [<- | Hb] & Heb); apply in_concat.
    + exists a; split; [left; reflexivity | exact (Permutation_in _ (Permutation_sym Hp) Heb)].
    + exists b; split; [right; exact Hb | exact Heb].
  - intros X Y Ef Ea [[Ex Ey] | (C & Ex & Ey)] _ _; rewrite (state_eta X), (state_eta Y), Ef, Ea, Ex, Ey.
    + apply rt_step, LePermInAbs, Hp.
    + eapply rt_trans; [apply rt_step, LePermAbs, perm_swap |].
      eapply rt_trans; [apply rt_step, LePermInAbs, Hp |].
      apply rt_step, LePermAbs, perm_swap.
  - intro Hw; abs_inv Hw (LePermInAbs frame anons' a a' abs_tl Hp).
Qed.

Lemma shr_case_LePermAnons frame anons1 anons2 abs' :
  Permutation anons1 anons2 ->
  shr_case' {| frames := frame; anons := anons1; abs := abs' |} {| frames := frame; anons := anons2; abs := abs' |}.
Proof.
  intro Hp.
  set (A := {| frames := frame; anons := anons1; abs := abs' |}); set (B := {| frames := frame; anons := anons2; abs := abs' |}).
  intro Hw.
  assert (Hle : le1 A B) by exact (LePermAnons _ _ _ _ Hp).
  pose proof Hw as (_ & Hiw & Haw & _ & _).
  revert Hw.
  set (AR := fun (va : val_addr) (q : full_path) =>
    (forall i, va <> Anon i) /\ q = (va, []) \/ exists i j, va = Anon i /\ q = (Anon j, []) /\ nth_error anons1 j = nth_error anons2 i /\ nth_error anons2 i <> None).
  apply (move_case A B AR).
  - intros va q x [[Hna ->] | (i & j & -> & -> & E & _)] Hg; exists x; split; try apply DPNil; cbn [fst].
    + destruct va as [n y | i | r i]; [exact Hg | exfalso; exact (Hna i eq_refl) | exact Hg].
    + simpl; rewrite E; exact Hg.
  - intros va x d l u Hg _; destruct va as [n y | i | r i].
    + exists (Inframes n y, []); left; split; [intros ? E; discriminate E | reflexivity].
    + simpl in Hg; destruct (In_nth_error _ _ (Permutation_in _ (Permutation_sym Hp) (nth_error_In _ _ Hg))) as [j Hj].
      exists (Anon j, []); right; exists i, j; split; [reflexivity | split; [reflexivity | split; [rewrite Hj, Hg; reflexivity | rewrite Hg; discriminate]]].
    + exists (InAbs r i, []); left; split; [intros ? E; discriminate E | reflexivity].
  - intros n y; left; split; [intros ? E; discriminate E | reflexivity].
  - intros va q [[_ ->] | (i & j & -> & -> & _)] Hna; [exact Hna | intros r k E; discriminate E].
  - intros va q [[_ ->] | (i & j & -> & -> & _)] Hnt; [exact Hnt | intros (y & E); discriminate E].
  - exact (le1_abs_locs_wf _ _ Hle Haw).
  - exact (le1_ignored_wf _ _ Hle Hiw).
  - intros W _; unfold state_write, state_map; simpl; destruct frame as [| f fr]; simpl; apply rt_step, LePermAnons, Hp.
  - intros va q dp l' u A1 B1 W [[Hna ->] | (i & j & -> & -> & E & Hne)] _ _ Hu _ HuA HuB _.
    + simpl in HuA; apply state_updates_write in HuA as [_ ->]; apply state_updates_write in HuB as [_ ->].
      destruct va as [n y | i | r i]; [| exfalso; exact (Hna i eq_refl) | ].
      * unfold state_write, state_map; simpl; destruct (nth_error frame n) as [f |] eqn:Ef; simpl;
          [destruct n as [| n]; simpl; destruct frame as [| f0 fr]; simpl in *; try discriminate | destruct frame];
          apply rt_step, LePermAnons, Hp.
      * unfold state_write, state_map; simpl; unfold get_abs; simpl; destruct (nth_error abs' r) as [a |] eqn:Ea; simpl;
          [destruct (nth_error a i) | ]; unfold state_set_fun; simpl; try (rewrite Ea); destruct frame; apply rt_step, LePermAnons, Hp.
    + simpl in HuA; apply state_updates_write in HuA as [_ ->]; apply state_updates_write in HuB as [_ ->].
      destruct (nth_error anons2 i) as [x |] eqn:Ex; [| exfalso; exact (Hne eq_refl)].
      unfold state_write, state_map; simpl; rewrite E, Ex; unfold state_set_fun; simpl; destruct frame; simpl;
        apply rt_step, LePermAnons, (perm_set_at _ _ _ _ x); assumption.
  - intros C W _; unfold state_write, state_map; simpl; destruct frame; simpl; apply rt_step, LePermAnons, Hp.
Qed.

Lemma contains_swap01 w fr an x y tl :
  state_contains w {| frames := fr; anons := an; abs := x :: y :: tl |} -> state_contains w {| frames := fr; anons := an; abs := y :: x :: tl |}.
Proof.
  intros [[va d] [b [Hb Hd]]]; destruct va as [n z | k | [| [| r]] k];
    [exists (Inframes n z, d) | exists (Anon k, d) | exists (InAbs 1 k, d) | exists (InAbs 0 k, d) | exists (InAbs (S (S r)) k, d)];
    exists b; split; assumption.
Qed.

Lemma shr_case_LeAbsDropCoveredBorrow frame anons' abs_tl a l t :
  abs_covers {| frames := frame; anons := anons'; abs := a :: abs_tl |} a l ->
  shr_case' {| frames := frame; anons := anons'; abs := (VBorrow t (SingleBorrow VPEpsilon (BShared l t)) :: a) :: abs_tl |}
           {| frames := frame; anons := anons'; abs := a :: abs_tl |}.
Proof.
  intros [l0 t0 v0 Hin Hc Hli]; apply abs_rule_case.
  - intros e He; apply in_concat in He as (b & [<- | Hb] & Heb); apply in_concat.
    + exists (VBorrow t (SingleBorrow VPEpsilon (BShared l t)) :: a); split; [left; reflexivity | right; exact Heb].
    + exists b; split; [right; exact Hb | exact Heb].
  - intros X Y Ef Ea [[Ex Ey] | (C & Ex & Ey)] _ HK; destruct (HK l0 v0 Hc) as (v' & Hv' & _ & Hi');
      rewrite (state_eta X), (state_eta Y), Ef, Ea, Ex, Ey; rewrite (state_eta Y), Ey in Hv'.
    + apply rt_step, LeAbsDropCoveredBorrow; exact (CoversUnder _ _ _ l0 t0 v' Hin Hv' (Hi' _ Hli)).
    + eapply rt_trans; [apply rt_step, LePermAbs, perm_swap |].
      eapply rt_trans; [apply rt_step, LeAbsDropCoveredBorrow; exact (CoversUnder _ _ _ l0 t0 v' Hin (contains_swap01 _ _ _ _ _ _ Hv') (Hi' _ Hli)) |].
      apply rt_step, LePermAbs, perm_swap.
  - intro Hw; abs_inv Hw (LeAbsDropCoveredBorrow frame anons' abs_tl a l t (CoversUnder _ _ _ l0 t0 v0 Hin Hc Hli)).
Qed.

Lemma shr_case_LeEmptyAbs frame anons' abs' :
  shr_case' {| frames := frame; anons := anons'; abs := abs' |} {| frames := frame; anons := anons'; abs := [] :: abs' |}.
Proof.
  apply abs_rule_case.
  - intros e He; apply in_concat in He as (b & [<- | Hb] & Heb); [destruct Heb | apply in_concat; exists b; split; assumption].
  - intros X Y Ef Ea [[Ex Ey] | (C & Ex & Ey)] _ _; rewrite (state_eta X), (state_eta Y), Ef, Ea, Ex, Ey.
    + apply rt_step, LeEmptyAbs.
    + eapply rt_trans; [apply rt_step, LeEmptyAbs |]; apply rt_step, LePermAbs, perm_swap.
  - intro Hw; abs_inv Hw (LeEmptyAbs frame anons' abs').
Qed.

Lemma shr_case_LeAnonValue t o : shr_case' o (push_anon (bot_of t) o).
Proof.
  apply anon_push_case.
  - intros d l u Hd; apply (bot_of_no_locs l t); exact (VCL _ _ _ _ Hd (IsShrLoan _ _)).
  - intros Y _; apply rt_step, LeAnonValue.
  - intro Hw; abs_inv Hw (LeAnonValue t o).
Qed.

Lemma shr_case_LeAnonDead t bc o : all_dead bc = true -> shr_case' o (push_anon (VBorrow t bc) o).
Proof.
  intro E; apply anon_push_case.
  - intros d l u Hd; exact (dead_ref_no_shr_loans _ _ E (ex_intro _ d (ex_intro _ l (ex_intro _ u Hd)))).
  - intros Y _; apply rt_step, LeAnonDead, E.
  - intro Hw; abs_inv Hw (LeAnonDead t bc o E).
Qed.

Lemma shr_case_LeFreshSharedBorrow o l v :
  state_contains (VShrLoan l v) o ->
  shr_case' o (push_anon (VBorrow (ty_of v) (SingleBorrow VPEpsilon (BShared l (ty_of v)))) o).
Proof.
  intro Hc; apply anon_push_case.
  - intros d l' u Hd; inversion Hd; subst; match goal with H : vp_applies _ _ _ |- _ => inversion H end.
  - intros Y HY; destruct (HY l v Hc) as (v' & Hv' & Ety & _).
    pose proof (LeFreshSharedBorrow Y l v' Hv') as H; rewrite Ety in H; exact (rt_step _ _ _ _ H).
  - intro Hw; abs_inv Hw (LeFreshSharedBorrow o l v Hc).
Qed.

Lemma shr_case_LeRename l0 l1 o :
  state_contains_shr_loan l0 o \/ (state_contains_mut_loan l0 o /\ state_contains_mut_bor l0 o) ->
  ~ state_contains_loc l1 o -> shr_case' o (relabel_state l0 l1 o).
Proof.
  intros Hpre Hf1 Hw q p lw B' Hs Hfresh.
  destruct Hs as (pi & v & om & t & bc & Hr & Hnb & Hnm & Hsb & Hh & Hq & ->).
  pose proof Hr as (bg & _ & _ & Hv).
  assert (HA : relabel_state l0 l1 (relabel_state l0 l1 o) = o) by apply relabel_state_invol.
  set (W := VBorrow t (seat q (BShared lw (ty_of v)) bc)).
  assert (Hl0 : state_contains_loc l0 o)
    by (destruct Hpre as [[? ? fp x Hf Hx] | [[? ? fp t' Hf] _]];
        [inversion Hx; subst; exact (SCL _ _ _ _ Hf (IsShrLoan _ _)) | exact (SCL _ _ _ _ Hf (IsMutLoan _ _))]).
  assert (Ern : ren l0 l1 l1 = l0) by (unfold ren; destruct (Nat.eqb_spec l1 l0); [congruence | rewrite Nat.eqb_refl; reflexivity]).
  assert (Hs' : shr_seat q p o (ren l0 l1 lw) (relabel_state l0 l1 (state_write hp om W))).
  { exists pi, (relabel_val l0 l1 v), (relabel_state l0 l1 om), t, (relabel_content l0 l1 bc).
    split; [destruct Hr as (bg' & Hg & Hpa & Hv'); exists (relabel_val l0 l1 bg'); split; [rewrite <- HA, state_get_va_relabel, Hg; reflexivity |];
            split; [rewrite <- HA; exact (place_address_aux_relabel _ _ _ _ _ _ _ _ Hpa) | rewrite <- HA; exact (fp_applies_relabel _ _ _ _ _ Hv')] |].
    split; [exact (relabel_no_bottoms _ _ _ Hnb) |]; split; [exact (relabel_no_mut_loans _ _ _ Hnm) |].
    split; [rewrite <- HA; exact (shr_borrow_at_relabel _ _ _ _ _ _ _ Hsb) |].
    split; [exact (fp_applies_relabel _ _ _ _ _ Hh) |]; split; [exact (vp_relabel _ _ _ _ _ Hq) |].
    unfold W; rewrite state_write_relabel, relabel_borrow, relabel_val_ty; unfold seat; rewrite relabel_content_upd; reflexivity. }
  exists (ren l0 l1 lw), (relabel_state l0 l1 (state_write hp om W)); split; [exact Hs' |].
  apply rt_step; rewrite <- (relabel_state_invol l0 l1 (state_write hp om W)) at 2.
  apply LeRename.
  - destruct Hpre as [Hsl | [Hml Hmb]]; [left | right; split]; apply (seat_keeps_labels _ _ _ _ _ l0 Hs'); assumption.
  - rewrite scl_relabel, Ern; intro Hc.
    assert (Hl0B : ~ state_contains_loc l0 (relabel_state l0 l1 o))
      by (rewrite scl_relabel; replace (ren l0 l1 l0) with l1 by (unfold ren; rewrite Nat.eqb_refl; reflexivity); exact Hf1).
    destruct (hold_locs _ _ _ _ _ _ Hh Hc Hq eq_refl) as [C | C]; simpl in C.
    + destruct (borrow_locs _ _ _ _ _ _ Hsb Hv C) as [C' | E]; [exact (Hl0B C') |].
      destruct (shr_borrow_label _ _ _ _ _ Hsb) as [Hn | [x Ex]]; [apply (Hfresh Hn); rewrite <- E; exact Hl0 |].
      apply Hl0B; rewrite Ex in Hv; pose proof (SCL _ _ _ _ Hv (IsShrLoan _ _)) as Hc'; rewrite <- E in Hc'; exact Hc'.
    + destruct (shr_borrow_label _ _ _ _ _ Hsb) as [Hn | [x Ex]]; [apply (Hfresh Hn); rewrite <- C; exact Hl0 |].
      apply Hl0B; rewrite Ex in Hv; pose proof (SCL _ _ _ _ Hv (IsShrLoan _ _)) as Hc'; rewrite <- C in Hc'; exact Hc'.
Qed.

Lemma le1_shr_case A B : le1 A B -> shr_case A B.
Proof.
  intro H; apply (shr_case_of _ _ (fun Hw => le1_top_noshr _ _ H (proj2 (proj2 (proj2 (proj2 Hw)))))).
  destruct H as [frame v anons' abs' a Hta | fp v ov os Hfp Hup Hnl Hnb Hni Hnp | fp ov ob v Hfp Hup Hol Hin Hnp | [va [d q]] l v o o' Hna Hnbv Hbe Hue
                | frame anons' abs_tl a0 a1 a Hm | l0 l1 fea v ob0 ob1 Hf Hb Hup | o o' fp l v Hin Hgb Hnc
                | k l0 l1 v o o' Hf Hnb Hnm Hnbr Hc Hrep | frame anons' abs1 abs2 Hp | frame anons' a a' abs_tl Hp
                | frame anons1 anons2 abs' Hp | frame anons' abs_tl a l t Hcov | frame anons' abs'
                | t o | t bc o Had | o l v Hc | l0 l1 o Hpre Hf].
  - exact (shr_case_LeToAbs _ _ _ _ _ Hta).
  - exact (shr_case_LeToSymbolic _ _ _ _ Hfp Hup Hnl Hnb Hni Hnp).
  - exact (shr_case_LeMoveValue _ _ _ _ Hfp Hup Hol Hin Hnp).
  - exact (shr_case_LeMoveEntry _ _ _ _ _ _ _ Hna Hnbv Hbe Hue).
  - exact (shr_case_LeMergeAbs _ _ _ _ _ _ Hm).
  - exact (shr_case_LeReborrowMutBorrow _ _ _ _ _ _ Hf Hb Hup).
  - exact (shr_case_LeEndSharedLoan _ _ _ _ _ Hin Hgb Hnc).
  - exact (shr_case_LeReborrowSharedBorrow _ _ _ _ _ _ Hf Hnb Hnm Hnbr Hc Hrep).
  - exact (shr_case_LePermAbs _ _ _ _ Hp).
  - exact (shr_case_LePermInAbs _ _ _ _ _ Hp).
  - exact (shr_case_LePermAnons _ _ _ _ Hp).
  - exact (shr_case_LeAbsDropCoveredBorrow _ _ _ _ _ _ Hcov).
  - exact (shr_case_LeEmptyAbs _ _ _).
  - exact (shr_case_LeAnonValue _ _).
  - exact (shr_case_LeAnonDead _ _ _ Had).
  - exact (shr_case_LeFreshSharedBorrow _ _ _ Hc).
  - exact (shr_case_LeRename _ _ _ Hpre Hf).
Qed.

Theorem le_sharp_shr_case A B : le_sharp A B -> shr_case A B.
Proof.
  induction 1 as [A B H | A | A M B HAM IH1 HMB IH2]; [exact (le1_shr_case _ _ H) | |].
  - intros _ q p l B' Hs; exists l, B'; split; [exact Hs | apply rt_refl].
  - intros Hw q p l B' Hs.
    destruct (IH2 (le_sharp_swf _ _ HAM Hw) _ _ _ _ Hs) as (lm & M' & Hm & HleM).
    destruct (IH1 Hw _ _ _ _ Hm) as (la & A' & Ha & HleA).
    exists la, A'; split; [exact Ha | exact (rt_trans _ _ _ _ _ HleA HleM)].
Qed.

(** * The pushed frame

    A frame pushed on top shifts the frame addresses by one; a read that
    starts below it never reaches it when it holds no shared loan. *)

Definition fshift (va : val_addr) : val_addr := match va with Inframes n x => Inframes (S n) x | _ => va end.

Definition no_shr_frame (F : frame) : Prop := forall y, ~ has_shr_loan (frame_get y F).

Lemma fshift_get F o va : state_get_va (fshift va) (push_frame F o) = state_get_va va o.
Proof. destruct va; reflexivity. Qed.

Lemma fp_applies_fshift F o va d v : fp_applies (fshift va, d) (push_frame F o) v <-> fp_applies (va, d) o v.
Proof. unfold fp_applies; simpl; rewrite fshift_get; reflexivity. Qed.

Lemma fshift_onto va : ~ top_frame va -> exists va', va = fshift va'.
Proof.
  destruct va as [[| n] x | i | r i]; intro H;
    [exfalso; exact (H (ex_intro _ x eq_refl)) | exists (Inframes n x) | exists (Anon i) | exists (InAbs r i)]; reflexivity.
Qed.

Lemma fshift_inj a b : fshift a = fshift b -> a = b.
Proof. destruct a, b; simpl; intro E; inversion E; reflexivity. Qed.

Lemma write_fshift F o va d w : state_write (fshift va, d) (push_frame F o) w = push_frame F (state_write (va, d) o w).
Proof.
  unfold state_write, state_map; simpl; rewrite fshift_get; destruct (state_get_va va o); [| reflexivity].
  destruct o as [fr an ab]; destruct va as [n y | i | r i]; simpl; [destruct (nth_error fr n) | | destruct (nth_error ab r)]; reflexivity.
Qed.

Lemma push_abs_frame C F o : push_abs C (push_frame F o) = push_frame F (push_abs C o).
Proof. reflexivity. Qed.

Lemma top_no_loan F o va d l u : no_shr_frame F -> top_frame va -> ~ fp_applies (va, d) (push_frame F o) (VShrLoan l u).
Proof.
  intros Hn (y & ->) [b [Hb Hd]]; simpl in Hb; injection Hb as <-.
  apply (Hn y); exists d, l, u; exact Hd.
Qed.

Lemma read_read1 F o p va d v : read_at o p MImm (va, d) v -> read1 (push_frame F o) p (fshift va, d) v.
Proof.
  intros [[bigv [Hg Hpa]] Hv]; exists bigv; split; [destruct o as [[| f fr] an ab]; simpl in *; [discriminate | exact Hg] |].
  split; [exact (pa_map o _ fshift (fun va0 d0 u0 H => proj2 (fp_applies_fshift F o va0 d0 u0) H) _ _ _ _ _ Hpa) | apply fp_applies_fshift; exact Hv].
Qed.

Lemma read1_read F o p pi v :
  no_shr_frame F -> read1 (push_frame F o) p pi v -> exists va d, pi = (fshift va, d) /\ read_at o p MImm (va, d) v.
Proof.
  intros Hn (bigv & Hg & Hpa & Hv).
  assert (Hne : ~ top_frame (fst (Inframes 1 (snd p), @nil dp_segment))) by (intros (y & E); discriminate E).
  destruct (pa_unmap o _ fshift (fun va => ~ top_frame va) fshift_inj fshift_onto (fun va d0 l u H Ht => top_no_loan F o va d0 l u Hn Ht H)
              (fun va d0 u H => proj1 (fp_applies_fshift F o va d0 u) H) _ _ _ _ _ Hpa Hne) as [Hne' Hpa']; destruct pi as [vb d].
  cbn [fst] in Hne'; destruct (fshift_onto _ Hne') as [va ->].
  exists va, d; split; [reflexivity |]; split.
  - exists bigv; split; [destruct o as [[| f fr] an ab]; simpl in *; [discriminate | exact Hg] |].
    exact (Hpa' (Inframes 0 (snd p)) va eq_refl eq_refl).
  - exact (proj1 (fp_applies_fshift _ _ _ _ _) Hv).
Qed.

Lemma scl_push_frame F o l :
  state_contains_loc l (push_frame F o) <-> state_contains_loc l o \/ exists y, val_contains_loc l (frame_get y F).
Proof.
  split.
  - intro Hc; inversion Hc as [? [va d] v ? [b [Hg Hd]] Hb]; subst; cbn [fst snd] in Hg, Hd.
    destruct va as [[| n] y | i | r i].
    + simpl in Hg; injection Hg as <-; right; exists y; exact (VCL _ _ _ _ Hd Hb).
    + left; refine (SCL _ (Inframes n y, d) _ _ _ Hb); exists b; split; [exact Hg | exact Hd].
    + left; refine (SCL _ (Anon i, d) _ _ _ Hb); exists b; split; [exact Hg | exact Hd].
    + left; refine (SCL _ (InAbs r i, d) _ _ _ Hb); exists b; split; [exact Hg | exact Hd].
  - intros [Hc | (y & Hc)].
    + inversion Hc as [? [va d] v ? Hv Hb]; subst.
      exact (SCL _ (fshift va, d) _ _ (proj2 (fp_applies_fshift _ _ _ _ _) Hv) Hb).
    + inversion Hc as [? dp ? sv Hd Hb]; subst.
      refine (SCL _ (Inframes 0 y, dp) _ _ _ Hb); exists (frame_get y F); split; [reflexivity | exact Hd].
Qed.

Definition label_free (F : frame) (l : loc) : Prop := forall y, ~ val_contains_loc l (frame_get y F).

Lemma fshift_not_abs va : (forall r i, fshift va <> InAbs r i) <-> (forall r i, va <> InAbs r i).
Proof. destruct va; simpl; split; intros H r i E; try discriminate E; exact (H r i E). Qed.

Lemma shr_borrow_push F o va d v l o' :
  (~ state_contains_loc l o -> label_free F l) -> shr_borrow_at (va, d) v o l o' ->
  shr_borrow_at (fshift va, d) v (push_frame F o) l (push_frame F o').
Proof.
  intros HF H; inversion H as [pi l0 v0 o0 | pi v0 l0 o0 o1 Hna Hnl Hfr Hu | pi v0 l0 o0 r i dp2 lk vk Ea Hnl Hfr Ed Hlk]; subst.
  - apply ShrBorrowReuse.
  - apply state_updates_write in Hu as [[u [Hu Ht]] ->]; rewrite <- write_fshift.
    refine (ShrBorrowWrap _ _ _ _ _ _ _ _ _).
    + exact (proj2 (fshift_not_abs va) Hna).
    + exact Hnl.
    + intro C; apply scl_push_frame in C as [C | (y & C)]; [exact (Hfr C) | exact (HF Hfr y C)].
    + apply state_updates_write; split; [exists u; split; [exact (proj2 (fp_applies_fshift _ _ _ _ _) Hu) | exact Ht] | reflexivity].
  - simpl in Ea; subst va; simpl; rewrite <- push_abs_frame.
    refine (ShrBorrowAbs (InAbs r i, d) v l (push_frame F o) r i dp2 lk vk eq_refl Hnl _ Ed _).
    + intro C; apply scl_push_frame in C as [C | (y & C)]; [exact (Hfr C) | exact (HF Hfr y C)].
    + exact (proj2 (fp_applies_fshift F o (InAbs r i) [] _) Hlk).
Qed.

Lemma shr_borrow_pop F o va d v l om :
  shr_borrow_at (fshift va, d) v (push_frame F o) l om ->
  exists o', om = push_frame F o' /\ shr_borrow_at (va, d) v o l o'.
Proof.
  intro H; inversion H as [pi l0 v0 o0 | pi v0 l0 o0 o1 Hna Hnl Hfr Hu | pi v0 l0 o0 r i dp2 lk vk Ea Hnl Hfr Ed Hlk]; subst.
  - exists o; split; [reflexivity | apply ShrBorrowReuse].
  - apply state_updates_write in Hu as [[u [Hu Ht]] ->]; rewrite write_fshift.
    eexists; split; [reflexivity |].
    refine (ShrBorrowWrap _ _ _ _ _ _ _ _ _).
    + exact (proj1 (fshift_not_abs va) Hna).
    + exact Hnl.
    + intro C; apply Hfr, scl_push_frame; left; exact C.
    + apply state_updates_write; split; [exists u; split; [exact (proj1 (fp_applies_fshift _ _ _ _ _) Hu) | exact Ht] | reflexivity].
  - destruct va as [n y | j | r' i']; simpl in Ea; try discriminate; injection Ea as -> ->.
    simpl in Hlk; rewrite push_abs_frame; eexists; split; [reflexivity |].
    refine (ShrBorrowAbs (InAbs r i, d) v l o r i dp2 lk vk eq_refl Hnl _ Ed _).
    + intro C; apply Hfr, scl_push_frame; left; exact C.
    + exact (proj1 (fp_applies_fshift F o (InAbs r i) [] _) Hlk).
Qed.


(** * The pushed hold keeps the invariants *)

Lemma sall_push_frame (P : val -> Prop) f o :
  sall P o -> P (locv f) -> P (inv f) -> P (retv f) -> sall P (push_frame f o).
Proof.
  intros H Hl Hi Hr y Hy; unfold state_vals in Hy; simpl in Hy.
  destruct Hy as [<- | [<- | [<- | Hy]]]; [exact Hl | exact Hi | exact Hr | exact (H y Hy)].
Qed.

Lemma swf_push_hold v o :
  loans_wf o -> ignored_wf o -> abs_locs_wf o -> sym_pair_free o ->
  lw v -> nob ig v -> nob sym_pair v -> ~ has_shr_loan v -> swf (push_frame (hold v) o).
Proof.
  intros H1 H2 H3 H4 Hl Hi Hs Hn.
  assert (Hb : forall B, ~ B (VBot TUnit) -> nob B (bot_of TUnit)) by (intros B Hn'; exact (nob_leaf B (VBot TUnit) I Hn')).
  split; [apply (proj2 (loans_wf_sall _)), sall_push_frame; [exact (proj1 (loans_wf_sall _) H1) | apply lw_bot | exact Hl | apply lw_bot] |].
  split; [| split; [exact H3 | split]].
  - apply (proj2 (ignored_wf_spos _)); destruct (proj1 (ignored_wf_spos _) H2) as [Hf Ha]; split; [| exact Ha].
    intros y Hy; unfold frame_vals in Hy; simpl in Hy.
    destruct Hy as [<- | [<- | [<- | Hy]]]; [| exact Hi | |]; try exact (Hb ig (fun '(ex_intro _ t E) => match E with end)).
    exact (Hf y Hy).
  - apply (proj2 (sym_pair_free_snob _)), sall_push_frame; [exact (proj1 (sym_pair_free_snob _) H4) | | exact Hs |];
      exact (Hb sym_pair (fun '(ex_intro _ ta (ex_intro _ tb E)) => match E with end)).
  - intros x dp l u [b [Hg Hd]]; simpl in Hg; injection Hg as <-.
    destruct x; simpl in Hd; first [inversion Hd; fail | apply Hn; exists dp, l, u; exact Hd].
Qed.
