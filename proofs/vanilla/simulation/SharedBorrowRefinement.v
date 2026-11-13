(*! A shared borrow on the right of [le_sharp] is answered by one on the
    left.  The statement is over states with a frame pushed on top, so a
    borrow reads from frame 1 ([read1]) and its result is written in the
    [RetVar] slot of frame 0 ([shr_seat]); the induction runs over the
    refinement of the pushed states, one lemma per refinement rule, as the
    views' [le_sharp_shr_case] (proofs/views/simulation/SharedBorrowRefinement.v). *)

From Stdlib Require Import List Relations.Relation_Operators Permutation Lia PeanoNat.
Require Import Mechanization.syntax.vanilla.Syntax Mechanization.semantics.common.operations.CommonOperations Mechanization.semantics.vanilla.common.operations.VanillaOperations.
Require Import Mechanization.semantics.vanilla.common.operations.VanillaOperations.
Require Import Mechanization.semantics.vanilla.symbolic.data.Values.
Require Import Mechanization.semantics.vanilla.combined.data.State Mechanization.semantics.vanilla.combined.PlusSemantics.
Require Import Mechanization.semantics.vanilla.combined.PlusSemantics.
Require Import Mechanization.semantics.common.data.Base Mechanization.proofs.common.lib Mechanization.proofs.common.operations.CommonOperations.
Require Import Mechanization.proofs.vanilla.common.operations.VanillaOperations.
Require Import Mechanization.proofs.vanilla.symbolic.operations.ValueOperations.
Require Import Mechanization.proofs.vanilla.combined.PlusSemantics.
Require Import Mechanization.proofs.vanilla.combined.Relabel.
Require Import Mechanization.proofs.vanilla.combined.FreshLabel.
Require Import Mechanization.proofs.vanilla.spec.StateWF.
Require Import Mechanization.proofs.vanilla.invariants.VanillaWF.
Require Import Mechanization.proofs.vanilla.invariants.StateLabels.
Require Import Mechanization.proofs.vanilla.simulation.MatchRefinement.
Require Import Mechanization.proofs.vanilla.simulation.SymExpansion.
Require Import Mechanization.proofs.vanilla.simulation.Mint.
Require Import Mechanization.proofs.vanilla.simulation.reorg.ReorgFrozenLoan.
Require Mechanization.proofs.vanilla.symbolic.SymbolicSemantics.
Module sym_theory := Mechanization.proofs.vanilla.symbolic.SymbolicSemantics.
Import ListNotations.

Notation hp := (Inframes 0 RetVar, @nil dp_segment).

(** * Locations of values and writes *)

Lemma vcl_shr_bor x l t : val_contains_loc x (VShrBor l t) -> x = l.
Proof. intro H; inversion H as [? dq ? sv Hd Hb]; subst; inversion Hd; subst; inversion Hb; reflexivity. Qed.

Lemma vcl_val_set d r w x : val_contains_loc x (val_set d r w) -> val_contains_loc x r \/ val_contains_loc x w.
Proof.
  unfold val_set; revert r; induction d as [| seg d IH]; intros r H; simpl in H; [right; exact H |].
  destruct seg as [| [| [| n]] |], r; try (left; exact H).
  all: inversion H as [? dq ? sv Hd Hb]; subst; inversion Hd; subst.
  all: try (inversion Hb; fail).
  all: match goal with
       | Hd' : dp_applies ?q (val_map _ _ ?a) ?sv, Hb : is_borrow_loan _ ?sv |- _ =>
           destruct (IH a (VCL _ _ _ _ Hd' Hb)) as [C | C]; [left | right; exact C];
           inversion C as [? dq' ? sv' Hd'' Hb']; subst; eapply VCL; [| exact Hb'];
           first [apply DPPair0; exact Hd'' | apply DPPair1; exact Hd'' | apply DPLeft; exact Hd''
                 | apply DPRight; exact Hd'' | apply DPUnloan; exact Hd'' | apply DPUnbor; exact Hd'']
       | Hd' : dp_applies ?q _ ?sv, Hb : is_borrow_loan _ ?sv |- _ =>
           left; eapply VCL; [| exact Hb]; first [apply DPPair0; exact Hd' | apply DPPair1; exact Hd']
       | Hb : is_borrow_loan _ _ |- _ => inversion Hb; subst; left; eapply VCL; [apply DPNil | constructor]
       end.
Qed.

Lemma write_locs fp o w x : state_contains_loc x (state_write fp o w) -> state_contains_loc x o \/ val_contains_loc x w.
Proof.
  destruct fp as [va d]; intro Hc; unfold state_write, state_map in Hc; cbn [fst snd] in Hc.
  destruct (state_get_va va o) as [r |] eqn:Hg; [| left; exact Hc].
  inversion Hc as [? [va' d'] u ? [b [Hb Hd]] Hbl]; subst; cbn [fst snd] in Hb, Hd.
  destruct (val_addr_eq_dec va' va) as [-> | Hne].
  - rewrite state_set_fun_get in Hb by (rewrite Hg; discriminate); injection Hb as <-.
    destruct (vcl_val_set _ _ _ _ (VCL _ _ _ _ Hd Hbl)) as [C | C]; [left | right; exact C].
    exact (fp_applies_locs x (va, []) o r (ex_intro _ r (conj Hg (DPNil _))) C).
  - rewrite state_set_fun_get_other in Hb by (try (rewrite Hg; discriminate); exact Hne).
    left; exact (SCL _ (va', d') _ _ (ex_intro _ b (conj Hb Hd)) Hbl).
Qed.

(** * The top frame holds only bottoms

    So a read that starts at frame 1 never enters frame 0, and no
    refinement step changes frame 0. *)

Definition top_bots (o : state) : Prop := forall x v, state_get_va (Inframes 0 x) o = Some v -> exists t, v = VBot t.

Lemma top_bot_at o x dp u : top_bots o -> fp_applies (Inframes 0 x, dp) o u -> dp = [] /\ exists t, u = VBot t.
Proof. intros H [b [Hb Hd]]; cbn [fst snd] in Hb, Hd; destruct (H x b Hb) as [t ->]; inversion Hd; subst; split; [reflexivity | exists t; reflexivity]. Qed.

Lemma top_noshr o x dp l u : top_bots o -> ~ fp_applies (Inframes 0 x, dp) o (VShrLoan l u).
Proof. intros H Hf; destruct (top_bot_at _ _ _ _ H Hf) as [_ [t E]]; discriminate E. Qed.

Lemma top_bots_frames o o' : frames o' = frames o -> top_bots o -> top_bots o'.
Proof. intros E H x v Hg; apply (H x); unfold state_get_va in *; rewrite <- E; exact Hg. Qed.

Lemma top_bots_write o fp u w :
  top_bots o -> fp_applies fp o u -> (forall x, fst fp = Inframes 0 x -> exists t, w = VBot t) -> top_bots (state_write fp o w).
Proof.
  intros H Hu Hw x v Hg; destruct fp as [va d].
  destruct (val_addr_eq_dec (Inframes 0 x) va) as [<- | Hne].
  - destruct (top_bot_at _ _ _ _ H Hu) as [-> _]; destruct (Hw x eq_refl) as [t ->]; destruct Hu as [r [Hr _]].
    unfold state_write in Hg; rewrite (state_map_get_same _ _ _ _ _ Hr) in Hg; injection Hg as <-; exists t; reflexivity.
  - unfold state_write in Hg; rewrite (state_map_get_other (va, d) _ o _ Hne) in Hg; exact (H x v Hg).
Qed.

Lemma top_bots_nonbot o fp u w : top_bots o -> fp_applies fp o u -> (forall t, u <> VBot t) -> top_bots (state_write fp o w).
Proof.
  intros H Hu Hn; apply (top_bots_write _ _ _ _ H Hu); intros x E; exfalso; destruct fp as [va d]; simpl in E; subst va.
  destruct (top_bot_at _ _ _ _ H Hu) as [_ [t ->]]; exact (Hn t eq_refl).
Qed.

Lemma top_bots_replace fps olds news o o' :
  replace_values_at fps olds news o o' -> Forall (fun u => forall t, u <> VBot t) olds -> top_bots o -> top_bots o'.
Proof.
  induction 1 as [o | fps vals vals' fp val val' o o' o'' Hr IH Hfa Hup]; intros HF H; [exact H |].
  inversion HF as [| ? ? Hv HF']; subst; apply state_updates_write in Hup as [_ ->].
  exact (top_bots_nonbot _ _ _ _ (IH HF' H) Hfa Hv).
Qed.

Lemma le1_top_bots o o' : le1 o o' -> top_bots o -> top_bots o'.
Proof.
  intros Hle H; destruct Hle as [frame v anons' abs' a Hta | fp v ov os Hfp Hup Hnl Hnb Hni Hnp | fp ov ob v o' Hfp Hup Hol Hin Hnp Eo'
                  | frame anons' abs' | frame anons' abs_tl a0 a1 a Hm | l0 l1 fp v ob0 ob1 Hf Hb Hup | o l v o' Hc Eo'
                  | o o' fp l v Hin Hgb Hnc | k l0 l1 v o o' Hf Hnb Hnm Hnbr Hc [fps Hrep] | frame anons' abs1 abs2 Hp
                  | frame anons' a a' abs_tl Hp | frame anons1 anons2 abs' Hp | t o | frame anons' abs_tl a l t Hcov
                  | l0 l1 o Hpre Hf]; try subst; try (apply (top_bots_frames _ _ eq_refl H); fail).
  - apply state_updates_write in Hup as [_ ->]; apply (top_bots_nonbot _ _ _ _ H Hfp).
    intros t ->; apply Hnb; exists [], t; constructor.
  - apply (top_bots_frames _ ob eq_refl); apply state_updates_write in Hup as [_ ->].
    apply (top_bots_write _ _ _ _ H Hfp); intros x _; exists (ty_of v); reflexivity.
  - apply (top_bots_frames _ ob1 eq_refl); apply state_updates_write in Hup as [_ ->].
    apply (top_bots_nonbot _ _ _ _ H Hb); intros t E; discriminate E.
  - inversion Hgb as [fp' w1 o0 w0 o0' Hni Hfp Hu | w0 e FR an abs_hd a_hd a_tl abs_tl Hnl]; subst; [| exact (top_bots_frames _ _ eq_refl H)].
    apply state_updates_write in Hu as [_ ->]; apply (top_bots_nonbot _ _ _ _ H Hfp); intros t E; discriminate E.
  - apply (top_bots_frames _ o' eq_refl); refine (top_bots_replace _ _ _ _ _ Hrep _ H).
    apply Forall_forall; intros x Hx; apply repeat_spec in Hx; subst x; intros t E; discriminate E.
  - intros x v Hg; unfold relabel_state in Hg; rewrite state_get_va_map in Hg.
    destruct (state_get_va (Inframes 0 x) o) as [w |] eqn:Hw; [| discriminate]; injection Hg as <-.
    destruct (H x w Hw) as [t ->]; exists t; reflexivity.
Qed.

(** The invariants the shared case reads. *)
Definition swf (o : state) : Prop := loans_wf o /\ ignored_wf o /\ abs_locs_wf o /\ sym_pair_free o /\ top_bots o.

Lemma le1_swf o o' : le1 o o' -> swf o -> swf o'.
Proof.
  intros H (H0 & H1 & H2 & H3 & H4); split; [exact (le1_loans_wf _ _ H H0) |]; split; [exact (le1_ignored_wf _ _ H H1) |].
  split; [exact (le1_abs_locs_wf _ _ H H2) |]; split; [exact (le1_sym_pair_free _ _ H H3) | exact (le1_top_bots _ _ H H4)].
Qed.

Lemma le_sharp_swf o o' : le_sharp o o' -> swf o -> swf o'.
Proof. induction 1 as [o o' H | o | o1 o2 o3 _ IH1 _ IH2]; [exact (le1_swf _ _ H) | exact (fun H => H) | intro H; exact (IH2 (IH1 H))]. Qed.

(** * Borrowing from frame 1 into frame 0 *)

Definition read1 (o : state) (p : place) (pi : full_path) (v : val) : Prop :=
  exists bigv, state_get_va (Inframes 1 (snd p)) o = Some bigv /\
    place_address_aux o (Inframes 1 (snd p), []) bigv (fst p) MImm pi /\ fp_applies pi o v.

Definition shr_seat (p : place) (o : state) (l : loc) (o' : state) : Prop :=
  exists pi v om,
    read1 o p pi v /\ no_bottoms v /\ no_mut_loans v /\ shr_borrow_at pi v o l om /\
    o' = state_write hp om (VShrBor l (ty_of v)).

Definition shr_case (A B : state) : Prop :=
  swf A -> forall p l B', shr_seat p B l B' -> exists l' A', shr_seat p A l' A' /\ le_sharp A' B'.

(** * The right's fresh label may be taken fresh on the left too

    A label the right mints is renamed to one fresh on both sides by
    [LeRename]; a per-rule lemma ([shr_case']) then sees the right's label
    fresh in the left state whenever it is fresh in the right one. *)

Definition shr_case' (A B : state) : Prop :=
  swf A -> forall p l B', shr_seat p B l B' -> (~ state_contains_loc l B -> ~ state_contains_loc l A) ->
  exists l' A', shr_seat p A l' A' /\ le_sharp A' B'.

Definition top_frame (va : val_addr) : Prop := exists x, va = Inframes 0 x.

Lemma pa_not_top o pi v pc k pi' :
  top_bots o -> place_address_aux o pi v pc k pi' -> ~ top_frame (fst pi) -> ~ top_frame (fst pi').
Proof.
  intros H0 Hpa; induction Hpa as [o pi v k | o pi v t p k pi' H IH | o pi v t p k pi' H IH | o pi v0 v1 p k pi' H IH
                 | o pi v0 v1 p k pi' H IH | o pi v p l pi' Hp H IH | o pi v p k l pi' Hk H IH
                 | o pi pi' v t p l pi'' Hv H IH]; intro Hn; auto.
  apply IH; [exact H0 |]; destruct pi' as [va d]; intros (x & Ex); simpl in Ex; subst va; exact (top_noshr _ x d l v H0 Hv).
Qed.

Lemma read1_not_top o p pi v : top_bots o -> read1 o p pi v -> ~ top_frame (fst pi).
Proof. intros H0 (bigv & _ & Hpa & _); apply (pa_not_top _ _ _ _ _ _ H0 Hpa); intros (x & E); discriminate E. Qed.

Lemma not_top_disjoint pi : ~ top_frame (fst pi) -> fp_disjoint hp pi.
Proof. destruct pi as [va d]; intros Hn [[E _] | [E _]]; cbn [fst] in E; apply Hn; exists RetVar; [symmetry |]; exact E. Qed.

Lemma read1_hp o p pi v : read1 o p pi v -> exists u, fp_applies hp o u.
Proof.
  intros (b & Hg & _); unfold state_get_va in Hg; destruct (frames o) as [| f0 [| f1 fr]] eqn:E; simpl in Hg; try discriminate.
  exists (retv f0), (retv f0); split; [cbn [fst]; unfold state_get_va; rewrite E; reflexivity | constructor].
Qed.

Lemma scl_push_abs x C o :
  state_contains_loc x (push_abs C o) -> state_contains_loc x o \/ exists e, In e C /\ val_contains_loc x e.
Proof.
  intro Hc; inversion Hc as [? [va d] v ? [b [Hg Hd]] Hb]; subst; cbn [fst snd] in Hg, Hd.
  destruct va as [n y | i | [| r] i].
  - left; refine (SCL _ (Inframes n y, d) _ _ _ Hb); exists b; split; [exact Hg | exact Hd].
  - left; refine (SCL _ (Inanons i, d) _ _ _ Hb); exists b; split; [exact Hg | exact Hd].
  - right; exists b; split; [exact (nth_error_In _ _ Hg) | exact (VCL _ _ _ _ Hd Hb)].
  - left; refine (SCL _ (InAbs r i, d) _ _ _ Hb); exists b; split; [exact Hg | exact Hd].
Qed.

Lemma seat_relabel p B l l' B' :
  top_bots B -> shr_seat p B l B' -> ~ state_contains_loc l B -> ~ state_contains_loc l' B -> l <> l' ->
  shr_seat p B l' (relabel_state l l' B') /\ le1 (relabel_state l l' B') B'.
Proof.
  intros Hfr (pi & v & om & Hr & Hnb & Hnm & Hs & ->) Hl Hl' Hne.
  pose proof (read1_not_top _ _ _ _ Hfr Hr) as Hnt.
  pose proof Hr as (bigv & Hg & Hpa & Hv).
  assert (Hvr : relabel_val l l' v = v)
    by (apply relabel_val_absent; intro C; [exact (Hl (fp_applies_locs _ _ _ _ Hv C)) | exact (Hl' (fp_applies_locs _ _ _ _ Hv C))]).
  assert (HB : relabel_state l l' B = B) by exact (relabel_state_absent _ _ _ Hl Hl').
  assert (Erl : ren l l' l = l') by (unfold ren; rewrite Nat.eqb_refl; reflexivity).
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
      + intros x Hc; destruct (write_locs _ _ _ _ Hc) as [C | C]; [left; exact C |].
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
        * left; apply vcl_shr_bor in C; subst x; exact Hlk'.
        * apply vcl_shr_loan in C as [-> | C]; [right; reflexivity | exfalso; exact (sym_of_no_locs _ _ C)].
      + exact (ShrBorrowAbs (InAbs r i, d) v l' B r i dp2 lk vk eq_refl Hnl Hl' Ed Hlk).
      + exists (InAbs 0 1, []); split; [exists (VShrLoan l' (sym_of (ty_of v))); split; [reflexivity | constructor] | intros (y & E); discriminate E]. }
  destruct Hom as (Hlocs & Hs' & fp & Hfp & Hfpt).
  split.
  - exists pi, v, (relabel_state l l' om).
    split; [exact Hr |]; split; [exact Hnb |]; split; [exact Hnm |]; split; [exact Hs' |].
    rewrite state_write_relabel; simpl; rewrite Erl; reflexivity.
  - set (B0 := state_write hp om (VShrBor l (ty_of v))).
    assert (E : B0 = relabel_state l' l (relabel_state l l' B0)) by (rewrite relabel_state_sym, relabel_state_invol; reflexivity).
    assert (H : le1 (relabel_state l l' B0) (relabel_state l' l (relabel_state l l' B0))).
    { apply LeRename.
      + left; refine (SCSL _ _ fp _ _ (IsShrLoan_ _ _)).
        unfold B0; rewrite state_write_relabel; apply state_map_disjoint_applies; [exact (not_top_disjoint _ Hfpt) | exact Hfp].
      + rewrite scl_relabel, Erl; intro Hc.
        destruct (write_locs _ _ _ _ Hc) as [C | C].
        * destruct (Hlocs _ C) as [C' | C']; [exact (Hl' C') | exact (Hne (eq_sym C'))].
        * apply vcl_shr_bor in C; exact (Hne (eq_sym C)). }
    rewrite <- E in H; exact H.
Qed.

Lemma shr_borrow_label pi v o l o' : shr_borrow_at pi v o l o' -> ~ state_contains_loc l o \/ exists x, v = VShrLoan l x.
Proof.
  destruct 1 as [pi l0 v0 o | pi v l o o' _ _ Hfr _ | pi v l o r i dp2 lk vk _ _ Hfr _ _];
    [right; exists v0; reflexivity | left; exact Hfr | left; exact Hfr].
Qed.

Lemma shr_case_of A B : (swf A -> top_bots B) -> shr_case' A B -> shr_case A B.
Proof.
  intros HB H Hw p l B' Hs.
  pose proof Hs as (pi & v & om & Hr & _ & _ & Hsb & _).
  destruct (shr_borrow_label _ _ _ _ _ Hsb) as [Hf | [x ->]].
  - destruct (fresh_label [A; B] l) as (l' & Hgt & Hfr).
    destruct (seat_relabel _ _ _ _ _ (HB Hw) Hs Hf (Hfr B (or_intror (or_introl eq_refl))) ltac:(lia)) as [Hs' Hle1].
    destruct (H Hw _ _ _ Hs' (fun _ => Hfr A (or_introl eq_refl))) as (l'' & A' & Ha & Hle).
    exists l'', A'; split; [exact Ha | exact (rt_trans _ _ _ _ _ Hle (rt_step _ _ _ _ Hle1))].
  - apply (H Hw _ _ _ Hs); intro C; exfalso; apply C.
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

Lemma hp_nonabs r i : Inframes 0 RetVar <> InAbs r i.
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

Lemma wrap_vs_abs A va d1 dp2 lk vk v l u0 :
  sym_pair_free A -> fp_applies (va, d1) A (VShrLoan lk vk) -> dp_applies dp2 vk v ->
  (forall r i, va <> InAbs r i) -> ~ top_frame va ->
  no_mut_loans v -> no_borrows v -> no_bottoms v -> no_ignored v ->
  ~ state_contains_loc l A -> fp_applies hp A u0 ->
  le_sharp (state_write hp (state_write (va, d1 ++ PiUnloan :: dp2) A (VShrLoan l v)) (VShrBor l (ty_of v)))
           (state_write hp (push_abs [VShrBor lk (ty_of vk); VShrLoan l (sym_of (ty_of v))] A) (VShrBor l (ty_of v))).
Proof.
  intros Hsp Hlk Hd2 Hna Hnt Hnm Hnbor Hnb Hni Hfl Hh.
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
  assert (Hh1 : fp_applies hp A1 u0) by exact (state_map_disjoint_applies _ _ _ _ _ (fp_disjoint_sym _ _ Hdpil) Hh).
  assert (Hlocs1 : forall x, state_contains_loc x A1 -> state_contains_loc x A \/ x = l).
  { intros x Hc; destruct (write_locs _ _ _ _ Hc) as [C | C]; [left; exact C |].
    apply vcl_shr_loan in C as [-> | C]; [right; reflexivity | left; exact (fp_applies_locs _ _ _ _ Hpil C)]. }
  destruct (fresh_label [A] l) as (m & Hlm & Hmf); specialize (Hmf A (or_introl eq_refl)).
  assert (Hml : m <> l) by lia.
  set (Wl := VShrBor l (ty_of v)); set (Wm := VShrBor m (ty_of v)).
  set (L1 := state_write hp A1 Wm).
  set (C1 := [VShrBor l (ty_of v); VShrLoan m (strip_outer_loans v)]).
  set (R := VShrBor lk (ty_of vk')).
  (* the left's borrow moves to the fresh label [m] *)
  eapply rt_trans.
  { apply rt_step, (LeReborrowSharedBorrow 1 l m v _ L1).
    - intro Hc; destruct (write_locs _ _ _ _ Hc) as [C | C]; [| apply vcl_shr_bor in C; exact (Hml C)].
      destruct (Hlocs1 _ C) as [C' | C']; [exact (Hmf C') | exact (Hml C')].
    - exact Hnb.
    - exact Hnm.
    - exact Hnbor.
    - exists (va, d1 ++ PiUnloan :: dp2); exact (state_map_disjoint_applies _ _ _ _ _ Hdpil Hl1).
    - exists [hp]; simpl.
      apply (ReplaceValsAtCons [] [] [] hp Wl Wm _ (state_write hp A1 Wl)); [constructor | exact (state_write_applies _ _ _ _ Hh1) |].
      apply state_updates_write; split; [exists Wl; split; [exact (state_write_applies _ _ _ _ Hh1) | reflexivity] |].
      unfold L1; rewrite state_write_write; reflexivity. }
  fold C1.
  (* a fresh borrow of [lk], moved into its own abstraction and merged with [C1] *)
  assert (Hk2 : fp_applies (va, d1) (push_abs C1 L1) (VShrLoan lk vk'))
    by (apply fp_push_abs_nonabs; [exact Hna | exact (state_map_disjoint_applies _ _ _ _ _ Hdk Hk1)]).
  eapply rt_trans; [apply rt_step, (LeFreshSharedBorrow _ lk vk'); [exists (va, d1); exact Hk2 | reflexivity] |]; fold R.
  change (push_anon R (push_abs C1 L1)) with {| frames := frames L1; anons := R :: anons L1; abs := C1 :: abs L1 |}.
  eapply rt_trans; [apply rt_step, (LeToAbs _ R _ _ [[R]]); exact (SymbolicSemantics.ToAbsSharedBorrow _ _) |]; simpl.
  eapply rt_trans; [apply rt_step, (LeMergeAbs _ _ _ [R] C1 _ (SymbolicSemantics.MergeAbsUnion _ _)) |]; simpl.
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
    - destruct (write_locs _ _ _ _ C) as [C' | C']; [exact (Hfl C') | apply vcl_shr_bor in C'; exact (Hml (eq_sym C'))].
    - destruct He as [<- | [<- | []]].
      + apply vcl_shr_bor in C; exact (Hlkl (eq_sym C)).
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
  replace (VShrBor lk (ty_of vk)) with R by (unfold R; rewrite Hty'; reflexivity).
  assert (Hlkm : lk <> m) by (intros ->; exact (Hmf (SCL _ _ _ _ Hlk (IsShrLoan _ _)))).
  assert (Erm : ren m l m = l) by (unfold ren; rewrite Nat.eqb_refl; reflexivity).
  assert (ER : relabel_state m l (push_abs [R; VShrLoan m (sym_of (ty_of v))] (state_write hp A Wm)) = push_abs [R; VShrLoan l (sym_of (ty_of v))] (state_write hp A Wl)).
  { assert (HR : relabel_val m l R = R) by (unfold R; simpl; rewrite (ren_absent m l lk Hlkm Hlkl); reflexivity).
    rewrite push_abs_relabel, state_write_relabel, (relabel_state_absent _ _ _ Hmf Hfl); cbn [map]; rewrite HR.
    f_equal; [simpl; rewrite Erm, relabel_sym; reflexivity |].
    f_equal; unfold Wm, Wl; simpl; rewrite Erm; reflexivity. }
  rewrite <- ER; apply rt_step, LeRename.
  - left; refine (SCSL _ _ (InAbs 0 1, []) _ _ (IsShrLoan_ _ _)); exists (VShrLoan m (sym_of (ty_of v))); split; [reflexivity | constructor].
  - intro Hc; destruct (scl_push_abs _ _ _ Hc) as [C | (e & He & C)].
    + destruct (write_locs _ _ _ _ C) as [C' | C']; [exact (Hfl C') | apply vcl_shr_bor in C'; exact (Hml (eq_sym C'))].
    + destruct He as [<- | [<- | []]].
      * apply vcl_shr_bor in C; exact (Hlkl (eq_sym C)).
      * apply vcl_shr_loan in C as [C | C]; [exact (Hml (eq_sym C)) | exact (sym_of_no_locs _ _ C)].
Qed.

(** An abstraction element holds no location below a shared loan. *)
Lemma abs_loan_plain B r i e dp1 lk vk :
  abs_locs_wf B -> state_get_va (InAbs r i) B = Some e -> dp_applies dp1 e (VShrLoan lk vk) -> val_has_no_locs vk.
Proof.
  intros Hw Hg Hd; simpl in Hg; unfold get_abs in Hg; destruct (nth_error (abs B) r) as [a |] eqn:Ea; [| discriminate].
  pose proof (Hw a e (nth_error_In _ _ Ea) (nth_error_In _ _ Hg)) as Hs.
  inversion Hs as [l t | l c Hc | l t | l c Hc]; subst; inversion Hd; subst; try assumption;
    exfalso; match goal with H : dp_applies _ ?c (VShrLoan lk vk), Hc : val_has_no_locs ?c |- _ => exact (Hc lk (VCL _ _ _ _ H (IsShrLoan _ _))) end.
Qed.

(** A shared loan inside an abstraction element is the element itself. *)
Lemma abs_loan_root B r i d lk vk :
  abs_locs_wf B -> fp_applies (InAbs r i, d) B (VShrLoan lk vk) -> d = [].
Proof.
  intros Hw (e & Hg & Hd); cbn [fst snd] in Hg, Hd; simpl in Hg; unfold get_abs in Hg.
  destruct (nth_error (abs B) r) as [a |] eqn:Ea; [| discriminate].
  pose proof (Hw a e (nth_error_In _ _ Ea) (nth_error_In _ _ Hg)) as Hs.
  inversion Hs as [l t | l c Hc | l t | l c Hc]; subst; inversion Hd; subst; try reflexivity;
    exfalso; match goal with H : dp_applies _ ?c (VShrLoan lk vk), Hc : val_has_no_locs ?c |- _ => exact (Hc lk (VCL _ _ _ _ H (IsShrLoan _ _))) end.
Qed.

Lemma loan_noig o fp l v : ignored_wf o -> fp_applies fp o (VShrLoan l v) -> no_ignored v.
Proof.
  intros Hw Hf; apply no_ignored_nob.
  refine (nob_sub ig [PiUnloan] _ _ (DPUnloan _ _ _ _ (DPNil _)) (fp_ig _ _ _ Hf (proj1 (ignored_wf_spos _) Hw) (or_intror (conj _ _)))).
  - intros t E; discriminate E.
  - intros (l' & t & E); discriminate E.
Qed.

Lemma loan_sp o fp l v : sym_pair_free o -> fp_applies fp o (VShrLoan l v) -> nob sym_pair v.
Proof.
  intros Hs Hf; exact (nob_sub sym_pair [PiUnloan] _ _ (DPUnloan _ _ _ _ (DPNil _)) (fp_applies_nob _ _ _ _ Hf (proj1 (sym_pair_free_snob _) Hs))).
Qed.

Lemma top_bots_same A B : (forall x v, state_get_va (Inframes 0 x) B = Some v -> fp_applies (Inframes 0 x, []) A v) ->
  top_bots A -> top_bots B.
Proof. intros H H0 x v Hg; destruct (H x v Hg) as [b [Hb Hd]]; inversion Hd; subst; exact (H0 x _ Hb). Qed.

(** ** Rules that move values without changing them

    A root of the right ([AR]) sits at a path of the left holding the same
    value; every path below a root follows it.  The three replays are the
    rule with the top frame's slot rewritten, after a wrap outside the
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
  - intros pil vl pi0 l t _ _ [-> _]; left; exists l; split; reflexivity.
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
  intros Hw p l B' Hs Hfresh; pose proof Hw as (Hlw & _ & _ & Hsp & H0).
  assert (H0B : top_bots B) by (apply (top_bots_same A B); [intros x v Hg; exact (HAR_get _ _ _ (HAR_frame 0 x) Hg) | exact H0]).
  destruct Hs as (pi & v & om & Hr & Hnb & Hnm & Hsb & ->).
  pose proof (read1_not_top _ _ _ _ H0B Hr) as Hnt.
  destruct (move_read _ _ _ (loans_wf_not_nested _ Hlw) Hr) as (q0 & H0q & Hrl).
  pose proof (HAR_nontop _ _ H0q Hnt) as Hntl.
  inversion Hsb as [pi0 l0 v0 o0 | pi0 v0 l0 o0 o1 Hna Hnl Hfr Hu | pi0 v0 l0 o0 r i dp2 lk vk Ea Hnl Hfr Ed Hlk]; subst.
  - (* the right reuses a loan: so does the left *)
    exists l, (state_write hp A (VShrBor l (ty_of (VShrLoan l v0)))); split.
    2:{ apply Hseat; intros x Hc; left; destruct (write_locs _ _ _ _ Hc) as [C | C]; [exact C |].
        apply vcl_shr_bor in C; subst x; destruct Hr as (bg & _ & _ & Hv); exact (SCL _ _ _ _ Hv (IsShrLoan _ _)). }
    exists (fst q0, snd q0 ++ snd pi), (VShrLoan l v0), A.
    split; [exact Hrl |]; split; [exact Hnb |]; split; [exact Hnm |]; split; [apply ShrBorrowReuse | reflexivity].
  - (* the right wraps in place: so does the left *)
    apply state_updates_write in Hu as [[u [Hu Ht]] ->].
    pose proof Hrl as (bg & _ & _ & Hvl).
    exists l, (state_write hp (state_write (fst q0, snd q0 ++ snd pi) A (VShrLoan l v)) (VShrBor l (ty_of v))); split.
    + exists (fst q0, snd q0 ++ snd pi), v, (state_write (fst q0, snd q0 ++ snd pi) A (VShrLoan l v)).
      split; [exact Hrl |]; split; [exact Hnb |]; split; [exact Hnm |]; split; [| reflexivity].
      apply ShrBorrowWrap; [exact (HAR_nonabs _ _ H0q Hna) | exact Hnl | exact (Hfresh Hfr) |].
      apply state_updates_write; split; [exists v; split; [exact Hvl | reflexivity] | reflexivity].
    + destruct pi as [va d]; apply (Hwrap va q0 d l v); [exact H0q | exact Hna | exact Hnt | exact Hvl | exact Hnl | | |].
      * apply state_updates_write; split; [exists v; split; [exact Hvl | reflexivity] | reflexivity].
      * apply state_updates_write; split; [exists u; split; [exact Hu | exact Ht] | reflexivity].
      * intros x Hc; destruct (write_locs _ _ _ _ Hc) as [C | C]; [| apply vcl_shr_bor in C; subst x; right; exact (Hfresh Hfr)].
        destruct (write_locs _ _ _ _ C) as [C' | C']; [left; exact C' |].
        apply vcl_shr_loan in C' as [-> | C']; [right; exact (Hfresh Hfr) | left; destruct Hr as (bg' & _ & _ & Hv); exact (fp_applies_locs _ _ _ _ Hv C')].
  - (* the right mints through an abstraction *)
    destruct pi as [va d]; cbn [fst snd] in Ea, Ed, Hlk, H0q, Hrl, Hnt, Hntl |- *; subst va d.
    pose proof Hrl as (bg & _ & _ & Hvl).
    pose proof (mrel_at q0 (InAbs r i, []) H0q _ Hlk) as Hlkl; cbn [fst snd] in Hlkl; rewrite app_nil_r in Hlkl.
    destruct (read1_hp _ _ _ _ Hrl) as [u0 Hha].
    destruct q0 as [va0 d0]; cbn [fst snd] in *.
    set (Cl := [VShrBor lk (ty_of vk); VShrLoan l (sym_of (ty_of v))]).
    assert (Hpost : post_ok (state_write hp (push_abs Cl B) (VShrBor l (ty_of v)))).
    { intros x Hc; destruct (write_locs _ _ _ _ Hc) as [C | C]; [| apply vcl_shr_bor in C; subst x; right; exact (Hfresh Hfr)].
      destruct (scl_push_abs _ _ _ C) as [C' | (e & He & C')]; [left; exact C' |].
      destruct He as [<- | [<- | []]].
      - left; apply vcl_shr_bor in C'; subst x; exact (SCL _ _ _ _ Hlk (IsShrLoan _ _)).
      - apply vcl_shr_loan in C' as [-> | C']; [right; exact (Hfresh Hfr) | exfalso; exact (sym_of_no_locs _ _ C')]. }
    assert (Hwrapcase : (forall r' i', va0 <> InAbs r' i') -> exists l' A',
              shr_seat p A l' A' /\ le_sharp A' (state_write hp (push_abs Cl B) (VShrBor l (ty_of v)))).
    { intro Hnva.
      destruct Hlk as [e [He Hde]]; cbn [fst snd] in He, Hde.
      assert (Hdv : dp_applies dp2 vk v).
      { destruct Hvl as [b [Hb Hd]]; destruct Hlkl as [b' [Hb' Hd']]; cbn [fst snd] in *; rewrite Hb in Hb'; injection Hb' as <-.
        apply dp_applies_concat in Hd as (y & Hy & Hs).
        rewrite (dp_applies_det _ _ _ _ Hy Hd') in Hs; inversion Hs; subst; assumption. }
      pose proof (abs_loan_plain _ _ _ _ _ _ _ HBabs He Hde) as Hvkn.
      pose proof (loan_noig _ (InAbs _ _, _) _ _ HBig (ex_intro _ _ (conj He Hde))) as Hvki.
      assert (Hvn : val_has_no_locs v) by (intros x C; inversion C as [? dq ? sv Hd Hb]; subst; exact (Hvkn x (VCL _ _ _ _ (proj2 (dp_applies_concat _ _ _ _) (ex_intro _ _ (conj Hdv Hd))) Hb))).
      assert (Hvi : no_ignored v) by (intros (dq & t' & Hd); apply Hvki; exists (dp2 ++ dq), t'; exact (proj2 (dp_applies_concat _ _ _ _) (ex_intro _ _ (conj Hdv Hd)))).
      exists l, (state_write hp (state_write (va0, d0 ++ PiUnloan :: dp2) A (VShrLoan l v)) (VShrBor l (ty_of v))); split.
      - exists (va0, d0 ++ PiUnloan :: dp2), v, (state_write (va0, d0 ++ PiUnloan :: dp2) A (VShrLoan l v)).
        split; [exact Hrl |]; split; [exact Hnb |]; split; [exact Hnm |]; split; [| reflexivity].
        apply ShrBorrowWrap; [exact Hnva | exact Hnl | exact (Hfresh Hfr) |].
        apply state_updates_write; split; [exists v; split; [exact Hvl | reflexivity] | reflexivity].
      - eapply rt_trans; [| apply Habs; exact Hpost].
        exact (wrap_vs_abs A va0 d0 dp2 lk vk v l u0 Hsp Hlkl Hdv Hnva Hntl Hnm (no_locs_no_borrows _ Hvn) Hnb Hvi (Hfresh Hfr) Hha). }
    destruct va0 as [n0 x0 | j0 | r' i'];
      [apply Hwrapcase; intros ? ? E; discriminate E | apply Hwrapcase; intros ? ? E; discriminate E |].
    (* the left mints through an abstraction too *)
    pose proof Hw as (_ & _ & Haw & _); pose proof (abs_loan_root _ _ _ _ _ _ Haw Hlkl) as ->.
    exists l, (state_write hp (push_abs Cl A) (VShrBor l (ty_of v))); split; [| apply Habs; exact Hpost].
    exists (InAbs r' i', PiUnloan :: dp2), v, (push_abs Cl A).
    split; [exact Hrl |]; split; [exact Hnb |]; split; [exact Hnm |]; split; [| reflexivity].
    exact (ShrBorrowAbs (InAbs r' i', PiUnloan :: dp2) v l A r' i' dp2 lk vk eq_refl Hnl (Hfresh Hfr) eq_refl Hlkl).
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

Lemma keeps_hold Y W : top_bots Y -> keeps Y (state_write hp Y W).
Proof.
  intros H0 l v [[va d] Hf]; exists v; split; [| split; [reflexivity | auto]]; exists (va, d).
  apply state_map_disjoint_applies; [| exact Hf].
  apply not_top_disjoint; intros (x & E); simpl in E; subst va; exact (top_noshr _ x d l v H0 Hf).
Qed.

Lemma keeps_push_abs Y C : keeps Y (push_abs C Y).
Proof.
  intros l v [[va d] Hf]; exists v; split; [| split; [reflexivity | auto]].
  destruct va as [n x | i | r i]; [exists (Inframes n x, d) | exists (Inanons i, d) | exists (InAbs (S r) i, d)];
    destruct Hf as [b [Hb Hd]]; exists b; split; assumption.
Qed.

(** Wrapping a non-loan subvalue keeps every loan inside a value. *)
Lemma inside_wrap s v u l' l2 :
  dp_applies s v u -> (forall l0 v0, u <> VShrLoan l0 v0) -> loan_inside l2 v -> loan_inside l2 (val_map s (fun _ => VShrLoan l' u) v).
Proof.
  intros Hu Hnl (dq & w & Hd); destruct (dp_cases s dq) as [[t ->] | [(seg & r & ->) | Hdis]].
  - apply dp_applies_concat in Hd as (y & Hy & Ht); rewrite (dp_applies_det _ _ _ _ Hy Hu) in Ht.
    destruct t as [| seg t]; [inversion Ht; subst; exfalso; exact (Hnl _ _ eq_refl) |].
    exists (s ++ PiUnloan :: seg :: t), w; apply dp_applies_concat; exists (VShrLoan l' u); split; [exact (val_map_applies _ _ _ (fun _ => VShrLoan l' u) Hu) |].
    constructor; exact Ht.
  - exists dq, (val_map r (fun _ => VShrLoan l' u) w).
    apply dp_applies_concat in Hu as (y & Hy & Hs); rewrite (dp_applies_det _ _ _ _ Hy Hd) in Hs.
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

Lemma top_bots_wrap Y pi u w : top_bots Y -> fp_applies pi Y u -> ~ top_frame (fst pi) -> top_bots (state_write pi Y w).
Proof. intros H0 Hu Hnt; apply (top_bots_write _ _ _ _ H0 Hu); intros x E; exfalso; apply Hnt; exists x; exact E. Qed.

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
  assert (H0 : top_bots B) by (intros x v Hg; exact (H0A x v Hg)).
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
    destruct (write_nonabs_parts (Inframes 0 RetVar) [] A B W hp_nonabs eq_refl eq_refl) as (E1 & E2 & E3).
    destruct (write_nonabs_parts (Inframes 0 RetVar) [] B A W hp_nonabs eq_refl eq_refl) as (_ & _ & E4).
    apply Hrule; [exact E1 | exact E2 | left; split; [exact E3 | exact E4] | exact Hp | exact (keeps_hold _ _ H0)].
  - intros va q dp l' u A1 B1 W [[Hna ->] | (r & i & r' & i' & -> & _)] Hna' Hnt Hu Hnl HuA HuB Hp; [| exfalso; exact (Hna' r i eq_refl)].
    assert (HuB' : fp_applies (va, dp) B u).
    { destruct Hu as [b [Hb Hd]]; cbn [fst snd app] in Hb, Hd; exists b; split; [| exact Hd].
      destruct va as [n x | i | r i]; [exact Hb | exact Hb | exfalso; exact (Hna r i eq_refl)]. }
    simpl in HuA; apply state_updates_write in HuA as [_ ->]; apply state_updates_write in HuB as [_ ->].
    destruct (write_nonabs_parts va dp A B (VShrLoan l' u) Hna eq_refl eq_refl) as (Ef & Ea & EbA).
    destruct (write_nonabs_parts va dp B A (VShrLoan l' u) Hna eq_refl eq_refl) as (_ & _ & EbB).
    destruct (write_nonabs_parts (Inframes 0 RetVar) [] _ _ W hp_nonabs Ef Ea) as (F1 & F2 & F3).
    destruct (write_nonabs_parts (Inframes 0 RetVar) [] _ _ W hp_nonabs (eq_sym Ef) (eq_sym Ea)) as (_ & _ & F4).
    refine (Hrule _ _ F1 F2 (or_introl (conj (eq_trans F3 EbA) (eq_trans F4 EbB))) Hp _).
    apply (keeps_trans _ _ _ (keeps_wrap _ _ _ l' HuB' Hnl)), keeps_hold, (top_bots_wrap _ _ _ _ H0 HuB' Hnt).
  - intros C W Hp.
    destruct (write_nonabs_parts (Inframes 0 RetVar) [] (push_abs C A) (push_abs C B) W hp_nonabs eq_refl eq_refl) as (E1 & E2 & E3).
    destruct (write_nonabs_parts (Inframes 0 RetVar) [] (push_abs C B) (push_abs C A) W hp_nonabs eq_refl eq_refl) as (_ & _ & E4).
    apply Hrule; [exact E1 | exact E2 | right; exists C; split; [exact E3 | exact E4] | exact Hp |].
    apply (keeps_trans _ _ _ (keeps_push_abs B C)), keeps_hold.
    intros y v Hg; exact (H0 y v Hg).
Qed.

End AbsRule.

(** ** Rules that push a value without shared loans in front of the anons *)
Section AnonPush.
Variables (A : state) (x : val).
Hypothesis Hx : forall d l u, ~ dp_applies d x (VShrLoan l u).
Hypothesis Hrep : forall Y, keeps A Y -> le_sharp Y (push_anon x Y).

Definition anon_ar (va : val_addr) (q : full_path) : Prop := exists va', va = anon_shift va' /\ q = (va', []).

Lemma hold_shift o W : state_write hp (push_anon x o) W = push_anon x (state_write hp o W).
Proof. exact (write_shift (Inframes 0 RetVar) [] x o W). Qed.

Lemma anon_push_case : (swf A -> abs_locs_wf (push_anon x A) /\ ignored_wf (push_anon x A)) -> shr_case' A (push_anon x A).
Proof.
  intros HB Hw; destruct (HB Hw) as [Hab Hig]; pose proof Hw as (_ & _ & _ & _ & H0); revert Hw.
  apply (move_case A (push_anon x A) anon_ar).
  - intros va q y (va' & -> & ->) Hg; rewrite get_va_shift in Hg; exists y; split; [exact Hg | constructor].
  - intros va y d l u Hg Hd; destruct (val_addr_eq_dec va (Inanons 0)) as [-> | Hne].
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
    apply (top_bots_wrap _ _ _ _ H0 Hu); intro C; apply Hnt; destruct C as (y & E); simpl in E; subst va'; exists y; reflexivity.
  - intros C W _; change (push_abs C (push_anon x A)) with (push_anon x (push_abs C A)).
    rewrite hold_shift; apply Hrep.
    apply (keeps_trans _ _ _ (keeps_push_abs A C)), keeps_hold.
    intros y v Hg; exact (H0 y v Hg).
Qed.

End AnonPush.

(** * What a shared borrow keeps and brings in *)

Lemma borrow_locs pi v o l om x :
  shr_borrow_at pi v o l om -> fp_applies pi o v -> state_contains_loc x om -> state_contains_loc x o \/ x = l.
Proof.
  intros Hs Hv Hc.
  inversion Hs as [pi0 l0 v0 o0 | pi0 v0 l0 o0 o1 Hna Hnl Hfr Hu | pi0 v0 l0 o0 r i dp2 lk vk Ea Hnl Hfr Ed Hlk]; subst.
  - left; exact Hc.
  - apply state_updates_write in Hu as [_ ->]; destruct (write_locs _ _ _ _ Hc) as [C | C]; [left; exact C |].
    apply vcl_shr_loan in C as [-> | C]; [right; reflexivity | left; exact (fp_applies_locs _ _ _ _ Hv C)].
  - destruct (scl_push_abs _ _ _ Hc) as [C | (e & He & C)]; [left; exact C |].
    destruct He as [<- | [<- | []]].
    + left; apply vcl_shr_bor in C; subst x; exact (SCL _ _ _ _ Hlk (IsShrLoan _ _)).
    + apply vcl_shr_loan in C as [-> | C]; [right; reflexivity | exfalso; exact (sym_of_no_locs _ _ C)].
Qed.

Definition kind_closed (K : val -> Prop) : Prop := forall x seg s f, K x -> K (val_map (seg :: s) f x).

Lemma wrap_keeps_node (K : val -> Prop) Y pi u l fp x :
  kind_closed K -> fp_applies pi Y u -> fp_applies fp Y x -> K x ->
  exists d' x', fp_applies (fst fp, d') (state_write pi Y (VShrLoan l u)) x' /\ K x'.
Proof.
  intros HK Hu Hf Hx; destruct pi as [vb e], fp as [va d]; cbn [fst].
  destruct (val_addr_eq_dec va vb) as [<- | Hne].
  2: exists d, x; split; [apply state_map_disjoint_applies; [intros [[E _] | [E _]]; simpl in E; congruence | exact Hf] | exact Hx].
  destruct (dp_cases e d) as [[s' ->] | [(seg & s' & ->) | Hdis]].
  - exists (e ++ PiUnloan :: s'), x; split; [| exact Hx].
    apply (fp_applies_app (va, e) (PiUnloan :: s') _ (VShrLoan l u)); [exact (state_map_applies _ _ _ (fun _ => VShrLoan l u) Hu) |].
    constructor; exact (fp_applies_below _ _ _ _ _ _ Hu Hf).
  - exists d, (val_map (seg :: s') (fun _ => VShrLoan l u) x); split; [| exact (HK _ _ _ _ Hx)].
    unfold state_write; rewrite state_map_app; exact (state_map_applies (va, d) Y x _ Hf).
  - exists d, x; split; [| exact Hx]; apply state_map_disjoint_applies; [| exact Hf].
    intros [[_ P] | [_ P]]; apply Hdis; [left | right]; exact P.
Qed.

Lemma seat_keeps_node (K : val -> Prop) p A l A' fp x :
  kind_closed K -> (forall t, ~ K (VBot t)) -> top_bots A ->
  shr_seat p A l A' -> fp_applies fp A x -> K x -> exists fp' x', fp_applies fp' A' x' /\ K x'.
Proof.
  intros HK HKb H0 (pi & v & om & Hr & _ & _ & Hsb & ->) Hf Hx.
  pose proof Hr as (bg & _ & _ & Hv).
  assert (Hnt : ~ top_frame (fst fp)).
  { intros (y & E); destruct fp as [va d]; simpl in E; subst va; destruct (top_bot_at _ _ _ _ H0 Hf) as [_ [t ->]]; exact (HKb t Hx). }
  assert (Hom : exists fp1 x1, fp_applies fp1 om x1 /\ K x1 /\ ~ top_frame (fst fp1)).
  { inversion Hsb as [pi0 l0 v0 o0 | pi0 v0 l0 o0 o1 Hna Hnl Hfr Hu | pi0 v0 l0 o0 r i dp2 lk vk Ea Hnl Hfr Ed Hlk]; subst.
    - exists fp, x; split; [exact Hf | split; [exact Hx | exact Hnt]].
    - apply state_updates_write in Hu as [_ ->]; destruct (wrap_keeps_node _ _ _ _ l _ _ HK Hv Hf Hx) as (d' & x' & Hf' & Hx').
      exists (fst fp, d'), x'; split; [exact Hf' | split; [exact Hx' | exact Hnt]].
    - destruct fp as [[n y | k | r' k] d]; [exists (Inframes n y, d) | exists (Inanons k, d) | exists (InAbs (S r') k, d)];
        exists x; (split; [destruct Hf as [b [Hb Hd]]; exists b; split; assumption | split; [exact Hx |]]);
        [exact Hnt | intros (z & E); discriminate E | intros (z & E); discriminate E]. }
  destruct Hom as (fp1 & x1 & Hf1 & Hx1 & Hnt1).
  exists fp1, x1; split; [| exact Hx1].
  apply state_map_disjoint_applies; [exact (not_top_disjoint _ Hnt1) | exact Hf1].
Qed.

Lemma closed_shr_loan k : kind_closed (is_shr_loan k).
Proof. intros x seg s f Hx; inversion Hx; subst; destruct seg as [| [| [| n]] |]; simpl; constructor. Qed.

Lemma closed_mut_loan k : kind_closed (is_mut_loan k).
Proof. intros x seg s f Hx; inversion Hx; subst; destruct seg as [| [| [| n]] |]; simpl; constructor. Qed.

Lemma closed_mut_bor k : kind_closed (is_mut_bor k).
Proof. intros x seg s f Hx; inversion Hx; subst; destruct seg as [| [| [| n]] |]; simpl; constructor. Qed.

Lemma seat_keeps_labels p A l A' k :
  top_bots A -> shr_seat p A l A' ->
  (state_contains_shr_loan k A -> state_contains_shr_loan k A') /\
  (state_contains_mut_loan k A -> state_contains_mut_loan k A') /\
  (state_contains_mut_bor k A -> state_contains_mut_bor k A').
Proof.
  intros H0 Hs; split; [| split].
  - intro H; inversion H as [? ? fp x Hf Hx]; subst.
    destruct (seat_keeps_node _ _ _ _ _ _ _ (closed_shr_loan k) ltac:(intros t C; inversion C) H0 Hs Hf Hx) as (fp' & x' & Hf' & Hx').
    exact (SCSL _ _ _ _ Hf' Hx').
  - intro H; inversion H as [? ? fp x Hf Hx]; subst.
    destruct (seat_keeps_node _ _ _ _ _ _ _ (closed_mut_loan k) ltac:(intros t C; inversion C) H0 Hs Hf Hx) as (fp' & x' & Hf' & Hx').
    exact (SCML _ _ _ _ Hf' Hx').
  - intro H; inversion H as [? ? fp x Hf Hx]; subst.
    destruct (seat_keeps_node _ _ _ _ _ _ _ (closed_mut_bor k) ltac:(intros t C; inversion C) H0 Hs Hf Hx) as (fp' & x' & Hf' & Hx').
    exact (SCMB _ _ _ _ Hf' Hx').
Qed.

(** ** Rules that change values in place

    As [MoveCase], the left value related to the right one by [R];
    abstraction roots map to abstraction roots. *)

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
                 | o pi v0 v1 p k pi' H IH | o pi v p l pi' Hp H IH | o pi v p k l pi' Hk H IH
                 | o pi pi' v t p l pi'' Hv H IH]; intros Hf Hl; subst.
  - destruct Hl as [Hl | (l & u & ->)]; [left; exact Hl | right; exists l, u; exact Hf].
  - apply IH; [reflexivity | apply (fp_applies_step _ _ _ _ _ Hf); repeat constructor |].
    destruct Hl as [Hl | (l & u & E)]; [left; exact (landed_push _ _ _ Hl) | discriminate E].
  - apply IH; [reflexivity | apply (fp_applies_step _ _ _ _ _ Hf); repeat constructor |].
    destruct Hl as [Hl | (l & u & E)]; [left; exact (landed_push _ _ _ Hl) | discriminate E].
  - apply IH; [reflexivity | apply (fp_applies_step _ _ _ _ _ Hf); repeat constructor |].
    destruct Hl as [Hl | (l & u & E)]; [left; exact (landed_push _ _ _ Hl) | discriminate E].
  - apply IH; [reflexivity | apply (fp_applies_step _ _ _ _ _ Hf); repeat constructor |].
    destruct Hl as [Hl | (l & u & E)]; [left; exact (landed_push _ _ _ Hl) | discriminate E].
  - apply IH; [reflexivity | apply (fp_applies_step _ _ _ _ _ Hf); repeat constructor |].
    left; destruct Hl as [Hl | (l' & u & E)]; [exact (landed_push _ _ _ Hl) |].
    destruct pi as [va d]; right; exists d, [], l', u; split; [reflexivity | rewrite <- E; exact Hf].
  - apply IH; [reflexivity | apply (fp_applies_step _ _ _ _ _ Hf); repeat constructor |].
    destruct Hl as [Hl | (l' & u & E)]; [left; exact (landed_push _ _ _ Hl) | discriminate E].
  - apply IH; [reflexivity | exact Hv | right; exists l, v; reflexivity].
Qed.

Lemma read1_landed o p pi v : read1 o p pi v -> (forall l u, v <> VShrLoan l u) -> landed o (fst pi) (snd pi).
Proof.
  intros (bigv & Hg & Hpa & Hv) Hnl.
  destruct (pa_landed _ _ _ _ _ Hpa (ex_intro _ bigv (conj Hg (DPNil _))) (or_introl (or_introl (ex_intro _ (snd p) eq_refl))))
    as [H | (l & u & Hu)]; [exact H | exfalso; exact (Hnl l u (fp_applies_det _ _ _ _ Hv Hu))].
Qed.

(** A read stops at an address ending in [PiUnloan] only at a shared loan
    held directly by another one. *)
Lemma pa_unloan_end o pi v p k pi' :
  place_address_aux o pi v p k pi' -> fp_applies pi o v ->
  (last_unloan (snd pi) -> p <> PNil \/ exists l u, v = VShrLoan l u) ->
  last_unloan (snd pi') -> exists l u, fp_applies pi' o (VShrLoan l u).
Proof.
  induction 1 as [o pi v k | o pi v t p k pi' _ IH | o pi v t p k pi' _ IH | o pi v0 v1 p k pi' _ IH
                 | o pi v0 v1 p k pi' _ IH | o pi v p l pi' Hp _ IH | o pi v p k l pi' Hk _ IH
                 | o pi pi' v t p l pi'' Hfp _ IH]; intros Ha Hc Hl.
  - destruct (Hc Hl) as [C | (l & u & ->)]; [exfalso; exact (C eq_refl) | exists l, u; exact Ha].
  - apply IH; [exact (fp_applies_step _ _ _ _ _ Ha (DPLeft _ _ _ _ (DPNil _))) | intro L; discriminate (last_push_back _ _ L) | exact Hl].
  - apply IH; [exact (fp_applies_step _ _ _ _ _ Ha (DPRight _ _ _ _ (DPNil _))) | intro L; discriminate (last_push_back _ _ L) | exact Hl].
  - apply IH; [exact (fp_applies_step _ _ _ _ _ Ha (DPPair0 _ _ _ _ (DPNil _))) | intro L; discriminate (last_push_back _ _ L) | exact Hl].
  - apply IH; [exact (fp_applies_step _ _ _ _ _ Ha (DPPair1 _ _ _ _ (DPNil _))) | intro L; discriminate (last_push_back _ _ L) | exact Hl].
  - apply IH; [exact (fp_applies_step _ _ _ _ _ Ha (DPUnloan _ _ _ _ (DPNil _))) | intros _; left; exact Hp | exact Hl].
  - apply IH; [exact (fp_applies_step _ _ _ _ _ Ha (DPUnbor _ _ _ _ (DPNil _))) | intro L; discriminate (last_push_back _ _ L) | exact Hl].
  - apply IH; [exact Hfp | intros _; right; exists l, v; reflexivity | exact Hl].
Qed.

Lemma read1_unloan_end o p pi v : read1 o p pi v -> last_unloan (snd pi) -> exists l u, v = VShrLoan l u.
Proof.
  intros (bigv & Hg & Hpa & Hv) Hl.
  assert (Hn : ~ last_unloan (snd (Inframes 1 (snd p), @nil dp_segment))) by (intros [d E]; destruct d; discriminate E).
  destruct (pa_unloan_end _ _ _ _ _ _ Hpa (ex_intro _ bigv (conj Hg (DPNil _))) (fun L => match Hn L with end) Hl) as (l & u & Hu).
  exists l, u; exact (fp_applies_det _ _ _ _ Hv Hu).
Qed.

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
Hypothesis R_bor : forall vl l t, R vl (VShrBor l t) -> vl = VShrBor l t.
Hypothesis R_loan : forall vl l u, R vl (VShrLoan l u) -> exists u', vl = VShrLoan l u'.
Hypothesis R_notloan : forall vl vr, R vl vr -> (forall l u, vr <> VShrLoan l u) -> forall l u, vl <> VShrLoan l u.
Hypothesis R_clean : forall vl vr, R vl vr -> no_bottoms vr -> no_mut_loans vr -> no_bottoms vl /\ no_mut_loans vl.
Hypothesis R_bot : forall t vr, R (VBot t) vr -> exists t', vr = VBot t'.
(** The borrowed label is a shared loan of both states, or fresh in both. *)
Definition lab_ok (l : loc) : Prop :=
  (state_contains_shr_loan l A /\ state_contains_shr_loan l B) \/ (~ state_contains_loc l A /\ ~ state_contains_loc l B).

Hypothesis Hseat : forall l T, lab_ok l -> post_ok A B (state_write hp B (VShrBor l T)) ->
  le_sharp (state_write hp A (VShrBor l T)) (state_write hp B (VShrBor l T)).
Hypothesis Hwrap : forall l T va pre dp q0 ul ur A1 B1, lab_ok l -> AR va pre q0 -> (forall r i, va <> InAbs r i) -> ~ top_frame va ->
  landed B va (pre ++ dp) -> no_bottoms ur ->
  fp_applies (fst q0, snd q0 ++ dp) A ul -> fp_applies (va, pre ++ dp) B ur -> R ul ur -> (forall l0 v0, ur <> VShrLoan l0 v0) ->
  state_updates (fst q0, snd q0 ++ dp) A (VShrLoan l ul) A1 -> state_updates (va, pre ++ dp) B (VShrLoan l ur) B1 ->
  post_ok A B (state_write hp B1 (VShrBor l T)) -> le_sharp (state_write hp A1 (VShrBor l T)) (state_write hp B1 (VShrBor l T)).
Hypothesis Habs : forall l T C, lab_ok l -> (forall x e, In e C -> val_contains_loc x e -> state_contains_loc x A \/ x = l) ->
  post_ok A B (state_write hp (push_abs C B) (VShrBor l T)) ->
  le_sharp (state_write hp (push_abs C A) (VShrBor l T)) (state_write hp (push_abs C B) (VShrBor l T)).

Lemma R_path d vl vr ur : R vl vr -> dp_applies d vr ur -> exists ul, dp_applies d vl ul /\ R ul ur.
Proof.
  revert vl vr; induction d as [| seg d IH]; intros vl vr H Hd; [inversion Hd; subst; exists vl; split; [constructor | exact H] |].
  change (seg :: d) with ([seg] ++ d) in Hd; apply dp_applies_concat in Hd as (y & Hy & Hd').
  destruct (R_step _ _ _ _ H Hy) as (yl & Hyl & Ry); destruct (IH yl y Ry Hd') as (ul & Hul & Ru).
  exists ul; split; [change (seg :: d) with ([seg] ++ d); apply dp_applies_concat; exists yl; split; assumption | exact Ru].
Qed.

Lemma gen_at pre s q0 pi x : AR (fst pi) pre q0 -> snd pi = pre ++ s -> fp_applies pi B x ->
  exists y, fp_applies (fst q0, snd q0 ++ s) A y /\ R y x.
Proof.
  destruct pi as [va d]; simpl; intros H -> [b [Hg Hd]]; simpl in Hg, Hd; destruct (HAR_get _ _ _ _ H Hg) as (x' & y0 & Hx' & Hy0 & R0).
  apply dp_applies_concat in Hd as (z & Hz & Hs); rewrite (dp_applies_det _ _ _ _ Hz Hx') in Hs.
  destruct (R_path _ _ _ _ R0 Hs) as (y & Hy & Ry); exists y; split; [exact (fp_applies_app _ _ _ _ _ Hy0 Hy) | exact Ry].
Qed.

Lemma gen_root n x b : state_get_va (Inframes n x) B = Some b -> exists y, fp_applies (Inframes n x, []) A y /\ R y b.
Proof. intro Hg; destruct (HAR_get _ _ _ _ (HAR_frame n x) Hg) as (x' & y & Hx' & Hy & Ry); inversion Hx'; subst; exists y; split; assumption. Qed.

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
  - intros pil vl pi0 l t _ _ [Rv _]; left; exists l; split; [exact (R_bor _ _ _ Rv) | reflexivity].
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

Lemma gen_case : shr_case' A B.
Proof.
  intros Hw p l B' Hs Hfresh; pose proof Hw as (Hlw & _ & _ & _ & H0).
  assert (H0B : top_bots B).
  { intros x v Hg; destruct (gen_root _ _ _ Hg) as (y & Hy & Ry).
    destruct Hy as [b' [Hb' Hd']]; cbn [fst snd] in Hb', Hd'; inversion Hd'; subst.
    destruct (H0 x _ Hb') as [t ->]; exact (R_bot _ _ Ry). }
  destruct Hs as (pi & v & om & Hr & Hnb & Hnm & Hsb & ->).
  pose proof (read1_not_top _ _ _ _ H0B Hr) as Hnt.
  destruct (gen_read _ _ _ (loans_wf_not_nested _ Hlw) Hr) as (pre & s & q0 & vl & H0q & Epi & Hrl & Rv).
  pose proof (HAR_nontop _ _ _ H0q Hnt) as Hntl.
  destruct (R_clean _ _ Rv Hnb Hnm) as [Hnbl Hnml].
  pose proof (R_ty _ _ Rv) as Ety.
  pose proof Hrl as (bg & _ & _ & Hvl).
  pose proof Hr as (bg' & _ & _ & Hv).
  assert (Hpost : forall om, (forall x, state_contains_loc x om -> state_contains_loc x B \/ ~ state_contains_loc x A) ->
            (state_contains_loc l B \/ ~ state_contains_loc l A) ->
            post_ok A B (state_write hp om (VShrBor l (ty_of v)))).
  { intros om' Hom Hl x Hc; destruct (write_locs _ _ _ _ Hc) as [C | C]; [exact (Hom _ C) | apply vcl_shr_bor in C; subst x; exact Hl]. }
  rewrite <- Ety.
  inversion Hsb as [pi0 l0 v0 o0 | pi0 v0 l0 o0 o1 Hna Hnl Hfr Hu | pi0 v0 l0 o0 r i dp2 lk vk Ea Hnl Hfr Ed Hlk]; subst.
  - (* the right reuses a loan: so does the left *)
    destruct (R_loan _ _ _ Rv) as [u' ->].
    exists l, (state_write hp A (VShrBor l (ty_of (VShrLoan l u')))); split.
    + exists (fst q0, snd q0 ++ s), (VShrLoan l u'), A.
      split; [exact Hrl |]; split; [exact Hnbl |]; split; [exact Hnml |]; split; [apply ShrBorrowReuse | reflexivity].
    + apply Hseat; [left; split; [exact (SCSL _ _ _ _ Hvl (IsShrLoan_ _ _)) | exact (SCSL _ _ _ _ Hv (IsShrLoan_ _ _))] |].
      rewrite Ety; apply Hpost; [intros x C; left; exact C | left; exact (SCL _ _ _ _ Hv (IsShrLoan _ _))].
  - (* the right wraps in place: so does the left *)
    apply state_updates_write in Hu as [[u [Hu Ht]] ->].
    set (A1 := state_write (fst q0, snd q0 ++ s) A (VShrLoan l vl)).
    exists l, (state_write hp A1 (VShrBor l (ty_of vl))); split.
    + exists (fst q0, snd q0 ++ s), vl, A1.
      split; [exact Hrl |]; split; [exact Hnbl |]; split; [exact Hnml |]; split; [| reflexivity].
      apply ShrBorrowWrap; [exact (HAR_nonabs _ _ _ H0q Hna) | exact (R_notloan _ _ Rv Hnl) | exact (Hfresh Hfr) |].
      apply state_updates_write; split; [exists vl; split; [exact Hvl | reflexivity] | reflexivity].
    + destruct pi as [va d]; simpl in Epi; subst d.
      apply (Hwrap l (ty_of vl) va pre s q0 vl v A1 (state_write (va, pre ++ s) B (VShrLoan l v))); try assumption.
      * right; split; [exact (Hfresh Hfr) | exact Hfr].
      * exact (read1_landed _ _ _ _ Hr Hnl).
      * apply state_updates_write; split; [exists vl; split; [exact Hvl | reflexivity] | reflexivity].
      * apply state_updates_write; split; [exists u; split; [exact Hu | exact Ht] | reflexivity].
      * rewrite Ety; apply Hpost; [| right; exact (Hfresh Hfr)].
        intros x C; destruct (write_locs _ _ _ _ C) as [C' | C']; [left; exact C' |].
        apply vcl_shr_loan in C' as [-> | C']; [right; exact (Hfresh Hfr) | left; exact (fp_applies_locs _ _ _ _ Hv C')].
  - (* the right mints through an abstraction: so does the left *)
    destruct pi as [va d]; cbn [fst snd] in Ea, Ed, Epi, Hlk, H0q, Hrl, Hnt, Hntl, Hvl |- *; subst va d.
    destruct (HAR_abs _ _ _ _ H0q) as [-> (r' & i' & Eq0)]; cbn [app] in Ed |- *; subst s.
    destruct (gen_at [] [] q0 (InAbs r i, []) _ H0q eq_refl Hlk) as (y & Hy & Ry); destruct (R_loan _ _ _ Ry) as [vk' ->].
    pose proof (R_ty _ _ Ry) as Etk; simpl in Etk.
    destruct q0 as [va0 d0]; cbn [fst snd] in *; subst va0; rewrite app_nil_r in Hy.
    pose proof Hw as (_ & _ & Haw & _); pose proof (abs_loan_root _ _ _ _ _ _ Haw Hy) as ->.
    set (Cl := [VShrBor lk (ty_of vk); VShrLoan l (sym_of (ty_of v))]).
    exists l, (state_write hp (push_abs Cl A) (VShrBor l (ty_of vl))); split.
    + exists (InAbs r' i', PiUnloan :: dp2), vl, (push_abs Cl A).
      split; [exact Hrl |]; split; [exact Hnbl |]; split; [exact Hnml |]; split; [| reflexivity].
      unfold Cl; rewrite <- Etk, <- Ety.
      exact (ShrBorrowAbs (InAbs r' i', PiUnloan :: dp2) vl l A r' i' dp2 lk vk' eq_refl (R_notloan _ _ Rv Hnl) (Hfresh Hfr) eq_refl Hy).
    + apply (Habs l (ty_of vl) Cl); [right; split; [exact (Hfresh Hfr) | exact Hfr] | |].
      * intros x e [<- | [<- | []]] C.
        -- left; apply vcl_shr_bor in C; subst x; exact (SCL _ _ _ _ Hy (IsShrLoan _ _)).
        -- apply vcl_shr_loan in C as [-> | C]; [right; reflexivity | exfalso; exact (sym_of_no_locs _ _ C)].
      * rewrite Ety; apply Hpost; [| right; exact (Hfresh Hfr)].
        intros x C; destruct (scl_push_abs _ _ _ C) as [C' | (e & He & C')]; [left; exact C' |].
        destruct He as [<- | [<- | []]].
        -- left; apply vcl_shr_bor in C'; subst x; exact (SCL _ _ _ _ Hlk (IsShrLoan _ _)).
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

(** ** One value replaced by a leaf

    [leafrel f P x y]: [y] is [x], or [x] with a subvalue [u] satisfying [P]
    replaced by the leaf [f u]. *)
Section LeafRel.
Variables (f : val -> val) (P : val -> Prop).
Hypothesis Hf_leaf : forall u seg y, ~ dp_applies [seg] (f u) y.
Hypothesis Hf_ty : forall u, ty_of (f u) = ty_of u.
Hypothesis Hf_loan : forall u l w, f u <> VShrLoan l w.
Hypothesis Hf_bor : forall u l t, f u <> VShrBor l t.
Hypothesis HP_loan : forall u l w, P u -> u <> VShrLoan l w.
Hypothesis HP_clean : forall u, P u -> bt (f u) \/ (nob bt u /\ nob mut_loan u).
Hypothesis HP_bot : forall u t, P u -> u = VBot t -> exists t', f u = VBot t'.

Definition leafrel (x y : val) : Prop := x = y \/ exists dq u, dp_applies dq x u /\ P u /\ y = val_set dq x (f u).

Lemma leaf_updates dq x u : dp_applies dq x u -> vanilla.symbolic.operations.ValueOperations.val_updates dq x (f u) (val_set dq x (f u)).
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

Lemma leafrel_nonleaf x y : leafrel x y -> (forall u, y <> f u) -> x = y \/ exists s0 dq w, vanilla.symbolic.operations.ValueOperations.val_updates (s0 :: dq) x w y.
Proof.
  intros [-> | (dq & u & Hd & _ & ->)] Hy; [left; reflexivity | right].
  destruct dq as [| s0 dq]; [inversion Hd; subst; exfalso; exact (Hy _ eq_refl) |].
  exists s0, dq, (f u); exact (leaf_updates _ _ _ Hd).
Qed.

Lemma leafrel_bor vl l t : leafrel vl (VShrBor l t) -> vl = VShrBor l t.
Proof.
  intro H; destruct (leafrel_nonleaf _ _ H (fun u0 E => Hf_bor u0 l t (eq_sym E))) as [-> | (s0 & dq & w & Hu)]; [reflexivity |].
  inversion Hu.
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
  pose proof (val_map_applies _ _ _ (fun _ => f u) Hd) as Hfu.
  destruct (HP_clean u Hp) as [[t Et] | [Hnb Hnm]].
  - exfalso; apply Hb; exists dq, t; rewrite <- Et; exact Hfu.
  - split.
    + apply no_bottoms_clean; exact (unset_nob bt bt_shape dq vl u (f u) Hd (Hf_ty u) (proj1 (no_bottoms_clean _) Hb) Hnb).
    + apply no_mut_loans_nob; exact (unset_nob mut_loan mut_loan_shape' dq vl u (f u) Hd (Hf_ty u) (proj1 (no_mut_loans_nob _) Hm) Hnm).
Qed.

Lemma leafrel_bot t vr : leafrel (VBot t) vr -> exists t', vr = VBot t'.
Proof.
  intros [<- | (dq & u & Hd & Hp & ->)]; [exists t; reflexivity |].
  inversion Hd; subst; exact (HP_bot _ _ Hp eq_refl).
Qed.

End LeafRel.

Definition symrel := leafrel (fun u => VSymbolic (ty_of u)) (fun u => val_has_no_locs u /\ no_bottoms u).

Ltac leaf_args := first
  [ exact sym_leaf | intro; reflexivity | intros ? ? ? E; discriminate E
  | intros u ? ? [Hn _] E; subst u; exact (Hn _ (VCL _ [] _ _ (DPNil _) (IsShrLoan _ _)))
  | intros u [Hn Hb]; right; split; [exact (proj1 (no_bottoms_clean _) Hb) | exact (proj1 (no_mut_loans_nob _) (no_locs_no_mut_loans _ Hn))]
  | intros u0 t0 [_ Hb] ->; exfalso; apply Hb; exists [], t0; constructor ].

Lemma push_abs_shift_write C o fp w : state_write (afp abs_shift fp) (push_abs C o) w = push_abs C (state_write fp o w).
Proof.
  destruct fp as [[n x | i | r i] d]; [apply write_push_abs_nonabs; intros ? ? E; discriminate E .. |].
  destruct o as [fr an ab]; unfold state_write, state_map, afp; simpl; unfold get_abs; simpl.
  destruct (nth_error ab r) as [a |]; simpl; [destruct (nth_error a i) |]; reflexivity.
Qed.

(** ** One value moved to the anons *)

Lemma outer_below_unbor a b v f : has_outer_loan_b (val_map (a ++ PiUnbor :: b) f v) = has_outer_loan_b v.
Proof.
  revert v; induction a as [| s0 a IH]; intro v; simpl.
  - destruct v; reflexivity.
  - destruct s0 as [| [| [| n]] |]; destruct v; simpl; rewrite ?IH; reflexivity.
Qed.

(** ** One mutable borrow relabelled *)

Section MutRel.
Variables (l0 l1 : loc).

Definition mutrel (x y : val) : Prop := x = y \/ exists dq v, dp_applies dq x (VMutBor l0 v) /\ y = val_set dq x (VMutBor l1 v).

Lemma mut_updates dq x v : dp_applies dq x (VMutBor l0 v) -> vanilla.symbolic.operations.ValueOperations.val_updates dq x (VMutBor l1 v) (val_set dq x (VMutBor l1 v)).
Proof. intro H; apply val_updates_set; split; [exists (VMutBor l0 v); split; [exact H | reflexivity] | reflexivity]. Qed.

Lemma mutrel_ty x y : mutrel x y -> ty_of x = ty_of y.
Proof. intros [-> | (dq & v & Hd & ->)]; [reflexivity | symmetry; exact (val_set_ty dq x _ (VMutBor l1 v) Hd eq_refl)]. Qed.

Lemma mutrel_step vl vr seg ur : mutrel vl vr -> dp_applies [seg] vr ur -> exists ul, dp_applies [seg] vl ul /\ mutrel ul ur.
Proof.
  intros [-> | (dq & v & Hd & ->)] Hs; [exists ur; split; [exact Hs | left; reflexivity] |].
  destruct dq as [| s0 dq].
  - inversion Hd; subst; simpl in Hs; inversion Hs; subst; match goal with H : dp_applies [] _ _ |- _ => inversion H; subst end.
    exists ur; split; [apply DPUnbor, DPNil | left; reflexivity].
  - destruct (val_updates_child _ _ _ _ _ _ _ (mut_updates _ _ _ Hd) Hs) as (ul & Hul & [[-> Hu] | [_ ->]]).
    + exists ul; split; [exact Hul |]; right; exists dq, v; pose proof (dp_applies_cons_step _ _ _ _ _ Hd Hul) as Hd'.
      split; [exact Hd' |]; apply val_updates_set in Hu as [_ ->]; reflexivity.
    + exists ur; split; [exact Hul | left; reflexivity].
Qed.

Lemma mutrel_bor vl l t : mutrel vl (VShrBor l t) -> vl = VShrBor l t.
Proof.
  intros [-> | (dq & v & Hd & E)]; [reflexivity |].
  destruct dq as [| s0 dq]; [simpl in E; discriminate E |].
  pose proof (mut_updates _ _ _ Hd) as Hu; rewrite <- E in Hu; inversion Hu.
Qed.

Lemma mutrel_loan vl l u : mutrel vl (VShrLoan l u) -> exists u', vl = VShrLoan l u'.
Proof.
  intros [-> | (dq & v & Hd & E)]; [exists u; reflexivity |].
  destruct dq as [| s0 dq]; [simpl in E; discriminate E |].
  pose proof (mut_updates _ _ _ Hd) as Hu; rewrite <- E in Hu; inversion Hu; subst; eexists; reflexivity.
Qed.

Lemma mutrel_notloan vl vr : mutrel vl vr -> (forall l u, vr <> VShrLoan l u) -> forall l u, vl <> VShrLoan l u.
Proof.
  intros [-> | (dq & v & Hd & ->)] Hv l' u' E; [exact (Hv _ _ E) | subst vl].
  destruct dq as [| s0 dq]; inversion Hd; subst; exact (Hv l' _ eq_refl).
Qed.

Lemma mutrel_clean vl vr : mutrel vl vr -> no_bottoms vr -> no_mut_loans vr -> no_bottoms vl /\ no_mut_loans vl.
Proof.
  intros [-> | (dq & v & Hd & ->)] Hb Hm; [split; assumption |].
  pose proof (val_map_applies _ _ _ (fun _ => VMutBor l1 v) Hd) as Hd1.
  assert (Hsub : forall (Rk : val -> Prop), (forall t, ~ Rk (VMutBor l0 t)) -> nob Rk (val_set dq vl (VMutBor l1 v)) -> nob Rk (VMutBor l0 v)).
  { intros Rk HRk Hn d z Hz Rz; inversion Hz as [| | | | | | ? ? ? dp Hz']; subst; [exact (HRk _ Rz) |].
    refine (Hn (dq ++ PiUnbor :: dp) z _ Rz); apply dp_applies_concat; exists (VMutBor l1 v); split; [exact Hd1 | apply DPUnbor; exact Hz']. }
  assert (E : val_set dq (val_set dq vl (VMutBor l1 v)) (VMutBor l0 v) = vl)
    by (unfold val_set; rewrite val_map_comp; exact (val_set_self _ _ _ Hd)).
  split.
  - apply no_bottoms_clean; rewrite <- E; apply (set_nob bt bt_shape dq _ (VMutBor l1 v)); [exact Hd1 | reflexivity | exact (proj1 (no_bottoms_clean _) Hb) |].
    apply Hsub; [intros t' (t & E'); discriminate E' | exact (proj1 (no_bottoms_clean _) Hb)].
  - apply no_mut_loans_nob; rewrite <- E; apply (set_nob mut_loan mut_loan_shape' dq _ (VMutBor l1 v)); [exact Hd1 | reflexivity | exact (proj1 (no_mut_loans_nob _) Hm) |].
    apply Hsub; [intros t' (l & t & E'); discriminate E' | exact (proj1 (no_mut_loans_nob _) Hm)].
Qed.

Lemma mutrel_bot t vr : mutrel (VBot t) vr -> exists t', vr = VBot t'.
Proof. intros [<- | (dq & v & Hd & ->)]; [exists t; reflexivity | inversion Hd]. Qed.

End MutRel.

(** * One lemma per refinement rule *)

Ltac abs_inv Hw r := let Hiw := fresh "Hiw" in let Haw := fresh "Haw" in pose proof Hw as (_ & Hiw & Haw & _ & _);
  split; [exact (le1_abs_locs_wf _ _ r Haw) | exact (le1_ignored_wf _ _ r Hiw)].

Lemma not_top_shift fp : ~ top_frame (fst fp) -> ~ top_frame (fst (afp abs_shift fp)).
Proof. destruct fp as [[n x | i | r i] d]; simpl; [exact (fun H => H) | intros _ (y & E); discriminate E | intros _ (y & E); discriminate E]. Qed.

Definition prepend (a : list region_abs) (Y : state) : state := {| frames := frames Y; anons := anons Y; abs := a ++ abs Y |}.

Lemma write_prepend va d a Y w :
  (forall r i, va <> InAbs r i) -> state_write (va, d) (prepend a Y) w = prepend a (state_write (va, d) Y w).
Proof.
  intro H; destruct Y as [fr an ab]; destruct va as [n x | i | r i]; [| | exfalso; exact (H r i eq_refl)];
    unfold state_write, state_map, prepend; simpl; [destruct (nth_error fr n) | destruct (nth_error an i)]; reflexivity.
Qed.

Lemma get_prepend_nonabs va a Y : (forall r i, va <> InAbs r i) -> state_get_va va (prepend a Y) = state_get_va va Y.
Proof. destruct va as [n x | i | r i]; intro H; [reflexivity | reflexivity | exfalso; exact (H r i eq_refl)]. Qed.

Lemma to_abs_le Y v a : SymbolicSemantics.to_abs v a -> le1 (push_anon v Y) (prepend a Y).
Proof. intro H; rewrite (state_eta Y); exact (LeToAbs _ _ _ _ _ H). Qed.

Lemma shr_case_LeToAbs frame v anons' abs' (a : list region_abs) :
  SymbolicSemantics.to_abs v a ->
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
       ((r < length a /\ exists dq, dp_applies dq v e /\ q = (Inanons 0, dq)) \/ (length a <= r /\ q = (InAbs (r - length a) i, []))))).
  apply (move_case (push_anon v Y) (prepend a Y) AR).
  - intros va q x [[Hna ->] | (r & i & e & -> & Hg & [(Hr & dq & Hd & ->) | (Hr & ->)])] Hg'.
    + exists x; split; [cbn [fst]; rewrite get_va_shift, <- (get_prepend_nonabs _ a Y Hna); exact Hg' | constructor].
    + rewrite Hg in Hg'; injection Hg' as <-; exists v; split; [reflexivity | exact Hd].
    + exists x; split; [| constructor]; rewrite Hg in Hg'; injection Hg' as <-; cbn [fst].
      change (match @nth_error region_abs (a ++ abs') r with Some ab => nth_error ab i | None => None end = Some e) in Hg.
      rewrite nth_error_app2 in Hg by exact Hr; exact Hg.
  - intros va x d l u Hg Hd; destruct va as [n y | j | r i].
    1: exists (Inframes n y, []); left; split; [intros ? ? E; discriminate E | reflexivity].
    1: exists (Inanons (S j), []); left; split; [intros ? ? E; discriminate E | reflexivity].
    destruct (Nat.lt_ge_cases r (length a)) as [Hr | Hr].
    + pose proof Hg as Hg0.
      change (match @nth_error region_abs (a ++ abs') r with Some ab => nth_error ab i | None => None end = Some x) in Hg.
      rewrite nth_error_app1 in Hg by exact Hr.
      destruct (nth_error a r) as [ar |] eqn:Ear; [| discriminate].
      destruct (to_abs_In _ _ x Hta (proj2 (in_concat a x) (ex_intro _ ar (conj (nth_error_In _ _ Ear) (nth_error_In _ _ Hg))))) as [[dq Hdq] | (l0 & t0 & ->)].
      * exists (Inanons 0, dq); right; exists r, i, x; split; [reflexivity | split; [| left; split; [exact Hr | exists dq; split; [exact Hdq | reflexivity]]]].
        exact Hg0.
      * exfalso; inversion Hd; subst; match goal with H : dp_applies _ (VIgnored _) _ |- _ => inversion H end.
    + exists (InAbs (r - length a) i, []); right; exists r, i, x; split; [reflexivity | split; [exact Hg | right; split; [exact Hr | reflexivity]]].
  - intros n y; left; split; [intros ? ? E; discriminate E | reflexivity].
  - intros va q [[_ ->] | (r & i & e & -> & _)] Hna; [destruct va; simpl; intros r i E; [discriminate E | discriminate E | exact (Hna r i E)] | exfalso; exact (Hna r i eq_refl)].
  - intros va q [[_ ->] | (r & i & e & -> & _ & [(_ & dq & _ & ->) | (_ & ->)])] Hnt; simpl;
      [destruct va; simpl; [exact Hnt | intros (y & E); discriminate E | intros (y & E); discriminate E] | intros (y & E); discriminate E | intros (y & E); discriminate E].
  - exact Hab.
  - exact Hig.
  - intros W _.
    assert (E1 : state_write hp (push_anon v Y) W = push_anon v (state_write hp Y W)) by exact (write_shift (Inframes 0 RetVar) [] v Y W).
    rewrite E1, (write_prepend _ _ _ _ _ hp_nonabs); apply rt_step; exact (to_abs_le _ _ _ Hta).
  - intros va q dp l' u A1 B1 W [[Hna ->] | (r & i & e & -> & _)] Hna' _ _ _ HuA HuB _; [| exfalso; exact (Hna' r i eq_refl)].
    apply state_updates_write in HuA as [_ ->]; apply state_updates_write in HuB as [_ ->]; cbn [fst snd app] in *.
    rewrite write_shift, (write_prepend _ _ _ _ _ Hna).
    assert (E1 : forall Z, state_write hp (push_anon v Z) W = push_anon v (state_write hp Z W)) by (intro Z; exact (write_shift (Inframes 0 RetVar) [] v Z W)).
    rewrite E1, (write_prepend _ _ _ _ _ hp_nonabs); apply rt_step; exact (to_abs_le _ _ _ Hta).
  - intros C W _.
    assert (E1 : state_write hp (push_abs C (push_anon v Y)) W = push_anon v (state_write hp (push_abs C Y) W))
      by exact (write_shift (Inframes 0 RetVar) [] v (push_abs C Y) W).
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
  intro Hw; pose proof Hw as (_ & _ & _ & _ & H0); revert Hw.
  assert (Hfnt : ~ top_frame (fst fp)).
  { intros (x & E); destruct fp as [va d]; simpl in E; subst va.
    destruct (top_bot_at _ _ _ _ H0 Hfp) as [_ [t ->]]; apply Hnb; exists [], t; constructor. }
  assert (Hrule : forall g Y W, fp_applies g Y v -> ~ top_frame (fst g) -> le_sharp (state_write hp Y W) (state_write hp (state_write g Y w) W)).
  { intros g Y W Hg Hnt; rewrite (state_write_comm hp g _ _ _ (not_top_disjoint _ Hnt)).
    pose proof (state_map_disjoint_applies _ _ _ _ (fun _ => W) (not_top_disjoint _ Hnt) Hg) as Hg'.
    apply rt_step, (LeToSymbolic g v); try assumption.
    apply state_updates_write; split; [exists v; split; [exact Hg' | reflexivity] | reflexivity]. }
  apply (gen_case ov (state_write fp ov w) (at_root (fun va q => q = (va, []))) symrel).
  - apply gen_root_get; intros va q x -> Hg; destruct fp as [vf df]; pose proof Hfp as [r [Hr Hdr]]; cbn [fst snd] in Hr, Hdr.
    destruct (val_addr_eq_dec va vf) as [-> | Hne].
    + unfold state_write in Hg; rewrite (state_map_get_same _ _ _ _ _ Hr) in Hg; injection Hg as <-.
      exists r; split; [exists r; split; [exact Hr | apply DPNil] |]; right; exists df, v; split; [exact Hdr | split; [split; assumption | reflexivity]].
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
  - intros t vr; apply leafrel_bot; leaf_args.
  - intros l T _ _; exact (Hrule fp ov _ Hfp Hfnt).
  - intros l' T va pre dp q0 ul ur A1 B1 _ [-> ->] Hna Hnt _ _ Hul Hur Rv Hnlr HuA HuB _; cbn [fst snd app] in *.
    apply state_updates_write in HuA as [_ ->]; apply state_updates_write in HuB as [_ ->].
    set (W := VShrBor l' T).
    destruct fp as [vf df]; pose proof Hfp as [r [Hr Hdr]]; cbn [fst snd] in Hr, Hdr, Hfnt.
    assert (Hdisj : fp_disjoint (va, dp) (vf, df) ->
              le_sharp (state_write hp (state_write (va, dp) ov (VShrLoan l' ul)) W)
                       (state_write hp (state_write (va, dp) (state_write (vf, df) ov w) (VShrLoan l' ur)) W)).
    { intro Hdis.
      assert (Eur : ur = ul) by exact (fp_applies_det _ _ _ _ Hur (state_map_disjoint_applies _ _ _ _ _ (fp_disjoint_sym _ _ Hdis) Hul)).
      subst ur; rewrite (state_write_comm (va, dp) (vf, df) _ _ _ Hdis).
      exact (Hrule (vf, df) _ _ (state_map_disjoint_applies _ _ _ _ _ Hdis Hfp) Hfnt). }
    destruct (val_addr_eq_dec va vf) as [<- | Hne]; [| apply Hdisj; intros [[E _] | [E _]]; simpl in E; congruence].
    destruct (dp_cases df dp) as [[s' ->] | [(seg & s' & ->) | Hdis]].
    + destruct s' as [| seg s'].
      * rewrite app_nil_r in *; assert (Eur : ur = w) by exact (fp_applies_det _ _ _ _ Hur (state_write_applies _ _ _ w Hfp)).
        rewrite (fp_applies_det _ _ _ _ Hul Hfp) in *; subst ur.
        assert (Hg : fp_applies (va, df ++ [PiUnloan]) (state_write (va, df) ov (VShrLoan l' v)) v)
          by exact (fp_applies_app (va, df) [PiUnloan] _ _ _ (state_write_applies _ _ _ (VShrLoan l' v) Hfp) (DPUnloan _ _ _ _ (DPNil _))).
        rewrite state_write_write, <- (state_write_write (va, df) ov (VShrLoan l' v) (VShrLoan l' w)).
        change (VShrLoan l' w) with (val_set [PiUnloan] (VShrLoan l' v) w).
        rewrite <- (state_write_nest _ _ _ _ _ _ (state_write_applies _ _ _ (VShrLoan l' v) Hfp)).
        exact (Hrule _ _ _ Hg Hnt).
      * exfalso; destruct Hur as [b0 [Hb0 Hd0]]; cbn [fst snd] in Hb0, Hd0; unfold state_write in Hb0.
        rewrite (state_map_get_same _ _ _ _ _ Hr) in Hb0; injection Hb0 as <-.
        pose proof (val_map_below _ _ _ _ _ _ Hdr Hd0) as Hs; inversion Hs.
    + pose proof (fp_applies_below _ _ _ _ _ _ Hul Hfp) as Hs.
      assert (Eur : ur = val_set (seg :: s') ul w).
      { apply (fp_applies_det _ _ _ _ Hur); unfold state_write; rewrite state_map_app; exact (state_map_applies (va, dp) ov ul _ Hul). }
      subst ur.
      assert (Hg : fp_applies (va, dp ++ PiUnloan :: seg :: s') (state_write (va, dp) ov (VShrLoan l' ul)) v)
        by exact (fp_applies_app (va, dp) (PiUnloan :: seg :: s') _ _ _ (state_write_applies _ _ _ (VShrLoan l' ul) Hul) (DPUnloan _ _ _ _ Hs)).
      rewrite (state_write_nest va dp (seg :: s') _ _ _ Hul), state_write_write.
      rewrite <- (state_write_write _ ov (VShrLoan l' ul) (VShrLoan l' (val_set _ _ _))).
      change (VShrLoan l' (val_set (seg :: s') ul w)) with (val_set (PiUnloan :: seg :: s') (VShrLoan l' ul) w).
      rewrite <- (state_write_nest _ _ _ _ _ _ (state_write_applies _ _ _ (VShrLoan l' ul) Hul)).
      exact (Hrule _ _ _ Hg Hnt).
    + apply Hdisj; intros [[_ P] | [_ P]]; apply Hdis; [right | left]; exact P.
  - intros l T C _ _ _.
    rewrite <- (push_abs_shift_write C ov fp w).
    exact (Hrule (afp abs_shift fp) (push_abs C ov) _ (push_abs_applies _ _ _ _ Hfp) (not_top_shift _ Hfnt)).
Qed.

Lemma bot_of_leaf t : (forall ta tb, t <> TPair ta tb) -> bot_of t = VBot t.
Proof. destruct t; intro H; try reflexivity; exfalso; exact (H _ _ eq_refl). Qed.

Lemma shr_case_LeMoveValue fp ov ob v :
  fp_applies fp ov v -> state_updates fp ov (VBot (ty_of v)) ob -> ~ has_outer_loan v ->
  ~ (fp_inside_region_abs fp \/ fp_inside_borrowed_val fp) -> (forall ta tb, ty_of v <> TPair ta tb) ->
  shr_case' ov (push_anon v ob).
Proof.
  intros Hfp Hup Hol Hin Hnp; apply state_updates_write in Hup as [_ ->].
  set (T := ty_of v).
  assert (Hfa : forall r i, fst fp <> InAbs r i) by (intros r i E; apply Hin; left; exists r, i; exact E).
  assert (Hvl : forall l w, v <> VShrLoan l w) by (intros l w ->; apply Hol; reflexivity).
  intro Hw; pose proof Hw as (_ & _ & _ & _ & H0).
  assert (Htop : top_frame (fst fp) \/ ~ top_frame (fst fp))
    by (destruct fp as [[[| n] x | i | r i] d]; [left; exists x; reflexivity | right; intros (y & E); discriminate E ..]).
  destruct Htop as [(x & Ex) | Hfnt].
  - (* a bottom of the top frame moves: the frame is unchanged *)
    destruct fp as [va d]; simpl in Ex; subst va; destruct (top_bot_at _ _ _ _ H0 Hfp) as [-> [t ->]].
    unfold T; simpl; rewrite (state_write_self _ _ _ Hfp).
    assert (Hb : bot_of t = VBot t) by exact (bot_of_leaf t Hnp).
    revert Hw; apply anon_push_case.
    + intros d l u Hd; inversion Hd.
    + intros Y _; rewrite <- Hb; apply rt_step, LeAnonValue.
    + intro Hw; rewrite <- Hb; abs_inv Hw (LeAnonValue t ov).
  - (* the rule replayed: the left moves the same place *)
    assert (Hrep : forall Y W u, fp_applies fp Y u -> ~ has_outer_loan u -> ty_of u = T ->
              le_sharp (state_write hp Y W) (state_write hp (push_anon u (state_write fp Y (VBot T))) W)).
    { intros Y W u Hu Hou Htu.
      rewrite (hold_shift u), (state_write_comm hp fp _ _ _ (not_top_disjoint _ Hfnt)).
      pose proof (state_map_disjoint_applies _ _ _ _ (fun _ => W) (not_top_disjoint _ Hfnt) Hu) as Hu'.
      rewrite <- Htu; apply rt_step, (LeMoveValue fp _ (state_write fp (state_write hp Y W) (VBot (ty_of u))) u _ Hu'); [| exact Hou | exact Hin | rewrite Htu; exact Hnp | reflexivity].
      apply state_updates_write; split; [exists u; split; [exact Hu' | reflexivity] | reflexivity]. }
    revert Hw.
    set (AR := fun (va : val_addr) (q : full_path) => (va = Inanons 0 /\ q = fp) \/ (exists va', va = anon_shift va' /\ q = (va', []))).
    set (bot := fun u : val => VBot (ty_of u)).
    set (Pb := fun u : val => forall l w, u <> VShrLoan l w).
    assert (Hleaf : forall u seg y, ~ dp_applies [seg] (bot u) y) by (intros u seg y H; inversion H).
    apply (gen_case ov (push_anon v (state_write fp ov (VBot T))) (at_root AR) (leafrel bot Pb)).
    + apply gen_root_get; intros va q x [(-> & ->) | (va' & -> & ->)] Hg.
      * simpl in Hg; injection Hg as <-; exists v; split; [exact Hfp | left; reflexivity].
      * rewrite get_va_shift in Hg; destruct fp as [vf df]; pose proof Hfp as [r [Hr Hdr]]; cbn [fst snd] in Hr, Hdr.
        destruct (val_addr_eq_dec va' vf) as [-> | Hne].
        -- unfold state_write in Hg; rewrite (state_map_get_same _ _ _ _ _ Hr) in Hg; injection Hg as <-.
           exists r; split; [exists r; split; [exact Hr | apply DPNil] |]; right; exists df, v; split; [exact Hdr | split; [exact Hvl | reflexivity]].
        -- unfold state_write in Hg; rewrite (state_map_get_other (vf, df) va' ov _ Hne) in Hg.
           exists x; split; [exists x; split; [exact Hg | apply DPNil] | left; reflexivity].
    + apply gen_root_total; intros va x d l u Hg Hd; destruct (val_addr_eq_dec va (Inanons 0)) as [-> | Hne].
      * exists fp; left; split; reflexivity.
      * destruct (anon_shift_total _ Hne) as [va' ->]; exists (va', []); right; exists va'; split; reflexivity.
    + intros n x; split; [reflexivity | right; exists (Inframes n x); split; reflexivity].
    + intros va pre q [_ [(-> & ->) | (va' & -> & ->)]] Hna; [exact Hfa | intros r i E; apply (Hna r i); simpl in E; subst va'; reflexivity].
    + intros r i pre q [-> Hq]; split; [reflexivity |]; destruct Hq as [(E & _) | (va' & E & ->)];
        [discriminate E | destruct va'; simpl in E; try discriminate E; injection E as E1 E2; subst; eexists _, _; reflexivity].
    + intros va pre q [_ [(-> & ->) | (va' & -> & ->)]] Hnt'; [exact Hfnt | intros (y & E); apply Hnt'; simpl in E; subst va'; exists y; reflexivity].
    + apply leafrel_ty; intro; reflexivity.
    + apply leafrel_step; first [exact Hleaf | intro; reflexivity].
    + apply leafrel_bor; first [exact Hleaf | intro; reflexivity | intros ? ? ? E; discriminate E].
    + apply leafrel_loan; first [exact Hleaf | intro; reflexivity | intros ? ? ? E; discriminate E].
    + apply leafrel_notloan; first [exact Hleaf | intro; reflexivity | intros ? ? ? E; discriminate E | intros u l w Hp; exact (Hp l w)].
    + apply leafrel_clean; first [exact Hleaf | intro; reflexivity | intros ? ? ? E; discriminate E | intros u l w Hp; exact (Hp l w)
                                 | intros u _; left; eexists; reflexivity].
    + intros t vr; apply leafrel_bot; first [exact Hleaf | intro; reflexivity | intros ? ? ? E; discriminate E | intros u t' _ ->; exists t'; reflexivity].
    + intros l T0 _ _; exact (Hrep ov _ v Hfp Hol eq_refl).
    + intros l' T0 va pre dp q0 ul ur A1 B1 _ [-> [(-> & ->) | (va' & -> & ->)]] Hna Hnt Hland Hnbr Hul Hur Rv Hnlr HuA HuB _;
        cbn [app] in Hland, Hur, HuB; set (W := VShrBor l' T0).
      * (* the wrap sits inside the moved value *)
        apply state_updates_write in HuA as [_ ->]; apply state_updates_write in HuB as [_ ->].
        destruct Hland as [(x & E) | (dq1 & dq2 & l0 & u0 & -> & Hlk)]; [discriminate E |].
        apply fp_applies_anon0 in Hlk; destruct (no_outer_loan_path _ _ _ _ Hol Hlk) as (a & b' & ->).
        apply fp_applies_anon0 in Hur.
        pose proof (fp_applies_below _ _ _ _ _ _ Hfp Hul) as Hul'.
        rewrite (dp_applies_det _ _ _ _ Hul' Hur) in *.
        set (v1 := val_set ((a ++ PiUnbor :: b') ++ PiUnloan :: dq2) v (VShrLoan l' ur)).
        assert (Hty1 : ty_of v1 = T) by exact (val_set_ty _ v ur (VShrLoan l' ur) Hur eq_refl).
        assert (Hou1 : ~ has_outer_loan v1).
        { unfold has_outer_loan, v1, val_set; rewrite <- app_assoc; simpl; rewrite outer_below_unbor; exact Hol. }
        destruct fp as [vf df]; cbn [fst snd] in *.
        rewrite (state_write_nest vf df _ ov v (VShrLoan l' ur) Hfp); fold v1.
        rewrite write_anon0.
        replace (state_write (vf, df) ov (VBot T)) with (state_write (vf, df) (state_write (vf, df) ov v1) (VBot T)) by apply state_write_write.
        exact (Hrep _ _ v1 (state_write_applies _ _ _ _ Hfp) Hou1 Hty1).
      * apply state_updates_write in HuA as [_ ->]; apply state_updates_write in HuB as [_ ->]; cbn [fst snd app] in *.
        rewrite write_shift.
        destruct fp as [vf df]; pose proof Hfp as [r [Hr Hdr]]; cbn [fst snd] in Hr, Hdr, Hfnt.
        assert (Hdisj : fp_disjoint (va', dp) (vf, df) ->
                  le_sharp (state_write hp (state_write (va', dp) ov (VShrLoan l' ul)) W)
                           (state_write hp (push_anon v (state_write (va', dp) (state_write (vf, df) ov (VBot T)) (VShrLoan l' ur))) W)).
        { intro Hdis; apply fp_applies_shift in Hur.
          assert (Eur : ur = ul) by exact (fp_applies_det _ _ _ _ Hur (state_map_disjoint_applies _ _ _ _ _ (fp_disjoint_sym _ _ Hdis) Hul)).
          subst ur; rewrite (state_write_comm (va', dp) (vf, df) _ _ _ Hdis).
          exact (Hrep _ _ v (state_map_disjoint_applies _ _ _ _ _ Hdis Hfp) Hol eq_refl). }
        destruct (val_addr_eq_dec va' vf) as [<- | Hne]; [| apply Hdisj; intros [[E _] | [E _]]; simpl in E; congruence].
        apply fp_applies_shift in Hur.
        destruct (dp_cases dp df) as [[s' ->] | [(seg & s' & ->) | Hdis]].
        -- exfalso; apply Hnbr; exists s', T; exact (fp_applies_below _ _ _ _ _ _ Hur (state_write_applies _ _ _ (VBot T) Hfp)).
        -- exfalso; pose proof (fp_applies_below _ _ _ _ _ _ (state_write_applies _ _ _ (VBot T) Hfp) Hur) as Hz; inversion Hz.
        -- apply Hdisj; intros [[_ P] | [_ P]]; apply Hdis; [left | right]; exact P.
    + intros l T0 C _ _ _.
      assert (E : push_abs C (push_anon v (state_write fp ov (VBot T))) = push_anon v (state_write fp (push_abs C ov) (VBot T)))
        by (destruct fp as [vf df]; rewrite (write_push_abs_nonabs _ _ _ _ _ Hfa); reflexivity).
      rewrite E; destruct fp as [vf df].
      exact (Hrep _ _ v (proj2 (fp_push_abs_nonabs _ _ _ _ _ Hfa) Hfp) Hol eq_refl).
Qed.

Lemma shr_case_LeMergeAbs frame anons' abs_tl a0 a1 a :
  SymbolicSemantics.merge_abs a0 a1 a ->
  shr_case' {| frames := frame; anons := anons'; abs := a0 :: a1 :: abs_tl |} {| frames := frame; anons := anons'; abs := a :: abs_tl |}.
Proof.
  intro Hm; apply abs_rule_case.
  - intros e He; apply in_concat in He as (b & [<- | Hb] & Heb); apply in_concat.
    + destruct (merge_abs_In _ _ _ _ Hm Heb) as [H | H]; [exists a0 | exists a1]; split; simpl; auto.
    + exists b; split; [right; right; exact Hb | exact Heb].
  - intros X Y Ef Ea [[Ex Ey] | (C & Ex & Ey)] _ _; rewrite (state_eta X), (state_eta Y), Ef, Ea, Ex, Ey.
    + apply rt_step, LeMergeAbs, Hm.
    + eapply rt_trans; [apply rt_step, LePermAbs, (perm_trans (perm_swap a0 C _) (perm_skip a0 (perm_swap a1 C abs_tl))) |].
      eapply rt_trans; [apply rt_step, LeMergeAbs, Hm |]; apply rt_step, LePermAbs, perm_swap.
  - intro Hw; abs_inv Hw (LeMergeAbs frame anons' abs_tl a0 a1 a Hm).
Qed.

Lemma shr_case_LeReborrowMutBorrow l0 l1 fp v ob0 ob1 :
  ~ state_contains_loc l1 ob0 -> fp_applies fp ob0 (VMutBor l0 v) -> state_updates fp ob0 (VMutBor l1 v) ob1 ->
  shr_case' ob0 (push_anon (VMutBor l0 (VMutLoan l1 (ty_of v))) ob1).
Proof.
  intros Hf Hb Hup; apply state_updates_write in Hup as [_ ->].
  set (Rv := VMutBor l0 (VMutLoan l1 (ty_of v))).
  intro Hw; pose proof Hw as (_ & _ & _ & _ & H0); revert Hw.
  assert (Hfnt : ~ top_frame (fst fp)).
  { intros (x & E); destruct fp as [va d]; simpl in E; subst va; destruct (top_bot_at _ _ _ _ H0 Hb) as [_ [t E]]; discriminate E. }
  assert (Hrep : forall Y fp' v' l T, l <> l1 -> ~ state_contains_loc l1 Y -> ~ top_frame (fst fp') ->
            fp_applies fp' Y (VMutBor l0 v') -> ty_of v' = ty_of v ->
            le_sharp (state_write hp Y (VShrBor l T)) (state_write hp (push_anon Rv (state_write fp' Y (VMutBor l1 v'))) (VShrBor l T))).
  { intros Y fp' v' l T Hl Hl1 Hnt Hv Ht.
    rewrite (write_shift (Inframes 0 RetVar) []), (state_write_comm hp fp' _ _ _ (not_top_disjoint _ Hnt)).
    pose proof (state_map_disjoint_applies _ _ _ _ (fun _ => VShrBor l T) (not_top_disjoint _ Hnt) Hv) as Hv'.
    unfold Rv; rewrite <- Ht; apply rt_step, (LeReborrowMutBorrow l0 l1 fp' v'); [| exact Hv' |].
    - intro Hc; destruct (write_locs _ _ _ _ Hc) as [C | C]; [exact (Hl1 C) | exact (Hl (eq_sym (vcl_shr_bor _ _ _ C)))].
    - apply state_updates_write; split; [exists (VMutBor l0 v'); split; [exact Hv' | reflexivity] | reflexivity]. }
  assert (Hlab : forall l, lab_ok ob0 (push_anon Rv (state_write fp ob0 (VMutBor l1 v))) l -> l <> l1).
  { intros l [[HlA _] | [_ HlB]] ->.
    - inversion HlA as [? ? fp' x Hfx Hx]; subst; inversion Hx; subst; exact (Hf (SCL _ _ _ _ Hfx (IsShrLoan _ _))).
    - apply HlB; refine (SCL _ (Inanons 0, [PiUnbor]) (VMutLoan l1 (ty_of v)) _ _ (IsMutLoan _ _)).
      exists Rv; split; [reflexivity | apply DPUnbor, DPNil]. }
  apply (gen_case ob0 (push_anon Rv (state_write fp ob0 (VMutBor l1 v))) (at_root anon_ar) (mutrel l0 l1)).
  - apply gen_root_get; intros va q x (va' & -> & ->) Hg; rewrite get_va_shift in Hg; destruct fp as [vf df].
    pose proof Hb as [r [Hr Hdr]]; cbn [fst snd] in Hr, Hdr.
    destruct (val_addr_eq_dec va' vf) as [-> | Hne].
    + unfold state_write in Hg; rewrite (state_map_get_same _ _ _ _ _ Hr) in Hg; injection Hg as <-.
      exists r; split; [exists r; split; [exact Hr | apply DPNil] |]; right; exists df, v; split; [exact Hdr | reflexivity].
    + unfold state_write in Hg; rewrite (state_map_get_other (vf, df) va' ob0 _ Hne) in Hg.
      exists x; split; [exists x; split; [exact Hg | apply DPNil] | left; reflexivity].
  - apply gen_root_total; intros va x d l u Hg Hd; destruct (val_addr_eq_dec va (Inanons 0)) as [-> | Hne].
    + simpl in Hg; injection Hg as <-; exfalso.
      inversion Hd as [| | | | | | ? ? ? ? Hd']; subst; inversion Hd'.
    + destruct (anon_shift_total _ Hne) as [va' ->]; exists (va', []), va'; split; reflexivity.
  - intros n x; split; [reflexivity | exists (Inframes n x); split; reflexivity].
  - intros va pre q [_ (va' & -> & ->)] Hna r i E; apply (Hna r i); simpl in E; subst va'; reflexivity.
  - intros r i pre q [-> (va' & E & ->)]; split; [reflexivity |].
    destruct va'; simpl in E; try discriminate E; injection E as E1 E2; subst; eexists _, _; reflexivity.
  - intros va pre q [_ (va' & -> & ->)] Hnt (y & E); apply Hnt; simpl in E; subst va'; exists y; reflexivity.
  - apply mutrel_ty.
  - apply mutrel_step.
  - apply mutrel_bor.
  - apply mutrel_loan.
  - apply mutrel_notloan.
  - apply mutrel_clean.
  - apply mutrel_bot.
  - intros l T Hlb _; exact (Hrep ob0 fp v l T (Hlab l Hlb) Hf Hfnt Hb eq_refl).
  - intros l T va pre dp q0 ul ur A1 B1 Hlb [-> (va' & -> & ->)] _ _ _ _ Hul Hur _ _ HuA HuB _; cbn [fst snd app] in *.
    pose proof (Hlab l Hlb) as Hl.
    apply state_updates_write in HuA as [_ ->]; apply state_updates_write in HuB as [_ ->].
    rewrite write_shift; apply fp_applies_shift in Hur.
    assert (Hl1A1 : ~ state_contains_loc l1 (state_write (va', dp) ob0 (VShrLoan l ul))).
    { intro Hc; destruct (write_locs _ _ _ _ Hc) as [C | C]; [exact (Hf C) |].
      apply vcl_shr_loan in C as [C | C]; [exact (Hl (eq_sym C)) | exact (Hf (fp_applies_locs _ _ _ _ Hul C))]. }
    destruct fp as [vf df]; cbn [fst] in Hfnt.
    assert (Hdisj : fp_disjoint (va', dp) (vf, df) ->
              le_sharp (state_write hp (state_write (va', dp) ob0 (VShrLoan l ul)) (VShrBor l T))
                       (state_write hp (push_anon Rv (state_write (va', dp) (state_write (vf, df) ob0 (VMutBor l1 v)) (VShrLoan l ur))) (VShrBor l T))).
    { intro Hdis.
      assert (Eur : ur = ul) by exact (fp_applies_det _ _ _ _ Hur (state_map_disjoint_applies _ _ _ _ _ (fp_disjoint_sym _ _ Hdis) Hul)).
      subst ur; rewrite (state_write_comm (va', dp) (vf, df) _ _ _ Hdis).
      exact (Hrep _ (vf, df) v l T Hl Hl1A1 Hfnt (state_map_disjoint_applies _ _ _ _ _ Hdis Hb) eq_refl). }
    destruct (val_addr_eq_dec va' vf) as [<- | Hne]; [| apply Hdisj; intros [[E _] | [E _]]; simpl in E; congruence].
    destruct (dp_cases dp df) as [[s' ->] | [(seg & s' & ->) | Hdis]].
    + pose proof (fp_applies_below _ _ _ _ _ _ Hul Hb) as Hs.
      assert (Eur : ur = val_set s' ul (VMutBor l1 v)).
      { apply (fp_applies_det _ _ _ _ Hur); rewrite (state_write_nest _ _ _ _ _ _ Hul); exact (state_write_applies _ _ _ _ Hul). }
      subst ur.
      assert (Hv : fp_applies (va', dp ++ PiUnloan :: s') (state_write (va', dp) ob0 (VShrLoan l ul)) (VMutBor l0 v))
        by exact (fp_applies_app (va', dp) (PiUnloan :: s') _ _ _ (state_write_applies _ _ _ _ Hul) (DPUnloan _ _ _ _ Hs)).
      rewrite (state_write_nest _ _ _ _ _ _ Hul), state_write_write.
      pose proof (Hrep _ (va', dp ++ PiUnloan :: s') v l T Hl Hl1A1 Hfnt Hv eq_refl) as H.
      rewrite (state_write_nest _ _ _ _ _ _ (state_write_applies _ _ _ (VShrLoan l ul) Hul)), state_write_write in H; exact H.
    + pose proof (fp_applies_below _ _ _ _ _ _ Hb Hul) as Hs.
      inversion Hs as [| | | | | | ? ? ? ? Hs']; subst.
      set (v' := val_set s' v (VShrLoan l ul)).
      assert (EA1 : state_write (va', df ++ PiUnbor :: s') ob0 (VShrLoan l ul) = state_write (va', df) ob0 (VMutBor l0 v'))
        by exact (state_write_nest _ _ _ _ _ _ Hb).
      assert (Eur : ur = ul).
      { apply (fp_applies_det _ _ _ _ Hur), (fp_applies_app (va', df) (PiUnbor :: s') _ (VMutBor l1 v)); [exact (state_write_applies _ _ _ _ Hb) | apply DPUnbor, Hs']. }
      subst ur; rewrite EA1 in Hl1A1 |- *.
      rewrite (state_write_nest _ _ _ _ _ _ (state_write_applies _ _ _ (VMutBor l1 v) Hb)), state_write_write.
      pose proof (Hrep _ (va', df) v' l T Hl Hl1A1 Hfnt (state_write_applies _ _ _ _ Hb) (val_set_ty s' v ul (VShrLoan l ul) Hs' eq_refl)) as H.
      rewrite state_write_write in H; exact H.
    + apply Hdisj; intros [[_ P] | [_ P]]; apply Hdis; [left | right]; exact P.
  - intros l T C Hlb HC _.
    pose proof (Hlab l Hlb) as Hl.
    change (push_abs C (push_anon Rv (state_write fp ob0 (VMutBor l1 v)))) with (push_anon Rv (push_abs C (state_write fp ob0 (VMutBor l1 v)))).
    rewrite <- push_abs_shift_write.
    assert (Hl1C : ~ state_contains_loc l1 (push_abs C ob0)).
    { intro Hc; destruct (scl_push_abs _ _ _ Hc) as [C' | (e & Hin & C')]; [exact (Hf C') |].
      destruct (HC _ _ Hin C') as [C'' | C'']; [exact (Hf C'') | exact (Hl (eq_sym C''))]. }
    exact (Hrep _ _ v l T Hl Hl1C (not_top_shift _ Hfnt) (push_abs_applies _ _ _ _ Hb) eq_refl).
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

Lemma insert_clean dq vl vr l v : vanilla.symbolic.operations.ValueOperations.val_updates dq vl v vr -> dp_applies dq vl (VShrLoan l v) ->
  no_bottoms vr -> no_mut_loans vr -> no_bottoms vl /\ no_mut_loans vl.
Proof.
  intros Hvu Hd Hb Hm; apply val_updates_set in Hvu as [_ ->].
  pose proof (val_map_applies _ _ _ (fun _ => v) Hd) as Hu.
  assert (Hl : forall Rk, ~ Rk (VShrLoan l v) -> nob Rk (val_set dq vl v) -> nob Rk (VShrLoan l v)).
  { intros Rk Hk Hn [| s d'] z Hz; inversion Hz; subst; [exact Hk |].
    exact (nob_sub _ _ _ _ Hu Hn _ _ ltac:(eassumption)). }
  split.
  - apply no_bottoms_clean; apply no_bottoms_clean in Hb.
    refine (unset_nob bt bt_shape _ _ _ v Hd eq_refl Hb (Hl _ _ Hb)); intros (t & E); discriminate E.
  - apply no_mut_loans_nob; apply no_mut_loans_nob in Hm.
    refine (unset_nob mut_loan mut_loan_shape' _ _ _ v Hd eq_refl Hm (Hl _ _ Hm)); intros (? & ? & E); discriminate E.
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
  (pil = pi /\ exists dq, fst pi = va /\ d = snd pi ++ dq /\ vanilla.symbolic.operations.ValueOperations.val_updates dq vl v vr /\ dp_applies dq vl (VShrLoan l v)).

Lemma end_A : A = state_write (va, d) B (VShrLoan l v).
Proof. rewrite state_write_write; symmetry; exact (state_write_self _ _ _ Hfp). Qed.

Lemma end_disj pi x : fp_disjoint pi (va, d) -> fp_applies pi B x -> fp_applies pi A x.
Proof. intros H Hx; rewrite end_A; exact (state_map_disjoint_applies _ _ _ _ _ (fp_disjoint_sym _ _ H) Hx). Qed.

Lemma end_above d0 dq y : d = d0 ++ dq -> fp_applies (va, d0) A y ->
  fp_applies (va, d0) B (val_set dq y v) /\ vanilla.symbolic.operations.ValueOperations.val_updates dq y v (val_set dq y v) /\ dp_applies dq y (VShrLoan l v).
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

Lemma end_bor pil vl pi k t :
  fp_applies pil A vl -> fp_applies pi B (VShrBor k t) -> ur_rel pil vl pi (VShrBor k t) ->
  (exists k', vl = VShrBor k' t /\ k' = k) \/
  (exists k0 vl', vl = VShrLoan k0 vl' /\ ur_rel (push_backf PiUnloan pil) vl' pi (VShrBor k t)).
Proof.
  intros _ _ Hr; unfold ur_rel in Hr |- *.
  destruct Hr as [[-> _] | (-> & dq & Ev & Ed & Hvu & Hdq)]; [left; exists k; split; reflexivity |].
  destruct pi as [va' d']; cbn [fst snd] in Ev, Ed; subst va'.
  destruct dq as [| s0 dq]; [| inversion Hvu].
  pose proof (val_updates_nil _ _ _ Hvu) as Er; pose proof (dp_nil_eq _ _ Hdq) as Evl; subst vl.
  right; exists l, v; split; [reflexivity |]; left; split; [exact (eq_sym Er) |]; left; exists [].
  rewrite Ed, !app_nil_r; unfold push_backf, push_back; simpl; split; reflexivity.
Qed.

Lemma end_loan fp0 k u : fp_applies fp0 B (VShrLoan k u) -> forall k', k' = k ->
  exists fpl u', fp_applies fpl A (VShrLoan k' u') /\ ur_rel fpl (VShrLoan k' u') fp0 (VShrLoan k u).
Proof.
  intros H0 k' ->; unfold ur_rel; destruct fp0 as [va0 d0].
  assert (Hdj : fp_disjoint (va0, d0) (va, d) ->
           exists fpl u', fp_applies fpl A (VShrLoan k u') /\ ((VShrLoan k u' = VShrLoan k u /\
             ((exists s, (va0, d0) = (va, d ++ s) /\ fpl = (va, d ++ PiUnloan :: s)) \/ (fpl = (va0, d0) /\ fp_disjoint (va0, d0) (va, d)))) \/
             (fpl = (va0, d0) /\ exists dq, fst (va0, d0) = va /\ d = snd (va0, d0) ++ dq /\ vanilla.symbolic.operations.ValueOperations.val_updates dq (VShrLoan k u') v (VShrLoan k u) /\
               dp_applies dq (VShrLoan k u') (VShrLoan l v)))).
  { intro Hd; exists (va0, d0), u; split; [exact (end_disj _ _ Hd H0) | left; split; [reflexivity | right; split; [reflexivity | exact Hd]]]. }
  destruct (val_addr_eq_dec va0 va) as [-> | Hne]; [| apply Hdj; intros [[E _] | [E _]]; simpl in E; congruence].
  destruct (dp_cases d d0) as [[s ->] | [(seg & s & Ed) | Hdd]].
  - pose proof (fp_applies_below _ _ _ _ _ _ (state_write_applies _ _ _ v Hfp) H0) as Hs.
    destruct s as [| s0 s]; [inversion Hs; subst; exfalso; exact (Hnl _ _ eq_refl) |].
    exists (va, d ++ PiUnloan :: s0 :: s), u; split.
    + exact (fp_applies_app (va, d) (PiUnloan :: s0 :: s) _ _ _ Hfp (DPUnloan _ _ _ _ Hs)).
    + left; split; [reflexivity | left; exists (s0 :: s); split; reflexivity].
  - pose proof Hfp as Hf; rewrite Ed in Hf; destruct Hf as [r [Hr Hdr]]; cbn [fst snd] in Hr, Hdr.
    apply dp_applies_concat in Hdr as (y & Hy & _).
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
    - pose proof Hfp as [bl [Hbl _]]; cbn [fst] in Hbl; rewrite <- E in Hbl.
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
  - exact end_bor.
  - exact end_loan.
  - exact Hpa.
  - exists bigv; split; [exact Hg | constructor].
  - exists bl; split; [exact Hgl | constructor].
  - exact Hrel0.
  - exists pil', vl'; split; [exists bl; split; [exact Hgl | split; [exact Hpal | exact Hfpl]] | exact (Hrel _ Hv)].
Qed.

Lemma end_case : ~ fp_inside_region_abs (va, d) -> fp_inside_shared_loan (va, d) -> ~ state_contains_loc l B -> shr_case' A B.
Proof.
  intros Hna Hin Hnc Hw p lr B' Hs Hfresh; pose proof Hw as (Hlw & _ & _ & _ & H0).
  assert (Hna' : forall r i, va <> InAbs r i) by (intros r i E; apply Hna; exists r, i; exact E).
  assert (Hnt : ~ top_frame va) by (intros (x & ->); exact (top_noshr _ x d l v H0 Hfp)).
  assert (HlA : state_contains_loc l A) by exact (SCL _ _ _ _ Hfp (IsShrLoan _ _)).
  assert (HvB : fp_applies (va, d) B v) by exact (state_write_applies _ _ _ _ Hfp).
  assert (H0B : top_bots B) by exact (top_bots_wrap _ _ _ _ H0 Hfp Hnt).
  assert (Hlbl : forall P u k, fp_applies P B u -> k <> l -> ~ state_contains_loc l (state_write P B (VShrLoan k u))).
  { intros P u k Hu Hk Hc; destruct (write_locs _ _ _ _ Hc) as [C | C]; [exact (Hnc C) |].
    apply vcl_shr_loan in C as [C | C]; [exact (Hk (eq_sym C)) | exact (Hnc (fp_applies_locs _ _ _ _ Hu C))]. }
  assert (Hend : forall A1 B1 fp1 w1 k T, fp_applies fp1 A1 (VShrLoan l w1) -> B1 = state_write fp1 A1 w1 ->
            fp_inside_shared_loan fp1 -> ~ fp_inside_region_abs fp1 -> ~ top_frame (fst fp1) ->
            ~ state_contains_loc l B1 -> k <> l ->
            le_sharp (state_write hp A1 (VShrBor k T)) (state_write hp B1 (VShrBor k T))).
  { intros A1 B1 fp1 w1 k T H1 -> Hi1 Ha1 Ht1 Hc1 Hk.
    pose proof (state_map_disjoint_applies _ _ _ _ (fun _ => VShrBor k T) (not_top_disjoint fp1 Ht1) H1) as H1'.
    apply rt_step, (LeEndSharedLoan _ _ fp1 l w1).
    - right; exact Hi1.
    - apply GiveBackInPlace; [exact Ha1 | exact H1' |].
      apply state_updates_write; split; [exists (VShrLoan l w1); split; [exact H1' | reflexivity] |].
      exact (state_write_comm _ _ _ _ _ (not_top_disjoint fp1 Ht1)).
    - intro Hc; destruct (write_locs _ _ _ _ Hc) as [C | C]; [exact (Hc1 C) | apply vcl_shr_bor in C; exact (Hk (eq_sym C))]. }
  destruct Hs as (pi & vr & om & Hr & Hnb & Hnm & Hsb & ->).
  destruct (end_read _ _ _ (loans_wf_not_nested _ Hlw) Hr) as (pil & vl & Hrl & Hrel).
  pose proof Hrl as (bg & Hgl & Hpal & Hvl); pose proof Hr as (bg' & _ & _ & Hv).
  assert (Hcl : no_bottoms vl /\ no_mut_loans vl /\ ty_of vl = ty_of vr).
  { destruct Hrel as [[-> _] | (_ & dq & _ & _ & Hvu & Hdq)]; [split; [exact Hnb | split; [exact Hnm | reflexivity]] |].
    destruct (insert_clean _ _ _ _ _ Hvu Hdq Hnb Hnm) as [H1 H2]; split; [exact H1 | split; [exact H2 | symmetry; exact (vanilla.symbolic.operations.ValueOperations.val_updates_ty _ _ _ _ Hvu)]]. }
  destruct Hcl as (Hnbl & Hnml & Ety).
  inversion Hsb as [pi0 l0 v0 o0 | pi0 v0 l0 o0 o1 Hnap Hnlr Hfr Hu | pi0 v0 l0 o0 r i dp2 lk vk Ea Hnlr Hfr Ed Hlk]; subst.
  - (* the right reuses a loan: so does the left *)
    assert (Hvl' : exists u', vl = VShrLoan lr u').
    { destruct Hrel as [[-> _] | (_ & dq & _ & _ & Hvu & _)]; [exists v0; reflexivity |].
      destruct dq as [| s0 dq]; [exfalso; exact (Hnl lr v0 (eq_sym (val_updates_nil _ _ _ Hvu))) |].
      exact (val_updates_loan_in _ _ _ _ _ _ Hvu). }
    destruct Hvl' as [u' ->].
    assert (Hlr : lr <> l) by (intros ->; exact (Hnc (SCL _ _ _ _ Hv (IsShrLoan _ _)))).
    exists lr, (state_write hp A (VShrBor lr (ty_of (VShrLoan lr u')))); split.
    + exists pil, (VShrLoan lr u'), A; split; [exact Hrl |]; split; [exact Hnbl |]; split; [exact Hnml |]; split; [apply ShrBorrowReuse | reflexivity].
    + rewrite Ety; exact (Hend A B (va, d) v lr _ Hfp eq_refl Hin Hna Hnt Hnc Hlr).
  - (* the right wraps *)
    apply state_updates_write in Hu as [_ ->].
    assert (HlrA : ~ state_contains_loc lr A) by exact (Hfresh Hfr).
    assert (Hlr : lr <> l) by (intros ->; exact (HlrA HlA)).
    pose proof (Hlbl _ _ _ Hv Hlr) as HB1.
    destruct Hrel as [[<- [(s & -> & ->) | (-> & Hdis)]] | (-> & dq & Ev & Ed & Hvu & Hdq)].
    + (* at or below the ended loan *)
      destruct s as [| s0 s].
      * exfalso; destruct (read1_unloan_end _ _ _ _ Hrl (ex_intro _ d eq_refl)) as (k & u & E); exact (Hnlr k u E).
      * set (X := VShrLoan lr vl).
        set (w1 := val_set (s0 :: s) v X).
        assert (EA1 : state_write (va, d ++ PiUnloan :: s0 :: s) A X = state_write (va, d) A (VShrLoan l w1))
          by exact (state_write_nest _ _ _ _ _ _ Hfp).
        assert (EB1 : state_write (va, d ++ s0 :: s) B X = state_write (va, d) A w1)
          by (rewrite (state_write_nest _ _ _ _ _ _ HvB), state_write_write; reflexivity).
        exists lr, (state_write hp (state_write (va, d ++ PiUnloan :: s0 :: s) A X) (VShrBor lr (ty_of vl))); split.
        -- exists (va, d ++ PiUnloan :: s0 :: s), vl, (state_write (va, d ++ PiUnloan :: s0 :: s) A X).
           split; [exact Hrl |]; split; [exact Hnbl |]; split; [exact Hnml |]; split; [| reflexivity].
           apply ShrBorrowWrap; [exact Hna' | exact Hnlr | exact HlrA |].
           apply state_updates_write; split; [exists vl; split; [exact Hvl | reflexivity] | reflexivity].
        -- refine (Hend _ (state_write (va, d ++ s0 :: s) B X) (va, d) w1 lr (ty_of vl) _ _ Hin Hna Hnt HB1 Hlr).
           ++ rewrite EA1; exact (state_write_applies _ _ _ _ Hfp).
           ++ rewrite EB1, EA1, state_write_write; reflexivity.
    + (* away from the ended loan *)
      set (X := VShrLoan lr vl).
      exists lr, (state_write hp (state_write pi A X) (VShrBor lr (ty_of vl))); split.
      * exists pi, vl, (state_write pi A X); split; [exact Hrl |]; split; [exact Hnbl |]; split; [exact Hnml |]; split; [| reflexivity].
        apply ShrBorrowWrap; [exact Hnap | exact Hnlr | exact HlrA |].
        apply state_updates_write; split; [exists vl; split; [exact Hvl | reflexivity] | reflexivity].
      * refine (Hend (state_write pi A X) (state_write pi B X) (va, d) v lr (ty_of vl) _ _ Hin Hna Hnt HB1 Hlr).
        -- exact (state_map_disjoint_applies _ _ _ _ _ Hdis Hfp).
        -- unfold state_write; apply state_map_comm; exact Hdis.
    + destruct pi as [va' d']; cbn [fst snd] in Ev, Ed; subst va'.
      destruct dq as [| s0 dq].
      * (* the right wraps [v] itself: the left reuses [l], renamed *)
        pose proof (val_updates_nil _ _ _ Hvu) as Er; pose proof (dp_nil_eq _ _ Hdq) as Evl; subst vr vl.
        rewrite app_nil_r in Ed; subst d'.
        set (W := VShrBor l (ty_of (VShrLoan l v))).
        exists l, (state_write hp A W); split.
        -- exists (va, d), (VShrLoan l v), A; split; [exact Hrl |]; split; [exact Hnbl |]; split; [exact Hnml |]; split; [apply ShrBorrowReuse | reflexivity].
        -- assert (Erl : ren l lr l = lr) by (unfold ren; rewrite Nat.eqb_refl; reflexivity).
           assert (Hrv : relabel_val l lr v = v)
             by (apply relabel_val_absent; intro C; [exact (Hnc (fp_applies_locs _ _ _ _ HvB C)) | exact (Hfr (fp_applies_locs _ _ _ _ HvB C))]).
           assert (E : relabel_state l lr (state_write hp A W) =
                       state_write hp (state_write (va, d) B (VShrLoan lr v)) (VShrBor lr (ty_of v))).
           { rewrite state_write_relabel; f_equal.
             - rewrite end_A at 1; rewrite state_write_relabel, (relabel_state_absent _ _ _ Hnc Hfr); cbn [relabel_val]; rewrite Erl, Hrv; reflexivity.
             - unfold W; simpl; rewrite Erl; reflexivity. }
           rewrite <- E; apply rt_step, LeRename.
           ++ left; refine (SCSL _ _ (va, d) _ _ (IsShrLoan_ _ _)); exact (state_map_disjoint_applies _ _ _ _ _ (not_top_disjoint (va, d) Hnt) Hfp).
           ++ intro Hc; destruct (write_locs _ _ _ _ Hc) as [C | C]; [exact (HlrA C) | apply vcl_shr_bor in C; exact (Hlr C)].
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
        exists lr, (state_write hp (state_write (va, d') A X) (VShrBor lr (ty_of vl))); split.
        -- exists (va, d'), vl, (state_write (va, d') A X); split; [exact Hrl |]; split; [exact Hnbl |]; split; [exact Hnml |]; split; [| reflexivity].
           apply ShrBorrowWrap; [exact Hna' | exact Hvl1 | exact HlrA |].
           apply state_updates_write; split; [exists vl; split; [exact Hvl | reflexivity] | reflexivity].
        -- rewrite Ety.
           refine (Hend _ _ (va, d' ++ PiUnloan :: s0 :: dq) v lr (ty_of vr) HA1 EB1 _ Hna Hnt HB1 Hlr).
           apply in_or_app; right; left; reflexivity.
  - (* the right mints through an abstraction: so does the left *)
    destruct pi as [va0 d0]; cbn [fst snd] in Ea, Ed, Hlk |- *; subst va0 d0.
    destruct Hrel as [[<- [(s & E & ->) | (-> & Hdis)]] | (-> & dq & Ev & _)];
      [injection E as E _; exfalso; exact (Hna' r i (eq_sym E)) | | exfalso; exact (Hna' r i (eq_sym Ev))].
    assert (HlkA : fp_applies (InAbs r i, []) A (VShrLoan lk vk)).
    { apply end_disj; [intros [[E _] | [E _]]; simpl in E; [exact (Hna' r i (eq_sym E)) | exact (Hna' r i E)] | exact Hlk]. }
    set (Cl := [VShrBor lk (ty_of vk); VShrLoan lr (sym_of (ty_of vl))]).
    assert (HlrA : ~ state_contains_loc lr A) by exact (Hfresh Hfr).
    assert (Hlr : lr <> l) by (intros ->; exact (HlrA HlA)).
    exists lr, (state_write hp (push_abs Cl A) (VShrBor lr (ty_of vl))); split.
    + exists (InAbs r i, PiUnloan :: dp2), vl, (push_abs Cl A).
      split; [exact Hrl |]; split; [exact Hnbl |]; split; [exact Hnml |]; split; [| reflexivity].
      exact (ShrBorrowAbs (InAbs r i, PiUnloan :: dp2) vl lr A r i dp2 lk vk eq_refl Hnlr HlrA eq_refl HlkA).
    + refine (Hend (push_abs Cl A) (push_abs Cl B) (va, d) v lr (ty_of vl) _ _ Hin Hna Hnt _ Hlr).
      * exact (proj2 (fp_push_abs_nonabs _ _ _ A _ Hna') Hfp).
      * exact (eq_sym (write_push_abs_nonabs va d Cl A v Hna')).
      * intro Hc; destruct (scl_push_abs _ _ _ Hc) as [C | (e & He & C)]; [exact (Hnc C) |].
        destruct He as [<- | [<- | []]].
        -- apply vcl_shr_bor in C; subst lk; exact (Hnc (SCL _ _ _ _ Hlk (IsShrLoan _ _))).
        -- apply vcl_shr_loan in C as [C | C]; [exact (Hlr (eq_sym C)) | exact (sym_of_no_locs _ _ C)].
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

Definition abs_unshift (va : val_addr) : val_addr := match va with InAbs (S r) i => InAbs r i | _ => va end.

Section CopyRead.
Variables (n : nat) (l0 l1 : loc) (v : val) (A O : state) (fps : list full_path) (fp0 : full_path).
Hypothesis Hl1 : ~ state_contains_loc l1 A.
Hypothesis Hnml : no_mut_loans v.
Hypothesis Hnbv : no_borrows v.
Hypothesis Hrv : replace_values_at fps (repeat (VShrBor l0 (ty_of v)) n) (repeat (VShrBor l1 (ty_of v)) n) A O.
Hypothesis Hfp0 : fp_applies fp0 A (VShrLoan l0 v).
Local Notation B := (push_abs [VShrBor l0 (ty_of v); VShrLoan l1 (strip_outer_loans v)] O).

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
  intros Hn Hy; apply (rva_RB _ _ _ _ _ _ _ (fun E : l0 = l1 => Hl1 (eq_ind l0 (fun x => state_contains_loc x A) (SCL _ _ _ _ Hfp0 (IsShrLoan _ _)) l1 E)) Hrv).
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
              push_backf seg' (InAbs 0 1, PiUnloan :: strip_unloans dq) = (InAbs 0 1, PiUnloan :: strip_unloans (dq ++ [seg'])) /\
                push_backf seg' (fst fp0, snd fp0 ++ PiUnloan :: dq) = (fst fp0, snd fp0 ++ PiUnloan :: (dq ++ [seg'])) /\
                dp_applies (dq ++ [seg']) v ul)
      by (intros seg' ul Hs Hu; exact (conj (push_strip dq seg' Hs) (conj (push_in fp0 dq seg') (dp_applies_app _ _ _ _ _ Hdq Hu)))).
    pose proof (no_borrows_dp _ _ _ Hdq Hnbv) as Hnbl.
    destruct vl as [| t0 | a b | a t0 | t0 a | t0 | k t0 | k x | k x | k t0 | t0]; simpl in Hd.
    1,2,6,11: inversion Hd.
    + inversion Hd; subst; match goal with H : dp_applies [] _ _ |- _ => inversion H; subst end;
        [destruct (Hgo (PiProj 0) a ltac:(discriminate) ltac:(constructor; constructor)) as (E1 & E2 & E3)
        | destruct (Hgo (PiProj 1) b ltac:(discriminate) ltac:(constructor; constructor)) as (E1 & E2 & E3)];
        left; eexists; (split; [constructor; constructor |]); right; right; eexists; rewrite E1, E2; repeat split; eassumption.
    + inversion Hd; subst; match goal with H : dp_applies [] _ _ |- _ => inversion H; subst end.
      destruct (Hgo (PiProj 0) a ltac:(discriminate) ltac:(constructor; constructor)) as (E1 & E2 & E3).
      left; eexists; (split; [constructor; constructor |]); right; right; eexists; rewrite E1, E2; repeat split; eassumption.
    + inversion Hd; subst; match goal with H : dp_applies [] _ _ |- _ => inversion H; subst end.
      destruct (Hgo (PiProj 1) a ltac:(discriminate) ltac:(constructor; constructor)) as (E1 & E2 & E3).
      left; eexists; (split; [constructor; constructor |]); right; right; eexists; rewrite E1, E2; repeat split; eassumption.
    + exfalso; apply Hnml; exists dq, k, t0; exact Hdq.
    + right; exists k, x; split; [reflexivity |]; right; right; exists (dq ++ [PiUnloan]).
      rewrite strip_unloan; unfold push_backf, push_back; simpl; rewrite <- app_assoc.
      split; [reflexivity | split; [reflexivity | split; [exact (dp_applies_app _ _ _ _ _ Hdq (DPUnloan _ _ _ _ (DPNil _))) | reflexivity]]].
    + exfalso; apply (proj1 Hnbl); exists [], k, x; constructor.
    + exfalso; apply (proj2 Hnbl); exists [], k, t0; constructor.
Qed.

Definition cr_lab (l' l : loc) : Prop := (l <> l1 /\ l' = l) \/ (l = l1 /\ l' = l0).

Lemma cr_bor pil vl pi l t :
  fp_applies pil A vl -> fp_applies pi B (VShrBor l t) -> cr_rel pil vl pi (VShrBor l t) ->
  (exists l', vl = VShrBor l' t /\ cr_lab l' l) \/
  (exists k vl', vl = VShrLoan k vl' /\ cr_rel (push_backf PiUnloan pil) vl' pi (VShrBor l t)).
Proof.
  intros Hpil _ Hr; left; destruct Hr as [(_ & _ & HR) | [(_ & _ & _ & E) | (dq & _ & _ & Hdq & E)]];
    [| discriminate E | exfalso; exact (strip_outer_loans_not_shrbor vl l t (no_mut_loans_sub _ _ _ Hdq Hnml) (no_borrows_dp _ _ _ Hdq Hnbv) (eq_sym E))].
  inversion HR; subst.
  - exists l; split; [reflexivity | left; split; [| reflexivity]]; intros ->; exact (Hl1 (SCL _ _ _ _ Hpil (IsShrBor _ _))).
  - exists l0; split; [reflexivity | right; split; reflexivity].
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
  - exfalso; inversion Hd.
  - inversion Hd; subst.
    + destruct HL as [[Hl _] | [_ ->]]; [exfalso; exact (Hl eq_refl) |].
      exists fp0, v; split; [exact Hfp0 | right; left; repeat split].
    + exfalso; eapply (strip_outer_loans_no_loans v); [exact Hnml | exact Hnbv | eassumption].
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

(** * Retargeted borrows under other writes

    A shared borrow is a leaf, so two borrows of different labels never
    nest, and a run of retargetings is rebuilt from its writes alone. *)

Lemma rva_cons l0 l1 t fps n X Y fp :
  l0 <> l1 -> replace_values_at fps (repeat (VShrBor l0 t) n) (repeat (VShrBor l1 t) n) X Y -> fp_applies fp Y (VShrBor l0 t) ->
  replace_values_at (fp :: fps) (repeat (VShrBor l0 t) (S n)) (repeat (VShrBor l1 t) (S n)) X (state_write fp Y (VShrBor l1 t)).
Proof.
  intros Hne H Hf; apply (ReplaceValsAtCons _ _ _ _ _ _ _ Y); [exact H | exact Hf |].
  apply state_updates_write; split; [exists (VShrBor l0 t); split; [exact Hf | reflexivity] | reflexivity].
Qed.

Lemma rva_transport l0 l1 t (P : state -> Prop) (F : state -> state) fps n X X' :
  l0 <> l1 -> P X ->
  (forall Y fp, P Y -> fp_applies fp Y (VShrBor l0 t) ->
     P (state_write fp Y (VShrBor l1 t)) /\ exists fp', fp_applies fp' (F Y) (VShrBor l0 t) /\ F (state_write fp Y (VShrBor l1 t)) = state_write fp' (F Y) (VShrBor l1 t)) ->
  replace_values_at fps (repeat (VShrBor l0 t) n) (repeat (VShrBor l1 t) n) X X' ->
  P X' /\ exists fps', replace_values_at fps' (repeat (VShrBor l0 t) n) (repeat (VShrBor l1 t) n) (F X) (F X').
Proof.
  intros Hne HP HF H; remember (repeat (VShrBor l0 t) n) as olds eqn:Eo; remember (repeat (VShrBor l1 t) n) as news eqn:En.
  revert n Eo En; induction H as [o | fps vals vals' fp val val' o o1 o2 Hr IH Hfa Hup]; intros n Eo En.
  - split; [exact HP | exists []; subst; destruct n; [constructor | discriminate]].
  - destruct n as [| n]; [discriminate Eo |]; simpl in Eo, En; injection Eo as -> Eo; injection En as -> En.
    destruct (IH HP n Eo En) as [HP1 (fps' & Hr')].
    apply state_updates_write in Hup as [_ ->].
    destruct (HF _ _ HP1 Hfa) as [HP2 (fp' & Hfa' & EF)].
    subst; split; [exact HP2 | exists (fp' :: fps'); rewrite EF; exact (rva_cons _ _ _ _ _ _ _ _ Hne Hr' Hfa')].
Qed.

Lemma bor_not_top Y fp l t : top_bots Y -> fp_applies fp Y (VShrBor l t) -> ~ top_frame (fst fp).
Proof. intros H Hf (x & E); destruct fp as [va d]; simpl in E; subst va; destruct (top_bot_at _ _ _ _ H Hf) as [_ [t' E]]; discriminate E. Qed.

Lemma rva_hp l0 l1 t fps n X X' W :
  l0 <> l1 -> top_bots X -> replace_values_at fps (repeat (VShrBor l0 t) n) (repeat (VShrBor l1 t) n) X X' ->
  exists fps', replace_values_at fps' (repeat (VShrBor l0 t) n) (repeat (VShrBor l1 t) n) (state_write hp X W) (state_write hp X' W).
Proof.
  intros Hne H0 H; refine (proj2 (rva_transport l0 l1 t top_bots (fun Y => state_write hp Y W) _ _ _ _ Hne H0 _ H)).
  intros Y fp HY Hf; pose proof (bor_not_top _ _ _ _ HY Hf) as Hn.
  split; [exact (top_bots_wrap _ _ _ _ HY Hf Hn) |].
  exists fp; split; [exact (state_map_disjoint_applies _ _ _ _ _ (not_top_disjoint _ Hn) Hf) |].
  exact (state_write_comm _ _ _ _ _ (not_top_disjoint _ Hn)).
Qed.

Lemma rva_push_abs C l0 l1 t fps n X X' :
  l0 <> l1 -> replace_values_at fps (repeat (VShrBor l0 t) n) (repeat (VShrBor l1 t) n) X X' ->
  exists fps', replace_values_at fps' (repeat (VShrBor l0 t) n) (repeat (VShrBor l1 t) n) (push_abs C X) (push_abs C X').
Proof.
  intros Hne H; refine (proj2 (rva_transport l0 l1 t (fun _ => True) (push_abs C) _ _ _ _ Hne I _ H)).
  intros Y fp _ Hf; split; [exact I |]; exists (afp abs_shift fp); split; [exact (push_abs_applies _ _ _ _ Hf) |].
  symmetry; apply push_abs_shift_write.
Qed.

Definition wrapf (lw : loc) (u : val) : val := VShrLoan lw u.

Lemma rva_wrap pi lw l0 l1 t fps n X X' :
  l0 <> l1 -> (exists u, fp_applies pi X u) -> replace_values_at fps (repeat (VShrBor l0 t) n) (repeat (VShrBor l1 t) n) X X' ->
  exists fps', replace_values_at fps' (repeat (VShrBor l0 t) n) (repeat (VShrBor l1 t) n) (state_map pi (wrapf lw) X) (state_map pi (wrapf lw) X').
Proof.
  intros Hne HX H; refine (proj2 (rva_transport l0 l1 t (fun Y => exists u, fp_applies pi Y u) (state_map pi (wrapf lw)) _ _ _ _ Hne HX _ H)).
  intros Y [va d] [u Hu] Hf; destruct pi as [vp dp].
  assert (Hdj : fp_disjoint (va, d) (vp, dp) ->
           (exists u, fp_applies (vp, dp) (state_write (va, d) Y (VShrBor l1 t)) u) /\
           exists fp', fp_applies fp' (state_map (vp, dp) (wrapf lw) Y) (VShrBor l0 t) /\
             state_map (vp, dp) (wrapf lw) (state_write (va, d) Y (VShrBor l1 t)) = state_write fp' (state_map (vp, dp) (wrapf lw) Y) (VShrBor l1 t)).
  { intro Hd; split; [exists u; exact (state_map_disjoint_applies _ _ _ _ _ Hd Hu) |].
    exists (va, d); split; [exact (state_map_disjoint_applies _ _ _ _ _ (fp_disjoint_sym _ _ Hd) Hf) |].
    unfold state_write; apply state_map_comm; exact (fp_disjoint_sym _ _ Hd). }
  destruct (val_addr_eq_dec va vp) as [<- | Hva]; [| apply Hdj; intros [[E _] | [E _]]; simpl in E; congruence].
  destruct (dp_cases dp d) as [[s ->] | [(seg & s & ->) | Hdis]].
  - split; [exists (val_map s (fun _ => VShrBor l1 t) u); unfold state_write; rewrite state_map_app; exact (state_map_applies _ _ _ _ Hu) |].
    exists (va, dp ++ PiUnloan :: s); split.
    + exact (fp_applies_app (va, dp) (PiUnloan :: s) _ _ _ (state_map_applies _ _ _ (wrapf lw) Hu) (DPUnloan _ _ _ _ (fp_applies_below _ _ _ _ _ _ Hu Hf))).
    + unfold state_write; rewrite !state_map_app, !state_map_comp; reflexivity.
  - exfalso; pose proof (fp_applies_below _ _ _ _ _ _ Hf Hu) as Hs; inversion Hs.
  - apply Hdj; intros [[_ P] | [_ P]]; apply Hdis; [right | left]; exact P.
Qed.

Lemma strip_outer_loans_wrap s v u lw : dp_applies s v u -> no_borrows v -> strip_outer_loans (val_map s (wrapf lw) v) = strip_outer_loans v.
Proof.
  induction 1 as [v | v0 v1 v dp Hv IH | v0 v1 v dp Hv IH | v0 v tt dp Hv IH | v0 v tt dp Hv IH | v0 v l dp Hv IH
                 | v0 v l dp Hv IH]; intro Hn; simpl; try reflexivity.
  - rewrite IH; [reflexivity | exact (no_borrows_dp _ _ _ (DPPair0 _ _ _ _ (DPNil _)) Hn)].
  - rewrite IH; [reflexivity | exact (no_borrows_dp _ _ _ (DPPair1 _ _ _ _ (DPNil _)) Hn)].
  - rewrite IH; [reflexivity | exact (no_borrows_dp _ _ _ (DPLeft _ _ _ _ (DPNil _)) Hn)].
  - rewrite IH; [reflexivity | exact (no_borrows_dp _ _ _ (DPRight _ _ _ _ (DPNil _)) Hn)].
  - exact (IH (no_borrows_dp _ _ _ (DPUnloan _ _ _ _ (DPNil _)) Hn)).
  - exfalso; apply (proj1 Hn); exists [], l, v0; constructor.
Qed.

Lemma loan_clean l u : no_bottoms u -> no_mut_loans u -> no_borrows u ->
  no_bottoms (VShrLoan l u) /\ no_mut_loans (VShrLoan l u) /\ no_borrows (VShrLoan l u).
Proof.
  intros Hb Hm [Hmb Hsb]; split; [| split; [| split]].
  - intros (dq & t & Hd); inversion Hd; subst; apply Hb; do 2 eexists; eassumption.
  - intros (dq & k & t & Hd); inversion Hd; subst; apply Hm; do 3 eexists; eassumption.
  - intros (dq & k & x & Hd); inversion Hd; subst; apply Hmb; do 3 eexists; eassumption.
  - intros (dq & k & t & Hd); inversion Hd; subst; apply Hsb; do 3 eexists; eassumption.
Qed.

(** The loan [l0] after the left wraps a value: moved below the wrap, or
    holding the wrap, which [strip_outer_loans] erases. *)
Lemma wrap_loan pi lw u o fp0 l0 v :
  fp_applies pi o u -> fp_applies fp0 o (VShrLoan l0 v) -> no_bottoms v -> no_mut_loans v -> no_borrows v ->
  exists fp1 v', fp_applies fp1 (state_map pi (wrapf lw) o) (VShrLoan l0 v') /\ fst fp1 = fst fp0 /\ ty_of v' = ty_of v /\
    strip_outer_loans v' = strip_outer_loans v /\ no_bottoms v' /\ no_mut_loans v' /\ no_borrows v'.
Proof.
  destruct pi as [va d], fp0 as [va0 d0]; intros Hu Hf Hnb Hnm Hnbor.
  assert (Hsame : fp_disjoint (va0, d0) (va, d) ->
           exists fp1 v', fp_applies fp1 (state_map (va, d) (wrapf lw) o) (VShrLoan l0 v') /\ fst fp1 = fst (va0, d0) /\ ty_of v' = ty_of v /\
             strip_outer_loans v' = strip_outer_loans v /\ no_bottoms v' /\ no_mut_loans v' /\ no_borrows v').
  { intro Hd; exists (va0, d0), v; split; [exact (state_map_disjoint_applies _ _ _ _ _ (fp_disjoint_sym _ _ Hd) Hf) |].
    split; [reflexivity | split; [reflexivity | split; [reflexivity | split; [exact Hnb | split; [exact Hnm | exact Hnbor]]]]]. }
  destruct (val_addr_eq_dec va0 va) as [-> | Hne]; [| apply Hsame; intros [[E _] | [E _]]; simpl in E; congruence].
  destruct (dp_cases d d0) as [[s ->] | [(seg & s & ->) | Hdis]].
  - exists (va, d ++ PiUnloan :: s), v; split; [| split; [reflexivity | split; [reflexivity | split; [reflexivity | split; [exact Hnb | split; [exact Hnm | exact Hnbor]]]]]].
    exact (fp_applies_app (va, d) (PiUnloan :: s) _ _ _ (state_map_applies _ _ _ (wrapf lw) Hu) (DPUnloan _ _ _ _ (fp_applies_below _ _ _ _ _ _ Hu Hf))).
  - pose proof (fp_applies_below _ _ _ _ _ _ Hf Hu) as Hs.
    inversion Hs as [| | | | | ? ? ? ? Hs' |]; subst.
    destruct (loan_clean lw u (proj2 (no_bottoms_clean _) (clean_sub _ _ _ Hs' (proj1 (no_bottoms_clean _) Hnb))) (no_mut_loans_sub _ _ _ Hs' Hnm) (no_borrows_dp _ _ _ Hs' Hnbor)) as (Hb1 & Hm1 & Hr1).
    exists (va, d0), (val_map s (wrapf lw) v); split.
    + rewrite state_map_app; exact (state_map_applies _ _ _ (val_map (PiUnloan :: s) (wrapf lw)) Hf).
    + split; [reflexivity |]; split; [exact (val_map_ty _ _ _ (wrapf lw) Hs' eq_refl) |]; split; [exact (strip_outer_loans_wrap _ _ _ _ Hs' Hnbor) |].
      assert (Hup : vanilla.symbolic.operations.ValueOperations.val_updates s v (VShrLoan lw u) (val_map s (wrapf lw) v))
        by (rewrite (val_map_at _ _ _ (wrapf lw) Hs'); apply val_updates_set; split; [exists u; split; [exact Hs' | reflexivity] | reflexivity]).
      split; [| split].
      * apply no_bottoms_clean; apply no_bottoms_clean in Hnb; apply no_bottoms_clean in Hb1.
        exact (val_updates_nob bt ltac:(intros sv [t' ->]; exact I) _ _ _ _ Hup Hnb Hb1).
      * apply no_mut_loans_nob; apply no_mut_loans_nob in Hnm; apply no_mut_loans_nob in Hm1.
        exact (val_updates_nob mut_loan ltac:(intros sv (k & t' & ->); exact I) _ _ _ _ Hup Hnm Hm1).
      * exact (val_updates_no_borrows_w _ _ _ _ Hup Hnbor Hr1).
  - apply Hsame; intros [[_ P] | [_ P]]; apply Hdis; [right | left]; exact P.
Qed.

(** The left reuses the loan [k] the right reads through: its borrow is
    retargeted to [lw] and the copy symbolized. *)
Lemma retarget_sym k u lw X fpk u0 :
  fp_applies fpk X (VShrLoan k u) -> ~ top_frame (fst fpk) -> fp_applies hp X u0 -> ~ state_contains_loc lw X -> lw <> k ->
  no_bottoms u -> no_mut_loans u -> no_borrows u -> no_ignored u -> nob sym_pair u ->
  le_sharp (state_write hp X (VShrBor k (ty_of u)))
           (push_abs [VShrBor k (ty_of u); VShrLoan lw (sym_of (ty_of u))] (state_write hp X (VShrBor lw (ty_of u)))).
Proof.
  intros Hk Hnt Hh Hlw Hne Hnb Hnm Hnbor Hni Hsp.
  eapply rt_trans.
  { apply rt_step, (LeReborrowSharedBorrow 1 k lw u _ (state_write hp X (VShrBor lw (ty_of u)))).
    - intro Hc; destruct (write_locs _ _ _ _ Hc) as [C | C]; [exact (Hlw C) | apply vcl_shr_bor in C; exact (Hne C)].
    - exact Hnb.
    - exact Hnm.
    - exact Hnbor.
    - exists fpk; exact (state_map_disjoint_applies _ _ _ _ _ (not_top_disjoint fpk Hnt) Hk).
    - exists [hp]; rewrite <- (state_write_write hp X (VShrBor k (ty_of u)) (VShrBor lw (ty_of u))).
      exact (rva_cons _ _ _ [] 0 _ _ hp (fun E => Hne (eq_sym E)) (ReplaceValsAtNil _) (state_write_applies _ _ _ _ Hh)). }
  eapply rt_trans.
  { apply (symbolize_tree (strip_outer_loans u) (InAbs 0 1, [PiUnloan])).
    - exists (VShrLoan lw (strip_outer_loans u)); split; [reflexivity | constructor; constructor].
    - exact ltac:(apply (strip_outer_loans_no_locs u); assumption).
    - apply clean_strip_outer_loans; [assumption .. | exact (proj1 (no_bottoms_clean _) Hnb)].
    - apply ig_strip_outer_loans; [assumption .. | exact (proj1 (no_ignored_nob _) Hni)].
    - exact ltac:(apply sp_shr; [assumption .. | exact Hsp]). }
  rewrite ty_of_strip_outer_loans; apply rt_refl.
Qed.

(** An abstraction's borrow of a loan inside [v0] is replaced by a borrow
    of [v0]'s loan [l0]. *)
Lemma edge_lift Z C k Tk l0 v0 :
  state_contains (VShrLoan l0 v0) Z -> loan_inside k v0 ->
  le_sharp (push_abs (VShrBor k Tk :: C) Z) (push_abs (VShrBor l0 (ty_of v0) :: C) Z).
Proof.
  intros [fp0 Hfp0] Hli.
  set (R := VShrBor l0 (ty_of v0)); set (K := VShrBor k Tk).
  eapply rt_trans; [apply rt_step, (LeFreshSharedBorrow _ l0 v0); [exists (afp abs_shift fp0); exact (push_abs_applies _ _ _ _ Hfp0) | reflexivity] |]; fold R.
  change (push_anon R (push_abs (K :: C) Z)) with {| frames := frames Z; anons := R :: anons Z; abs := (K :: C) :: abs Z |}.
  eapply rt_trans; [apply rt_step, (LeToAbs _ R _ _ [[R]]); exact (SymbolicSemantics.ToAbsSharedBorrow _ _) |]; simpl.
  eapply rt_trans; [apply rt_step, (LeMergeAbs _ _ _ [R] (K :: C) _ (SymbolicSemantics.MergeAbsUnion _ _)) |]; simpl.
  eapply rt_trans; [apply rt_step, LePermInAbs, perm_swap |].
  apply rt_step, LeAbsDropCoveredBorrow; apply (CoversUnder _ _ _ l0 (ty_of v0) v0); [left; reflexivity | | exact Hli].
  exists (afp abs_shift fp0); exact (push_abs_applies (R :: C) _ _ _ Hfp0).
Qed.

Lemma shr_case_LeReborrowSharedBorrow n l0 l1 v o o' :
  ~ state_contains_loc l1 o -> no_bottoms v -> no_mut_loans v -> no_borrows v -> state_contains (VShrLoan l0 v) o ->
  replace_values (repeat (VShrBor l0 (ty_of v)) n) (repeat (VShrBor l1 (ty_of v)) n) o o' ->
  shr_case' o (push_abs [VShrBor l0 (ty_of v); VShrLoan l1 (strip_outer_loans v)] o').
Proof.
  intros Hl1 Hnb Hnml Hnbor [fp0 Hfp0] [fps Hrv] Hw p lr B' Hs Hfresh.
  pose proof Hw as (Hlw & Hig & Hab & Hsp & H0).
  set (T := ty_of v) in *.
  set (Ab := [VShrBor l0 T; VShrLoan l1 (strip_outer_loans v)]) in *.
  assert (Hne : l0 <> l1) by (intros <-; exact (Hl1 (SCL _ _ _ _ Hfp0 (IsShrLoan _ _)))).
  assert (Hnt0 : ~ top_frame (fst fp0)) by (intros (x & E); destruct fp0 as [va0 d0]; simpl in E; subst va0; exact (top_noshr _ x d0 l0 v H0 Hfp0)).
  assert (HlB : le1 o (push_abs Ab o')) by exact (LeReborrowSharedBorrow n l0 l1 v o o' Hl1 Hnb Hnml Hnbor (ex_intro _ fp0 Hfp0) (ex_intro _ fps Hrv)).
  assert (H0B : top_bots (push_abs Ab o')) by exact (le1_top_bots _ _ HlB H0).
  assert (Hl1B : state_contains_loc l1 (push_abs Ab o')).
  { refine (SCL _ (InAbs 0 1, []) (VShrLoan l1 (strip_outer_loans v)) _ _ (IsShrLoan _ _)); exists (VShrLoan l1 (strip_outer_loans v)); split; [reflexivity | constructor]. }
  assert (Hrep : forall m X Xr fps' v' fp1 k Tk,
            replace_values_at fps' (repeat (VShrBor l0 T) m) (repeat (VShrBor l1 T) m) X Xr -> top_bots X ->
            fp_applies fp1 X (VShrLoan l0 v') -> ~ top_frame (fst fp1) -> ty_of v' = T -> strip_outer_loans v' = strip_outer_loans v ->
            no_bottoms v' -> no_mut_loans v' -> no_borrows v' -> ~ state_contains_loc l1 X -> k <> l1 ->
            le_sharp (state_write hp X (VShrBor k Tk)) (state_write hp (push_abs Ab Xr) (VShrBor k Tk))).
  { intros m X Xr fps' v' fp1 k Tk Hr HX Hf1 Ht1 Ety Esp Hnb' Hnm' Hnbor' HlX Hk.
    destruct (rva_hp _ _ _ _ _ _ _ (VShrBor k Tk) Hne HX Hr) as (fps'' & Hr2).
    rewrite write_hp_push_abs; unfold Ab; rewrite <- Ety, <- Esp; rewrite <- Ety in Hr2.
    apply rt_step, (LeReborrowSharedBorrow m l0 l1 v').
    - intro Hc; destruct (write_locs _ _ _ _ Hc) as [C | C]; [exact (HlX C) | apply vcl_shr_bor in C; exact (Hk (eq_sym C))].
    - exact Hnb'.
    - exact Hnm'.
    - exact Hnbor'.
    - exists fp1; exact (state_map_disjoint_applies _ _ _ _ _ (not_top_disjoint fp1 Ht1) Hf1).
    - exists fps''; exact Hr2. }
  destruct Hs as (pi & vr & om & Hr & Hnbr & Hnmr & Hsb & ->).
  pose proof (read1_not_top _ _ _ _ H0B Hr) as Hntr.
  destruct (cr_read n l0 l1 v o o' fps fp0 Hl1 Hnml Hnbor Hrv Hfp0 p pi vr (loans_wf_not_nested _ Hlw) Hr) as (pil & vl & Hrl & Hrel).
  pose proof Hrl as (bg & Hgl & Hpal & Hvl); pose proof Hr as (bg' & _ & _ & Hv).
  destruct (read1_hp _ _ _ _ Hrl) as (u0 & Hh0).
  destruct (read1_hp _ _ _ _ Hr) as (u0' & Hh0'); pose proof (proj1 (fp_push_abs_nonabs _ _ Ab o' _ hp_nonabs) Hh0') as Hho.
  destruct Hrel as [(Hn0 & -> & HR) | [(-> & -> & -> & ->) | (dq & -> & -> & Hdq & ->)]].
  - (* outside the copy: the same borrow, then the rule *)
    destruct (RB_clean _ _ _ _ _ HR Hnbr Hnmr) as [Hnbl Hnml'].
    pose proof (proj1 (RB_head _ _ _ _ _ HR)) as Ety.
    inversion Hsb as [pi0 l2 v0 o0 | pi0 v0 l2 o0 o1 Hnap Hnlr Hfr Hu | pi0 v0 l2 o0 r i dp2 lk vk Ea Hnlr Hfr Ed Hlk]; subst.
    + assert (Hvl' : exists u', vl = VShrLoan lr u') by (inversion HR; subst; eexists; reflexivity).
      destruct Hvl' as [u' ->].
      assert (Hlr1 : lr <> l1) by (intros ->; exact (Hl1 (SCL _ _ _ _ Hvl (IsShrLoan _ _)))).
      exists lr, (state_write hp o (VShrBor lr (ty_of (VShrLoan lr u')))); split.
      * exists (abs_unshift (fst pi), snd pi), (VShrLoan lr u'), o; split; [exact Hrl |]; split; [exact Hnbl |]; split; [exact Hnml' |].
        split; [apply ShrBorrowReuse | reflexivity].
      * rewrite Ety; exact (Hrep n o o' fps v fp0 lr _ Hrv H0 Hfp0 Hnt0 eq_refl eq_refl Hnb Hnml Hnbor Hl1 Hlr1).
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
      exists lr, (state_write hp (state_write (va, d) o (VShrLoan lr vl)) (VShrBor lr (ty_of vl))); split.
      * exists (va, d), vl, (state_write (va, d) o (VShrLoan lr vl)); split; [exact Hrl |]; split; [exact Hnbl |]; split; [exact Hnml' |]; split; [| reflexivity].
        apply ShrBorrowWrap; [exact Hnap | exact Hvn | exact HlrA | apply state_updates_write; split; [exists vl; split; [exact Hvl | reflexivity] | reflexivity]].
      * rewrite Eom, <- Ety, EX.
        destruct (rva_wrap (va, d) lr l0 l1 T fps n o o' Hne (ex_intro _ vl Hvl) Hrv) as (fps' & Hr').
        destruct (wrap_loan (va, d) lr vl o fp0 l0 v Hvl Hfp0 Hnb Hnml Hnbor) as (fp1 & v' & Hf1 & Efst & Ety' & Esp & Hnb' & Hnm' & Hnbor').
        refine (Hrep n _ _ fps' v' fp1 lr (ty_of vl) Hr' _ Hf1 _ Ety' Esp Hnb' Hnm' Hnbor' _ Hlr1).
        -- rewrite <- EX; exact (top_bots_wrap _ _ _ _ H0 Hvl Hntr).
        -- rewrite Efst; exact Hnt0.
        -- rewrite <- EX; intro Hc; destruct (write_locs _ _ _ _ Hc) as [C | C]; [exact (Hl1 C) |].
           apply vcl_shr_loan in C as [C | C]; [exact (Hlr1 (eq_sym C)) | exact (Hl1 (fp_applies_locs _ _ _ _ Hvl C))].
    + destruct pi as [va d]; cbn [fst snd] in Ea, Ed, Hlk, Hn0 |- *; subst va d.
      destruct r as [| r]; [exfalso; exact (Hn0 i eq_refl) |]; cbn [abs_unshift fst snd] in Hrl, Hvl |- *.
      destruct Hlk as [yk [Hyk Hdk]].
      destruct (cr_get n l0 l1 v o o' fps fp0 Hl1 Hrv Hfp0 (InAbs (S r) i) yk ltac:(intros i' E; discriminate E) Hyk) as (ykl & Hykl & HRk).
      destruct (RB_sub _ _ _ _ _ _ _ HRk Hdk) as (uk & Huk & HRu).
      assert (Huk' : exists vkl, uk = VShrLoan lk vkl /\ RB l0 l1 T vkl vk)
        by (inversion HRu; subst; eexists; (split; [reflexivity | first [apply RB_refl | assumption]])).
      destruct Huk' as (vkl & -> & HRvk).
      assert (HlkA : fp_applies (InAbs r i, []) o (VShrLoan lk vkl)) by (exists ykl; split; [exact Hykl | exact Huk]).
      pose proof (proj1 (RB_head _ _ _ _ _ HRvk)) as Etk.
      pose proof (Hfresh Hfr) as HlrA.
      assert (Hlr1 : lr <> l1) by (intros ->; exact (Hfr Hl1B)).
      set (Cl := [VShrBor lk (ty_of vk); VShrLoan lr (sym_of (ty_of vr))]).
      exists lr, (state_write hp (push_abs Cl o) (VShrBor lr (ty_of vl))); split.
      * exists (InAbs r i, PiUnloan :: dp2), vl, (push_abs Cl o); split; [exact Hrl |]; split; [exact Hnbl |]; split; [exact Hnml' |]; split; [| reflexivity].
        unfold Cl; rewrite <- Etk, <- Ety.
        exact (ShrBorrowAbs (InAbs r i, PiUnloan :: dp2) vl lr o r i dp2 lk vkl eq_refl (RB_notloan _ _ _ _ _ HR Hnlr) HlrA eq_refl HlkA).
      * destruct (rva_push_abs Cl l0 l1 T fps n o o' Hne Hrv) as (fps' & Hr').
        rewrite <- Ety.
        eapply rt_trans.
        { refine (Hrep n _ _ fps' v (afp abs_shift fp0) lr (ty_of vl) Hr' _ (push_abs_applies _ _ _ _ Hfp0) (not_top_shift _ Hnt0) eq_refl eq_refl Hnb Hnml Hnbor _ Hlr1).
          - exact (top_bots_frames _ _ eq_refl H0).
          - intro Hc; destruct (scl_push_abs _ _ _ Hc) as [C | (e & He & C)]; [exact (Hl1 C) |].
            destruct He as [<- | [<- | []]].
            + apply vcl_shr_bor in C; subst; exact (Hl1 (SCL _ _ _ _ HlkA (IsShrLoan _ _))).
            + apply vcl_shr_loan in C as [C | C]; [exact (Hlr1 (eq_sym C)) | exact (sym_of_no_locs _ _ C)]. }
        rewrite !write_hp_push_abs; apply rt_step, (LePermAbs _ _ (Ab :: Cl :: _) (Cl :: Ab :: _)), perm_swap.
  - (* the right reuses the copy's loan: the left reuses [l0], one more borrow retargeted *)
    inversion Hsb as [pi0 l2 v0 o0 | pi0 v0 l2 o0 o1 Hnap Hnlr Hfr Hu | pi0 v0 l2 o0 r i dp2 lk vk Ea Hnlr Hfr Ed Hlk]; subst;
      [| exfalso; exact (Hnap 0 1 eq_refl) | exfalso; discriminate Ed].
    rename lr into l1.
    destruct (loan_clean l0 v Hnb Hnml Hnbor) as (Hnb1 & Hnm1 & _).
    exists l0, (state_write hp o (VShrBor l0 (ty_of (VShrLoan l0 v)))); split.
    + exists fp0, (VShrLoan l0 v), o; split; [exact Hrl |]; split; [exact Hnb1 |]; split; [exact Hnm1 |].
      split; [apply ShrBorrowReuse | reflexivity].
    + cbn [ty_of]; rewrite ty_of_strip_outer_loans, write_hp_push_abs.
      destruct (rva_hp l0 l1 T fps n o o' (VShrBor l0 T) Hne H0 Hrv) as (fps' & Hr').
      pose proof (rva_cons _ _ _ _ _ _ _ hp Hne Hr' (state_write_applies _ _ _ _ Hho)) as Hr2; rewrite state_write_write in Hr2.
      apply rt_step, (LeReborrowSharedBorrow (S n) l0 l1 v).
      * intro Hc; destruct (write_locs _ _ _ _ Hc) as [C | C]; [exact (Hl1 C) | apply vcl_shr_bor in C; exact (Hne (eq_sym C))].
      * exact Hnb.
      * exact Hnml.
      * exact Hnbor.
      * exists fp0; exact (state_map_disjoint_applies _ _ _ _ _ (not_top_disjoint fp0 Hnt0) Hfp0).
      * exists (hp :: fps'); exact Hr2.
  - (* inside the copy: the right mints through [l1] *)
    inversion Hsb as [pi0 l2 v0 o0 | pi0 v0 l2 o0 o1 Hnap Hnlr Hfr Hu | pi0 v0 l2 o0 r i dp2 lk vk Ea Hnlr Hfr Ed Hlk]; subst;
      [exfalso; match goal with H : VShrLoan _ _ = strip_outer_loans _ |- _ => apply (strip_outer_loans_no_loans vl [] lr v0 (no_mut_loans_sub _ _ _ Hdq Hnml) (no_borrows_dp _ _ _ Hdq Hnbor)); rewrite <- H; constructor end
       | exfalso; exact (Hnap 0 1 eq_refl) |].
    cbn [fst snd] in Ea, Ed, Hlk; injection Ea as <- <-.
    destruct Hlk as [yk [Hyk Hdk]]; simpl in Hyk; injection Hyk as <-; inversion Hdk; subst.
    rename lk into l1.
    pose proof (Hfresh Hfr) as HlrA.
    assert (Hlr1 : lr <> l1) by (intros ->; exact (Hfr Hl1B)).
    assert (Hnbl : no_bottoms vl) by (apply no_bottoms_clean; exact (clean_sub _ _ _ Hdq (proj1 (no_bottoms_clean _) Hnb))).
    assert (Hnml' : no_mut_loans vl) by exact (no_mut_loans_sub _ _ _ Hdq Hnml).
    assert (Hnborl : no_borrows vl) by exact (no_borrows_dp _ _ _ Hdq Hnbor).
    assert (Hnil : no_ignored vl).
    { apply no_ignored_nob; exact (nob_sub _ _ _ _ Hdq (proj1 (no_ignored_nob _) (loan_noig _ _ _ _ Hig Hfp0))). }
    rewrite !ty_of_strip_outer_loans; fold T.
    set (Tl := ty_of vl).
    set (Cm := [VShrBor l0 T; VShrLoan lr (sym_of Tl)]).
    (* the left as if minted through [l0], answered by the rule with one more borrow *)
    assert (HM : le_sharp (state_write hp (push_abs Cm o) (VShrBor lr Tl))
                          (state_write hp (push_abs [VShrBor l1 T; VShrLoan lr (sym_of Tl)] (push_abs Ab o')) (VShrBor lr Tl))).
    { destruct (rva_push_abs Cm l0 l1 T fps n o o' Hne Hrv) as (fps1 & Hr1).
      set (Cm1 := [VShrBor l1 T; VShrLoan lr (sym_of Tl)]).
      assert (Hfa : fp_applies (InAbs 0 0, []) (push_abs Cm o') (VShrBor l0 T)) by (exists (VShrBor l0 T); split; [reflexivity | constructor]).
      pose proof (rva_cons _ _ _ _ _ _ _ _ Hne Hr1 Hfa) as Hr2.
      replace (state_write (InAbs 0 0, []) (push_abs Cm o') (VShrBor l1 T)) with (push_abs Cm1 o') in Hr2 by (destruct o'; reflexivity).
      eapply rt_trans.
      { refine (Hrep (S n) _ _ _ v (afp abs_shift fp0) lr Tl Hr2 _ (push_abs_applies _ _ _ _ Hfp0) (not_top_shift _ Hnt0)
                  eq_refl eq_refl Hnb Hnml Hnbor _ Hlr1).
        - exact (top_bots_frames _ _ eq_refl H0).
        - intro Hc; destruct (scl_push_abs _ _ _ Hc) as [C | (e & He & C)]; [exact (Hl1 C) |].
          destruct He as [<- | [<- | []]].
          + apply vcl_shr_bor in C; exact (Hne (eq_sym C)).
          + apply vcl_shr_loan in C as [C | C]; [exact (Hlr1 (eq_sym C)) | exact (sym_of_no_locs _ _ C)]. }
      rewrite !write_hp_push_abs; apply rt_step, (LePermAbs _ _ (Ab :: Cm1 :: _) (Cm1 :: Ab :: _)), perm_swap. }
    destruct (loan_dec vl) as [(k & u & ->) | Hvn].
    + (* the left reuses a loan inside [v] *)
      exists k, (state_write hp o (VShrBor k (ty_of (VShrLoan k u)))); split.
      * exists (fst fp0, snd fp0 ++ PiUnloan :: dq), (VShrLoan k u), o; split; [exact Hrl |]; split; [exact Hnbl |]; split; [exact Hnml' |].
        split; [apply ShrBorrowReuse | reflexivity].
      * eapply rt_trans; [| exact HM].
        assert (Hdu : dp_applies [PiUnloan] (VShrLoan k u) u) by (constructor; constructor).
        assert (Hlrk : lr <> k) by (intros ->; exact (HlrA (SCL _ _ _ _ Hvl (IsShrLoan _ _)))).
        eapply rt_trans.
        { refine (retarget_sym k u lr o _ u0 Hvl Hnt0 Hh0 HlrA Hlrk _ _ _ (loan_noig _ _ _ _ Hig Hvl) (loan_sp _ _ _ _ Hsp Hvl)).
          - apply no_bottoms_clean; exact (clean_sub _ _ _ Hdu (proj1 (no_bottoms_clean _) Hnbl)).
          - exact (no_mut_loans_sub _ _ _ Hdu Hnml').
          - exact (no_borrows_dp _ _ _ Hdu Hnborl). }
        unfold Cm, Tl; cbn [ty_of]; rewrite write_hp_push_abs.
        apply (edge_lift _ _ k (ty_of u) l0 v); [| exists dq, u; exact Hdq].
        exists fp0; exact (state_map_disjoint_applies _ _ _ _ _ (not_top_disjoint fp0 Hnt0) Hfp0).
    + destruct fp0 as [va0 d0]; cbn [fst snd] in *.
      assert (HS1 : (forall r i, va0 <> InAbs r i) ->
                exists l' A', shr_seat p o l' A' /\
                  le_sharp A' (state_write hp (push_abs [VShrBor l1 T; VShrLoan lr (sym_of Tl)] (push_abs Ab o')) (VShrBor lr Tl))).
      { (* outside the abstractions the left wraps in place *)
        intro Hna0.
        exists lr, (state_write hp (state_write (va0, d0 ++ PiUnloan :: dq) o (VShrLoan lr vl)) (VShrBor lr Tl)); split.
        - exists (va0, d0 ++ PiUnloan :: dq), vl, (state_write (va0, d0 ++ PiUnloan :: dq) o (VShrLoan lr vl)).
          split; [exact Hrl |]; split; [exact Hnbl |]; split; [exact Hnml' |]; split; [| reflexivity].
          apply ShrBorrowWrap; [exact Hna0 | exact Hvn | exact HlrA | apply state_updates_write; split; [exists vl; split; [exact Hvl | reflexivity] | reflexivity]].
        - eapply rt_trans; [exact (wrap_vs_abs o va0 d0 dq l0 v vl lr u0 Hsp Hfp0 Hdq Hna0 Hnt0 Hnml' Hnborl Hnbl Hnil HlrA Hh0) | exact HM]. }
      destruct va0 as [m x | j | r0 i0]; [apply HS1; intros ? ? E; discriminate E | apply HS1; intros ? ? E; discriminate E |].
      (* inside an abstraction the left mints through [l0], the element itself *)
      pose proof (abs_loan_root _ _ _ _ _ _ Hab Hfp0) as ->.
      exists lr, (state_write hp (push_abs Cm o) (VShrBor lr Tl)); split; [| exact HM].
      exists (InAbs r0 i0, PiUnloan :: dq), vl, (push_abs Cm o); split; [exact Hrl |]; split; [exact Hnbl |]; split; [exact Hnml' |]; split; [| reflexivity].
      exact (ShrBorrowAbs (InAbs r0 i0, PiUnloan :: dq) vl lr o r0 i0 dq l0 v eq_refl Hvn HlrA eq_refl Hfp0).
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
    (forall i, va <> Inanons i) /\ q = (va, []) \/ exists i j, va = Inanons i /\ q = (Inanons j, []) /\ nth_error anons1 j = nth_error anons2 i /\ nth_error anons2 i <> None).
  apply (move_case A B AR).
  - intros va q x [[Hna ->] | (i & j & -> & -> & E & _)] Hg; exists x; split; try apply DPNil; cbn [fst].
    + destruct va as [n y | i | r i]; [exact Hg | exfalso; exact (Hna i eq_refl) | exact Hg].
    + simpl; rewrite E; exact Hg.
  - intros va x d l u Hg _; destruct va as [n y | i | r i].
    + exists (Inframes n y, []); left; split; [intros ? E; discriminate E | reflexivity].
    + simpl in Hg; destruct (In_nth_error _ _ (Permutation_in _ (Permutation_sym Hp) (nth_error_In _ _ Hg))) as [j Hj].
      exists (Inanons j, []); right; exists i, j; split; [reflexivity | split; [reflexivity | split; [rewrite Hj, Hg; reflexivity | rewrite Hg; discriminate]]].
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
    [exists (Inframes n z, d) | exists (Inanons k, d) | exists (InAbs 1 k, d) | exists (InAbs 0 k, d) | exists (InAbs (S (S r)) k, d)];
    exists b; split; assumption.
Qed.

Lemma shr_case_LeAbsDropCoveredBorrow frame anons' abs_tl a l t :
  abs_covers {| frames := frame; anons := anons'; abs := a :: abs_tl |} a l ->
  shr_case' {| frames := frame; anons := anons'; abs := (VShrBor l t :: a) :: abs_tl |}
           {| frames := frame; anons := anons'; abs := a :: abs_tl |}.
Proof.
  intros [l0 t0 v0 Hin Hc Hli]; apply abs_rule_case.
  - intros e He; apply in_concat in He as (b & [<- | Hb] & Heb); apply in_concat.
    + exists (VShrBor l t :: a); split; [left; reflexivity | right; exact Heb].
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
  - intros d l u Hd; apply (bot_of_no_locs t l); exact (VCL _ _ _ _ Hd (IsShrLoan _ _)).
  - intros Y _; apply rt_step, LeAnonValue.
  - intro Hw; abs_inv Hw (LeAnonValue t o).
Qed.

Lemma shr_case_LeFreshSharedBorrow o l v :
  state_contains (VShrLoan l v) o -> shr_case' o (push_anon (VShrBor l (ty_of v)) o).
Proof.
  intro Hc; apply anon_push_case.
  - intros d l' u Hd; inversion Hd.
  - intros Y HY; destruct (HY l v Hc) as (v' & Hv' & Ety & _).
    pose proof (LeFreshSharedBorrow Y l v' _ Hv' eq_refl) as H; rewrite Ety in H; exact (rt_step _ _ _ _ H).
  - intro Hw; abs_inv Hw (LeFreshSharedBorrow o l v _ Hc eq_refl).
Qed.

Lemma shr_case_LeRename l0 l1 o :
  state_contains_shr_loan l0 o \/ (state_contains_mut_loan l0 o /\ state_contains_mut_bor l0 o) ->
  ~ state_contains_loc l1 o -> shr_case' o (relabel_state l0 l1 o).
Proof.
  intros Hpre Hf1 Hw p lw B' Hs Hfresh; pose proof Hw as (_ & _ & _ & _ & H0).
  destruct Hs as (pi & v & om & Hr & Hnb & Hnm & Hsb & ->).
  pose proof Hr as (bg & _ & _ & Hv).
  assert (HA : relabel_state l0 l1 (relabel_state l0 l1 o) = o) by apply relabel_state_invol.
  set (W := VShrBor lw (ty_of v)).
  assert (Hl0 : state_contains_loc l0 o)
    by (destruct Hpre as [[? ? fp x Hf Hx] | [[? ? fp t' Hf Hx] _]];
        inversion Hx; subst; [exact (SCL _ _ _ _ Hf (IsShrLoan _ _)) | exact (SCL _ _ _ _ Hf (IsMutLoan _ _))]).
  assert (Ern : ren l0 l1 l1 = l0) by (unfold ren; destruct (Nat.eqb_spec l1 l0); [congruence | rewrite Nat.eqb_refl; reflexivity]).
  assert (Hs' : shr_seat p o (ren l0 l1 lw) (relabel_state l0 l1 (state_write hp om W))).
  { exists pi, (relabel_val l0 l1 v), (relabel_state l0 l1 om).
    split; [destruct Hr as (bg' & Hg & Hpa & Hv'); exists (relabel_val l0 l1 bg'); split;
            [rewrite <- HA; unfold relabel_state at 1; rewrite state_get_va_map, Hg; reflexivity |];
            split; [rewrite <- HA; exact (place_address_aux_relabel _ _ _ _ _ _ _ _ Hpa) | rewrite <- HA; exact (fp_applies_relabel _ _ _ _ _ Hv')] |].
    split; [exact (relabel_no_bottoms _ _ _ Hnb) |]; split; [exact (relabel_no_mut_loans _ _ _ Hnm) |].
    split; [rewrite <- HA; exact (shr_borrow_at_relabel _ _ _ _ _ _ _ Hsb) |].
    unfold W; rewrite state_write_relabel, relabel_val_ty; reflexivity. }
  exists (ren l0 l1 lw), (relabel_state l0 l1 (state_write hp om W)); split; [exact Hs' |].
  apply rt_step; rewrite <- (relabel_state_invol l0 l1 (state_write hp om W)) at 2.
  apply LeRename.
  - destruct Hpre as [Hsl | [Hml Hmb]]; [left | right; split]; apply (seat_keeps_labels _ _ _ _ l0 H0 Hs'); assumption.
  - rewrite scl_relabel, Ern; intro Hc.
    assert (Hl0B : ~ state_contains_loc l0 (relabel_state l0 l1 o))
      by (rewrite scl_relabel; replace (ren l0 l1 l0) with l1 by (unfold ren; rewrite Nat.eqb_refl; reflexivity); exact Hf1).
    destruct (write_locs _ _ _ _ Hc) as [C | C].
    + destruct (borrow_locs _ _ _ _ _ _ Hsb Hv C) as [C' | E]; [exact (Hl0B C') |].
      destruct (shr_borrow_label _ _ _ _ _ Hsb) as [Hn | [x Ex]]; [apply (Hfresh Hn); rewrite <- E; exact Hl0 |].
      apply Hl0B; rewrite Ex in Hv; pose proof (SCL _ _ _ _ Hv (IsShrLoan _ _)) as Hc'; rewrite <- E in Hc'; exact Hc'.
    + apply vcl_shr_bor in C.
      destruct (shr_borrow_label _ _ _ _ _ Hsb) as [Hn | [x Ex]]; [apply (Hfresh Hn); rewrite <- C; exact Hl0 |].
      apply Hl0B; rewrite Ex in Hv; pose proof (SCL _ _ _ _ Hv (IsShrLoan _ _)) as Hc'; rewrite <- C in Hc'; exact Hc'.
Qed.

Lemma le1_shr_case A B : le1 A B -> shr_case A B.
Proof.
  intro H; apply (shr_case_of _ _ (fun Hw => le1_top_bots _ _ H (proj2 (proj2 (proj2 (proj2 Hw)))))).
  destruct H as [frame v anons' abs' a Hta | fp v ov os Hfp Hup Hnl Hnb Hni Hnp | fp ov ob v o' Hfp Hup Hol Hin Hnp Eo'
                | frame anons' abs' | frame anons' abs_tl a0 a1 a Hm | l0 l1 fp v ob0 ob1 Hf Hb Hup | o l v o' Hc Eo'
                | o o' fp l v Hin Hgb Hnc | k l0 l1 v o o' Hf Hnb Hnm Hnbr Hc Hrep | frame anons' abs1 abs2 Hp
                | frame anons' a a' abs_tl Hp | frame anons1 anons2 abs' Hp | t o | frame anons' abs_tl a l t Hcov
                | l0 l1 o Hpre Hf]; try subst.
  - exact (shr_case_LeToAbs _ _ _ _ _ Hta).
  - exact (shr_case_LeToSymbolic _ _ _ _ Hfp Hup Hnl Hnb Hni Hnp).
  - exact (shr_case_LeMoveValue _ _ _ _ Hfp Hup Hol Hin Hnp).
  - exact (shr_case_LeEmptyAbs _ _ _).
  - exact (shr_case_LeMergeAbs _ _ _ _ _ _ Hm).
  - exact (shr_case_LeReborrowMutBorrow _ _ _ _ _ _ Hf Hb Hup).
  - exact (shr_case_LeFreshSharedBorrow _ _ _ Hc).
  - exact (shr_case_LeEndSharedLoan _ _ _ _ _ Hin Hgb Hnc).
  - exact (shr_case_LeReborrowSharedBorrow _ _ _ _ _ _ Hf Hnb Hnm Hnbr Hc Hrep).
  - exact (shr_case_LePermAbs _ _ _ _ Hp).
  - exact (shr_case_LePermInAbs _ _ _ _ _ Hp).
  - exact (shr_case_LePermAnons _ _ _ _ Hp).
  - exact (shr_case_LeAnonValue _ _).
  - exact (shr_case_LeAbsDropCoveredBorrow _ _ _ _ _ _ Hcov).
  - exact (shr_case_LeRename _ _ _ Hpre Hf).
Qed.

Theorem le_sharp_shr_case A B : le_sharp A B -> shr_case A B.
Proof.
  induction 1 as [A B H | A | A M B HAM IH1 HMB IH2]; [exact (le1_shr_case _ _ H) | |].
  - intros _ p l B' Hs; exists l, B'; split; [exact Hs | apply rt_refl].
  - intros Hw p l B' Hs.
    destruct (IH2 (le_sharp_swf _ _ HAM Hw) _ _ _ Hs) as (lm & M' & Hm & HleM).
    destruct (IH1 Hw _ _ _ Hm) as (la & A' & Ha & HleA).
    exists la, A'; split; [exact Ha | exact (rt_trans _ _ _ _ _ HleA HleM)].
Qed.

(** * The pushed frame

    A frame pushed on top shifts the frame addresses by one; a read that
    starts below it never reaches it when it holds only bottoms. *)

Definition fshift (va : val_addr) : val_addr := match va with Inframes n x => Inframes (S n) x | _ => va end.

Definition funshift (va : val_addr) : val_addr := match va with Inframes (S n) x => Inframes n x | _ => va end.

Definition frame_bots (F : frame) : Prop := forall y, exists t, frame_get y F = VBot t.

Lemma fshift_get F o va : state_get_va (fshift va) (push_frame F o) = state_get_va va o.
Proof. destruct va; reflexivity. Qed.

Lemma fp_applies_fshift F o va d v : fp_applies (fshift va, d) (push_frame F o) v <-> fp_applies (va, d) o v.
Proof. unfold fp_applies; simpl; rewrite fshift_get; reflexivity. Qed.

Lemma fshift_onto va : ~ top_frame va -> exists va', va = fshift va'.
Proof.
  destruct va as [[| n] x | i | r i]; intro H;
    [exfalso; exact (H (ex_intro _ x eq_refl)) | exists (Inframes n x) | exists (Inanons i) | exists (InAbs r i)]; reflexivity.
Qed.

Lemma funshift_fshift va : funshift (fshift va) = va.
Proof. destruct va; reflexivity. Qed.

Lemma write_fshift F o va d w : state_write (fshift va, d) (push_frame F o) w = push_frame F (state_write (va, d) o w).
Proof.
  unfold state_write, state_map; simpl; rewrite fshift_get; destruct (state_get_va va o); [| reflexivity].
  destruct o as [fr an ab]; destruct va as [n y | i | r i]; simpl; [destruct (nth_error fr n) | | destruct (nth_error ab r)]; reflexivity.
Qed.

Lemma push_abs_frame C F o : push_abs C (push_frame F o) = push_frame F (push_abs C o).
Proof. reflexivity. Qed.

Lemma top_bots_push F o : frame_bots F -> top_bots (push_frame F o).
Proof. intros HF x v Hg; simpl in Hg; injection Hg as <-; exact (HF x). Qed.

Lemma pa_imm_sim (ol or : state) (g : full_path -> full_path)
  (Hpush : forall seg fp, g (push_backf seg fp) = push_backf seg (g fp))
  (Hloan : forall fp l u, fp_applies fp or (VShrLoan l u) -> fp_applies (g fp) ol (VShrLoan l u)) :
  forall pi v pc k pi',
    place_address_aux or pi v pc k pi' -> k = MImm ->
    fp_applies pi or v -> fp_applies (g pi) ol v ->
    place_address_aux ol (g pi) v pc k (g pi') /\
    forall u, fp_applies pi' or u -> fp_applies (g pi') ol u.
Proof.
  intros pi v pc k pi' H; induction H; intros Ek Hr Hl.
  - split; [apply PABase | intros u Hu; rewrite (fp_applies_det _ _ _ _ Hu Hr); exact Hl].
  - destruct (IHplace_address_aux Hloan Ek (fp_applies_step _ _ _ _ _ Hr (DPLeft _ _ _ _ (DPNil _)))
                ltac:(rewrite Hpush; exact (fp_applies_step _ _ _ _ _ Hl (DPLeft _ _ _ _ (DPNil _))))) as [Hpa Hu].
    split; [apply PAProjSumLeft; rewrite <- Hpush; exact Hpa | exact Hu].
  - destruct (IHplace_address_aux Hloan Ek (fp_applies_step _ _ _ _ _ Hr (DPRight _ _ _ _ (DPNil _)))
                ltac:(rewrite Hpush; exact (fp_applies_step _ _ _ _ _ Hl (DPRight _ _ _ _ (DPNil _))))) as [Hpa Hu].
    split; [apply PAProjSumRight; rewrite <- Hpush; exact Hpa | exact Hu].
  - destruct (IHplace_address_aux Hloan Ek (fp_applies_step _ _ _ _ _ Hr (DPPair0 _ _ _ _ (DPNil _)))
                ltac:(rewrite Hpush; exact (fp_applies_step _ _ _ _ _ Hl (DPPair0 _ _ _ _ (DPNil _))))) as [Hpa Hu].
    split; [apply PAProjPairLeft; rewrite <- Hpush; exact Hpa | exact Hu].
  - destruct (IHplace_address_aux Hloan Ek (fp_applies_step _ _ _ _ _ Hr (DPPair1 _ _ _ _ (DPNil _)))
                ltac:(rewrite Hpush; exact (fp_applies_step _ _ _ _ _ Hl (DPPair1 _ _ _ _ (DPNil _))))) as [Hpa Hu].
    split; [apply PAProjPairRight; rewrite <- Hpush; exact Hpa | exact Hu].
  - destruct (IHplace_address_aux Hloan eq_refl (fp_applies_step _ _ _ _ _ Hr (DPUnloan _ _ _ _ (DPNil _)))
                ltac:(rewrite Hpush; exact (fp_applies_step _ _ _ _ _ Hl (DPUnloan _ _ _ _ (DPNil _))))) as [Hpa Hu].
    split; [apply PASharedLoan; [exact H | rewrite <- Hpush; exact Hpa] | exact Hu].
  - destruct (IHplace_address_aux Hloan Ek (fp_applies_step _ _ _ _ _ Hr (DPUnbor _ _ _ _ (DPNil _)))
                ltac:(rewrite Hpush; exact (fp_applies_step _ _ _ _ _ Hl (DPUnbor _ _ _ _ (DPNil _))))) as [Hpa Hu].
    split; [apply PADerefMutBor; [exact H | rewrite <- Hpush; exact Hpa] | exact Hu].
  - destruct (IHplace_address_aux Hloan eq_refl H (Hloan _ _ _ H)) as [Hpa Hu].
    split; [apply PADerefSharedBor with (pi' := g pi') (v := v); [exact (Hloan _ _ _ H) | exact Hpa] | exact Hu].
Qed.

Lemma read_read1 F o p va d v : read_at o p MImm (va, d) v -> read1 (push_frame F o) p (fshift va, d) v.
Proof.
  intros [[bigv [Hg Hpa]] Hv].
  set (g := fun fp : full_path => (fshift (fst fp), snd fp)).
  assert (Hroot : fp_applies (Inframes 0 (snd p), []) o bigv)
    by (exists bigv; split; [cbn [fst]; rewrite state_get_va_root; exact Hg | constructor]).
  destruct (pa_imm_sim (push_frame F o) o g (fun _ _ => eq_refl) (fun '(va0, d0) l u H => proj2 (fp_applies_fshift F o va0 d0 _) H)
              _ _ _ _ _ Hpa eq_refl Hroot (proj2 (fp_applies_fshift _ _ _ _ _) Hroot)) as [Hpal Hu].
  exists bigv; split; [exact (eq_trans (fshift_get F o (Inframes 0 (snd p))) (eq_trans (state_get_va_root _ _) Hg)) |].
  split; [exact Hpal | exact (Hu _ Hv)].
Qed.

Lemma read1_read F o p pi v :
  frame_bots F -> read1 (push_frame F o) p pi v -> exists va d, pi = (fshift va, d) /\ read_at o p MImm (va, d) v.
Proof.
  intros HF Hr; pose proof (read1_not_top _ _ _ _ (top_bots_push F o HF) Hr) as Hnt.
  destruct Hr as (bigv & Hg & Hpa & Hv).
  set (g := fun fp : full_path => (funshift (fst fp), snd fp)).
  assert (Hloan : forall fp l u, fp_applies fp (push_frame F o) (VShrLoan l u) -> fp_applies (g fp) o (VShrLoan l u)).
  { intros [va d] l u H; destruct va as [[| n] y | i | r i].
    - exfalso; exact (top_noshr _ y d l u (top_bots_push F o HF) H).
    - exact (proj1 (fp_applies_fshift F o (Inframes n y) d _) H).
    - exact (proj1 (fp_applies_fshift F o (Inanons i) d _) H).
    - exact (proj1 (fp_applies_fshift F o (InAbs r i) d _) H). }
  destruct (pa_imm_sim o (push_frame F o) g (fun _ _ => eq_refl) Hloan _ _ _ _ _ Hpa eq_refl
              (ex_intro _ bigv (conj Hg (DPNil _))) (ex_intro _ bigv (conj Hg (DPNil _)))) as [Hpal Hu].
  destruct pi as [vb d]; cbn [fst] in Hnt; destruct (fshift_onto _ Hnt) as [va ->].
  exists va, d; split; [reflexivity |].
  unfold g in Hpal, Hu; cbn [fst snd] in Hpal, Hu; rewrite funshift_fshift in Hpal, Hu.
  split; [exists bigv; split; [rewrite <- state_get_va_root; exact Hg | exact Hpal] | exact (Hu _ Hv)].
Qed.

Lemma scl_push_frame F o l :
  state_contains_loc l (push_frame F o) <-> state_contains_loc l o \/ exists y, val_contains_loc l (frame_get y F).
Proof.
  split.
  - intro Hc; inversion Hc as [? [va d] v ? [b [Hg Hd]] Hb]; subst; cbn [fst snd] in Hg, Hd.
    destruct va as [[| n] y | i | r i].
    + simpl in Hg; injection Hg as <-; right; exists y; exact (VCL _ _ _ _ Hd Hb).
    + left; refine (SCL _ (Inframes n y, d) _ _ _ Hb); exists b; split; [exact Hg | exact Hd].
    + left; refine (SCL _ (Inanons i, d) _ _ _ Hb); exists b; split; [exact Hg | exact Hd].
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

(** * The pushed frame keeps the invariants *)

Lemma swf_push F o :
  frame_bots F -> loans_wf o -> ignored_wf o -> abs_locs_wf o -> sym_pair_free o -> swf (push_frame F o).
Proof.
  intros HF Hl [Hi1 Hi2] Ha Hs.
  split.
  1:{ apply (proj2 (loans_wf_sall _)); intros y Hy; unfold state_vals in Hy; simpl in Hy.
      destruct Hy as [<- | [<- | [<- | Hy]]];
        [destruct (HF LocVar) as [t E] | destruct (HF InVar) as [t E] | destruct (HF RetVar) as [t E] | exact (proj1 (loans_wf_sall _) Hl y Hy)];
        simpl in E; rewrite E; intros dq l u Hd; inversion Hd. }
  split; [split |]; [| exact Hi2 | split; [exact Ha | split; [| exact (top_bots_push F o HF)]]].
  - intros y Hy; unfold frame_vals in Hy; simpl in Hy.
    destruct Hy as [<- | [<- | [<- | Hy]]];
      [destruct (HF LocVar) as [t E] | destruct (HF InVar) as [t E] | destruct (HF RetVar) as [t E] | exact (Hi1 y Hy)];
      simpl in E; rewrite E; intros (dq & t' & Hd); inversion Hd.
  - intros y Hy; unfold state_vals in Hy; simpl in Hy.
    destruct Hy as [<- | [<- | [<- | Hy]]];
      [destruct (HF LocVar) as [t E] | destruct (HF InVar) as [t E] | destruct (HF RetVar) as [t E] | exact (Hs y Hy)];
      simpl in E; rewrite E; intros (dq & ta & tb & Hd); inversion Hd.
Qed.
