(*! Relocations: a rearrangement of the frames that may put frame values in
    front of the anonymous values.  [le_sharp_reloc] carries a refinement
    across any relocation; [restack] (push or pop frames), [swap] (two
    disjoint places of the frames trade values) and [seat] (a dead entry of
    the top frame's reference becomes a mutable entry of a fresh label) are
    relocations.  A relocation may bring in labels of its own, [L]; they
    must be fresh in the states the refinement runs through, and
    [le_sharp_reloc_fresh] picks them step by step. *)

From Stdlib Require Import List Permutation Relations.Relation_Operators Relations.Operators_Properties PeanoNat Lia.
Require Import Mechanization.semantics.views.combined.PlusSemantics.
Require Import Mechanization.semantics.common.data.Base Mechanization.proofs.common.lib Mechanization.proofs.common.operations.CommonOperations.
Require Import Mechanization.proofs.common.syntax.Syntax Mechanization.proofs.common.operations.CommonOperations.
Require Import Mechanization.proofs.views.common.operations.ViewsOperations.
Require Import Mechanization.proofs.views.symbolic.operations.ValueOperations.
Require Import Mechanization.proofs.views.combined.PlusSemantics.
Require Import Mechanization.proofs.views.combined.Relabel.
Require Import Mechanization.proofs.views.combined.LeVarPred.
Require Import Mechanization.proofs.views.combined.FreshLabel.
Import ListNotations.

Definition spine_node (v : val) : Prop :=
  match v with
  | VPair _ _ | VLeft _ _ | VRight _ _ | VBorrow _ _ => True
  | _ => False
  end.

Definition entry_sig (b : borrow_entry) : option (tyref_mode * loc * ty) :=
  match b with
  | BMut l v => Some (TMut, l, ty_of v)
  | BShared l t => Some (TShr, l, t)
  | BDead _ => None
  end.

(** [rl_frames F F' P]: the frames [F] become [F'], and [P] goes in front of
    the anonymous values.  [rl_fp] is where a frame path goes; a path on the
    spine (a strict prefix of a moved place) stays, but its value changes
    below it. *)
Record reloc := {
  rl_frames : list frame -> list frame -> list val -> Prop;
  rl_k : nat;
  rl_fp : nat -> var -> direct_path -> full_path;
  rl_spine : nat -> var -> direct_path -> Prop
}.

(** A node a refinement may leave where a value moved out: a bottom, or a
    reference with a dead entry. *)
Definition bot_node (u : val) : Prop :=
  (exists t, u = VBot t) \/ (exists t bc, u = VBorrow t bc /\ has_dead_entry bc).

(** A path [W] valid after the entry [q] of the node at [P] is killed keeps
    that entry when written. *)
Lemma write_keeps_entry P q k o t bc b W w w0 :
  fp_applies P o (VBorrow t bc) -> vp_applies q bc b -> ~ fp_is_prefix W P ->
  fp_applies W (state_map P (kill_node q k) o) w0 ->
  exists bc', fp_applies P (state_write W o w) (VBorrow t bc') /\ vp_applies q bc' b.
Proof.
  destruct P as [va d], W as [vw dw]; intros Hp He Hpre Hw.
  assert (Hdj : fp_disjoint (vw, dw) (va, d) -> exists bc', fp_applies (va, d) (state_write (vw, dw) o w) (VBorrow t bc') /\ vp_applies q bc' b).
  { intro Hd; exists bc; split; [exact (state_map_disjoint_applies _ _ _ _ _ Hd Hp) | exact He]. }
  destruct (val_addr_eq_dec vw va) as [-> | Hne]; [| apply Hdj; intros [[E _] | [E _]]; simpl in E; congruence].
  destruct (dp_cases d dw) as [[[| seg s] ->] | [(seg & s & ->) | Hd]].
  - exfalso; apply Hpre; split; [reflexivity | exists []; rewrite !app_nil_r; reflexivity].
  - pose proof (fp_applies_below _ _ _ _ _ _ (state_map_applies _ _ _ (kill_node q k) Hp) Hw) as Hs.
    inversion Hs as [| | | | | | t' bc' q'' l a ? ? He' Hs']; subst.
    assert (Hne : q'' <> q) by (intros ->; destruct (content_upd_same _ _ _ _ He') as [b0 [_ E]]; discriminate E).
    exists (content_upd q'' (entry_map (val_map s (fun _ => w))) bc); split.
    + rewrite (state_write_nest _ _ _ _ _ _ Hp); exact (state_write_applies _ _ _ _ Hp).
    + exact (content_upd_other _ _ _ _ _ (fun E => Hne (eq_sym E)) He).
  - exfalso; apply Hpre; split; [reflexivity | exists (seg :: s); reflexivity].
  - apply Hdj; intros [[_ P] | [_ P]]; apply Hd; [right | left]; exact P.
Qed.

Lemma map_kill_back P q k o u W w :
  fp_applies P o u -> ~ fp_is_prefix W P -> fp_applies W (state_map P (kill_node q k) o) w -> fp_applies W o w.
Proof.
  destruct P as [va d], W as [vw dw]; intros Hp Hpre Hw.
  destruct (val_addr_eq_dec vw va) as [-> | Hne].
  2:{ destruct Hw as [b [Hg Hb]]; exists b; split; [| exact Hb]; simpl in *.
      rewrite (state_map_get_other (va, d) vw o _) in Hg; [exact Hg | simpl; congruence]. }
  destruct (dp_cases d dw) as [[[| seg s] ->] | [(seg & s & ->) | Hd]].
  - exfalso; apply Hpre; split; [reflexivity | exists []; rewrite !app_nil_r; reflexivity].
  - pose proof (fp_applies_below _ _ _ _ _ _ (state_map_applies _ _ _ (kill_node q k) Hp) Hw) as Hs.
    assert (Hseg : seg <> PiUnbor q).
    { intros ->; destruct u; simpl in Hs; try (inversion Hs; fail).
      inversion Hs as [| | | | | | t' bc' q'' l a ? ? He' _]; subst.
      destruct (content_upd_same _ _ _ _ He') as [b0 [_ E]]; discriminate E. }
    exact (fp_applies_app (va, d) (seg :: s) _ _ _ Hp (proj1 (kill_node_applies _ _ _ _ _ _ Hseg) Hs)).
  - exfalso; apply Hpre; split; [reflexivity | exists (seg :: s); reflexivity].
  - assert (Hj : fp_disjoint (va, d) (va, dw)) by (intros [[_ P] | [_ P]]; apply Hd; [left | right]; exact P).
    pose proof (state_map_disjoint_applies _ _ _ _ (fun _ => u) Hj Hw) as H.
    rewrite state_map_comp in H; change (fp_applies (va, dw) (state_write (va, d) o u) w) in H.
    rewrite (state_write_self _ _ _ Hp) in H; exact H.
Qed.

Lemma map_kill_write va p q k o q' w :
  ~ fp_is_prefix q' (va, p) ->
  state_write q' (state_map (va, p) (kill_node q k) o) w = state_map (va, p) (kill_node q k) (state_write q' o w).
Proof.
  intro Hp; destruct q' as [vq dq]; unfold state_write.
  destruct (val_addr_eq_dec vq va) as [-> | Hne].
  - destruct (dp_cases p dq) as [[[| seg s] ->] | [(seg & s & ->) | Hd]].
    + exfalso; apply Hp; split; [reflexivity | exists []; simpl; rewrite !app_nil_r; reflexivity].
    + rewrite !state_map_app, !state_map_comp; apply state_map_ext; intro u; apply kill_node_map.
    + exfalso; apply Hp; split; [reflexivity | exists (seg :: s); reflexivity].
    + apply state_map_comm; intros [[_ P] | [_ P]]; apply Hd; [right | left]; exact P.
  - apply state_map_comm; intros [[E _] | [E _]]; simpl in E; congruence.
Qed.

Section Reloc.
Variable R : reloc.

Definition rl_state (o o' : state) : Prop :=
  exists P, rl_frames R (frames o) (frames o') P /\ anons o' = P ++ anons o /\ abs o' = abs o.

Definition rl_path (fp : full_path) : full_path :=
  match fst fp with
  | Inframes n x => rl_fp R n x (snd fp)
  | Anon i => (Anon (rl_k R + i), snd fp)
  | InAbs _ _ => fp
  end.

Definition rl_on_spine (fp : full_path) : Prop :=
  match fst fp with
  | Inframes n x => rl_spine R n x (snd fp)
  | _ => False
  end.

Definition rl_fea (fea : full_entry_addr) : full_entry_addr :=
  fea_of (rl_path (fea_path fea)) (fea_vp fea).

Record reloc_ok (L : list loc) (ok : list frame -> Prop) : Prop := {
  rl_fun : forall F F1 F2 P1 P2, rl_frames R F F1 P1 -> rl_frames R F F2 P2 -> F1 = F2 /\ P1 = P2;
  rl_len : forall F F' P, rl_frames R F F' P -> length P = rl_k R;
  rl_get : forall o o' n x d v, rl_state o o' -> ~ rl_spine R n x d ->
    fp_applies (Inframes n x, d) o v -> fp_applies (rl_fp R n x d) o' v;
  rl_upd : forall o1 o1' o2 n x d w, rl_state o1 o1' -> ~ rl_spine R n x d ->
    state_updates (Inframes n x, d) o1 w o2 ->
    exists o2', rl_state o2 o2' /\ state_updates (rl_fp R n x d) o1' w o2';
  rl_node : forall o o' n x d u, rl_state o o' -> rl_spine R n x d -> fp_applies (Inframes n x, d) o u ->
    spine_node u /\ exists u', fp_applies (rl_fp R n x d) o' u' /\ forall l, has_mut_entry l u -> has_mut_entry l u';
  rl_spine_entry : forall o o' n x d q b l o1, rl_state o o' -> rl_spine R n x d -> entry_sig b <> None ->
    fea_applies (Inframes n x, (d, q)) o b ->
    state_updates_entry (Inframes n x, (d, q)) o (set_label l b) o1 ->
    exists b' o1', rl_state o1 o1' /\ entry_sig b' = entry_sig b /\
      fea_applies (fea_of (rl_fp R n x d) q) o' b' /\
      state_updates_entry (fea_of (rl_fp R n x d) q) o' (set_label l b') o1';
  rl_spine_kill : forall o o' o1 o1' n x d q b, rl_state o o' -> rl_state o1 o1' -> rl_spine R n x d ->
    (forall k, b <> BDead k) -> fea_applies (Inframes n x, (d, q)) o b ->
    state_updates_entry (Inframes n x, (d, q)) o (BDead (entry_mode b)) o1 ->
    fea_applies (fea_of (rl_fp R n x d) q) o' b /\
    state_updates_entry (fea_of (rl_fp R n x d) q) o' (BDead (entry_mode b)) o1' /\
    (~ dp_inside_borrowed_val d -> ~ fp_inside_borrowed_val (rl_fp R n x d));
  rl_spine_dec : forall n x d, rl_spine R n x d \/ ~ rl_spine R n x d;
  rl_locs : forall o o' l, rl_state o o' -> state_contains_loc l o' -> state_contains_loc l o \/ In l L;
  rl_unloan : forall n x d, ~ rl_spine R n x d -> In PiUnloan d -> In PiUnloan (snd (rl_fp R n x d));
  rl_not_abs : forall n x d r i, fst (rl_fp R n x d) <> InAbs r i;
  rl_move : forall o o' n x d u, rl_state o o' -> ok (frames o) -> ~ rl_spine R n x d ->
    fp_applies (Inframes n x, d) o u -> bot_node u -> ~ dp_inside_borrowed_val d ->
    ~ fp_inside_borrowed_val (rl_fp R n x d);
  rl_rel : forall l0 l1 F F' P, ~ In l0 L -> ~ In l1 L -> rl_frames R F F' P ->
    rl_frames R (map (relabel_frame l0 l1) F) (map (relabel_frame l0 l1) F') (map (relabel_val l0 l1) P)
}.

Variable L : list loc.
Variable ok : list frame -> Prop.
Hypothesis Hok : reloc_ok L ok.

Definition rl_on (o : state) (F : list frame) (P : list val) : state :=
  {| frames := F; anons := P ++ anons o; abs := abs o |}.

Lemma rl_state_inv o o' :
  rl_state o o' -> exists F P, rl_frames R (frames o) F P /\ o' = rl_on o F P.
Proof. intros (P & HF & Ha & Hb); exists (frames o'), P; split; [exact HF |]; destruct o'; simpl in *; subst; reflexivity. Qed.

Lemma rl_state_intro o F P : rl_frames R (frames o) F P -> rl_state o (rl_on o F P).
Proof. intro H; exists P; repeat split; exact H. Qed.

Lemma rl_state_det o o1 o2 : rl_state o o1 -> rl_state o o2 -> o1 = o2.
Proof.
  intros H1 H2; destruct (rl_state_inv _ _ H1) as (F1 & P1 & HF1 & ->); destruct (rl_state_inv _ _ H2) as (F2 & P2 & HF2 & ->).
  destruct (rl_fun _ _ Hok _ _ _ _ _ HF1 HF2) as [-> ->]; reflexivity.
Qed.

Lemma rl_state_frames o o' o2 :
  rl_state o o' -> frames o2 = frames o ->
  exists F P, length P = rl_k R /\ o' = rl_on o F P /\ rl_state o2 (rl_on o2 F P).
Proof.
  intros H E; destruct (rl_state_inv _ _ H) as (F & P & HF & ->).
  exists F, P; split; [exact (rl_len _ _ Hok _ _ _ HF) |]; split; [reflexivity |].
  apply rl_state_intro; rewrite E; exact HF.
Qed.

Lemma rl_get_any o o' fp v :
  rl_state o o' -> ~ rl_on_spine fp -> fp_applies fp o v -> fp_applies (rl_path fp) o' v.
Proof.
  intros H Hs Hv; destruct fp as [[n x | i | r i] d]; unfold rl_path, rl_on_spine in *; simpl in *.
  - exact (rl_get _ _ Hok _ _ _ _ _ _ H Hs Hv).
  - destruct (rl_state_inv _ _ H) as (F & P & HF & ->); destruct Hv as [b [Hg Hd]].
    exists b; split; [| exact Hd]; simpl.
    rewrite nth_error_app2 by (rewrite (rl_len _ _ Hok _ _ _ HF); lia).
    rewrite (rl_len _ _ Hok _ _ _ HF), Nat.add_comm, Nat.add_sub; exact Hg.
  - destruct (rl_state_inv _ _ H) as (F & P & HF & ->); exact Hv.
Qed.

Lemma rl_upd_any o1 o1' o2 fp w :
  rl_state o1 o1' -> ~ rl_on_spine fp -> state_updates fp o1 w o2 ->
  exists o2', rl_state o2 o2' /\ state_updates (rl_path fp) o1' w o2'.
Proof.
  intros H Hs Hu.
  assert (Hnf : (exists n x, fst fp = Inframes n x) \/ forall n x, fst fp <> Inframes n x)
    by (destruct fp as [[n x | i | r i] d]; simpl; [left; exists n, x; reflexivity | right; intros ? ? E; discriminate E ..]).
  destruct Hnf as [(n & x & Ef) | Hnf].
  { destruct fp as [va d]; simpl in Ef; subst va; exact (rl_upd _ _ Hok _ _ _ _ _ _ _ H Hs Hu). }
  pose proof Hu as Hu'; apply state_updates_write in Hu' as [[u [Hv Ht]] E].
  assert (Ef : frames o2 = frames o1) by (rewrite E; apply state_map_parts; exact Hnf).
  destruct (rl_state_frames _ _ _ H Ef) as (F & P & Hl & -> & H2).
  exists (rl_on o2 F P); split; [exact H2 |].
  apply state_updates_write; split; [exists u; split; [exact (rl_get_any _ _ _ _ H Hs Hv) | exact Ht] |].
  destruct Hv as [b [Hg _]]; rewrite E; clear E.
  destruct fp as [[n x | i | r i] d]; [exfalso; exact (Hnf n x eq_refl) | |]; unfold state_write, state_map, rl_on, rl_path in *; simpl in *.
  - rewrite Hg, nth_error_app2 by lia; rewrite <- Hl, Nat.add_comm, Nat.add_sub, Hg; simpl.
    rewrite <- (list_set_app_r P (anons o1)), Nat.add_comm, Hl; reflexivity.
  - unfold get_abs in *; simpl in *; destruct (nth_error (abs o1) r) as [a|] eqn:Ha; [| discriminate].
    rewrite Hg; reflexivity.
Qed.

Lemma rl_node_any o o' fp u : rl_state o o' -> rl_on_spine fp -> fp_applies fp o u -> spine_node u.
Proof.
  intros H Hs Hu; destruct fp as [[n x | i | r i] d]; simpl in Hs; [| contradiction | contradiction].
  exact (proj1 (rl_node _ _ Hok _ _ _ _ _ _ H Hs Hu)).
Qed.

Lemma rl_entry_any o o' fea b l o1 :
  rl_state o o' -> entry_sig b <> None -> fea_applies fea o b -> state_updates_entry fea o (set_label l b) o1 ->
  exists b' o1', rl_state o1 o1' /\ entry_sig b' = entry_sig b /\
    fea_applies (rl_fea fea) o' b' /\ state_updates_entry (rl_fea fea) o' (set_label l b') o1'.
Proof.
  intros H Hsig Hb Hu.
  assert (Hs : rl_on_spine (fea_path fea) \/ ~ rl_on_spine (fea_path fea)).
  { destruct fea as [[n x | i | r i] [d q]]; simpl; [exact (rl_spine_dec _ _ Hok n x d) | right; auto | right; auto]. }
  destruct Hs as [Hs | Hs].
  - destruct fea as [[n x | i | r i] [d q]]; simpl in Hs; try contradiction.
    exact (rl_spine_entry _ _ Hok _ _ _ _ _ _ _ _ _ H Hs Hsig Hb Hu).
  - destruct (state_updates_entry_inv _ _ _ _ Hu) as (t & bc & bc' & Hp & Hbu & Hup).
    destruct (fea_applies_inv _ _ _ Hb) as (t0 & bc0 & Hp0 & He).
    pose proof (fp_applies_det _ _ _ _ Hp Hp0) as E; injection E as -> ->.
    destruct (rl_upd_any _ _ _ _ _ H Hs Hup) as (o1' & H1 & Hup').
    pose proof (rl_get_any _ _ _ _ H Hs Hp0) as Hp'.
    exists b, o1'; split; [exact H1 |]; split; [reflexivity |]; split.
    + exact (fea_applies_at _ _ _ _ _ _ Hp' He).
    + exact (state_updates_entry_at _ _ _ _ _ _ _ _ Hp' Hbu Hup').
Qed.

Lemma rl_contains_loan o o' fp v :
  rl_state o o' -> ~ spine_node v -> fp_applies fp o v -> exists fp', fp_applies fp' o' v.
Proof.
  intros H Hn Hv.
  assert (Hs : ~ rl_on_spine fp) by (intro Hs; exact (Hn (rl_node_any _ _ _ _ H Hs Hv))).
  exists (rl_path fp); exact (rl_get_any _ _ _ _ H Hs Hv).
Qed.

Lemma rl_contains_shr o o' l v : rl_state o o' -> state_contains (VShrLoan l v) o -> state_contains (VShrLoan l v) o'.
Proof. intros H [fp Hv]; exact (rl_contains_loan _ _ _ _ H (fun x : spine_node (VShrLoan l v) => x) Hv). Qed.

Lemma has_mut_entry_shape l u u' : node_shape u' = node_shape u -> has_mut_entry l u -> has_mut_entry l u'.
Proof.
  intros E Hm; inversion Hm as [? t bc q v He]; subst; clear Hm.
  destruct u' as [| | | | | | | t' bc' | |]; simpl in E; try (destruct bc; discriminate).
  destruct bc as [q0 [l0 a0 | l0 a0 | k0] | [l0 a0 | l0 a0 | k0] [l1 a1 | l1 a1 | k1]],
           bc' as [q0' [l0' a0' | l0' a0' | k0'] | [l0' a0' | l0' a0' | k0'] [l1' a1' | l1' a1' | k1']];
    simpl in E; try discriminate; injection E; intros; subst; inversion He; subst; econstructor; constructor.
Qed.

Lemma rl_contains_mut_bor o o' l : rl_state o o' -> state_contains_mut_bor l o -> state_contains_mut_bor l o'.
Proof.
  intros H Hc; inversion Hc as [? ? fp v Hv Hm]; subst.
  destruct fp as [[n x | i | r i] d].
  1: destruct (rl_spine_dec _ _ Hok n x d) as [Hs | Hs].
  1: destruct (rl_node _ _ Hok _ _ _ _ _ _ H Hs Hv) as [_ (u' & Hu' & E)];
     exact (SCMB _ _ _ _ Hu' (E _ Hm)).
  all: refine (SCMB _ _ _ _ (rl_get_any _ _ _ _ H _ Hv) Hm); simpl; auto.
Qed.

Lemma rl_not_contains_loc o o' l : rl_state o o' -> ~ state_contains_loc l o -> ~ In l L -> ~ state_contains_loc l o'.
Proof. intros H Hn HL Hc; destruct (rl_locs _ _ Hok _ _ _ H Hc) as [C | C]; [exact (Hn C) | exact (HL C)]. Qed.

Lemma rl_fixed o1 o1' o2 o2' :
  rl_state o1 o1' -> rl_state o2 o2' -> frames o2 = frames o1 ->
  exists F P, o1' = rl_on o1 F P /\ o2' = rl_on o2 F P.
Proof.
  intros H1 H2 E; destruct (rl_state_frames _ _ _ H1 E) as (F & P & _ & -> & H2').
  exists F, P; split; [reflexivity | exact (rl_state_det _ _ _ H2 H2')].
Qed.

Lemma rl_upd_det o1 o1' o2 o2' fp w :
  rl_state o1 o1' -> rl_state o2 o2' -> ~ rl_on_spine fp -> state_updates fp o1 w o2 ->
  state_updates (rl_path fp) o1' w o2'.
Proof.
  intros H1 H2 Hs Hu; destruct (rl_upd_any _ _ _ _ _ H1 Hs Hu) as (o2'' & H2' & Hu').
  rewrite (rl_state_det _ _ _ H2 H2'); exact Hu'.
Qed.

Lemma rl_not_spine_updates o1 o2 fp w o2' :
  rl_state o2 o2' -> state_updates fp o1 w o2 -> ~ spine_node w -> ~ rl_on_spine fp.
Proof. intros H Hu Hn Hs; exact (Hn (rl_node_any _ _ _ _ H Hs (state_updates_applies _ _ _ _ Hu))). Qed.

Lemma le_anons_perm F an an' ab : Permutation an an' ->
  le_sharp {| frames := F; anons := an; abs := ab |} {| frames := F; anons := an'; abs := ab |}.
Proof. intro Hp; apply rt_step, LePermAnons, Hp. Qed.

Lemma rl_replace feas olds news o o' o1' :
  replace_entries_at feas olds news o o' ->
  Forall2 (fun b b' => exists l t l', b = BShared l t /\ b' = BShared l' t) olds news ->
  rl_state o o1' ->
  exists o2', rl_state o' o2' /\ replace_entries_at (map rl_fea feas) olds news o1' o2'.
Proof.
  intro Hr; revert o1'; induction Hr as [o | feas bs bs' fea b b' o o' o'' Hr IH Hfa Hup]; intros o1' HF H.
  - exists o1'; split; [exact H | constructor].
  - inversion HF as [| ? ? ? ? (l & t & l' & -> & ->) HF']; subst.
    destruct (IH _ HF' H) as (om & Hm & Hrm).
    destruct (rl_entry_any _ _ _ (BShared l t) l' _ Hm ltac:(simpl; discriminate) Hfa Hup) as (b2 & o2' & H2 & Hsig & Hfa2 & Hup2).
    destruct b2 as [? ? | l2 t2 | ?]; simpl in Hsig; try discriminate; injection Hsig as -> ->.
    exists o2'; split; [exact H2 |]; simpl; econstructor; [exact Hrm | exact Hfa2 | exact Hup2].
Qed.

Lemma Forall2_repeat_shared n l0 l1 t :
  Forall2 (fun b b' => exists l t l', b = BShared l t /\ b' = BShared l' t) (repeat (BShared l0 t) n) (repeat (BShared l1 t) n).
Proof. induction n; simpl; constructor; [exists l0, t, l1; split; reflexivity | exact IHn]. Qed.

Lemma rl_move_any o o' fp u :
  rl_state o o' -> ok (frames o) -> ~ rl_on_spine fp -> fp_applies fp o u -> bot_node u ->
  ~ (fp_inside_region_abs fp \/ fp_inside_borrowed_val fp) ->
  ~ (fp_inside_region_abs (rl_path fp) \/ fp_inside_borrowed_val (rl_path fp)).
Proof.
  intros H Hk Hs Hv Hbn Hin; destruct fp as [[n x | i | r i] d]; unfold rl_path in *; simpl in *.
  - intros [[r' [i' E]] | Hb]; [exact (rl_not_abs _ _ Hok n x d r' i' E) |].
    refine (rl_move _ _ Hok _ _ _ _ _ _ H Hk Hs Hv Hbn _ Hb); intro Hd; apply Hin; right; exact Hd.
  - intros [[r' [i' E]] | Hb]; [discriminate | apply Hin; right; exact Hb].
  - exfalso; apply Hin; left; exists r, i; reflexivity.
Qed.

Lemma rl_kill_any o o' o1 o1' fea b :
  rl_state o o' -> rl_state o1 o1' -> ok (frames o1) -> (forall k, b <> BDead k) -> fea_applies fea o b ->
  state_updates_entry fea o (BDead (entry_mode b)) o1 ->
  ~ (fp_inside_region_abs (fea_path fea) \/ fp_inside_borrowed_val (fea_path fea)) ->
  fea_applies (rl_fea fea) o' b /\ state_updates_entry (rl_fea fea) o' (BDead (entry_mode b)) o1' /\
  ~ (fp_inside_region_abs (rl_path (fea_path fea)) \/ fp_inside_borrowed_val (rl_path (fea_path fea))).
Proof.
  intros H H1 Hk Hl Hb Hu Hin.
  assert (Hs : rl_on_spine (fea_path fea) \/ ~ rl_on_spine (fea_path fea)).
  { destruct fea as [[n x | i | r i] [d q]]; simpl; [exact (rl_spine_dec _ _ Hok n x d) | right; auto | right; auto]. }
  destruct Hs as [Hs | Hs].
  - destruct fea as [[n x | i | r i] [d q]]; simpl in Hs; try contradiction.
    destruct (rl_spine_kill _ _ Hok _ _ _ _ _ _ _ _ _ H H1 Hs Hl Hb Hu) as (Hb' & Hu' & Hbv).
    split; [exact Hb' |]; split; [exact Hu' |]; unfold rl_path; simpl.
    intros [[r' [i' E]] | Hd]; [exact (rl_not_abs _ _ Hok n x d r' i' E) |].
    exact (Hbv (fun C => Hin (or_intror C)) Hd).
  - destruct (state_updates_entry_inv _ _ _ _ Hu) as (t & bc & bc' & Hp & Hbu & Hup).
    destruct (fea_applies_inv _ _ _ Hb) as (t0 & bc0 & Hp0 & He).
    pose proof (fp_applies_det _ _ _ _ Hp Hp0) as E; injection E as -> ->.
    destruct (rl_upd_any _ _ _ _ _ H Hs Hup) as (o1'' & H1' & Hup').
    rewrite (rl_state_det _ _ _ H1' H1) in Hup'.
    pose proof (rl_get_any _ _ _ _ H Hs Hp0) as Hp'.
    split; [exact (fea_applies_at _ _ _ _ _ _ Hp' He) |].
    split; [exact (state_updates_entry_at _ _ _ _ _ _ _ _ Hp' Hbu Hup') |].
    refine (rl_move_any _ _ _ _ H1 Hk Hs (state_updates_applies _ _ _ _ Hup) _ Hin).
    right; exists t0, bc'; split; [reflexivity | exists (fea_vp fea), (entry_mode b); exact (borrow_updates_new _ _ _ _ Hbu)].
Qed.

Lemma rl_not_abs_any fp : ~ fp_inside_region_abs fp -> ~ fp_inside_region_abs (rl_path fp).
Proof.
  intros Hn [r' [i' E]]; destruct fp as [[n x | i | r i] d]; unfold rl_path in *; simpl in *.
  - exact (rl_not_abs _ _ Hok n x d r' i' E).
  - discriminate.
  - apply Hn; exists r, i; reflexivity.
Qed.

Lemma rl_inside_any fp :
  ~ rl_on_spine fp -> fp_inside_region_abs fp \/ fp_inside_shared_loan fp ->
  fp_inside_region_abs (rl_path fp) \/ fp_inside_shared_loan (rl_path fp).
Proof.
  intros Hs [[r' [i' E]] | Hu]; destruct fp as [[n x | i | r i] d]; unfold rl_path in *; simpl in *;
    try discriminate.
  - left; exists r, i; reflexivity.
  - right; exact (rl_unloan _ _ Hok n x d Hs Hu).
  - right; exact Hu.
  - left; exists r, i; reflexivity.
Qed.

Lemma le1_reloc o1 o2 o1' o2' :
  le1 o1 o2 -> rl_state o1 o1' -> rl_state o2 o2' -> ok (frames o2) ->
  (forall l, In l L -> ~ state_contains_loc l o1 /\ ~ state_contains_loc l o2) ->
  le_sharp o1' o2'.
Proof.
  intros Hle H1 H2 Hk Hav.
  destruct Hle as [frame v anons' abs' a Hta | fp v ov os Hv Hu Hnl Hnb Hni Hnp | fp ov ob v Hv Hu Hol Hin Hnp
                  | fea l v o o' Hna Hnbv Hb Hu
                  | frame anons' abs_tl a0 a1 a Hm | l0 l1 fea v ob0 ob1 Hf Hb Hu | o o' fp l v Hin Hgb Hnc
                  | n l0 l1 v o o' Hf Hnb Hnm Hnbr Hc Hrep | frame anons' abs1 abs2 Hp | frame anons' a a' abs_tl Hp
                  | frame anons1 anons2 abs' Hp | frame anons' abs_tl a l t Hcov | frame anons' abs'
                  | t o | t bc o Had | o l v Hc | l0 l1 o Hpre Hf].
  (* LeToAbs *)
  - destruct (rl_fixed _ _ _ _ H1 H2 eq_refl) as (F & P & -> & ->); unfold rl_on; simpl.
    eapply rt_trans; [apply le_anons_perm, Permutation_sym, Permutation_middle |].
    apply rt_step, LeToAbs; exact Hta.
  (* LeToSymbolic *)
  - assert (Hs : ~ rl_on_spine fp) by (apply (rl_not_spine_updates _ _ _ _ _ H2 Hu); simpl; destruct (ty_of v); simpl; auto).
    apply rt_step; eapply LeToSymbolic; [exact (rl_get_any _ _ _ _ H1 Hs Hv) | exact (rl_upd_det _ _ _ _ _ _ H1 H2 Hs Hu) | assumption ..].
  (* LeMoveValue *)
  - destruct (rl_state_frames _ _ ob H2 eq_refl) as (F & P & _ & -> & Hob).
    assert (Hs : ~ rl_on_spine fp) by (apply (rl_not_spine_updates _ _ _ _ _ Hob Hu); simpl; auto).
    eapply rt_trans; [apply rt_step, (LeMoveValue (rl_path fp) o1' (rl_on ob F P) v) |].
    + exact (rl_get_any _ _ _ _ H1 Hs Hv).
    + exact (rl_upd_det _ _ _ _ _ _ H1 Hob Hs Hu).
    + exact Hol.
    + exact (rl_move_any _ _ _ _ Hob Hk Hs (state_updates_applies _ _ _ _ Hu) (or_introl (ex_intro _ _ eq_refl)) Hin).
    + exact Hnp.
    + apply le_anons_perm, Permutation_middle.
  (* LeMoveEntry *)
  - destruct (rl_state_frames _ _ o' H2 eq_refl) as (F & P & _ & -> & Hob).
    destruct (rl_kill_any _ _ _ _ _ _ H1 Hob Hk (fun k (E : BMut l v = BDead k) => ltac:(discriminate E)) Hb Hu (fun C => match C with or_introl C' => Hna C' | or_intror C' => Hnbv C' end))
      as (Hb' & Hu' & Hin').
    eapply rt_trans; [apply rt_step, (LeMoveEntry (rl_fea fea) l v o1' (rl_on o' F P)) |].
    + unfold rl_fea; rewrite fea_path_of; intro C; exact (Hin' (or_introl C)).
    + unfold rl_fea; rewrite fea_path_of; intro C; exact (Hin' (or_intror C)).
    + exact Hb'.
    + exact Hu'.
    + apply le_anons_perm, Permutation_middle.
  (* LeMergeAbs *)
  - destruct (rl_fixed _ _ _ _ H1 H2 eq_refl) as (F & P & -> & ->); apply rt_step, LeMergeAbs; exact Hm.
  (* LeReborrowMutBorrow *)
  - destruct (rl_entry_any _ _ _ (BMut l0 v) l1 _ H1 ltac:(simpl; discriminate) Hb Hu) as (b' & ob1' & Hr1 & Hsig & Hb' & Hu').
    destruct b' as [l' v' | ? ? | ?]; simpl in Hsig; try discriminate; injection Hsig as -> Ety.
    destruct (rl_state_frames _ _ ob1 H2 eq_refl) as (F & P & _ & -> & Hob).
    rewrite (rl_state_det _ _ _ Hr1 Hob) in Hu'.
    eapply rt_trans; [apply rt_step, (LeReborrowMutBorrow l0 l1 (rl_fea fea) v' o1' (rl_on ob1 F P)) |].
    + apply (rl_not_contains_loc _ _ _ H1 Hf); intro HL; apply (proj2 (Hav l1 HL)).
      refine (SCL _ (Anon 0, [PiUnbor VPEpsilon]) (VMutLoan l1 (ty_of v)) _ _ (IsMutLoan _ _)).
      eexists; split; [reflexivity | eapply DPUnbor; [apply EntrySingle | constructor]].
    + exact Hb'.
    + exact Hu'.
    + rewrite Ety; apply le_anons_perm, Permutation_middle.
  (* LeEndSharedLoan *)
  - pose proof (give_back_applies _ _ _ _ _ Hgb) as Hv.
    assert (Hs : ~ rl_on_spine fp) by (intro Hs; exact (rl_node_any _ _ _ _ H1 Hs Hv)).
    apply rt_step; apply (LeEndSharedLoan o1' o2' (rl_path fp) l v); [exact (rl_inside_any _ Hs Hin) | |].
    2: apply (rl_not_contains_loc _ _ _ H2 Hnc); intro HL; exact (proj1 (Hav l HL) (SCL _ _ _ _ Hv (IsShrLoan _ _))).
    inversion Hgb as [fp' w0 o0 v0 o0' Hni Hw Hu | v0 e FR an abs_hd a_hd a_tl abs_tl Hnl]; subst.
    + apply GiveBackInPlace;
        [exact (rl_not_abs_any _ Hni) | exact (rl_get_any _ _ _ _ H1 Hs Hv) | exact (rl_upd_det _ _ _ _ _ _ H1 H2 Hs Hu)].
    + destruct (rl_fixed _ _ _ _ H1 H2 eq_refl) as (F & P & -> & ->); unfold rl_on, rl_path; simpl.
      apply GiveBackAbs; exact Hnl.
  (* LeReborrowSharedBorrow *)
  - destruct Hrep as [feas Hrep].
    destruct (rl_replace _ _ _ _ _ _ Hrep (Forall2_repeat_shared _ _ _ _) H1) as (o'' & Ho'' & Hrep').
    destruct (rl_state_frames _ _ o' H2 eq_refl) as (F & P & _ & -> & Ho).
    rewrite (rl_state_det _ _ _ Ho'' Ho) in Hrep'.
    apply rt_step, (LeReborrowSharedBorrow n l0 l1 v o1' (rl_on o' F P)); try assumption.
    + apply (rl_not_contains_loc _ _ _ H1 Hf); intro HL; apply (proj2 (Hav l1 HL)).
      refine (SCL _ (InAbs 0 1, []) (VShrLoan l1 (strip_outer_loans v)) _ _ (IsShrLoan _ _)); eexists; split; [reflexivity | constructor].
    + exact (rl_contains_shr _ _ _ _ H1 Hc).
    + exists (map rl_fea feas); exact Hrep'.
  (* LePermAbs *)
  - destruct (rl_fixed _ _ _ _ H1 H2 eq_refl) as (F & P & -> & ->); apply rt_step, LePermAbs; exact Hp.
  (* LePermInAbs *)
  - destruct (rl_fixed _ _ _ _ H1 H2 eq_refl) as (F & P & -> & ->); apply rt_step, LePermInAbs; exact Hp.
  (* LePermAnons *)
  - destruct (rl_fixed _ _ _ _ H1 H2 eq_refl) as (F & P & -> & ->); apply le_anons_perm, Permutation_app_head, Hp.
  (* LeAbsDropCoveredBorrow *)
  - destruct (rl_fixed _ _ _ _ H1 H2 eq_refl) as (F & P & -> & ->); unfold rl_on; simpl.
    apply rt_step, LeAbsDropCoveredBorrow.
    destruct Hcov as [l0 t0 v Hin Hc Hli]; apply (CoversUnder _ _ _ l0 t0 v Hin); [| exact Hli].
    refine (rl_contains_shr {| frames := frame; anons := anons'; abs := a :: abs_tl |} _ _ _ _ Hc).
    destruct H1 as (P' & HF & Ha & _); simpl in *; apply app_inv_tail in Ha; subst P'.
    exact (rl_state_intro {| frames := frame; anons := anons'; abs := a :: abs_tl |} F P HF).
  (* LeEmptyAbs *)
  - destruct (rl_fixed _ _ _ _ H1 H2 eq_refl) as (F & P & -> & ->); apply rt_step, LeEmptyAbs.
  (* LeAnonValue *)
  - destruct (rl_fixed _ _ _ _ H1 H2 eq_refl) as (F & P & -> & ->).
    eapply rt_trans; [apply rt_step, (LeAnonValue t) |]; apply le_anons_perm, Permutation_middle.
  (* LeAnonDead *)
  - destruct (rl_fixed _ _ _ _ H1 H2 eq_refl) as (F & P & -> & ->).
    eapply rt_trans; [apply rt_step, (LeAnonDead t bc _ Had) |]; apply le_anons_perm, Permutation_middle.
  (* LeFreshSharedBorrow *)
  - destruct (rl_fixed _ _ _ _ H1 H2 eq_refl) as (F & P & -> & ->).
    eapply rt_trans; [apply rt_step, LeFreshSharedBorrow, (rl_contains_shr _ _ _ _ H1 Hc) |].
    apply le_anons_perm, Permutation_middle.
  (* LeRename *)
  - assert (HL0 : ~ In l0 L).
    { intro HL; apply (proj1 (Hav l0 HL)); destruct Hpre as [Hs | [Hml _]].
      - inversion Hs as [? ? fp w Hw Hi]; subst; inversion Hi; subst; exact (SCL _ _ _ _ Hw (IsShrLoan _ _)).
      - inversion Hml as [? ? fp t Hw]; subst; exact (SCL _ _ _ _ Hw (IsMutLoan _ _)). }
    assert (HL1 : ~ In l1 L).
    { intro HL; apply (proj2 (Hav l1 HL)), (proj2 (scl_relabel l0 l1 l1 o)).
      replace (ren l0 l1 l1) with l0 by (unfold ren; destruct (Nat.eqb_spec l1 l0) as [-> | _]; [reflexivity | rewrite Nat.eqb_refl; reflexivity]).
      destruct Hpre as [Hs | [Hml _]].
      - inversion Hs as [? ? fp w Hw Hi]; subst; inversion Hi; subst; exact (SCL _ _ _ _ Hw (IsShrLoan _ _)).
      - inversion Hml as [? ? fp t Hw]; subst; exact (SCL _ _ _ _ Hw (IsMutLoan _ _)). }
    destruct (rl_state_inv _ _ H1) as (F & P & HF & ->).
    assert (Hrel : rl_state (relabel_state l0 l1 o) (relabel_state l0 l1 (rl_on o F P))).
    { exists (map (relabel_val l0 l1) P); split; [exact (rl_rel _ _ Hok l0 l1 _ _ _ HL0 HL1 HF) |].
      unfold rl_on, relabel_state; simpl; rewrite map_app; split; reflexivity. }
    rewrite (rl_state_det _ _ _ H2 Hrel); apply rt_step, LeRename.
    + destruct Hpre as [Hs | [Hml Hmb]]; [left | right; split].
      * inversion Hs as [? ? fp w Hw Hi]; subst; inversion Hi; subst.
        destruct (rl_contains_loan _ _ _ _ H1 (fun x : spine_node (VShrLoan l0 _) => x) Hw) as [fp' Hw'].
        exact (SCSL _ _ fp' _ Hw' (IsShrLoan_ _ _)).
      * inversion Hml as [? ? fp t Hw]; subst.
        destruct (rl_contains_loan _ _ _ _ H1 (fun x : spine_node (VMutLoan l0 t) => x) Hw) as [fp' Hw'].
        exact (SCML _ _ fp' _ Hw').
      * exact (rl_contains_mut_bor _ _ _ H1 Hmb).
    + exact (rl_not_contains_loc _ _ _ H1 Hf HL1).
Qed.

Theorem le_sharp_reloc :
  (forall l, ~ In l L) ->
  (forall a b b', le1 a b -> rl_state b b' -> ok (frames b) -> exists a', rl_state a a' /\ ok (frames a)) ->
  forall ol or or', le_sharp ol or -> rl_state or or' -> ok (frames or) ->
  exists ol', rl_state ol ol' /\ ok (frames ol) /\ le_sharp ol' or'.
Proof.
  intros HL Hdown ol or or' Hle; apply clos_rt_rt1n in Hle; revert or'.
  induction Hle as [o | o1 o2 o3 H12 H23 IH]; intros or' Hr Hk.
  - exists or'; split; [exact Hr |]; split; [exact Hk | apply rt_refl].
  - destruct (IH _ Hr Hk) as (o2' & H2 & Hk2 & Hle2).
    destruct (Hdown _ _ _ H12 H2 Hk2) as (o1' & H1 & Hk1).
    exists o1'; split; [exact H1 |]; split; [exact Hk1 |].
    exact (rt_trans _ _ _ _ _ (le1_reloc _ _ _ _ H12 H1 H2 Hk2 (fun l Hl => False_ind _ (HL l Hl))) Hle2).
Qed.

End Reloc.

(** * A relocation that brings in one fresh label

    [R l] relocates with a label [l] of its own.  Along the refinement the
    label is picked afresh at every step, and [LeRename] turns one choice
    into the next: [R l] of a state is [R l'] of it relabelled, and holds
    the label as a shared loan or as a mutable loan with its entry. *)
Theorem le_sharp_reloc_fresh (R : loc -> reloc) (ok : list frame -> Prop) (Inv : state -> Prop) :
  (forall l, reloc_ok (R l) [l] ok) -> (forall a b, le1 a b -> Inv a -> Inv b) ->
  (forall l l' o o', ~ state_contains_loc l o -> ~ state_contains_loc l' o ->
     rl_state (R l) o o' -> rl_state (R l') o (relabel_state l l' o')) ->
  (forall l o o', rl_state (R l) o o' ->
     state_contains_shr_loan l o' \/ (state_contains_mut_loan l o' /\ state_contains_mut_bor l o')) ->
  (forall l a b b', ~ state_contains_loc l a -> ~ state_contains_loc l b -> Inv a ->
     le1 a b -> rl_state (R l) b b' -> ok (frames b) -> exists a', rl_state (R l) a a' /\ ok (frames a)) ->
  forall ol or or' lr, Inv ol -> le_sharp ol or -> ~ state_contains_loc lr or -> rl_state (R lr) or or' -> ok (frames or) ->
  exists l ol', ~ state_contains_loc l ol /\ rl_state (R l) ol ol' /\ ok (frames ol) /\ le_sharp ol' or'.
Proof.
  intros Hok Hinv Hren Hmint Hdown ol or or' lr Hi Hle; apply clos_rt_rt1n in Hle; revert Hi or' lr.
  induction Hle as [o | a b or Hab Hbor IH]; intros Hi or' lr Hfr Hr Hk.
  - exists lr, or'; split; [exact Hfr |]; split; [exact Hr |]; split; [exact Hk | apply rt_refl].
  - destruct (IH (Hinv _ _ Hab Hi) _ _ Hfr Hr Hk) as (lb & b' & Hfb & Hb' & Hkb & Hle').
    destruct (fresh_label [a; b] lb) as (la & Hgt & Hfa).
    assert (Hfaa : ~ state_contains_loc la a) by (apply Hfa; left; reflexivity).
    assert (Hfab : ~ state_contains_loc la b) by (apply Hfa; right; left; reflexivity).
    pose proof (Hren lb la b b' Hfb Hfab Hb') as Hb''.
    set (X := relabel_state lb la b') in Hb''.
    destruct (Hdown la a b _ Hfaa Hfab Hi Hab Hb'' Hkb) as (a' & Ha' & Hka).
    assert (Hav : forall l, In l [la] -> ~ state_contains_loc l a /\ ~ state_contains_loc l b)
      by (intros l [<- | []]; split; assumption).
    exists la, a'; split; [exact Hfaa |]; split; [exact Ha' |]; split; [exact Hka |].
    eapply rt_trans; [exact (le1_reloc (R la) [la] ok (Hok la) _ _ _ _ Hab Ha' Hb'' Hkb Hav) |].
    eapply rt_trans; [| exact Hle'].
    assert (E : b' = relabel_state la lb X) by (unfold X; rewrite relabel_state_sym, relabel_state_invol; reflexivity).
    rewrite E; apply rt_step, LeRename; [exact (Hmint la b _ Hb'') |].
    intro Hc; unfold X in Hc; apply (proj1 (scl_relabel _ _ _ _)) in Hc.
    replace (ren lb la lb) with la in Hc by (unfold ren; rewrite Nat.eqb_refl; reflexivity).
    destruct (rl_locs _ _ _ (Hok lb) _ _ _ Hb' Hc) as [C | [C | []]]; [exact (Hfab C) | lia].
Qed.

Arguments rl_state : clear implicits.
Arguments rl_path : clear implicits.

(** * Pushing and popping frames *)

Definition var_idx (x : var) : nat :=
  match x with RetVar => 0 | InVar => 1 | LocVar => 2 end.

(** Where a frame's slot lands among its frame's values. *)
Definition slot_idx (n : nat) (x : var) : nat := 3 * n + var_idx x.
Arguments slot_idx : simpl never.

(** The order the exit of a call puts a frame's values in front of the anonymous values. *)
Definition frame_vals (f : frame) : list val := [retv f; inv f; locv f].

Lemma length_frame_vals Fs : length (flat_map frame_vals Fs) = 3 * length Fs.
Proof. induction Fs; simpl; [reflexivity | rewrite IHFs; lia]. Qed.

Lemma nth_frame_vals Fs n x : nth_error (flat_map frame_vals Fs) (slot_idx n x) = option_map (frame_get x) (nth_error Fs n).
Proof.
  revert n; induction Fs as [| f Fs IH]; intro n; [destruct n, x; reflexivity |].
  destruct n as [| n]; [destruct x; reflexivity |].
  replace (slot_idx (S n) x) with (S (S (S (slot_idx n x)))) by (unfold slot_idx; lia); exact (IH n).
Qed.

Lemma nth_frame_vals_inv Fs j v :
  nth_error (flat_map frame_vals Fs) j = Some v ->
  exists n x f, j = slot_idx n x /\ nth_error Fs n = Some f /\ frame_get x f = v.
Proof.
  revert j; induction Fs as [| f Fs IH]; intros j H; [destruct j; discriminate |].
  destruct j as [| [| [| j]]]; simpl in H.
  - exists 0, RetVar, f; injection H; auto.
  - exists 0, InVar, f; injection H; auto.
  - exists 0, LocVar, f; injection H; auto.
  - destruct (IH j H) as (n & x & f' & -> & Hn & Hv); exists (S n), x, f'; split; [unfold slot_idx; lia | split; assumption].
Qed.

Lemma frame_vals_set Fs n x f v :
  nth_error Fs n = Some f ->
  flat_map frame_vals (list_set n (frame_set x v f) Fs) = list_set (slot_idx n x) v (flat_map frame_vals Fs).
Proof.
  revert n; induction Fs as [| g Fs IH]; intros n H; [destruct n; discriminate |].
  destruct n as [| n]; simpl in H.
  - injection H as <-; destruct x; reflexivity.
  - replace (slot_idx (S n) x) with (S (S (S (slot_idx n x)))) by (unfold slot_idx; lia); simpl; rewrite (IH n H); reflexivity.
Qed.

Section Restack.
Variable m : nat.
Variable Fb : list frame.
Hypothesis HFb : forall f x, In f Fb -> val_has_no_locs (frame_get x f).

Definition rs_va (n : nat) (x : var) : val_addr :=
  if n <? m then Anon (slot_idx n x) else Inframes (length Fb + (n - m)) x.

(** The top [m] frames go in front of the anonymous values, [Fb] goes on top. *)
Definition restack : reloc := {|
  rl_frames := fun F F' P => m <= length F /\ F' = Fb ++ skipn m F /\ P = flat_map frame_vals (firstn m F);
  rl_k := 3 * m;
  rl_fp := fun n x d => (rs_va n x, d);
  rl_spine := fun _ _ _ => False |}.

Lemma restack_get o o' n x :
  rl_state restack o o' -> state_get_va (rs_va n x) o' = state_get_va (Inframes n x) o.
Proof.
  intros (P & (Hm & EF & EP) & Ha & _); unfold rs_va; simpl.
  destruct (Nat.ltb_spec n m) as [Hn | Hn]; simpl; rewrite ?Ha, ?EF.
  - rewrite nth_error_app1 by (rewrite EP, length_frame_vals, firstn_length_le by exact Hm; unfold slot_idx; destruct x; simpl; lia).
    rewrite EP, nth_frame_vals, nth_error_firstn; destruct (Nat.ltb_spec n m); [reflexivity | lia].
  - rewrite nth_error_app2 by lia; rewrite nth_error_skipn; f_equal; f_equal; f_equal; lia.
Qed.

Lemma restack_set o o' n x f r :
  rl_state restack o o' -> nth_error (frames o) n = Some f ->
  rl_state restack (state_set_fun (Inframes n x) r o) (state_set_fun (rs_va n x) r o').
Proof.
  intros (P & (Hm & EF & EP) & Ha & Hb) Hf.
  assert (Hg := restack_get o o' n x (ex_intro _ P (conj (conj Hm (conj EF EP)) (conj Ha Hb)))).
  simpl in Hg; rewrite Hf in Hg.
  exists (if n <? m then list_set (slot_idx n x) r P else P); unfold state_set_fun at 1; simpl; rewrite Hf; simpl.
  unfold rs_va in *; destruct (Nat.ltb_spec n m) as [Hn | Hn]; simpl in *.
  - split; [split; [rewrite length_list_set; exact Hm | split] | split; [| exact Hb]].
    + rewrite skipn_list_set; destruct (Nat.ltb_spec n m); [exact EF | lia].
    + rewrite firstn_list_set; destruct (Nat.ltb_spec n m); [| lia].
      rewrite EP, frame_vals_set; [reflexivity | rewrite nth_error_firstn; destruct (Nat.ltb_spec n m); [exact Hf | lia]].
    + rewrite Ha, list_set_app_l; [reflexivity |].
      rewrite EP, length_frame_vals, firstn_length_le by exact Hm; unfold slot_idx; destruct x; simpl; lia.
  - assert (Hf' : nth_error (frames o') (length Fb + (n - m)) = Some f).
    { rewrite EF, nth_error_app2 by lia; rewrite nth_error_skipn; replace (m + (length Fb + (n - m) - length Fb)) with n by lia; exact Hf. }
    rewrite Hf'; simpl; split; [split; [rewrite length_list_set; exact Hm | split] | split; [exact Ha | exact Hb]].
    + rewrite EF, skipn_list_set, list_set_app_r; destruct (Nat.ltb_spec n m); [lia | reflexivity].
    + rewrite firstn_list_set; destruct (Nat.ltb_spec n m); [lia | exact EP].
Qed.

Lemma restack_ok : reloc_ok restack [] (fun _ => True).
Proof.
  constructor; simpl.
  - intros F F1 F2 P1 P2 (_ & -> & ->) (_ & -> & ->); split; reflexivity.
  - intros F F' P (Hm & _ & ->); rewrite length_frame_vals, firstn_length_le by exact Hm; reflexivity.
  - intros o o' n x d v H _ [big [Hg Hd]]; exists big; split; [simpl; rewrite (restack_get _ _ _ _ H); exact Hg | exact Hd].
  - intros o1 o1' o2 n x d w H _ Hu.
    pose proof Hu as Hu'; apply state_updates_write in Hu' as [[u [[big [Hg Hd]] Ht]] E].
    pose proof Hg as Hg0; simpl in Hg; destruct (nth_error (frames o1) n) as [f|] eqn:Hf; [| discriminate].
    rewrite (state_write_root _ _ _ _ _ Hg0) in E.
    assert (Hg1 : state_get_va (rs_va n x) o1' = Some big) by (rewrite (restack_get _ _ _ _ H); exact Hg0).
    exists (state_set_fun (rs_va n x) (val_set d big w) o1'); split.
    + rewrite E; exact (restack_set _ _ _ _ _ _ H Hf).
    + apply state_updates_write; split.
      * exists u; split; [exists big; split; [exact Hg1 | exact Hd] | exact Ht].
      * symmetry; exact (state_write_root _ _ _ _ _ Hg1).
  - intros; contradiction.
  - intros; contradiction.
  - intros; contradiction.
  - intros; right; auto.
  - intros o o' l H Hc; left; inversion Hc as [? [va d] v ? [big [Hg Hd]] Hb]; subst.
    destruct H as (P & (Hm & EF & EP) & Ha & Hab).
    assert (Hin : forall va0, state_get_va va0 o = Some big -> state_contains_loc l o)
      by (intros va0 Hg0; exact (SCL _ (va0, d) v _ (ex_intro _ big (conj Hg0 Hd)) Hb)).
    destruct va as [i x | j | r i]; simpl in Hg.
    + rewrite EF in Hg; destruct (Nat.ltb_spec i (length Fb)) as [Hi | Hi].
      * rewrite nth_error_app1 in Hg by exact Hi.
        destruct (nth_error Fb i) as [f|] eqn:Hf; [| discriminate]; injection Hg as <-.
        exfalso; exact (HFb f x (nth_error_In _ _ Hf) l (VCL _ _ _ _ Hd Hb)).
      * rewrite nth_error_app2, nth_error_skipn in Hg by exact Hi.
        apply (Hin (Inframes (m + (i - length Fb)) x)); exact Hg.
    + rewrite Ha in Hg; destruct (Nat.ltb_spec j (length P)) as [Hj | Hj].
      * rewrite nth_error_app1 in Hg by exact Hj; rewrite EP in Hg.
        destruct (nth_frame_vals_inv _ _ _ Hg) as (n & x & f & -> & Hn & Hx).
        rewrite nth_error_firstn in Hn; destruct (n <? m); [| discriminate].
        apply (Hin (Inframes n x)); simpl; rewrite Hn; simpl; rewrite Hx; reflexivity.
      * rewrite nth_error_app2 in Hg by exact Hj; apply (Hin (Anon (j - length P))); exact Hg.
    + apply (Hin (InAbs r i)); unfold get_abs in *; simpl in *; rewrite Hab in Hg; exact Hg.
  - intros n x d _ H; exact H.
  - intros n x d r i; unfold rs_va; destruct (n <? m); discriminate.
  - intros o o' n x d u _ _ _ _ _ Hn; exact Hn.
  - intros l0 l1 F F' P _ _ (Hm & -> & ->); split; [rewrite length_map; exact Hm |]; split.
    + rewrite map_app, skipn_map; f_equal.
      rewrite <- (map_id Fb) at 2; apply map_ext_in; intros [lv iv rv] Hf.
      unfold relabel_frame; simpl; rewrite !relabel_val_absent; try reflexivity;
        first [ exact (HFb _ LocVar Hf _) | exact (HFb _ InVar Hf _) | exact (HFb _ RetVar Hf _) ].
    + rewrite firstn_map; generalize (firstn m F); intro Fs; induction Fs as [| f Fs IH]; [reflexivity |].
      simpl; rewrite IH; reflexivity.
Qed.

Lemma restack_exists o : m <= length (frames o) ->
  rl_state restack o (rl_on o (Fb ++ skipn m (frames o)) (flat_map frame_vals (firstn m (frames o)))).
Proof. intro Hm; apply rl_state_intro; simpl; repeat split; exact Hm. Qed.

Theorem le_sharp_restack ol or or' :
  le_sharp ol or -> rl_state restack or or' -> exists ol', rl_state restack ol ol' /\ le_sharp ol' or'.
Proof.
  intros Hle Hr.
  destruct (le_sharp_reloc restack [] (fun _ => True) restack_ok (fun l H => H)) with (ol := ol) (or := or) (or' := or')
    as (ol' & H1 & _ & H2); [| exact Hle | exact Hr | exact I | exists ol'; split; assumption].
  intros a b b' H Hb _; eexists; split; [apply restack_exists | exact I].
  destruct Hb as (P & (Hm & _) & _).
  pose proof (f_equal (@length _) (le1_tys _ _ H)) as E; unfold state_tys in E; rewrite !length_map in E; lia.
Qed.

End Restack.

(** * Two places of the frames trade values *)

Definition fstate (F : list frame) : state := {| frames := F; anons := []; abs := [] |}.

Lemma state_map_fstate o n x d f :
  state_map (Inframes n x, d) f o =
  {| frames := frames (state_map (Inframes n x, d) f (fstate (frames o))); anons := anons o; abs := abs o |}.
Proof. destruct o as [F an ab]; unfold state_map, state_set_fun; simpl; destruct (nth_error F n); reflexivity. Qed.

Lemma fstate_map F n x d f : state_map (Inframes n x, d) f (fstate F) = fstate (frames (state_map (Inframes n x, d) f (fstate F))).
Proof. rewrite (state_map_fstate (fstate F)) at 1; reflexivity. Qed.

Lemma fp_disjoint_slot n x d n' x' d' : (n, x) <> (n', x') -> fp_disjoint (Inframes n x, d) (Inframes n' x', d').
Proof. intros Hne [[E _] | [E _]]; simpl in E; injection E; intros; subst; congruence. Qed.

Lemma fp_disjoint_same n x d d' : dp_disjoint d d' -> fp_disjoint (Inframes n x, d) (Inframes n x, d').
Proof. intros H [[_ P] | [_ P]]; apply H; [left | right]; exact P. Qed.

Lemma path_vs n x d n' x' d' :
  ((n, x) = (n', x') /\ exists s, d = d' ++ s) \/
  ((n, x) = (n', x') /\ exists seg s, d' = d ++ seg :: s) \/
  fp_disjoint (Inframes n x, d) (Inframes n' x', d').
Proof.
  destruct (slot_eq_dec (n, x) (n', x')) as [E | Hne]; [| right; right; exact (fp_disjoint_slot _ _ _ _ _ _ Hne)].
  injection E as -> ->.
  destruct (dp_cases d' d) as [[s ->] | [(seg & s & ->) | Hd]].
  - left; split; [reflexivity | exists s; reflexivity].
  - right; left; split; [reflexivity | exists seg, s; reflexivity].
  - right; right; apply fp_disjoint_same; intros [P | P]; apply Hd; [right | left]; exact P.
Qed.

Lemma map_relabel_applies va p q l o q' u w :
  ~ fp_is_prefix q' (va, p) -> fp_applies (va, p) o u -> fp_applies q' o w ->
  fp_applies q' (state_map (va, p) (relabel_node q l) o) w.
Proof.
  intros Hp Hu Hq; destruct q' as [vq dq].
  destruct (val_addr_eq_dec vq va) as [-> | Hne].
  - destruct (dp_cases p dq) as [[[| seg s] ->] | [(seg & s & ->) | Hd]].
    + exfalso; apply Hp; split; [reflexivity | exists []; simpl; rewrite !app_nil_r; reflexivity].
    + apply (fp_applies_app (va, p) (seg :: s) _ (relabel_node q l u)); [exact (state_map_applies _ _ _ _ Hu) |].
      apply relabel_node_applies_any; exact (fp_applies_below _ _ _ _ _ _ Hu Hq).
    + exfalso; apply Hp; split; [reflexivity | exists (seg :: s); reflexivity].
    + apply state_map_disjoint_applies; [| exact Hq].
      intros [[_ P] | [_ P]]; apply Hd; [left | right]; exact P.
  - apply state_map_disjoint_applies; [| exact Hq]; intros [[E _] | [E _]]; simpl in E; congruence.
Qed.

Lemma map_relabel_write va p q l o q' w :
  ~ fp_is_prefix q' (va, p) ->
  state_write q' (state_map (va, p) (relabel_node q l) o) w = state_map (va, p) (relabel_node q l) (state_write q' o w).
Proof.
  intro Hp; destruct q' as [vq dq]; unfold state_write.
  destruct (val_addr_eq_dec vq va) as [-> | Hne].
  - destruct (dp_cases p dq) as [[[| seg s] ->] | [(seg & s & ->) | Hd]].
    + exfalso; apply Hp; split; [reflexivity | exists []; simpl; rewrite !app_nil_r; reflexivity].
    + rewrite !state_map_app, !state_map_comp; apply state_map_ext; intro u; apply relabel_node_map.
    + exfalso; apply Hp; split; [reflexivity | exists (seg :: s); reflexivity].
    + apply state_map_comm; intros [[_ P] | [_ P]]; apply Hd; [right | left]; exact P.
  - apply state_map_comm; intros [[E _] | [E _]]; simpl in E; congruence.
Qed.

Lemma entry_sig_shape b b' : entry_shape b' = entry_shape b -> entry_sig b' = entry_sig b.
Proof. destruct b, b'; simpl; intro E; try discriminate; injection E; intros; subst; congruence. Qed.

Lemma shape_entry t bc t' bc' q b :
  node_shape (VBorrow t' bc') = node_shape (VBorrow t bc) -> vp_applies q bc b ->
  exists b', vp_applies q bc' b' /\ entry_sig b' = entry_sig b.
Proof.
  intros E He; destruct bc as [q0 b0 | b0 b1], bc' as [q0' b0' | b0' b1']; simpl in E; try discriminate;
    injection E; intros; subst; inversion He; subst.
  - exists b0'; split; [constructor | apply entry_sig_shape; assumption].
  - exists b0'; split; [constructor | apply entry_sig_shape; assumption].
  - exists b1'; split; [constructor | apply entry_sig_shape; assumption].
Qed.

Lemma has_shr_entry_shape l u u' : node_shape u' = node_shape u -> has_shr_entry l u -> has_shr_entry l u'.
Proof.
  intros E Hm; inversion Hm as [? t bc q v He]; subst; clear Hm.
  destruct u' as [| | | | | | | t' bc' | |]; simpl in E; try (destruct bc; discriminate).
  destruct bc as [q0 [l0 a0 | l0 a0 | k0] | [l0 a0 | l0 a0 | k0] [l1 a1 | l1 a1 | k1]],
           bc' as [q0' [l0' a0' | l0' a0' | k0'] | [l0' a0' | l0' a0' | k0'] [l1' a1' | l1' a1' | k1']];
    simpl in E; try discriminate; injection E; intros; subst; inversion He; subst; econstructor; constructor.
Qed.

Lemma ibl_shape l u u' : node_shape u' = node_shape u -> is_borrow_loan l u -> is_borrow_loan l u'.
Proof.
  intros E Hb; inversion Hb as [? ? Hm | ? ? Hs | ? t | ? v]; subst.
  - apply IsMutEntry; exact (has_mut_entry_shape _ _ _ E Hm).
  - apply IsShrEntry; exact (has_shr_entry_shape _ _ _ E Hs).
  - destruct u'; simpl in E; try (destruct b; discriminate); try discriminate; injection E as -> ->; apply IsMutLoan.
  - destruct u'; simpl in E; try (destruct b; discriminate); try discriminate; injection E as ->; apply IsShrLoan.
Qed.

Section Swap.
Variables (n1 : nat) (x1 : var) (d1 : direct_path) (n2 : nat) (x2 : var) (d2 : direct_path).
Hypothesis Hab : fp_disjoint (Inframes n1 x1, d1) (Inframes n2 x2, d2).
Hypothesis Hu1 : ~ In PiUnloan d1.
Hypothesis Hu2 : ~ In PiUnloan d2.

Notation pa := (Inframes n1 x1, d1).
Notation pb := (Inframes n2 x2, d2).

Definition swap_st (o o' : state) : Prop :=
  exists va vb, fp_applies pa o va /\ fp_applies pb o vb /\ ty_of va = ty_of vb /\
    o' = state_write pb (state_write pa o vb) va.

Definition sw_fp (n : nat) (x : var) (d : direct_path) : full_path :=
  match (if slot_eq_dec (n, x) (n1, x1) then dp_strip d1 d else None) with
  | Some s => (Inframes n2 x2, d2 ++ s)
  | None =>
      match (if slot_eq_dec (n, x) (n2, x2) then dp_strip d2 d else None) with
      | Some s => (Inframes n1 x1, d1 ++ s)
      | None => (Inframes n x, d)
      end
  end.

Definition sw_spine (n : nat) (x : var) (d : direct_path) : Prop :=
  ((n, x) = (n1, x1) /\ exists seg s, d1 = d ++ seg :: s) \/
  ((n, x) = (n2, x2) /\ exists seg s, d2 = d ++ seg :: s).

Lemma ab_same : (n1, x1) = (n2, x2) -> dp_disjoint d1 d2.
Proof. intros E [P | P]; apply Hab; [left | right]; split; simpl; congruence || exact P. Qed.

Lemma sw_fp_a s : sw_fp n1 x1 (d1 ++ s) = (Inframes n2 x2, d2 ++ s).
Proof.
  unfold sw_fp; destruct (slot_eq_dec (n1, x1) (n1, x1)) as [_ | C]; [| exfalso; exact (C eq_refl)].
  rewrite (proj2 (dp_strip_some d1 (d1 ++ s) s) eq_refl); reflexivity.
Qed.

Lemma sw_fp_b s : sw_fp n2 x2 (d2 ++ s) = (Inframes n1 x1, d1 ++ s).
Proof.
  unfold sw_fp; destruct (slot_eq_dec (n2, x2) (n1, x1)) as [E | _].
  - rewrite (proj2 (dp_strip_none d1 (d2 ++ s))).
    + destruct (slot_eq_dec (n2, x2) (n2, x2)) as [_ | C]; [| exfalso; exact (C eq_refl)].
      rewrite (proj2 (dp_strip_some d2 (d2 ++ s) s) eq_refl); reflexivity.
    + intros [s' E']; exact (dp_disjoint_ext _ _ _ _ (ab_same (eq_sym E)) E').
  - destruct (slot_eq_dec (n2, x2) (n2, x2)) as [_ | C]; [| exfalso; exact (C eq_refl)].
    rewrite (proj2 (dp_strip_some d2 (d2 ++ s) s) eq_refl); reflexivity.
Qed.

Lemma sw_fp_id n x d :
  ~ ((n, x) = (n1, x1) /\ dp_is_prefix d1 d) -> ~ ((n, x) = (n2, x2) /\ dp_is_prefix d2 d) ->
  sw_fp n x d = (Inframes n x, d).
Proof.
  intros H1 H2; unfold sw_fp.
  destruct (slot_eq_dec (n, x) (n1, x1)) as [E1 | _];
    [rewrite (proj2 (dp_strip_none d1 d)) by (intro P; apply H1; split; assumption) |].
  all: destruct (slot_eq_dec (n, x) (n2, x2)) as [E2 | _];
    [rewrite (proj2 (dp_strip_none d2 d)) by (intro P; apply H2; split; assumption) |]; reflexivity.
Qed.

Lemma sw_spine_id n x d : sw_spine n x d -> sw_fp n x d = (Inframes n x, d).
Proof.
  intros [[E (seg & s & Es)] | [E (seg & s & Es)]]; apply sw_fp_id.
  - intros [_ P]; rewrite Es in P; exact (prefix_strict_contra _ _ _ P).
  - intros [E2 P]; apply (ab_same (eq_trans (eq_sym E) E2)); right; exact (prefix_chain _ _ _ _ P Es).
  - intros [E1 P]; apply (ab_same (eq_trans (eq_sym E1) E)); left; exact (prefix_chain _ _ _ _ P Es).
  - intros [_ P]; rewrite Es in P; exact (prefix_strict_contra _ _ _ P).
Qed.

Lemma sw_cases n x d :
  (exists s, (n, x) = (n1, x1) /\ d = d1 ++ s /\ sw_fp n x d = (Inframes n2 x2, d2 ++ s)) \/
  (exists s, (n, x) = (n2, x2) /\ d = d2 ++ s /\ sw_fp n x d = (Inframes n1 x1, d1 ++ s)) \/
  (sw_spine n x d /\ sw_fp n x d = (Inframes n x, d)) \/
  (fp_disjoint (Inframes n x, d) pa /\ fp_disjoint (Inframes n x, d) pb /\ sw_fp n x d = (Inframes n x, d)).
Proof.
  destruct (path_vs n x d n1 x1 d1) as [[E [s ->]] | [[E (seg & s & Es)] | Da]].
  - left; injection E as -> ->; exists s; split; [reflexivity | split; [reflexivity | apply sw_fp_a]].
  - assert (Hs : sw_spine n x d) by (left; split; [exact E | exists seg, s; exact Es]).
    right; right; left; split; [exact Hs | exact (sw_spine_id _ _ _ Hs)].
  - destruct (path_vs n x d n2 x2 d2) as [[E [s ->]] | [[E (seg & s & Es)] | Db]].
    + right; left; injection E as -> ->; exists s; split; [reflexivity | split; [reflexivity | apply sw_fp_b]].
    + assert (Hs : sw_spine n x d) by (right; split; [exact E | exists seg, s; exact Es]).
      right; right; left; split; [exact Hs | exact (sw_spine_id _ _ _ Hs)].
    + right; right; right; split; [exact Da | split; [exact Db |]].
      apply sw_fp_id.
      * intros [E1 [s1 P]]; apply Da; right; split; [injection E1 as -> ->; reflexivity | exists s1; exact P].
      * intros [E2 [s2 P]]; apply Db; right; split; [injection E2 as -> ->; reflexivity | exists s2; exact P].
Qed.

Lemma sw_at o va vb : fp_applies pa o va -> fp_applies pb o vb ->
  fp_applies pa (state_write pb (state_write pa o vb) va) vb /\ fp_applies pb (state_write pb (state_write pa o vb) va) va.
Proof.
  intros Ha Hb; split.
  - apply state_map_disjoint_applies; [exact (fp_disjoint_sym _ _ Hab) | exact (state_map_applies _ _ _ (fun _ => vb) Ha)].
  - apply (state_map_applies pb _ vb (fun _ => va)); exact (state_map_disjoint_applies _ _ _ _ _ Hab Hb).
Qed.

Lemma swap_st_det o o1 o2 : swap_st o o1 -> swap_st o o2 -> o1 = o2.
Proof.
  intros (va & vb & Ha & Hb & _ & ->) (va' & vb' & Ha' & Hb' & _ & ->).
  rewrite (fp_applies_det _ _ _ _ Ha Ha'), (fp_applies_det _ _ _ _ Hb Hb'); reflexivity.
Qed.

Lemma sw_inv o o' : swap_st o o' -> swap_st o' o.
Proof.
  intros (va & vb & Ha & Hb & Ht & ->); destruct (sw_at _ _ _ Ha Hb) as [Ha' Hb'].
  exists vb, va; split; [exact Ha' |]; split; [exact Hb' |]; split; [symmetry; exact Ht |].
  rewrite (state_write_comm pa pb _ va va Hab), !state_write_write, (state_write_self _ _ _ Ha), (state_write_self _ _ _ Hb).
  reflexivity.
Qed.

Lemma sw_get o o' n x d v :
  swap_st o o' -> ~ sw_spine n x d -> fp_applies (Inframes n x, d) o v -> fp_applies (sw_fp n x d) o' v.
Proof.
  intros (va & vb & Ha & Hb & Ht & ->) Hs Hv; destruct (sw_at _ _ _ Ha Hb) as [Ha' Hb'].
  destruct (sw_cases n x d) as [(s & E & -> & ->) | [(s & E & -> & ->) | [[Hs' _] | (Da & Db & ->)]]].
  - injection E as -> ->; exact (fp_applies_app pb s _ _ _ Hb' (fp_applies_below _ _ _ _ _ _ Ha Hv)).
  - injection E as -> ->; exact (fp_applies_app pa s _ _ _ Ha' (fp_applies_below _ _ _ _ _ _ Hb Hv)).
  - contradiction.
  - apply state_map_disjoint_applies; [exact (fp_disjoint_sym _ _ Db) |].
    apply state_map_disjoint_applies; [exact (fp_disjoint_sym _ _ Da) | exact Hv].
Qed.

Lemma node_write va p q o n w0 w :
  fp_applies (va, p) o n -> fp_applies q o w0 -> ty_of w = ty_of w0 -> ~ fp_is_prefix q (va, p) ->
  exists n', fp_applies (va, p) (state_write q o w) n' /\ node_shape n' = node_shape n.
Proof.
  intros Hn Hq Ht Hp; destruct q as [vq dq].
  destruct (val_addr_eq_dec vq va) as [-> | Hne].
  - destruct (dp_cases p dq) as [[[| seg s] ->] | [(seg & s & ->) | Hd]].
    + exfalso; apply Hp; split; [reflexivity | exists []; simpl; rewrite !app_nil_r; reflexivity].
    + exact (state_map_node _ _ _ _ _ _ _ (fun _ => w) Hn (fp_applies_below _ _ _ _ _ _ Hn Hq) Ht).
    + exfalso; apply Hp; split; [reflexivity | exists (seg :: s); reflexivity].
    + exists n; split; [| reflexivity]; apply state_map_disjoint_applies; [| exact Hn].
      apply fp_disjoint_sym; intros [[_ P] | [_ P]]; apply Hd; [left | right]; exact P.
  - exists n; split; [| reflexivity]; apply state_map_disjoint_applies; [| exact Hn].
    intros [[E _] | [E _]]; simpl in E; congruence.
Qed.

Lemma spine_node_of seg s u v : seg <> PiUnloan -> dp_applies (seg :: s) u v -> spine_node u.
Proof. intros Hs H; inversion H; subst; simpl; auto. Qed.

Lemma sw_node o o' n x d u :
  swap_st o o' -> sw_spine n x d -> fp_applies (Inframes n x, d) o u ->
  spine_node u /\ exists u', fp_applies (Inframes n x, d) o' u' /\ node_shape u' = node_shape u.
Proof.
  intros (va & vb & Ha & Hb & Ht & ->) Hs Hu.
  assert (Hpa : ~ fp_is_prefix pa (Inframes n x, d)).
  { intros [E P]; simpl in *; injection E as <- <-.
    destruct Hs as [[_ (seg & s & Es)] | [E (seg & s & Es)]]; [rewrite Es in P; exact (prefix_strict_contra _ _ _ P) |].
    apply (ab_same E); left; exact (prefix_chain _ _ _ _ P Es). }
  assert (Hpb : ~ fp_is_prefix pb (Inframes n x, d)).
  { intros [E P]; simpl in *; injection E as <- <-.
    destruct Hs as [[E (seg & s & Es)] | [_ (seg & s & Es)]]; [| rewrite Es in P; exact (prefix_strict_contra _ _ _ P)].
    apply (ab_same (eq_sym E)); right; exact (prefix_chain _ _ _ _ P Es). }
  split.
  - destruct Hs as [[E (seg & s & Es)] | [E (seg & s & Es)]]; injection E as -> ->.
    + rewrite Es in Ha; apply (spine_node_of seg s u va); [intro C; apply Hu1; rewrite Es, C; apply in_or_app; right; left; reflexivity |].
      exact (fp_applies_below _ _ _ _ _ _ Hu Ha).
    + rewrite Es in Hb; apply (spine_node_of seg s u vb); [intro C; apply Hu2; rewrite Es, C; apply in_or_app; right; left; reflexivity |].
      exact (fp_applies_below _ _ _ _ _ _ Hu Hb).
  - destruct (node_write _ _ _ _ _ _ vb Hu Ha (eq_sym Ht) Hpa) as (u1 & Hu1' & E1).
    destruct (node_write _ _ _ _ _ _ va Hu1' (state_map_disjoint_applies _ _ _ _ _ Hab Hb) Ht Hpb) as (u2 & Hu2' & E2).
    exists u2; split; [exact Hu2' | congruence].
Qed.

Lemma sw_upd o1 o1' o2 n x d w :
  swap_st o1 o1' -> ~ sw_spine n x d -> state_updates (Inframes n x, d) o1 w o2 ->
  exists o2', swap_st o2 o2' /\ state_updates (sw_fp n x d) o1' w o2'.
Proof.
  intros (va & vb & Ha & Hb & Hty & ->) Hs Hu.
  apply state_updates_write in Hu as [[u [Hp Ht]] ->].
  destruct (sw_at _ _ _ Ha Hb) as [Ha' Hb'].
  destruct (sw_cases n x d) as [(s & E & -> & ->) | [(s & E & -> & ->) | [[Hs' _] | (Da & Db & ->)]]].
  - injection E as -> ->; pose proof (fp_applies_below _ _ _ _ _ _ Ha Hp) as Hsu.
    rewrite (state_write_nest _ _ _ _ _ _ Ha).
    exists (state_write pb (state_write pa o1 vb) (val_set s va w)); split.
    + exists (val_set s va w), vb; split; [exact (state_map_applies _ _ _ (fun _ => val_set s va w) Ha) |].
      split; [exact (state_map_disjoint_applies _ _ _ _ _ Hab Hb) |].
      split; [rewrite (val_set_ty _ _ _ _ Hsu Ht); exact Hty | rewrite state_write_write; reflexivity].
    + apply state_updates_write; split; [exists u; split; [exact (fp_applies_app pb s _ _ _ Hb' Hsu) | exact Ht] |].
      rewrite (state_write_nest _ _ _ _ _ _ Hb'), state_write_write; reflexivity.
  - injection E as -> ->; pose proof (fp_applies_below _ _ _ _ _ _ Hb Hp) as Hsu.
    rewrite (state_write_nest _ _ _ _ _ _ Hb).
    exists (state_write pb (state_write pa o1 (val_set s vb w)) va); split.
    + exists va, (val_set s vb w); split; [exact (state_map_disjoint_applies _ _ _ _ _ (fp_disjoint_sym _ _ Hab) Ha) |].
      split; [exact (state_map_applies _ _ _ (fun _ => val_set s vb w) Hb) |].
      split; [rewrite (val_set_ty _ _ _ _ Hsu Ht); exact Hty |].
      rewrite (state_write_comm pa pb _ _ _ Hab), state_write_write; reflexivity.
    + apply state_updates_write; split; [exists u; split; [exact (fp_applies_app pa s _ _ _ Ha' Hsu) | exact Ht] |].
      rewrite (state_write_nest _ _ _ _ _ _ Ha'), (state_write_comm pa pb _ _ _ Hab), state_write_write; reflexivity.
  - contradiction.
  - exists (state_write (Inframes n x, d) (state_write pb (state_write pa o1 vb) va) w); split.
    + exists va, vb; split; [exact (state_map_disjoint_applies _ _ _ _ _ Da Ha) |].
      split; [exact (state_map_disjoint_applies _ _ _ _ _ Db Hb) |]; split; [exact Hty |].
      rewrite (state_write_comm pa (Inframes n x, d) _ _ _ (fp_disjoint_sym _ _ Da)).
      rewrite (state_write_comm pb (Inframes n x, d) _ _ _ (fp_disjoint_sym _ _ Db)); reflexivity.
    + apply state_updates_write; split; [| reflexivity]; exists u; split; [| exact Ht].
      apply state_map_disjoint_applies; [exact (fp_disjoint_sym _ _ Db) |].
      apply state_map_disjoint_applies; [exact (fp_disjoint_sym _ _ Da) | exact Hp].
Qed.

Lemma sw_spine_not_prefix n x d :
  sw_spine n x d -> ~ fp_is_prefix pa (Inframes n x, d) /\ ~ fp_is_prefix pb (Inframes n x, d).
Proof.
  intro Hs; split.
  - intros [E P]; simpl in *; injection E as <- <-.
    destruct Hs as [[_ (seg & s & Es)] | [E (seg & s & Es)]]; [rewrite Es in P; exact (prefix_strict_contra _ _ _ P) |].
    apply (ab_same E); left; exact (prefix_chain _ _ _ _ P Es).
  - intros [E P]; simpl in *; injection E as <- <-.
    destruct Hs as [[E (seg & s & Es)] | [_ (seg & s & Es)]]; [| rewrite Es in P; exact (prefix_strict_contra _ _ _ P)].
    apply (ab_same (eq_sym E)); right; exact (prefix_chain _ _ _ _ P Es).
Qed.

Lemma sw_spine_entry o o' n x d q b l o1 :
  swap_st o o' -> sw_spine n x d -> fea_applies (Inframes n x, (d, q)) o b ->
  state_updates_entry (Inframes n x, (d, q)) o (set_label l b) o1 ->
  exists b' o1', swap_st o1 o1' /\ entry_sig b' = entry_sig b /\
    fea_applies (fea_of (sw_fp n x d) q) o' b' /\
    state_updates_entry (fea_of (sw_fp n x d) q) o' (set_label l b') o1'.
Proof.
  intros Hsw Hs Hb Hu; rewrite (sw_spine_id _ _ _ Hs).
  apply (state_updates_entry_label _ _ _ _ _ Hb) in Hu; simpl in Hu; subst o1.
  destruct (fea_applies_inv _ _ _ Hb) as (t & bc & Hp & He); simpl in Hp, He.
  destruct (sw_node _ _ _ _ _ _ Hsw Hs Hp) as [_ (u' & Hu' & Esh)].
  destruct u' as [| | | | | | | t' bc' | |]; simpl in Esh; try (destruct bc; discriminate).
  destruct (shape_entry _ _ _ _ _ _ Esh He) as (b' & He' & Hsig).
  destruct (sw_spine_not_prefix _ _ _ Hs) as [Hpa Hpb].
  pose proof (fea_applies_at _ _ _ _ _ _ Hu' He') as Hfa.
  destruct Hsw as (va & vb & Ha & Hbb & Ht & ->).
  exists b', (state_map (Inframes n x, d) (relabel_node q l) (state_write pb (state_write pa o vb) va)).
  split; [| split; [exact Hsig | split; [exact Hfa |]]].
  - exists va, vb; split; [exact (map_relabel_applies _ _ _ _ _ _ _ _ Hpa Hp Ha) |].
    split; [exact (map_relabel_applies _ _ _ _ _ _ _ _ Hpb Hp Hbb) |]; split; [exact Ht |].
    rewrite (map_relabel_write _ _ _ _ _ pa vb Hpa), (map_relabel_write _ _ _ _ _ pb va Hpb); reflexivity.
  - apply (state_updates_entry_label _ _ _ _ _ Hfa); reflexivity.
Qed.

Lemma sw_spine_kill o o' o1 o1' n x d q b :
  swap_st o o' -> swap_st o1 o1' -> sw_spine n x d -> fea_applies (Inframes n x, (d, q)) o b ->
  state_updates_entry (Inframes n x, (d, q)) o (BDead (entry_mode b)) o1 ->
  fea_applies (fea_of (sw_fp n x d) q) o' b /\ state_updates_entry (fea_of (sw_fp n x d) q) o' (BDead (entry_mode b)) o1'.
Proof.
  intros Hsw Hsw1 Hs Hb Hu; rewrite (sw_spine_id _ _ _ Hs).
  apply (state_updates_entry_kill _ _ _ _ _ Hb eq_refl) in Hu; unfold fea_path, fea_vp in Hu; cbn [fst snd] in Hu; subst o1.
  destruct (fea_applies_inv _ _ _ Hb) as (t & bc & Hp & He); unfold fea_path, fea_vp in Hp, He; cbn [fst snd] in Hp, He.
  destruct (sw_spine_not_prefix _ _ _ Hs) as [Hpa Hpb].
  destruct Hsw as (va & vb & Ha & Hbb & Ht & ->).
  destruct Hsw1 as (va1 & vb1 & Ha1 & Hb1 & Ht1 & ->).
  pose proof (fp_applies_det _ _ _ _ (map_kill_back _ _ _ _ _ _ _ Hp Hpa Ha1) Ha) as Ea; subst va1.
  pose proof (fp_applies_det _ _ _ _ (map_kill_back _ _ _ _ _ _ _ Hp Hpb Hb1) Hbb) as Eb; subst vb1.
  destruct (write_keeps_entry _ _ _ _ _ _ _ _ vb _ Hp He Hpa Ha1) as (bc1 & Hp1 & He1).
  assert (Hb1' : fp_applies pb (state_map (Inframes n x, d) (kill_node q (entry_mode b)) (state_write pa o vb)) vb).
  { rewrite <- map_kill_write by exact Hpa; apply state_map_disjoint_applies; [exact Hab |]; exact Hb1. }
  destruct (write_keeps_entry _ _ _ _ _ _ _ _ va _ Hp1 He1 Hpb Hb1') as (bc2 & Hp2 & He2).
  pose proof (fea_applies_at (Inframes n x, d) q _ _ _ _ Hp2 He2) as Hfa.
  split; [exact Hfa |].
  apply (state_updates_entry_kill _ _ _ _ _ Hfa eq_refl); cbn [fea_path fea_vp fea_of fst snd].
  rewrite map_kill_write by exact Hpa; rewrite map_kill_write by exact Hpb; reflexivity.
Qed.

Lemma sw_parts o o' : swap_st o o' -> anons o' = anons o /\ abs o' = abs o.
Proof.
  intros (va & vb & _ & _ & _ & ->); unfold state_write.
  destruct (state_map_frames_parts n2 x2 d2 (state_map pa (fun _ => vb) o) (fun _ => va)) as [E1 E2].
  destruct (state_map_frames_parts n1 x1 d1 o (fun _ => vb)) as [E3 E4]; split; congruence.
Qed.

Lemma sw_spine_dec n x d : sw_spine n x d \/ ~ sw_spine n x d.
Proof.
  destruct (slot_eq_dec (n, x) (n1, x1)) as [E1 | N1], (strict_prefix_dec d d1) as [P1 | Q1];
    try (left; left; split; assumption).
  all: destruct (slot_eq_dec (n, x) (n2, x2)) as [E2 | N2], (strict_prefix_dec d d2) as [P2 | Q2];
    try (left; right; split; assumption).
  all: right; intros [[E P] | [E P]]; contradiction.
Qed.

Lemma sw_locs_fwd o o' l : swap_st o o' -> state_contains_loc l o -> state_contains_loc l o'.
Proof.
  intros Hsw Hc; inversion Hc as [? fp v ? Hv Hb]; subst.
  destruct fp as [[n x | i | r i] d].
  - destruct (sw_spine_dec n x d) as [Hs | Hs].
    + destruct (sw_node _ _ _ _ _ _ Hsw Hs Hv) as [_ (u' & Hu' & E)]; exact (SCL _ _ _ _ Hu' (ibl_shape _ _ _ E Hb)).
    + exact (SCL _ _ _ _ (sw_get _ _ _ _ _ _ Hsw Hs Hv) Hb).
  - destruct (sw_parts _ _ Hsw) as [Ea _]; destruct Hv as [b [Hg Hd]].
    refine (SCL _ (Anon i, d) _ _ (ex_intro _ b (conj _ Hd)) Hb); simpl in *; rewrite Ea; exact Hg.
  - destruct (sw_parts _ _ Hsw) as [_ Eb]; destruct Hv as [b [Hg Hd]].
    refine (SCL _ (InAbs r i, d) _ _ (ex_intro _ b (conj _ Hd)) Hb); cbn [fst state_get_va] in *; unfold get_abs in *; rewrite Eb; exact Hg.
Qed.

(** [LeMoveValue] does not reach below a reference: a value that lands below one
    holds no bottom, so no left move inside it lacks an image. *)
Definition sw_ok (F : list frame) : Prop :=
  forall va vb, fp_applies pa (fstate F) va -> fp_applies pb (fstate F) vb ->
    (~ dp_inside_borrowed_val d2 \/ dp_inside_borrowed_val d1 \/ no_bottoms va /\ no_loans va) /\
    (~ dp_inside_borrowed_val d1 \/ dp_inside_borrowed_val d2 \/ no_bottoms vb /\ no_loans vb).

Lemma sw_move o o' n x d u :
  swap_st o o' -> sw_ok (frames o) -> ~ sw_spine n x d -> fp_applies (Inframes n x, d) o u -> bot_node u ->
  ~ dp_inside_borrowed_val d -> ~ fp_inside_borrowed_val (sw_fp n x d).
Proof.
  intros (va & vb & Ha & Hb & _ & _) Hok Hs Hv Hbn Hd.
  assert (Hbot : forall w s, fp_applies (Inframes n x, d) o u -> dp_applies s w u -> has_bottom w).
  { intros w s _ Hw; destruct Hbn as [(t & ->) | (t & bc & -> & Hdd)]; [left; exists s, t; exact Hw | right; exists s, t, bc; split; assumption]. }
  destruct (Hok va vb Ha Hb) as [Ok1 Ok2].
  destruct (sw_cases n x d) as [(s & E & -> & ->) | [(s & E & -> & ->) | [[Hs' _] | (_ & _ & ->)]]];
    unfold fp_inside_borrowed_val; simpl.
  - injection E as -> ->; intro Hin; apply inside_app in Hin as [Hin | Hin]; [| exact (Hd (inside_app_r _ _ Hin))].
    destruct Ok1 as [Hn | [Hi | [Hnb _]]]; [exact (Hn Hin) | exact (Hd (inside_app_l _ _ Hi)) |].
    exact (Hnb (Hbot _ _ Hv (fp_applies_below _ _ _ _ _ _ Ha Hv))).
  - injection E as -> ->; intro Hin; apply inside_app in Hin as [Hin | Hin]; [| exact (Hd (inside_app_r _ _ Hin))].
    destruct Ok2 as [Hn | [Hi | [Hnb _]]]; [exact (Hn Hin) | exact (Hd (inside_app_l _ _ Hi)) |].
    exact (Hnb (Hbot _ _ Hv (fp_applies_below _ _ _ _ _ _ Hb Hv))).
  - contradiction.
  - exact Hd.
Qed.

Lemma sw_rel o o' l0 l1 : swap_st o o' -> swap_st (relabel_state l0 l1 o) (relabel_state l0 l1 o').
Proof.
  intros (va & vb & Ha & Hb & Ht & ->).
  exists (relabel_val l0 l1 va), (relabel_val l0 l1 vb).
  split; [exact (fp_applies_relabel _ _ _ _ _ Ha) |]; split; [exact (fp_applies_relabel _ _ _ _ _ Hb) |].
  split; [rewrite !relabel_val_ty; exact Ht |]; rewrite !state_write_relabel; reflexivity.
Qed.

Lemma sw_write_frames o w1 w2 :
  state_write pb (state_write pa o w1) w2 =
  {| frames := frames (state_write pb (state_write pa (fstate (frames o)) w1) w2); anons := anons o; abs := abs o |}.
Proof.
  unfold state_write; rewrite (state_map_fstate (state_map pa (fun _ => w1) o)).
  destruct (state_map_frames_parts n1 x1 d1 o (fun _ => w1)) as [E1 E2]; rewrite E1, E2.
  rewrite (state_map_fstate o n1 x1 d1); cbn [frames].
  rewrite <- (fstate_map (frames o) n1 x1 d1); reflexivity.
Qed.

Definition swap : reloc := {|
  rl_frames := fun F F' P => P = [] /\ swap_st (fstate F) (fstate F');
  rl_k := 0;
  rl_fp := sw_fp;
  rl_spine := sw_spine |}.

Lemma swap_state o o' : rl_state swap o o' <-> swap_st o o'.
Proof.
  split.
  - intros (P & (-> & va & vb & Ha & Hb & Ht & E) & Ea & Eb); simpl in Ea.
    exists va, vb; split; [exact Ha |]; split; [exact Hb |]; split; [exact Ht |].
    rewrite sw_write_frames, <- E; destruct o'; simpl in *; congruence.
  - intros (va & vb & Ha & Hb & Ht & ->); exists []; rewrite sw_write_frames; simpl.
    split; [split; [reflexivity |] | split; reflexivity].
    exists va, vb; split; [exact Ha |]; split; [exact Hb |]; split; [exact Ht |].
    rewrite (sw_write_frames (fstate (frames o))); reflexivity.
Qed.

Lemma swap_ok : reloc_ok swap [] sw_ok.
Proof.
  constructor; simpl.
  - intros F F1 F2 P1 P2 [-> (va & vb & Ha & Hb & _ & E1)] [-> (va' & vb' & Ha' & Hb' & _ & E2)].
    rewrite (fp_applies_det _ _ _ _ Ha Ha'), (fp_applies_det _ _ _ _ Hb Hb') in E1.
    split; [| reflexivity]; rewrite <- E2 in E1; injection E1 as E; exact E.
  - intros F F' P [-> _]; reflexivity.
  - intros o o' n x d v H Hs Hv; apply swap_state in H; exact (sw_get _ _ _ _ _ _ H Hs Hv).
  - intros o1 o1' o2 n x d w H Hs Hu; apply swap_state in H.
    destruct (sw_upd _ _ _ _ _ _ _ H Hs Hu) as (o2' & H2 & Hu'); exists o2'; split; [apply swap_state |]; assumption.
  - intros o o' n x d u H Hs Hu; apply swap_state in H; rewrite (sw_spine_id _ _ _ Hs).
    destruct (sw_node _ _ _ _ _ _ H Hs Hu) as [Hsn (u' & Hu' & E)].
    split; [exact Hsn | exists u'; split; [exact Hu' | intros l Hm; exact (has_mut_entry_shape _ _ _ E Hm)]].
  - intros o o' n x d q b l o1 H Hs _ Hb Hu; apply swap_state in H.
    destruct (sw_spine_entry _ _ _ _ _ _ _ _ _ H Hs Hb Hu) as (b' & o1' & H1 & R); exists b', o1'; split; [apply swap_state |]; assumption.
  - intros o o' o1 o1' n x d q b H H1 Hs _ Hb Hu; apply swap_state in H; apply swap_state in H1.
    destruct (sw_spine_kill _ _ _ _ _ _ _ _ _ H H1 Hs Hb Hu) as [Hb' Hu']; split; [exact Hb' | split; [exact Hu' |]].
    rewrite (sw_spine_id _ _ _ Hs); exact (fun Hd => Hd).
  - exact sw_spine_dec.
  - intros o o' l H Hc; apply swap_state in H; left; exact (sw_locs_fwd _ _ _ (sw_inv _ _ H) Hc).
  - intros n x d Hs Hin; destruct (sw_cases n x d) as [(s & E & -> & ->) | [(s & E & -> & ->) | [[Hs' _] | (_ & _ & ->)]]];
      simpl; try contradiction; try exact Hin.
    + apply in_or_app; right; apply in_app_or in Hin as [H | H]; [contradiction | exact H].
    + apply in_or_app; right; apply in_app_or in Hin as [H | H]; [contradiction | exact H].
  - intros n x d r i; unfold sw_fp; destruct (if slot_eq_dec (n, x) (n1, x1) then _ else _);
      [| destruct (if slot_eq_dec (n, x) (n2, x2) then _ else _)]; discriminate.
  - intros o o' n x d u H Hk Hs Hv Hbn Hd; apply swap_state in H; exact (sw_move _ _ _ _ _ _ H Hk Hs Hv Hbn Hd).
  - intros l0 l1 F F' P _ _ [-> Hs]; split; [reflexivity |]; exact (sw_rel _ _ l0 l1 Hs).
Qed.

Lemma no_bl_down x y : vrel x y -> no_bottoms y /\ no_loans y -> no_bottoms x /\ no_loans x.
Proof.
  intros (_ & _ & Hb) (Hnb & Hnm & Hns); repeat split; intro H;
    destruct (Hb ltac:(unfold bot_or_loan; tauto)) as [? | [? | ?]]; contradiction.
Qed.

Theorem le_sharp_swap ol or or' :
  le_sharp ol or -> swap_st or or' -> sw_ok (frames or) ->
  exists ol', swap_st ol ol' /\ le_sharp ol' or'.
Proof.
  intros Hle Hr Hk.
  destruct (le_sharp_reloc swap [] sw_ok swap_ok (fun l H => H)) with (ol := ol) (or := or) (or' := or')
    as (ol' & H1 & _ & H2); [| exact Hle | apply swap_state; exact Hr | exact Hk | exists ol'; split; [apply swap_state |]; assumption].
  intros a b b' H Hb Hkb; apply swap_state in Hb as (va & vb & Ha & Hbb & Ht & _).
  destruct (le_down _ _ _ _ _ _ (rt_step _ _ _ _ H) Hu1 Ha) as (va' & Ha' & Ra).
  destruct (le_down _ _ _ _ _ _ (rt_step _ _ _ _ H) Hu2 Hbb) as (vb' & Hb' & Rb).
  exists (state_write pb (state_write pa a vb') va'); split.
  - apply swap_state; exists va', vb'; split; [exact Ha' |]; split; [exact Hb' |]; split; [| reflexivity].
    destruct Ra as [E1 _], Rb as [E2 _]; congruence.
  - intros va0 vb0 Ha0 Hb0.
    rewrite (fp_applies_det _ _ _ _ Ha0 Ha'), (fp_applies_det _ _ _ _ Hb0 Hb').
    destruct (Hkb va vb Ha Hbb) as [[N1 | [I1 | B1]] [N2 | [I2 | B2]]];
      split; first [left; assumption | right; left; assumption | right; right; eapply no_bl_down; eassumption].
Qed.

End Swap.
