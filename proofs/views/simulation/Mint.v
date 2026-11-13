(*! A dead mutable entry of the reference in the top frame's [InVar] slot
    becomes a mutable entry of a fresh label [l] holding its own loan,
    [BMut l (VMutLoan l T)]: a relocation that brings in one label
    ([le_sharp_mint]).  A mutable borrow is this, then a swap of the
    borrowed value with that loan (AssignRefinement.v). *)

From Stdlib Require Import List Relations.Relation_Operators PeanoNat.
Require Import Mechanization.semantics.views.combined.PlusSemantics.
Require Import Mechanization.semantics.common.data.Base Mechanization.proofs.common.lib Mechanization.proofs.common.operations.CommonOperations.
Require Import Mechanization.proofs.common.syntax.Syntax Mechanization.proofs.common.operations.CommonOperations.
Require Import Mechanization.proofs.views.common.operations.ViewsOperations.
Require Import Mechanization.proofs.views.symbolic.operations.ValueOperations.
Require Import Mechanization.proofs.views.combined.PlusSemantics.
Require Import Mechanization.proofs.views.combined.LeVarPred.
Require Import Mechanization.proofs.views.combined.Relabel.
Require Import Mechanization.proofs.views.combined.Relocation.
Require Import Mechanization.proofs.views.invariants.StateLabels.
Import ListNotations.

Definition push_frame (f : frame) (o : state) : state :=
  {| frames := f :: frames o; anons := anons o; abs := abs o |}.

(** The frame that holds a value in flight. *)
Definition hold (v : val) : frame := {| locv := bot_of TUnit; inv := v; retv := bot_of TUnit |}.

(** The entry covering part [q] becomes [b]. *)
Definition seat (q : viewpoint) (b : borrow_entry) (bc : borrow_content) : borrow_content :=
  content_upd q (fun _ => b) bc.

Lemma view_of_seat q k b bc : vp_applies q bc (BDead k) -> entry_mode b = k -> view_of (seat q b bc) = view_of bc.
Proof. intros He E; exact (borrow_updates_view _ _ _ _ _ (borrow_updates_intro _ _ _ b He) He E). Qed.

(** A path below a reference that does not enter its dead entry [q] is
    untouched by seating [q]. *)
Lemma below_seat q k h t bc seg s v :
  vp_applies q bc (BDead k) -> dp_applies (seg :: s) (VBorrow t bc) v ->
  exists q' l' a, seg = PiUnbor q' /\ q' <> q /\ vp_applies q' bc (BMut l' a) /\
    dp_applies (seg :: s) (VBorrow t (content_upd q h bc)) v.
Proof.
  intros Hq Hd; inversion Hd as [| | | | | | t' bc' q' l' a v' s' He Hs]; subst.
  assert (Hne : q' <> q) by (intros ->; pose proof (vp_applies_det _ _ _ _ He Hq) as E; discriminate E).
  exists q', l', a; split; [reflexivity |]; split; [exact Hne |]; split; [exact He |].
  exact (DPUnbor _ _ _ _ _ _ _ (content_upd_other _ _ _ _ _ Hne He) Hs).
Qed.

Section Mint.
Variables (q : viewpoint) (T : ty) (l : loc).

Notation ph := (Inframes 0 InVar, @nil dp_segment).
Notation E := (BMut l (VMutLoan l T)).

Definition mint_st (o o' : state) : Prop :=
  exists t bc, fp_applies ph o (VBorrow t bc) /\ vp_applies q bc (BDead TMut) /\
    o' = state_write ph o (VBorrow t (seat q E bc)).

Lemma mint_det o o1 o2 : mint_st o o1 -> mint_st o o2 -> o1 = o2.
Proof.
  intros (t & bc & H & _ & ->) (t' & bc' & H' & _ & ->).
  pose proof (fp_applies_det _ _ _ _ H H') as Ev; injection Ev as -> ->; reflexivity.
Qed.

Lemma mint_write_frames o w :
  state_write ph o w = {| frames := frames (state_write ph (fstate (frames o)) w); anons := anons o; abs := abs o |}.
Proof. unfold state_write; exact (state_map_fstate o 0 InVar [] (fun _ => w)). Qed.

Definition mint : reloc := {|
  rl_frames := fun F F' P => P = [] /\ mint_st (fstate F) (fstate F');
  rl_k := 0;
  rl_fp := fun n x d => (Inframes n x, d);
  rl_spine := fun n x d => (n, x) = (0, InVar) /\ d = [] |}.

Lemma fp_applies_fstate o fp v :
  (forall r i, fst fp <> InAbs r i) -> (forall i, fst fp <> Anon i) ->
  fp_applies fp o v <-> fp_applies fp (fstate (frames o)) v.
Proof. destruct fp as [[n x | i | r i] d]; intros Ha Hb; [reflexivity | exfalso; exact (Hb i eq_refl) | exfalso; exact (Ha r i eq_refl)]. Qed.

Lemma mint_state o o' : rl_state mint o o' <-> mint_st o o'.
Proof.
  split.
  - intros (P & (-> & t & bc & H & Hq & Ew) & Ea & Eb); simpl in Ea.
    exists t, bc; split; [apply (fp_applies_fstate o ph); [discriminate | discriminate | exact H] |]; split; [exact Hq |].
    rewrite mint_write_frames, <- Ew; destruct o'; simpl in *; congruence.
  - intros (t & bc & H & Hq & ->); exists []; rewrite mint_write_frames; simpl.
    split; [split; [reflexivity |] | split; reflexivity].
    exists t, bc; split; [apply (fp_applies_fstate o ph); [discriminate | discriminate | exact H] |]; split; [exact Hq |].
    rewrite (mint_write_frames (fstate (frames o))); reflexivity.
Qed.

Lemma mint_at o t bc : fp_applies ph o (VBorrow t bc) ->
  fp_applies ph (state_write ph o (VBorrow t (seat q E bc))) (VBorrow t (seat q E bc)).
Proof. intro H; exact (state_map_applies _ _ _ (fun _ => VBorrow t (seat q E bc)) H). Qed.

(** A path that is not the slot itself is below it or away from it. *)
Lemma mint_cases n x d :
  ((n, x) = (0, InVar) /\ d = []) \/ (exists seg s, (n, x) = (0, InVar) /\ d = seg :: s) \/
  fp_disjoint ph (Inframes n x, d).
Proof.
  destruct (slot_eq_dec (n, x) (0, InVar)) as [Ex | Hne].
  - destruct d as [| seg s]; [left; split; [exact Ex | reflexivity] | right; left; exists seg, s; split; [exact Ex | reflexivity]].
  - right; right; apply fp_disjoint_slot; intro C; apply Hne; symmetry; exact C.
Qed.

Lemma mint_get o o' n x d v :
  mint_st o o' -> ~ ((n, x) = (0, InVar) /\ d = []) -> fp_applies (Inframes n x, d) o v -> fp_applies (Inframes n x, d) o' v.
Proof.
  intros (t & bc & H & Hq & ->) Hs Hv.
  destruct (mint_cases n x d) as [Hs' | [(seg & s & Ex & ->) | Hd]]; [contradiction | |].
  - injection Ex as -> ->.
    destruct (below_seat _ _ (fun _ => E) _ _ _ _ _ Hq (fp_applies_below _ [] _ _ _ _ H Hv)) as (q' & l' & a & _ & _ & _ & Hd').
    exact (fp_applies_app ph (seg :: s) _ _ _ (mint_at _ _ _ H) Hd').
  - exact (state_map_disjoint_applies _ _ _ _ _ Hd Hv).
Qed.

Lemma mint_upd o1 o1' o2 n x d w :
  mint_st o1 o1' -> ~ ((n, x) = (0, InVar) /\ d = []) -> state_updates (Inframes n x, d) o1 w o2 ->
  exists o2', mint_st o2 o2' /\ state_updates (Inframes n x, d) o1' w o2'.
Proof.
  intros (t & bc & H & Hq & ->) Hs Hu.
  pose proof Hu as Hu'; apply state_updates_write in Hu' as [[u [Hp Ht]] ->].
  destruct (mint_cases n x d) as [Hs' | [(seg & s & Ex & ->) | Hd]]; [contradiction | |].
  - injection Ex as -> ->.
    destruct (below_seat _ _ (fun _ => E) _ _ _ _ _ Hq (fp_applies_below _ [] _ _ _ _ H Hp)) as (q' & l' & a & -> & Hne & Ha & Hd').
    set (bc2 := content_upd q' (entry_map (val_map s (fun _ => w))) bc).
    assert (Hq2 : vp_applies q bc2 (BDead TMut)) by exact (content_upd_other _ _ _ _ _ (fun C => Hne (eq_sym C)) Hq).
    assert (Ew : state_write (Inframes 0 InVar, PiUnbor q' :: s) o1 w = state_write ph o1 (VBorrow t bc2))
      by exact (state_write_nest _ [] (PiUnbor q' :: s) _ _ _ H).
    rewrite Ew; exists (state_write ph o1 (VBorrow t (seat q E bc2))); split.
    + exists t, bc2; split; [exact (state_map_applies _ _ _ (fun _ => VBorrow t bc2) H) | split; [exact Hq2 |]].
      rewrite state_write_write; reflexivity.
    + apply state_updates_write; split.
      * exists u; split; [exact (fp_applies_app ph (PiUnbor q' :: s) _ _ _ (mint_at _ _ _ H) Hd') | exact Ht].
      * rewrite (state_write_nest _ [] (PiUnbor q' :: s) _ _ _ (mint_at _ _ _ H)), state_write_write.
        f_equal; symmetry; unfold val_set; simpl; unfold content_map; f_equal; unfold seat, bc2; apply content_upd_comm; exact Hne.
  - exists (state_write ph (state_write (Inframes n x, d) o1 w) (VBorrow t (seat q E bc))); split.
    + exists t, bc; split; [apply state_map_disjoint_applies; [exact (fp_disjoint_sym _ _ Hd) | exact H] | split; [exact Hq | reflexivity]].
    + apply state_updates_write; split; [exists u; split; [apply state_map_disjoint_applies; [exact Hd | exact Hp] | exact Ht] |].
      apply state_write_comm; exact Hd.
Qed.

Lemma mint_node o o' u : mint_st o o' -> fp_applies ph o u ->
  spine_node u /\ exists u', fp_applies ph o' u' /\ forall l0, has_mut_entry l0 u -> has_mut_entry l0 u'.
Proof.
  intros (t & bc & H & Hq & ->) Hu; rewrite (fp_applies_det _ _ _ _ Hu H).
  split; [exact I |]; exists (VBorrow t (seat q E bc)); split; [exact (mint_at _ _ _ H) |].
  intros l0 Hm; inversion Hm as [? ? ? q' a He]; subst.
  assert (Hne : q' <> q) by (intros ->; pose proof (vp_applies_det _ _ _ _ He Hq) as C; discriminate C).
  exact (HasMutEntry _ _ _ _ _ (content_upd_other _ _ _ _ _ Hne He)).
Qed.

Lemma mint_spine_entry o o' q' b l' o1 :
  mint_st o o' -> entry_sig b <> None -> fea_applies (Inframes 0 InVar, ([], q')) o b ->
  state_updates_entry (Inframes 0 InVar, ([], q')) o (set_label l' b) o1 ->
  exists b' o1', mint_st o1 o1' /\ entry_sig b' = entry_sig b /\
    fea_applies (fea_of ph q') o' b' /\ state_updates_entry (fea_of ph q') o' (set_label l' b') o1'.
Proof.
  intros (t & bc & H & Hq & ->) Hsig Hb Hu.
  apply (state_updates_entry_label _ _ _ _ _ Hb) in Hu; simpl in Hu; subst o1.
  destruct (fea_applies_inv _ _ _ Hb) as (t0 & bc0 & Hp & He); simpl in Hp, He.
  pose proof (fp_applies_det _ _ _ _ Hp H) as Ev; injection Ev as -> ->.
  assert (Hne : q' <> q) by (intros ->; rewrite (vp_applies_det _ _ _ _ He Hq) in Hsig; exact (Hsig eq_refl)).
  assert (Hfa : fea_applies (fea_of ph q') (state_write ph o (VBorrow t (seat q E bc))) b)
    by exact (fea_applies_at _ _ _ _ _ _ (mint_at _ _ _ H) (content_upd_other _ _ _ _ _ Hne He)).
  exists b, (state_map ph (relabel_node q' l') (state_write ph o (VBorrow t (seat q E bc)))).
  split; [| split; [reflexivity | split; [exact Hfa | apply (state_updates_entry_label _ _ _ _ _ Hfa); reflexivity]]].
  exists t, (content_upd q' (set_label l') bc); split.
  - exact (state_map_applies _ _ _ (relabel_node q' l') H).
  - split; [apply content_upd_other; [congruence | exact Hq] |].
    rewrite (state_map_at _ _ _ _ (mint_at _ _ _ H)), (state_map_at _ _ _ _ H), !state_write_write; simpl.
    unfold seat; rewrite content_upd_comm; [reflexivity | congruence].
Qed.

Lemma mint_spine_kill o o' o1 o1' q' b :
  mint_st o o' -> mint_st o1 o1' -> (forall k, b <> BDead k) -> fea_applies (Inframes 0 InVar, ([], q')) o b ->
  state_updates_entry (Inframes 0 InVar, ([], q')) o (BDead (entry_mode b)) o1 ->
  fea_applies (fea_of ph q') o' b /\ state_updates_entry (fea_of ph q') o' (BDead (entry_mode b)) o1'.
Proof.
  intros (t & bc & H & Hq & ->) Hm1 Hl Hb Hu.
  apply (state_updates_entry_kill _ _ _ _ _ Hb eq_refl) in Hu; unfold fea_path, fea_vp in Hu; cbn [fst snd] in Hu; subst o1.
  destruct (fea_applies_inv _ _ _ Hb) as (t0 & bc0 & Hp & He); unfold fea_path, fea_vp in Hp, He; cbn [fst snd] in Hp, He.
  pose proof (fp_applies_det _ _ _ _ Hp H) as Ev; injection Ev as -> ->.
  assert (Hne : q' <> q) by (intros ->; exact (Hl _ (vp_applies_det _ _ _ _ He Hq))).
  assert (Hfa : fea_applies (fea_of ph q') (state_write ph o (VBorrow t (seat q E bc))) b)
    by exact (fea_applies_at _ _ _ _ _ _ (mint_at _ _ _ H) (content_upd_other _ _ _ _ _ Hne He)).
  split; [exact Hfa |].
  apply (state_updates_entry_kill _ _ _ _ _ Hfa eq_refl); cbn [fea_path fea_vp fea_of fst snd].
  set (bc' := content_upd q' (fun _ => BDead (entry_mode b)) bc).
  assert (Hm2 : mint_st (state_map ph (kill_node q' (entry_mode b)) o) (state_write ph (state_map ph (kill_node q' (entry_mode b)) o) (VBorrow t (seat q E bc')))).
  { exists t, bc'; split; [exact (state_map_applies _ _ _ (kill_node q' (entry_mode b)) H) |].
    split; [exact (content_upd_other _ _ _ _ _ (fun E => Hne (eq_sym E)) Hq) | reflexivity]. }
  rewrite (mint_det _ _ _ Hm1 Hm2).
  rewrite (state_map_at _ _ _ _ (mint_at _ _ _ H)), (state_map_at _ _ _ _ H), !state_write_write; simpl.
  unfold seat, bc'; rewrite content_upd_comm; [reflexivity | congruence].
Qed.

Lemma mint_locs o o' l0 : mint_st o o' -> state_contains_loc l0 o' -> state_contains_loc l0 o \/ l0 = l.
Proof.
  intros (t & bc & H & Hq & ->) Hc.
  assert (Hu : state_updates ph o (VBorrow t (seat q E bc)) (state_write ph o (VBorrow t (seat q E bc)))).
  { apply state_updates_write; split; [| reflexivity].
    exists (VBorrow t bc); split; [exact H | simpl; rewrite (view_of_seat q TMut (BMut l (VMutLoan l T)) bc Hq eq_refl); reflexivity]. }
  destruct (state_updates_locs _ _ _ _ _ Hu Hc) as [C | C]; [left; exact C |].
  apply vcl_borrow in C as (q' & b & He & Hx).
  destruct (viewpoint_eq_dec q' q) as [-> | Hne].
  - destruct (content_upd_same _ _ _ _ He) as [b0 [_ ->]]; simpl in Hx.
    destruct Hx as [-> | Hx]; [right; reflexivity |].
    inversion Hx as [? dp ? sv Hd Hb]; subst; inversion Hd; subst; inversion Hb; subst;
      try match goal with H' : has_mut_entry _ _ |- _ => inversion H' | H' : has_shr_entry _ _ |- _ => inversion H' end;
      right; reflexivity.
  - left; apply (fp_applies_locs _ _ _ _ H), (entry_contains_in _ _ _ _ _ (content_upd_back _ _ _ _ _ Hne He) Hx).
Qed.

Lemma mint_rel l0 l1 F F' :
  l0 <> l -> l1 <> l -> mint_st (fstate F) (fstate F') ->
  mint_st (fstate (map (relabel_frame l0 l1) F)) (fstate (map (relabel_frame l0 l1) F')).
Proof.
  intros H0 H1 (t & bc & H & Hq & Ew).
  assert (ER : forall G, fstate (map (relabel_frame l0 l1) G) = relabel_state l0 l1 (fstate G)) by reflexivity.
  rewrite !ER, Ew; exists t, (relabel_content l0 l1 bc); split; [exact (fp_applies_relabel _ _ _ _ _ H) |].
  split; [exact (vp_relabel _ _ _ _ _ Hq) |].
  rewrite state_write_relabel, relabel_borrow; f_equal; f_equal; unfold seat; rewrite relabel_content_upd; simpl.
  rewrite (ren_absent l0 l1 l) by congruence; reflexivity.
Qed.

Lemma mint_ok : reloc_ok mint [l] (fun _ => True).
Proof.
  constructor; simpl.
  - intros F F1 F2 P1 P2 [-> H1] [-> H2]; split; [| reflexivity].
    pose proof (mint_det _ _ _ H1 H2) as Ef; injection Ef as Ef; exact Ef.
  - intros F F' P [-> _]; reflexivity.
  - intros o o' n x d v H Hs Hv; apply mint_state in H; exact (mint_get _ _ _ _ _ _ H Hs Hv).
  - intros o1 o1' o2 n x d w H Hs Hu; apply mint_state in H.
    destruct (mint_upd _ _ _ _ _ _ _ H Hs Hu) as (o2' & H2 & Hu'); exists o2'; split; [apply mint_state |]; assumption.
  - intros o o' n x d u H [Ex ->] Hu; injection Ex as -> ->; apply mint_state in H; exact (mint_node _ _ _ H Hu).
  - intros o o' n x d q' b l' o1 H [Ex ->] Hsig Hb Hu; injection Ex as -> ->; apply mint_state in H.
    destruct (mint_spine_entry _ _ _ _ _ _ H Hsig Hb Hu) as (b' & o1' & H1 & R); exists b', o1'; split; [apply mint_state |]; assumption.
  - intros o o' o1 o1' n x d q' b H H1 [Ex ->] Hl Hb Hu; injection Ex as -> ->; apply mint_state in H; apply mint_state in H1.
    destruct (mint_spine_kill _ _ _ _ _ _ H H1 Hl Hb Hu) as [Hb' Hu']; split; [exact Hb' | split; [exact Hu' | exact (fun Hd => Hd)]].
  - intros n x d; destruct (slot_eq_dec (n, x) (0, InVar)) as [E1 | N1]; [destruct d; [left; split; [exact E1 | reflexivity] |] |];
      right; intros [E2 E3]; [discriminate E3 | exact (N1 E2)].
  - intros o o' l0 H Hc; apply mint_state in H; destruct (mint_locs _ _ _ H Hc) as [C | C]; [left; exact C | right; left; symmetry; exact C].
  - intros n x d _ Hin; exact Hin.
  - intros n x d r i E; discriminate E.
  - intros o o' n x d u _ _ _ _ _ Hn; exact Hn.
  - intros l0 l1 F F' P H0 H1 [-> Hm]; split; [reflexivity |].
    apply mint_rel; [intro C; apply H0; left; symmetry; exact C | intro C; apply H1; left; symmetry; exact C | exact Hm].
Qed.

End Mint.

Lemma mint_rename q T l l' o o' :
  ~ state_contains_loc l o -> ~ state_contains_loc l' o -> mint_st q T l o o' -> mint_st q T l' o (relabel_state l l' o').
Proof.
  intros H0 H1 (t & bc & H & Hq & ->).
  assert (Hb : relabel_val l l' (VBorrow t bc) = VBorrow t bc)
    by (apply relabel_val_absent; intro C; [apply H0 | apply H1]; exact (fp_applies_locs _ _ _ _ H C)).
  exists t, bc; split; [exact H |]; split; [exact Hq |].
  rewrite state_write_relabel, (relabel_state_absent _ _ _ H0 H1), relabel_borrow; f_equal; f_equal.
  rewrite relabel_borrow in Hb; injection Hb as Hb.
  unfold seat; rewrite relabel_content_upd, Hb; simpl.
  replace (ren l l' l) with l' by (unfold ren; rewrite Nat.eqb_refl; reflexivity); reflexivity.
Qed.

Lemma mint_minted q T l o o' : mint_st q T l o o' ->
  state_contains_shr_loan l o' \/ (state_contains_mut_loan l o' /\ state_contains_mut_bor l o').
Proof.
  intros (t & bc & H & Hq & ->); right; split.
  - refine (SCML _ _ (Inframes 0 InVar, [PiUnbor q]) T _).
    apply (fp_applies_app (Inframes 0 InVar, []) [PiUnbor q] _ _ _ (mint_at _ _ _ _ _ _ H)).
    eapply DPUnbor; [exact (content_upd_applies _ _ _ (fun _ => BMut l (VMutLoan l T)) Hq) | constructor].
  - refine (SCMB _ _ (Inframes 0 InVar, []) _ (mint_at _ _ _ _ _ _ H) _).
    exact (HasMutEntry _ _ _ _ _ (content_upd_applies _ _ _ (fun _ => BMut l (VMutLoan l T)) Hq)).
Qed.

(** The left follows the mint with a fresh label of its own. *)
Theorem le_sharp_mint q T ol or or' lr :
  slot_dead 0 InVar q TMut ol -> le_sharp ol or -> ~ state_contains_loc lr or -> mint_st q T lr or or' ->
  exists l ol', ~ state_contains_loc l ol /\ mint_st q T l ol ol' /\ le_sharp ol' or'.
Proof.
  intros Hd0 Hle Hf Hm.
  destruct (le_sharp_reloc_fresh (mint q T) (fun _ => True) (slot_dead 0 InVar q TMut) (mint_ok q T)
              (fun a b H => le1_slot_dead a b 0 InVar q TMut H)) with (ol := ol) (or := or) (or' := or') (lr := lr)
    as (l & ol' & Hfl & Hr & _ & Hle'); try exact I.
  - intros l l' o o' H0 H1 H; apply mint_state in H; apply mint_state; exact (mint_rename _ _ _ _ _ _ H0 H1 H).
  - intros l o o' H; apply mint_state in H; exact (mint_minted _ _ _ _ _ H).
  - intros l a b b' _ _ Hia Hab Hb _; apply mint_state in Hb; destruct Hb as (t & bc & H & Hq & _).
    destruct (slot_ref_down _ _ _ _ _ Hab H (ex_intro _ t (ex_intro _ bc eq_refl))) as (v' & Ha & (t' & bc' & ->)).
    exists (state_write (Inframes 0 InVar, []) a (VBorrow t' (seat q (BMut l (VMutLoan l T)) bc'))); split; [| exact I].
    apply mint_state; exists t', bc'; split; [exact Ha | split; [exact (Hia _ _ Ha) | reflexivity]].
  - exact Hd0.
  - exact Hle.
  - exact Hf.
  - apply mint_state; exact Hm.
  - exists l, ol'; split; [exact Hfl |]; split; [apply mint_state; exact Hr | exact Hle'].
Qed.
