(*! A symbolic views run of a checked program is followed by every LLBC+
    state that refines its start: vanilla's [borrow_check_soundness_plus]
    (proofs/vanilla/soundness/SoundnessPlus.v).  Each symbolic step is
    answered from [sharp_to_combined] of its state, and [eval_preserves_leq]
    carries the answer to the refining state. *)

From Stdlib Require Import List Lia PeanoNat Relations.Relation_Operators.
Require Import Mechanization.semantics.views.combined.PlusSemantics.
Require Import Mechanization.semantics.common.data.Base Mechanization.proofs.common.lib Mechanization.proofs.common.operations.CommonOperations.
Require Import Mechanization.proofs.views.spec.StateWF.
Require Import Mechanization.proofs.views.spec.Translation.
Require Import Mechanization.proofs.views.invariants.StateWFPreservation.
Require Import Mechanization.proofs.views.simulation.ResultRefinement.
Require Import Mechanization.proofs.views.simulation.Monotonicity.
Require Import Mechanization.proofs.views.simulation.SimulationPlus.
Require Import Mechanization.proofs.views.soundness.SymToPlus.
Require Import Mechanization.proofs.views.soundness.LabelSwap.
Require Import Mechanization.proofs.views.soundness.CheckEntry.
Require Import Mechanization.proofs.views.soundness.CallReborrows.
Require Import Mechanization.proofs.views.combined.Relabel.
Require Import Mechanization.proofs.views.symbolic.operations.ValueOperations.
Require Import Mechanization.proofs.views.combined.Framing.
Require Import Mechanization.proofs.views.soundness.JoinFraming.
Require Import Mechanization.proofs.views.invariants.TypingEval.
Require Import Mechanization.proofs.views.invariants.LabelsTyped.
Require Import Mechanization.proofs.views.invariants.RefsFit.
Require Import Mechanization.proofs.views.invariants.StateLabels.
Require Import Mechanization.proofs.views.invariants.Endpoints.
Require Mechanization.semantics.views.symbolic.SymbolicSemantics.
Require Mechanization.proofs.views.symbolic.SymbolicSemantics.
Require Import Mechanization.proofs.views.combined.FreshLabel.
Module Sym := Mechanization.semantics.views.symbolic.SymbolicSemantics.
Module SymSem := Mechanization.proofs.views.symbolic.SymbolicSemantics.
Import ListNotations.

(** * Results *)

Lemma res_plus_refines_via_bridge sl sr sharp :
  res_state_refines sl sr -> res_plus_refines_res_sharp sr sharp -> res_plus_refines_res_sharp sl sharp.
Proof.
  intros Hl Hr r Hin; specialize (Hl r Hin).
  destruct r as [| [] o]; [left; reflexivity | | right; left; eexists; reflexivity |];
    destruct Hl as [o' [Hin' Hle]];
    destruct (Hr _ Hin') as [E | [[o1 E] | (r & o1 & o1sharp & E & Hrt & Hle1 & Hs)]]; try discriminate;
    injection E as <- <-; right; right; eexists; exists o, o1sharp;
    (split; [reflexivity | split; [exact Hrt | split; [exact (rt_trans _ _ _ _ _ Hle Hle1) | exact Hs]]]).
Qed.

Lemma res_plus_refines_incl R A B :
  res_plus_refines_res_sharp R A -> incl A B -> res_plus_refines_res_sharp R B.
Proof.
  intros H Hi r Hin; destruct (H r Hin) as [? | [? | (rt & o1 & o1sharp & E & Hrt & Hle & Hs)]]; auto.
  right; right; exists rt, o1, o1sharp; auto.
Qed.

Lemma res_plus_refines_app R1 R2 S :
  res_plus_refines_res_sharp R1 S -> res_plus_refines_res_sharp R2 S -> res_plus_refines_res_sharp (R1 ++ R2) S.
Proof. intros H1 H2 r Hin; apply in_app_or in Hin as [Hin | Hin]; auto. Qed.

Lemma res_plus_refines_concat Rs S :
  Forall (fun R => res_plus_refines_res_sharp R S) Rs -> res_plus_refines_res_sharp (concat Rs) S.
Proof.
  intros H r Hin; apply in_concat in Hin as [R [HR Hin]].
  rewrite Forall_forall in H; exact (H R HR r Hin).
Qed.

Lemma res_plus_refines_single r o :
  (r = RUnit \/ r = RRet) -> res_plus_refines_res_sharp [Finished r (sharp_to_combined o)] [(r, o)].
Proof.
  intros Hr x [<- | []]; right; right; exists r, (sharp_to_combined o), o.
  repeat split; [exact Hr | apply rt_refl | left; reflexivity].
Qed.

Lemma sym_In_unit_states (R : list (res * SymState.state)) o :
  In o (Sym.unit_states R) <-> In (RUnit, o) R.
Proof.
  unfold Sym.unit_states; rewrite in_flat_map; split.
  - intros [[[] o'] [Hin Ho]]; simpl in Ho; try contradiction.
    destruct Ho as [<- | []]; exact Hin.
  - intro Hin; exists (RUnit, o); split; [exact Hin | left; reflexivity].
Qed.

Lemma sym_In_non_unit (R : list (res * SymState.state)) r o :
  r <> RUnit -> In (r, o) R -> In (r, o) (Sym.non_unit R).
Proof. intros Hr Hin; unfold Sym.non_unit; apply filter_In; split; [exact Hin | destruct r; congruence]. Qed.

(** * The call *)

(** The callee's check, run in LLBC+ from the entry state its signature
    prescribes: each result panics, runs out of fuel, or returns refining
    the exit state. *)
Definition check_entry_plus (localty inty retty : ty) (vb : val) (a_init : region_abs) : state :=
  sharp_to_combined
    {| SymState.vars := {| SymState.locv := bot_of localty; SymState.inv := vb; SymState.retv := bot_of retty |};
       SymState.anons := []; SymState.abs := [a_init] |}.

Definition check_exit_plus (localty inty : ty) (vout : val) (a_fin : region_abs) : state :=
  sharp_to_combined
    {| SymState.vars := {| SymState.locv := bot_of localty; SymState.inv := bot_of inty; SymState.retv := vout |};
       SymState.anons := []; SymState.abs := [a_fin] |}.

Definition body_result_ok (o1 : state) (r : stmt_res) : Prop :=
  r = NoFuel \/
  exists tag o', r = Finished tag o' /\ (tag = RPanic \/ tag = RRet /\ le_sharp o' o1).

Definition borrow_checks_plus pr (f : fndecl) n (a_ext : region_abs) (vb : val) (a_init : region_abs)
  (vout : val) (a_fin : region_abs) (R : list stmt_res) : Prop :=
  Sym.init_extern (arg f) a_ext /\
  Sym.inst_arg (arg f) a_ext vb a_init /\
  Sym.inst_arg (ret f) a_ext vout a_fin /\
  stmt_evals pr (check_entry_plus (local f) (arg f) (ret f) vb a_init) (body f) n R /\
  Forall (body_result_ok (check_exit_plus (local f) (arg f) vout a_fin)) R.

Definition res_vals (r : stmt_res) : list val :=
  match r with NoFuel => [] | Finished _ o => state_vals o end.

(** Every label a check mentions, as one state. *)
Definition pack (a_ext : region_abs) (vb : val) (a_init : region_abs) (vout : val) (a_fin : region_abs)
  (R : list stmt_res) : state :=
  {| frames := [{| locv := vb; inv := vout; retv := VUnit |}];
     anons := flat_map res_vals R; abs := [a_ext; a_init; a_fin] |}.

(** ** The callee's check *)

Lemma check_entry_plus_relabel l0 l1 localty inty retty vb a :
  relabel_state l0 l1 (check_entry_plus localty inty retty vb a) =
  check_entry_plus localty inty retty (relabel_val l0 l1 vb) (map (relabel_val l0 l1) a).
Proof. unfold check_entry_plus, relabel_state, sharp_to_combined; simpl; rewrite !relabel_bot; reflexivity. Qed.

Lemma check_exit_plus_relabel l0 l1 localty inty vout a :
  relabel_state l0 l1 (check_exit_plus localty inty vout a) =
  check_exit_plus localty inty (relabel_val l0 l1 vout) (map (relabel_val l0 l1) a).
Proof. unfold check_exit_plus, relabel_state, sharp_to_combined; simpl; rewrite !relabel_bot; reflexivity. Qed.

Lemma body_result_ok_relabel l0 l1 o1 r :
  body_result_ok o1 r -> body_result_ok (relabel_state l0 l1 o1) (relabel_res l0 l1 r).
Proof.
  intros [-> | (tag & o' & -> & Hd)]; [left; reflexivity |].
  right; exists tag, (relabel_state l0 l1 o'); split; [reflexivity |].
  destruct Hd as [-> | [-> Hle]]; [left; reflexivity | right; split; [reflexivity | apply le_sharp_relabel; exact Hle]].
Qed.

Lemma borrow_checks_plus_relabel l0 l1 pr f n a_ext vb a_init vout a_fin R :
  borrow_checks_plus pr f n a_ext vb a_init vout a_fin R ->
  borrow_checks_plus pr f n (map (relabel_val l0 l1) a_ext) (relabel_val l0 l1 vb) (map (relabel_val l0 l1) a_init)
    (relabel_val l0 l1 vout) (map (relabel_val l0 l1) a_fin) (map (relabel_res l0 l1) R).
Proof.
  intros (Hext & Hinit & Hfin & Hev & Hok).
  split; [apply init_extern_relabel; exact Hext |].
  split; [apply inst_arg_relabel; exact Hinit |].
  split; [apply inst_arg_relabel; exact Hfin |].
  split; [rewrite <- check_entry_plus_relabel; apply stmt_evals_relabel; exact Hev |].
  rewrite <- check_exit_plus_relabel; apply Forall_map; eapply Forall_impl; [| exact Hok].
  intros r Hr; apply body_result_ok_relabel; exact Hr.
Qed.

Lemma pack_relabel l0 l1 a_ext vb a_init vout a_fin R :
  relabel_state l0 l1 (pack a_ext vb a_init vout a_fin R) =
  pack (map (relabel_val l0 l1) a_ext) (relabel_val l0 l1 vb) (map (relabel_val l0 l1) a_init)
    (relabel_val l0 l1 vout) (map (relabel_val l0 l1) a_fin) (map (relabel_res l0 l1) R).
Proof.
  unfold pack, relabel_state; simpl; f_equal.
  induction R as [| r R IH]; simpl; [reflexivity |].
  rewrite map_app, IH; f_equal; destruct r as [| tag o]; simpl; [reflexivity | symmetry; apply state_vals_relabel].
Qed.

Lemma borrow_checks_plus_fresh_aux pr f n (Bad : loc -> Prop) B (HB : forall l, Bad l -> l <= B) cands :
  forall a_ext vb a_init vout a_fin R,
    borrow_checks_plus pr f n a_ext vb a_init vout a_fin R ->
    (forall l, state_contains_loc l (pack a_ext vb a_init vout a_fin R) -> In l cands \/ ~ Bad l) ->
    exists a_ext' vb' a_init' vout' a_fin' R',
      borrow_checks_plus pr f n a_ext' vb' a_init' vout' a_fin' R' /\
      forall l, state_contains_loc l (pack a_ext' vb' a_init' vout' a_fin' R') -> ~ Bad l.
Proof.
  induction cands as [| x cands IH]; intros a_ext vb a_init vout a_fin R Hbc Hinv.
  { exists a_ext, vb, a_init, vout, a_fin, R; split; [exact Hbc |].
    intros l Hl; destruct (Hinv l Hl) as [[] | H]; exact H. }
  set (P := pack a_ext vb a_init vout a_fin R) in *.
  set (m := S (Nat.max (state_max_loc P) B)).
  assert (HmP : ~ state_contains_loc m P) by (apply fresh_above; lia).
  assert (HmB : ~ Bad m) by (intro H; apply HB in H; lia).
  apply (IH (map (relabel_val x m) a_ext) (relabel_val x m vb) (map (relabel_val x m) a_init)
            (relabel_val x m vout) (map (relabel_val x m) a_fin) (map (relabel_res x m) R));
    [apply borrow_checks_plus_relabel; exact Hbc |].
  intros l Hl; rewrite <- pack_relabel in Hl; apply scl_relabel in Hl; fold P in Hl.
  assert (El : l = ren x m (ren x m l)) by (symmetry; apply ren_ren).
  destruct (Nat.eq_dec (ren x m l) x) as [E | Hne].
  - right; rewrite El, E; unfold ren; rewrite Nat.eqb_refl; exact HmB.
  - assert (Hnm : ren x m l <> m) by (intro E; rewrite E in Hl; exact (HmP Hl)).
    rewrite El, ren_absent by assumption.
    destruct (Hinv _ Hl) as [[E | Hin] | HnB]; [exfalso; exact (Hne (eq_sym E)) | left; exact Hin | right; exact HnB].
Qed.

Lemma borrow_checks_plus_fresh pr f n (Bad : loc -> Prop) B (HB : forall l, Bad l -> l <= B)
  a_ext vb a_init vout a_fin R :
  borrow_checks_plus pr f n a_ext vb a_init vout a_fin R ->
  exists a_ext' vb' a_init' vout' a_fin' R',
    borrow_checks_plus pr f n a_ext' vb' a_init' vout' a_fin' R' /\
    forall l, state_contains_loc l (pack a_ext' vb' a_init' vout' a_fin' R') -> ~ Bad l.
Proof.
  intro H.
  eapply borrow_checks_plus_fresh_aux
    with (cands := seq 0 (S (state_max_loc (pack a_ext vb a_init vout a_fin R)))); [exact HB | exact H |].
  intros l Hl; left; apply in_seq; apply state_contains_loc_le in Hl; lia.
Qed.

Lemma map_rv_nil (a : list val) : map (relabel_vals []) a = a.
Proof. rewrite <- (map_id a) at 2; apply map_ext; intro; reflexivity. Qed.

Lemma map_rrl_nil (R : list stmt_res) : map (relabel_res_list []) R = R.
Proof. rewrite <- (map_id R) at 2; apply map_ext; intros [| tag o]; reflexivity. Qed.

Lemma borrow_checks_plus_relabel_list (Sw : relabling) pr f n :
  forall a_ext vb a_init vout a_fin R,
    borrow_checks_plus pr f n a_ext vb a_init vout a_fin R ->
    borrow_checks_plus pr f n (map (relabel_vals Sw) a_ext) (relabel_vals Sw vb) (map (relabel_vals Sw) a_init)
      (relabel_vals Sw vout) (map (relabel_vals Sw) a_fin) (map (relabel_res_list Sw) R).
Proof.
  induction Sw as [| [k k'] Sw IH]; intros a_ext vb a_init vout a_fin R H.
  - rewrite !map_rv_nil, map_rrl_nil; exact H.
  - assert (Em : forall a, map (relabel_vals ((k, k') :: Sw)) a = map (relabel_val k k') (map (relabel_vals Sw) a))
      by (intro a; rewrite map_map; reflexivity).
    assert (Er : map (relabel_res_list ((k, k') :: Sw)) R = map (relabel_res k k') (map (relabel_res_list Sw) R))
      by (rewrite map_map; apply map_ext; intros [| tag o]; reflexivity).
    rewrite !Em, Er; simpl.
    apply borrow_checks_plus_relabel; apply IH; exact H.
Qed.

Lemma pack_fresh_relabel_list (Good : loc -> Prop) (Sw : relabling) :
  Forall (fun p => Good (fst p) /\ Good (snd p)) Sw ->
  forall a_ext vb a_init vout a_fin R,
    (forall l, state_contains_loc l (pack a_ext vb a_init vout a_fin R) -> Good l) ->
    forall l, state_contains_loc l
      (pack (map (relabel_vals Sw) a_ext) (relabel_vals Sw vb) (map (relabel_vals Sw) a_init)
            (relabel_vals Sw vout) (map (relabel_vals Sw) a_fin) (map (relabel_res_list Sw) R)) -> Good l.
Proof.
  induction Sw as [| [k k'] Sw IH]; intros HS a_ext vb a_init vout a_fin R Hg l Hl.
  - rewrite !map_rv_nil, map_rrl_nil in Hl; exact (Hg l Hl).
  - inversion HS as [| ? ? [Gk Gk'] HS']; subst.
    assert (Em : forall a, map (relabel_vals ((k, k') :: Sw)) a = map (relabel_val k k') (map (relabel_vals Sw) a))
      by (intro a; rewrite map_map; reflexivity).
    assert (Er : map (relabel_res_list ((k, k') :: Sw)) R = map (relabel_res k k') (map (relabel_res_list Sw) R))
      by (rewrite map_map; apply map_ext; intros [| tag o]; reflexivity).
    rewrite !Em, Er in Hl; simpl in Hl.
    rewrite <- pack_relabel in Hl; apply scl_relabel in Hl.
    specialize (IH HS' _ _ _ _ _ _ Hg _ Hl).
    unfold ren in IH; destruct (Nat.eqb_spec l k); [subst; exact Gk |].
    destruct (Nat.eqb_spec l k'); [subst; exact Gk' | exact IH].
Qed.

Lemma pack_contains_out l a_ext vb a_init vout a_fin R a :
  (forall w, In w a -> In w a_fin) -> out_loc l vout a -> state_contains_loc l (pack a_ext vb a_init vout a_fin R).
Proof.
  intros Hsub [Hv | (w & Hw & Hc)].
  - apply (contains_loc_vals _ _ vout); [unfold state_vals; simpl; auto | exact Hv].
  - apply (contains_loc_vals _ _ w); [| exact Hc].
    unfold state_vals; simpl; right; right; right; apply in_or_app; right; rewrite !app_nil_r.
    apply in_or_app; right; apply in_or_app; right; exact (Hsub w Hw).
Qed.

(** The symbolic check of a function, run in LLBC+ at one less fuel. *)
Lemma borrow_checks_translate pr f n :
  (forall o osharp s ssharp,
     le_sharp o (sharp_to_combined osharp) -> state_wf o -> Sym.stmt_evals pr osharp s ssharp ->
     exists R, stmt_evals pr o s n R /\ res_plus_refines_res_sharp R ssharp) ->
  Sym.borrow_checks pr f ->
  exists a_ext vb a_init vout a_fin R, borrow_checks_plus pr f n a_ext vb a_init vout a_fin R.
Proof.
  intros IHn (o0 & o1 & ss & Hinit & Hev & Href).
  inversion Hinit as [fd ext vin ain vout aout Hext Hia Hfa E1 E2 E3]; subst.
  pose proof Hia as (a_out & Hpo & Hfr & Ea).
  assert (Hwf : state_wf (check_entry_plus (local f) (arg f) (ret f) vin ain))
    by (subst ain; exact (check_state_state_wf (local f) (arg f) (ret f) ext a_out vin Hext Hpo Hfr)).
  match type of Hev with Sym.stmt_evals _ ?os _ _ =>
    destruct (IHn (check_entry_plus (local f) (arg f) (ret f) vin ain) os (body f) ss (rt_refl _ _ _) Hwf Hev)
      as [R [HR Hrefs]]
  end.
  exists ext, vin, ain, vout, aout, R.
  split; [exact Hext |]; split; [exact Hia |]; split; [exact Hfa |]; split; [exact HR |].
  apply Forall_forall; intros r Hr.
  destruct (Hrefs r Hr) as [-> | [[o ->] | (rt & o & osh & -> & Hrt & Hle & Hin)]];
    [left; reflexivity | right; exists RPanic, o; split; [reflexivity | left; reflexivity] |].
  specialize (Href (rt, osh) Hin); simpl in Href.
  destruct Hrt as [-> | ->]; [destruct Href as [E | [E _]]; discriminate |].
  destruct Href as [E | [_ Hle']]; [discriminate |].
  right; exists RRet, o; split; [reflexivity | right; split; [reflexivity |]].
  exact (rt_trans _ _ _ _ _ Hle (le_sharp_to _ _ Hle')).
Qed.

(** The callee's check at one less fuel, its labels moved off [F]. *)
Lemma borrow_checks_plus_aligned pr f n :
  (forall o osharp s ssharp,
     le_sharp o (sharp_to_combined osharp) -> state_wf o -> Sym.stmt_evals pr osharp s ssharp ->
     exists R, stmt_evals pr o s n R /\ res_plus_refines_res_sharp R ssharp) ->
  Sym.borrow_checks pr f ->
  forall vout a_out F,
    Sym.proj_output (ret f) vout a_out ->
    (forall l, val_contains_loc l vout \/ Sym.abs_contains_loc l a_out -> ~ state_contains_loc l F) ->
    exists a_ext vb a_init a_fin R,
      borrow_checks_plus pr f n a_ext vb a_init vout a_fin R /\
      forall l, state_contains_loc l (pack a_ext vb a_init vout a_fin R) -> ~ state_contains_loc l F.
Proof.
  intros IHn bc vout a_out F po fresh_out.
  destruct (borrow_checks_translate pr f n IHn bc) as (a_ext0 & vb0 & a_init0 & vout0 & a_fin0 & R0 & H0).
  set (Fo := pack [] VUnit [] vout a_out []).
  set (Bad := fun l => state_contains_loc l F \/ out_loc l vout a_out).
  destruct (borrow_checks_plus_fresh pr f n Bad (Nat.max (state_max_loc F) (state_max_loc Fo))
              ltac:(intros l [Hl | Hl];
                    [apply state_contains_loc_le in Hl; lia |];
                    apply (pack_contains_out l [] VUnit [] vout a_out [] a_out (fun w H => H)) in Hl;
                    apply state_contains_loc_le in Hl; fold Fo in Hl; lia)
              _ _ _ _ _ _ H0)
    as (a_ext1 & vb1 & a_init1 & vout1 & a_fin1 & R1 & H1 & fresh1).
  pose proof H1 as (_ & _ & (a_out1 & po1 & _ & un1) & _).
  assert (Hsub1 : forall w, In w a_out1 -> In w a_fin1) by (rewrite un1; intros w Hw; apply in_or_app; right; exact Hw).
  destruct (proj_output_align (ret f) vout1 vout a_out1 a_out po1 po) as [Sw [HS FS]].
  { intros l Hl Hl'; apply (fresh1 l); [eapply pack_contains_out; [exact Hsub1 | exact Hl'] | right; exact Hl]. }
  apply (borrow_checks_plus_relabel_list Sw) in H1.
  rewrite HS in H1.
  exists (map (relabel_vals Sw) a_ext1), (relabel_vals Sw vb1),
         (map (relabel_vals Sw) a_init1), (map (relabel_vals Sw) a_fin1), (map (relabel_res_list Sw) R1).
  split; [exact H1 |].
  rewrite <- HS.
  apply pack_fresh_relabel_list with (Good := fun l => ~ state_contains_loc l F).
  2:{ intros l Hl HF; apply (fresh1 l Hl); left; exact HF. }
  eapply Forall_impl; [| exact FS]; intros [l l'] [Hl Hl']; simpl in *; split.
  - intro HF; apply (fresh1 l); [eapply pack_contains_out; [exact Hsub1 | exact Hl] | left; exact HF].
  - exact (fresh_out l' Hl').
Qed.

(** ** Assumed *)

Lemma pack_nil_labels l a_ext v' a_ext_in vout a_out :
  state_contains_loc l (pack a_ext v' (a_ext ++ a_ext_in) vout (a_ext ++ a_out) []) <->
  Sym.abs_contains_loc l a_ext \/ val_contains_loc l v' \/ Sym.abs_contains_loc l a_ext_in \/
  val_contains_loc l vout \/ Sym.abs_contains_loc l a_out.
Proof.
  rewrite scl_labels, !vcl_labels, !acl_labels; unfold pack, state_vals, labels; simpl.
  rewrite !app_nil_r, !flat_map_app, !in_app_iff; tauto.
Qed.

(** The abstractions a call adds to the caller ([o_f]) relate the caller's
    state at the call to the callee's entry, and the callee's exit to the
    caller's state after it, as vanilla's [call_reborrows]: [call_reborrows_loans].
    The argument's shared entries get their loans from
    [shr_entries_have_loans]: no [le1] rule relabels a shared entry whose
    loan is absent. *)
Lemma call_reborrows o_src op v o0 inty localty retty a_ext a_ext_in a_out a_in v' vout :
  Sym.op_evals o_src op v o0 -> state_wf (sharp_to_combined o_src) ->
  val_ty v inty ->
  Sym.init_extern inty a_ext ->
  Sym.proj_output inty v' a_ext_in ->
  Sym.proj_output retty vout a_out ->
  Sym.proj_input v a_in ->
  (forall l, Sym.abs_contains_loc l a_ext -> ~ (val_contains_loc l v' \/ Sym.abs_contains_loc l a_ext_in)) ->
  (forall l, Sym.abs_contains_loc l a_ext -> ~ (val_contains_loc l vout \/ Sym.abs_contains_loc l a_out)) ->
  (forall l, state_contains_loc l (pack a_ext v' (a_ext ++ a_ext_in) vout (a_ext ++ a_out) []) ->
     ~ state_contains_loc l (sharp_to_combined o0)) ->
  (forall l, state_contains_loc l (pack a_ext v' (a_ext ++ a_ext_in) vout (a_ext ++ a_out) []) ->
     ~ val_contains_loc l v) ->
  let init_local := check_entry_plus localty inty retty v' (a_ext ++ a_ext_in) in
  let final_local := check_exit_plus localty inty vout (a_ext ++ a_out) in
  let o_begin :=
    {| frames := {| locv := bot_of localty; inv := v; retv := bot_of retty |} :: frames (sharp_to_combined o0);
       anons := anons (sharp_to_combined o0); abs := abs (sharp_to_combined o0) |} in
  let o_end :=
    let o0' := sharp_to_combined (Sym.push_abs (a_in ++ a_out) o0) in
    {| frames := {| locv := bot_of localty; inv := bot_of inty; retv := vout |} :: frames o0';
       anons := anons o0'; abs := abs o0' |} in
  exists o_f,
    framable o_f init_local /\ framable o_f final_local /\
    le_sharp o_begin (join o_f init_local) /\ le_sharp (join o_f final_local) o_end /\
    forall l, state_contains_loc l o_f ->
      state_contains_loc l (sharp_to_combined o0) \/ val_contains_loc l v \/ Sym.abs_contains_loc l a_ext.
Proof.
  cbv zeta; intros Hop Hwf Hty Hie Hpo Hpor Hpi Hfe_in Hfe_fin Hfr_o0 Hfr_v.
  destruct (op_evals_arg _ _ _ _ (op_evals_to _ _ _ _ Hop)) as [Hnl Hcl].
  pose proof (call_entry_state_wf _ _ _ _ localty retty (op_evals_to _ _ _ _ Hop) Hwf) as Hbwf.
  apply (call_reborrows_loans o0 v inty localty retty a_ext a_ext_in a_out a_in v' vout Hbwf Hnl Hcl Hty Hie Hpo Hpor Hpi
           Hfe_in Hfe_fin).
  - intros l Hl; rewrite <- pack_nil_labels in Hl; split; [exact (Hfr_o0 l Hl) | exact (Hfr_v l Hl)].
  - intros l u Hin.
    destruct (proj_input_shr_entry _ _ _ _ Hpi Hin) as (_ & dp & t' & bc & q & Hd & He).
    assert (Hloan : state_contains_shr_loan l
      {| frames := {| locv := bot_of localty; inv := v; retv := bot_of retty |} :: frames (sharp_to_combined o0);
         anons := anons (sharp_to_combined o0); abs := abs (sharp_to_combined o0) |}).
    { destruct (wf_shr_entries_loaned _ Hbwf v dp t' bc l ltac:(right; left; reflexivity) Hd ltac:(econstructor; exact He))
        as [H | [Hn _]]; [exact H | exfalso; apply Hn; right; left; reflexivity]. }
    inversion Hloan as [? ? [va dp'] sv [b [Hg Hd']] Hl]; subst; inversion Hl as [? vl]; subst.
    exists vl; destruct va as [[| n] x | n | r i]; simpl in Hg; [| exists (Inframes n x, dp') | exists (Anon n, dp') | exists (InAbs r i, dp')];
      try (exists b; split; assumption).
    injection Hg as <-; exfalso; destruct x; simpl in Hd'.
    + destruct (bot_of_sub _ _ _ Hd') as [t'' E]; destruct t''; discriminate E.
    + apply (proj2 Hnl); exists dp', l, vl; exact Hd'.
    + destruct (bot_of_sub _ _ _ Hd') as [t'' E]; destruct t''; discriminate E.
Qed.

(** A callee result that refines its exit state, joined with the caller's
    part, refines the caller's state after the call. *)
Lemma framing_preserves_destruction (global a final_local o_end F : state) (P : loc -> Prop) labels :
  labels_ok F global P labels ->
  (forall l, state_contains_loc l a -> state_contains_loc l F) ->
  (forall l, state_contains_loc l global -> state_contains_loc l a -> P l) ->
  framable global final_local ->
  le_sharp (join global final_local) o_end ->
  le_sharp a final_local ->
  framable global (relabel labels a) ->
  own (state_eps a) ->
  le_sharp (join global (relabel labels a)) o_end.
Proof.
  intros Hok Ha_F Hglob Hfin Hend Hle Hfra Hw.
  assert (Hid : relabel labels a = a).
  { apply relabel_absent; eapply Forall_impl; [| exact Hok].
    intros [l l'] (Hg & HF & HP & _); simpl in *; split.
    - intro Hl; exact (HP (Hglob l Hg Hl)).
    - intro Hl'; exact (HF (Ha_F l' Hl')). }
  rewrite Hid in *.
  eapply rt_trans; [| exact Hend].
  exact (framing_preserves_refinement _ _ _ Hfra Hfin Hle Hw).
Qed.

Definition extern_elem (e : val) : Prop :=
  exists u b, e = VBorrow u (SingleBorrow VPEpsilon b) /\
    ((exists l w, b = BMut l (VIgnored w)) \/ exists l w, b = BShared l w).

Lemma init_extern_entry_shape k u b : Sym.init_extern_entry k u b -> extern_elem (VBorrow u (SingleBorrow VPEpsilon b)).
Proof. destruct 1; do 2 eexists; split; [reflexivity | eauto | reflexivity | eauto]. Qed.

Lemma init_extern_elems t a : Sym.init_extern t a -> forall e, In e a -> extern_elem e.
Proof.
  induction 1 as [t _ | t0 t1 a0 a1 _ _ IH0 _ IH1 _ | t V a Hc]; intros e He.
  - destruct He.
  - apply in_app_or in He as [He | He]; auto.
  - destruct Hc as [t q k u b _ Hb | t0 t1 k0 k1 b0 b1 Hb0 Hb1 _];
      [destruct He as [<- | []] | destruct He as [<- | [<- | []]]]; eapply init_extern_entry_shape; eassumption.
Qed.

Lemma extern_elem_sub e dp sv : extern_elem e -> dp_applies dp e sv -> sv = e \/ exists u, sv = VIgnored u.
Proof.
  intros (u & b & -> & [(l & w & ->) | (l & w & ->)]) Hd; inversion Hd as [| | | | | | t' bc q l' v0 sv' dp' He Hd']; subst;
    auto; inversion He; subst; inversion Hd'; subst; right; eexists; reflexivity.
Qed.

Lemma extern_elem_label e l : extern_elem e -> val_contains_loc l e -> is_borrow_loan l e.
Proof.
  intros He Hc; inversion Hc as [? dp ? sv Hd Hb]; subst.
  destruct (extern_elem_sub _ _ _ He Hd) as [-> | [u ->]]; [exact Hb |].
  inversion Hb as [? ? Hm | ? ? Hs | |]; subst; [inversion Hm | inversion Hs].
Qed.

Lemma init_orphan_borrows t localty retty a_ext vb a_init :
  Sym.init_extern t a_ext -> Sym.inst_arg t a_ext vb a_init ->
  orphan_borrows (fun l => Sym.abs_contains_loc l a_ext) (check_entry_plus localty t retty vb a_init).
Proof.
  intros Hext (a_out & _ & Hfr & ->) l Hl.
  pose proof Hl as [e [He Hc]].
  pose proof (init_extern_elems _ _ Hext e He) as Hs.
  assert (Hno : forall sv, (exists fp, fp_applies fp (check_entry_plus localty t retty vb (a_ext ++ a_out)) sv) ->
                  is_borrow_loan l sv -> (exists x, sv = VMutLoan l x) \/ (exists x, sv = VShrLoan l x) -> False).
  { intros sv [fp [w [Hg Hd]]] Hb Hsv.
    pose proof (state_get_va_in _ _ _ Hg) as Hw.
    assert (Hcw : val_contains_loc l w) by exact (VCL _ _ _ _ Hd Hb).
    unfold state_vals in Hw; simpl in Hw.
    destruct Hw as [<- | [<- | [<- | Hw]]].
    - exact (bot_of_no_locs _ _ Hcw).
    - exact (Hfr l Hl (or_introl Hcw)).
    - exact (bot_of_no_locs _ _ Hcw).
    - rewrite app_nil_r in Hw; apply in_app_or in Hw as [Hw | Hw].
      + destruct (extern_elem_sub _ _ _ (init_extern_elems _ _ Hext w Hw) Hd) as [-> | [u ->]];
          destruct Hsv as [[x Ex] | [x Ex]]; try discriminate;
          destruct (init_extern_elems _ _ Hext w Hw) as (u' & b & Ew & _); subst; discriminate.
      + exact (Hfr l Hl (or_intror (ex_intro _ w (conj Hw Hcw)))). }
  apply In_nth_error in He as [i Hi].
  assert (Hfp : fp_applies (InAbs 0 i, []) (check_entry_plus localty t retty vb (a_ext ++ a_out)) e).
  { exists e; split; [| constructor]; unfold state_get_va, get_abs; simpl.
    rewrite nth_error_app1; [exact Hi | apply nth_error_Some; rewrite Hi; discriminate]. }
  split; [| split].
  - pose proof (extern_elem_label _ _ Hs Hc) as Hb.
    destruct Hs as (u & b & -> & [(l' & w & ->) | (l' & w & ->)]).
    + left; econstructor; [exact Hfp |].
      inversion Hb as [? ? Hm | ? ? Hsh | |]; subst; [exact Hm | inversion Hsh as [? ? ? ? ? Hv]; inversion Hv].
    + right; econstructor; [exact Hfp |].
      inversion Hb as [? ? Hm | ? ? Hsh | |]; subst; [inversion Hm as [? ? ? ? ? Hv]; inversion Hv | exact Hsh].
  - inversion 1 as [? ? fp x Hf]; subst.
    exact (Hno _ (ex_intro _ fp Hf) (IsMutLoan _ _) (or_introl (ex_intro _ x eq_refl))).
  - inversion 1 as [? ? fp x Hf Hsl]; subst; inversion Hsl; subst.
    exact (Hno _ (ex_intro _ fp Hf) (IsShrLoan _ _) (or_intror (ex_intro _ _ eq_refl))).
Qed.

Lemma proj_output_functional t v a a' : Sym.proj_output t v a -> Sym.proj_output t v a' -> a = a'.
Proof.
  intro H; revert a'; induction H as [t Hc | t0 t1 v0 v1 a0 a1 Hc H0 IH0 H1 IH1 Hd | t V bc a Hpc];
    intros a' H'; inversion H'; subst; try congruence.
  - rewrite (IH0 _ ltac:(eassumption)), (IH1 _ ltac:(eassumption)); reflexivity.
  - match goal with Hp : Sym.proj_output_content _ _ _ _ |- _ =>
      destruct Hpc as [? ? ? ? ? ? Hq He | ? ? ? ? ? ? ? ? He0 He1 ?];
      inversion Hp as [? ? ? ? ? ? Hq' He' | ? ? ? ? ? ? ? ? He0' He1' ?]; subst end;
      [rewrite Hq in Hq'; injection Hq' as <-; destruct He; inversion He'; reflexivity
      | destruct He0; inversion He0'; destruct He1; inversion He1'; reflexivity].
Qed.

Lemma op_evals_locs o op v o' :
  Sym.op_evals o op v o' ->
  (forall l, state_contains_loc l (sharp_to_combined o') -> state_contains_loc l (sharp_to_combined o)) /\
  (forall l, val_contains_loc l v -> state_contains_loc l (sharp_to_combined o)).
Proof. intro H; exact (op_evals_locs_plus _ _ _ _ (op_evals_to _ _ _ _ H)). Qed.

Lemma pack_contains_res l a_ext vb a_init vout a_fin R tag o :
  In (Finished tag o) R -> state_contains_loc l o -> state_contains_loc l (pack a_ext vb a_init vout a_fin R).
Proof.
  intros Hin Hl; destruct (vals_contains_loc _ _ Hl) as [w [Hw Hc]].
  apply (contains_loc_vals _ _ w); [| exact Hc].
  unfold state_vals; simpl; right; right; right; apply in_or_app; left.
  apply in_flat_map; exists (Finished tag o); split; [exact Hin | exact Hw].
Qed.

Lemma pack_nil_incl l a_ext vb a_init vout a_fin R :
  state_contains_loc l (pack a_ext vb a_init vout a_fin []) -> state_contains_loc l (pack a_ext vb a_init vout a_fin R).
Proof.
  intro Hl; destruct (vals_contains_loc _ _ Hl) as [w [Hw Hc]].
  apply (contains_loc_vals _ _ w); [| exact Hc].
  unfold state_vals in Hw |- *; simpl in Hw |- *.
  destruct Hw as [? | [? | [? | Hw]]]; auto; right; right; right; apply in_or_app; right; exact Hw.
Qed.

(** ** The call case *)

Lemma exit_fn_lifted_pointwise p o_dst body_res :
  (forall r, In r body_res ->
     r = NoFuel \/ (exists o1, r = Finished RPanic o1) \/
     exists o1 o2, r = Finished RRet o1 /\
       exit_fn p (Finished RRet o1) (Finished RUnit o2) /\ le_sharp o2 (sharp_to_combined o_dst)) ->
  exists R', exit_fn_lifted p body_res R' /\ res_plus_refines_res_sharp R' [(RUnit, o_dst)].
Proof.
  induction body_res as [| r R IH]; intro H.
  { exists []; split; [constructor | intros x []]. }
  destruct (IH (fun x Hx => H x (or_intror Hx))) as [sp [Hex Href]].
  destruct (H r (or_introl eq_refl)) as [-> | [[o1 ->] | (o1 & o2 & -> & Hex1 & Hle)]].
  - exists (NoFuel :: sp); split; [constructor; [constructor | exact Hex] |].
    intros x [<- | Hx]; [left; reflexivity | exact (Href x Hx)].
  - exists (Finished RPanic o1 :: sp); split; [constructor; [constructor | exact Hex] |].
    intros x [<- | Hx]; [right; left; eexists; reflexivity | exact (Href x Hx)].
  - exists (Finished RUnit o2 :: sp); split; [constructor; [exact Hex1 | exact Hex] |].
    intros x [<- | Hx]; [| exact (Href x Hx)].
    right; right; exists RUnit, o2, o_dst; repeat split; [left; reflexivity | exact Hle | left; reflexivity].
Qed.

(** A call from [sharp_to_combined o_src] runs the callee's body, which
    the callee's check covers at one less fuel ([IHn]). *)
Lemma call_evals_sym_then_evals_plus pr n :
  (forall f fdecl, In (f, fdecl) pr -> Sym.borrow_checks pr fdecl) ->
  (forall o osharp s ssharp,
     le_sharp o (sharp_to_combined osharp) -> state_wf o -> Sym.stmt_evals pr osharp s ssharp ->
     exists R, stmt_evals pr o s n R /\ res_plus_refines_res_sharp R ssharp) ->
  forall o_src p f op o_dst,
    state_wf (sharp_to_combined o_src) ->
    Sym.call_evals pr o_src p f op o_dst ->
    exists R, stmt_evals pr (sharp_to_combined o_src) (SCall p f op) (n + 1) R /\
      res_plus_refines_res_sharp R [(RUnit, o_dst)].
Proof.
  intros Hchecks IHn o_src p f op o_dst src_wf
    (inty & localty & retty & body' & Hin & opv & o' & Hop & Hvty & a_sigs & vout & Hinst & Hassign).
  set (fdecl := {| name := f; arg := inty; local := localty; ret := retty; body := body' |}) in *.
  pose proof (Hchecks f fdecl Hin) as Hbc.
  destruct (op_evals_locs _ _ _ _ Hop) as [o'_in_src opv_in_src].
  pose proof (SymSem.inst_sig_vout_constraints _ _ _ _ _ Hinst) as vout_ok.
  inversion Hinst as [? ? ? a_in ? a_out Hpi Hpo Hfr_inst]; subst.
  destruct (borrow_checks_plus_aligned pr fdecl n IHn Hbc vout a_out (sharp_to_combined o_src) Hpo)
    as (a_ext & vb & a_init & a_fin & splus & bcp & fresh_pack).
  { intros l Hl Hc; apply (Hfr_inst l Hl), state_contains_loc_of; exact Hc. }
  destruct bcp as (Hext & Hinit & Hfin & Hbody & Hok).
  pose proof (init_orphan_borrows _ localty retty _ _ _ Hext Hinit) as Horph.
  destruct Hinit as (a_ext_in & Hpo_in & Hfr_in & ->).
  destruct Hfin as (a_out' & Hpo_ret & Hfr_fin & ->).
  assert (a_out' = a_out) as -> by exact (proj_output_functional _ _ _ _ Hpo_ret Hpo).
  assert (fresh_o' : forall l, state_contains_loc l (pack a_ext vb (a_ext ++ a_ext_in) vout (a_ext ++ a_out) []) ->
                       ~ state_contains_loc l (sharp_to_combined o'))
    by (intros l Hl Hc; exact (fresh_pack l (pack_nil_incl _ _ _ _ _ _ _ Hl) (o'_in_src l Hc))).
  assert (fresh_v : forall l, state_contains_loc l (pack a_ext vb (a_ext ++ a_ext_in) vout (a_ext ++ a_out) []) ->
                      ~ val_contains_loc l opv)
    by (intros l Hl Hc; exact (fresh_pack l (pack_nil_incl _ _ _ _ _ _ _ Hl) (opv_in_src l Hc))).
  destruct (call_reborrows o_src op opv o' inty localty retty a_ext a_ext_in a_out a_in vb vout
              Hop src_wf Hvty Hext Hpo_in Hpo Hpi Hfr_in Hfr_fin fresh_o' fresh_v)
    as (o_f & init_framable & final_framable & begin_le & le_end & Hgl).
  apply op_evals_to in Hop.
  pose proof (call_entry_state_wf _ _ _ _ localty retty Hop src_wf) as begin_wf.
  destruct (framing_preserves_eval o_f _ (pack a_ext vb (a_ext ++ a_ext_in) vout (a_ext ++ a_out) splus)
              (fun l => Sym.abs_contains_loc l a_ext) pr body' n splus init_framable Horph Hbody)
    as (Rg & Hrel & Hfr_g & Hev_g).
  assert (Hptw : forall r, In r (join_results o_f Rg) ->
     r = NoFuel \/ (exists o1, r = Finished RPanic o1) \/
     exists o1 o2, r = Finished RRet o1 /\
       exit_fn p (Finished RRet o1) (Finished RUnit o2) /\ le_sharp o2 (sharp_to_combined o_dst)).
  { intros rg Hrg; unfold join_results in Hrg; apply in_map_iff in Hrg as [r0 [<- Hr0]].
    destruct (Hrel r0 Hr0) as [r [Hr Hrr]].
    destruct Hrr as [| tag a labels Hlab Horph_a]; [left; reflexivity |].
    rewrite Forall_forall in Hok.
    destruct (Hok _ Hr) as [E | (tg & a' & E & Hd)]; [discriminate |].
    injection E as <- <-.
    destruct Hd as [-> | [-> Ha_le]]; [right; left; eexists; reflexivity |].
    right; right; exists (join o_f (relabel labels a)).
    pose proof (stmt_evals_state_wf _ _ _ _ _ Hbody (check_state_state_wf localty inty retty a_ext a_ext_in vb Hext Hpo_in Hfr_in) _ _ Hr)
      as Ha_wf.
    assert (Hfra : framable o_f (relabel labels a)).
    { unfold results_framable in Hfr_g; rewrite Forall_forall in Hfr_g; exact (Hfr_g _ Hr0). }
    assert (le_all : le_sharp (join o_f (relabel labels a))
                       {| frames := {| locv := bot_of localty; inv := bot_of inty; retv := vout |}
                                      :: frames (sharp_to_combined (Sym.push_abs (a_in ++ a_out) o'));
                          anons := anons (sharp_to_combined (Sym.push_abs (a_in ++ a_out) o'));
                          abs := abs (sharp_to_combined (Sym.push_abs (a_in ++ a_out) o')) |}).
    { eapply framing_preserves_destruction; [exact Hlab | | | exact final_framable | exact le_end | exact Ha_le
                                            | exact Hfra | exact (own_of_wf _ Ha_wf)].
      - intros l Hl; eapply pack_contains_res; [exact Hr | exact Hl].
      - intros l Hg Hl; destruct (Hgl l Hg) as [Ho' | [Hv | Hx]]; [| | exact Hx]; exfalso.
        + exact (fresh_pack l (pack_contains_res _ _ _ _ _ _ _ _ _ Hr Hl) (o'_in_src l Ho')).
        + exact (fresh_pack l (pack_contains_res _ _ _ _ _ _ _ _ _ Hr Hl) (opv_in_src l Hv)). }
    destruct (exit_check_refinement p localty inty vout _ _ _ vout_ok le_all (assign_val_evals_to _ _ _ _ Hassign))
      as [ol' [Hex Hle']].
    exists ol'; split; [reflexivity | split; assumption]. }
  destruct (exit_fn_lifted_pointwise p o_dst _ Hptw) as [R' [Hexits Href]].
  destruct (eval_preserves_leq pr _ _ _ body' n begin_le begin_wf Hev_g) as [Rl [Hev_l Hrefl]].
  destruct (leq_preserves_exit_lifted p _ Rl R' Hexits Hrefl) as [Rl' [Hexits_l Hrefl']].
  exists Rl'; split; [| exact (res_plus_refines_via_bridge _ _ _ Hrefl' Href)].
  eapply ECall with (fndec := fdecl); [exact Hin | exact Hop | exact Hvty | exact Hev_l | exact Hexits_l].
Qed.

(** * The theorem *)

Theorem borrow_check_soundness_plus (p : program) (o : state) (n : nat) (osharp : SymState.state)
  (s : stmt) (ssharp : list (res * SymState.state)) :
  le_sharp o (sharp_to_combined osharp) ->
  state_wf o ->
  (forall f fdecl, In (f, fdecl) p -> Sym.borrow_checks p fdecl) ->
  Sym.stmt_evals p osharp s ssharp ->
  exists ssharp_plus, stmt_evals p o s n ssharp_plus /\ res_plus_refines_res_sharp ssharp_plus ssharp.
Proof.
  intros Hle Hw Hc Hev; revert o osharp s ssharp Hle Hw Hev.
  induction n as [| n IHn]; intros o osharp s ssharp Hle Hw Hev.
  { exists [NoFuel]; split; [apply EStepZero | intros r [<- | []]; left; reflexivity]. }
  assert (Himg : forall osharp s ssharp, Sym.stmt_evals p osharp s ssharp ->
            state_wf (sharp_to_combined osharp) ->
            exists R, stmt_evals p (sharp_to_combined osharp) s (n + 1) R /\ res_plus_refines_res_sharp R ssharp).
  { clear o osharp s ssharp Hle Hw Hev; intros osharp s ssharp Hev.
    refine (SymSem.stmt_evals_easy_induction p
              (fun osharp s ssharp => state_wf (sharp_to_combined osharp) ->
                 exists R, stmt_evals p (sharp_to_combined osharp) s (n + 1) R /\ res_plus_refines_res_sharp R ssharp)
              _ _ _ _ _ _ _ _ _ _ osharp s ssharp Hev).
    (* SRet *)
    - intros o _; exists [Finished RRet (sharp_to_combined o)]; split; [apply EReturn | apply res_plus_refines_single; right; reflexivity].
    (* SPanic *)
    - intros o _; exists [Finished RPanic (sharp_to_combined o)]; split; [apply EPanic |].
      intros r [<- | []]; right; left; eexists; reflexivity.
    (* ESeq *)
    - intros o s0 s1 s0_res s_sharp_is _ IH0 _ IHs Hw.
      destruct (IH0 Hw) as [R0 [HR0 Href0]].
      destruct (lifted_of_pointwise p s1 (n + 1) (fun R => res_plus_refines_res_sharp R (concat s_sharp_is))
                  (unit_states R0)) as [Rs [Hlift HRs]].
      { intros u Hu; apply In_unit_states in Hu.
        destruct (Href0 _ Hu) as [E | [[o1 E] | (r & o1 & o1sharp & E & _ & Hle1 & Hin)]]; try discriminate.
        injection E as <- <-.
        destruct (Forall2_forall _ _ _ IHs _ (proj2 (sym_In_unit_states _ _) Hin)) as [si [Hsi IHi]].
        pose proof (stmt_evals_state_wf _ _ _ _ _ HR0 Hw RUnit u Hu) as Hwu.
        destruct (IHi (le_sharp_state_wf _ _ Hle1 Hwu)) as [Ri [HRi Hrefi]].
        destruct (eval_preserves_leq _ _ _ _ _ _ Hle1 Hwu HRi) as [Rl [HRl Hrl]].
        exists Rl; split; [exact HRl |].
        apply (res_plus_refines_incl _ _ _ (res_plus_refines_via_bridge _ _ _ Hrl Hrefi)).
        intros x Hx; apply in_concat; eauto. }
      exists (concat Rs ++ non_unit R0); split; [apply ESeq; assumption |].
      apply res_plus_refines_app.
      + apply (res_plus_refines_incl _ (concat s_sharp_is)); [exact (res_plus_refines_concat _ _ HRs) |].
        intros x Hx; apply in_or_app; left; exact Hx.
      + intros r Hr; apply In_non_unit in Hr as [Hr Hne].
        destruct (Href0 r Hr) as [? | [? | (rt & o1 & o1sharp & -> & Hrt & Hle1 & Hin)]]; [left | right; left |]; auto.
        destruct Hrt as [-> | ->]; [exfalso; exact (Hne o1 eq_refl) |].
        right; right; exists RRet, o1, o1sharp; repeat split; [right; reflexivity | exact Hle1 |].
        apply in_or_app; right; apply sym_In_non_unit; [discriminate | exact Hin].
    (* EAssign *)
    - intros o p0 rv o' Ha _; exists [Finished RUnit (sharp_to_combined o')].
      split; [apply EAssign; exact (assign_sym_then_plus _ _ _ _ Ha) | apply res_plus_refines_single; left; reflexivity].
    (* EMatchSymbolic *)
    - intros o o0 o1 p0 pi pi' v pr0 l stm0 stm1 t0 t1 R0 R1 Hr Hv Hu0 Hu1 _ IH0 _ IH1 Hw.
      destruct (match_sym_then_plus _ _ _ _ _ _ _ _ _ _ Hr Hv Hu0 Hu1) as (pip & pip' & Hr' & Hv' & Hu0' & Hu1').
      destruct (IH0 (match_write_state_wf _ _ _ _ _ _ _ _ _ _ Hr' Hv' (or_introl eq_refl) Hu0' Hw)) as [P0 [HP0 Href0]].
      destruct (IH1 (match_write_state_wf _ _ _ _ _ _ _ _ _ _ Hr' Hv' (or_intror eq_refl) Hu1' Hw)) as [P1 [HP1 Href1]].
      exists (P0 ++ P1); split; [eapply EMatchSymbolic; eassumption |].
      apply res_plus_refines_app.
      + apply (res_plus_refines_incl _ _ _ Href0); intros x Hx; apply in_or_app; left; exact Hx.
      + apply (res_plus_refines_incl _ _ _ Href1); intros x Hx; apply in_or_app; right; exact Hx.
    (* EMatchLeft *)
    - intros o p0 l v v' t s1 s2 res Hr Hv _ IH Hw.
      destruct (IH Hw) as [R [HR Href]]; exists R; split; [| exact Href].
      eapply EMatchLeft; [exact (read_to _ _ _ _ Hr) | exact Hv | exact HR].
    (* EMatchRight *)
    - intros o p0 l v v' t s1 s2 res Hr Hv _ IH Hw.
      destruct (IH Hw) as [R [HR Href]]; exists R; split; [| exact Href].
      eapply EMatchRight; [exact (read_to _ _ _ _ Hr) | exact Hv | exact HR].
    (* EReorg *)
    - intros o0 o1 s0 res He _ IH Hw.
      pose proof (reorg_sym_then_plus _ _ He) as He'.
      destruct (IH (env_reorg_state_wf _ _ He' Hw)) as [R [HR Href]].
      exists R; split; [eapply EReorg; eassumption | exact Href].
    (* ECall *)
    - intros o p0 f op o' Hcall Hw.
      exact (call_evals_sym_then_evals_plus p n Hc IHn o p0 f op o' Hw Hcall).
    (* ENil *)
    - intros o _; exists [Finished RUnit (sharp_to_combined o)]; split; [apply ENil | apply res_plus_refines_single; left; reflexivity]. }
  destruct (Himg _ _ _ Hev (le_sharp_state_wf _ _ Hle Hw)) as [R [HR Href]].
  destruct (eval_preserves_leq _ _ _ _ _ _ Hle Hw HR) as [Rl [HRl Hrl]].
  exists Rl; split; [replace (S n) with (n + 1) by lia; exact HRl | exact (res_plus_refines_via_bridge _ _ _ Hrl Href)].
Qed.
