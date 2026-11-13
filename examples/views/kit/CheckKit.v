(*! Lemmas for checking concrete views programs by hand: label freshness by
    computation, and sequencing. *)

Require Import Mechanization.semantics.views.symbolic.SymbolicSemantics.
Require Import Mechanization.proofs.views.spec.SymbolicStateContents.
Require Import Mechanization.proofs.views.symbolic.SymbolicSemantics.
From Stdlib Require Import List Permutation Relations.Relation_Operators.
From Stdlib Require String.
Import ListNotations.

(** * Labels *)

Fixpoint val_locs (v : val) : list loc :=
  match v with
  | VPair a b => val_locs a ++ val_locs b
  | VLeft a _ | VRight _ a => val_locs a
  | VMutLoan l _ => [l]
  | VShrLoan l a => l :: val_locs a
  | VBorrow _ bc =>
      let entry_locs (b : borrow_entry) :=
        match b with
        | BMut l w => l :: val_locs w
        | BShared l _ => [l]
        | BDead _ => []
        end in
      match bc with
      | SingleBorrow _ b => entry_locs b
      | DoubleBorrow b0 b1 => entry_locs b0 ++ entry_locs b1
      end
  | VUnit | VBot _ | VSymbolic _ | VIgnored _ => []
  end.

Definition state_locs (o : state) : list loc := flat_map val_locs (state_vals o).

Lemma entry_locs_in (q : viewpoint) (bc : borrow_content) (b : borrow_entry) (t : ty) (l : loc) (w : val) :
  vp_applies q bc b ->
  (b = BMut l w \/ exists u, b = BShared l u) -> In l (val_locs (VBorrow t bc)).
Proof.
  intros He Hb; destruct He as [q b | b0 b1 | b0 b1]; simpl;
    destruct Hb as [-> | [u ->]]; simpl; rewrite ?in_app_iff; simpl; intuition.
Qed.

Lemma val_locs_sub (dp : direct_path) (v w : val) (l : loc) :
  dp_applies dp v w -> In l (val_locs w) -> In l (val_locs v).
Proof.
  induction 1 as [u | u0 u1 u d H IH | u0 u1 u d H IH | u0 u t d H IH | u0 u t d H IH
                  | u0 u l0 d H IH | t bc q l0 u0 u d He H IH]; intro Hin; simpl;
    rewrite ?in_app_iff; try (simpl; intuition; fail).
  inversion He; subst; simpl; rewrite ?in_app_iff; simpl; intuition.
Qed.

Lemma is_borrow_loan_locs (l : loc) (v : val) : is_borrow_loan l v -> In l (val_locs v).
Proof.
  intro H; destruct H as [l v [? t bc q u He] | l v [? t bc q u He] | l t | l u].
  - exact (entry_locs_in _ _ _ _ _ _ He (or_introl eq_refl)).
  - exact (entry_locs_in _ _ _ _ _ VUnit He (or_intror (ex_intro _ _ eq_refl))).
  - left; reflexivity.
  - left; reflexivity.
Qed.

Lemma state_get_va_vals (va : val_addr) (o : state) (b : val) :
  state_get_va va o = Some b -> In b (state_vals o).
Proof.
  unfold state_vals; destruct va as [x | n | r i]; simpl; intro H; rewrite ?in_app_iff.
  - injection H as <-; destruct x; simpl; auto.
  - do 3 right; left; exact (nth_error_In _ _ H).
  - unfold get_abs in H; destruct (nth_error (abs o) r) as [a|] eqn:Ha; [| discriminate].
    do 4 right; apply in_concat; exists a; split; [exact (nth_error_In _ _ Ha) | exact (nth_error_In _ _ H)].
Qed.

Lemma state_contains_loc_locs (l : loc) (o : state) : state_contains_loc l o -> In l (state_locs o).
Proof.
  intros [? [va dp] v ? [b [Hb Hd]] Hl]; unfold state_locs; apply in_flat_map.
  exists b; split; [exact (state_get_va_vals _ _ _ Hb) | exact (val_locs_sub _ _ _ _ Hd (is_borrow_loan_locs _ _ Hl))].
Qed.

Fixpoint val_shr_bors (v : val) : list loc :=
  match v with
  | VPair a b => val_shr_bors a ++ val_shr_bors b
  | VLeft a _ | VRight _ a | VShrLoan _ a => val_shr_bors a
  | VBorrow _ bc =>
      let entry_bors (b : borrow_entry) :=
        match b with
        | BMut _ w => val_shr_bors w
        | BShared l _ => [l]
        | BDead _ => []
        end in
      match bc with
      | SingleBorrow _ b => entry_bors b
      | DoubleBorrow b0 b1 => entry_bors b0 ++ entry_bors b1
      end
  | _ => []
  end.

Definition state_shr_bors (o : state) : list loc := flat_map val_shr_bors (state_vals o).

Lemma val_shr_bors_sub (dp : direct_path) (v w : val) (l : loc) :
  dp_applies dp v w -> In l (val_shr_bors w) -> In l (val_shr_bors v).
Proof.
  induction 1 as [u | u0 u1 u d H IH | u0 u1 u d H IH | u0 u t d H IH | u0 u t d H IH
                  | u0 u l0 d H IH | t bc q l0 u0 u d He H IH]; intro Hin; simpl;
    rewrite ?in_app_iff; try (simpl; intuition; fail).
  inversion He; subst; simpl; rewrite ?in_app_iff; simpl; intuition.
Qed.

Lemma no_shr_bor_by (l : loc) (o : state) : ~ In l (state_shr_bors o) -> ~ state_contains_shr_bor l o.
Proof.
  intros Hn H; inversion H as [l' o' [va dp] v [b [Hb Hd]] Hl]; subst; apply Hn; unfold state_shr_bors; apply in_flat_map.
  exists b; split; [exact (state_get_va_vals _ _ _ Hb) |].
  apply (val_shr_bors_sub _ _ _ _ Hd).
  destruct Hl as [l t bc q u He]; inversion He; subst; simpl; rewrite ?in_app_iff; simpl; auto.
Qed.

Fixpoint shr_loan_path (l : loc) (v : val) : option direct_path :=
  match v with
  | VShrLoan l' w =>
      if Nat.eqb l l' then Some [] else option_map (cons PiUnloan) (shr_loan_path l w)
  | VPair a b =>
      match shr_loan_path l a with
      | Some d => Some (PiProj 0 :: d)
      | None => option_map (cons (PiProj 1)) (shr_loan_path l b)
      end
  | VLeft a _ => option_map (cons (PiProj 0)) (shr_loan_path l a)
  | VRight _ a => option_map (cons (PiProj 1)) (shr_loan_path l a)
  | _ => None
  end.

(** Where the shared loan [l] sits, searched in the frame slots, the
    anonymous values and the abstractions; the tactics check the answer
    with [fp_applies]. *)
Definition find_shr_loan (l : loc) (o : state) : option full_path :=
  let fix go (cands : list (val_addr * val)) :=
    match cands with
    | [] => None
    | (va, v) :: tl =>
        match shr_loan_path l v with
        | Some d => Some (va, d)
        | None => go tl
        end
    end in
  go ([(Var InVar, inv (vars o)); (Var LocVar, locv (vars o)); (Var RetVar, retv (vars o))]
        ++ combine (map Anon (seq 0 (length (anons o)))) (anons o)
        ++ concat (map (fun ra => combine (map (InAbs (fst ra)) (seq 0 (length (snd ra)))) (snd ra))
                       (combine (seq 0 (length (abs o))) (abs o)))).

(** [l] is fresh for [o] when it is not in the computed list. *)
Lemma fresh_by_locs (l : loc) (o : state) : ~ In l (state_locs o) -> ~ state_contains_loc l o.
Proof. intros Hn C; exact (Hn (state_contains_loc_locs _ _ C)). Qed.

(** * Statements *)

Lemma seq_unit (pr : program) (o o1 : state) (s0 s1 : stmt) (r : list (res * state)) :
  stmt_evals pr o s0 [(RUnit, o1)] -> stmt_evals pr o1 s1 r -> stmt_evals pr o (SSeq s0 s1) r.
Proof.
  intros H0 H1.
  pose proof (ESeq pr o s0 s1 [(RUnit, o1)] [r] H0 (ELiftedCons _ _ _ _ _ _ (ELiftedNil _ _) H1)) as H.
  simpl in H; rewrite !app_nil_r in H; exact H.
Qed.

(** * Values: side conditions by computation *)

(** Every value [dp_applies] reaches from [v]. *)
Fixpoint subvals (v : val) : list val :=
  v :: match v with
       | VPair a b => subvals a ++ subvals b
       | VLeft a _ | VRight _ a | VShrLoan _ a => subvals a
       | VBorrow _ bc =>
           let entry_subvals (b : borrow_entry) :=
             match b with BMut _ w => subvals w | _ => [] end in
           match bc with
           | SingleBorrow _ b => entry_subvals b
           | DoubleBorrow b0 b1 => entry_subvals b0 ++ entry_subvals b1
           end
       | _ => []
       end.

Lemma subvals_self (v : val) : In v (subvals v).
Proof. destruct v; left; reflexivity. Qed.

Lemma dp_applies_subvals (dp : direct_path) (v u : val) : dp_applies dp v u -> In u (subvals v).
Proof.
  induction 1 as [u | u0 u1 u d H IH | u0 u1 u d H IH | u0 u t d H IH | u0 u t d H IH
                  | u0 u l0 d H IH | t bc q l0 u0 u d He H IH];
    [apply subvals_self | ..]; simpl; right; rewrite ?in_app_iff; auto.
  inversion He; subst; simpl; rewrite ?in_app_iff; auto.
Qed.

Definition dead_b (b : borrow_entry) : bool := match b with BDead _ => true | _ => false end.

Definition bottom_b (u : val) : bool :=
  match u with
  | VBot _ => true
  | VBorrow _ (SingleBorrow _ b) => dead_b b
  | VBorrow _ (DoubleBorrow b0 b1) => dead_b b0 || dead_b b1
  | _ => false
  end.

Definition loan_b (u : val) : bool := match u with VMutLoan _ _ | VShrLoan _ _ => true | _ => false end.
Definition mut_loan_b (u : val) : bool := match u with VMutLoan _ _ => true | _ => false end.
Definition ignored_b (u : val) : bool := match u with VIgnored _ => true | _ => false end.
Definition borrow_b (u : val) : bool := match u with VBorrow _ _ => true | _ => false end.

Lemma no_bottoms_by (v : val) : existsb bottom_b (subvals v) = false -> no_bottoms v.
Proof.
  intros H [[dp [t Hd]] | [dp [t [bc [Hd [q [k He]]]]]]].
  - assert (Hb : existsb bottom_b (subvals v) = true) by
      (apply existsb_exists; exists (VBot t); split; [exact (dp_applies_subvals _ _ _ Hd) | reflexivity]).
    congruence.
  - assert (Hb : existsb bottom_b (subvals v) = true).
    { apply existsb_exists; exists (VBorrow t bc); split; [exact (dp_applies_subvals _ _ _ Hd) |].
      inversion He; subst; simpl; rewrite ?Bool.orb_true_r; reflexivity. }
    congruence.
Qed.

Lemma no_mut_loans_by (v : val) : existsb mut_loan_b (subvals v) = false -> no_mut_loans v.
Proof.
  intros H [dp [l [t Hd]]].
  assert (Hb : existsb mut_loan_b (subvals v) = true) by
    (apply existsb_exists; exists (VMutLoan l t); split; [exact (dp_applies_subvals _ _ _ Hd) | reflexivity]).
  congruence.
Qed.

Lemma no_loans_by (v : val) : existsb loan_b (subvals v) = false -> no_loans v.
Proof.
  intro H; split; intros [dp [l [u Hd]]];
    [ assert (Hb : existsb loan_b (subvals v) = true) by
        (apply existsb_exists; exists (VMutLoan l u); split; [exact (dp_applies_subvals _ _ _ Hd) | reflexivity])
    | assert (Hb : existsb loan_b (subvals v) = true) by
        (apply existsb_exists; exists (VShrLoan l u); split; [exact (dp_applies_subvals _ _ _ Hd) | reflexivity]) ];
    congruence.
Qed.

Lemma no_ignored_by (v : val) : existsb ignored_b (subvals v) = false -> no_ignored v.
Proof.
  intros H [dp [t Hd]].
  assert (Hb : existsb ignored_b (subvals v) = true) by
    (apply existsb_exists; exists (VIgnored t); split; [exact (dp_applies_subvals _ _ _ Hd) | reflexivity]).
  congruence.
Qed.

Lemma no_borrows_by (v : val) : existsb borrow_b (subvals v) = false -> no_borrows v.
Proof.
  intro H; split; intros [dp [l [w [Hd He]]]]; inversion He; subst;
    assert (Hb : existsb borrow_b (subvals v) = true) by
      (apply existsb_exists; eexists; split; [exact (dp_applies_subvals _ _ _ Hd) | reflexivity]);
    congruence.
Qed.

Lemma no_locs_by (v : val) : val_locs v = [] -> val_has_no_locs v.
Proof.
  intros H l C; inversion C as [? dp ? sv Hd Hb]; subst.
  pose proof (val_locs_sub _ _ _ l Hd (is_borrow_loan_locs _ _ Hb)) as Hin; rewrite H in Hin; destruct Hin.
Qed.

(** * Reads and writes on a literal state *)

Lemma fp_applies_by (fp : full_path) (o : state) (b v : val) :
  state_get_va (fst fp) o = Some b -> dp_applies (snd fp) b v -> fp_applies fp o v.
Proof. intros Hb Hd; exists b; split; assumption. Qed.

Lemma state_updates_by (fp : full_path) (o o' : state) (w b b' : val) :
  state_get_va (fst fp) o = Some b -> val_updates (snd fp) b w b' -> sset (fst fp) b' o = o' ->
  state_updates fp o w o'.
Proof.
  intros Hb Hu <-; exists b, b'; split; [exact Hb | split; [exact Hu |]].
  apply sset_state_set_va; exists b; exact Hb.
Qed.

Lemma read_write_by (o : state) (p : place) (k : mode) (pi : full_path) (v w : val) (o' : state) :
  place_address o p k pi -> fp_applies pi o v -> state_updates pi o w o' -> read_write o p k v w o'.
Proof. intros Ha Hf Hu; exists pi; split; [split |]; assumption. Qed.

Lemma assign_val_by (o o_mid o' : state) (p : place) (v vp : val) :
  read_write o p MMut vp v o_mid -> has_outer_loan_b vp = false -> push_anon vp o_mid = o' ->
  assign_val_evals o p v o'.
Proof. intros Hrw Hn <-; constructor; [exact Hrw | unfold has_outer_loan; congruence]. Qed.

Lemma assign_by (pr : program) (o o_mid o' : state) (p : place) (r : rv) (v : val) :
  rv_evals o r v o_mid -> assign_val_evals o_mid p v o' -> stmt_evals pr o (SAssign p r) [(RUnit, o')].
Proof. intros Hr Ha; apply EAssign; econstructor; eassumption. Qed.

Lemma pa_deref_mut o pi t bc q l v p p' k pi' :
  vp_applies q bc (BMut l v) ->
  p' = projection_compose (vp_to_projection q) p ->
  k <> MMove ->
  place_address_aux o (push_backf (PiUnbor q) pi) v p k pi' ->
  place_address_aux o pi (VBorrow t bc) (PDeref p') k pi'.
Proof. intros; subst; econstructor; eassumption. Qed.

(** * Reorganisations *)

Lemma reorgs_by (pr : program) (o o' : state) (s : stmt) (r : list (res * state)) :
  clos_refl_trans _ env_reorg o o' -> stmt_evals pr o' s r -> stmt_evals pr o s r.
Proof.
  intros H; induction H as [o o' H | o | o o1 o2 _ IH1 _ IH2]; intro Hs.
  - eapply EReorg; eassumption.
  - exact Hs.
  - apply IH1, IH2, Hs.
Qed.

Lemma end_mut_entry_by (o o1 o2 : state) pi owner t bc q l v t' bc' :
  ~ fp_inside_borrowed_val pi -> ~ fp_inside_region_abs pi ->
  fp_applies pi o (VBorrow t bc) ->
  vp_applies q bc (BMut l v) ->
  no_loans v ->
  borrow_updates q bc (BDead TMut) bc' ->
  state_updates pi o (VBorrow t bc') o1 ->
  give_back owner (VMutLoan l t') o1 v o2 ->
  env_reorg o o2.
Proof.
  intros; apply (ReorgEndMutEntry o o1 o2 (fea_of pi q) owner l v t'); rewrite ?fea_path_of;
    try assumption.
  - eapply fea_applies_at; eassumption.
  - eapply state_updates_entry_at; eassumption.
Qed.

Lemma pa_deref_shr o pi pi' pi'' t bc q l u v p p' :
  vp_applies q bc (BShared l u) ->
  p' = projection_compose (vp_to_projection q) p ->
  fp_applies pi' o (VShrLoan l v) ->
  place_address_aux o pi' (VShrLoan l v) p MImm pi'' ->
  place_address_aux o pi (VBorrow t bc) (PDeref p') MImm pi''.
Proof. intros; subst; eapply PADerefSharedBor; eassumption. Qed.

Lemma shr_borrow_by o o' p pi v l t :
  read_at o p MImm pi v -> no_bottoms v -> no_mut_loans v ->
  shr_borrow_at pi v o l o' -> ty_of v = t ->
  borrow_at o p TShr (BShared l t) o'.
Proof. intros; subst; econstructor; eassumption. Qed.

Definition drop_anon (o : state) : state :=
  {| vars := vars o; abs := abs o; anons := tl (anons o) |}.

Lemma borrow_double_by o0 o1 o2 p k0 k1 b0 b1 :
  borrow_at o0 (projection_compose (fst p) (vp_to_projection VP0), snd p) k0 b0 o1 ->
  borrow_at (push_anon (entry_content b0) o1)
    (projection_compose (fst p) (vp_to_projection VP1), snd p) k1 b1 o2 ->
  push_anon (entry_content b0) (drop_anon o2) = o2 ->
  borrow_evals o0 p (DoubleView k0 k1) (DoubleBorrow b0 b1) (drop_anon o2).
Proof. intros H0 H1 E; eapply BorrowDouble; [exact H0 | rewrite E; exact H1]. Qed.

Lemma match_sym_by (pr : program) o o0 o1 o0' o1' p pi pi' v t0 t1 s0 s1 :
  read_at o p MImm pi v ->
  (v = VSymbolic (TSum t0 t1) /\ pi' = pi \/
   exists l, v = VShrLoan l (VSymbolic (TSum t0 t1)) /\ pi' = push_backf PiUnloan pi) ->
  state_updates pi' o (VLeft (sym_of t0) t1) o0 ->
  state_updates pi' o (VRight t0 (sym_of t1)) o1 ->
  stmt_evals pr o0 s0 [(RUnit, o0')] ->
  stmt_evals pr o1 s1 [(RUnit, o1')] ->
  stmt_evals pr o (SMatch p s0 s1) [(RUnit, o0'); (RUnit, o1')].
Proof.
  intros Hr Hv H0 H1 E0 E1.
  assert (Hv' : exists l, v = VSymbolic (TSum t0 t1) /\ pi' = pi \/
                          v = VShrLoan l (VSymbolic (TSum t0 t1)) /\ pi' = push_backf PiUnloan pi)
    by (destruct Hv as [Hv | [l Hv]]; [exists 0; left | exists l; right]; exact Hv).
  destruct Hv' as [l Hv'].
  exact (EMatchSymbolic o o0 o1 p pi pi' v pr l s0 s1 t0 t1 _ _ Hr Hv' H0 H1 E0 E1).
Qed.

Lemma seq_two (pr : program) (o o0 o1 : state) (s0 s1 : stmt) (r0 r1 : list (res * state)) :
  stmt_evals pr o s0 [(RUnit, o0); (RUnit, o1)] ->
  stmt_evals pr o0 s1 r0 -> stmt_evals pr o1 s1 r1 ->
  stmt_evals pr o (SSeq s0 s1) (r0 ++ r1).
Proof.
  intros H H0 H1.
  pose proof (ESeq pr o s0 s1 _ [r0; r1] H
                (ELiftedCons _ _ _ _ _ _ (ELiftedCons _ _ _ _ _ _ (ELiftedNil _ _) H1) H0)) as Hs.
  simpl in Hs; rewrite !app_nil_r in Hs; exact Hs.
Qed.

Lemma end_shr_entry_by (o o' : state) pi t bc q l u bc' :
  ~ fp_inside_borrowed_val pi -> ~ fp_inside_region_abs pi ->
  fp_applies pi o (VBorrow t bc) ->
  vp_applies q bc (BShared l u) ->
  state_contains_shr_loan l o ->
  borrow_updates q bc (BDead TShr) bc' ->
  state_updates pi o (VBorrow t bc') o' ->
  env_reorg o o'.
Proof.
  intros; apply (ReorgEndShrEntry o o' (fea_of pi q) l u); rewrite ?fea_path_of; try assumption.
  - eapply fea_applies_at; eassumption.
  - eapply state_updates_entry_at; eassumption.
Qed.

Lemma end_shr_loan_by (o o' : state) pi l v :
  fp_applies pi o (VShrLoan l v) ->
  ~ state_contains_shr_bor l o ->
  ~ fp_inside_region_abs pi ->
  state_updates pi o v o' ->
  env_reorg o o'.
Proof. intros; eapply ReorgEndShrLoan; [eassumption | apply GiveBackInPlace; eassumption]. Qed.

(** * Tactics for one step on a literal state *)

Ltac v_deref_shr q :=
  match goal with
  | |- place_address_aux ?o _ ?w _ MImm _ =>
      match eval compute in w with
      | VBorrow _ ?bc =>
          match bc with
          | context [BShared ?l _] =>
              match eval compute in (find_shr_loan l o) with
              | Some ?pi' =>
                  eapply (pa_deref_shr o _ pi' _ _ _ q); [constructor | reflexivity | v_fp_at |]
              end
          end
      end
  end
with v_fp_at := eapply fp_applies_by; [reflexivity | simpl; repeat econstructor].
Ltac v_deref :=
  first [ eapply (pa_deref_mut _ _ _ _ VPEpsilon); [constructor | reflexivity | discriminate |]
        | eapply (pa_deref_mut _ _ _ _ VP0); [constructor | reflexivity | discriminate |]
        | eapply (pa_deref_mut _ _ _ _ VP1); [constructor | reflexivity | discriminate |]
        | v_deref_shr VPEpsilon | v_deref_shr VP0 | v_deref_shr VP1 ].
Ltac v_path := eexists; split; [reflexivity | simpl; repeat (v_deref || econstructor || discriminate)].
Ltac v_fp := eapply fp_applies_by; [reflexivity | simpl; repeat econstructor].
Ltac v_upd := eapply state_updates_by; [reflexivity | simpl; repeat econstructor | reflexivity].
Ltac v_rw := eapply read_write_by; [v_path | v_fp | v_upd].
Ltac v_assign := eapply assign_val_by; [v_rw | reflexivity | reflexivity].
Ltac v_fresh := apply fresh_by_locs; let C := fresh "C" in intro C; simpl in C; intuition discriminate.
Ltac v_side :=
  first [ apply no_bottoms_by; reflexivity | apply no_loans_by; reflexivity
        | apply no_mut_loans_by; reflexivity | apply no_ignored_by; reflexivity
        | apply no_borrows_by; reflexivity | apply no_locs_by; reflexivity | v_fresh ].
Ltac v_operand :=
  first [ eapply EMove; [v_rw | v_side | v_side] | apply EUnit
        | apply ESumLeft; v_operand | apply ESumRight; v_operand
        | eapply EPair; [v_operand | v_operand] ].
(** [p ::= RvOp op]: evaluates [op], then writes it at [p]. *)
Ltac v_assign_op := eapply assign_by; [apply EOp; v_operand | v_assign].

Ltac v_not_unbor := let H := fresh "H" in intros [H | [? H]]; simpl in H; intuition discriminate.
Ltac v_not_abs := let H := fresh "H" in intros [? [? H]]; discriminate H.

(** Ends the mutable entry of the reference at [pi] whose loan is at [owner]. *)
Ltac v_end_mut pi owner :=
  apply rt_step; eapply (end_mut_entry_by _ _ _ pi owner);
  [v_not_unbor | v_not_abs | v_fp | constructor | v_side | constructor | v_upd
  | apply GiveBackInPlace; [v_not_abs | v_fp | v_upd]].

Ltac v_drop_dead pi :=
  apply rt_step; eapply (ReorgDropDead _ _ pi); [v_fp | reflexivity | v_upd].

(** * Exit refinement *)

Lemma le_move_by (o o_b o' : state) fp v :
  fp_applies fp o v ->
  state_updates fp o (VBot (ty_of v)) o_b ->
  has_outer_loan_b v = false ->
  ~ (fp_inside_region_abs fp \/ fp_inside_borrowed_val fp) ->
  (forall ta tb, ty_of v <> TPair ta tb) ->
  push_anon v o_b = o' ->
  le_sharp o o'.
Proof.
  intros; subst; apply rt_step; eapply LeMoveValue; try eassumption.
  unfold has_outer_loan; congruence.
Qed.

Lemma le_drop_anon (frame : frame) (v : val) (anons' : list val) (abs' : list region_abs) :
  val_has_no_locs v ->
  le_sharp {| vars := frame; anons := v :: anons'; abs := abs' |}
           {| vars := frame; anons := anons'; abs := abs' |}.
Proof. intro H; apply rt_step; exact (LeToAbs _ _ _ _ [] (ToAbsEmpty _ H)). Qed.

Lemma val_contains_loc_locs (l : loc) (v : val) : val_contains_loc l v -> In l (val_locs v).
Proof. intro C; inversion C as [? dp ? sv Hd Hb]; subst; exact (val_locs_sub _ _ _ _ Hd (is_borrow_loan_locs _ _ Hb)). Qed.

Lemma abs_contains_loc_locs (l : loc) (a : region_abs) : abs_contains_loc l a -> In l (flat_map val_locs a).
Proof. intros [v [Hin C]]; apply in_flat_map; exists v; split; [exact Hin | exact (val_contains_loc_locs _ _ C)]. Qed.

(** The side condition of [inst_arg], by the computed label lists. *)
Lemma ext_fresh_by (a_ext : region_abs) (v : val) (a_out : region_abs) :
  (forall l, In l (flat_map val_locs a_ext) -> ~ In l (val_locs v ++ flat_map val_locs a_out)) ->
  forall l, abs_contains_loc l a_ext -> ~ (val_contains_loc l v \/ abs_contains_loc l a_out).
Proof.
  intros H l He C; apply (H l (abs_contains_loc_locs _ _ He)); apply in_app_iff.
  destruct C as [C | C]; [left; exact (val_contains_loc_locs _ _ C) | right; exact (abs_contains_loc_locs _ _ C)].
Qed.

Lemma abs_disjoint_by (a0 a1 : region_abs) :
  (forall l, In l (flat_map val_locs a0) -> ~ In l (flat_map val_locs a1)) -> abs_disjoint a0 a1.
Proof. intros H l C0 C1; exact (H l (abs_contains_loc_locs _ _ C0) (abs_contains_loc_locs _ _ C1)). Qed.

Ltac v_abs_disjoint :=
  apply abs_disjoint_by; let l := fresh "l" in let H := fresh "H" in let C := fresh "C" in
  intros l H C; simpl in H, C; intuition (subst; discriminate).

Ltac v_ext_fresh :=
  apply ext_fresh_by; let l := fresh "l" in let H := fresh "H" in let C := fresh "C" in
  intros l H C; simpl in H, C; intuition (subst; discriminate).

Ltac v_not_pair := let E := fresh "E" in intros ? ? E; discriminate E.

(** Moves the value at [fp] out to the anonymous values. *)
Ltac v_le_move fp :=
  eapply rt_trans;
  [eapply (le_move_by _ _ _ fp);
   [v_fp | v_upd | reflexivity
   | let H := fresh "H" in intros [H | H]; revert H; [v_not_abs | v_not_unbor] | v_not_pair | reflexivity] |].

(** Makes the value at [fp] a symbolic of its type. *)
Ltac v_le_symbolic fp :=
  eapply rt_trans;
  [apply rt_step; eapply (LeToSymbolic fp); [v_fp | v_upd | v_side | v_side | v_side | v_not_pair] |].

(** Drops every anonymous value that holds no label. *)
Ltac v_le_drop_anons :=
  repeat (eapply rt_trans; [apply le_drop_anon; v_side |]).

(** * Shared views *)

Ltac v_not_in := let C := fresh "C" in intro C; simpl in C; intuition discriminate.

Ltac v_shr_at :=
  first [ apply ShrBorrowReuse
        | let E := fresh "E" in
          eapply ShrBorrowWrap;
          [intros ? ? E; discriminate E | intros ? ? E; discriminate E | v_fresh | v_upd] ].

Ltac v_borrow_at :=
  first [ eapply MutBorrowAt; [v_rw | v_side | v_side | v_fresh]
        | eapply shr_borrow_by; [split; [v_path | v_fp] | v_side | v_side | v_shr_at | reflexivity] ].

(** [p ::= RvBorrow V q] where [v] is the reference it creates, labels included. *)
Ltac v_assign_borrow v :=
  eapply (assign_by _ _ _ _ _ _ v);
  [apply EBorrow;
   [reflexivity | first [eexists; reflexivity | do 2 eexists; reflexivity] | first [apply BorrowSingle; v_borrow_at | eapply borrow_double_by; [v_borrow_at | v_borrow_at | reflexivity]]]
  | v_assign].

(** [SMatch p s0 s1] on a symbolic boolean: [p] becomes [false] for [s0]
    and [true] for [s1]; each branch is left as a goal. *)
Ltac v_match :=
  eapply match_sym_by;
  [split; [v_path | v_fp]
  | first [left; split; reflexivity | right; eexists; split; reflexivity]
  | v_upd | v_upd | |].

(** [read p] on a symbolic boolean: one result per value. *)
Ltac v_read := v_match; apply ENil.

Ltac v_has_shr_loan :=
  match goal with
  | |- state_contains_shr_loan ?l ?o =>
      match eval compute in (find_shr_loan l o) with
      | Some ?pi => eapply (SCSL l o pi); [v_fp | constructor]
      end
  end.

(** Ends the shared entry of the reference at [pi]. *)
Ltac v_end_shr pi :=
  apply rt_step; eapply (end_shr_entry_by _ _ pi);
  [v_not_unbor | v_not_abs | v_fp | constructor | v_has_shr_loan | constructor | v_upd].

(** Ends the shared loan at [pi], which no shared entry uses. *)
Ltac v_end_shr_loan pi :=
  apply rt_step; eapply (end_shr_loan_by _ _ pi);
  [v_fp | apply no_shr_bor_by; v_not_in | v_not_abs | v_upd].

Ltac v_to_abs :=
  first [ apply ToAbsEmpty; v_side | apply ToAbsMutLoan | apply ToAbsSharedLoan; v_side
        | eapply ToAbsPair; [v_to_abs | v_to_abs]
        | apply ToAbsBorrow;
          first [apply ContentToAbsSingle; v_entry_to_abs
                | eapply ContentToAbsDouble; [v_entry_to_abs | v_entry_to_abs]] ]
with v_entry_to_abs :=
  first [ apply EntryToAbsShared | apply EntryToAbsDead
        | eapply EntryToAbsMut; [v_side | v_side | v_to_abs] ].

(** The anonymous value at the head becomes abstractions. *)
Ltac v_le_to_abs := eapply rt_trans; [apply rt_step; eapply LeToAbs; v_to_abs |].

(** A permutation of literal lists: each head of the left list is found in
    the right one. *)
Ltac v_perm :=
  simpl;
  lazymatch goal with
  | |- Permutation [] [] => apply perm_nil
  | |- Permutation (_ :: _) _ =>
      first [ apply (Permutation_cons_app [] _ _)
            | apply (Permutation_cons_app [_] _ _)
            | apply (Permutation_cons_app [_; _] _ _)
            | apply (Permutation_cons_app [_; _; _] _ _)
            | apply (Permutation_cons_app [_; _; _; _] _ _)
            | apply (Permutation_cons_app [_; _; _; _; _] _ _) ];
      v_perm
  end.

(** Reorders the abstractions, or the elements of the first one, to [abs2]. *)
Ltac v_le_perm_abs abs2 :=
  eapply rt_trans; [apply rt_step; apply (LePermAbs _ _ _ abs2); v_perm |].
Ltac v_le_perm_in_abs a2 :=
  eapply rt_trans; [apply rt_step; apply (LePermInAbs _ _ _ a2); v_perm |].

Ltac v_in := simpl; repeat (first [left; reflexivity | right]).

(** Merges the first two abstractions.  Each mutable borrow heading the
    second cancels the loan heading the first; each shared borrow heading
    the second is dropped when the first holds its loan. *)
Ltac v_le_merge :=
  eapply rt_trans;
  [apply rt_step; eapply LeMergeAbs;
   repeat (first [apply MergeAbsMut | eapply MergeAbsShared; [v_in |]]); apply MergeAbsUnion |].

(** * Calls *)

Lemma call_by (pr : program) (o o_mv o' : state) (p : place) (f : String.string) (op : op) (v : val)
    (t ys t_ret : ty) (body : stmt) (a_sigs : region_abs) (v_out : val) :
  In (f, {| name := f; arg := t; local := ys; ret := t_ret; body := body |}) pr ->
  op_evals o op v o_mv -> ty_of v = t ->
  inst_sig o v t_ret a_sigs v_out ->
  assign_val_evals (push_abs a_sigs o_mv) p v_out o' ->
  stmt_evals pr o (SCall p f op) [(RUnit, o')].
Proof.
  intros Hin Hop Ht Hs Ha; apply ECall.
  exists t, ys, t_ret, body; split; [exact Hin |].
  exists v, o_mv; split; [exact Hop | split; [exact Ht |]].
  exists a_sigs, v_out; split; assumption.
Qed.

(** The labels a call mints, by the computed label lists. *)
Lemma sig_fresh_by (o : state) (v : val) (a : region_abs) :
  (forall l, In l (val_locs v ++ flat_map val_locs a) -> ~ In l (state_locs o)) ->
  forall l, val_contains_loc l v \/ abs_contains_loc l a -> ~ state_contains_loc l o.
Proof.
  intros H l C S; apply (H l); [| exact (state_contains_loc_locs _ _ S)].
  apply in_app_iff; destruct C as [C | C];
    [left; exact (val_contains_loc_locs _ _ C) | right; exact (abs_contains_loc_locs _ _ C)].
Qed.

Lemma end_abs_head_by (frame : frame) (anons' : list val) (a : region_abs) (abs_tl : list region_abs)
    (result : list val) :
  end_abstraction a result ->
  env_reorg {| vars := frame; anons := anons'; abs := a :: abs_tl |}
            {| vars := frame; anons := result ++ anons'; abs := abs_tl |}.
Proof. intro H; exact (ReorgEndAbstraction a result [] abs_tl anons' frame H). Qed.

Ltac v_proj_input :=
  first [ apply ProjInputIgnore; reflexivity
        | apply ProjInputBorrow;
          first [apply ProjInputSingle | apply ProjInputDouble];
          first [apply ProjInputMut | apply ProjInputShared]; reflexivity
        | eapply ProjInputPair; [reflexivity | v_proj_input | v_proj_input] ].

Ltac v_sig_fresh :=
  apply sig_fresh_by; let l := fresh "l" in let H := fresh "H" in let C := fresh "C" in
  intros l H C; simpl in H, C; intuition (subst; discriminate).

Ltac v_proj_output_entry := first [apply ProjOutputMut | apply ProjOutputShared]; reflexivity.

Ltac v_proj_output :=
  first [ apply ProjOutputSymbolic; reflexivity
        | apply ProjOutputBorrow;
          first [ eapply ProjOutputSingle; [reflexivity | v_proj_output_entry]
                | eapply ProjOutputDouble; [v_proj_output_entry | v_proj_output_entry | v_abs_disjoint] ] ].

(** [p := f(op)] for a callee returning a value without references. *)
Ltac v_call :=
  eapply call_by;
  [simpl; repeat (first [left; reflexivity | right])
  | v_operand | reflexivity
  | eapply InstSig; [v_proj_input | v_proj_output | v_sig_fresh]
  | v_assign].

(** [p := f(op)] where the callee returns [vo], its labels included. *)
Ltac v_call_ret vo :=
  eapply (call_by _ _ _ _ _ _ _ _ _ _ _ _ _ vo);
  [simpl; repeat (first [left; reflexivity | right])
  | v_operand | reflexivity
  | eapply InstSig; [v_proj_input | v_proj_output | v_sig_fresh]
  | v_assign].

(** Ends the first abstraction; its borrows go to the anonymous values. *)
Ltac v_end_abs :=
  apply rt_step; eapply end_abs_head_by;
  repeat (constructor; try (apply no_locs_by; reflexivity)).

(** * Loans held by an abstraction *)

Lemma give_back_abs_by (o o' : state) (abs_hd : list region_abs) (a_hd : region_abs) (e : val)
    (a_tl : region_abs) (abs_tl : list region_abs) (v : val) :
  abs o = abs_hd ++ [a_hd ++ [e] ++ a_tl] ++ abs_tl ->
  val_has_no_locs v ->
  {| vars := vars o; anons := anons o; abs := abs_hd ++ [a_hd ++ a_tl] ++ abs_tl |} = o' ->
  give_back (InAbs (length abs_hd) (length a_hd), []) e o v o'.
Proof. destruct o; simpl; intros -> H <-; apply GiveBackAbs; exact H. Qed.

(** Gives the value back to the loan at element [i] of abstraction [r],
    which drops that element. *)
Ltac v_give_back_abs r i :=
  match goal with
  | |- give_back _ _ ?o _ _ =>
      let A := eval compute in (abs o) in
      let a := eval compute in (nth r A []) in
      let hd := eval compute in (firstn r A) in
      let tl := eval compute in (skipn (S r) A) in
      let ahd := eval compute in (firstn i a) in
      let e := eval compute in (nth i a VUnit) in
      let atl := eval compute in (skipn (S i) a) in
      eapply (give_back_abs_by o _ hd ahd e atl tl); [reflexivity | v_side | reflexivity]
  end.

(** Ends the mutable entry of the reference at [pi] whose loan is element
    [i] of abstraction [r]. *)
Ltac v_end_mut_abs pi r i :=
  apply rt_step; eapply (end_mut_entry_by _ _ _ pi (InAbs r i, []));
  [v_not_unbor | v_not_abs | v_fp | constructor | v_side | constructor | v_upd
  | v_give_back_abs r i].
