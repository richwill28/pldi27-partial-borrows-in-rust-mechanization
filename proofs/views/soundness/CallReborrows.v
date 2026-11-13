(*! The reborrow abstractions of a views call, vanilla's
    proofs/vanilla/soundness/CallReborrows.v over entries.  Each live entry
    of the argument gets one abstraction between the caller's entry (label
    [l]) and the callee's external one ([le], from [init_extern]):

      caller's entry    [a_ext] element    reborrow abstraction
      BMut l w          mut_ref le u       [mut_ref l u; VMutLoan le u]
      BShared l u       shr_ref le u       [shr_ref l u; VShrLoan le (sym_of u)]

    [u] is the type of the part the entry covers, [ty_of w] by [refs_fit].
    At the entry the caller's entry is reborrowed twice: into the reborrow
    abstraction, then into [a_ext ++ a_ext_in], the callee's entry
    abstraction ([entry_mut], [entry_shr]).  At the exit each [a_ext]
    element cancels against its reborrow abstraction's loan, leaving
    [a_in] ([exit_merge]).  [call_reborrows_loans] assembles both halves;
    it asks for the loan of every shared entry of the argument, which
    [state_wf] does not give. *)

From Stdlib Require Import List Permutation Relations.Relation_Operators PeanoNat Lia.
Require Import Mechanization.semantics.views.combined.PlusSemantics.
Require Import Mechanization.proofs.views.symbolic.operations.ValueOperations.
Require Import Mechanization.semantics.common.data.Base Mechanization.proofs.common.lib Mechanization.proofs.common.operations.CommonOperations.
Require Import Mechanization.proofs.views.common.operations.ViewsOperations.
Require Import Mechanization.proofs.views.spec.StateWF.
Require Import Mechanization.proofs.views.spec.Translation.
Require Import Mechanization.proofs.views.combined.PlusSemantics.
Require Import Mechanization.proofs.views.combined.Framing.
Require Import Mechanization.proofs.views.invariants.RefsFit.
Require Import Mechanization.proofs.views.invariants.LabelsTyped.
Require Import Mechanization.proofs.views.invariants.StateLabels.
Require Import Mechanization.proofs.views.invariants.TypingEval.
Require Import Mechanization.proofs.views.simulation.SymExpansion.
Require Import Mechanization.proofs.views.invariants.Endpoints.
Require Import Mechanization.proofs.views.invariants.VanillaWF.
Require Import Mechanization.proofs.views.soundness.CheckEntry.
Require Mechanization.semantics.views.symbolic.SymbolicSemantics.
Require Import Mechanization.proofs.views.combined.FreshLabel.
Module Sym := Mechanization.semantics.views.symbolic.SymbolicSemantics.
Require Mechanization.proofs.views.symbolic.SymbolicSemantics.
Module SymSem := Mechanization.proofs.views.symbolic.SymbolicSemantics.
Import ListNotations.

Local Notation mut_ref l u := (VBorrow u (SingleBorrow VPEpsilon (BMut l (VIgnored u)))).
Local Notation shr_ref l u := (VBorrow u (SingleBorrow VPEpsilon (BShared l u))).

(** * Labels as lists *)

Definition val_labels (v : val) : list loc := map ep_label (val_eps v).

Definition labels (a : list val) : list loc := flat_map val_labels a.

Lemma labels_app a b : labels (a ++ b) = labels a ++ labels b.
Proof. apply flat_map_app. Qed.

Lemma vcl_labels l v : val_contains_loc l v <-> In l (val_labels v).
Proof.
  unfold val_labels; rewrite in_map_iff; split.
  - intro Hc; inversion Hc as [? dp ? sv Hd Hb]; subst.
    assert (He : exists e, ep_at e sv /\ ep_label e = l).
    { destruct Hb as [l sv Hm | l sv Hs | l t | l v0];
        [exists (EEntry TMut l) | exists (EEntry TShr l) | exists (ELoan TMut l) | exists (ELoan TShr l)];
        simpl; split; try reflexivity; try assumption; [exists t; reflexivity | constructor]. }
    destruct He as (e & Ha & <-); exists e; split; [reflexivity | exact (eps_of_dp _ _ _ _ Hd (ep_at_here _ _ Ha))].
  - intros (e & <- & He); destruct (eps_at _ _ He) as (dp & sv & Hd & Ha); exact (VCL _ _ _ _ Hd (ep_at_loc _ _ Ha)).
Qed.

Lemma acl_labels l a : Sym.abs_contains_loc l a <-> In l (labels a).
Proof.
  unfold labels; rewrite in_flat_map; split; intros (e & He & Hc); exists e; split; try exact He; apply vcl_labels; exact Hc.
Qed.

Lemma scl_labels l o : state_contains_loc l o <-> In l (labels (state_vals o)).
Proof.
  rewrite <- acl_labels; split.
  - intro H; destruct (vals_contains_loc _ _ H) as (w & Hw & Hc); exists w; split; assumption.
  - intros (w & Hw & Hc); exact (contains_loc_vals _ _ _ Hw Hc).
Qed.

Lemma scl_abs_cons l fr an a ab :
  state_contains_loc l {| frames := fr; anons := an; abs := a :: ab |} <->
  Sym.abs_contains_loc l a \/ state_contains_loc l {| frames := fr; anons := an; abs := ab |}.
Proof.
  rewrite !scl_labels, acl_labels; unfold state_vals, labels; simpl.
  rewrite !flat_map_app, !in_app_iff; tauto.
Qed.

Lemma scl_abs_app l fr an ab' ab :
  state_contains_loc l {| frames := fr; anons := an; abs := ab' ++ ab |} <->
  Sym.abs_contains_loc l (concat ab') \/ state_contains_loc l {| frames := fr; anons := an; abs := ab |}.
Proof.
  rewrite !scl_labels, acl_labels; unfold state_vals, labels; simpl.
  rewrite concat_app, !flat_map_app, !in_app_iff; tauto.
Qed.

Lemma labels_nodup_unique a x y l :
  NoDup (labels a) -> In x a -> In y a -> val_contains_loc l x -> val_contains_loc l y -> x = y.
Proof.
  induction a as [| z a IH]; intros Hnd Hx Hy Hlx Hly; [destruct Hx |].
  simpl in Hnd; apply NoDup_app_remove_l in Hnd as Hnd'.
  destruct Hx as [<- | Hx]; destruct Hy as [<- | Hy]; [reflexivity | | | exact (IH Hnd' Hx Hy Hlx Hly)]; exfalso.
  - apply (NoDup_app_disjoint _ _ Hnd l); [apply vcl_labels; exact Hlx | apply acl_labels; exists y; split; assumption].
  - apply (NoDup_app_disjoint _ _ Hnd l); [apply vcl_labels; exact Hly | apply acl_labels; exists x; split; assumption].
Qed.

Lemma vcl_set x d v u w :
  dp_applies d v u -> ty_of w = ty_of u ->
  val_contains_loc x (val_set d v w) -> val_contains_loc x v \/ val_contains_loc x w.
Proof.
  intros Hd Ht Hc; apply (val_updates_locs x d v w (val_set d v w)); [| exact Hc].
  apply val_updates_set; split; [exists u; split; assumption | reflexivity].
Qed.

Lemma vcl_upd x t q bc b' :
  val_contains_loc x (VBorrow t (content_upd q (fun _ => b') bc)) ->
  val_contains_loc x (VBorrow t bc) \/ entry_contains_loc x b'.
Proof.
  intro Hc; apply vcl_borrow in Hc as (q' & b & He & Hx).
  destruct (viewpoint_eq_dec q' q) as [-> | Hne].
  - destruct (content_upd_same _ _ _ _ He) as (b0 & _ & ->); right; exact Hx.
  - left; exact (entry_contains_in _ _ _ _ _ (content_upd_back _ _ _ _ _ Hne He) Hx).
Qed.

(** * Values without references *)


Definition arg_ok (v : val) : Prop :=
  no_loans v /\ clean v /\ nob ig v /\ nob sym_pair v /\ val_fit v.

Lemma arg_ok_sub dp v x : dp_applies dp v x -> arg_ok v -> arg_ok x.
Proof.
  intros Hd ([Hml Hsl] & Hcl & Hig & Hsp & Hf); repeat split.
  - intros (dq & l & t & Hq); apply Hml; exists (dp ++ dq), l, t; exact (dp_applies_app _ _ _ _ _ Hd Hq).
  - intros (dq & l & u & Hq); apply Hsl; exists (dp ++ dq), l, u; exact (dp_applies_app _ _ _ _ _ Hd Hq).
  - exact (clean_sub _ _ _ Hd Hcl).
  - exact (nob_sub _ _ _ _ Hd Hig).
  - exact (nob_sub _ _ _ _ Hd Hsp).
  - exact (fit_dp _ _ _ Hd Hf).
Qed.

(** * The argument slot of the top frame *)

Definition top (lv X rv : val) (fr : list frame) (an : list val) (ab : list region_abs) : state :=
  {| frames := {| locv := lv; inv := X; retv := rv |} :: fr; anons := an; abs := ab |}.

Definition arg_fp (dp : direct_path) : full_path := (Inframes 0 InVar, dp).

Lemma fp_applies_top lv X rv fr an ab dp v : dp_applies dp X v -> fp_applies (arg_fp dp) (top lv X rv fr an ab) v.
Proof. intro H; exists X; split; [reflexivity | exact H]. Qed.

Lemma state_map_top lv X rv fr an ab dp f :
  state_map (arg_fp dp) f (top lv X rv fr an ab) = top lv (val_map dp f X) rv fr an ab.
Proof. reflexivity. Qed.

Lemma scl_top l lv X rv fr an ab :
  state_contains_loc l (top lv X rv fr an ab) <->
  val_contains_loc l lv \/ val_contains_loc l X \/ val_contains_loc l rv \/
  state_contains_loc l {| frames := fr; anons := an; abs := ab |}.
Proof.
  rewrite !scl_labels, !vcl_labels; unfold top, state_vals, labels; simpl.
  rewrite !flat_map_app, !in_app_iff; tauto.
Qed.

Lemma state_contains_top w lv X rv fr an ab :
  state_contains w {| frames := fr; anons := an; abs := ab |} -> state_contains w (top lv X rv fr an ab).
Proof.
  intros [[[n x | n | r i] d] [b [Hg Hd]]]; simpl in Hg;
    [exists (Inframes (S n) x, d) | exists (Anon n, d) | exists (InAbs r i, d)]; exists b; split; try exact Hd; exact Hg.
Qed.

Lemma state_contains_abs_app w fr an ab' ab :
  state_contains w {| frames := fr; anons := an; abs := ab |} ->
  state_contains w {| frames := fr; anons := an; abs := ab' ++ ab |}.
Proof.
  intros [[[n x | n | r i] d] [b [Hg Hd]]]; simpl in Hg;
    [exists (Inframes n x, d) | exists (Anon n, d) | exists (InAbs (length ab' + r) i, d)]; exists b; split; try exact Hd; try exact Hg.
  unfold state_get_va, get_abs in *; simpl in *; rewrite nth_error_app2, Nat.add_comm, Nat.add_sub by lia; exact Hg.
Qed.

Lemma val_set_nest d s v u w : dp_applies d v u -> val_set (d ++ s) v w = val_set d v (val_set s u w).
Proof. intro H; unfold val_set; rewrite val_map_app; exact (val_map_at _ _ _ _ H). Qed.

(** * Reborrow abstractions *)

Inductive reborrow_abs : region_abs -> region_abs -> list region_abs -> Prop :=
  | RebNil : reborrow_abs [] [] []
  | RebMut : forall l le u a_in a_ext a_reb,
      reborrow_abs a_in a_ext a_reb ->
      reborrow_abs (mut_ref l u :: a_in) (mut_ref le u :: a_ext) ([mut_ref l u; VMutLoan le u] :: a_reb)
  | RebShr : forall l le u a_in a_ext a_reb,
      reborrow_abs a_in a_ext a_reb ->
      reborrow_abs (shr_ref l u :: a_in) (shr_ref le u :: a_ext) ([shr_ref l u; VShrLoan le (sym_of u)] :: a_reb).

Lemma reborrow_abs_app a0 e0 a1 e1 r0 r1 :
  reborrow_abs a0 e0 r0 -> reborrow_abs a1 e1 r1 -> reborrow_abs (a0 ++ a1) (e0 ++ e1) (r0 ++ r1).
Proof. induction 1; intro H1; simpl; [exact H1 | constructor; auto | constructor; auto]. Qed.

Lemma reborrow_abs_labels a_in a_ext a_reb :
  reborrow_abs a_in a_ext a_reb ->
  forall l, Sym.abs_contains_loc l (concat a_reb) -> Sym.abs_contains_loc l a_in \/ Sym.abs_contains_loc l a_ext.
Proof.
  induction 1 as [| l le u a_in a_ext a_reb _ IH | l le u a_in a_ext a_reb _ IH]; intros m Hm.
  - left; exact Hm.
  - rewrite !acl_labels in *; simpl in Hm.
    destruct Hm as [<- | [<- | Hm]]; [left; left | right; left | ]; try reflexivity.
    destruct (IH m (proj2 (acl_labels _ _) Hm)) as [H | H]; rewrite acl_labels in H; [left | right]; right; exact H.
  - rewrite !acl_labels in *; unfold val_labels in Hm; simpl in Hm; rewrite sym_of_eps in Hm; simpl in Hm.
    destruct Hm as [<- | [<- | Hm]]; [left; left | right; left | ]; try reflexivity.
    destruct (IH m (proj2 (acl_labels _ _) Hm)) as [H | H]; rewrite acl_labels in H; [left | right]; right; exact H.
Qed.

Lemma reborrow_abs_eps a_in a_ext a_reb :
  reborrow_abs a_in a_ext a_reb ->
  forall e, In e (flat_map val_eps (concat a_reb)) ->
    (exists k l, e = EEntry k l /\ In (EEntry k l) (flat_map val_eps a_in)) \/
    (exists k le, e = ELoan k le /\ In (EEntry k le) (flat_map val_eps a_ext)).
Proof.
  induction 1 as [| l le u a_in a_ext a_reb _ IH | l le u a_in a_ext a_reb _ IH]; intros e He; simpl in He.
  - destruct He.
  - destruct He as [<- | [<- | He]].
    + left; exists TMut, l; split; [reflexivity | left; reflexivity].
    + right; exists TMut, le; split; [reflexivity | left; reflexivity].
    + destruct (IH e He) as [(k & l0 & -> & Hin) | (k & l0 & -> & Hin)]; [left | right]; exists k, l0; split; try reflexivity; right; exact Hin.
  - rewrite sym_of_eps in He; simpl in He; destruct He as [<- | [<- | He]].
    + left; exists TShr, l; split; [reflexivity | left; reflexivity].
    + right; exists TShr, le; split; [reflexivity | left; reflexivity].
    + destruct (IH e He) as [(k & l0 & -> & Hin) | (k & l0 & -> & Hin)]; [left | right]; exists k, l0; split; try reflexivity; right; exact Hin.
Qed.

(** * Exit: merging the callee's abstraction with the reborrows *)

Lemma exit_merge a_in a_ext a_reb :
  reborrow_abs a_in a_ext a_reb ->
  forall fr an acc rest,
  NoDup (labels a_ext) ->
  (forall l, Sym.abs_contains_loc l a_ext ->
             ~ state_contains_loc l {| frames := fr; anons := an; abs := (a_in ++ acc) :: rest |}) ->
  le_sharp {| frames := fr; anons := an; abs := (a_ext ++ acc) :: a_reb ++ rest |}
           {| frames := fr; anons := an; abs := (a_in ++ acc) :: rest |}.
Proof.
  induction 1 as [| l le u a_in a_ext a_reb Hreb IH | l le u a_in a_ext a_reb Hreb IH]; intros fr an acc rest Hnd Hfresh.
  - apply rt_refl.
  - simpl in Hnd; apply NoDup_cons_iff in Hnd as [Hle Hnd].
    set (bor := mut_ref l u).
    eapply rt_trans; [apply rt_step; apply LePermAbs; apply perm_swap |].
    eapply rt_trans; [apply rt_step; apply (LePermInAbs _ _ [bor; VMutLoan le u] [VMutLoan le u; bor]); apply perm_swap |].
    eapply rt_trans.
    { apply rt_step.
      apply (LeMergeAbs _ _ _ [VMutLoan le u; bor] (mut_ref le u :: a_ext ++ acc) ([bor] ++ a_ext ++ acc)).
      apply MergeAbsMut, MergeAbsUnion. }
    eapply rt_trans; [apply rt_step; apply (LePermInAbs _ _ (bor :: a_ext ++ acc) (a_ext ++ bor :: acc)); apply Permutation_middle |].
    eapply rt_trans.
    { apply (IH fr an (bor :: acc) rest Hnd).
      intros m Hm C; apply (Hfresh m); [apply acl_labels; right; apply acl_labels; exact Hm |].
      rewrite scl_abs_cons, !acl_app, acl_cons in *; tauto. }
    apply rt_step; apply (LePermInAbs _ _ (a_in ++ bor :: acc) (bor :: a_in ++ acc)); apply Permutation_sym, Permutation_middle.
  - simpl in Hnd; apply NoDup_cons_iff in Hnd as [Hle Hnd].
    set (bor := shr_ref l u); set (sym := sym_of u).
    assert (Hle_l : le <> l).
    { intros <-; apply (Hfresh le); [apply acl_labels; left; reflexivity |].
      rewrite scl_abs_cons, acl_app, acl_cons; left; left; left; apply vcl_labels; left; reflexivity. }
    eapply rt_trans; [apply rt_step; apply LePermAbs; apply perm_swap |].
    eapply rt_trans.
    { apply rt_step.
      apply (LeMergeAbs _ _ _ [bor; VShrLoan le sym] (shr_ref le u :: a_ext ++ acc) ([bor; VShrLoan le sym] ++ a_ext ++ acc)).
      apply (MergeAbsShared le sym); [right; left; reflexivity | apply MergeAbsUnion]. }
    eapply rt_trans.
    { apply rt_step.
      apply (LeEndSharedLoan _ _ (InAbs 0 1, []) le sym).
      - left; exists 0, 1; reflexivity.
      - exact (GiveBackAbs sym (VShrLoan le sym) fr an [] [bor] (a_ext ++ acc) (a_reb ++ rest) (sym_of_no_locs u)).
      - simpl; intro C; apply scl_abs_cons in C as [C | C].
        + rewrite acl_cons, acl_app in C; destruct C as [C | [C | C]].
          * apply vcl_labels in C as [E | []]; exact (Hle_l (eq_sym E)).
          * apply Hle; apply acl_labels; exact C.
          * apply (Hfresh le); [apply acl_labels; left; reflexivity |].
            rewrite scl_abs_cons, acl_app; left; right; exact C.
        + apply scl_abs_app in C as [C | C].
          * destruct (reborrow_abs_labels _ _ _ Hreb le C) as [C' | C'].
            -- apply (Hfresh le); [apply acl_labels; left; reflexivity |].
               rewrite scl_abs_cons, acl_app, acl_cons; left; left; right; exact C'.
            -- apply Hle; apply acl_labels; exact C'.
          * apply (Hfresh le); [apply acl_labels; left; reflexivity |]; rewrite scl_abs_cons; right; exact C. }
    simpl.
    eapply rt_trans; [apply rt_step; apply (LePermInAbs _ _ (bor :: a_ext ++ acc) (a_ext ++ bor :: acc)); apply Permutation_middle |].
    eapply rt_trans.
    { apply (IH fr an (bor :: acc) rest Hnd).
      intros m Hm C; apply (Hfresh m); [apply acl_labels; right; apply acl_labels; exact Hm |].
      rewrite scl_abs_cons, !acl_app, acl_cons in *; tauto. }
    apply rt_step; apply (LePermInAbs _ _ (a_in ++ bor :: acc) (bor :: a_in ++ acc)); apply Permutation_sym, Permutation_middle.
Qed.

Definition abs_of (a : region_abs) : list region_abs :=
  match a with [] => [] | _ => [a] end.

Lemma abs_heads_join fr an A B C r0 r1 ab :
  Permutation (A ++ B) C ->
  le_sharp {| frames := fr; anons := an; abs := abs_of B ++ r1 ++ abs_of A ++ r0 ++ ab |}
           {| frames := fr; anons := an; abs := abs_of C ++ (r0 ++ r1) ++ ab |}.
Proof.
  intro Hp; rewrite <- app_assoc; destruct A as [| a A']; destruct B as [| b B']; simpl in *.
  - apply Permutation_nil in Hp; subst C; simpl.
    apply rt_step, LePermAbs; apply Permutation_app_swap_app.
  - destruct C as [| c C']; [exfalso; eapply Permutation_nil_cons; apply Permutation_sym; exact Hp |]; simpl.
    eapply rt_trans; [apply rt_step; apply (LePermInAbs _ _ (b :: B') (c :: C')); exact Hp |].
    apply rt_step, LePermAbs; apply perm_skip; apply Permutation_app_swap_app.
  - rewrite app_nil_r in Hp.
    destruct C as [| c C']; [exfalso; eapply Permutation_nil_cons; apply Permutation_sym; exact Hp |]; simpl.
    eapply rt_trans.
    { apply rt_step, LePermAbs.
      eapply perm_trans; [apply Permutation_sym; apply Permutation_middle |].
      apply perm_skip; apply Permutation_app_swap_app. }
    apply rt_step; apply (LePermInAbs _ _ (a :: A') (c :: C')); exact Hp.
  - destruct C as [| c C']; [exfalso; eapply Permutation_nil_cons; apply Permutation_sym; exact Hp |]; simpl.
    eapply rt_trans.
    { apply rt_step, LePermAbs.
      eapply perm_trans; [apply perm_skip; apply Permutation_sym; apply Permutation_middle |].
      eapply perm_trans; [apply perm_swap |].
      apply perm_skip; apply perm_skip; apply Permutation_app_swap_app. }
    eapply rt_trans.
    { apply rt_step; apply (LeMergeAbs _ _ _ (a :: A') (b :: B') ((a :: A') ++ (b :: B'))); apply MergeAbsUnion. }
    apply rt_step; apply (LePermInAbs _ _ ((a :: A') ++ (b :: B')) (c :: C')); exact Hp.
Qed.

(** * Entry: one mutable entry of the argument *)

Lemma entry_mut lv rv X fr an ab dp t bc q l le l' w :
  dp_applies dp X (VBorrow t bc) -> vp_applies q bc (BMut l w) ->
  val_has_no_locs w -> clean w -> nob ig w -> nob sym_pair w ->
  ~ state_contains_loc le (top lv X rv fr an ab) -> ~ state_contains_loc l' (top lv X rv fr an ab) -> le <> l' ->
  le_sharp (top lv X rv fr an ab)
    (top lv (val_set dp X (VBorrow t (content_upd q (fun _ => BMut l' (sym_of (ty_of w))) bc))) rv fr an
       ([mut_ref le (ty_of w); VMutLoan l' (ty_of w)] :: [mut_ref l (ty_of w); VMutLoan le (ty_of w)] :: ab)).
Proof.
  intros Hd He Hnl Hcl Hig Hsp Hle Hl' Hne.
  set (u := ty_of w).
  set (bc1 := content_upd q (fun _ => BMut le w) bc).
  set (X1 := val_set dp X (VBorrow t bc1)).
  set (bc3 := content_upd q (fun _ => BMut l' w) bc).
  set (X3 := val_set dp X (VBorrow t bc3)).
  set (R := [mut_ref l u; VMutLoan le u]).
  set (E := [mut_ref le u; VMutLoan l' u]).
  assert (Hd1 : dp_applies dp X1 (VBorrow t bc1)) by exact (val_map_applies _ _ _ (fun _ => VBorrow t bc1) Hd).
  assert (He1 : vp_applies q bc1 (BMut le w)) by exact (content_upd_applies _ _ _ (fun _ => BMut le w) He).
  assert (Hd3 : dp_applies dp X3 (VBorrow t bc3)) by exact (val_map_applies _ _ _ (fun _ => VBorrow t bc3) Hd).
  assert (He3 : vp_applies q bc3 (BMut l' w)) by exact (content_upd_applies _ _ _ (fun _ => BMut l' w) He).
  assert (Hl : val_contains_loc l X)
    by exact (sub_loc _ _ _ _ Hd (entry_contains_in _ _ _ _ _ He (or_introl eq_refl))).
  assert (Hty1 : ty_of (VBorrow t bc1) = ty_of (VBorrow t bc)).
  { simpl; unfold bc1; rewrite (borrow_updates_view _ _ _ _ _ (borrow_updates_intro _ _ _ (BMut le w) He) He eq_refl); reflexivity. }
  assert (Hl'1 : ~ state_contains_loc l' (top lv X1 rv fr an (R :: ab))).
  { rewrite scl_top, scl_abs_cons; rewrite scl_top in Hl'.
    intros [C | [C | [C | [C | C]]]]; try (apply Hl'; tauto).
    - destruct (vcl_set _ _ _ _ _ Hd Hty1 C) as [C' | C']; [apply Hl'; tauto |].
      destruct (vcl_upd _ _ _ _ _ C') as [C'' | [E' | C'']]; [apply Hl'; right; left; exact (sub_loc _ _ _ _ Hd C'') | exact (Hne (eq_sym E')) | exact (Hnl _ C'')].
    - apply acl_labels in C; simpl in C; destruct C as [<- | [<- | []]]; [apply Hl'; tauto | exact (Hne eq_refl)]. }
  apply rt_trans with (y := top lv X1 rv fr an (R :: ab)).
  { eapply rt_trans; [apply rt_step |].
    { apply (LeReborrowMutBorrow l le (fea_of (arg_fp dp) q) w _ (top lv X1 rv fr an ab) Hle).
      - exact (fea_applies_at _ _ _ _ _ _ (fp_applies_top _ _ _ _ _ _ _ _ Hd) He).
      - apply (state_updates_entry_at _ _ _ _ _ _ _ _ (fp_applies_top lv X rv fr an ab _ _ Hd) (borrow_updates_intro _ _ _ (BMut le w) He)).
        apply state_updates_write; split; [exists (VBorrow t bc); split; [apply fp_applies_top; exact Hd | exact Hty1] | reflexivity]. }
    apply rt_step.
    apply (LeToAbs _ _ an ab [R]).
    apply ToAbsBorrow, ContentToAbsSingle.
    apply (EntryToAbsMut l (VMutLoan le u) [[VMutLoan le u]]); [apply mut_loan_no_borrows | apply mut_loan_no_bottoms | apply ToAbsMutLoan]. }
  apply rt_trans with (y := top lv X3 rv fr an (E :: R :: ab)).
  { eapply rt_trans; [apply rt_step |].
    { apply (LeReborrowMutBorrow le l' (fea_of (arg_fp dp) q) w _ (top lv X3 rv fr an (R :: ab)) Hl'1).
      - exact (fea_applies_at _ _ _ _ _ _ (fp_applies_top _ _ _ _ _ _ _ _ Hd1) He1).
      - apply (state_updates_entry_at _ _ _ _ _ _ _ _ (fp_applies_top lv X1 rv fr an (R :: ab) _ _ Hd1) (borrow_updates_intro _ _ _ (BMut l' w) He1)).
        apply state_updates_write; split.
        + exists (VBorrow t bc1); split; [apply fp_applies_top; exact Hd1 |].
          simpl; rewrite (borrow_updates_view _ _ _ _ _ (borrow_updates_intro _ _ _ (BMut l' w) He1) He1 eq_refl); reflexivity.
        + unfold state_write; rewrite state_map_top; unfold X3, X1, val_set; rewrite val_map_comp.
          unfold bc3, bc1; rewrite content_upd_comp; reflexivity. }
    apply rt_step.
    apply (LeToAbs _ _ an (R :: ab) [E]).
    apply ToAbsBorrow, ContentToAbsSingle.
    apply (EntryToAbsMut le (VMutLoan l' u) [[VMutLoan l' u]]); [apply mut_loan_no_borrows | apply mut_loan_no_bottoms | apply ToAbsMutLoan]. }
  replace (top lv (val_set dp X (VBorrow t (content_upd q (fun _ => BMut l' (sym_of u)) bc))) rv fr an (E :: R :: ab))
    with (state_write (arg_fp (dp ++ [PiUnbor q])) (top lv X3 rv fr an (E :: R :: ab)) (sym_of u)).
  - apply symbolize_tree; try assumption.
    apply fp_applies_top; exact (dp_applies_app _ _ _ _ _ Hd3 (DPUnbor _ _ _ _ _ _ _ He3 (DPNil _))).
  - unfold state_write; rewrite state_map_top; unfold X3, val_set; rewrite val_map_app, val_map_comp; simpl.
    unfold content_map, bc3; rewrite content_upd_comp; reflexivity.
Qed.

(** * Entry: one shared entry of the argument *)

Lemma reborrow_shr_one l0 l1 fp o t bc q u vl :
  ty_of vl = u -> ~ state_contains_loc l1 o ->
  clean vl -> nob mut_loan vl -> no_borrows vl -> nob ig vl -> nob sym_pair vl ->
  state_contains (VShrLoan l0 vl) o -> fp_applies fp o (VBorrow t bc) -> vp_applies q bc (BShared l0 u) ->
  le_sharp o (push_abs [shr_ref l0 u; VShrLoan l1 (sym_of u)]
                (state_write fp o (VBorrow t (content_upd q (fun _ => BShared l1 u) bc)))).
Proof.
  intros <- Hf Hcl Hml Hnb Hig Hsp Hloan Hp He.
  assert (Hnm : no_mut_loans vl) by (apply no_mut_loans_nob; exact Hml). assert (Hnbot : no_bottoms vl) by (apply no_bottoms_clean; exact Hcl).
  set (o' := state_write fp o (VBorrow t (content_upd q (fun _ => BShared l1 (ty_of vl)) bc))).
  set (o1 := push_abs [shr_ref l0 (ty_of vl); VShrLoan l1 (strip_outer_loans vl)] o').
  apply rt_trans with (y := o1).
  { apply rt_step.
    apply (LeReborrowSharedBorrow 1 l0 l1 vl o o' Hf); try assumption.
    - exists [fea_of fp q]; simpl.
      apply (ReplaceEntriesAtCons [] [] [] (fea_of fp q) _ _ o o o'); [constructor | exact (fea_applies_at _ _ _ _ _ _ Hp He) |].
      apply (state_updates_entry_at _ _ _ _ _ _ _ _ Hp (borrow_updates_intro _ _ _ (BShared l1 (ty_of vl)) He)).
      apply state_updates_write; split; [| reflexivity].
      exists (VBorrow t bc); split; [exact Hp |]; simpl.
      rewrite (borrow_updates_view _ _ _ _ _ (borrow_updates_intro _ _ _ (BShared l1 (ty_of vl)) He) He eq_refl); reflexivity. }
  replace (push_abs [shr_ref l0 (ty_of vl); VShrLoan l1 (sym_of (ty_of vl))] o')
    with (state_write (InAbs 0 1, [PiUnloan]) o1 (sym_of (ty_of (strip_outer_loans vl)))) by (rewrite ty_of_strip_outer_loans; reflexivity).
  apply symbolize_tree.
  - exists (VShrLoan l1 (strip_outer_loans vl)); split; [reflexivity | constructor; constructor].
  - apply strip_outer_loans_no_locs; assumption.
  - apply clean_strip_outer_loans; [assumption | assumption | assumption | exact Hcl].
  - apply ig_strip_outer_loans; [assumption | assumption | assumption | exact Hig].
  - apply sp_shr; [assumption | assumption | assumption | exact Hsp].
Qed.

Lemma entry_shr lv rv X fr an ab dp t bc q l le l' u vl :
  dp_applies dp X (VBorrow t bc) -> vp_applies q bc (BShared l u) ->
  state_contains (VShrLoan l vl) {| frames := fr; anons := an; abs := ab |} -> ty_of vl = u ->
  clean vl -> nob mut_loan vl -> no_borrows vl -> nob ig vl -> nob sym_pair vl ->
  ~ state_contains_loc le (top lv X rv fr an ab) -> ~ state_contains_loc l' (top lv X rv fr an ab) -> le <> l' ->
  le_sharp (top lv X rv fr an ab)
    (top lv (val_set dp X (VBorrow t (content_upd q (fun _ => BShared l' u) bc))) rv fr an
       ([shr_ref le u; VShrLoan l' (sym_of u)] :: [shr_ref l u; VShrLoan le (sym_of u)] :: ab)).
Proof.
  intros Hd He Hloan Hty Hcl Hml Hnb Hig Hsp Hle Hl' Hne.
  set (bc1 := content_upd q (fun _ => BShared le u) bc).
  set (X1 := val_set dp X (VBorrow t bc1)).
  set (R := [shr_ref l u; VShrLoan le (sym_of u)]).
  assert (Hd1 : dp_applies dp X1 (VBorrow t bc1)) by exact (val_map_applies _ _ _ (fun _ => VBorrow t bc1) Hd).
  assert (He1 : vp_applies q bc1 (BShared le u)) by exact (content_upd_applies _ _ _ (fun _ => BShared le u) He).
  assert (Hl : val_contains_loc l X) by exact (sub_loc _ _ _ _ Hd (entry_contains_in _ _ _ _ _ He eq_refl)).
  assert (Hty1 : ty_of (VBorrow t bc1) = ty_of (VBorrow t bc)).
  { simpl; unfold bc1; rewrite (borrow_updates_view _ _ _ _ _ (borrow_updates_intro _ _ _ (BShared le u) He) He eq_refl); reflexivity. }
  assert (Hl'1 : ~ state_contains_loc l' (top lv X1 rv fr an (R :: ab))).
  { rewrite scl_top, scl_abs_cons; rewrite scl_top in Hl'.
    intros [C | [C | [C | [C | C]]]]; try (apply Hl'; tauto).
    - destruct (vcl_set _ _ _ _ _ Hd Hty1 C) as [C' | C']; [apply Hl'; tauto |].
      destruct (vcl_upd _ _ _ _ _ C') as [C'' | E']; [apply Hl'; right; left; exact (sub_loc _ _ _ _ Hd C'') | exact (Hne (eq_sym E'))].
    - apply acl_labels in C; unfold labels, val_labels in C; simpl in C; rewrite sym_of_eps in C; simpl in C.
      destruct C as [<- | [<- | []]]; [apply Hl'; tauto | exact (Hne eq_refl)]. }
  apply rt_trans with (y := top lv X1 rv fr an (R :: ab)).
  { exact (reborrow_shr_one l le (arg_fp dp) _ t bc q u vl Hty Hle Hcl Hml Hnb Hig Hsp (state_contains_top _ _ _ _ _ _ _ Hloan)
             (fp_applies_top _ _ _ _ _ _ _ _ Hd) He). }
  replace (content_upd q (fun _ => BShared l' u) bc) with (content_upd q (fun _ => BShared l' u) bc1)
    by (unfold bc1; rewrite content_upd_comp; reflexivity).
  rewrite <- (val_set_set dp X (VBorrow t bc1)); fold X1.
  apply (reborrow_shr_one le l' (arg_fp dp) _ t bc1 q u (sym_of u) (ty_of_sym_of u) Hl'1 (clean_sym u) (ml_sym u)
           (no_locs_no_borrows _ (sym_of_no_locs u)) (ig_sym u) (sp_sym u)).
  - exists (InAbs 0 1, []), (VShrLoan le (sym_of u)); split; [reflexivity | constructor].
  - apply fp_applies_top; exact Hd1.
  - exact He1.
Qed.

(** * The signature's projections *)

Lemma ext_entry_label k u b_e :
  Sym.init_extern_entry k u b_e ->
  exists le, forall l, val_contains_loc l (VBorrow u (SingleBorrow VPEpsilon b_e)) <-> l = le.
Proof.
  destruct 1 as [le u _ | le u _]; exists le; intro l; rewrite vcl_single; simpl; split; auto.
  intros [E | C]; [exact E | exfalso; exact (ignored_has_no_locs _ _ C)].
Qed.

Lemma out_entry_label k u b' loan :
  Sym.proj_output_entry k u b' loan ->
  exists l', (forall l, val_contains_loc l loan <-> l = l') /\ (forall l, entry_contains_loc l b' <-> l = l').
Proof.
  destruct 1 as [l' u _ | l' u _]; exists l'; split; intro l; simpl.
  - rewrite vcl_labels; simpl; split; [intros [E | []]; exact (eq_sym E) | intros ->; left; reflexivity].
  - split; [intros [E | C]; [exact E | exfalso; exact (sym_of_no_locs _ _ C)] | intros ->; left; reflexivity].
  - rewrite vcl_shr_loan; split; [intros [E | C]; [exact E | exfalso; exact (sym_of_no_locs _ _ C)] | intros ->; left; reflexivity].
  - reflexivity.
Qed.

Lemma in_entry_label b e l : Sym.proj_input_entry b e -> val_contains_loc l e -> entry_contains_loc l b.
Proof.
  destruct 1 as [l0 w _ | l0 u _]; rewrite vcl_single; simpl.
  - intros [E | C]; [left; exact E | exfalso; exact (ignored_has_no_locs _ _ C)].
  - exact (fun E => E).
Qed.

Lemma proj_input_labels v a : Sym.proj_input v a -> forall l, Sym.abs_contains_loc l a -> val_contains_loc l v.
Proof.
  induction 1 as [v _ | v0 v1 a0 a1 _ _ IH0 _ IH1 | t bc a Hc]; intros l Hl.
  - destruct (acl_nil _ Hl).
  - apply acl_app in Hl as [Hl | Hl]; apply vcl_pair; [left; apply IH0 | right; apply IH1]; exact Hl.
  - destruct Hc as [q b e Hb | b0 b1 e0 e1 Hb0 Hb1].
    + apply acl_single in Hl; exact (entry_contains_in _ _ _ _ _ (EntrySingle _ _) (in_entry_label _ _ _ Hb Hl)).
    + apply acl_cons in Hl as [Hl | Hl]; [| apply acl_single in Hl].
      * exact (entry_contains_in _ _ _ _ _ (EntryDouble0 _ _) (in_entry_label _ _ _ Hb0 Hl)).
      * exact (entry_contains_in _ _ _ _ _ (EntryDouble1 _ _) (in_entry_label _ _ _ Hb1 Hl)).
Qed.

Lemma proj_output_labels t v a : Sym.proj_output t v a -> forall l, val_contains_loc l v -> Sym.abs_contains_loc l a.
Proof.
  induction 1 as [t _ | t0 t1 v0 v1 a0 a1 _ _ IH0 _ IH1 _ | t V bc a Hc]; intros l Hl.
  - exfalso; exact (sym_of_no_locs _ _ Hl).
  - apply vcl_pair in Hl as [Hl | Hl]; apply acl_app; [left; apply IH0 | right; apply IH1]; exact Hl.
  - destruct Hc as [t q k u b loan _ Hb | t0 t1 k0 k1 b0 b1 loan0 loan1 Hb0 Hb1 _].
    + destruct (out_entry_label _ _ _ _ Hb) as (l' & Hloan & Hb').
      apply vcl_single, Hb' in Hl; apply acl_single, Hloan; exact Hl.
    + destruct (out_entry_label _ _ _ _ Hb0) as (l0' & Hloan0 & Hb0').
      destruct (out_entry_label _ _ _ _ Hb1) as (l1' & Hloan1 & Hb1').
      apply vcl_double in Hl as [Hl | Hl]; [apply Hb0' in Hl | apply Hb1' in Hl]; apply acl_cons;
        [left; apply Hloan0; exact Hl | right; apply acl_single, Hloan1; exact Hl].
Qed.

Lemma abs_disjoint_nodup a0 a1 :
  NoDup (labels a0) -> NoDup (labels a1) -> Sym.abs_disjoint a0 a1 -> NoDup (labels (a0 ++ a1)).
Proof.
  intros H0 H1 Hd; rewrite labels_app; apply NoDup_app; try assumption.
  intros l Hl Hl'; apply (Hd l); apply acl_labels; assumption.
Qed.

Lemma init_extern_nodup t a : Sym.init_extern t a -> NoDup (labels a).
Proof.
  induction 1 as [t _ | t0 t1 a0 a1 _ _ IH0 _ IH1 Hd | t V a Hc].
  - constructor.
  - exact (abs_disjoint_nodup _ _ IH0 IH1 Hd).
  - destruct Hc as [t q k u b _ Hb | t0 t1 k0 k1 b0 b1 Hb0 Hb1 Hd].
    + destruct Hb; simpl; (constructor; [intros [] | constructor]).
    + apply (abs_disjoint_nodup [_] [_]); try exact Hd; destruct Hb0; destruct Hb1; simpl; (constructor; [intros [] | constructor]).
Qed.

Lemma proj_output_nodup t v a : Sym.proj_output t v a -> NoDup (labels a).
Proof.
  induction 1 as [t _ | t0 t1 v0 v1 a0 a1 _ _ IH0 _ IH1 Hd | t V bc a Hc].
  - constructor.
  - apply abs_disjoint_nodup; try assumption; intros l Hl Hl'; apply (Hd l); [right; exact Hl | right; exact Hl'].
  - destruct Hc as [t q k u b loan _ Hb | t0 t1 k0 k1 b0 b1 loan0 loan1 Hb0 Hb1 Hd].
    + destruct Hb; unfold labels, val_labels; simpl; rewrite ?sym_of_eps; simpl; (constructor; [intros [] | constructor]).
    + apply (abs_disjoint_nodup [_] [_]); try exact Hd;
        destruct Hb0; destruct Hb1; unfold labels, val_labels; simpl; rewrite ?sym_of_eps; simpl; (constructor; [intros [] | constructor]).
Qed.

Lemma init_extern_noref t a : Sym.init_extern t a -> contains_ref t = false -> a = [].
Proof. intros H Hn; inversion H; subst; [reflexivity | congruence | discriminate Hn]. Qed.

Lemma proj_output_noref t v a : Sym.proj_output t v a -> contains_ref t = false -> v = sym_of t /\ a = [].
Proof. intros H Hn; inversion H; subst; [split; reflexivity | congruence | discriminate Hn]. Qed.

Lemma init_extern_pair t0 t1 a :
  contains_ref (TPair t0 t1) = true -> Sym.init_extern (TPair t0 t1) a ->
  exists e0 e1, a = e0 ++ e1 /\ Sym.init_extern t0 e0 /\ Sym.init_extern t1 e1 /\ Sym.abs_disjoint e0 e1.
Proof. intros Hr H; inversion H; subst; [congruence |]; eexists _, _; eauto. Qed.

Lemma proj_output_pair t0 t1 v a :
  contains_ref (TPair t0 t1) = true -> Sym.proj_output (TPair t0 t1) v a ->
  exists v0 v1 i0 i1, v = VPair v0 v1 /\ a = i0 ++ i1 /\
    Sym.proj_output t0 v0 i0 /\ Sym.proj_output t1 v1 i1 /\ Sym.val_abs_disjoint v0 i0 v1 i1.
Proof. intros Hr H; inversion H; subst; [congruence |]; eexists _, _, _, _; eauto 6. Qed.

(** * Entry: one entry, one reference, the whole argument *)

Definition loan_ok (fr : list frame) (an : list val) (ab : list region_abs) (l : loc) (u : ty) : Prop :=
  exists vl, state_contains (VShrLoan l vl) {| frames := fr; anons := an; abs := ab |} /\ ty_of vl = u /\
    clean vl /\ nob mut_loan vl /\ no_borrows vl /\ nob ig vl /\ nob sym_pair vl.

Lemma loan_ok_abs_app fr an ab' ab l u : loan_ok fr an ab l u -> loan_ok fr an (ab' ++ ab) l u.
Proof. intros (vl & Hc & Hrest); exists vl; split; [exact (state_contains_abs_app _ _ _ ab' _ Hc) | exact Hrest]. Qed.

Lemma entry_one lv rv X fr an ab dp t bc q b e u b_e b' loan :
  dp_applies dp X (VBorrow t bc) -> vp_applies q bc b ->
  entry_fits t q b -> viewpoint_type t q = Some u ->
  Sym.proj_input_entry b e ->
  Sym.init_extern_entry (entry_mode b) u b_e ->
  Sym.proj_output_entry (entry_mode b) u b' loan ->
  (forall l w, b = BMut l w -> arg_ok w) ->
  (forall l u0, b = BShared l u0 -> loan_ok fr an ab l u0) ->
  (forall l, val_contains_loc l (VBorrow u (SingleBorrow VPEpsilon b_e)) \/ val_contains_loc l loan ->
     ~ state_contains_loc l (top lv X rv fr an ab)) ->
  (forall l, val_contains_loc l (VBorrow u (SingleBorrow VPEpsilon b_e)) -> ~ val_contains_loc l loan) ->
  exists r, reborrow_abs [e] [VBorrow u (SingleBorrow VPEpsilon b_e)] [r] /\
    le_sharp (top lv X rv fr an ab)
      (top lv (val_set dp X (VBorrow t (content_upd q (fun _ => b') bc))) rv fr an
         ([VBorrow u (SingleBorrow VPEpsilon b_e); loan] :: r :: ab)).
Proof.
  intros Hd He Hfit Hvt Hpi Hie Hpo Hmut Hshr Hfresh Hdisj.
  destruct Hpi as [l w Hnr | l u0 Hnr]; simpl in *.
  - inversion Hie as [le ? _ |]; subst; inversion Hpo as [l' ? _ |]; subst.
    rewrite Hfit in Hvt; injection Hvt as <-.
    destruct (Hmut l w eq_refl) as (Hnl & Hcl & Hig & Hsp & _).
    exists [mut_ref l (ty_of w); VMutLoan le (ty_of w)]; split; [constructor; constructor |].
    apply entry_mut; try assumption.
    + exact (no_ref_no_locs _ Hnr Hnl).
    + apply Hfresh; left; apply vcl_labels; left; reflexivity.
    + apply Hfresh; right; apply vcl_labels; left; reflexivity.
    + intros <-; apply (Hdisj le); apply vcl_labels; left; reflexivity.
  - inversion Hie as [| le ? _]; subst; inversion Hpo as [| l' ? _]; subst.
    rewrite Hfit in Hvt; injection Hvt as <-.
    destruct (Hshr l u0 eq_refl) as (vl & Hloan & Hty & Hcl & Hml & Hnb & Hig & Hsp).
    exists [shr_ref l u0; VShrLoan le (sym_of u0)]; split; [constructor; constructor |].
    apply (entry_shr _ _ _ _ _ _ _ _ _ _ _ _ _ _ vl); try assumption.
    + apply Hfresh; left; apply vcl_labels; left; reflexivity.
    + apply Hfresh; right; apply vcl_shr_loan; left; reflexivity.
    + intros <-; apply (Hdisj le); [apply vcl_labels; left; reflexivity | apply vcl_shr_loan; left; reflexivity].
Qed.

Lemma acl_two x e0 e1 : Sym.abs_contains_loc x [e0; e1] <-> val_contains_loc x e0 \/ val_contains_loc x e1.
Proof. rewrite acl_cons, acl_single; reflexivity. Qed.

Lemma acl_concat_single l r : Sym.abs_contains_loc l (concat [r]) <-> Sym.abs_contains_loc l r.
Proof. simpl; rewrite app_nil_r; reflexivity. Qed.

Lemma scl_abs_of l fr an A r ab :
  state_contains_loc l {| frames := fr; anons := an; abs := abs_of A ++ r ++ ab |} <->
  Sym.abs_contains_loc l A \/ Sym.abs_contains_loc l (concat r) \/ state_contains_loc l {| frames := fr; anons := an; abs := ab |}.
Proof.
  rewrite !scl_labels, !acl_labels; unfold state_vals, labels; simpl.
  rewrite !concat_app, !flat_map_app, !in_app_iff.
  replace (concat (abs_of A)) with A by (destruct A; simpl; [reflexivity | rewrite app_nil_r; reflexivity]).
  tauto.
Qed.

Lemma entry_ref lv rv X fr an ab dp t bc a_in a_ext bc' a_ext_in :
  dp_applies dp X (VBorrow t bc) ->
  Sym.proj_input_content bc a_in ->
  Sym.init_extern_content t (view_of bc) a_ext ->
  Sym.proj_output_content t (view_of bc) bc' a_ext_in ->
  content_fit t bc ->
  (forall q l w, vp_applies q bc (BMut l w) -> arg_ok w) ->
  (forall l u, In (shr_ref l u) a_in -> loan_ok fr an ab l u) ->
  (forall l, Sym.abs_contains_loc l a_ext \/ Sym.abs_contains_loc l a_ext_in -> ~ state_contains_loc l (top lv X rv fr an ab)) ->
  NoDup (labels a_ext) -> NoDup (labels a_ext_in) ->
  (forall l, Sym.abs_contains_loc l a_ext -> ~ Sym.abs_contains_loc l a_ext_in) ->
  exists a_reb, reborrow_abs a_in a_ext a_reb /\
    le_sharp (top lv X rv fr an ab)
      (top lv (val_set dp X (VBorrow t bc')) rv fr an (abs_of (a_ext ++ a_ext_in) ++ a_reb ++ ab)).
Proof.
  intros Hd Hpic Hiec Hpoc Hfit Hmut Hshr Hfresh Hnde Hndi Hdisj.
  destruct Hpic as [q b e Hpi | b0 b1 e0 e1 Hpi0 Hpi1]; simpl in *.
  - inversion Hiec as [t0 q0 k u b_e Hvt Hie |]; subst.
    inversion Hpoc as [t0 q0 k0 u' b'' loan Hvt' Hpo |]; subst.
    rewrite Hvt in Hvt'; injection Hvt' as <-.
    destruct Hfit as [Hfits _].
    destruct (entry_one lv rv X fr an ab dp t (SingleBorrow q b) q b e u b_e b'' loan Hd (EntrySingle _ _) Hfits Hvt Hpi Hie Hpo)
      as (r & Hr & Hle).
    + intros l w ->; exact (Hmut q l w (EntrySingle _ _)).
    + intros l u0 ->; apply Hshr; inversion Hpi; subst; left; reflexivity.
    + intros l Hl; apply Hfresh; rewrite !acl_single; exact Hl.
    + intros l Hl Hl'; apply (Hdisj l); apply acl_single; assumption.
    + exists [r]; split; [exact Hr |].
      replace (SingleBorrow q b'') with (content_upd q (fun _ => b'') (SingleBorrow q b)) by (simpl; rewrite vp_eqb_refl; reflexivity).
      exact Hle.
  - inversion Hiec as [| t0 t1 k0 k1 b_e0 b_e1 Hie0 Hie1 Hdis_e]; subst.
    inversion Hpoc as [| t0' t1' k0' k1' b0' b1' loan0 loan1 Hpo0 Hpo1 Hdis_o]; subst.
    destruct Hfit as (Hfit0 & Hfit1 & _ & _).
    destruct (ext_entry_label _ _ _ Hie0) as [le0 Hx0]; destruct (ext_entry_label _ _ _ Hie1) as [le1 Hx1].
    destruct (out_entry_label _ _ _ _ Hpo0) as (l0' & Hloan0 & Hb0').
    destruct (out_entry_label _ _ _ _ Hpo1) as (l1' & Hloan1 & Hb1').
    set (x0 := VBorrow t0 (SingleBorrow VPEpsilon b_e0)) in *; set (x1 := VBorrow t1 (SingleBorrow VPEpsilon b_e1)) in *.
    assert (Hfr : forall l, l = le0 \/ l = le1 \/ l = l0' \/ l = l1' -> ~ state_contains_loc l (top lv X rv fr an ab)).
    { intros l H; apply Hfresh; rewrite !acl_two, Hx0, Hx1, Hloan0, Hloan1; tauto. }
    assert (Hne : le0 <> le1 /\ le0 <> l0' /\ le0 <> l1' /\ le1 <> l0' /\ le1 <> l1' /\ l0' <> l1').
    { repeat split; intros <-.
      - apply (Hdis_e le0); apply acl_single; [apply Hx0 | apply Hx1]; reflexivity.
      - apply (Hdisj le0); apply acl_two; [left; apply Hx0 | left; apply Hloan0]; reflexivity.
      - apply (Hdisj le0); apply acl_two; [left; apply Hx0 | right; apply Hloan1]; reflexivity.
      - apply (Hdisj le1); apply acl_two; [right; apply Hx1 | left; apply Hloan0]; reflexivity.
      - apply (Hdisj le1); apply acl_two; [right; apply Hx1 | right; apply Hloan1]; reflexivity.
      - apply (Hdis_o l0'); apply acl_single; [apply Hloan0 | apply Hloan1]; reflexivity. }
    destruct Hne as (N01 & N00' & N01' & N10' & N11' & N0'1').
    destruct (entry_one lv rv X fr an ab dp (TPair t0 t1) (DoubleBorrow b0 b1) VP0 b0 e0 t0 b_e0 b0' loan0 Hd (EntryDouble0 _ _) Hfit0 eq_refl Hpi0 Hie0 Hpo0)
      as (r0 & Hr0 & Hle0).
    + intros l w ->; exact (Hmut VP0 l w (EntryDouble0 _ _)).
    + intros l u0 ->; apply Hshr; inversion Hpi0; subst; left; reflexivity.
    + intros l Hl; apply Hfr; fold x0 in Hl; rewrite Hx0, Hloan0 in Hl; tauto.
    + intros l Hl Hl'; fold x0 in Hl; rewrite Hx0 in Hl; rewrite Hloan0 in Hl'; congruence.
    + simpl in Hle0; fold x0 in Hle0.
      set (X1 := val_set dp X (VBorrow (TPair t0 t1) (DoubleBorrow b0' b1))).
      assert (Hd1 : dp_applies dp X1 (VBorrow (TPair t0 t1) (DoubleBorrow b0' b1)))
        by exact (val_map_applies _ _ _ (fun _ => VBorrow (TPair t0 t1) (DoubleBorrow b0' b1)) Hd).
      assert (Hty1 : ty_of (VBorrow (TPair t0 t1) (DoubleBorrow b0' b1)) = ty_of (VBorrow (TPair t0 t1) (DoubleBorrow b0 b1)))
        by (simpl; rewrite (SymSem.proj_output_entry_mode _ _ _ _ Hpo0); reflexivity).
      assert (HX1 : forall l, val_contains_loc l X1 -> val_contains_loc l X \/ l = l0').
      { intros l Hl; destruct (vcl_set _ _ _ _ _ Hd Hty1 Hl) as [H | H]; [left; exact H |].
        apply vcl_double in H as [H | H]; [right; apply Hb0'; exact H |].
        left; exact (sub_loc _ _ _ _ Hd (entry_contains_in _ _ _ _ _ (EntryDouble1 _ _) H)). }
      destruct (entry_one lv rv X1 fr an ([x0; loan0] :: r0 :: ab) dp (TPair t0 t1) (DoubleBorrow b0' b1) VP1 b1 e1 t1 b_e1 b1' loan1 Hd1 (EntryDouble1 _ _) Hfit1 eq_refl Hpi1 Hie1 Hpo1)
        as (r1 & Hr1 & Hle1).
      * intros l w ->; exact (Hmut VP1 l w (EntryDouble1 _ _)).
      * intros l u0 ->; apply (loan_ok_abs_app _ _ [[x0; loan0]; r0]), Hshr; inversion Hpi1; subst; right; left; reflexivity.
      * intros l Hl; fold x1 in Hl; rewrite Hx1, Hloan1 in Hl.
        assert (Hl' : ~ state_contains_loc l (top lv X rv fr an ab)) by (apply Hfr; tauto).
        rewrite scl_top in Hl'; rewrite scl_top, !scl_abs_cons.
        intros [C | [C | [C | [C | [C | C]]]]]; try (apply Hl'; tauto).
        -- destruct (HX1 l C) as [C' | C']; [apply Hl'; tauto | destruct Hl as [-> | ->]; congruence].
        -- rewrite acl_two, Hx0, Hloan0 in C; destruct Hl as [-> | ->]; destruct C; congruence.
        -- destruct (reborrow_abs_labels _ _ _ Hr0 l (proj2 (acl_concat_single _ _) C)) as [C' | C']; apply acl_single in C'.
           ++ apply Hl'; right; left; exact (sub_loc _ _ _ _ Hd (entry_contains_in _ _ _ _ _ (EntryDouble0 _ _) (in_entry_label _ _ _ Hpi0 C'))).
           ++ apply Hx0 in C'; destruct Hl as [-> | ->]; congruence.
      * intros l Hl Hl'; fold x1 in Hl; rewrite Hx1 in Hl; rewrite Hloan1 in Hl'; congruence.
      * simpl in Hle1; fold x1 in Hle1; unfold X1 in Hle1; rewrite val_set_set in Hle1.
        exists [r0; r1]; split; [exact (reborrow_abs_app _ _ _ _ _ _ Hr0 Hr1) |].
        eapply rt_trans; [exact Hle0 |].
        eapply rt_trans; [exact Hle1 |].
        apply (abs_heads_join _ _ [x0; loan0] [x1; loan1] [x0; x1; loan0; loan1] [r0] [r1] ab).
        apply perm_skip, perm_swap.
Qed.

Lemma entry_reborrow v a_in :
  Sym.proj_input v a_in ->
  forall tv a_ext a_ext_in v',
  Sym.init_extern tv a_ext -> Sym.proj_output tv v' a_ext_in ->
  arg_ok v -> ty_of v = tv ->
  forall lv rv X fr an ab dp,
  dp_applies dp X v ->
  (forall l u, In (shr_ref l u) a_in -> loan_ok fr an ab l u) ->
  (forall l, Sym.abs_contains_loc l a_ext \/ Sym.abs_contains_loc l a_ext_in -> ~ state_contains_loc l (top lv X rv fr an ab)) ->
  NoDup (labels a_ext) -> NoDup (labels a_ext_in) ->
  (forall l, Sym.abs_contains_loc l a_ext -> ~ Sym.abs_contains_loc l a_ext_in) ->
  exists a_reb, reborrow_abs a_in a_ext a_reb /\
    le_sharp (top lv X rv fr an ab) (top lv (val_set dp X v') rv fr an (abs_of (a_ext ++ a_ext_in) ++ a_reb ++ ab)).
Proof.
  induction 1 as [v Hnoref | v0 v1 a0 a1 Href Hpi0 IH0 Hpi1 IH1 | t bc a Hpic];
    intros tv a_ext a_ext_in v' Hie Hpo Hok Hty lv rv X fr an ab dp Hd Hshr Hfresh Hnde Hndi Hdisj;
    subst tv; cbn [ty_of] in *.
  -     rewrite (init_extern_noref _ _ Hie Hnoref).
    destruct (proj_output_noref _ _ _ Hpo Hnoref) as [-> ->].
    exists []; split; [constructor |]; simpl.
    destruct Hok as (Hnl & Hcl & Hig & Hsp & _).
    exact (symbolize_tree v (arg_fp dp) _ (fp_applies_top _ _ _ _ _ _ _ _ Hd) (no_ref_no_locs _ Hnoref Hnl) Hcl Hig Hsp).
  - destruct (init_extern_pair _ _ _ Href Hie) as (e0 & e1 & -> & Hie0 & Hie1 & Hdis_e).
    destruct (proj_output_pair _ _ _ _ Href Hpo) as (v0' & v1' & i0 & i1 & -> & -> & Hpo0 & Hpo1 & Hdis_o).
    pose proof (eq_refl (ty_of v0)) as Hty0; pose proof (eq_refl (ty_of v1)) as Hty1.
    pose proof (SymSem.proj_output_ty _ _ _ Hpo0) as Hty0'; pose proof (SymSem.proj_output_ty _ _ _ Hpo1) as Hty1'.
    assert (Hd0 : dp_applies (dp ++ [PiProj 0]) X v0) by exact (dp_applies_app _ _ _ _ _ Hd (DPPair0 _ _ _ _ (DPNil _))).
    set (X0 := val_set dp X (VPair v0' v1)).
    assert (E0 : val_set (dp ++ [PiProj 0]) X v0' = X0) by (unfold X0; rewrite (val_set_nest _ _ _ _ _ Hd); reflexivity).
    assert (HdX0 : dp_applies dp X0 (VPair v0' v1)) by exact (val_map_applies _ _ _ (fun _ => VPair v0' v1) Hd).
    assert (Hd1 : dp_applies (dp ++ [PiProj 1]) X0 v1) by exact (dp_applies_app _ _ _ _ _ HdX0 (DPPair1 _ _ _ _ (DPNil _))).
    assert (E1 : val_set (dp ++ [PiProj 1]) X0 v1' = val_set dp X (VPair v0' v1'))
      by (rewrite (val_set_nest _ _ _ _ _ HdX0); unfold X0; rewrite val_set_set; reflexivity).
    rewrite labels_app in Hnde, Hndi.
    assert (Hfr : forall l, Sym.abs_contains_loc l e0 \/ Sym.abs_contains_loc l i0 \/ Sym.abs_contains_loc l e1 \/ Sym.abs_contains_loc l i1 ->
                            ~ state_contains_loc l (top lv X rv fr an ab)).
    { intros l Hl; apply Hfresh; rewrite !acl_app; tauto. }
    destruct (IH0 (ty_of v0) e0 i0 v0' Hie0 Hpo0 (arg_ok_sub _ _ _ (DPPair0 _ _ _ _ (DPNil _)) Hok) Hty0 lv rv X fr an ab (dp ++ [PiProj 0]) Hd0)
      as (r0 & Hr0 & Hle0).
    + intros l u Hin; apply Hshr; apply in_or_app; left; exact Hin.
    + intros l Hl; apply Hfr; tauto.
    + exact (NoDup_app_remove_r _ _ Hnde).
    + exact (NoDup_app_remove_r _ _ Hndi).
    + intros l Hl Hl'; apply (Hdisj l); apply acl_app; auto.
    + rewrite E0 in Hle0.
      destruct (IH1 (ty_of v1) e1 i1 v1' Hie1 Hpo1 (arg_ok_sub _ _ _ (DPPair1 _ _ _ _ (DPNil _)) Hok) Hty1 lv rv X0 fr an
                  (abs_of (e0 ++ i0) ++ r0 ++ ab) (dp ++ [PiProj 1]) Hd1)
        as (r1 & Hr1 & Hle1).
      * intros l u Hin; rewrite app_assoc; apply loan_ok_abs_app, Hshr; apply in_or_app; right; exact Hin.
      * intros l Hl C.
        assert (Hl0 : ~ state_contains_loc l (top lv X rv fr an ab)) by (apply Hfr; tauto).
        assert (He0 : ~ Sym.abs_contains_loc l e0).
        { intro C0; destruct Hl as [Hl | Hl].
          - exact (NoDup_app_disjoint _ _ Hnde l (proj1 (acl_labels _ _) C0) (proj1 (acl_labels _ _) Hl)).
          - apply (Hdisj l); apply acl_app; auto. }
        assert (Hi0 : ~ Sym.abs_contains_loc l i0).
        { intro C0; destruct Hl as [Hl | Hl].
          - apply (Hdisj l); apply acl_app; auto.
          - exact (NoDup_app_disjoint _ _ Hndi l (proj1 (acl_labels _ _) C0) (proj1 (acl_labels _ _) Hl)). }
        rewrite scl_top in Hl0; rewrite scl_top, scl_abs_of in C.
        destruct C as [C | [C | [C | [C | [C | C]]]]]; try (apply Hl0; tauto).
        -- assert (Hty : ty_of (VPair v0' v1) = ty_of (VPair v0 v1)) by (simpl; congruence).
           destruct (vcl_set _ _ _ _ _ Hd Hty C) as [C' | C']; [apply Hl0; tauto |].
           apply vcl_pair in C' as [C' | C'].
           ++ exact (Hi0 (proj_output_labels _ _ _ Hpo0 _ C')).
           ++ apply Hl0; right; left; exact (sub_loc _ _ _ _ Hd (proj2 (vcl_pair _ _ _) (or_intror C'))).
        -- apply acl_app in C as [C | C]; [exact (He0 C) | exact (Hi0 C)].
        -- destruct (reborrow_abs_labels _ _ _ Hr0 l C) as [C' | C']; [| exact (He0 C')].
           apply Hl0; right; left; exact (sub_loc _ _ _ _ Hd0 (proj_input_labels _ _ Hpi0 _ C')).
      * exact (NoDup_app_remove_l _ _ Hnde).
      * exact (NoDup_app_remove_l _ _ Hndi).
      * intros l Hl Hl'; apply (Hdisj l); apply acl_app; auto.
      * rewrite E1 in Hle1.
        exists (r0 ++ r1); split; [exact (reborrow_abs_app _ _ _ _ _ _ Hr0 Hr1) |].
        eapply rt_trans; [exact Hle0 |].
        eapply rt_trans; [exact Hle1 |].
        apply abs_heads_join.
        rewrite <- !app_assoc; apply Permutation_app_head.
        rewrite !app_assoc; apply Permutation_app_tail; apply Permutation_app_comm.
  - inversion Hie as [? Hc | | t' V a_ext' Hiec]; subst; [discriminate Hc |].
    inversion Hpo as [? Hc | | t' V bc' a' Hpoc]; subst; [discriminate Hc |].
    apply (entry_ref lv rv X fr an ab dp t bc a a_ext bc' a_ext_in Hd Hpic Hiec Hpoc (proj2 (proj2 (proj2 (proj2 Hok))))); try assumption.
    intros q l w He; exact (arg_ok_sub _ _ _ (DPUnbor _ _ _ _ _ _ _ He (DPNil _)) Hok).
Qed.

(** * Framing the callee's states against the caller's *)

Lemma val_eps_label l w : val_contains_loc l w <-> exists e, In e (val_eps w) /\ ep_label e = l.
Proof.
  rewrite vcl_labels; unfold val_labels; rewrite in_map_iff; split; intros (e & H1 & H2); exists e; auto.
Qed.

Lemma framable_of_eps g o :
  (forall l, state_contains_loc l o -> state_contains_loc l g ->
     exists k, (forall e, In e (state_eps o) -> ep_label e = l -> e = EEntry k l) /\
               (forall e, In e (state_eps g) -> ep_label e = l -> e = ELoan k l)) ->
  framable g o.
Proof.
  intros H l Ho Hg; destruct (H l Ho Hg) as (k & Hl & Hr).
  destruct k; [left | right]; (split; [split; [| split] | split; [| split]]); intro C;
    first [apply eps_shr_bor in C | apply eps_mut_bor in C | apply eps_mut_loan in C | apply eps_shr_loan in C];
    first [pose proof (Hl _ C eq_refl) as E | pose proof (Hr _ C eq_refl) as E]; discriminate E.
Qed.

Lemma ext_elem_eps x :
  ext_elem x -> exists k le, val_eps x = [EEntry k le] /\ forall l, val_contains_loc l x <-> l = le.
Proof.
  intros (u & le & [-> | ->]); [exists TMut, le | exists TShr, le]; split; try reflexivity;
    intro l; rewrite vcl_labels; simpl; split; intros [E | []] || intros ->; auto.
Qed.

Lemma scl_local l F A :
  state_contains_loc l {| frames := [F]; anons := []; abs := [A] |} <->
  val_contains_loc l (locv F) \/ val_contains_loc l (inv F) \/ val_contains_loc l (retv F) \/ Sym.abs_contains_loc l A.
Proof.
  rewrite scl_labels, !vcl_labels, acl_labels; unfold state_vals, labels; simpl.
  rewrite !app_nil_r, !in_app_iff; tauto.
Qed.

Lemma framable_ext a_in a_ext a_reb F Z fr an ab :
  reborrow_abs a_in a_ext a_reb ->
  (forall x, In x a_ext -> ext_elem x) -> NoDup (labels a_ext) ->
  (forall l, Sym.abs_contains_loc l a_in -> ~ state_contains_loc l {| frames := [F]; anons := []; abs := [a_ext ++ Z] |}) ->
  (forall l, state_contains_loc l {| frames := [F]; anons := []; abs := [a_ext ++ Z] |} ->
             ~ state_contains_loc l {| frames := fr; anons := an; abs := ab |}) ->
  (forall l, Sym.abs_contains_loc l a_ext ->
             ~ (val_contains_loc l (locv F) \/ val_contains_loc l (inv F) \/ val_contains_loc l (retv F) \/ Sym.abs_contains_loc l Z)) ->
  framable {| frames := fr; anons := an; abs := a_reb ++ ab |} {| frames := [F]; anons := []; abs := [a_ext ++ Z] |}.
Proof.
  intros Hreb Hshape Hnd Hain Hloc Hext.
  apply framable_of_eps; intros l Hl Hg.
  pose proof (Hloc l Hl) as Hlo.
  apply scl_abs_app in Hg as [Hg | Hg]; [| contradiction].
  destruct (reborrow_abs_labels _ _ _ Hreb l Hg) as [Hin | (x & Hx & Hlx)]; [exfalso; exact (Hain l Hin Hl) |].
  destruct (ext_elem_eps x (Hshape x Hx)) as (k & le & Ex & Hlab).
  apply Hlab in Hlx; subst l.
  assert (Hxle : val_contains_loc le x) by (apply Hlab; reflexivity).
  exists k; split.
  - intros e He Hlab'.
    unfold state_eps in He; apply in_flat_map in He as (w & Hw & Hew).
    assert (Hvw : val_contains_loc le w) by (apply val_eps_label; exists e; split; assumption).
    unfold state_vals in Hw; simpl in Hw; rewrite !app_nil_r in Hw.
    destruct Hw as [<- | [<- | [<- | Hw]]]; try (exfalso; apply (Hext le (ex_intro _ x (conj Hx Hxle))); tauto).
    apply in_app_or in Hw as [Hw | Hw].
    + rewrite (labels_nodup_unique _ _ _ _ Hnd Hw Hx Hvw Hxle), Ex in Hew.
      destruct Hew as [<- | []]; reflexivity.
    + exfalso; apply (Hext le (ex_intro _ x (conj Hx Hxle))); right; right; right; exists w; split; assumption.
  - intros e He Hlab'.
    unfold state_eps in He; apply in_flat_map in He as (w & Hw & Hew).
    assert (Hvw : val_contains_loc le w) by (apply val_eps_label; exists e; split; assumption).
    assert (Hw' : In w (concat a_reb) \/ In w (state_vals {| frames := fr; anons := an; abs := ab |})).
    { unfold state_vals in *; simpl in *; rewrite concat_app, !in_app_iff in *; tauto. }
    destruct Hw' as [Hw' | Hw']; [| exfalso; exact (Hlo (contains_loc_vals _ _ _ Hw' Hvw))].
    destruct (reborrow_abs_eps _ _ _ Hreb e (proj2 (in_flat_map _ _ _) (ex_intro _ w (conj Hw' Hew))))
      as [(k' & l0 & -> & Hin) | (k' & l0 & -> & Hin)]; simpl in Hlab'; subst l0.
    + exfalso; apply (Hain le); [| exact Hl].
      apply in_flat_map in Hin as (y & Hy & Hey); exists y; split; [exact Hy |].
      apply val_eps_label; exists (EEntry k' le); split; [exact Hey | reflexivity].
    + apply in_flat_map in Hin as (y & Hy & Hey).
      assert (Hvy : val_contains_loc le y) by (apply val_eps_label; exists (EEntry k' le); split; [exact Hey | reflexivity]).
      rewrite (labels_nodup_unique _ _ _ _ Hnd Hy Hx Hvy Hxle), Ex in Hey.
      destruct Hey as [E | []]; injection E as <-; reflexivity.
Qed.

(** * The call *)

Lemma proj_input_shr_entry v a l u :
  Sym.proj_input v a -> In (shr_ref l u) a ->
  contains_ref u = false /\ exists dp t' bc q, dp_applies dp v (VBorrow t' bc) /\ vp_applies q bc (BShared l u).
Proof.
  induction 1 as [v _ | v0 v1 a0 a1 _ _ IH0 _ IH1 | t bc a Hc]; intro Hin.
  - destruct Hin.
  - apply in_app_or in Hin as [Hin | Hin]; [destruct (IH0 Hin) as (Hr & dp & t' & bc & q & Hd & He) | destruct (IH1 Hin) as (Hr & dp & t' & bc & q & Hd & He)];
      split; try exact Hr; [exists (PiProj 0 :: dp) | exists (PiProj 1 :: dp)]; exists t', bc, q; split; try exact He; constructor; exact Hd.
  - assert (Hent : forall q b e, vp_applies q bc b -> Sym.proj_input_entry b e -> e = shr_ref l u ->
              contains_ref u = false /\ exists dp t' bc' q', dp_applies dp (VBorrow t bc) (VBorrow t' bc') /\ vp_applies q' bc' (BShared l u)).
    { intros q b e He Hpi E; destruct Hpi as [l0 w Hr | l0 u0 Hr]; [discriminate E |].
      injection E as <- <-; split; [exact Hr | exists [], t, bc, q; split; [constructor | exact He]]. }
    destruct Hc as [q b e Hb | b0 b1 e0 e1 Hb0 Hb1].
    + destruct Hin as [E | []]; exact (Hent _ _ _ (EntrySingle _ _) Hb E).
    + destruct Hin as [E | [E | []]]; [exact (Hent _ _ _ (EntryDouble0 _ _) Hb0 E) | exact (Hent _ _ _ (EntryDouble1 _ _) Hb1 E)].
Qed.

Lemma arg_loan_ok lv rv v fr an ab Γ a_in l u vl :
  labels_typed Γ (top lv v rv fr an ab) -> bots_plain (top lv v rv fr an ab) -> loans_wf (top lv v rv fr an ab) ->
  ignored_wf (top lv v rv fr an ab) -> sym_pair_free (top lv v rv fr an ab) ->
  Sym.proj_input v a_in -> In (shr_ref l u) a_in ->
  state_contains (VShrLoan l vl) {| frames := fr; anons := an; abs := ab |} ->
  loan_ok fr an ab l u.
Proof.
  intros HΓ Hbp Hlw Hig Hsp Hpi Hin Hc.
  destruct (proj_input_shr_entry _ _ _ _ Hpi Hin) as (Hr & dp & t' & bc & q & Hd & He).
  pose proof (state_contains_top _ lv v rv _ _ _ Hc) as [fp Hf].
  exists vl; split; [exact Hc |]; split.
  - pose proof (fp_applies_typed _ _ _ _ Hf HΓ) as [Ht _].
    pose proof (fp_applies_typed _ _ _ _ (fp_applies_top lv v rv fr an ab _ _ Hd) HΓ) as Hb.
    pose proof (content_typed_entry _ _ _ _ Hb He) as Hu; simpl in Hu; congruence.
  - split; [| split; [| split; [| split]]].
    + exact (bp_loan _ _ (fp_applies_bp _ _ _ Hf (proj1 (bots_plain_sall _) Hbp))).
    + exact (proj1 (lw_root _ _ (fp_applies_lw _ _ _ Hf (proj1 (loans_wf_sall _) Hlw)))).
    + apply no_ref_no_borrows.
      pose proof (fp_applies_typed _ _ _ _ Hf HΓ) as [Ht _].
      pose proof (fp_applies_typed _ _ _ _ (fp_applies_top lv v rv fr an ab _ _ Hd) HΓ) as Hb.
      pose proof (content_typed_entry _ _ _ _ Hb He) as Hu; simpl in Hu; rewrite <- Ht, Hu; exact Hr.
    + exact (fp_ig_loan _ _ _ _ Hf (proj1 (ignored_wf_spos _) Hig)).
    + exact (nob_sub _ _ _ _ (DPUnloan _ _ l _ (DPNil _))
               (fp_applies_nob sym_pair _ _ _ Hf (proj1 (sym_pair_free_snob _) Hsp))).
Qed.

Lemma op_evals_arg o op v o' : op_evals o op v o' -> no_loans v /\ clean v.
Proof.
  induction 1 as [o o' p v _ Hnb Hnl | o0 o1 o2 op0 op1 v0 v1 _ [[Hm0 Hs0] Hc0] _ [[Hm1 Hs1] Hc1]
                 | o o' op v t _ [[Hm Hs] Hc] | o o' op v t _ [[Hm Hs] Hc] | o].
  - split; [exact Hnl | apply no_bottoms_clean; exact Hnb].
  - split; [| exact (clean_pair _ _ Hc0 Hc1)].
    split; intros (dp & l & x & Hd); inversion Hd; subst;
      first [apply Hm0; eexists _, _, _; eassumption | apply Hs0; eexists _, _, _; eassumption
            | apply Hm1; eexists _, _, _; eassumption | apply Hs1; eexists _, _, _; eassumption].
  - split; [| exact (clean_left _ _ Hc)].
    split; intros (dp & l & x & Hd); inversion Hd; subst; [apply Hm | apply Hs]; eexists _, _, _; eassumption.
  - split; [| exact (clean_right _ _ Hc)].
    split; intros (dp & l & x & Hd); inversion Hd; subst; [apply Hm | apply Hs]; eexists _, _, _; eassumption.
  - split; [split; intros (dp & l & x & Hd); inversion Hd | apply clean_leaf; [exact I | discriminate]].
Qed.

Lemma arg_ok_of_wf lv rv v fr an ab :
  ignored_wf (top lv v rv fr an ab) -> sym_pair_free (top lv v rv fr an ab) -> refs_fit (top lv v rv fr an ab) ->
  no_loans v -> clean v -> arg_ok v.
Proof.
  intros Hig Hsp Hfit Hnl Hcl.
  assert (Hin : In v (state_vals (top lv v rv fr an ab))) by (right; left; reflexivity).
  split; [exact Hnl |]; split; [exact Hcl |]; split; [| split].
  - apply no_ignored_nob, (proj1 Hig); right; left; reflexivity.
  - apply no_sym_pair_nob, Hsp; exact Hin.
  - exact (Hfit _ Hin).
Qed.

Lemma call_reborrows_loans o0 v inty localty retty a_ext a_ext_in a_out a_in v' vout :
  state_wf {| frames := {| locv := bot_of localty; inv := v; retv := bot_of retty |} :: frames (sharp_to_combined o0);
              anons := anons (sharp_to_combined o0); abs := abs (sharp_to_combined o0) |} ->
  no_loans v -> clean v ->
  val_ty v inty ->
  Sym.init_extern inty a_ext ->
  Sym.proj_output inty v' a_ext_in ->
  Sym.proj_output retty vout a_out ->
  Sym.proj_input v a_in ->
  (forall l, Sym.abs_contains_loc l a_ext -> ~ (val_contains_loc l v' \/ Sym.abs_contains_loc l a_ext_in)) ->
  (forall l, Sym.abs_contains_loc l a_ext -> ~ (val_contains_loc l vout \/ Sym.abs_contains_loc l a_out)) ->
  (forall l, Sym.abs_contains_loc l a_ext \/ val_contains_loc l v' \/ Sym.abs_contains_loc l a_ext_in \/
             val_contains_loc l vout \/ Sym.abs_contains_loc l a_out ->
     ~ state_contains_loc l (sharp_to_combined o0) /\ ~ val_contains_loc l v) ->
  (forall l u, In (shr_ref l u) a_in -> exists vl, state_contains (VShrLoan l vl) (sharp_to_combined o0)) ->
  exists o_f,
    framable o_f {| frames := [{| locv := bot_of localty; inv := v'; retv := bot_of retty |}];
                    anons := []; abs := [a_ext ++ a_ext_in] |} /\
    framable o_f {| frames := [{| locv := bot_of localty; inv := bot_of inty; retv := vout |}];
                    anons := []; abs := [a_ext ++ a_out] |} /\
    le_sharp {| frames := {| locv := bot_of localty; inv := v; retv := bot_of retty |} :: frames (sharp_to_combined o0);
                anons := anons (sharp_to_combined o0); abs := abs (sharp_to_combined o0) |}
             (join o_f {| frames := [{| locv := bot_of localty; inv := v'; retv := bot_of retty |}];
                          anons := []; abs := [a_ext ++ a_ext_in] |}) /\
    le_sharp (join o_f {| frames := [{| locv := bot_of localty; inv := bot_of inty; retv := vout |}];
                          anons := []; abs := [a_ext ++ a_out] |})
             {| frames := {| locv := bot_of localty; inv := bot_of inty; retv := vout |} :: frames (sharp_to_combined o0);
                anons := anons (sharp_to_combined o0); abs := (a_in ++ a_out) :: abs (sharp_to_combined o0) |} /\
    forall l, state_contains_loc l o_f ->
      state_contains_loc l (sharp_to_combined o0) \/ val_contains_loc l v \/ Sym.abs_contains_loc l a_ext.
Proof.
  intros Hwf Hnl Hcl Hty Hie Hpo Hpor Hpi Hfe_in Hfe_fin Hfresh Hshr.
  destruct o0 as [[lv0 in0 rv0] an0 ab0]; simpl in *.
  set (F0 := {| locv := lv0; inv := in0; retv := rv0 |}) in *.
  pose proof (init_extern_nodup _ _ Hie) as Hnde.
  pose proof (proj_output_nodup _ _ _ Hpo) as Hndi.
  pose proof (init_extern_shape _ _ Hie) as Hshape.
  assert (Hain : forall l, Sym.abs_contains_loc l a_in -> val_contains_loc l v) by exact (proj_input_labels _ _ Hpi).
  assert (HO0 : forall l, Sym.abs_contains_loc l a_ext \/ val_contains_loc l v' \/ Sym.abs_contains_loc l a_ext_in \/
                          val_contains_loc l vout \/ Sym.abs_contains_loc l a_out ->
                          ~ state_contains_loc l {| frames := [F0]; anons := an0; abs := ab0 |})
    by (intros l Hl; exact (proj1 (Hfresh l Hl))).
  assert (Hv : forall l, Sym.abs_contains_loc l a_ext \/ val_contains_loc l v' \/ Sym.abs_contains_loc l a_ext_in \/
                         val_contains_loc l vout \/ Sym.abs_contains_loc l a_out -> ~ val_contains_loc l v)
    by (intros l Hl; exact (proj2 (Hfresh l Hl))).
  change (state_wf (top (bot_of localty) v (bot_of retty) [F0] an0 ab0)) in Hwf.
  destruct (entry_reborrow v a_in Hpi inty a_ext a_ext_in v' Hie Hpo (arg_ok_of_wf _ _ _ _ _ _ (wf_ignored _ Hwf) (wf_sym _ Hwf) (wf_refs_fit _ Hwf) Hnl Hcl) Hty
              (bot_of localty) (bot_of retty) v [F0] an0 ab0 [] (DPNil _))
    as (a_reb & Hreb & Hle).
  { intros l u Hin; destruct (Hshr l u Hin) as [vl Hc]; destruct (wf_labels_typed _ Hwf) as [Γ HΓ].
    exact (arg_loan_ok _ _ _ _ _ _ _ _ _ _ _ HΓ (wf_bots _ Hwf) (wf_loans _ Hwf) (wf_ignored _ Hwf) (wf_sym _ Hwf) Hpi Hin Hc). }
  { intros l Hl; rewrite scl_top; intros [C | [C | [C | C]]];
      [exact (bot_of_no_locs _ _ C) | apply (Hv l); tauto | exact (bot_of_no_locs _ _ C) | apply (HO0 l); tauto]. }
  { exact Hnde. }
  { exact Hndi. }
  { intros l Hl Hl'; exact (Hfe_in l Hl (or_intror Hl')). }
  simpl in Hle.
  exists {| frames := [F0]; anons := an0; abs := a_reb ++ ab0 |}.
  split; [| split; [| split; [| split]]].
  - apply (framable_ext a_in a_ext a_reb _ a_ext_in [F0] an0 ab0 Hreb Hshape Hnde).
    + intros l Hl Hl'; apply scl_local in Hl'; simpl in Hl'.
      destruct Hl' as [C | [C | [C | C]]]; [exact (bot_of_no_locs _ _ C) | | exact (bot_of_no_locs _ _ C) |];
        [apply (Hv l); [tauto | exact (Hain l Hl)] | apply acl_app in C as [C | C]; apply (Hv l); [tauto | exact (Hain l Hl) | tauto | exact (Hain l Hl)]].
    + intros l Hl; apply scl_local in Hl; simpl in Hl.
      destruct Hl as [C | [C | [C | C]]]; [exact (False_ind _ (bot_of_no_locs _ _ C)) | apply HO0; tauto | exact (False_ind _ (bot_of_no_locs _ _ C)) |].
      apply acl_app in C as [C | C]; apply HO0; tauto.
    + intros l Hl; simpl; intros [C | [C | [C | C]]]; [exact (bot_of_no_locs _ _ C) | | exact (bot_of_no_locs _ _ C) |];
        apply (Hfe_in l Hl); auto.
  - apply (framable_ext a_in a_ext a_reb _ a_out [F0] an0 ab0 Hreb Hshape Hnde).
    + intros l Hl Hl'; apply scl_local in Hl'; simpl in Hl'.
      destruct Hl' as [C | [C | [C | C]]]; [exact (bot_of_no_locs _ _ C) | exact (bot_of_no_locs _ _ C) | |];
        [apply (Hv l); [tauto | exact (Hain l Hl)] | apply acl_app in C as [C | C]; apply (Hv l); [tauto | exact (Hain l Hl) | tauto | exact (Hain l Hl)]].
    + intros l Hl; apply scl_local in Hl; simpl in Hl.
      destruct Hl as [C | [C | [C | C]]]; [exact (False_ind _ (bot_of_no_locs _ _ C)) | exact (False_ind _ (bot_of_no_locs _ _ C)) | apply HO0; tauto |].
      apply acl_app in C as [C | C]; apply HO0; tauto.
    + intros l Hl; simpl; intros [C | [C | [C | C]]]; [exact (bot_of_no_locs _ _ C) | exact (bot_of_no_locs _ _ C) | |];
        apply (Hfe_fin l Hl); auto.
  - change (le_sharp (top (bot_of localty) v (bot_of retty) [F0] an0 ab0)
                     (top (bot_of localty) v' (bot_of retty) [F0] an0 ((a_ext ++ a_ext_in) :: a_reb ++ ab0))).
    destruct (a_ext ++ a_ext_in) as [| e A] eqn:EA; simpl in Hle; [| exact Hle].
    eapply rt_trans; [exact Hle | apply rt_step, LeEmptyAbs].
  - change (le_sharp {| frames := [{| locv := bot_of localty; inv := bot_of inty; retv := vout |}; F0]; anons := an0;
                        abs := (a_ext ++ a_out) :: a_reb ++ ab0 |}
                     {| frames := [{| locv := bot_of localty; inv := bot_of inty; retv := vout |}; F0]; anons := an0;
                        abs := (a_in ++ a_out) :: ab0 |}).
    apply (exit_merge _ _ _ Hreb _ _ _ _ Hnde).
    intros l Hl; rewrite scl_abs_cons, acl_app.
    change (state_contains_loc l {| frames := [{| locv := bot_of localty; inv := bot_of inty; retv := vout |}; F0]; anons := an0; abs := ab0 |})
      with (state_contains_loc l (top (bot_of localty) (bot_of inty) vout [F0] an0 ab0)).
    rewrite scl_top.
    intros [[C | C] | [C | [C | [C | C]]]].
    + exact (Hv l (or_introl Hl) (Hain l C)).
    + exact (Hfe_fin l Hl (or_intror C)).
    + exact (bot_of_no_locs _ _ C).
    + exact (bot_of_no_locs _ _ C).
    + exact (Hfe_fin l Hl (or_introl C)).
    + exact (HO0 l (or_introl Hl) C).
  - intros l Hl; apply scl_abs_app in Hl as [Hl | Hl]; [| left; exact Hl].
    destruct (reborrow_abs_labels _ _ _ Hreb l Hl) as [H | H]; [right; left; exact (Hain l H) | right; right; exact H].
Qed.
