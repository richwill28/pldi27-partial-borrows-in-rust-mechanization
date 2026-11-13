(*! Where the labels of an LLBC+ state come from after a write or an
    operand: from the state before it or from the value written. *)

From Stdlib Require Import List.
Require Import Mechanization.syntax.vanilla.Syntax Mechanization.semantics.common.operations.CommonOperations Mechanization.semantics.vanilla.common.operations.VanillaOperations.
Require Import Mechanization.semantics.vanilla.common.operations.VanillaOperations.
Require Import Mechanization.semantics.vanilla.symbolic.data.Values.
Require Import Mechanization.semantics.vanilla.combined.data.State Mechanization.semantics.vanilla.combined.PlusSemantics.
Require Import Mechanization.semantics.vanilla.combined.PlusSemantics.
Require Import Mechanization.proofs.vanilla.symbolic.operations.ValueOperations.
Require Import Mechanization.proofs.vanilla.combined.PlusSemantics.
Require Import Mechanization.proofs.vanilla.combined.FreshLabel.
Import ListNotations.

Lemma vcl_mut_bor x l a : val_contains_loc x (VMutBor l a) <-> x = l \/ val_contains_loc x a.
Proof.
  split.
  - inversion 1 as [? dp ? sv Hd Hb]; subst; inversion Hd; subst;
      [inversion Hb; subst; left; reflexivity | right; econstructor; eassumption].
  - intros [-> | Hl]; [apply vcl_here; apply IsMutBor |].
    inversion Hl as [? dp ? sv Hd Hb]; subst; econstructor; [apply DPUnbor |]; eassumption.
Qed.

Lemma val_updates_locs x dp v w v' :
  vanilla.symbolic.operations.ValueOperations.val_updates dp v w v' -> val_contains_loc x v' -> val_contains_loc x v \/ val_contains_loc x w.
Proof.
  induction 1 as [v w _ | v w v' t pi _ IH | v w v' t pi _ IH | v0 v1 w v0' pi _ IH | v0 v1 w v1' pi _ IH
                 | v w v' l pi _ IH | v w v' l pi _ IH]; intro Hc.
  - right; exact Hc.
  - apply vcl_left in Hc; destruct (IH Hc) as [H | H]; [left; apply vcl_left | right]; exact H.
  - apply vcl_right in Hc; destruct (IH Hc) as [H | H]; [left; apply vcl_right | right]; exact H.
  - apply vcl_pair in Hc as [Hc | Hc]; [destruct (IH Hc) as [H | H] |];
      [left; apply vcl_pair; left | right | left; apply vcl_pair; right]; exact H || exact Hc.
  - apply vcl_pair in Hc as [Hc | Hc]; [| destruct (IH Hc) as [H | H]];
      [left; apply vcl_pair; left | left; apply vcl_pair; right | right]; exact Hc || exact H.
  - apply vcl_shr_loan in Hc as [-> | Hc]; [left; apply vcl_shr_loan; left; reflexivity |].
    destruct (IH Hc) as [H | H]; [left; apply vcl_shr_loan; right | right]; exact H.
  - apply vcl_mut_bor in Hc as [-> | Hc]; [left; apply vcl_mut_bor; left; reflexivity |].
    destruct (IH Hc) as [H | H]; [left; apply vcl_mut_bor; right | right]; exact H.
Qed.

Lemma state_updates_locs x fp o w o' :
  state_updates fp o w o' -> state_contains_loc x o' -> state_contains_loc x o \/ val_contains_loc x w.
Proof.
  intros (b & b' & Hg & Hv & Hs) Hc.
  destruct (vals_contains_loc _ _ Hc) as [y [Hy Hx]].
  destruct (state_set_va_vals _ _ _ _ _ Hs Hy) as [-> | Hy'].
  - destruct (val_updates_locs _ _ _ _ _ Hv Hx) as [H | H]; [left | right; exact H].
    exact (contains_loc_vals _ _ _ (state_vals_complete _ _ _ Hg) H).
  - left; exact (contains_loc_vals _ _ _ Hy' Hx).
Qed.

Lemma fp_applies_locs x fp o v : fp_applies fp o v -> val_contains_loc x v -> state_contains_loc x o.
Proof.
  intros [b [Hg Hd]] Hx; inversion Hx as [? dp ? sv Hd' Hb]; subst.
  refine (SCL x (fst fp, snd fp ++ dp) sv o _ Hb).
  exists b; split; [exact Hg | exact (dp_applies_app _ _ _ _ _ Hd Hd')].
Qed.

Lemma unit_has_no_locs : val_has_no_locs VUnit.
Proof. intros x Hx; inversion Hx as [? dp ? sv Hd Hb]; subst; inversion Hd; subst; inversion Hb. Qed.

Lemma op_evals_locs_plus o op v o' :
  op_evals o op v o' ->
  (forall x, state_contains_loc x o' -> state_contains_loc x o) /\
  (forall x, val_contains_loc x v -> state_contains_loc x o).
Proof.
  induction 1 as [o o' p v (pi & [_ Hfp] & Hu) _ _ | o0 o1 o2 op0 op1 v0 v1 _ [IH0 IV0] _ [IH1 IV1]
                 | o o' op v t _ [IH IV] | o o' op v t _ [IH IV] | o]; split.
  - intros x Hc; destruct (state_updates_locs _ _ _ _ _ Hu Hc) as [H | H]; [exact H | exfalso; exact (bot_of_no_locs _ _ H)].
  - intros x Hx; exact (fp_applies_locs _ _ _ _ Hfp Hx).
  - intros x Hc; exact (IH0 x (IH1 x Hc)).
  - intros x Hx; apply vcl_pair in Hx as [Hx | Hx]; [exact (IV0 x Hx) | exact (IH0 x (IV1 x Hx))].
  - exact IH.
  - intros x Hx; apply IV, (proj1 (vcl_left x v t)); exact Hx.
  - exact IH.
  - intros x Hx; apply IV, (proj1 (vcl_right x v t)); exact Hx.
  - intros x Hx; exact Hx.
  - intros x Hx; exfalso; exact (unit_has_no_locs _ Hx).
Qed.
