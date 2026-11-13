Require Import Mechanization.semantics.views.symbolic.SymbolicSemantics.
Require Import Mechanization.proofs.views.spec.FromVanillaSym.
Require Import Mechanization.proofs.views.symbolic.Compatible.
Require Import Mechanization.proofs.views.symbolic.RefinementCompatible.
Require Mechanization.proofs.views.spec.FromVanilla.
From Stdlib Require Import List.
Import ListNotations.

Lemma abs_contains_loc_of_to (l : loc) (a : list SV.val) :
  abs_contains_loc l (map val_to a) -> SSem.abs_contains_loc l a.
Proof.
  intros [e [He H]]; apply in_map_iff in He as [e0 [<- He0]].
  exists e0; split; [exact He0 | exact (val_contains_loc_of_to _ _ H)].
Qed.

Lemma abs_disjoint_to (a0 a1 : list SV.val) :
  SSem.abs_disjoint a0 a1 -> abs_disjoint (map val_to a0) (map val_to a1).
Proof. intros H l H0 H1; exact (H l (abs_contains_loc_of_to _ _ H0) (abs_contains_loc_of_to _ _ H1)). Qed.

Lemma init_extern_to (t : Base.ty) (a : list SV.val) :
  SSem.init_extern t a -> init_extern (ty_to t) (map val_to a).
Proof.
  induction 1 as [t Hn | t0 a0 t1 a1 Hc H0 IH0 H1 IH1 Hd | l t Hn | l t Hn]; simpl.
  - apply InitExternSymbolic; rewrite contains_ref_to; exact Hn.
  - rewrite map_app; apply InitExternPair;
      [rewrite <- contains_ref_to in Hc; exact Hc | exact IH0 | exact IH1 | exact (abs_disjoint_to _ _ Hd)].
  - apply (InitExternBorrow (ty_to t) (SingleView VPEpsilon TMut)).
    apply (InitExternSingle (ty_to t) VPEpsilon TMut (ty_to t)); [reflexivity |].
    apply InitExternMut; rewrite contains_ref_to; exact Hn.
  - apply (InitExternBorrow (ty_to t) (SingleView VPEpsilon TShr)).
    apply (InitExternSingle (ty_to t) VPEpsilon TShr (ty_to t)); [reflexivity |].
    apply InitExternShared; rewrite contains_ref_to; exact Hn.
Qed.

Lemma inst_arg_to (t : Base.ty) (a_ext : list SV.val) (v : SV.val) (reas : list SV.val) :
  SSem.inst_arg t a_ext v reas -> inst_arg (ty_to t) (map val_to a_ext) (val_to v) (map val_to reas).
Proof.
  intros [a_out [Hout [Hfresh ->]]].
  exists (map val_to a_out); split; [exact (proj_output_to _ _ _ Hout) | split; [| apply map_app]].
  intros l Hl C; exact (Hfresh l (abs_contains_loc_of_to _ _ Hl) (out_contains_loc_of_to _ _ _ C)).
Qed.

(** A function that passes the vanilla borrow check passes the views one. *)
Theorem borrow_checks_backward_compatible :
  forall pr f, SSem.borrow_checks pr f -> borrow_checks (program_to pr) (FromVanilla.fndecl_to f).
Proof.
  intros pr f [o0 [o1 [s_sharp [Hfi [Hev Href]]]]].
  inversion Hfi as [fd a_ext v a_in v_out a_sig Hext Hin Hout E1 E2 E3]; subst; clear Hfi.
  exists (state_to {| SS.vars := {| SS.inv := v; SS.locv := SP.bot_of (Base.local f);
                                   SS.retv := SP.bot_of (Base.ret f) |};
                     SS.anons := []; SS.abs := [a_in] |}),
         (state_to {| SS.vars := {| SS.inv := SP.bot_of (Base.arg f); SS.locv := SP.bot_of (Base.local f);
                                   SS.retv := v_out |};
                     SS.anons := []; SS.abs := [a_sig] |}),
         (res_to s_sharp); split; [| split].
  - unfold state_to, frame_to; simpl; rewrite <- !bot_of_ty_to.
    apply (FnInitEndStates (FromVanilla.fndecl_to f) (map val_to a_ext));
      [exact (init_extern_to _ _ Hext) | exact (inst_arg_to _ _ _ _ Hin) | exact (inst_arg_to _ _ _ _ Hout)].
  - exact (backward_compatible _ _ _ _ (VT.entry_well_typed _ _ _ _ _ _ Hext Hin) Hev).
  - intros [r o] Hro; unfold res_to in Hro; apply in_map_iff in Hro as [[r0 o0] [E Hin0]].
    simpl in E; injection E as <- <-.
    destruct (Href (r0, o0) Hin0) as [-> | [-> Hle]];
      [left; reflexivity | right; split; [reflexivity | exact (refinement_backward_compatible _ _ Hle)]].
Qed.
