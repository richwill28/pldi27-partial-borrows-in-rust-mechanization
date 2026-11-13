(*! The caller's and the callee's states side by side ([join]), when they
    may be joined ([framable]), and the renaming of the callee's results.
    soundness/JoinFraming.v proves that runs and refinements of the callee
    survive the join; the call case of [borrow_check_soundness_plus] needs
    both. *)

From Stdlib Require Import List.
Require Import Mechanization.semantics.common.data.Base Mechanization.semantics.common.operations.CommonOperations.
Require Import Mechanization.semantics.vanilla.combined.data.State Mechanization.semantics.vanilla.combined.PlusSemantics.
Require Import Mechanization.semantics.vanilla.combined.PlusSemantics.
Import ListNotations.

(** The callee's frames, anons and abstractions on top of the caller's. *)
Definition join (global local : state) : state :=
  {| frames := frames local ++ frames global;
     anons := anons local ++ anons global;
     abs := abs local ++ abs global |}.

Definition state_has_borrow (l : loc) (o : state) : Prop :=
  state_contains_mut_bor l o \/ state_contains_shr_bor l o.

Definition state_contains_only_mut_bors (l : loc) (o : state) : Prop :=
  ~ state_contains_shr_bor l o /\ ~ state_contains_mut_loan l o /\ ~ state_contains_shr_loan l o.

Definition state_contains_only_mut_loans (l : loc) (o : state) : Prop :=
  ~ state_contains_mut_bor l o /\ ~ state_contains_shr_bor l o /\ ~ state_contains_shr_loan l o.

Definition state_contains_only_shr_bors (l : loc) (o : state) : Prop :=
  ~ state_contains_mut_bor l o /\ ~ state_contains_mut_loan l o /\ ~ state_contains_shr_loan l o.

Definition state_contains_only_shr_loans (l : loc) (o : state) : Prop :=
  ~ state_contains_mut_bor l o /\ ~ state_contains_shr_bor l o /\ ~ state_contains_mut_loan l o.

(** The two states share a label only as a borrow on the local side whose
    loan is on the global side: the callee's abstractions hold entries of
    the caller's loans. *)
Definition framable (global local : state) : Prop :=
  forall l, state_contains_loc l local -> state_contains_loc l global ->
    (state_contains_only_mut_bors l local /\ state_contains_only_mut_loans l global) \/
    (state_contains_only_shr_bors l local /\ state_contains_only_shr_loans l global).

(** A borrow whose loan is outside the state. *)
Definition orphan_bor (l : loc) (o : state) : Prop :=
  state_has_borrow l o /\ ~ state_contains_mut_loan l o /\ ~ state_contains_shr_loan l o.

Definition orphan_borrows (P : loc -> Prop) (o : state) : Prop := forall l, P l -> orphan_bor l o.

Definition relabling : Type := list (loc * loc).

Fixpoint relabel (labels : relabling) (o : state) : state :=
  match labels with
  | [] => o
  | (l, l') :: labels => relabel_state l l' (relabel labels o)
  end.

(** A label is renamed when the callee mints a location the caller uses:
    the source is that caller location, the target fresh for [F]; neither
    end is an orphan label [P]. *)
Definition labels_ok (F global : state) (P : loc -> Prop) (labels : relabling) : Prop :=
  Forall (fun p => state_contains_loc (fst p) global /\ ~ state_contains_loc (snd p) F /\
                   ~ P (fst p) /\ ~ P (snd p)) labels.

Inductive res_relabeled (F global : state) (P : loc -> Prop) : stmt_res -> stmt_res -> Prop :=
  | RRNoFuel : res_relabeled F global P NoFuel NoFuel
  | RRFinished : forall tag o labels,
      labels_ok F global P labels -> orphan_borrows P o ->
      res_relabeled F global P (Finished tag o) (Finished tag (relabel labels o)).

Definition results_relabeled (F global : state) (P : loc -> Prop) (R R' : list stmt_res) : Prop :=
  forall r', In r' R' -> exists r, In r R /\ res_relabeled F global P r r'.

Definition res_framable (g : state) (r : stmt_res) : Prop :=
  match r with
  | NoFuel => True
  | Finished _ o => framable g o
  end.

Definition results_framable (global : state) (R : list stmt_res) : Prop :=
  Forall (res_framable global) R.

Definition join_res (g : state) (r : stmt_res) : stmt_res :=
  match r with
  | NoFuel => NoFuel
  | Finished tag o => Finished tag (join g o)
  end.

Definition join_results (global : state) (R : list stmt_res) : list stmt_res :=
  map (join_res global) R.
