(*! Body steps addressed by label.

    The positional [k_] tactics of CheckKit take the places of loans,
    borrows and abstractions; those places move as abstractions are pushed
    and elements dropped.  The tactics here compute them from the current
    state and call the positional ones, so a body names labels only:

      k_end l          end the borrow labelled [l]: first the borrows of
                       loans inside its content, and, when an abstraction
                       holds it, that abstraction (after freeing its loans)
      k_free l         end every borrow of loan [l], then the loan itself
                       when it is shared and in an abstraction
      k_reclaim p      [k_free] every loan inside the place [p]
      k_borrow_mut'    [p := &mut q] under a fresh label
      k_borrow_shr'    [p := &q] under a fresh label, through a shared
                       borrow when [q] is behind one
      k_call' Hf       a call, its returned borrows under fresh labels

    Every step is one of the CheckKit tactics on literal places, so the
    positional tactics can be mixed in where a choice differs. *)

Require Import Mechanization.semantics.vanilla.symbolic.data.State.
Require Import Mechanization.semantics.vanilla.symbolic.data.Values.
Require Import Mechanization.proofs.vanilla.symbolic.operations.ValueOperations.
Require Import Mechanization.semantics.vanilla.symbolic.SymbolicSemantics.
Require Import Mechanization.examples.vanilla.kit.CheckKit.
Require Import Mechanization.proofs.vanilla.symbolic.PathAccess.
Require Import Mechanization.examples.vanilla.kit.Signatures.
Require Import Mechanization.examples.vanilla.kit.ExitSolver.
Require Import Mechanization.syntax.vanilla.Syntax Mechanization.semantics.common.operations.CommonOperations Mechanization.semantics.vanilla.common.operations.VanillaOperations.
Require Import Mechanization.semantics.common.data.Base Mechanization.proofs.common.lib Mechanization.proofs.common.operations.CommonOperations.

From Stdlib Require Import List Bool Arith.
Require Import Mechanization.semantics.vanilla.common.operations.VanillaOperations.
Import ListNotations.

(** * Searching the state *)

Fixpoint subs_paths (v : val) : list (direct_path * val) :=
  ([], v) ::
  let under seg l := map (fun '(dp, w) => (seg :: dp, w)) l in
  match v with
  | VPair a b => under (PiProj 0) (subs_paths a) ++ under (PiProj 1) (subs_paths b)
  | VLeft a _ => under (PiProj 0) (subs_paths a)
  | VRight _ a => under (PiProj 1) (subs_paths a)
  | VShrLoan _ a => under PiUnloan (subs_paths a)
  | VMutBor _ a => under PiUnbor (subs_paths a)
  | _ => []
  end.

Definition indexed {A : Type} (l : list A) : list (nat * A) := combine (seq 0 (length l)) l.

Definition places (o : state) : list (full_path * val) :=
  flat_map (fun x => map (fun '(dp, w) => ((Var x, dp), w)) (subs_paths (frame_get x (vars o))))
    [InVar; LocVar; RetVar]
  ++ flat_map (fun '(i, v) => map (fun '(dp, w) => ((Anon i, dp), w)) (subs_paths v)) (indexed (anons o))
  ++ flat_map (fun '(r, a) =>
       flat_map (fun '(i, v) => map (fun '(dp, w) => ((InAbs r i, dp), w)) (subs_paths v)) (indexed a))
     (indexed (abs o)).

Definition find_place (f : val -> bool)(o : state) : option full_path :=
  option_map fst (find (fun '(_, w) => f w) (places o)).

Definition is_loan (l : loc)(w : val) : bool :=
  match w with VMutLoan m _ | VShrLoan m _ => Nat.eqb l m | _ => false end.

Definition is_bor (l : loc)(w : val) : bool :=
  match w with VMutBor m _ | VShrBor m _ => Nat.eqb l m | _ => false end.

Definition find_loan (l : loc)(o : state) : option full_path := find_place (is_loan l) o.
Definition find_bor (l : loc)(o : state) : option full_path := find_place (is_bor l) o.

(* [Some true] for a mutable borrow, [Some false] for a shared one. *)
Definition bor_kind (l : loc)(o : state) : option bool :=
  option_map (fun '(_, w) => match w with VMutBor _ _ => true | _ => false end)
    (find (fun '(_, w) => is_bor l w) (places o)).

Fixpoint loan_labels (v : val) : list loc :=
  match v with
  | VMutLoan l _ => [l]
  | VShrLoan l a => l :: loan_labels a
  | VPair a b => loan_labels a ++ loan_labels b
  | VLeft a _ | VRight _ a | VMutBor _ a => loan_labels a
  | _ => []
  end.

(* Loans inside the content of the borrow labelled [l]. *)
Definition inner_loans (l : loc)(o : state) : list loc :=
  match find (fun '(_, w) => is_bor l w) (places o) with
  | Some (_, VMutBor _ a) => loan_labels a
  | _ => []
  end.

(* The abstraction holding the borrow labelled [l] as an element. *)
Definition abs_of_bor (l : loc)(o : state) : option nat :=
  option_map fst (find (fun '(_, a) => existsb (is_bor l) a) (indexed (abs o))).

Definition first_loan_in_abs (r : nat)(o : state) : option loc :=
  match nth_error (abs o) r with
  | Some a =>
      match find (fun w => match w with VMutLoan _ _ | VShrLoan _ _ => true | _ => false end) a with
      | Some (VMutLoan l _) | Some (VShrLoan l _) => Some l
      | _ => None
      end
  | None => None
  end.

Definition shr_loan_places (o : state) : list full_path :=
  map fst (filter (fun '(_, w) => match w with VShrLoan _ _ => true | _ => false end) (places o)).

Definition root_val (a : val_addr)(o : state) : option val :=
  match a with
  | Var x => Some (frame_get x (vars o))
  | Anon i => nth_error (anons o) i
  | InAbs r i => match nth_error (abs o) r with Some ab => nth_error ab i | None => None end
  end.

(* The label of the mutable borrow immediately around the borrow labelled
   [l], when [l] sits inside one. *)
Definition enclosing_bor (l : loc)(o : state) : option loc :=
  match find_bor l o with
  | Some (a, dp) =>
      match root_val a o with
      | Some v =>
          fold_left (fun acc k =>
            match dp_get (firstn k dp) v with
            | Some (VMutBor m _) => Some m
            | _ => acc
            end) (seq 0 (length dp)) None
      | None => None
      end
  | None => None
  end.

Definition fresh_label (o : state) : loc := S (fold_right Nat.max 0 (state_locs o)).

Fixpoint mut_loan_labels (v : val) : list loc :=
  match v with
  | VMutLoan l _ => [l]
  | VShrLoan _ a | VLeft a _ | VRight _ a | VMutBor _ a => mut_loan_labels a
  | VPair a b => mut_loan_labels a ++ mut_loan_labels b
  | _ => []
  end.

(* The loans a statement must see gone before it uses the place [p]: a loan
   met on the way to the place stops there; [all] asks for every loan inside
   the place (a write, a move, a mutable borrow), otherwise only the mutable
   ones (a read). *)
Fixpoint place_loans (all : bool)(c : projection)(v : val) : list loc :=
  match v with
  | VMutLoan l _ => [l]
  | VShrLoan l w => (if all then [l] else []) ++ place_loans all c w
  | _ =>
      match c, v with
      | PNil, _ => if all then loan_labels v else mut_loan_labels v
      | PProj 0 c', VPair a _ | PProj 0 c', VLeft a _ => place_loans all c' a
      | PProj 1 c', VPair _ b | PProj 1 c', VRight _ b => place_loans all c' b
      | PDeref c', VMutBor _ w => place_loans all c' w
      | _, _ => []
      end
  end.

Definition loans_of (all : bool)(p : place)(o : state) : list loc :=
  let '(c, x) := p in place_loans all c (frame_get x (vars o)).

Fixpoint op_moves (op : op) : list place :=
  match op with
  | OpMove p => [p]
  | OpPair a b => op_moves a ++ op_moves b
  | OpLeft a _ | OpRight _ a => op_moves a
  | OpUnit => []
  end.

(** * Tactics *)

Ltac cur_state := lazymatch goal with |- stmt_evals _ ?o _ _ => constr:(o) end.

Ltac end_mut_at pl pb :=
  lazymatch pl with
  | (InAbs ?r ?i, []) => k_end_mut_bor (at_ (InAbs r i)) pb
  | _ => k_end_mut_bor pl pb
  end.

Ltac end_shr_loan_at pl :=
  lazymatch pl with
  | (InAbs ?r ?i, []) => k_end_shr_loan (at_ (InAbs r i))
  | _ => k_end_shr_loan pl
  end.

(* The recursive tactics carry fuel, a [nat] each call decreases: they stop,
   failing, when it runs out, so a check never loops.  [reorg_fuel] covers
   ending every borrow and abstraction of the state several times over. *)
Definition reorg_fuel (o : state) : nat := 4 * length (places o) + 8.

Ltac k_end_f n l :=
  lazymatch n with
  | O => fail "k_end: out of fuel at" l
  | S ?n' =>
  let o := cur_state in
  let b := eval vm_compute in (find_bor l o) in
  let enc := eval vm_compute in (enclosing_bor l o) in
  lazymatch b with
  | Some (InAbs _ _, _) => k_open_abs_of_f n' l; k_end_f n' l
  | Some _ =>
      lazymatch enc with
      | Some ?m => k_end_f n' m; k_end_f n' l
      | None =>
      let ls := eval vm_compute in (inner_loans l o) in
      k_free_list_f n' ls;
      let o1 := cur_state in
      let pb := eval vm_compute in (find_bor l o1) in
      let pl := eval vm_compute in (find_loan l o1) in
      let k := eval vm_compute in (bor_kind l o1) in
      lazymatch pb with
      | Some ?pb' =>
          lazymatch pl with
          | Some ?pl' =>
              lazymatch k with
              | Some true => end_mut_at pl' pb'
              | Some false => k_end_shr_bor pl' pb'
              end
          | None => fail "k_end: no loan labelled" l
          end
      end
      end
  | None => fail "k_end: no borrow labelled" l
  end
  end
with k_free_f n l :=
  lazymatch n with
  | O => fail "k_free: out of fuel at" l
  | S ?n' =>
  let o := cur_state in
  let b := eval vm_compute in (find_bor l o) in
  lazymatch b with
  | Some _ => k_end_f n' l; k_free_f n' l
  | None =>
      let pl := eval vm_compute in (find_loan l o) in
      let k := eval vm_compute in (match find (fun '(_, w) => is_loan l w) (places o) with
                                   | Some (_, VShrLoan _ _) => true | _ => false end) in
      lazymatch pl with
      | Some ?pl' => lazymatch k with true => end_shr_loan_at pl' | false => idtac end
      | None => idtac
      end
  end
  end
with k_free_list_f n ls :=
  lazymatch ls with
  | nil => idtac
  | cons ?l ?r => k_free_f n l; k_free_list_f n r
  end
with k_open_abs_of_f n l :=
  lazymatch n with
  | O => fail "k_open_abs_of: out of fuel at" l
  | S ?n' =>
  let o := cur_state in
  let r := eval vm_compute in (abs_of_bor l o) in
  lazymatch r with
  | Some ?r' =>
      let ln := eval vm_compute in (first_loan_in_abs r' o) in
      lazymatch ln with
      | Some ?l' => k_free_f n' l'; k_open_abs_of_f n' l
      | None => k_end_abs r'
      end
  | None => fail "k_open_abs_of: no abstraction holds" l
  end
  end.

Ltac with_fuel tac :=
  let o := cur_state in
  let n := eval vm_compute in (reorg_fuel o) in
  tac n.

Ltac k_end l := with_fuel ltac:(fun n => k_end_f n l).
Ltac k_free l := with_fuel ltac:(fun n => k_free_f n l).
Ltac k_free_list ls := with_fuel ltac:(fun n => k_free_list_f n ls).
Ltac k_open_abs_of l := with_fuel ltac:(fun n => k_open_abs_of_f n l).

Ltac k_reclaim p :=
  let o := cur_state in
  let ls := eval vm_compute in (loans_of true p o) in
  k_free_list ls.

Ltac k_borrow_mut' :=
  let o := cur_state in
  let l := eval vm_compute in (fresh_label o) in
  k_borrow_mut l.

Ltac try_via l ps :=
  lazymatch ps with
  | cons ?p ?r => first [k_borrow_shr_via l p | try_via l r]
  | nil => fail "k_borrow_shr': no place found"
  end.

Ltac k_borrow_shr' :=
  let o := cur_state in
  let l := eval vm_compute in (fresh_label o) in
  first [ k_borrow_shr l
        | let ps := eval vm_compute in (shr_loan_places o) in try_via l ps ].

Ltac k_call' Hf :=
  let o := cur_state in
  lazymatch type of Hf with
  | In (_, ?fd) _ =>
      let vo := eval vm_compute in (fst (fst (out_gen (ret fd) (fresh_label o)))) in
      k_call Hf vo
  end.

(** * One statement at a time

    [k_step] looks at the next statement, ends the borrows that block it
    (Aeneas's strategy: the mutable loans inside a place before it is read,
    every loan inside it before it is written, moved or borrowed mutably),
    then runs the statement.  [k_run] repeats it.  A statement it does not
    handle stops it; a manual step there, then [k_run] again. *)



Definition prep_loans (s : stmt)(o : state) : list loc :=
  match s with
  | SAssign p (RvOp op) => loans_of true p o ++ flat_map (fun q => loans_of true q o) (op_moves op)
  | SAssign p (RvRefMut q) => loans_of true p o ++ loans_of true q o
  | SAssign p (RvRefShr q) => loans_of true p o ++ loans_of false q o
  | SCall p _ op => loans_of true p o ++ flat_map (fun q => loans_of true q o) (op_moves op)
  | SMatch p _ _ => loans_of false p o
  | _ => []
  end.

(* Before a return: the loans inside the returned value, and those in the
   argument and the local, whose slots the exit drops, unless the returned
   value holds their borrow. *)
Definition ret_loans (o : state) : list loc :=
  loans_of true (PNil, RetVar) o ++
  filter (fun l => match find_bor l o with Some (Var RetVar, _) => false | _ => true end)
    (loans_of true (PNil, InVar) o ++ loans_of true (PNil, LocVar) o).

Ltac k_prep s :=
  let o := cur_state in
  let ls := eval vm_compute in (prep_loans s o) in
  k_free_list ls.

Ltac find_fn f :=
  match goal with
  | H : In (f, _) _ |- _ => constr:(H)
  | H : In (?g, _) _ |- _ => let g' := eval vm_compute in g in
                              let f' := eval vm_compute in f in
                              lazymatch g' with f' => constr:(H) end
  | _ => let f' := eval vm_compute in f in
         fail 1 "find_fn: no hypothesis [In (" f' ", _) _] in the context"
  end.

Ltac try_read_via ps :=
  lazymatch ps with
  | cons ?p nil => k_read_via p
  | cons ?p ?r => tryif k_read_via p then idtac else try_read_via r
  | nil => fail "try_read_via: the state holds no shared loan"
  end.


(* A match on a symbolic sum, addressed directly or through the place of
   any shared loan; [unit] fixes each branch to one unit result, for a match
   followed by more statements. *)
Ltac msym A k0 k1 :=
  tryif (eapply eval_match_sym_at; [split; [A | applies] | updates | updates | k0 | k1]) then idtac
  else (eapply eval_match_sym_loan_at;
        [ need eval_match_sym_loan_at 1 ltac:(split; [A | applies])
        | need eval_match_sym_loan_at 2 updates | need eval_match_sym_loan_at 3 updates | k0 | k1 ]).

Ltac msym_unit A k0 k1 :=
  tryif (eapply eval_match_sym_at with (R0 := [(RUnit, _)]) (R1 := [(RUnit, _)]);
         [split; [A | applies] | updates | updates | k0 | k1]) then idtac
  else (eapply eval_match_sym_loan_at with (R0 := [(RUnit, _)]) (R1 := [(RUnit, _)]);
        [ need eval_match_sym_loan_at 1 ltac:(split; [A | applies])
        | need eval_match_sym_loan_at 2 updates | need eval_match_sym_loan_at 3 updates | k0 | k1 ]).

(* [f] on the [addr_via] of each place holding a shared loan; with none,
   [f] on [addr], so that its failure is the report. *)
Ltac via_places f :=
  let o := cur_state in
  let ps := eval vm_compute in (shr_loan_places o) in
  let rec go ps := lazymatch ps with
    | cons ?p nil => f ltac:(addr_via p)
    | cons ?p ?r => tryif f ltac:(addr_via p) then idtac else go r
    | nil => f ltac:(addr) end in
  go ps.

Ltac match_sym_alts k0 k1 :=
  tryif msym ltac:(addr) k0 k1 then idtac else via_places ltac:(fun A => msym A k0 k1).

Ltac match_sym_units k0 k1 :=
  tryif msym_unit ltac:(addr) k0 k1 then idtac else via_places ltac:(fun A => msym_unit A k0 k1).

Ltac k_match :=
  tryif (eapply EMatchLeft with (l := 0); [eexists; reads | first [left; reflexivity | right; reflexivity] | simpl]) then idtac
  else tryif (eapply EMatchLeft; [eexists; reads | right; reflexivity | simpl]) then idtac
  else tryif (eapply EMatchRight with (l := 0); [eexists; reads | first [left; reflexivity | right; reflexivity] | simpl]) then idtac
  else tryif (eapply EMatchRight; [eexists; reads | right; reflexivity | simpl]) then idtac
  else match_sym_alts ltac:(idtac; simpl) ltac:(idtac; simpl).

(* One statement that is not a sequence, run to its single unit result. *)
Ltac k_single :=
  lazymatch goal with
  | |- stmt_evals _ _ ?S _ =>
      let s := eval hnf in S in
      let o := cur_state in
      lazymatch s with
      | SAssign _ (RvOp ?op) =>
          let ms := eval vm_compute in (op_moves op) in
          lazymatch ms with nil => s_assign_lit | _ => s_assign_op end
      | SAssign _ (RvRefMut _) => let l := eval vm_compute in (fresh_label o) in s_borrow_mut l
      | SAssign _ (RvRefShr _) => let l := eval vm_compute in (fresh_label o) in s_borrow_shr l
      | SCall _ ?f _ =>
          let H := find_fn f in
          lazymatch type of H with
          | In (_, ?fd) _ =>
              let vo := eval vm_compute in (fst (fst (out_gen (ret fd) (fresh_label o)))) in
              s_call H vo
          end
      | SNil => apply ENil
      end
  end.

Ltac k_stmt_seq s :=
  let s' := eval hnf in s in
  lazymatch s' with
  | SAssign _ (RvOp ?op) =>
      let ms := eval vm_compute in (op_moves op) in
      lazymatch ms with nil => k_assign_lit | _ => k_assign_op end
  | SAssign _ (RvRefMut _) => k_borrow_mut'
  | SAssign _ (RvRefShr _) => k_borrow_shr'
  | SCall _ ?f _ => let H := find_fn f in k_call' H
  | SMatch _ SNil SNil =>
      tryif k_read then idtac
      else tryif (let o := cur_state in let ps := eval vm_compute in (shr_loan_places o) in try_read_via ps) then idtac
      else (eapply eval_seq_units2; [match_sym_units ltac:(idtac; apply ENil) ltac:(idtac; apply ENil) | | ]; simpl)
  | SMatch _ SNil SPanic =>
      eapply eval_seq_unit_panic;
        [eapply eval_match_sym_at with (R0 := [(RUnit, _)]) (R1 := [(RPanic, _)]);
           [split; [addr | applies] | updates | updates | apply ENil | apply EPanic] | ]; simpl
  | SMatch _ _ _ =>
      eapply eval_seq_units2; [match_sym_units ltac:(idtac; k_single) ltac:(idtac; k_single) | | ]; simpl
  end.

Ltac k_step :=
  lazymatch goal with
  | |- stmt_evals _ _ ?S _ =>
      let S' := eval hnf in S in
      lazymatch S' with
      | SSeq ?s _ => k_prep s; k_stmt_seq s
      | SRet =>
          let o := cur_state in
          let ls := eval vm_compute in (ret_loans o) in
          k_free_list ls; apply EReturn
      | SPanic => apply EPanic
      | SNil => apply ENil
      | SMatch ?p _ _ => k_prep S'; k_match
      | ?s => k_prep s; tryif k_stmt_seq s then idtac else k_single
      end
  end.

Fixpoint stmt_size (s : stmt) : nat :=
  match s with
  | SSeq a b | SMatch _ a b => S (stmt_size a + stmt_size b)
  | _ => 1
  end.

(* Each step runs at least one statement node, so the body's size bounds the
   steps on any path. *)
Ltac k_run_f n :=
  lazymatch n with
  | O => idtac
  | S ?m => first [k_step; k_run_f m | idtac]
  end.

Ltac k_run :=
  lazymatch goal with
  | |- stmt_evals _ _ ?st _ => let n := eval vm_compute in (S (stmt_size st)) in k_run_f n
  end.

(** * Failure reports

    When [k_step] fails, [explain_stuck] runs its parts one at a time on the
    same goal, so the failure is the first part's own: [k_free] of a loan
    the statement needs gone, [find_fn] of a callee, then the statement's
    rule (whose side conditions report through [need]). *)

Ltac report_free s ls :=
  lazymatch ls with
  | nil => idtac
  | cons ?l ?r =>
      tryif k_free l then report_free s r
      else (idtac "k_step: statement" s ": k_free" l "failed:"; k_free l)
  end.

Ltac explain_stuck :=
  lazymatch goal with
  | |- stmt_evals _ ?o ?S _ =>
      let S' := eval hnf in S in
      lazymatch S' with
      | SRet =>
          let ls := eval vm_compute in (ret_loans o) in
          report_free S' ls;
          idtac "k_step: return, after k_free of" ls ":";
          apply EReturn
      | SMatch _ _ _ =>
          let ls := eval vm_compute in (prep_loans S' o) in
          report_free S' ls;
          idtac "k_step: statement" S' ":";
          k_match
      | _ =>
          let s := lazymatch S' with SSeq ?s _ => s | ?s => s end in
          let ls := eval vm_compute in (prep_loans s o) in
          report_free s ls;
          idtac "k_step: statement" s ":";
          k_stmt_seq s
      end;
      fail "k_step failed, but each of its parts succeeded when run alone"
  end.

(* [k_run] that runs the body to its end, failing with [explain_stuck] at a
   statement no step applies to.  A sequence [s0; s1] that [k_step] cannot
   take as one step is split ([k_seq_split]): [s0] is run to its end, then
   [s1] from each of its unit results, whatever their number. *)
Ltac k_run_all_f n :=
  lazymatch goal with
  | |- stmt_evals _ _ ?st _ =>
      lazymatch n with
      | O => fail "borrow_check: out of fuel at" st
      | S ?m => tryif once k_step then k_run_all_f m
                else tryif k_seq_split then idtac else explain_stuck
      end
  | _ => idtac
  end
with k_seq_split :=
  lazymatch goal with
  | |- stmt_evals _ _ ?S _ =>
      let S' := eval hnf in S in
      lazymatch S' with
      | SSeq _ _ =>
          eapply eval_seq_split;
            [ k_run_all
            | cbn [unit_states flat_map app]; k_lifted
            | cbn [concat non_unit filter app]; reflexivity ]
      end
  end
with k_lifted :=
  lazymatch goal with
  | |- stmt_evals_lifted _ nil _ _ => apply ELiftedNil
  | |- stmt_evals_lifted _ (cons _ _) _ _ => eapply ELiftedCons; [k_lifted | k_run_all]
  end
with k_run_all :=
  lazymatch goal with
  | |- stmt_evals _ _ ?st _ => let n := eval vm_compute in (S (stmt_size st)) in k_run_all_f n
  end.

(** * A whole check

    [borrow_check] is [check_intro], [k_run_all] on the body and [exit_solve] on
    each exit.  The [_ret] and [_using] forms give signature values as
    [check_intro_ret] and [check_intro_using] do; when a body needs a manual
    step, the three parts are written out instead. *)

Ltac exits_solve := cbn [app]; exits; exit_solve.

Ltac borrow_check := check_intro; [k_run_all | exits_solve].
Ltac borrow_check_ret vo ao' := check_intro_ret vo ao'; [k_run_all | exits_solve].
Ltac borrow_check_using ae v ao vo ao' := check_intro_using ae v ao vo ao'; [k_run_all | exits_solve].
