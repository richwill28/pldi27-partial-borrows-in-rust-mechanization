(* Report the global assumptions of every exported main theorem. *)
Require Mechanization.proofs.vanilla.big_theorems.Main.
Goal True. idtac "vanilla.borrow_check_soundness". exact I. Qed.
Print Assumptions Mechanization.proofs.vanilla.big_theorems.Main.borrow_check_soundness.
Goal True. idtac "vanilla.main_runs". exact I. Qed.
Print Assumptions Mechanization.proofs.vanilla.big_theorems.Main.main_runs.
Require Mechanization.proofs.views.big_theorems.Main.
Goal True. idtac "views.concrete_backward_compatible". exact I. Qed.
Print Assumptions Mechanization.proofs.views.big_theorems.Main.concrete_backward_compatible.
Goal True. idtac "views.concrete_conservative". exact I. Qed.
Print Assumptions Mechanization.proofs.views.big_theorems.Main.concrete_conservative.
Goal True. idtac "views.borrow_checks_backward_compatible". exact I. Qed.
Print Assumptions Mechanization.proofs.views.big_theorems.Main.borrow_checks_backward_compatible.
Goal True. idtac "views.borrow_checks_conservative". exact I. Qed.
Print Assumptions Mechanization.proofs.views.big_theorems.Main.borrow_checks_conservative.
Goal True. idtac "views.borrow_checks_agree". exact I. Qed.
Print Assumptions Mechanization.proofs.views.big_theorems.Main.borrow_checks_agree.
Goal True. idtac "views.main_runs_on_vanilla". exact I. Qed.
Print Assumptions Mechanization.proofs.views.big_theorems.Main.main_runs_on_vanilla.
Goal True. idtac "views.borrow_check_soundness". exact I. Qed.
Print Assumptions Mechanization.proofs.views.big_theorems.Main.borrow_check_soundness.
Goal True. idtac "views.main_runs". exact I. Qed.
Print Assumptions Mechanization.proofs.views.big_theorems.Main.main_runs.
