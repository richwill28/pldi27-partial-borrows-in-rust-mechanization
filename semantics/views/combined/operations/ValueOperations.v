From Stdlib Require Import List.
Require Export Mechanization.semantics.views.symbolic.operations.ValueOperations.

Import ListNotations.

Definition relabel_entry (f : val -> val) (l0 l1 : loc) (b : borrow_entry) : borrow_entry :=
  match b with
  | BMut l v => BMut (ren l0 l1 l) (f v)
  | BShared l t => BShared (ren l0 l1 l) t
  | BDead k => BDead k
  end.

Fixpoint relabel_val (l0 l1 : loc) (v : val) : val :=
  match v with
  | VPair a b => VPair (relabel_val l0 l1 a) (relabel_val l0 l1 b)
  | VLeft a t => VLeft (relabel_val l0 l1 a) t
  | VRight t a => VRight t (relabel_val l0 l1 a)
  | VMutLoan l t => VMutLoan (ren l0 l1 l) t
  | VShrLoan l a => VShrLoan (ren l0 l1 l) (relabel_val l0 l1 a)
  | VBorrow t bc =>
      VBorrow t
        match bc with
        | SingleBorrow q b => SingleBorrow q (relabel_entry (relabel_val l0 l1) l0 l1 b)
        | DoubleBorrow b0 b1 =>
            DoubleBorrow (relabel_entry (relabel_val l0 l1) l0 l1 b0)
                         (relabel_entry (relabel_val l0 l1) l0 l1 b1)
        end
  | VUnit | VBot _ | VSymbolic _ | VIgnored _ => v
  end.
