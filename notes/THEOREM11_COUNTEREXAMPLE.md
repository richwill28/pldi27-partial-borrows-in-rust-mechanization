# Theorem 11 (Eval-Preserves-LLBC+-Rel) fails with the thesis's rules

Notation and rule names are from Son Ho's thesis (Fig. 9.3–9.5 read/write/
rvalue rules, Fig. 11.7 LLBC# rules, Fig. 11.8–11.9 the relation `≤`,
Theorem 11 in Appendix E). `bool = () + ()`.

Theorem 11 claims: if `Ωl ≤ Ωr` and `Ωr ⊢ s ⇓ ((), Ωr')`, then some
`Ωl' ` satisfies `Ωl ⊢ s ⇓ ((), Ωl')` and `Ωl' ≤ Ωr'`.

The instance below refutes it for the rules as the thesis states them, in
particular W-Deref-SharedBorrow, which writes a new loan into the content
of the loan a shared borrow resolves to. The mechanization departs from
that rule: `ShrBorrowAbs` (`semantics/vanilla/symbolic/SymbolicSemantics.v`) adds the new
loan as a separate element of the abstraction, so the instance is
derivable there. This note presents the counterexample for the earlier rules and motivates
`ShrBorrowAbs`. The supplied Rocq sources contain the repaired rules and
their proofs, not the earlier counterexample development.

## The instance

```
Ωl =  x ↦ loanˢ ℓ0 (Left (), Right ())    y ↦ borrowˢ ℓ0    z ↦ ⊥

Ωr =  x ↦ loanˢ ℓ0 (Left (), Right ())    y ↦ borrowˢ ℓ1    z ↦ ⊥
      A { borrowˢ ℓ0 , loanˢ ℓ1 σ }

s  =  z := &(*y).0
```

`Ωl ≤ Ωr` is one Le-Reborrow-SharedBorrow at `y`: the borrow is retargeted
to a copy `σ` of the borrowed value, kept in a fresh abstraction `A`. This is
what a caller's state looks like after a function returned a shared borrow.

## What the right side does

`*y` resolves (R-Deref-SharedBorrow) to the loan `ℓ1` inside `A`. To
project `.0` out of `σ`, LLBC+ first expands it (E-Reorg with
Reorg-SymbolicPair): `A { borrowˢ ℓ0 , loanˢ ℓ1 (σ0, σ1) }`. E-SharedBorrow
then reads `σ0`, wraps it in a fresh loan, and W-Deref-SharedBorrow writes it
back **where `*y` resolved, inside `A`**:

```
Ωr' =  x ↦ loanˢ ℓ0 (Left (), Right ())    y ↦ borrowˢ ℓ1    z ↦ borrowˢ ℓ2    _ ↦ ⊥
       A { borrowˢ ℓ0 , loanˢ ℓ1 (loanˢ ℓ2 σ0, σ1) }
```

## What the left side does

`*y` resolves to the loan `ℓ0` inside `x`, so the fresh loan is written back
**inside `x`**:

```
Ωl' =  x ↦ loanˢ ℓ0 (loanˢ ℓ (Left ()), Right ())    y ↦ borrowˢ ℓ0    z ↦ borrowˢ ℓ    _ ↦ ⊥
```

This is the only shape a left result can have (up to the name `ℓ`). The only
left reorganisation available beforehand ends `y`, after which `*y` is stuck.

## Why `Ωl' ≤ Ωr'` is impossible

The two sides put the new loan in different places: the right in the copy,
the left in the original. Nothing in `≤` can move it. Concretely, take

> **I(Ω)**: the entry of `x` is a mutable loan, or a shared loan whose content
> contains a loan or a symbolic value.

`I(Ωl')` holds (content of `x` contains `loanˢ ℓ`). `I(Ωr')` fails (content of
`x` is the plain `(Left (), Right ())`). And `I` is preserved by every rule of
Fig. 11.8–11.9, hence by every `≤` derivation:

* Rules on anonymous values and abstractions only (Le-ToAbs, Le-MergeAbs,
  Le-ClearAbs, Le-Abs-*, Le-DeconstructSharedLoans, Le-AnonValue,
  Le-Fresh-SharedBorrow) leave `x` alone.
* Le-MoveValue cannot take `x` (outer loan) nor anything inside it (inside a
  shared loan).
* Le-ToSymbolic needs a hole with no loans, so the witnessing loan stays
  outside the hole, and a witnessing symbolic value is replaced by another.
* Le-Fresh-MutLoan, Le-Fresh-SharedLoan, Le-Fresh-MutLoan-Abs add a loan; on
  the whole entry they leave a loan whose content is the old loan.
* Le-Reborrow-MutBorrow, Le-Reborrow-SharedBorrow and the `-Abs` variants
  relabel one borrow and keep its content.
* Le-Reborrow-SharedLoan on `x` yields `loanˢ ℓ1 σ`, content symbolic.
* Le-Reborrow-MutLoan-Abs keeps a mutable loan a mutable loan.

No rule removes a loan or a symbolic value from inside a frame entry, and no
rule turns the entry of `x` into a non-loan. So no `Ωl'` is below `Ωr'`, and
Theorem 11 fails.

## Core problem

After Le-Reborrow-SharedBorrow the two states resolve `*y` to two different
loans, the original in `x` and the copy in `A`. Any write through `y` (here:
inserting the loan for a new shared borrow) lands in different places, and
`≤` has no rule relating "loan inside the original" to "loan inside the
copy". `ShrBorrowAbs` sidesteps the write: the abstraction gains a loan of
the borrowed value's type next to the copy, nothing is written into the
copy, and the left reaches the right by `LeReborrowSharedBorrow`,
`LeMergeAbs`, `LeAbsDropCoveredBorrow` and `LeEndSharedLoan`.
