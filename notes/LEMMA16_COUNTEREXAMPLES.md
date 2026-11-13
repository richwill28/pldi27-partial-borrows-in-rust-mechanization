# Lemma 16 (Reorg-Preserves-LLBC+-Rel) fails with the thesis's rules

Notation and rule names are from Son Ho's thesis (Fig. 10.2 the LLBC#
reorganisations, Fig. 11.8 the relation `≤`, Fig. 11.10 `to-abs`, Lemma 16
on p. 371). Page numbers are the printed ones.

Lemma 16 claims: if `Ωl ≤ Ωr` and `Ωr ↪ Ωr'`, then some `Ωl'` satisfies
`Ωl ↪ Ωl'` and `Ωl' ≤ Ωr'`. The left answers a reorganisation of the right
with reorganisations of its own and stays below. The lemma has no
well-formedness hypothesis (the proof says so, p. 372), so any states
related by `≤` are in scope. Theorem 11 takes its E-Reorg case from it
(p. 376).

Each instance below refutes the lemma for the rules as the thesis states
them, and names the case of the thesis's proof that fails. The
mechanization departs from the thesis at each of these rules, and its
reorganisation case (`env_reorg_mono`) is proved.

## 1. Le-MoveValue under a mutable borrow

```
Ωl =  x ↦ borrowᵐ m (borrowˢ ℓ)   y ↦ loanˢ ℓ ()   z ↦ loanᵐ m

Ωr =  x ↦ borrowᵐ m ⊥             y ↦ loanˢ ℓ ()   z ↦ loanᵐ m
      _ ↦ borrowˢ ℓ
```

`Ωl ≤ Ωr` is one Le-MoveValue: its premises ask only that the hole is not
inside a shared loan or a region abstraction, so it may move `borrowˢ ℓ` out
from under the mutable borrow `m`. The right then ends the anonymous shared
borrow (Reorg-End-SharedReservedBorrow#).

The left cannot follow. The same borrow sits inside a borrowed value, where
Reorg-End-SharedReservedBorrow# does not apply. The loan `ℓ` still has that
borrow, so it cannot end. Ending `m` first gives `x ↦ ⊥`, and no rule of `≤`
puts a mutable borrow back into `x`.

The proof's case Reorg-End-SharedReservedBorrow / Le-MoveValue (p. 372):
"Case disjunction on wether the borrow is moved or not; we conclude by
Le-MoveValue". It checks that the moved value does not come from a region
abstraction, but not that it does not come from under a borrow.

The mechanization: `LeMoveValue` asks `~ fp_inside_borrowed_val fp` too.

## 2. Le-Abs-DeconstructPair

```
Ωl =  y0 ↦ loanˢ ℓ0 ()   y1 ↦ loanˢ ℓ1 ()   A { (borrowˢ ℓ0, borrowˢ ℓ1) }

Ωr =  y0 ↦ loanˢ ℓ0 ()   y1 ↦ loanˢ ℓ1 ()   A { borrowˢ ℓ0, borrowˢ ℓ1 }
```

`Ωl ≤ Ωr` is one Le-Abs-DeconstructPair. The right ends `A`
(Reorg-End-Abstraction), which holds only borrows.

The left cannot follow. Reorg-End-Abstraction accepts as elements only
borrows and values without borrows or loans, and the pair holds borrows. No
rule of `≤` ends or empties an abstraction that holds a borrow (Le-ClearAbs
asks it to be empty, Le-Abs-ClearValue asks the value to hold no borrows).

The proof's case Reorg-End-Abstraction / Le-Abs-DeconstructPair (p. 376):
"Trivial".

The mechanization: Le-Abs-DeconstructPair and Le-Abs-DeconstructSum are left
out. No rule builds a compound abstraction element, so nothing applied them.

## 3. Reorg-End-MutBorrow# into a loan held by a region abstraction

```
Ωl  =  x ↦ borrowᵐ ℓ ()   _ ↦ loanᵐ ℓ

Ωr  =  x ↦ borrowᵐ ℓ ()   A { loanᵐ ℓ }

Ωr' =  x ↦ ⊥              A { () }
```

`Ωl ≤ Ωr` is one Le-ToAbs (ToAbs-MutLoan). The right ends the borrow
(Reorg-End-MutBorrow#): its premises restrict where the borrow is, not the
loan, and the value `()` is written where the loan was, inside `A`.

The left cannot follow. Ending the same borrow gives `x ↦ ⊥, _ ↦ ()`.
Le-ToAbs turns the anonymous `()` into no abstraction at all (ToAbs-Empty),
and no rule of `≤` adds an element to an abstraction.

The proof's case Reorg-End-MutBorrow / Le-ToAbs (p. 372): "ending the same
mutable loan on the left (it must be in the anonymous variable we convert to
an abstraction) then converting the anonymous variables to a region
abstraction by Le-ToAbs yields the same state as on the right". It yields
`x ↦ ⊥` with no abstraction; the right has `A { () }`.

The mechanization: `give_back` drops a loan that is an abstraction element
together with its content, which is location-free. The right then reaches
`A { }`, and the left reaches the same by ToAbs-Empty and `LeEmptyAbs`.
