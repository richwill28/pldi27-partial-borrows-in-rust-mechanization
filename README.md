# Partial Borrows in Rust: Mechanization

This package contains the Rocq development accompanying the paper. It
formalizes Aeneas's concrete, symbolic, and combined semantics, repairs the
baseline soundness argument, and extends the semantics with partial borrows.
It includes soundness and compatibility proofs and the encoded examples.
It does not contain the rustc or Aeneas implementations or the performance
experiments.

## Build and check

Use **Rocq 9.0.1** with **rocq-stdlib 9.0.0**, GNU Make, and a POSIX shell.
The proof sources import only the project's own modules and Rocq's standard
library. 
For example, with opam already installed and initialized:

```sh
opam switch create partial-borrows ocaml-base-compiler.4.14.0
eval $(opam env --switch=partial-borrows)
opam install rocq-core.9.0.1 rocq-stdlib.9.0.0
```

From this directory:

```sh
make theorems -j2  # the main results and all their dependencies
make assumptions  # print the global assumptions of the ten main theorems
make check        # recheck the compiled main results and their dependencies
make -j2          # also compile every encoded example
```

Use `-j1` on a machine with limited memory. The examples are optional for
checking the main theorems and can take longer than the theorem build.
In particular, `examples/vanilla/ListNth.v` evaluates a larger example.
`make clean` removes generated build files and leaves the sources intact.

`make assumptions` prints each theorem's name followed by Rocq's report.
For an axiom-free result, Rocq reports `Closed under the global context`.
This checks global assumptions, not the absence of premises in the theorem
statement. The statements retain the well-formedness, typing, and other
hypotheses described in the paper. `make check` invokes Rocq's kernel checker
on the compiled theorem modules and their dependencies.

## Where to start

For details of the syntax and semantics, see Appendices A–C of our paper.
For a comparison with the original Aeneas formalization, see Appendix D of
our paper.

| Paper topic | Files |
|---|---|
| Syntax of LLBC and its view extension | `syntax/vanilla/Syntax.v`, `syntax/views/Syntax.v` |
| Baseline concrete, symbolic, and combined semantics | `semantics/vanilla/` |
| Semantics with partial borrows | `semantics/views/` |
| Baseline soundness results | `proofs/vanilla/big_theorems/Main.v` |
| Extended soundness and compatibility results | `proofs/views/big_theorems/Main.v` |
| Counterexamples motivating the repairs | `notes/LEMMA16_COUNTEREXAMPLES.md`, `notes/THEOREM11_COUNTEREXAMPLE.md` |
| Comparison with the original rules | `thesis_correspondence/map.toml`, `thesis_correspondence/thesis.toml` |
| Encoded Aeneas tests and view examples | `examples/vanilla/`, `examples/views/` |

The `common/` directories contain definitions and lemmas shared by the two
variants.

## Main results

The two `big_theorems/Main.v` files provide the entry points below. The full
statements in those files specify all hypotheses and the refinement relations.

| Calculus | Theorem | Result |
|---|---|---|
| Baseline | `borrow_check_soundness` | Symbolic evaluation is sound with respect to concrete evaluation, under the stated refinement and well-formedness conditions. |
| Baseline | `main_runs` | A program whose functions pass borrow checking can run from the initial state without getting stuck. The step-indexed result admits fuel exhaustion. |
| With views | `borrow_check_soundness` | Symbolic evaluation is sound with respect to concrete evaluation, under the stated refinement and well-formedness conditions. |
| With views | `main_runs` | A program whose functions pass borrow checking can run from the initial state without getting stuck. The step-indexed result admits fuel exhaustion. |
| With views | `concrete_backward_compatible` | A vanilla concrete run from a well-typed state is also a run of its translation into the views semantics. |
| With views | `concrete_conservative` | A views run of a translated vanilla program corresponds to a vanilla run, under the theorem's typing and no-dead-entry conditions. |
| With views | `borrow_checks_backward_compatible` | A vanilla function that passes borrow checking also passes after translation. |
| With views | `borrow_checks_conservative` | If a translated vanilla function passes the views borrow check, it passes the vanilla check. |
| With views | `borrow_checks_agree` | The vanilla and views checks agree on translated vanilla functions. |
| With views | `main_runs_on_vanilla` | The views execution result applies to translated vanilla programs. |

## Supporting material

The notes describe counterexamples to earlier rules and the changes that
address them. The supplied Rocq sources contain the repaired semantics.
The counterexample notes themselves are explanatory text, not additional
machine-checked counterexample developments.

The `thesis_correspondence/` folder contains the records behind Appendix D,
“Correspondence with the Original Formalization.” `map.toml` matches our
rules to those in Son Ho’s thesis and notes their differences. `thesis.toml`
identifies the thesis rules by figure and page. See Appendix D for the
comparison in readable tables. These records help relate the mechanization
to the original formalization and are not needed to build or check the proofs.
