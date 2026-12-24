# Strong shift equivalence and dimension representations in Lean

This repository contains Lean formalizations and mathematical notes on
two-sided shifts of finite type (SFTs), their nonnegative integer matrix
presentations, and their ordered dimension groups.

## Lean results

- **Williams’s characterization.** Two edge shifts are topologically
  conjugate exactly when their matrices are related by strong shift
  equivalence (SSE) over the nonnegative integers. See [`AllSFT.conjugate_iff`](SFTDimension/AllSFT.lean).
- **Dimension representation.** The range is the full group of ordered
  dimension automorphisms for every full shift on a nonempty finite alphabet
  and for [one explicit positive 4×4 matrix](Notes/RELEASE-FOURSTATE-RANGE-2026-12-24.md).
  In the four-state example, Lean constructs elementary SSE loops realizing
  the automorphisms and proves that the image is not finitely generated.
- **Sign–gyration obstructions.** Lean formalizes sign–gyration
  factorization and proves that, under the stated orbit-count hypotheses,
  periodic matching equations can be individually solvable and jointly
  incompatible. It also derives signed time costs from integer trace
  counts. See [the obstruction audit](Audit/Obstructions.lean).

## Mathematical notes

- **Countable SFTs.** The [countable-SFT note](Notes/COUNTABLE-SFT-SE.md)
  presents a proof that ordinary shift equivalence over the nonnegative
  integers is equivalent to conjugacy for countable two-sided SFTs. This
  yields decidability using the cited Kim–Roush theorem. Lean checks the
  [bridge lemmas and the conclusion under explicit bridge hypotheses](SFTDimension/CountableBridge.lean).
  The full bridge construction and coding-radius bound are in the note.
- **Four-state family.** The [family writeup](Notes/FourState/Four-state-image.md)
  extends the example to an even-parameter family and gives an abstract
  group description, stabilizer results, and coding-radius bounds.
  The checked range and non-finite-generation statements concern the
  specific matrix linked above.

[Results and formalization status](RESULTS.md) gives a fuller inventory with
theorem names and hypotheses. [Public Lean statements](Audit/PublicResults.lean)
lists the exact signatures.

## Build and verification

The default library uses Lean 4.28.0 and Std. With elan installed, run
[`sh check.sh`](check.sh) in a POSIX shell. It builds [the core library](SFTDimension.lean)
and checks the public statements and axiom audits. The
[latest saved audit](Logs/2026-12-24-fourstate-range-summary.txt) records
374 project modules and the axioms `propext`, `Quot.sound`, and `Classical.choice`.

The optional [mathlib companion](lakefile.mathlib.toml) covers rational
positive SSE and scalar stabilization. To check it, run these commands
from a separate checkout. The alternate configuration pins mathlib v4.28.0.

```sh
lake -f lakefile.mathlib.toml update
lake -f lakefile.mathlib.toml exe cache get
lake -f lakefile.mathlib.toml build
lake -f lakefile.mathlib.toml env lean -DwarningAsError=true Audit/Rational.lean
lake -f lakefile.mathlib.toml env lean -DwarningAsError=true Audit/Products.lean
lake -f lakefile.mathlib.toml env lean -DwarningAsError=true Audit/Progress.lean
```

[Verification logs](Logs/) include earlier checks of the companion.
