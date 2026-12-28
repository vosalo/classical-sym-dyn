# Two-sided shifts of finite type in Lean

**Main result 1.** A total Lean **decision procedure for topological
conjugacy of two-sided one-dimensional shifts of finite type**. The same
procedure decides strong shift equivalence (SSE) over the nonnegative
integers. [Core theorem](SFTDimension/TotalDecision.lean) ·
[Statement in terms of paths and matrices](Audit/Standalone.lean)

**Main result 2.** A Lean proof of **Boyle’s Positive Rational Shift
Equivalence Conjecture**. For square, entrywise strictly positive
rational matrices, shift equivalence over the nonnegative rationals
implies strong shift equivalence over the same semiring.
[Boyle’s Conjecture 5.1](https://math.umd.edu/~mboyle/papers/ppost10sept.pdf#page=7) ·
[Lean proof](Boyle.lean#L15) · [Axiom audit](Logs/Rational.log#L13)

## Provenance and verification

Our research thread reported a proposed proof of Boyle’s conjecture
at **09:53:07 on 21 December 2026 (UTC+02:00)**. Our chronology places
Claude’s reported resolution of conjugacy on the following day. The
completed Lean proof of Boyle’s conjecture was reported at
**12:17:46 on 23 December 2026 (UTC+02:00)**.

The Boyle proof encouraged us to pursue the conjugacy problem. After
learning of Claude’s result, we reviewed the project chats for possible
consultation of that work. The instructions for the 24 December 2026
work excluded literature dated after 30 November 2026, including
Claude’s conjugacy results. To the best of our knowledge, we obtained
the decision proof without consulting Claude’s paper.

The research thread reported the general conjugacy theorem and a
successful Lean rebuild by **07:40 on 27 December 2026 (UTC+02:00)**.
A fresh local Lean check of `Standalone.decision` completed at
**10:11:39 on 28 December 2026 (UTC+02:00)**.

The conjugacy proof uses the libraries bundled with Lean. The proof of
Boyle’s conjecture uses the separate Mathlib build.

## Other Lean results

The Std library studies two-sided shifts of finite type (SFTs), their
nonnegative integer matrix presentations, and their ordered dimension groups.

- **Prescribed dimension actions.** For primitive presentations, an
  ordered dimension isomorphism is realized by a time-one block
  isomorphism exactly when it satisfies simultaneous sign–gyration
  compatibility. If the source has every least period from two onward,
  every ordered dimension isomorphism is realized.
  [Marked range](SFTDimension/ExactRange.lean)
- **Witnesses and bounds.** Positive decisions yield elementary SSE
  factors and mutually inverse local rules. The two matrix orders and
  an entry bound determine computable bounds on chain length and coding
  radius. [Chain certificates](SFTDimension/PeakExport.lean) ·
  [Rules and bounds](SFTDimension/TotalBounds.lean)
- **Baker pairs.** The explicit Baker pairs are conjugate at time one
  for every parameter $k\ge 2$, including $k=11$.
  [Baker time-one theorem](SFTDimension/BakerTimeOne.lean)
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
- **Congruence defect.** At a fixed stabilization the defect depends only
  on the ordered dimension action, and it vanishes on commutators.
  Vanishing transfers between normalized free presentations after
  identity padding. [Lean source](SFTDimension/IntrinsicDefect.lean) ·
  [Axiom audit](Audit/VirtualRange.lean)
- **Protected tilings.** A supplied buffered route of long signed
  rectangular moves gives a time-one code at sufficiently late common
  supply stops. It preserves the named starts of short tilings. With
  a ready supplier, a closed route gives a code fixing all periodic
  points of least period at most the cutoff.
  [Protected supply](Notes/RELEASE-PROTECTED-SUPPLY-2026-12-24.md)

The library also formalizes Williams’s classical characterization of edge
shift conjugacy by SSE over the nonnegative integers.
[`AllSFT.conjugate_iff`](SFTDimension/AllSFT.lean)

## Mathematical notes

- **Countable SFTs.** The note constructs a bridge from shift equivalence
  over the nonnegative integers to conjugacy, with a coding-radius bound.
  The Kim–Roush theorem then gives decidability for countable two-sided
  SFTs. Lean derives conjugacy from explicit bridge data.
  [Mathematical note](Notes/COUNTABLE-SFT-SE.md) ·
  [Lean statements](SFTDimension/CountableBridge.lean)
- **Four-state family.** The [family writeup](Notes/FourState/Four-state-image.md)
  extends the example to an even-parameter family and gives an abstract
  group description, stabilizer results, and coding-radius bounds.
- **Relative realization.** The proof candidates concern unipotent
  dimension actions and finite-index relative range for mixing SFTs,
  with pointwise fixation of a proper subshift.
  [Unipotent realization](Notes/ProofCandidates/SFT-Unipotent-Relative-Realization-2026-12-24.md) ·
  [Rectangular case and coding radii](Notes/ProofCandidates/SFT-Rectangular-Unipotent-Realization-2026-12-24.md) ·
  [Finite-index range](Notes/ProofCandidates/Relative-Virtual-Range-2026-12-24.md)

[Results and formalization status](RESULTS.md) gives a fuller inventory with
theorem names and hypotheses. [Public Lean statements](Audit/PublicResults.lean)
lists the exact signatures.

## Build and verification

The default library uses Lean 4.28.0 and Std. With elan installed, run
[`sh check.sh`](check.sh) in a POSIX shell. It builds [the core library](SFTDimension.lean)
and checks the public statements and axiom audits, including the
[standalone decision theorem](Audit/Standalone.lean).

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
