# Strong shift equivalence and dimension representations in Lean

A research formalization of two-sided one-dimensional shifts of finite type
(edge shifts of finite nonnegative integer matrices), their dimension
groups, sign–gyration obstructions, and conjugacy.

**Status (24 December 2026): partial results, not a proof of general
decidability.** The library gives checked conjugacy theorems on specific
domains and a number of checked structural and arithmetic results.
For arbitrary primitive matrices the solver still requires two
unproved general inputs. The main formalization uses Lean 4.28.0 and
Std; the separate rational companion uses mathlib.

See [RESULTS.md](RESULTS.md) for precise scope and theorem names.
The public statement index is [Audit/PublicResults.lean](Audit/PublicResults.lean);
the newly added obstruction and signed trace results are in
[Audit/Obstructions.lean](Audit/Obstructions.lean). The exact statements,
including all hypotheses, are available in the corresponding source
files and the Release logs.

## Latest additions

- [Countable SFT conjugacy](Notes/COUNTABLE-SFT-SE.md): a mathematical
  proof of SE sufficiency on countable SFTs, hence decidability via
  Kim–Roush. The Lean bridge lemmas are checked, but not the complete
  bridge construction.
- **[Four-state example: completed range proof](Notes/RELEASE-FOURSTATE-RANGE-2026-12-24.md).**
  For the explicit positive 4×4 matrix, the entire ordered dimension image
  is now realized by positive elementary SSE paths, and is not finitely
  generated. See `FourState.four_state_surjective`,
  `FourState.four_state_realization`, and
  `FourState.image_not_finitely_generated`. These are unconditional checked
  statements, not compatibility assumptions. The arbitrary even-r family,
  the full abstract group isomorphism, the stabilizer result, and the coding
  radius claims in [the mathematical note](Notes/FourState/Four-state-image.md)
  have not all been formalized. This does not resolve general primitive SSE.

## Build and verify

Install the Lean toolchain using elan or an existing installation of
Lean 4.28.0. In this directory run:

```sh
lake build
lake env lean -DwarningAsError=true Audit.lean
lake env lean -DwarningAsError=true Audit/PublicResults.lean
lake env lean -DwarningAsError=true Audit/Obstructions.lean
lake env lean -DwarningAsError=true KeyResults.lean
lake env lean -DwarningAsError=true Audit/Integral.lean
lake env lean -DwarningAsError=true Audit/PSPACE.lean
lake env lean -DwarningAsError=true Audit/StableTracking.lean
```

The script `./check.sh` runs this sequence. The whole-library axiom audit
enumerates the declarations in every imported SFTDimension module and
rejects omitted source modules and every transitive axiom except
`propext`, `Quot.sound`, and `Classical.choice`. The current release
audit reports **366 imported project modules, 20,706 declarations,
13,573 theorem declarations, and 5,717 definitions (including opaques)**.
These figures are counts of Lean declarations, not counts of new research
theorems. Audit.lean does not interpret mathematical hypotheses, prove
realization hypotheses, or check the independent mathlib companion.

A separate fresh kernel replay of the current SFTDimension umbrella
returned exit code 0. To reproduce it, use:

```sh
LEAN_NUM_THREADS=1 lake env leanchecker --fresh -v SFTDimension
```

Logs whose names begin with `Release` are from this checkpoint.
Other logs are historical records, not replays of the current sources.

## Layout

- `SFTDimension/`: default, Std-only Lean library.
- `SFTDimension.lean`: umbrella importing every core module.
- `Audit/`, `KeyResults.lean`, `Audit.lean`: exact theorem statements,
  scope and axiom checks.
- `Boyle/` and several companion files in the root: optional rational
  positive SSE and stabilization work using mathlib. See below.
- `Notes/`: research history and mathematical arguments; these are
  **not** Lean theorems just because they accompany them.
  `Notes/ProofCandidates/` includes the provisional general argument.
  Some older notes use stronger language than is justified by the
  checked results. The status in RESULTS.md takes precedence.
- `Arithmetic.md`, `StableTracking.md`, `UnequalDelays.md`: additional
  mathematical arguments, with the remaining formalization obligations.
- `Logs/`: recorded checks.

## Mathlib companion

Use a **separate clean copy** so that the default Std-only manifest is
not overwritten. The alternate Lake configuration pins mathlib v4.28.0.

```sh
lake -f lakefile.mathlib.toml update
lake -f lakefile.mathlib.toml exe cache get
lake -f lakefile.mathlib.toml build
lake -f lakefile.mathlib.toml env lean -DwarningAsError=true Audit/Rational.lean
lake -f lakefile.mathlib.toml env lean -DwarningAsError=true Audit/Products.lean
lake -f lakefile.mathlib.toml env lean -DwarningAsError=true Audit/Progress.lean
```

This companion was checked in an earlier checkpoint. The current run had
the Std toolchain but not the mathlib dependency cache. Its earlier
checking logs are supplied; the companion was not freshly rechecked here.
In particular, the rational theorem covers strictly positive endpoints
with nonnegative rational shift-equivalence factors. Scalar
stabilization does not establish descent to integral SSE.

## Before publishing

This release is supplied for review and possible publication by the
researcher. It has not been posted or remotely pushed. Select a license
and verify any authorship, attribution and priority claims before
public release. The repository does not assert novelty for established
results (e.g. Williams's characterization and sign–gyration
factorization), and does not assert that every intermediate construction
here is historically new. No external concurrent AI research notes were
consulted during the preparation of this checkpoint. The available
files do not establish the access history of all earlier runs.
