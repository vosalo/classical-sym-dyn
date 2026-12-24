# Scope of the results

The names below are in the namespace `SFTDimension` unless otherwise
specified. A theorem described as “checked” has a Lean proof in the
current standard-library build; any listed hypothesis is part of the
theorem. The historical priority of research-level statements has not
been independently established.

## 1. New proofs in this checkpoint

### Exact signed time costs

Let (T) be any integral square matrix, with no primitivity,
nonnegativity or invertibility assumption. There is an **integral**
sequence (a_j) (computed recursively using integer division), uniquely
determined at positive indices by

```text
tr(T^k) = sum_{j | k, j > 0} j * a_j,    k > 0.
```

In particular the signed time-edge cost satisfies

```text
cost(T, I; n) = a_n mod n,    n > 0.
```

Here the cost is the formal signed sign–gyration cost of the edge
((T,I)), not a claim that a signed clock itself defines an SFT.
The integrality proof uses a nonnegative congruent lift at each
index (k). Congruence of traces gives congruence of the previously
determined weighted counts and then exact divisibility of the last
numerator by (k). The recursion is defined in Lean and the trace
identity is proved for every (k>0). Uniqueness follows immediately
by induction on (k) in the displayed recurrence. The sign of the
shift convention is checked against the actual nonnegative block map.

- `Signed.signedCount_trace`: exact recurrence.
- `Signed.cost_time_exact`: cost from signed counts without supplying
  counts or a separate trace hypothesis.
- `Signed.cost_time_trace_invariant`: only the traces through period
  (n) matter, even across different matrix sizes.
- `Signed.sg_shift`, `Signed.cost_time_nonnegative`:
  the actual nonnegative shift contributes its least-period orbit
  count modulo (n).
- `Signed.cost_time_power`: for invertible integral (T) with
  integral inverse (V), the edge ((T^{k+1},V^k)) has
  ((k+1)) times the cost of ((T,I)).
- `Signed.reflection_time_cost`: for the signed trace data of
  (x^d+1), this gives the cost of ((T^d,V^{d-1})) as (d) at
  period (2d), zero elsewhere. The exact trace and inverse hypotheses
  appear in the signature.

Source: `SFTDimension/SignedTimeCost.lean`.

### Simultaneously triangular signed factors

If two integral factors are upper triangular with respect to the same
vertex filtration, deleting all strictly off-diagonal blocks of both
factors leaves their signed cost unchanged. No identity requirement on
diagonal blocks remains. The proof first keeps every periodic tile in a
nonnegative lift, then uses signed congruence.

- `Signed.triangular_diagonal_keep`:
  the periodic embedding proof.
- `Signed.cost_diagonal`: the integral signed conclusion.

Sources: `SFTDimension/TriangularKeep.lean` and
`SFTDimension/CostBasis.lean`.

### Simultaneous-only obstruction

For odd (d), suppose no orbit has least period (2d) or (4d).
A requested character equal to (d) at (2d) and to zero at (4d)
cannot be realized by a single periodic matching. The two requirements
demand opposite values of the same sign bit. Yet a row supported at
doubles of odd lengths with at least two orbits passes every
individual periodic equation.

- `CoupledObstruction.incompatible`: impossibility of one simultaneous
  periodic system.
- `CoupledObstruction.individually_of_support`: each equation is
  independently realizable with its own periodic system.
- `CoupledObstruction.not_image`: for a supplied ordered integral
  dimension automorphism with the indicated characters, the
  actual dimension representation cannot realize it.
- `CoupledObstruction.separate`: for a supplied family of maps indexed
  by subsets of a finite set and having the specified independent
  character pulses, every two distinct members belong to distinct
  cosets of the actual image.

Source: `SFTDimension/CoupledObstruction.lean`.
The primitive graph construction and the calculation identifying the
characters of all its actual dimension automorphisms remain in the
mathematical note `Notes/Coupled-Sign-Gyration-Obstructions.md`.
The present Lean proofs do not yet establish those existence claims;
in particular they do not prove the full arbitrary-rank family from
scratch. The graph note supplies a proposed direct mathematical proof
and the trace and triangular lemmas above close several of its
formalization dependencies.

### Earlier source recovery

Seven previously separate arithmetic modules are now imported, built
and included in the whole-library audit: `BetweenLattices`,
`NilImage`, `ScaleInverse`, `SmallResidue`, `BoundedCorrection`,
`MutualCorrection` and `EntryMap`.
In particular `FilteredRadical.Action.finite_pair` proves that two
mutual inclusions of the specified nilpotent type suffice for
exact comparisons in bounded residue lists, under the displayed
lattice, scaling and ideal hypotheses. This does not construct
all required lattices or uniform height bounds for arbitrary matrices.

The zero-kernel characterization and coordinate quotient for
the simultaneous missing-period test (`GapQuotient.onto`,
`GapQuotient.kernel`, `GapQuotient.quotient`, `GapQuotient.test`)
are also checked. They were already in the preceding Lean library,
not new formalizations of this run.

## 2. Selected earlier results, freshly audited

| Result | Main Lean statement(s) | Scope |
|---|---|---|
| Williams characterization | `AllSFT.conjugate_iff`, `Williams.conjugate_iff` | All finite nonnegative matrices / primitive matrices respectively; not an algorithm for SSE. |
| Signed sign–gyration factorization | `Signed.factorization` | Actual dimension characters and periodic matchings; necessity. |
| Unipotent vanishing | `Signed.chi_unipotent`, `Signed.Unipotent.compatible` | Every positive period; does not by itself realize unipotents. |
| Rational top comparison | `Signed.TopLayers.SameTops.characters` | Under the explicit matching-on-tops hypotheses, relative characters agree at every positive period. |
| Dimension range for full shifts | `FullRange.surjective`, `FullRange.transfer` | Positive alphabet size and, for transfer, supplied SSE to the full shift. |
| Realization on large powers | `PowerLift.prescribed`, `PowerLift.realize_at` | Any ordered dimension isomorphism at all sufficiently large powers, exact prescribed action under the cofinal identifications, radius 2 in powered alphabets for the latter theorem. Does not descend from powers to the original shift. |
| Baker after scalar/full-shift stabilization | `Baker.stabilized` | If (kmid q^t) or (k+1mid q^t), the scaled matrices admit a conjugacy with coding-radius bounds (t) in both directions. No cancellation of the factor. |
| Failure of local-global tests | `NoLocalGlobal.no_conjugacy`, `NoLocalGlobal.passes`, `NoLocalGlobal.stabilized`, `NoLocalGlobal.all_periods` | Explicit strictly positive 2×2 family, no ordinary shift equivalence, the indicated congruence tests at every modulus and conjugacy after certain scalar stabilizations. All periods occur and counts agree. In particular these data alone do not decide actual conjugacy. |
| Compatibility at eventual rank one | `FullLagLimit.compatible_iff`, `FullLagLimit.witness` | Terminating ordinary/compatible comparison when either primitive input has eventual rank one. Not a general conjugacy test. |
| Actual decision with rules on a restricted domain | `MinimalRules.decideWithRules_iff`, `Main.decide_with_rules` (in KeyResults.lean) | For `WanderReturn.Combined`. Includes nonwandering shifts whose primitive returns have a conjugate 2-vertex presentation with determinant 0 or ±1. The proof supplies no external search bound. |
| Succinct presentation complexity | `Hub.Succinct.complete`, `Hub.Succinct.Bits.complete` | Specific circuit-encoded ordered hub instances, formal machine/space model; see Audit/PSPACE.lean. **Not** PSPACE-completeness for ordinary binary-encoded arbitrary primitive matrices. |
| Formal series rounding and factorization | `SeriesDeterminant.round_SL`, `SeriesDeterminant.small_word` | Exact determinant-one rounding, and small integral word with at most (d^2+4d) atoms under stated delay and mass bounds. Formal series, not automatically physical finite graph moves. |
| Perron division and tracking | `PerronDivision.right_correction`, `StableSmallComm.one_spare`, `StableTrackingNorm.integral_fixed_split_bound`, `JointTracking.from_samples` | Algebraic division and tracking estimates, and realization from the supplied preparations and controlled paths. No general construction of the required preparations. |

See `Logs/ReleasePublicResults.log` and
`Logs/ReleaseKeyResults.log` for the printed statements.

## 3. Mathematical arguments not fully formalized

- **Four-state family:** The r=2 range theorem and non-finite-generation
  statement have now been fully checked in the positive-SSE model:
  `FourState.four_state_surjective`, `FourState.four_state_realization`,
  `FourState.image_not_finitely_generated`. In particular the previously
  missing identification of the physical recut action with the specified
  shear is proved by `FourState.shear_image`, and all its dyadic multiples
  are realized by `FourState.shear_all_coefficients`. The paper note
  `Notes/FourState/Four-state-image.md` treats the arbitrary even-r family,
  the abstract group isomorphism, pointwise stabilizers, and quantitative
  coding radii; those additional statements are not claimed kernel-checked
  in their entirety. `shear_min_delay` proves a minimal representative
  stage, not by itself a coding-radius bound. See
  `Notes/RELEASE-FOURSTATE-RANGE-2026-12-24.md` for the exact new results.
- **Countable SFTs:** `Notes/COUNTABLE-SFT-SE.md` contains a reconstructed
  mathematical proof that SE implies SSE for countable two-sided SFTs,
  including arbitrary cycle periods and transient vertices. In combination
  with the Kim–Roush SE decision theorem this decides their conjugacy
  problem. The explicit bridge uses nonincreasing copy indices with one
  strict drop per unmatched phase orbit. Given an SE witness, both local
  radii are bounded by twice the number of non-diagonal bridge states plus
  one. The new `SFTDimension/CountableBridge.lean` checks the matching
  capacity and strict-drop obstruction, deterministic propagation,
  eventual marking and final topological implication (`marked_conclude`).
  The full phase-padding and bridge-assembly argument is not yet a Lean
  theorem. This is not a decision theorem for arbitrary countable sofics
  or general SFTs. The earlier Codex proof was not recovered.
- The arbitrary-rank coupled-obstruction construction is in the note
  described in §1. The Lean exclusion and signed-time calculations
  are partial formalization of that note.
- The mathlib companion's `RationalDescent.boyle_finite` concerns
  strictly positive rational matrices with a nonnegative rational SE.
  `Stabilization.conjugate_multiples` concerns divisible positive
  scalings. Both have earlier axiom-check records; these were not
  rerun in this checkpoint. In particular this package should not
  be described as a new formalization of the full Boyle problem if
  the formulation under discussion has weaker hypotheses.
- The archived uniform-lag and positive-completion arguments remain
  proof candidates; the main conclusions have not been checked.
  Their presence in the archive is not an assertion that the
  missing realization and arithmetic theorems are correct.

## 4. The exact decision boundary

Two independent missing general inputs are explicit in
`KeyResults.lean`:

1. `ConjugacyFront.FirstOnPrimitive`: a compatible ordered dimension
   isomorphism between primitive inputs implies existence of a first
   genuine conjugacy. Realization of a *specified* ordered
   isomorphism is stronger and must be proved separately. The
   positive integral realization / physical tracking construction is
   the main mathematical gap, not just Lean syntax.
2. `LagModulus.Limit`: an executable uniform compatible-lag bound.
   There are several checked reductions to finite comparison or
   lattice-covering data. General construction and effectiveness of
   these data is not proved in the repository.

`Main.primitive_conditional` gives a correct solver from these inputs.
There is no unconditional decision theorem for arbitrary primitive
matrices, no such theorem for all SFTs, and no certified EXPTIME or
PSPACE bound for the usual general input model in this release.
The nonwandering component and restricted wandering reductions
do not establish a general reduction covering every SFT.

The highest-value target is still positive realization for a
simultaneously compatible pair, with a precise finite integral
intermediate presentation (or an explicit finite path of moves);
bounds and effectiveness of the arithmetic comparison are a second
independent target. An algorithm or proof for stabilization or powers
cannot replace these statements.

Theorems in the default project are verified with the standard
Lean axioms only. This does not imply the above unproved inputs.
