# Two-sided shifts of finite type in Lean 4.28.0

See ../README.md for the current unipotent and lag results and audit scope. The historical notes below describe the preceding checkpoint.

Start with `KeyResults.lean`. The output in `Logs/KeyResults.log` includes the definitions, hypotheses and axiom dependencies of the main statements. The default library needs only Lean and Std.

**Status.** The general primitive decision theorem is conditional. The repository does not establish decidability for all primitive matrices, an upper complexity bound for that problem, or full realization of the dimension representation.

The accompanying UnequalDelays.md gives a separate mathematical extension of the earlier common-delay tracking argument. Its weighted cut, cycle and tracking theorems are outside the Lean audit. Arithmetic.md likewise identifies the geometric steps which still require formalization. Use the actual hypotheses in KeyResults.lean and Logs/KeyResults.log when assessing the proved scope.

## Check the sources

Run from the extracted ConjugacyChecked directory.

```sh
lake build
lake env lean -DwarningAsError=true Audit.lean
lake env lean -DwarningAsError=true KeyResults.lean
lake env lean -DwarningAsError=true Audit/Integral.lean
lake env lean -DwarningAsError=true Audit/PSPACE.lean
```

The prior audit results for the current 352-module project are described in the archive README. A fresh replay can be run with `LEAN_NUM_THREADS=1 lake env leanchecker --fresh -v SFTDimension`.

## Earlier checkpoint

The default build has 32 new modules. The key statements and their assumptions are printed in Logs/KeyResults.log. The names below are in SFTDimension.

### Exact rounding and factorization

1. **SeriesDeterminant.round_SL** proves the determinant-one rounding statement. Write M = I + P with P of positive delay a, det M = 1. For 0 ≤ r < 1 let mass be the sum of absolute coefficients weighted by r to their degree, up to a finite cutoff. Choose 0 ≤ b ≤ 1 with r^a ≤ 2b(1−r) and 2C b ≤ 1 where C = 2^d d! for size d. The construction gives E of delay a, with every entry of mass ≤ (1+4C)b at every cutoff, such that both I+E and M(I+E) have determinant one and the latter is integral. It fixes integral inputs by SeriesDeterminant.unchanged. There is no bound on M. The coefficient ring must carry the ordered ring and rounding data specified in the signature. IntegralRounding.rational supplies the latter for Rat.
   
   The initial triangular rounding adjusts the next coefficient by at most 1/2. A first-column determinant estimate and a scalar inverse then correct one column. SeriesElimination proves determinant multiplicativity for the left factor M by unit pivots and Laplace row identities, in every commutative coefficient ring. In particular round_SL discharges the additional determinant equality in the earlier intermediate lemma finish.
2. **SeriesDeterminant.small_word** proves a quantitative factorization of a d by d determinant-one integral series matrix M. Suppose M−I has delay 2a with a positive, and each entry of M−I has mass ≤ b at every cutoff at weight 0 < r < 1. Put g = 5^(d²) b. If 2g ≤ 1, r^a ≤ c and g ≤ r^a c, then M is a product of at most d²+4d elementary matrices with integral series labels of delay a and mass ≤ 2c at every cutoff. The recursive function grow n b multiplies b by five n times. Thus for b = K r^(2a) one may take c = max(1,5^(d²)K) r^a once a is large enough.
   
   Elimination costs at most d² row operations, allowing idle steps. Each pivot preserves delay and integrality. The error bound increases by a factor at most five. Pairing each remaining diagonal entry with a reserved coordinate takes four row additions. The determinant fixes the last entry. Finally the proof reverses the row operations and returns an existential list in actual product order. This list uses formal series. Truncating its entries does not in general preserve the endpoint.

### From series to physical moves

* LoopShortening proves the exact word identities for a finite contraction mesh. LoopTracking.Commutator.tracking_local reduces arbitrary conjugating prefixes to matched local root formulas and control of a single shrinking conjugated root. RoundedMesh.Scale.Shrink.make constructs the mesh by contracting finitely many prefixes, then rounding. No continuity of rounding is assumed. RoundedMesh.track proves the exact endpoint assertion for sampled paths under its local hypotheses.
* JointTracking.serialize interleaves the two walks at common times. JointTracking.from_samples gives an actual topological conjugacy from prepared endpoint graphs, a controlled initial segment, the two sampled paths with prescribed endpoint words, the local tracking data, and controlled physical expansions of single atoms. It makes no assumption that a full path of physical moves for the second segment is already given.
* SupplyTolerance.two_segments permits arbitrary positive delay and allows unbounded gains. Let L be the largest reserve threshold at constant one, and u/v the supplier rate. The second segment only needs accuracy T = floor((u/v)^L)+1. At degree j, for a positive loss x below the smaller endpoint entry require T v^j x ≤ u^j. For j ≤ L this forces x = 0 by integrality. Later the supplier bound suffices. The exact hypotheses include endpoint reserves. The first segment can use a separate active profile.
* These results leave mathematical work. In particular the analytic series group, its norm and substitution, the local conjugated root estimates, and the concrete connection of the series lemmas to the Scale and Control structures are still required. One also needs to produce the common preparation, initial segment, sampled paths and single-atom expansions for each compatible pair. No theorem in this package derives those data for all primitive pairs.

### Arithmetic and the decision boundary

* FullLagLimit.compatible_iff gives a terminating compatibility test for primitive matrices of sizes d and e when **either** matrix has eventual rank one. On success FullLagLimit.witness constructs an ordinary shift equivalence at lag (d−1)+(e−1). All ordered isomorphisms then pass the compatibility screen. This is not a conjugacy test on that entire domain.
* CosetLag.explicit_iff bounds a compatible lag by the lag of a base equivalence plus (V−1) times the largest lag of the covering list, where V is the simultaneous character table volume. The bound assumes coverage, never the existence of a compatible word. CosetLag.select returns a genuine shift equivalence on success.
* CornerLift and UnitLift treat prescribed lifts and finite images through nilpotent quotients. LoopGenerators extracts generators from a finite graph under coverage. CornerDecision.find_iff combines these ingredients, requiring CornerDecision.Supply outside the eventual rank-one case. CornerDecision.exact_obligation isolates the remaining positive realization assertion under that hypothesis.
* OrderGraph.find is an executable finite-graph test on equal sizes. Success implies compatibility. Completeness in Lean needs OrderGraph.ShortFactors. See Arithmetic.md for the mathematical argument for semisimple nonsingular time and the more general reduction to a pair of projective right ideals. ShortLayer and AtlasHeight prove the separation and coordinate estimates. The full normalization of lattice metrics, extraction of bases and construction of the general arithmetic data are not formalized.

## Main interfaces

* `SFTDimension.Main.decide_with_rules` returns the correctness statement for `MinimalRules.decideWithRules`. The program gives an answer on the domain `WanderReturn.Combined`. A successful answer contains both finite rules with least common symmetric radius. The definition of Combined and its two alternatives is printed in the log. They include the case of nonwandering shifts whose primitive component returns are conjugate to two-vertex presentations with determinant 0 or ±1. The proof of the promise supplies no search radius or candidate local rules.
* `Signed.descent_split` separates the existence of a first conjugacy from realization with a prescribed dimension action. `Signed.First` asks for the former whenever a compatible ordered dimension isomorphism exists. It does not specify which isomorphism the conjugacy should induce.
* `Signed.Effective.findBridge` searches for a compatible shift equivalence up to the supplied total lag. It returns a globally minimal compatible lag on success. `SingleLag.check_eq` proves that one lag and split suffice for the Boolean test. For a fixed forward matrix one may use the first valid reverse factor. `SingleLag.strict_lower_bound` turns failure into a strict lower bound on positive SSE length.
* `PathMass.conjugate` derives a conjugacy from endpoint preparations and an operator path. It needs a bound on the starting table and the number of signed monomials with multiplicity. For the rate a/b, delay h and count n, the length condition is 2 max(1,n) b^h ≤ a^h. The statement includes the remaining reserve and rate hypotheses. No bounds on intermediate signed tables are required. Constructing such paths and proving their numerical estimates uniformly remains open here.

## What remains for the general algorithm

1. Prove `ConjugacyFront.FirstOnPrimitive`. The theorem `LagModulus.first_iff` expresses this as coverage of every finite input box and compatible lag cutoff by some positive SSE length. Given the proposition, `liftLength` computes the least covering length. This does not bound the first compatible lag.
2. Construct an executable `LagModulus.Limit`. It only has to bound the first compatible lag on conjugate pairs, uniformly in dimensions and entry cap. `LagModulus.Upper.limit` converts any executable upper test that accepts all conjugate pairs and accepts only compatible pairs into such a bound. The alternative `ConjugacyFront.Arithmetic` requires a verified uniform packet constructor. The code checks the implication from those data, without constructing them in general. An arbitrary function obtained by classical choice would not establish computability.

`Main.primitive_conditional` combines these two inputs. The converse construction `LagModulus.ofSolver` uses an actual correct solver. These are transformations of programs and proofs. There is no inference of effective decidability from a classical existential statement. `ConjugacyFront.nonwandering_correct` and `split_correct` specify the scope of the conditional extensions.

## Rational and stabilization companion

Use a separate clean extraction for the mathlib build. Its Lake file pins mathlib v4.28.0. The recorded checks used cached mathlib and checked the companion modules in dependency order.

```sh
lake -f lakefile.mathlib.toml update
lake -f lakefile.mathlib.toml exe cache get
lake -f lakefile.mathlib.toml build
lake -f lakefile.mathlib.toml env lean Audit/Rational.lean
lake -f lakefile.mathlib.toml env lean Audit/Products.lean
lake -f lakefile.mathlib.toml env lean Audit/Progress.lean
```

`RationalDescent.boyle_finite` concerns strictly positive rational endpoints and nonnegative rational factors. `Stabilization.conjugate_multiples` gives conjugacy for sufficiently divisible scalings of strictly positive integer endpoints under the stated rational shift equivalence. Neither theorem permits removal of the scaling in general. The separate succinct hub complexity statements concern the representation and machine model printed by Audit/PSPACE.lean.


## Recovered four-state example and earlier notes (24 December 2026)

See Notes/FourState/Four-state-image.md for the explicit family with
surjective, non-finitely-generated dimension representation image, the
r=2 matrix, and the proper-subshift pointwise stabilizer result. This is
a paper proof, not an unconditional Lean result. The recovered notes also
include All-period-range.md and Delayed-correction.md. Notes/FourState/Merge.md
records the byte-for-byte source comparison; no newer file was overwritten.

## Direct congruence dials (24 December 2026)

Notes/Direct-Congruence-Dial.md gives a paper proof replacing the
signed-congruence identification in the proposed all-period realization
argument. It does not claim that the remaining positive realization
or general decision theorem is checked. No new Lean verification was
performed in this increment.
