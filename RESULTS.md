# Results and formalization status

Lean names below are in the namespace `SFTDimension` unless noted.
[PublicResults.lean](Audit/PublicResults.lean) and
[Obstructions.lean](Audit/Obstructions.lean) list exact Lean statements.

## Conjugacy of two-sided one-dimensional SFTs is decidable

Given any two finite square nonnegative integer matrices, a terminating
algorithm answers whether their two-sided edge shifts are topologically
conjugate. The matrices may have different sizes, and their graphs may
be reducible or contain transient vertices.

The same algorithm decides strong shift equivalence (SSE) over the
nonnegative integers. In Lean, `SFTDimension.Shear.Full.run_spec` proves
both correctness statements. `Standalone.decision` states the result
directly in terms of bilateral paths and elementary matrix factorizations.
[Core theorem](SFTDimension/TotalDecision.lean) ·
[Standalone statement](Audit/Standalone.lean)

## Ordinary shift equivalence is decidable

`RawMatrixDecision.ordinaryRun` is a terminating algorithm that decides
whether any two finite square nonnegative integer matrices are shift
equivalent over the nonnegative integers. `RawMatrixDecision.ordinary_spec`
proves that it returns `true` exactly when there are nonnegative integer
factors and a lag satisfying the four shift-equivalence equations.
[Algorithm](SFTDimension/PhaseOrdinary.lean#L67) ·
[Correctness theorem](SFTDimension/PhaseFinal.lean#L45)

## Marked realization

| Result | Scope and Lean statements |
| --- | --- |
| Prescribed action for mixing shifts | For primitive matrices, `ExactRange.canonical_range` characterizes the dimension actions of time-one block isomorphisms by simultaneous signed compatibility. If the source has every least period from two onward, `ExactRange.every_map` realizes every ordered dimension isomorphism. [Lean source](SFTDimension/ExactRange.lean) |
| Prescribed action for arbitrary presentations | `Shear.Recur.Total.rawMarked_spec` tests realization of the ordered dimension map given by valid SE data. It also characterizes realization by simultaneous eventual padding of the two supplied factors. [Lean source](SFTDimension/RecurRange.lean) |
| Baker pairs | `Baker.conjugate` and `Baker.strong` give time-one conjugacy and SSE for every $k\ge 2$. `Baker.eleven` states both conclusions at $k=11$. [Lean source](SFTDimension/BakerTimeOne.lean) |

### Certificates and bounds

- **Rules and uniform bounds.** `Shear.Full.rules_iff` proves when the
  procedure returns mutually inverse local rules. `radius_iff` and
  `uniform_chain` give computable bounds on coding radius and chain
  length in terms of the two orders and an entry bound.
  [Lean source](SFTDimension/TotalBounds.lean)
- **Elementary SSE certificates.** `Peak.decideWithProof_spec` gives
  verifiable factor lists for positive instances and proves that a
  negative answer excludes every such list. `SFTCertificate.sound` and
  `SFTCertificate.complete` verify the chain-checking interface.
  [Certificate procedure](SFTDimension/PeakExport.lean) · [Checker](SFTDimension/PeakCheck.lean)
- **Shortest chains and width–length tradeoffs.** For primitive inputs,
  `RawMatrixDecision.shortest_spec` gives a shortest SSE chain when one
  exists. For endpoints whose edges all lie on cycles,
  `Peak.profile_spec` gives the Pareto-minimal width and length pairs
  and their witnesses. [Shortest chains](SFTDimension/ShortestCertificate.lean) ·
  [Width–length profile](SFTDimension/PeakFinal.lean)
- **Coding-radius lower bound.** For the explicit conjugate positive
  two-state family in `SlowLag`, the forward and inverse coding radii
  $m,r$ of any block isomorphism satisfy $n+2\le 20\max(m,r)+6$.
  [Lean source](SFTDimension/SlowLag.lean)

## Boyle’s conjecture and the mathlib companion

**Boyle’s Positive Rational Shift Equivalence Conjecture.** Let $A$ and $B$
be square, entrywise strictly positive rational matrices, possibly of
different orders. If they are shift equivalent over the nonnegative
rationals, then they are strong shift equivalent over the nonnegative
rationals. `RationalDescent.boyle_finite` proves this by giving a finite
chain of elementary factorizations with nonnegative rational factors.
[Boyle’s Conjecture 5.1](https://math.umd.edu/~mboyle/papers/ppost10sept.pdf#page=7) ·
[Lean proof](Boyle.lean#L15) · [Axiom audit](Logs/Rational.log#L13)

**Scalar stabilization.** `Stabilization.conjugate_multiples` gives
conjugacy for sufficiently divisible common scalings of strictly positive
integer matrices with a shift equivalence over the nonnegative rationals.
[Lean proof](Stabilization.lean#L35)

## Further results in the Std library

### Edge shifts and the dimension representation

| Result | Scope and Lean statements |
| --- | --- |
| Full shifts | Every ordered dimension automorphism of a full shift on a nonempty finite alphabet is realized. The result transfers along supplied SSEs. `FullRange.surjective`, `FullRange.transfer`. |
| Explicit positive 4×4 matrix | Every ordered dimension automorphism is realized by an elementary SSE loop with a time-one block code. The image is not finitely generated and contains shears with every dyadic coefficient. `FourState.four_state_surjective`, `FourState.four_state_realization`, `FourState.image_not_finitely_generated`, `FourState.shear_all_coefficients`. [Matrix and proof outline](Notes/RELEASE-FOURSTATE-RANGE-2026-12-24.md) |
| Powers | Every prescribed ordered dimension isomorphism is realized at all sufficiently large powers under the cofinal identifications, with radius 2 in the powered alphabets. `PowerLift.prescribed`, `PowerLift.realize_at`. |
| Scalar stabilization | The scaled Baker pair admits a conjugacy when $k$ or $k+1$ divides $q^t$ for positive $q,t$, with coding radius at most $t$ in both directions. `Baker.stabilized`. |
| Limits of congruence tests | An explicit positive 2×2 family has matching periodic counts, every least period, and passes the specified test at every modulus. The pairs are not shift equivalent. Certain scalings are conjugate. `NoLocalGlobal.no_se`, `passes`, `all_periods`, `stabilized`. |

The library formalizes Williams’s classical characterization of edge shift
conjugacy by SSE over the nonnegative integers in `AllSFT.conjugate_iff`
and `Williams.conjugate_iff`. [Lean statement](SFTDimension/AllSFT.lean)

### Sign–gyration and arithmetic

- **Factorization and vanishing.** `Signed.factorization` relates actual
  dimension actions to periodic orbit matchings. `Signed.chi_unipotent`
  and `Signed.Unipotent.compatible` give all-period vanishing and
  compatibility for unipotents. `Signed.TopLayers.SameTops.characters`
  gives equality of characters under explicit matching-on-tops hypotheses.
- **Simultaneous periodic obstructions.** For odd $d$, the absence of
  least periods $2d$ and $4d$ can force opposite values of the
  same sign bit. The corresponding individual equations are solvable
  under the support and orbit-count hypotheses. Given ordered dimension
  automorphisms with the prescribed characters, Lean proves exclusion
  from the image and separation of cosets. `CoupledObstruction.incompatible`,
  `individually_of_support`, `not_image`, `separate`. `GapQuotient.onto`,
  `kernel`, `quotient`, and `test` describe the simultaneous test.
- **Signed trace counts.** Every square integer matrix $T$ has an
  integer sequence $a_j$ with
  $\operatorname{tr}(T^k)=\sum_{j\mid k} j a_j$ for $k>0$.
  The signed cost of the edge $(T,I)$ at period $n$ is
  $a_n\bmod n$. The library also covers shift, power, and reflection
  costs under their respective hypotheses. `Signed.signedCount_trace`,
  `cost_time_exact`, `cost_time_trace_invariant`, `sg_shift`,
  `cost_time_power`, `reflection_time_cost`.
- **Triangular factors.** For two integer factors upper triangular in
  the same vertex filtration, retaining just their diagonal blocks
  preserves signed cost. `Signed.triangular_diagonal_keep`,
  `Signed.cost_diagonal`.
- **Finite comparison and tracking.** The library verifies finite residue
  comparison under lattice, scaling, and ideal hypotheses
  (`FilteredRadical.Action.finite_pair`), determinant-one rounding and
  short word factorization for formal series (`SeriesDeterminant.round_SL`,
  `SeriesDeterminant.small_word`), and Perron division and tracking
  estimates under stated preparation hypotheses
  (`PerronDivision.right_correction`, `StableSmallComm.one_spare`,
  `StableTrackingNorm.integral_fixed_split_bound`, `JointTracking.from_samples`).

### Congruence defects and relative realization

- **Fixed-stabilization defect.** High polynomial lift pairs exist for
  ordered dimension automorphisms of a square nonnegative matrix.
  Their stabilized class is independent of the lift, multiplicative,
  and zero on commutators. Zero defect transfers between normalized
  free presentations of a common quotient after identity padding.
  `IntrinsicDefect.concrete_high`, `HighPair.independent`,
  `HighPair.multiplicative`, `concrete_commutator_words`,
  `DefectTransport.common_transfer`. [Axiom checks](Audit/VirtualRange.lean)
- **Protected rectangular moves.** Long signed rectangular changes
  between nonnegative weighted tables give finite-window conjugacies
  preserving start times, edge types, and copy indices on tilings using
  only short arrows. The column result uses bounded arrow durations. For a supplied buffered
  route, every sufficiently late common supply stop gives a code for the
  specified steps. A closed route from a ready finite table gives a
  time-one automorphism fixing points of period at most the cutoff and
  short tilings avoiding the incoming nonloop supplier arrows.
  `Rectangle.signed_rectangle_code`, `Rectangle.Positive.Coeff.protected_column`,
  `Rectangle.Positive.LongRoute.transport`, `periodic_loop_code`.
  [Protected supply](Notes/RELEASE-PROTECTED-SUPPLY-2026-12-24.md)
- **Conditional relative range.** `VirtualRange.PositiveCompletion`
  supplies a block isomorphism with the prescribed dimension action
  that fixes the specified points whenever the action has zero defect.
  Given this hypothesis, `relative_commutator_subgroup` realizes every
  finite product of commutators. With `LayerOrders`, `relative_power`
  realizes the $h!$-th power of any ordered dimension automorphism.
  With `FiniteCover`, `finite_relative_cover` gives a list of at most
  $h!$ representatives covering the relative image cosets.
  [Theorems and hypotheses](SFTDimension/VirtualRange.lean)

### Earlier algorithms and complexity results

- **Eventual rank one.** Terminating ordinary and compatible comparison
  when either primitive input has eventual rank one.
  `FullLagLimit.compatible_iff`, `FullLagLimit.witness`.
- **Restricted conjugacy decision.** A procedure that returns
  mutually inverse block codes on positive instances in
  `WanderReturn.Combined`. This includes nonwandering shifts whose
  primitive returns have a conjugate two-vertex presentation with
  determinant $0$ or $\pm1$. `MinimalRules.decideWithRules_iff`,
  `Main.decide_with_rules`.
- **Succinct presentation complexity.** PSPACE-completeness for the
  specified circuit-encoded ordered hub instances in the formal machine
  model. `Hub.Succinct.complete`, `Hub.Succinct.Bits.complete`.
  [Complexity audit](Audit/PSPACE.lean)
- **Conditional primitive-matrix solver.** `Main.primitive_conditional`
  proves correctness with two inputs. `ConjugacyFront.FirstOnPrimitive`
  gives existence of a conjugacy from a compatible ordered dimension
  isomorphism. `LagModulus.Limit` supplies an executable uniform
  compatible-lag bound. [Exact statement](KeyResults.lean)

### Products with full shifts

Suppose two primitive matrices are shift equivalent over the
nonnegative integers and the first has a loop. Their products with the
full $q$-shift are conjugate for every $q\ge 2$. Scaling both matrices
by $q$ preserves primitivity and shift equivalence. The scaled loop has
two distinct edge copies, so a word using one copy exactly once gives
an orbit of each least period from two onward. The scaled matrices
therefore satisfy `ExactRange.se_iff_strong`.
[Lean criterion](SFTDimension/BakerTimeOne.lean#L37)

## Mathematical arguments and their Lean coverage

| Mathematical writeup | What Lean checks |
| --- | --- |
| [Countable two-sided SFTs](Notes/COUNTABLE-SFT-SE.md). The note presents a finite bridge construction proving that ordinary shift equivalence over the nonnegative integers implies conjugacy. With the cited Kim–Roush theorem, this gives decidability for countable two-sided SFTs. | `CountableBridge` checks matching capacity, the strict-drop obstruction, deterministic propagation, and the topological conclusion from supplied bridge data. Phase padding, full bridge assembly and its radius bound remain in the writeup. |
| [Four-state family](Notes/FourState/Four-state-image.md). The writeup treats the arbitrary even-parameter family, abstract group structure, stabilizers, and quantitative coding radii. | The complete dimension range and non-finite-generation are checked for the specific matrix above. `FourState.shear_min_delay` computes a minimum representative stage. The family theorem, abstract group isomorphism, stabilizer, and coding-radius results have partial Lean coverage. |
| [Coupled sign–gyration obstructions](Notes/Coupled-Sign-Gyration-Obstructions.md). The writeup gives a primitive graph construction and the character calculation for an arbitrary-rank family. | Lean checks the simultaneous obstruction, exclusion under the stated character hypotheses, and the signed trace results. The construction realizing the full data of the family is in the writeup. |

## Proposed relative realization proofs

- The [rectangular unipotent note](Notes/ProofCandidates/SFT-Rectangular-Unipotent-Realization-2026-12-24.md)
  treats a commuting integral matrix supported on a disjoint row and
  column rectangle for a strictly positive presentation. It gives the
  proposed realization fixing a proper subshift pointwise, with
  logarithmic dependence of the coding radius on the coefficient size.
- The [unipotent note](Notes/ProofCandidates/SFT-Unipotent-Relative-Realization-2026-12-24.md)
  proposes a time-one lift of any rationally unipotent ordered dimension
  action fixing a given proper subshift of a mixing SFT.
- The [finite-index range note](Notes/ProofCandidates/Relative-Virtual-Range-2026-12-24.md)
  proposes a finite quotient whose kernel lies in the dimension image of
  the pointwise stabilizer of a proper subshift. Its size bound depends
  on the shift and one admissible word absent from the subshift. The
  conditional Lean results above give the group-theoretic consequences
  of explicit completion and arithmetic inputs.
