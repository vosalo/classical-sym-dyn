# Four-state example: completed dimension-range proof
24 December 2026

## What changed

The preceding release had separate Lean proofs that the weighted recut
loop was a time-one conjugacy and that a prescribed shear was an ordered
dimension automorphism. It did **not** prove that the two were related.
That gap has now been filled. Furthermore, the centralizer/units argument
has been formalized, so the exact r=2 example has a complete positive-SSE
dimension range proof, including non-finite-generation.

Let
```
A = [1048 1032 1016 1000
     1032 1048 1000 1016
     1008 1008 1048 1032
     1008 1008 1032 1048].
```
It is positive and hence primitive. Put u=(1,-1,0,0)^T,
v=(0,0,1,-1)^T, N=u v^T. The Lean stationary limit uses row actions.

**Theorem.** Every ordered dimension automorphism of A is induced by a
finite path of elementary nonnegative integer SSEs from A back to A.
Moreover, its dimension image is not finitely generated. Indeed no
finite list of ordered dimension automorphisms, even ones not assumed to
be in the image, generates all the realized maps.

Each such path supplies a time-one block-code isomorphism along that same
path, not a conjugacy only for a power of the shift. By the classical
identification of elementary SSE codes with their dimension action, this
is the dimension representation of the mixing edge shift. The formal
interface is `Path` and `PeriodicAction.Traversal`, not an assertion that
an arbitrary symbolic code is automatically paired with a prescribed
dimension map.

The exact Lean endpoints, all in namespace SFTDimension.FourState, are:

```lean
theorem four_state_surjective (U : Iso A A) : InImage U
theorem four_state_realization (U : Iso A A) :
    ∃ F, PeriodicAction.Traversal A A U.act F
theorem image_not_finitely_generated :
    ¬ ∃ L : List (Iso A A),
        ∀ U : Iso A A, InImage U → Generated L U.act
theorem shear_all_coefficients (n : Nat) (z : Int) :
    ∃ U : Iso A A, InImage U ∧ IsShear U.act n z
```

The last formula is I + (z/16^n)N in the stationary rational
description. It realizes every dyadic coefficient. The paper's group
description for r=2 is Z^3 × (Z/2)^2 × Z[1/2], and follows from the
centralizer calculation in the companion note. The precise abstract
group isomorphism as an endpoint has not yet been formalized.

## Proof structure

1. **Track physical recuts by elementary factors.** A unit-time graph
   with delay chains is used, not a time-rescaled graph. Split one selected
   incoming edge away into a spare vertex and regroup it. The two
   factorizations are explicit. One orientation fixes the base dimension
   generators; the transposed one adds the prescribed downstream delayed
   generator. Moving along a duration chain preserves the base class in
   both orientations. This handles arbitrary duration and does not
   silently identify two maps that merely have the same endpoints.

2. **Exact common expansions.** The preparatory row moves add supply
   at every required duration. Both the positive and negative parts of
   N fit the rectangle condition, and they have a common expansion in
   each orientation. The base-preserving orientation undoes the other
   change of table; the tracked orientation produces the shear. The
   composite returns to the original four-state graph via an elementary
   embedding and its inverse. Uniqueness on the four stage-zero basis
   generators, and commutation with delay, identifies the entire map.
   This proves shear_image at every q>0; shear_image_all includes q=0.

3. **All coefficients.** AN=NA=16N and N²=0. Shears at a fixed depth
   add coefficients under composition, including negative coefficients
   using inverse maps. Changing depth multiplies the coefficient by 16.
   Thus every integer z at every depth n is realized by a positive path.

4. **Surjectivity.** Take any ordered dimension isomorphism and obtain
   positive SE representatives T,V with a lag and a delay correction.
   On p=(1,1,1,1), w=(1,1,-1,-1), u and v, the eigenvalues of A are
   4096, 64, and the Jordan block with diagonal 16 and off-diagonal 16
   (row convention). Solving the commuting equations gives
   T p = a p, T w = b w, T u = c u + d v, T v = c v, in row-vector
   notation. From TV=A^lag, a is a positive power of two including 1,
   and b,c are signed powers of two. (The SE equations also ensure they
   are nonzero.) The five relative RS loops already constructed realize
   each separate doubling and either permitted sign change, thus give
   the required diagonal action. Pick n and z so that 2 z c = 16^n d;
   this is possible because c is a signed power of two. The exact
   delayed shear after the diagonal loop yields the off-diagonal term d.
   The four test vectors determine the full map: their rational span is
   all of Q^4, and equality of stage representatives is checked using
   injectivity of A. Finally apply the prescribed inverse-time correction
   using the elementary clock path. This realizes the original U.

5. **Non-finite-generation, without assuming the full group classification.**
   A commuting integer representative has Jordan action (c,d) with
   c≠0. The normalized shear ratio is d/c minus the representative
   delay. Padding adds an integer to d/c, so the denominator of d/c
   is independent of the choice of representative. For any finite list
   of ordered dimension automorphisms and inverses, take a common
   nonzero integer denominator D. It remains a denominator for every
   word: the ratios add under composition. For the realized depth
   q+1 shear, the representative has c=16^(q+1) and
   d=(q+1)c+2. Any such D would have to satisfy
   16^(q+1) | 2D for every q>0, which is impossible. The Lean proof uses
   only integral divisibility, not a computational estimate or a
   subgroup finite-generation assumption.

## Code map

- TrackedRecut.lean: two positive elementary factors for a recut;
  row_recut and col_recut.
- TrackedDelay.lean: the common hybrid duration linearization; slide,
  trim_all, orientation, etc., preserve base generators.
- TrackedWeighted.lean: row_step, col_step, including the actual
  delayed added class and direction of the induced map.
- TrackedRect.lean: two-step pairs and common rectangles; endpoint
  embedding into the countdown graph.
- FourStateTracked.lean: concrete preparation, shared rectangles and
  recut_loop; identifies shear_image with its exact action.
- FourStateInfinite.lean: integral Jordan calculation, denominator
  invariance, and image_not_finitely_generated.
- FourStateShears.lean: shear_all_coefficients, shear_image_all.
- FourStateRange.lean: centralizer_four, four_unit_data, the positive
  diagonal and shear construction, four_state_surjective and
  four_state_realization.

## Verification

Run the following from the root of the Lean project:

```sh
lake build
lake env lean -DwarningAsError=true Audit.lean
lake env lean -DwarningAsError=true Audit/PublicResults.lean
```

The full imported environment passed the audit: 374 project modules,
21,487 declarations, 14,266 theorems, 5,787 definitions including
opaques. The only axiom dependencies are propext, Classical.choice
and Quot.sound. Both principal endpoints were printed and checked.
No fresh clean rebuild was performed for this incremental release.
No computational research (solver/search/benchmark) was run.

## Relation to the research program

This gives the negative answer to the finite-generation question in
Boyle–Schmieding, *Symbolic dynamics and the stable algebra of matrices*
(arXiv:2006.01051v3), Problem 7.8.4. The example answers the range
question for this particular primitive matrix, not for all matrices.
It does not rely on any sign–gyration sufficiency conjecture or on
a general lifting theorem. No historical priority claim is made.

The next theoretical target is to abstract the tracked, physical
positive recut calculus beyond this disjoint-support square-zero case.
Merely having a signed integer or rational equality does not give the
required supply and delay tracking; the main bottleneck in arbitrary
primitive SSE is still the general positive realization of an allowed
dimension map. In particular this argument does not resolve the
Baker k=11 conjugacy, general mixing SFT decidability, general SFT
decidability or complexity. The fixed-subshift stabilizer and radius
statements for the family remain in the mathematical note and have not
been entirely checked in Lean.
