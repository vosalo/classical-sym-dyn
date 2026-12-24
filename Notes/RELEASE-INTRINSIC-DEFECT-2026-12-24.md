# Intrinsic congruence defect, fixed stabilization, and virtual range

24 December 2026. The Lean results concern congruence defects on
ordered dimension groups and relative realizations under the hypotheses
listed below. The [repository provenance](../README.md#provenance)
records the instructions for this work.

## Congruence defects

Work over P=Z[t], with normalized injective free presentation F of a
module W (F congruent to I mod t). The type `Normal T h` is a finite
product of actual square-zero transvections with the factor t^h, through
a fixed scalar module T, not an assumed abstract relation. The scalar
space is concrete free rank one in the ordered dimension group instance.

1. `IntrinsicDefect.trivial_factor`: if a high lift pair L,R satisfies
   LF=FR and L induces identity on the quotient, then there exists an
   actual module map S of delay h with L=I+FS, R=I+SF. The proof factors
   L-I through the injective relation module by exactness; normalization
   of F ensures S retains the delay.
2. `four_shear` and `trivial_pair`: diag(L,R^-1) belongs to the high
   normal subgroup after one fixed doubling. Explicitly, with U,V the
   upper/lower shears, it equals
   U(F)V(S)U(-L^-1 F)V(-R S). The two lower labels vanish modulo t^h,
   and the upper labels cancel modulo t^h. The identity holds on the
   module automorphisms.
3. `HighPair.independent`, `.multiplicative`, `.difference_zero`, and
   `.commutator_zero`: the doubled class of diag(L,R^-1) depends only
   on the quotient action. The class is multiplicative and abelian.
   The pre-existing diagonal lemma gives that diag(A,A^-1)
   is high-normal for high A. Thus
   the two block placements of A have the same class. Move one factor
   to the other block, where it commutes literally with the remaining
   factor. The class of every commutator is consequently zero, with
   the calculation taking place in fixed rank.
4. `concrete_high`, `concrete_independent`, `concrete_words` and
   `concrete_commutator_words` instantiate the statements on the actual
   ordered dimension group of every square nonnegative matrix A, even
   singular A. They construct exact relation-preserving high pairs and
   extract finite late-word witnesses in a fixed stabilization. For the
   commutator U Z U^-1 Z^-1, such algebraic witnesses exist at every
   delay for arbitrary U and Z.
5. `DefectTransport.common_transfer`: for *any two* normalized free
   presentations of the same quotient module, a zero-defect pair
   transfers after adding one identity block of the other rank to each.
   The generator-change map C identifies the stabilized projections and
   exactness supplies its relation partner D. Conjugate the pairs by
   C and D separately. Their doubled defect changes by conjugation by
   diag(C,D), hence preserves normality. The identity padding also
   preserves normality letter by letter. In particular the defect
   comparisons apply algebraically between I-tA and a normalized
   weighted preparation.

## Virtual range and commutator consequences

`VirtualRange` has an exact model for relative realization: a reversible
finite-window two-sided edge-shift map with a signed RS traversal
carrying the specified dimension action and fixing every point of Y.
The Lean statements use the following hypotheses.

* `LayerOrders` states the exponent bounds of the congruence layers in
  the actual free module. `factorial_normal` and `factorial_defect`
  prove the factorial exponent by induction, assuming these bounds.
* `PositiveCompletion` states that a zero-defect prescribed action
  lifts to a relative block isomorphism. `relative_power` then yields
  realization of U^(h!) with h independent of U.
* `FiniteCover` is a complete list of at most h! representatives of
  defect classes. `finite_relative_cover` proves the index bound from
  a supplied list and positive completion.
* `relative_commutator_subgroup` proves that every finite product of
  commutators in the ordered dimension group lifts relative to Y under
  `PositiveCompletion`. The proof uses vanishing of the commutator defect.

The [relative virtual-range proof candidate](ProofCandidates/Relative-Virtual-Range-2026-12-24.md)
gives the analytic tracking and graph supply argument for positive
completion. The Lean statements above take `PositiveCompletion`,
`LayerOrders`, and `FiniteCover` where specified.

## Verification

The Lean 4.28.0 build completed with 379 Lake jobs. The audit reported
`propext`, `Classical.choice` and `Quot.sound`.

```sh
lake build
lake env lean Audit/VirtualRange.lean
```
