# Update: countable SFT conjugacy and the explicit four-state family
24 December 2026. This checkpoint predates the
[completed four-state range formalization](RELEASE-FOURSTATE-RANGE-2026-12-24.md).

- The [countable SFT proof](COUNTABLE-SFT-SE.md) works for arbitrary periods
  and transient vertices. It reduces conjugacy to ordinary SE, using
  the established Kim–Roush theorem. The note includes the phase-count
  saturation, an explicit matching with strict index decrease, and a
  local-rule radius bound.
- FourState.lean proves positivity, the six positive RS factorizations
  and relative dimension lifts, weighted preparation and common
  expansions at every depth, and the ordered shear automorphisms with
  their minimum representative delays.
- CountableBridge.lean checks the finite matching capacity, exclusion
  of cycles with a strict index drop, eventual marked states and
  topological conclusion under explicit bridge hypotheses.
- The incremental Std build and axiom audit covered 366 modules,
  20,706 declarations, 13,573 theorems, and 5,717 definitions including
  opaques. The audit found only standard Lean axioms. The
  [preceding release note](RELEASE-2026-12-24.md) records the earlier
  build and kernel replay.
