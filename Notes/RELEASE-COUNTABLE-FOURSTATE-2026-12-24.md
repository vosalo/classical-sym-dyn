# Update: countable SFT conjugacy and the explicit four-state family
24 December 2026. This checkpoint predates the
[completed four-state range formalization](RELEASE-FOURSTATE-RANGE-2026-12-24.md).

- The [countable SFT proof](COUNTABLE-SFT-SE.md) works for arbitrary periods
  and transient vertices. It reduces conjugacy to ordinary SE, using
  the established Kim–Roush theorem. The note includes the phase-count
  saturation, an explicit matching with strict index decrease, and a
  local-rule radius bound.
- Added FourState.lean, which proves positivity, the actual six positive
  RS factorizations and relative dimension lifts, all-depth legal
  weighted preparation and common expansions, the ordered shear
  automorphisms and their minimum representative delays. The central
  identification of the weighted code's dimension action is NOT yet
  kernel-checked; the complete dimension-image theorem remains a
  mathematical proof note.
- CountableBridge.lean checks the finite matching capacity, exclusion
  of cycles with a strict index drop, eventual marked states and
  topological conclusion under explicit bridge hypotheses.
- Both new modules built, and the full imported environment passed the
  axiom audit: 366 modules, 20706 declarations, 13573 theorems, 5717
  definitions including opaques. Only standard Lean axioms. The
  incremental audit is fresh; the earlier clean rebuild/replay record
  remains in the previous release note. No fresh full clean rebuild
  or mathlib companion verification was performed.
