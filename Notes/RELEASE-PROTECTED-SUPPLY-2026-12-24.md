# Relative symbolic realization of a buffered signed route

24 December 2026. `ProtectedTiling.lean` and `ProtectedSupply.lean`
formalize positive completion of a supplied buffered route.

## Precise mathematical result

Use a finite weighted directed multigraph: an edge type i=(u,v,k) is
an arrow from u to v with duration k+1, and its copies are numbered
0,...,A_i-1. A weighted tiling records the start time, directed edge type
and copy index of each arrow. It presents a two-sided edge shift by
subdividing each arrow into its private path of length k+1.

Fix a cutoff w. A selected arrow is **long** when its extra-degree
k is at least w (duration >w). A short tiling uses only arrows of
duration <=w. A signed rectangular row change is a list of positive
and negative arrow types, counted with multiplicity, with no source
of a selected arrow equal to a target of a selected arrow. Its algebraic
effect is to add or subtract the result of replacing one copy of i by
all concatenations i,j with its successors j. Column changes are the
time-reversed version. They are defined on signed integer tables, and
the intermediate signed tables need not be admissible weighted graphs.

**Theorem A (named relative scheduling).** If two nonnegative tables
are related by a signed rectangular row change with all selected
arrows long, the indicated signed rectangle has a time-one conjugacy
obtained by actual elementary positive expansions to a common table
and inverse expansions on the other side. Both directions preserve
the entire named start set of every short tiling.
The column version holds for finite weighted graphs; compositions
and inverses preserve the same property.

**Theorem B (relative positive completion of an already buffered route).**
Let F be a checked supplier recurrence, s its supplier vertex and e its
seed degrees, as in PositiveSupply. Suppose a finite signed route is
given as data, each of its nodes satisfying Buffered F s e and each of
its signed rectangular moves long. Row moves do not select a source
s; column moves leave the supplier row fixed in aggregate. The initial
table is a finite polynomial table. For every sufficiently large
common supply stop q, each node becomes nonnegative after the same
supplier program. There is a time-one reversible finite-window map
of the prepared endpoint tilings, given by exactly the transported
signed steps, preserving the named start sets of every short tiling
in both directions.

The common supply stop may depend on the whole finite route, which may
contain signed intermediate tables.

If the route is closed, the original finite weighted graph supplies
the seeds and loops (Ready), and the same preparation is used at the
two ends, its composite, conjugated back by that preparation, is an
actual automorphism. It fixes:
1. every point of positive period <=w, regardless of the preparation's
   radius;
2. every tiling with durations <=w using no nonloop incoming arrow
   to the supplier s.
The latter need not be periodic.

## Proof

An elementary expansion selects copy zero of a nonloop arrow c and
replaces each occurrence of c and its immediately following arrow by
one paired letter. The inverse unpacks these letters. Single letters
survive, with copy indices decremented only among copies of the
selected type after the removed copy. Paired letters have duration
strictly larger than c. Hence when c is long no short tiling contains
it, no paired letter can occur in a short output tiling, and the short
single letters keep both their start times and copy indices. More
generally a tiling avoiding the selected *type* (not just one index)
has its entire named start set preserved, irrespective of duration.

For a signed rectangle split into disjoint positive and negative
parts, the common count table is nonnegative: at any type consumed by
one list the other does not subtract it. Sort each list by nondecreasing
duration. Availability of the first due copy follows because no
remaining selection of equal or longer duration could supply it.
The other operand rows are unchanged by rectangularity. Inductively
perform the actual labelled expansions. The two sides reach the same
table, and all short starts agree there, so they agree across the
composite. The proof records permutations of the selected lists and
the actual finite composition of the labelled elementary maps.

For column operations reflect the tiled intervals (start i of length
l becomes start -i-l), reverse the directed edge and retain its copy
index. This map squares to identity on names, and preserves shortness.
It transfers Theorem A to columns without changing the unit of time.
The reflected code is a particular conjugacy, with its finite radius
specified by the earlier reversal theorem.

The supplier program is a list L of nonloop arrows into s, and its
correction depends only on row s. In a supplied row move with positive
and negative selections P,N, the transported lists are
P ++ times(N,L), N ++ times(P,L), where times concatenates matching
arrows. The original lists are long and every new concatenation has
duration strictly greater than its original selected arrow, so the
transported lists remain long. In a supplied column move, the lists
are unchanged. Positivity at each node follows from the existing
buffer absorption theorem; take a common sufficiently large q by
induction over the whole route. Cancellation of overlapping lists
is exact on every integer-valued weight function of the selected
types (in particular each type's signed multiplicity), not only the
change in the coefficient table. Cancelling by sublists and sorting
by permutations retains the exact signed selection data in the code.

A positive p-periodic tiling has all lengths <=p: the next occurrence
of any arrow is p time units later, and cannot overlap the first.
Every translation-invariant finite-window rule preserves a prescribed
period, even if its radius exceeds that period. Thus preparation
carries p-periodic tilings to short tilings for p<=w, the interior
code fixes them, and inverse preparation returns the original point.
For the second relative conclusion the preparation uses only incoming
nonloop supplier arrows. A tiling avoiding those types survives the
preparation by the elementary avoidance lemma, so shortness is
preserved and the same conjugation argument applies.

## Lean statements

* `Merge.elementary_avoids_type`, `Merge.elementary_protects`:
  preserve named starts for the actual elementary labelled maps.
* `ExpansionCode` is an inductively recorded composition of the
  specific zero-index elementary expansions. `RowCode` includes the
  two actual expansion lists, their permutations and equality of the
  final map with their composite. `signed_rectangle_code` proves
  existence of such a code preserving named starts.
* `columnMap_protects` checks the actual reflected code;
  `ProtectedChain.periodic_conj` covers finite compositions.
* `cancelLists_exact` retains sublists and signed multiplicities
  independently of the count table.
* `LongStep.Code` records the exact supplied lists, and `LongRoute.Code`
  recursively records the composite for the given signed route, whose
  constructors live in Type rather than Prop.
* `LongRoute.transport` gives the protected actual code at every
  sufficiently late common supply stop.
* `LongRoute.periodic_loop_code` retains the exact supplier list
  permutation, the expansion code of preparation, the transported
  route code, and the equality of the final code with the conjugated
  interior map.

These results give the symbolic maps and pointwise fixation for a
given buffered signed route. The
[virtual-range proof candidate](ProofCandidates/Relative-Virtual-Range-2026-12-24.md)
constructs a route from a prescribed dimension action and identifies the
dimension action of its labelled code.

## Verification

Reproduce the checks with Lean 4.28.0 from the repository root.

```sh
lake build
lake env lean -DwarningAsError=true Audit/ProtectedSupply.lean
lake env lean -DwarningAsError=true Audit.lean
```

The full default build completed with 381 jobs. The full audit
counted 379 modules and 21,816 declarations, including 14,446 theorems.
Only the standard Lean axioms propext, Classical.choice and Quot.sound
were reported. The new targeted audit also passed with warnings as errors.
