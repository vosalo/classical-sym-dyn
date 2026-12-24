# Signed polynomial moves preserve their short-period bases

24 December 2026. A proof increment for UL (SFT-Mixing-Uniform-Lag.md)
§4, following SFT-Intrinsic-Congruence-Defect.md. This gives a
detailed independent construction of the signed graph paths needed
for the high-precision implication. No numerical experiment,
solver, or new Lean typecheck was run. It is not a new unconditional
claim of conjugacy decidability.

## 1. Input and short bases

Let M(t)=sum_{a=1}^D M_a t^a be a square polynomial matrix with
integer entries, F=I-M. Assume M_a is entrywise nonnegative for
a<=b only. A *weighted short word* is a cyclic path of total
duration at most b, using named arrows from the nonnegative
coefficients of degrees <=b. Every arrow has positive duration.
An orbit basis consists of an ordering at each least period and
a chosen phase. Fix this basis on the weighted words. It is
independent of the possibly signed coefficients in degrees >b.

We use the algebraic sign-gyration cocycle sgc of Kim and Roush,
"The Williams Conjecture is false for irreducible subshifts",
Annals of Mathematics 149 (1999), 545–558, §§4–6 (Cocycle Lemma
6.1 and Factorization Theorem 6.2), arXiv:math/9907095. Their
extension agrees with the periodic SGCC on nonnegative edges;
its value at any fixed period j on an elementary signed edge
depends only on its two factors modulo a finite integer.
Their §6 allows, for example, L_j=j(2j)!.
It depends on the homotopy class of the signed RS path, hence
on its dimension isomorphism in the appropriate based groupoid.
We do not use a Perron-sign-adjusted cocycle. These are published
inputs, not claimed as new results.

If a signed adjacency matrix admits the short orbit set determined
by nonnegative short coefficients, a based signed cost is the
canonical signed cost plus the endpoint phase and ordering
corrections to those short bases. All such corrections in the
argument below are specified by actual weighted short words and
their base times. Thus they cancel when signed paths concatenate.

In the column convention, for an elementary pair A=RS,B=SR,
the standard forward code has column map tS=R^{-1}. The
corresponding inverse code has map R. Matrix products involving
a rectangular R are read on the direct limits, not as ordinary
rational inverses on the entire free space.

## 2. Prefix and suffix realizations

The prefix linearization of M of depth D has vertices (i,h),
0<=h<D. Its edges, with signed multiplicities, are:

* a tick (i,h)->(i,h+1) of weight one when h+1<D;
* a reset (i,h)->(j,0) of weight (M_{h+1})_{ij}.

The base is h=0. All zero reset weights may be retained as
formal slots. The ordinary polynomial presentation I-tA of
this matrix has internal column relations
e_{i,h}=t e_{i,h-1}. Substitution gives exactly F at the bases.
Thus its column cokernel is identified with coker F, fixing
base generators. The suffix linearization is the transpose
of the prefix realization of M^T. Its internal vertices are
indexed by target j and the number of ticks remaining to j.
Eliminating its relations gives the same F, with the same base
generators.

Padding any prefix chain by unused terminal ticks is permitted.
Each new terminal vertex is a sink, with no reset. Adding a
sink to A gives

    [[A,C],[0,0]] = [[I],[0]] [A,C],   A = [A,C] [[I],[0]].

Use the reverse edge to add that vertex; the base columns
map by the displayed inclusion. For a source addition, transpose the sink factorization and use the forward
edge whose first factor is the projection onto the old vertices. Its
column map on the limits is the inverse of that projection; the retained
base column is the unique inverse image in the limit.
These paths add no closed paths, leave base times unchanged
on the surviving two-sided paths, and identify the same short
bases. This also handles padding to a common depth.

We spell out the two split conventions. Let P have rows
indexed by old vertices and columns by new vertices, with
P_{v,c}=1 when c is a copy of v, zero otherwise.

* To in-split, distribute each incoming column of A among
  the new copies, making a matrix W with old rows and new
  columns. Then A=WP^T and A'=P^TW. The incoming split
  at the same time coordinate uses the **reverse** of the
  elementary edge with first factor P^T, so its forward
  column map is P^T: each old generator is sent to the sum
  of its copies.
* To out-split, distribute each departure row among the
  new copies, making W with new rows and old columns.
  Then A=PW and A'=WP. The ordinary forward regrouping
  is the outgoing split at the same time coordinate.
  Its inverse column map is P, sending each copy to the
  old generator.

These factorizations make sense for signed entries, including
splitting a signed integer m into 1 and m-1 or into a number
of zero entries. The positive cases are the usual graph codes.
For in-splits and out-merges below, the indicated assignment
of arrows to copies determines the factors and does not
require choosing bases by a possibly nonexistent positive
graph at a signed endpoint.

## 3. Switching linearizations without a cost

There is a signed elementary path from prefix to suffix
linearization inducing the identity on the base module.

In the prefix graph, split internal vertices by final choices
working from depth D-1 back to depth 1. At depth D-1 outsplit
one copy per reset target, even for zero weights. At each
previous depth outsplit by each reset and by each already
separated tick continuation. This is precisely an outgoing
partition with weights on the reset arrows, and weight one
on each of the duplicated tick continuations. The resulting
graph has one private path per triple (source i, target j,
duration d>=2), with all weights one except the last, whose
weight is (M_d)_{ij}. Duration-one arrows are unchanged.
All original bases have been retained, and the column map
and its inverse on base classes fix them.

On each private path transfer the last weight m backward
one step at a time. At the intervening private vertex write
the adjacency as DV, D diagonal with value m at that vertex
and one elsewhere, V obtained by assigning weight one to
its sole departure. Passing from DV to VD moves the weight
to the incoming edge. This is an elementary signed step
even for m=0. Its column map is D^{-1} on the limit, with
D the inverse map; it fixes the base columns. In a
nonnegative instance the elementary regrouping preserves
the times of base visits because the diagonal factor does
not change the vertex. It moves only the location of the
weighted choice on the private path.

Now merge the final internal vertices with common target j,
then the preceding ones, working backward toward the bases.
At each stage they have identical outgoing rows, so this is
an inverse incoming split. The resulting graph is exactly
the suffix realization: weight M_d[i,j] on the first arrow
of the path, followed by the shared suffix ticks. The base
column map is still identity.

All the constructions retain slots for zero-weight paths.
They use only duplication, addition, and the specified
transfer of one integer weight at a time. Consequently
replacing the coefficients by congruent integers gives a
corresponding path with factors congruent entrywise.

If all coefficients are nonnegative, the path preserves
the names of the weighted arrows, in the sense that their
individual labels are transferred along the private paths
and the intervals between base visits are unaltered.
A private path with multiplicity m can also be refined into
m private unit paths through outgoing splits backwards from
its last tick; reverse this when needed. This identifies
the linearizations with the usual edge shift of the
weighted graph (private interior per actual edge) without
moving a base visit. In particular these identifications
have the evident short orbit bases even when some long
weights are zero.

For a signed input with nonnegative short coefficients,
lift all negative high weights to congruent nonnegative
weights modulo a common modulus for the desired costs
through b. The construction above with the lifted weights
is nonnegative, its factor pairs are congruent to those of
the signed construction, and all short words have the
same labels as before. Thus, relative to the bases fixed
in §1, the signed switch has **zero based signed cost**
through b. This includes padding before or after a switch.

## 4. A single polynomial root

Let i!=j and d>0. Left multiplication by x_ij(t^d)
replaces F with F'=I-M' where

    M'_i = M_i - t^d e_j^* + t^d M_j,

and other rows are unchanged. The following explicit
signed RS path induces the column isomorphism x_ij(t^d).
Take prefix depth D>=d and at least the degree of M.
Extend just the i-chain through depth D+d-1 by unused ticks.

1. In-split the j-base into retained j and j', putting
   one unit from the reset (i,d-1)->j into the new column
   of j'. The retained coefficient is m-1 if the original
   signed weight was m. All other arrivals go to retained j.
   The outgoing row is duplicated, so resets out of either
   copy still target retained bases. The map on the original
   j-base is e_j -> e_j+e_{j'}.
2. In-split each interior vertex (j,h), 1<=h<D, in
   ascending order, assigning its new copy the tick from
   the preceding copy of the j-chain. All resets out of
   the copies still target retained bases. These splits
   do not change images of base generators.
3. The first copy j' and vertex (i,d) have identical
   incoming columns: their only predecessor is (i,d-1)
   with coefficient one. Merge them by the inverse of an
   outgoing split, summing their outgoing rows. This
   maps e_{j'} to e_{i,d}. Now the next two tick vertices
   of the copied j-chain and the i-chain have identical
   incoming columns (their unique predecessors have just
   been merged). Merge them too, and continue for the
   entire copied chain.

The resulting graph is the prefix realization of M'
with possibly differing padded chain depths (which can
be equalized by adding unused ticks). The reset of degree
d from i to j lost one unit, and every reset of the old
j-chain occurs additionally at the corresponding depth
shifted by d in the i-chain. No other change occurs.
In the end e_{i,d}=t^d e_i, hence the induced column
map on base generators is exactly

    e_j -> e_j+t^d e_i,  e_a -> e_a for a!=j.

This proof includes negative and zero selected m: the
incoming split is the matrix identity in §2 and the
transformed graph is defined over Z. There is no need to
have an available positive unit at the signed stage.
If M is nonnegative and m>=1, the entire path is
nonnegative. On the weighted edge shift it implements
forward grouping of the single selected arrow of duration
d with its successor. Named pairs are ungrouped by the
inverse. Because i!=j, the selected arrow cannot follow
itself and grouped pairs do not overlap.

**Short cost.** Suppose d>b. Choose nonnegative lifts of
the high coefficients congruent to the original ones modulo
the common Kim–Roush modulus, leaving the low coefficients
unchanged and choosing m>=1. Perform the same construction
with those lifts, keeping the same padding, copy positions,
and partitions. All corresponding elementary factor pairs
are congruent: the difference m-1, all duplicated columns
and rows, and all sums are computed by the same integral
expressions. In the nonnegative path no periodic word of
period <=b uses the selected arrow. Its durations, its base
times, and its original labels are therefore preserved.
The based cost of that path through b is zero. Congruence of
the factors proves the same for the signed path.

If the desired root is x_ij(-t^d), apply the construction
backwards starting from its signed endpoint; for the
nonnegative lift at that starting endpoint choose the
selected unit there. The common short names are the same
since the polynomial difference has delay >=d>b.
Independent lifts are allowed for consecutive signed moves;
their endpoint corrections depend only on these common
short names, not on the lifted high coefficients.

For a right root x_ij(t^d), transpose the construction for
x_ji(t^d) on F^T. This is now a suffix-to-suffix signed path.
The transposed in-splits are outgoing splits. On base classes
the retained copy is an inverse image of the old base, since
the pullback projection of the outgoing split sends that
retained copy to the old generator. The transposed out-merges
are inverse incoming splits; both merged vertices are
nonbases, and base columns are fixed. Padding and the
prefix/suffix switch preserve base columns as above. Thus
the right polynomial move induces **identity** on the
column modules. In the positive case the code groups the
selected edge with its predecessor, with the same short
word argument. Long signed right roots have zero based
signed cost too. Transposition of the entire factorization
here is followed in the same graph direction, using the
appropriate transpose elementary code/inverse as in §2.
No inverse of a singular rational time operator is used.

**Lemma (signed long roots).** Any finite sequence of
left and right signed monomial polynomial roots whose
degrees are all greater than b, beginning with a polynomial
presentation with nonnegative coefficients through b,
has a signed RS path between its linearizations. The column
map on the quotients is the product of its left roots.
Relative to the common weighted short names its cost is
zero through b. Prefix/suffix switches can be included at
any stage. All intermediate low coefficients remain
unchanged, and common low bases cancel at consecutive
signed endpoints.

This gives a direct proof of the symbolic input that was
left to check in §5 of SFT-Intrinsic-Congruence-Defect.md.

## 5. High-precision comparison

Suppose F_1,F_2 are nonnegative weighted presentations
(padding by identity slots is harmless), agreeing modulo
t^k, and LF_1=F_2 R with L,R elementary and both identity
modulo t^k. Let k>=2b+2. Suppose

    [L] = [R] in G_k^infinity.

Stabilize to a rank where this equality holds. In a still
larger rank replace the exact pair by

    diag(L,L^{-1}),  diag(R,L^{-1})

acting between F_1 plus identities and F_2 plus identities.
The left map on the cokernel is unchanged. The first
matrix is a product of late roots explicitly: put
a=t^(b+1) I, c=(L-I)/t^(b+1). The four-block identity
from SFT-Intrinsic-Congruence-Defect.md expresses
diag(L,L^{-1}) with block labels a,c,-L^{-1}a,-Lc,
all divisible by t^(b+1). For the second matrix the
additional factor diag(R L^{-1},I) belongs to the stable
normal subgroup N_k. Each of its conjugate root factors
is a product of ordinary roots of delay at least b+1
by splitting its label t^k into the two delayed factors
and using the elementary commutator formula in UL §3.1.
Equivalently use the explicit spare-coordinate version in
StableTracking.md. Only stabilization in the forward
direction is required in this argument.

Split these polynomial labels into signed monomials.
Apply the left product and the inverse right product
to the polynomial presentation. Every root exceeds b
in duration. The signed long-root lemma gives a signed
RS path inducing the same U, with zero signed cost in
the common low bases. By the published signed
factorization/cocycle theorem the cost depends on the
induced isomorphism, so the original map has zero cost
through b. This establishes the high-precision implication
without an assumed positive realization of U.

## 6. Recover the exact signed-cost identification

Take the intrinsic congruence defect of the original
normalized pair in C_k. By the preceding note, the
rotation classes g_{i,k}, 2<=i<=k, give its unique
decomposition

    delta = sum_{i=2}^k d_i g_{i,k},  d_i mod i.

Here g_{i,k} is the defect of t^{-1} on the isolated
length-i cycle, with any normalized lift (and sign
convention fixed there). Adjoin disjoint isolated cycle
models with inverse rotations -d_i to the pair. All
models have normalized lifts at precision k. By centrality
and stabilization their defect classes add, so the
combined difference class at k is zero. A signed
permutation can move any pair of model positions to
their disjoint blocks without changing a central class.
Use the high-precision implication on the combined pair.

An isolated length-i cycle contributes signed cost only
in coordinate i, where t^{-1} gives -1. Disjoint union is
additive when the bases are ordered by component at both
endpoints (for signed costs take congruent nonnegative
lifts blockwise). Adding identity slots changes no periods.
Therefore

    chi_j(U) = -d_j mod j,   2<=j<=b.

There is no assumption that the normalized pair is
already realizable by a positive path. Thus for k>=2b+2
the signed costs through b vanish **if and only if**
the intrinsic difference class vanishes on reduction to
C_b. The proof uses the cyclic-layer calculation of UL
§3.1 and the published K_2 order formula to identify the
rotation basis as in the preceding note. Alternatively,
the upper bound and the high-precision argument together
give faithfulness by the isolated-model argument of the
original UL §4, avoiding the deep published K_2 result
for this purpose.

This closes the signed comparison implication using explicit
matrix graph factorizations. It does NOT prove that every
compatible pair admits a positive comparison: the graph
preparation, supply and analytic exact tracking of UL
§§6–9, and the arithmetic coverage of §§10–11 must still be
integrated into an independently checked proof. The
argument is mathematical, not yet a new Lean theorem.

## 7. Additional review of the positive graph step

I reviewed the cycle-extraction ordering in UL §6.2. The
following invariants justify the finite clearing passes,
including duplicated incoming arrows and restoration of
tagged hub connections.

Consider an ordinary vertex i with a selected loop of
degree d. Its outsplit creates principal vertex c with the
principal d-loop and a d-arrow c->i; all other departures
of i remain on the old side. Keep the designated copied
hub entrances. Clearing other arrivals u->c forward
duplicates the continuation through the principal loop
at longer duration and creates the bypass u->i, also
longer. The principal loop itself is not selected. No
new short arrival to c from itself is created. After
this clearing, all unretained arrivals into c below
raw precision are gone. Expanding c->i forward can create
additional c-loops only using a late i->c arrival, and
so these additional loops are late. The reserved exits
at i give distinct exits at c, now of length E+d+j.
Clearing surplus nonloop departures from c backward
uses, below raw precision, only the retained entrances
or the principal loop. These give bypasses from the hub
and longer departures from c. The original loop survives,
and no new short arrival to c is created.

Each selected arrow is a nonloop and every concatenation
increases its duration. The processing of active ordinary
edges of a given degree creates ordinary edges only of
strictly larger degree: copied arrivals between ordinary
vertices before selecting d had degree >=d, and clearing
them adds a positive degree. A formerly isolated cycle
interacts only by late edges or via hub tags. No grouping
removes a visit to the hub. Thus all these operations
terminate to any specified finite degree, and preserve
the hub first-return language with the names transformed
by actual time-one recodings. The subsequent ordinary
arrival/exit cleanup similarly consumes only surplus
hub-incident edges and leaves all core tags.

The tail bound can be formulated without assuming that
every transient vertex is essential. For each nonhub
vertex u retain one entrance and exit of lengths p_u,q_u.
Appending the named connectors to any internal path
from u to v produces a first-return word of length
p_u+duration+q_v. The first and last edges recover the
chosen u,v and the path, so this is an injection across
all pairs, including empty paths (where u=v). Each such
word extends to a two-sided point by periodic repetition
of the hub word. Since the recodings fix hub visits and
their times, counts and their weighted bounds by the
original first-return series follow. This is the
justification needed for UL (5) and the uniform ordinary
square estimate.

These checks support the proposed preparation but are not
a fresh end-to-end proof of all the analytic tracking and
arithmetic parts. The next high-value step is to isolate
a quantitative positive-realization theorem on the two
physical split graphs, integrate all previously separate
estimates in its hypotheses, and check its actual exact
endpoint in the Lean formulation.
