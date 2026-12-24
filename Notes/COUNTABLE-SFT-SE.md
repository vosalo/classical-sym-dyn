# Ordinary shift equivalence classifies countable two-sided SFTs

24 December 2026. A reconstructed proof, independent of the unavailable earlier
Codex proof. This resolves Question 1 in Salo–Törmä, *Complexity of Conjugacy,
Factoring and Embedding for Countable Sofic Shifts of Rank 2*, arXiv:1408.6695,
if the argument below is correct. The result is for SFTs, not arbitrary
countable sofic shifts. No claim of priority is made.

## Theorem

Let A and B be finite nonnegative integer matrices whose two-sided edge
shifts are countable. Then ordinary shift equivalence over the nonnegative
integers is equivalent to strong shift equivalence, and hence to topological
conjugacy. In particular conjugacy of countable two-sided one-dimensional SFTs
is decidable.

The new implication is SE => conjugacy. Given a nonnegative SE witness it
constructs a time-one conjugacy via a finite labeled graph, without invoking
any positive-realization conjecture for mixing SFTs.

## Proof

**1. Graph structure.** Delete vertices and edges not used by bi-infinite
paths. Equivalently, repeatedly remove sources and sinks; these deletions
are elementary SSEs (factor through the remaining coordinates). Empty
shifts are handled separately. Every strongly connected component of either
remaining graph is a directed simple cycle, with exactly one internal edge
leaving and entering each vertex, or a singleton with no self-loop. Indeed,
if a cyclic SCC branches, two different return paths from a branching vertex
can be chosen with distinct first edges and repeated to equal lengths.
Arbitrary bi-infinite concatenations give uncountably many edge paths.
Conversely in a graph of the asserted form a bi-infinite path visits a finite
chain of distinct SCCs, eventually follows a cycle on both ends, and is
specified by finitely many finite paths, waiting times and a time origin.
In particular each path is eventually periodic in both directions. Call
vertices on cycles cyclic. Write a(i), b(j) for the respective unique cyclic
successors of cyclic vertices.

**2. Matching cyclic vertices.** Take an SE witness
The equations in row convention are
AR=RB, BS=SA, RS=A^ell, SR=B^ell.
Let p be a common positive multiple of all cycle lengths in both graphs.
Increase ell to a positive multiple of p by replacing R by A^q R, leaving S
unchanged. If i is cyclic, (A^ell)_{ii}=1. Thus there is exactly one j with
R_{ij}=S_{ji}=1. This j has (B^ell)_{jj}>=1 so is cyclic and
(B^ell)_{jj}=1. Conversely every cyclic j is paired with exactly one i.
Denote the resulting bijection by pi.

For cyclic i,k in the same SCC, there are paths in both directions. Since
S A^m R=B^{ell+m}, any A-path of length m from i to k yields a B-path of
length ell+m from pi(i) to pi(k), by the two unit matching entries. The
reverse implication uses R B^m S=A^{ell+m}. Thus pi carries cycle components
bijectively to cycle components. With k=a(i) and m=1, uniqueness of the internal
B-path of length ell+1 gives pi(a(i))=b(pi(i)). If R_{i,pi(k)}>0 for cyclic
i,k, then (A^ell)_{ik}>0 by multiplication with S. For i,k in the same
cycle this forces k=i (ell is a multiple of the cycle length). In particular
the only R copies within matched SCCs are precisely the single matching
copies at phases (i,pi(i)).

**3. Saturate the positive entries at one common time.** Write d for the
number of A-vertices and choose L=(d+1)p, positive and divisible by p.
Replace R by R'=A^L R, retaining S. This has lag ell+L; its matching columns
at cyclic vertices are unchanged because the original unit matching copy
survives (A^L)_{ii}=1 and S_{pi(i),i}=1. In what follows omit the prime.

Suppose i,j are cyclic, R_{ij}>0 and j != pi(i). Put k=pi^{-1}(j).
Then i,k are on distinct cycles and some A-path from i to k has length
ell+L, by RS=A^{ell+L}. In the graph on pairs (vertex, residue mod p),
choose a shortest path from (i,0) to (k,0). Its length m is at most dp-1,
and is a multiple of p. Write t for the first departure time from i's cycle.
The first t edges are internal, so the departing edge is from a^t(i) to
some vertex v outside that cycle. The remaining tail has length m-t-1.
Follow that tail by (t+1) mod p internal edges at k, ending at
a^{t+1}(k). The resulting v-to-a^{t+1}(k) path has length divisible by p,
at most dp+p-2 < L. Extend by full turns at its endpoint to length L.
Consequently in R'=A^L R_old we have
R'_{v,pi(a^{t+1}(k))}>0.

This proves: for every off-match orbit of simultaneous cyclic phases
(i,j)->(a(i),b(j)) on which R has a positive entry, some phase has an
external input to the local pairing cell with endpoints
(a^t(i), b^{t+1}(j)): an A-edge leaving its cyclic SCC, followed by an
R-copy. This statement does not require the other entries of the phase
orbit to be positive. If any is zero, no cycle of bridge states can
traverse that phase orbit.

**4. The bridge graph.** For every i,j' choose a bijection between the finite
sets of pairs A-edge i->i' followed by an R-copy i'->j', and R-copy i->j
followed by a B-edge j->j'. This is possible by AR=RB. The bridge vertices
are the R-copies; a paired tile
       (alpha: i->i', r': i'->j') <-> (r: i->j, beta: j->j')
creates an edge r->r' labeled by alpha,beta. The two projections are
one-block codes onto graphs A and B.

Every directed cycle in the bridge projects to closed walks in A and B,
so both projections stay inside their cyclic SCCs. If these SCCs are
matched the only available R-copies are the single matching copies.
Reserve the pairing between two internal edges along each such matched
phase and the corresponding R-copies; all these reservations occur in
different cells. They create exactly the desired diagonal cycles.

**5. Remove all off-match cycles.** Fix an orbit O of simultaneous cyclic
phases (i,j)->(a(i),b(j)) with unmatched cycles. At a given phase, a bridge
edge staying in O requires an internal A-edge and internal B-edge, both
unique. Therefore the subgraph of internal edges on the R-copies over O
has indegree and outdegree at most one. For each phase it uses only the
local pairing cell (i,b(j)), and no cell belongs to two phase orbits
(because internal cyclic successors and predecessors are unique). Different
phase orbits and the reserved diagonal pairings can thus be handled
independently.

If some phase has no R-copy there are no internal cycles. Otherwise choose
an interface with a nonzero external-input count, supplied by step 3.
Here is an explicit choice of bijections without searching for splices.

At each phase interface write p0 for the number of copies at (i,j),
p1 for the number at (a(i),b(j)), and x,y for the respective external
input and output counts in the cell (i,b(j)). The equality of cell
cardinalities is p1+x=p0+y. Index the copies at each phase from zero.
At every ordinary interface match min(p0,p1) internal pairs, matching
equal indices. At the selected interface x>0 and p0>0, match
k=min(p0-1,p1) internal pairs, pairing source index h+1 with target
index h for 0<=h<k. At both types of interfaces
p0-k<=x and p1-k<=y. Pair the unused internal outputs with distinct
external inputs and the unused internal inputs with distinct external
outputs. The remaining external cardinalities agree, so complete
the bijection arbitrarily. This proves that the prescribed internal
matchings are always feasible, not just partial pairings.

Along any internal bridge path the copy index is nonincreasing at all
interfaces, and strictly decreases at the selected interface. A directed
cycle would traverse the whole phase orbit and hence that interface,
which is impossible. Repeat for all phase orbits. External edges cannot
participate in cycles since their projections leave cyclic SCCs; pairs
with a transient endpoint cannot be on cycles either. Hence the only
directed cycles left in the entire bridge graph are the reserved
diagonal cycles.

An alternative choice is to splice internal cycles into paths at the
chosen interface, using an external input paired to a missing-outgoing
state. Swapping that pairing with the outgoing arc of a cycle breaks
the cycle and extends the path. The index construction above is simpler.

**6. The projections are conjugacies.** Every A-vertex has a nonzero row of R:
RS=A^{ell+L}, and the trimmed A-graph admits paths of arbitrary length from
each vertex. Every B-vertex has a nonzero column of R similarly by SR.
For a finite A-path choose an R-copy at its right endpoint, then use
the bijections backwards (an A-edge and the next R-copy uniquely specify
the previous R-copy and the B-edge). This lifts any finite A-path to the
bridge graph. Compactness, or a diagonal subsequence of lifts on [-n,n],
lifts every bi-infinite A-path. The B version uses forward determination
from a starting R-copy. Thus both projections are surjective.

Every infinite directed path in the finite bridge graph eventually
remains on one of its simple cycles (in either direction), since there
are no other cycles. If two bridge paths have the same A-projection they
both eventually use the reserved diagonal R-copy at each future A-vertex.
They therefore share an R-copy at some common sufficiently late time.
The backward-deterministic local pairings now identify every earlier
bridge edge and state. Taking arbitrarily late common times identifies
the entire bridge paths. The B-projection is injective by the reversed
argument with arbitrarily early common times. Both projections are
continuous bijections of compact Hausdorff edge shifts, commuting with
time-one shifts. Their composition gives a conjugacy X_A -> X_B.

By Williams' theorem this gives strong shift equivalence of the trimmed
matrices, hence of the originals. The other direction SSE => SE follows
by composing elementary factorizations. Kim–Roush's decision algorithm
for ordinary SE over nonnegative integers therefore decides the countable
SFT conjugacy problem.

## Effectiveness and references

Cyclic SCCs, p, the shortest paths in the finite residue graph and all
finite bijections and splices are effective. Given SE data this is a
constructive algorithm for a conjugacy. No runtime bound for the SE
decision procedure is asserted. There is also a direct local-rule bound. Let M be the number of
non-diagonal bridge vertices, counted with R-copy multiplicity. Each can
occur at most once in any bridge path, since a repeated vertex gives a
closed walk through it. If two lifts have the same A word on [0,2M+1],
then among the 2M+1 state times 1,...,2M+1 at least one is diagonal
in both lifts. Their A-source vertices at that time are identical; hence
they have the same bridge state there. Backward propagation identifies
the edge at zero. Thus the A-to-B code has memory zero and anticipation
at most 2M+1. For the inverse use the 2M+1 state times -2M,...,0
and forward propagation; the inverse has memory at most 2M and anticipation
zero. In particular both symmetric radii are at most 2M+1, even when
M=0. The finite rule tables can be constructed by lifting finite words.
No restriction on cycle periods,
Cantor–Bendixson rank, or the number of transient vertices was made.

- V. Salo and I. Törmä, arXiv:1408.6695, §6, Question 1.
- M. Boyle, *The work of Kim and Roush in symbolic dynamics*, §2,
  https://www.math.umd.edu/~mboyle/papers/kimsymreview.pdf. This records
  the Kim–Roush decision theorem for arbitrary square nonnegative integer
  matrices.
- R. F. Williams, classification of edge shifts by SSE.

## Status

The six-step argument is an ordinary mathematical proof, not yet a full
Lean theorem. SFTDimension/CountableBridge.lean verifies the interface
capacity inequalities, the impossibility of a closed walk with a strict
index drop, the two deterministic propagation lemmas and the final
topological implication from surjective projections and uniquely marked
vertices with no returns to unmarked vertices to strong shift equivalence
(including the derivation of cofinal shared states). The construction of
the padded SE phase data, assembly of the finite bridge, surjectivity,
and the explicit radius bound still need to be connected end-to-end in Lean. The
Kim–Roush decision theorem is a cited external result. It is not a claim
about arbitrary countable sofic shifts (the presentation there can identify
different edge paths), nor about general SFT conjugacy. The key distinction
from the mixing case is that every bridge cycle projects to deterministic
cyclic SCCs, making the internal transition graphs partial matchings.
