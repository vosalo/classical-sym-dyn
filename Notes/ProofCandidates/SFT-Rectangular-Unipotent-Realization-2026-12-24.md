# Realizing rectangular unipotents in positive mixing shifts, relative to a proper subshift

24 December 2026. Proof candidate.

## Result

Let A be a strictly positive integral d-by-d matrix, with edge shift X_A and column dimension module G_A = coker(I-tA) over Z[t,t^{-1}], where t is inverse time. Let U,V be disjoint subsets of its vertex set. Let N be an integral matrix supported on U x V and satisfying AN=NA. Let Y be any proper subshift of X_A (including the empty subshift).

**Theorem.** For every integer k, the dimension automorphism I+t^k N is induced by a time-one automorphism of X_A that fixes Y pointwise. For fixed A,U,V,Y, there is a constant C such that the automorphism and its inverse can be chosen with coding radii at most

    C (1 + |k| + log(1 + ||N||_max)).

Here the radius is in unit edge coordinates, and ||N||_max is the maximum absolute entry. In particular, if R_{U,V} is the additive group of all integral matrices supported in U x V and commuting with A, the image of the pointwise stabilizer of Y contains the entire subgroup

    { I + sum_j t^j N_j : N_j in R_{U,V}, finitely many j in Z }.

The formula means an action on G_A, not an assertion that the displayed representation of each action is unique. All products of two such increments vanish.

The construction extends the
[four-state shear example](../FourState/Four-state-image.md) using the
spectral gap on the subgraph that remains after deleting the selected
source vertices.

## 1. Weighted recuts

A named edge of duration a means a private chain of a unit edges; its name and offset are an equivalent unit alphabet. Write a weighted presentation F=I-M(t), with M_{ij}(t) counting edges i -> j by duration. Eliminating the private internal vertices presents the column dimension group by F. A generator e_j denotes pasts of a fixed future beginning at j, and moving its time-zero cut back a unit multiplies by t. Splitting pasts by the last edge gives e_j=sum_i M_{ij}(t)e_i. This also follows directly from the stationary column direct limit for the subdivided adjacency matrix.

If E=t^a e_i e_j^T (i != j), selecting one actual edge i -> j of duration a and grouping it with every successor gives the weighted presentation (I+E)F. Every occurrence is grouped; two selected occurrences cannot be consecutive. The pair retains both names and all ticks, so the resulting code and inverse are sliding block maps for the original time-one shifts. The reverse grouping, with all predecessors, gives F(I+E). The same constructions work for several selected arrows whose source and target sets are disjoint, with their sum in place of E.

For the forward grouping the column action is I+E. In fact pasts of a fixed future starting at j split according to whether the last edge is the selected edge. In the first case the cut moves from j to i at time -a, providing t^a e_i in the new presentation. In the second case the cut survives at j; these pasts are precisely all the new pasts of the fixed future at j. Other generators remain unchanged. For predecessor grouping, if each vertex has an unselected departure, choose the fixed future there to start with such a departure. The cut survives for all pasts, which correspond bijectively to the new pasts, and the action is identity. This is the only case of the predecessor calculation needed below. Parallel-name identifications preserving endpoints and lengths act trivially on these classes.

All these operations give time-one conjugacies. In the common expansions below, arrows of duration strictly below the selected duration remain available with their old names. A path consisting only of such short arrows maps to the identically named path, since it includes no selected occurrence.

## 2. A spectral gap forced by the rectangle

Put W=vertices minus U and C_0=A_{W,W}. The case N=0 is trivial, so assume N != 0. Since U and V are disjoint N^2=0. The positive Perron right eigenvector r of A satisfies Nr=0: commutation and simplicity make Nr a scalar multiple of r, and nilpotence forces that scalar to vanish. Consequently a nonzero row of N must contain at least two nonzero entries, so W has at least two vertices. Similarly, using the positive left Perron vector, |U|>=2.

For every m>=0, A^m N=N A^m has rows supported in U (by the right-hand expression) and columns supported in V (by the left-hand expression). If y is a row of N restricted to W, the corresponding row of NA^m restricted to W equals y C_0^m, by induction, since no coordinate outside W survives at any step. Furthermore

    y C_0^m r_W = (NA^m r)_i = 0.

Let mu be the Perron root of C_0. It is at least 2, since this is an all-positive integral matrix of size at least 2. Let p,q be its positive right and left eigenvectors. Taking the Perron limit of mu^{-m} y C_0^m r_W gives (y p)(q r_W)/(q p)=0. Thus y p=0. The row hyperplane annihilating p is C_0-invariant and its spectral radius is strictly smaller than mu. Fix 1<theta<mu larger than that spectral radius (if it is smaller than 1 this is harmless). By Jordan form or the finite-dimensional spectral-radius estimate there is a constant K depending only on A,U such that

    ||A^m N||_max = ||N A^m||_max <= K ||N||_max theta^m       (m>=0).

This inequality is uniform over all commuting N in the indicated rectangle. It is the key additional fact: the number of arrows available through W grows strictly faster than the coefficients of the time-delayed version of the very shear that has to be realized.

## 3. A marker prefix that can be avoided by any proper subshift

Choose distinct vertices r0,s in W. Choose a loop a at r0 and a two-edge return path b=r0 -> s -> r0. Both exist since A is strictly positive. Denote the final edge of b by beta; it is a nonloop and differs from a.

Take a word absent from Y, extend it at both ends to a path D based at r0, and, if necessary, append one loop a so |D| is even. This is possible by strong connectivity. Choose K0>|D| and K0>=1. Choose any q0>=1 and put

    L_2=a^{K0} b D b^{q0},
    L_1=a^{K0} b^{1+|D|/2+q0}.

They have equal lengths and endpoints, L_1 lies entirely in W, and Y avoids L_2. Both end in beta. Neither contains a second occurrence of a^{K0}: the b fences contain no a edges and |D|<K0. It follows that neither word has a proper nonempty suffix equal to a prefix of either word. Indeed a suffix of length at most K0 ends with beta and cannot be all a; a longer overlap requires a second occurrence of a^{K0}. The words are distinct unless D is itself a power of b. If necessary append a^2 to D (preserving even length and containment of the forbidden word), and then choose K0. This forces distinctness.

The simultaneous interchange J of all occurrences of L_1 and L_2 is an involutory automorphism. Occurrences are disjoint by the nonoverlap property; no new occurrence can overlap a replacement except the replacement itself, by the same property. Hence J(Y) avoids L_1. It is also inert. For each vertex choose a fixed future constantly traversing one of its loops. As beta is a nonloop, no swapped occurrence can have its final edge at nonnegative time on any of these past sets. Thus every interchange is strictly in the past, preserves the vertex at the cut, and fixes the chosen future. Since J is involutory it maps the entire past set onto itself for each vertex. The past generators e_j are therefore fixed. The same proof works when Y is empty, though a marker is not then needed.

## 4. Preparing exponentially many long arrows

Start with F=I-tA. For each i in U choose one edge i -> r0, and extend precisely this chosen arrow along the successive edges of L_1 by forward grouping. At each step group the chosen arrow with all successors, leaving all offshoots as separate (short) edges and choosing just the desired continuation for the next step. Every selected target lies in W. This leaves a distinguished arrow i -> r0 of duration h=1+|L_1|, whose expanded name contains L_1. All other arrows created have duration at most h. All W rows remain untouched throughout.

Now fix n>h. From each distinguished arrow extend every descendant that ends at a vertex of W and has duration below n, stopping earlier on reaching U. Thus at length n the number of descendants from i to w in W is exactly (C_0^{n-h})_{r0,w}. At length n select floor(half of these) for each i,w and expand once more. Keep the others. All resulting edges have duration at most n+1. By the positive Perron limit of C_0 and since every w in W has a loop, there is c>0 depending on A,U and h, but not n or N, such that for every sufficiently large n:

    at each (i,w) in U x W, both duration-n and duration-(n+1)
    edge counts are at least c mu^n.

(The duration-(n+1) count can be bounded just using the selected arrows ending at w and one loop there.) Every arrow of duration at least n contains L_1 in its expanded name; no other edge got that long. This construction selects only arrows with sources in U and targets in W. Therefore the product of its left multipliers is P=I+B with B supported in U x W: every pair of increments has zero product. Writing G=P F for the prepared presentation, the preparation has dimension action P.

The reservoir is the untouched subgraph on W.

## 5. Two actual common expansions at high delay

Choose n>=max(k, h+1), n sufficiently large. Put N_n=A^{n-k}N and X=I+t^n N_n. By section 2, both N_n and N_n A are supported in U x V, have integral coefficients, and have max norm at most K ||N||_max theta^{n-k+1} (increase K if needed). Moreover B N_n=N_n B=0 by disjoint supports. Since N_n commutes with A, we have

    G'=X G = G X = G + t^n N_n - t^{n+1} N_n A.

Because theta<mu, we can choose n with c mu^n > 2 K ||N||_max theta^{n-k+1}. Supply from section 4 then proves G' admissible as a weighted graph with nonnegative counts, and enough arrows of duration n remain on both sides for the selections below. All W rows are unchanged. Every vertex of U has unselected departures: for example the supply at duration n in each column of W exceeds twice the maximum selected count and G' agrees with G outside U x V (in V positive deviations only remove up to that maximum). More explicitly G uses selected positive-part edges, and G' uses selected negative-part edges at positions where G' has gained those edges. W vertices are never selected sources. Thus the predecessor dimension calculation of section 1 applies.

Write N_n=N_+-N_- for its entrywise positive and negative parts. Again every product of two such rectangle matrices vanishes. We have the exact identities

    (I+t^n N_+) G = (I+t^n N_-) G',
    G (I+t^n N_+) = G' (I+t^n N_-).

The first gives a real common forward expansion, by grouping duration-n selected arrows with all successors and identifying the resulting named arrows between the two graphs with equal endpoints and duration. Undo the other side: the conjugacy from G to G' has action X. The second gives a real common backward expansion using predecessors, hence a conjugacy from G' back to G with column action identity. For both comparisons fix the matching of all arrow names of duration less than n; these are unchanged. These maps therefore fix every bi-infinite path in G consisting of arrows of duration less than n. Since the preparation takes J(Y) to exactly such paths, its inverse after the loop recovers J(Y) pointwise.

Undo preparation. The resulting automorphism of X_A has action P^{-1}XP=X. On the original module tA=I, so t^n A^{n-k}N acts as t^k N. This is true also for singular A, since t is a unit on the module. Conjugate the constructed automorphism by J, which fixes the dimension module; the final automorphism fixes Y pointwise and has the asserted action. All steps are finite.

Taking products gives the full displayed additive subgroup, since all mixed products of increments are zero and each local automorphism fixes Y. The construction provides individual lifts, not a homomorphic section of the representation.

## 6. Radius estimate and effectiveness

For fixed A,U,V,Y the constants, h and the finite marker rule are fixed. From the displayed inequality, with theta>1 and mu/theta>1, n can be chosen bounded by a constant times 1+|k|+log(1+||N||_max) (and n>=k). For N=0 use the identity. No spectral numerical computation is necessary: the argument proves that checking the finite inequalities on actual counts and coefficients will eventually succeed.

The entire preparation has a single local implementation of radius at most n+2 in edge-and-offset coordinates. Each grouped block starts at a chosen i -> r0 seed and follows either the designated marker prefix up to a first deviation, or the prescribed continuation through W until reaching U, the cutoff n, or the extra selected edge at n+1. A seed cannot recur within such a block, since each internal vertex after the initial edge is in W. Its end and all names are determined by at most n+1 original edges. Looking this far in both directions identifies the block and the tick of the current site; its inverse reads the stored edge and offset. The rule is a finite list of names, even if the number of names is enormous.

Each of the four middle group/ungroup maps has radius O(n), since it pairs one arrow of length n with a neighbor of length at most n+1. Recoding the names of equal-length parallel arrows adds no radius. The inverse grouping has the same local bound. Thus the total radius in either direction is O(n), plus twice the fixed radius of J.

## 7. The support hypothesis and primitive extensions

The realization argument of sections 2,4,5 also works without strict positivity if A is primitive, C_0 is primitive, and every i in U has an edge to W; use a fixed short path through W to a common basepoint as the seed, then the same supply and spectral proof. In that case the unconditional conclusion is realization of I+t^k N, without the arbitrary-Y marker conclusion unless its marker hypotheses can also be met. For duration n+1 every w needs only an incoming edge in C_0, not necessarily a loop.

In a presentation of size at most 3 the rectangle is necessarily zero
by the positive left and right Perron vectors. For example take A=I+J_3 with J_3 the all-ones matrix, and N=u v^T with u=(1,-1,0)^T and v=(1,1,-2)^T. Both sums vanish, v^T u=0, so AN=NA and N^2=0; N is nonzero and has nonzero diagonal entries. It cannot be made rectangular by permuting vertices.

The argument uses the four-state and positive comparison notes. It was
developed without consulting competing research notes.

- [Boyle, *Open problems in symbolic dynamics*, Problem 4.1](https://www.math.umd.edu/~mboyle/papers/openfinalsub3nov2007.pdf)
- [Boyle and Schmieding, *Symbolic dynamics and the stable algebra of matrices*, Problem 7.8.4](https://arxiv.org/pdf/2006.01051)
