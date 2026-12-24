# Unipotent dimension actions lift relative to every proper subsystem

24 December 2026. Proof candidate.

## Main result

**Theorem.** Let (X,σ) be a two-sided mixing SFT, G its dimension group with time automorphism δ, and ρ its dimension representation. Suppose U is an ordered dimension automorphism commuting with δ, and its extension to G⊗Q is unipotent. For every proper subshift Y of X there is a φ in Aut(X,σ) with

    ρ(φ)=U,       φ|Y=id.

The lift acts at time one. A unipotent time-module automorphism of a
primitive dimension group has Perron scale 1, so it preserves order.

**Corollaries.** Write E=End_{Q[δ,δ^{-1}]}(G⊗Q), and J for the Jacobson radical of the finite-dimensional Q-algebra E. The image of the pointwise stabilizer of every proper Y contains the kernel of

    Aut^+(G,δ) -> (E/J)^×.

Thus to determine the image, including the relative image, it suffices to determine its quotient in the semisimple algebra. More generally, if two ordered dimension isomorphisms f,g from X to X' differ by a unipotent automorphism g f^{-1} of the target dimension group, then either both or neither are induced by actual conjugacies. If an extension from a proper subshift Y to its image Y' has been specified, the same equivalence holds for conjugacies extending that specified map. In particular unipotent directions do not create an additional positive-realization obstruction for a first conjugacy, once a realization of one comparison map is given.

The proof extends the
[rectangular construction](SFT-Rectangular-Unipotent-Realization-2026-12-24.md)
to primitive nonnegative matrices and arbitrary unipotent actions.
It uses delayed polynomial intertwiners and adapts the supplier,
distributor, and twin construction of
[§7 of the uniform lag draft](SFT-Mixing-Uniform-Lag.md) to a fixed
presentation.

## 1. Integer nilpotent representatives

Use columns and let t=δ^{-1}. Present an edge shift by a primitive integral nonnegative adjacency A of size d. Its dimension group is the stationary direct limit of Z^d under A, equivalently coker(I-tA) over Z[t]. The endomorphism t is invertible there, with inverse A, so the Z[t] and Laurent module descriptions agree. The group is torsion-free; the kernel of Z^d -> G is the eventual kernel of A. The zero-entropy primitive shift is a singleton, for which the theorem is immediate. Hence suppose the Perron root λ>1.

Write D=U-I. Since G is torsion-free and D is nilpotent on its rationalization, D^b=0 on G for some b. For some k>=0 and integer T the action of D on the d standard generators is t^k T, by the direct-limit description. Compatibility with time implies each column of AT-TA is in the eventual kernel. Choose m with A^m(AT-TA)=0. Thus N_0=A^m T commutes exactly with A and represents D with delay k+m. Now (N_0)^b acts as zero on G, so A^j (N_0)^b=0 for some j. Set N=A^j N_0 and increase k by m+j (relative to its initial value). We obtain

    D=t^k N on G,   AN=NA,   N^b=0

as exact integer matrix conditions (using (A^j N_0)^b=A^{jb}(N_0)^b). No invertibility of A is needed.

Let l be the positive left Perron vector of A. Since lN is a left λ-eigenvector, lN=c l, and N nilpotent forces c=0. Thus the range of N is contained in the invariant hyperplane ker l. Fix numbers 1<θ<β<λ, with θ above the moduli of all non-Perron eigenvalues of A. The standard finite-dimensional spectral estimate gives ||A^m N||=O(θ^m). Define for n>=k

    F=I-tA,       L_n=I+t^n A^{n-k}N.

Then L_n F=F L_n, L_n and its inverse are polynomial unimodular matrices of determinant 1, and its induced module action is exactly U. Use the norm ||∑a_j t^j||_β=∑|a_j|β^{-j}, and the maximum row-sum matrix norm. We have

    ||L_n-I||_β -> 0,     ord(L_n-I)>=n.                      (1)

Here ord denotes the least degree of a nonzero coefficient, with ord(0)=infinity. It is crucial that L_n is an exact lift on both generator and relation sides. The construction is not interpolation of U or approximation on the dimension group.

## 2. Bounded exact factorization with small and late labels

Let K_i=ker(N^i)∩Z^d. These are saturated nested sublattices, and each inclusion K_i ⊂ K_{i+1} splits because its quotient is finitely generated torsion-free. Choose an integral basis adapted to the flag. Since A commutes with N, A^{n-k}N takes K_i into K_{i-1}. In this fixed basis L_n is upper unitriangular. Ordinary upper-triangular row elimination gives an exact product of at most d(d-1)/2 elementary roots, with polynomial labels each of norm tending to zero and order tending to infinity. Indeed at each elimination one subtracts an off-diagonal entry (the diagonal pivot is 1); the finitely many current entries are polynomial expressions in the original differences from identity, vanishing at zero. Reverse the elimination to recover L_n. This also supplies such a word for the inverse. The signed constant basis change that was used here is *not* asserted to be positive or dynamically realizable.

The following elementary device allows every fixed unimodular change of polynomial coordinates to be absorbed into small roots. If P is a fixed invertible matrix over Z[t] and x_{ij}(f)=I+f e_i e_j^T, its conjugate is I+f u v, with u=P e_i, v=e_j^T P^{-1}, and vu=0. Add one identity coordinate *, used only as a spare, and extend u,v by zero there. For any a with 0<=a<=ord(f),

    I+f u v = [ I+t^a u e_*^T,  I+(f/t^a)e_* v ].           (2)

Commutator convention is X Y X^{-1} Y^{-1}. The two increments square to zero, their reverse product is zero, and their forward product is fuv, proving (2) by multiplication. Each block shear splits into commuting ordinary elementary roots (one per component). If f=f_n has norm tending to zero and order tending to infinity, choose integer a=a_n tending to infinity so slowly that ord(f_n)-a_n -> infinity and β^{a_n}||f_n||_β ->0. For zero labels use zero roots. Since u,v and their norms are fixed, every factor on the right, and every component root, is small and late. The number of factors is bounded independently of n. This realizes a *factorization* on the stabilized free presentation, not yet a dynamical change. We will apply it to a fixed finite collection of coordinate changes. This is why a general K-theoretic tracking theorem is unnecessary in this special case.

## 3. Weighted graph conventions and positive rectangles

A named edge of duration a>=1 is a path of a unit edges with private interior vertices. Record an edge name and its offset at every tick. A weighted adjacency M(t) records counts by source, target and duration. Its polynomial presentation H=I-M(t) presents the dimension module of the subdivided graph: eliminate the private interior vertex generators from the usual column relations. For the base generators, e_j is the class of pasts of a fixed future at j, and moving the cut to time -a multiplies by t^a. Splitting according to the final edge gives e_j=∑_i M_{ij}(t)e_i. This is consistent with the stationary direct limit and determines the column action of the recuts below.

For a nonloop selected i->j edge of duration a, group every occurrence with its immediate successor. This removes that edge name and creates one concatenated name for every successor; other names are retained. The source and target are different, so two selected occurrences cannot be consecutive. The grouping and its inverse preserve every tick; the new weighted graph presents a conjugate time-one shift. Its matrix is (I+t^a e_i e_j^T)H. Its column action is this same left multiplier: pasts at j split by whether the selected edge immediately precedes the cut. In the first class the new cut is at i, a ticks earlier, contributing t^a e_i; otherwise it is at j with the unchanged class. The futures can be fixed independently in the two pieces. The reverse operation grouping with each predecessor gives H(I+t^a e_i e_j^T) and has identity column action if each vertex has an unselected departure. Choose a future beginning with such a departure at every vertex, so the initial cut survives for every past and the image consists of precisely all pasts of the new fixed future. We will always have short unselected departures for the right operations below.

A polynomial matrix Y of positive order is a rectangle if its nonzero row and column sets are disjoint. If both H and H'=(I+Y)H are admissible (nonnegative arrow counts), they are connected by genuine recuts of the preceding type. Write Y=Y_+-Y_- for the coefficientwise positive and negative parts. The shared expansion

    (I+Y_+)H = (I+Y_-)H'

has nonnegative counts: at a position and degree where one side subtracts selected edges, the other side has zero direct subtraction and only adds concatenations. Process the selections in increasing duration on either side. At duration a every contribution from Y_+ M (respectively Y_- M') at a has been generated at a smaller selected duration, because edges have positive duration and the operand rows remain unchanged (disjoint row and column sets). Nonnegativity of the common endpoint therefore proves exact availability at every step. Match parallel names of identical duration and endpoints between the common graphs, and undo the opposite expansion. This gives the stated column action I+Y. The right version works using predecessors, unchanged operand columns, and has identity column action when unselected futures exist. In either version all names shorter than the minimum selected duration can be matched identically; every path consisting entirely of them is fixed under the name matching. In particular small-late recuts do not affect a protected subsystem carried by unit edges.

## 4. A single fixed marker hub, avoiding Y

We need a graph with a hub o whose deletion is a spanning primitive graph on the other vertices, and with Y avoiding o. We give why every nontrivial mixing edge shift admits such a recoding. Choose a finite admissible word absent from Y (any word if Y is empty). Positive entropy gives some vertex of indegree at least 2 and some vertex of outdegree at least 2, counting parallel edges separately. By strong connectivity choose a periodic path P containing the absent word, an edge ending at an indegree>=2 vertex, and an edge starting at an outdegree>=2 vertex. Let p be its least period. Take an arbitrarily long segment w of this periodic path whose first edge has that indegree property and whose last edge has that outdegree property. The required lengths lie in one progression modulo p. Eventually w contains the forbidden word and so is avoided by Y.

For sufficiently long w, removing its edge in the length-(|w|-1) edge block graph leaves a spanning primitive graph. Here is a proof of the nontrivial spanning assertion. Let α and ω be the prefix and suffix of w of length |w|-1. At the end of α choose an alternative departure g instead of the last edge of w, and before the beginning of ω choose an alternative arrival f instead of the first edge of w. Fix a periodic orbit Q distinct from P. By strong connectivity join the end of g to Q and the chosen basepoint of Q to the start of f by fixed paths. Insert a run of Q longer than 2|w| between the connectors. This gives a path of block vertices from α to ω. It avoids w for large |w|: an occurrence overlapping α in at least p edges would have the same continuation as P and fail at g, and one overlapping ω in at least p edges would fail at f by the backwards argument. All remaining possible occurrences have a segment of Q of length tending to infinity, since the connectors are fixed and the Q run is long. Distinct periodic orbits have bounded common block length (compare the finitely many phase pairs through a common multiple of the periods). Thus there is a bypass of the removed edge; replacing every use of that edge in connecting paths proves spanning strong connectivity. For primitivity fix in advance two periodic orbits of distinct consecutive sufficiently large least periods, neither P. Such orbits exist: tr(A^j)~λ^j, while the points of period dividing j with smaller least period number at most O(j λ^{j/2}). For large w these two orbits avoid w by the same bounded-common-block argument, and give coprime closed walk lengths. Increase |w| so there are at least four block vertices. This is possible since the block count grows exponentially. The deletion is primitive with positive entropy: a strongly connected zero-entropy directed graph is a deterministic cycle, which if primitive has one vertex.

Now insplit the target of the edge w, with incoming partition consisting of w alone and all other incoming edges. The latter is nonempty by spanning strong connectivity of the deletion. Denote the copy entered by w by o. Incoming splitting duplicates outgoing edges; even if w was a loop, deletion of o leaves exactly the previous block graph with w deleted. The recoding is conjugate, with copies determined by the preceding edge. Y avoids o. Denote the primitive deletion by C. Every path avoiding o remains a path of unit edges in C. There is an entrance to o and an exit from o through C, by strong connectivity and the nonempty deletion.

We next establish arbitrary finite capacity at o. The lengths of its first-return paths have gcd 1. If λ is the Perron root of the original shift, their weighted count satisfies ∑_d h_d λ^{-d}=1. Indeed assign to each individual unit edge from i to j the transition probability r_j/(λ r_i), using a positive right Perron vector r. From o the finite irreducible Markov chain returns almost surely (there is a uniform positive chance of reaching o in bounded time). Each length-d first return has probability λ^{-d}. Consequently a finite family of first returns has weight sum ∑ a_d β^{-d}>1; enlarge it to have gcd of lengths equal to 1. In addition first returns of arbitrarily large individual lengths occur in arbitrarily many distinct ways: through C their counts for d>=2 are the product of the o-exit row, C^{d-2}, and the o-entrance column. By primitivity and positive entropy of C these counts grow exponentially. Thus, outside the fixed family, reserve any prescribed finite number of distinct first returns, including arbitrarily many at one common length.

Let E_0 be a large common positive integer exceeding the reserved return lengths. Expand all nonloop outgoing edges of o and their descendants until return to o or duration E_0. Only select arrows starting at o and ending in C, and proceed in increasing duration. This creates a loop for each first return of length <=E_0, and a large collection of duration-E_0 exits from o to each old vertex, because C is primitive. Next expand in reverse all arrivals to o from C of duration below E_0, stopping on o or on reaching duration >=E_0. At this stage the internal C edges are still unit edges. Their predecessors give a large collection of duration-E_0 entrances from every vertex of C; a predecessor originating at o merely creates a direct loop. The already prepared loops and exits are not selected, so are retained. Reserve one exit and entrance for every vertex of C at the chosen equal duration. All these operations are genuine time-one recuts. They leave Y, which never visits o, represented by unit edges of C with unchanged names.

Call the resulting finite weighted presentation H. It is fixed from now on, except for the fixed supplier split and the final finite supply expansion. It has at least four ordinary vertices, a hub with the reserved high-growth loop family, reserved other loops, and equal-duration connectors. Its size, the number of base vertices, did not change during the recuts. The number of reserved additional loops needed can be chosen in advance as a function of d: see the exact stabilization size in §5 and the number of twins in §6. No parameter n from (1) is used in this graph construction.

## 5. Stable polynomial transport to the fixed presentation

Let h_X be the time-one recoding from X to the graph H; its dimension action is a module isomorphism f. We use only the existence of this specified isomorphism, not an arbitrary signed comparison of two shifts. There are fixed invertible polynomial matrices P,Q such that

    P (F⊕I_r)=(H⊕I_d) Q                                  (3)

where r is the size of H. The left matrix induces f. Here is the elementary presentation argument. Identify the two quotient modules by f. In the first stabilized free module the quotient map is the list of the d original generator images followed by r zeros, and in the second it is the r new generator images followed by d zeros. In each list the other generators are combinations over Z[t], since both presentations generate that common module. Invertible block shears replace the zero lists by those combinations, giving the same combined list after a permutation. Composing the two free basis changes gives P mapping the first quotient map to the second with the indicated action. The square presentation maps F⊕I_r and H⊕I_d are injective because their determinants have constant term 1. Their images are exactly the respective kernels of the quotient maps. Thus P carries one free relation basis to the other by an invertible polynomial Q, proving (3). No size bound beyond d+r is needed. Add a further identity slot * for (2).

Define logical left and right multipliers in the common rank by conjugating L_n⊕I_r (and the identity at *) by P and Q, respectively (both extended by identity at *). Then

    L'_n (H⊕I_{d+1}) = (H⊕I_{d+1}) R'_n.

Their action on the quotient is f U f^{-1} on the left. By §2, absorbing the fixed triangularizing basis into P,Q, both multipliers and their inverses admit exact words in elementary roots in this logical rank with bounded number of letters, whose labels have norm tending to zero and order tending to infinity. To avoid a circularity, P,Q are chosen on rank d+r without the spare; (2) uses the single last spare, so both resulting words fix it in the final product.

## 6. Physically providing the spare slots and a fixed supplier row

Let C_1 denote the matrix whose columns are e_o indexed by new copies of o. Outsplit o into the retained o, a supplier s, a distributor z, and d+1 twin copies (one for each abstract identity slot in §5) plus two further twin anchors b,b'. Assign s exactly the high-growth family and a distinct extra loop of duration d_0; assign z exactly a reserved loop and one of the prepared duration-E_0 exits to every ordinary vertex; assign each twin exactly one reserved loop of one common length; leave another loop and all remaining departures at retained o. Outsplitting duplicates every arrival to o across the copies, along with target copies of loops. Every nonsupplier row has a seed into s: an ordinary row uses its reserved arrival; the retained o, z and twins each have an assigned loop with a target copy s. Now expand the s->z copy of the extra loop through z, once. This supplies s with an exit to every vertex, and its selected family of loops remains. For any two ordinary vertices p,q, the complete entries of the supplier row in columns p,q are equal, since s has no other assigned nonloop exits to ordinary vertices, and z had exactly one to each, all of the same duration.

Let D_0 be the rows of weighted adjacency assigned to new copies before duplicating targets. The matrix of this actual outsplit and grouping is

    Hphys = K (H⊕I_c) T,
    K_0=[[I,-C_1],[0,I]],
    K=(I+t^{d_0} e_s e_z^T) K_0,
    T=[[I,0],[-D_0,I]] K_0^{-1},

where c counts all new copies, including the anchors. Multiplication gives the outsplitted adjacency because the old departure row loses C_1D_0, the new departure rows are D_0, and the columns for arrivals to o are duplicated. The outsplit dimension action is K_0 on the stabilized quotient: the old class at o splits according to its chosen fixed future, and every copy has the same column class since the incoming columns of the adjacency are identical. Other vertex classes are unchanged. The subsequent grouping is the left factor displayed in K. The recoding is time one also for weighted graphs: the outgoing choice determines the source copy, and the next choice determines the target copy, and all named edges retain their duration.

The supplier row ell=e_s^T Hphys is fixed under suitable actions below; in particular

    ell T^{-1}= e_s^T + t^{d_0} e_z^T.                      (4)

Every ordinary position still has an unselected unit departure in C, and every hub copy has a retained loop. Y uses only the unchanged ordinary unit edges.

Embed the logical H⊕I_{d+1} into H⊕I_c using old coordinates unchanged and, for identity slot i, using the vector d_i=e_i-e_b on its twin and anchor, with dual g_i=e_i^T-e_{b'}^T. They are biorthogonal (distinct anchors), and annihilate old coordinates. Thus embedding j and dual retraction v satisfy vj=I, and commute with the presentation in the sense (H⊕I_c)j=j(H⊕I_{d+1}) and v(H⊕I_c)=(H⊕I_{d+1})v. Extend any logical action by identity on the common complementary kernel, i.e. by I+j(L-I)v. Both d_i and g_i are fixed by K,T (on their respective sides) and inverses: the copies all map to e_o, so C_1 d_i=0, and twin assigned departure rows are equal, so g_i D_0=0. The final grouping involves only s,z.

Transport a logical left root to the physical coordinates by K-conjugation, and a logical right root by T^{-1}-conjugation. In either case it has form I+x u w with wu=0, where u,w are fixed integral polynomial column and row. On the left e_s^T u=0, because K has no supplier contribution on old columns or twin differences. On the right ell u=0 by (4). In either case the support of each of u,w on the four marked ordinary vertices contains at most one position: on old coordinates K,K^{-1},T,T^{-1} only add components in copies and the old hub position, and the twin differences are fixed. To see the only possibly nontrivial column case explicitly, T^{-1}e_i is e_i with additions in copy directions and the old hub, arising from D_0e_i and C_1; old rows of T add only copy positions. This holds even when x is an arbitrary polynomial.

Choose two marked ordinary indices p,q missed by both u and w, put d=e_p-e_q and g=e_p^T. Then gd=1, gu=wd=0. Also ell d=0 by the equality of the supplier entries just proved. For any a<=ord(x),

    I+x u w = [ I+t^a u g,  I+(x/t^a) d w ].               (5)

Both factors are now literal rectangles (disjoint row and column sets), as are their inverses. On the left their row sets avoid s; on the right their column directions are annihilated by ell. Identity (5) follows from the same multiplication as (2). For each family of labels tending to zero and increasingly late, choose a tending to infinity slowly as in §2. All resulting rectangle increments tend to zero in β-norm and become increasingly late. The number of rectangle factors is bounded, independent of n. This uses the spare factorization at the logical stage to avoid any unsupported assumption that general transported dense directions are already rectangles.

Let the exact product on the left be Lphys, and on the right Rphys, of the transported logical multipliers. Then Lphys Hphys=Hphys Rphys by (3), the embedding, and the displayed split formula. We may therefore make a finite polynomial walk from Hphys back to itself: apply the physical left word for Lphys and the physical right word for Rphys^{-1}. Every presentation along the walk has constant term identity and the fixed supplier row ell. For fixed graph and fixed choices in the proof, every deviation from Hphys has norm tending to zero and order tending to infinity as n grows, since there are boundedly many polynomial rectangle factors and every increment tends to zero and is increasingly late. Importantly, the walk is exact, with the original presentation as endpoint, even before any positivity has been established.

## 7. A finite supply converts the exact late walk to positive moves

Here are the supply details, including the choice of switching age. Let a_d be the counts of the chosen loop family at s, with maximum duration D and gcd of positive lengths 1. Choose γ>β with ∑ a_d γ^{-d}=1+c_0>1. Let R_j be the number of words over this family of total duration j, including the empty word at 0. Then R_j=∑ a_d R_{j-d} for j>0 (R_j=0 for j<0). The gcd condition implies R_j>0 for all sufficiently large j (the finite set of lengths generates a cofinite additive monoid). From the recurrence there is A_0>0 and t_0 such that R_j>=A_0 γ^j for every j>=t_0: take the minimum over D consecutive positive ages and induct using the inequality on the sum of weights.

For each nonsupplier row u start at its designated arrival to s of duration p_u. Track descendants obtained by concatenating chosen loops only. Expand every arrival in this family tree at ages below a switch S>=t_0+D chosen so A_0 c_0 γ^S>=2. At every later age j expand exactly ceil(A_0 γ^j) of the available such descendants. Inductively each earlier age j-d used to generate them, if before the switch, expanded all R_{j-d}>=A_0 γ^{j-d}, and otherwise expanded at least that many. Availability is therefore at least A_0(1+c_0)γ^j. Surplus retained at s is at least A_0 c_0 γ^j-1. For each v != s keep the descendants resulting from one specified exit of duration f_v; take f_s=0. None of the edges to v != s are selected again. Thus for some κ>0 and every age j>=S, there are at least κ γ^j such retained arrows from u to v at duration p_u+j+f_v, for all v including s. Extra children from unchosen loops may just be ignored in the count and retained. All names are traceable to the original seed and the chosen loop/exit sequence, so the counting is of distinct edges. Because only u->s arrows are selected, the supplier row never changes. We can stop the schedule at any arbitrarily large finite age.

Since γ>β and the p_u,f_v are fixed, there is a bound b_0 such that for every nonsupplier row and every column, the supply produces at least β^a arrows at duration a for all a>=b_0 through any chosen finite degree cutoff (choose the switching ages before the cutoff). To obtain counts at a, the needed age is a-p_u-f_v. Expanding the schedule through the cutoff suffices. The resulting forward recuts give a left change S_0=I+B with B supported in column s off its diagonal. The supplier is untouched. All edges used by Y are unchanged. In each nonsupplier row a fixed short departure was never a selected seed: use its internal C edge or its self-loop.

Now choose n after Hphys, β and the supply threshold are fixed, so all deviations along the exact walk of §6 have order at least b_0 and norm at most 1, and every rectangle label is later than degree 1. Increase n if necessary to put all rectangle increments later than the maximum duration of the fixed short departures retained in the preceding sentence. All these choices are possible by the small-late conclusion. At this fixed n, the walk is finite and polynomial. Choose a finite supply cutoff beyond every degree of every one of its deviations. For any walk vertex Z, e_s^T Z=ell, so

    S_0 Z = S_0 Hphys + (Z-Hphys).

Every coefficient of Z-Hphys in degree a has absolute value at most β^a, by its norm bound, and is zero for a<b_0 and in the supplier row. The supplied arrow counts therefore make all S_0 Z admissible. There is no estimate on B itself needed, and no dependence of b_0 on the degree of the eventual factorization.

The walk on prepared graphs still consists of rectangles. A right step is unchanged. For a left rectangle increment Y_0 with zero row s we have B Y_0=0, so

    S_0 Y_0 S_0^{-1} = Y_0 - Y_0 B.

Only column s may be added to its column support, and s is absent from its row set. It is still a rectangle; its least degree cannot decrease. (B has nonnegative-degree coefficients.) Thus §3 applies to each prepared step. The short unselected departures identified above survive, since the modifications have no coefficients at those durations, and every right grouping selects only later arrows. The common expansions can always match the surviving short names identically. Since Y is represented by ordinary unit edges, the entire recut loop fixes its prepared image pointwise.

Undo the supply preparation and the splitter recoding and the first hub recoding. The column action of the loop before undoing supply is S_0 Lphys S_0^{-1}, since right moves have identity column action. Undoing supply conjugates this back to Lphys, and undoing the split and embedding gives L'_n on the original H module (identity slots vanish on the quotient). Finally undo f, the dimension action of the original-to-H recoding. The result is exactly U by §1 and §5. Protection of Y holds step by step: every preparation involving the hub or supplier leaves all Y paths as unit ordinary edges, and each positive comparison fixes such paths. The original higher block and insplit codes are undone at the end. This completes the theorem.

## 8. Consequences and effectivity

The radical J of a finite-dimensional algebra is nilpotent. Every automorphism whose class in (E/J)^× is 1 thus has unipotent rational extension. The theorem includes all such automorphisms in the relative dimension image; a subgroup containing the kernel of a group homomorphism is the full inverse image of its image in the quotient. In fact the theorem applies to all unipotent automorphisms, including those not in the radical kernel. The two-isomorphism corollary follows by postcomposing a lift of f with a lift of g f^{-1}, chosen to fix the target proper subsystem; conversely use its inverse. Taking Y to be a finite union of periodic orbits also supplies an independent dynamical reason that all unipotent actions have zero algebraic sign–gyration characters, by the established sign–gyration identity (for each period choose Y to include the necessary periodic points).

Given a representative of U and an absent word for the protected
subsystem, the construction is effective. Spectral separations can be
certified by strict inequalities, the supply argument yields a finite
coefficient threshold, and the endpoint words are polynomial identities.
The factorization uses one exact small lift on both generator and
relation modules, as in (1).

The graph preparation uses the preceding rectangular-unipotent note,
the supplier and twin construction in the uniform lag draft, and the
positive-completion and global-preparation audits. The argument was
developed without consulting competing research notes.

- [Boyle, *Open problems in symbolic dynamics*, Problem 4.1](https://www.math.umd.edu/~mboyle/papers/openfinalsub3nov2007.pdf)
- [Boyle and Schmieding, *Symbolic dynamics and the stable algebra of matrices*, Problems 7.4.8 and 7.8.4](https://arxiv.org/pdf/2006.01051)
- [Boyle, *The work of Kim and Roush in symbolic dynamics*](https://www.math.umd.edu/~mboyle/papers/kimsymreview.pdf)
