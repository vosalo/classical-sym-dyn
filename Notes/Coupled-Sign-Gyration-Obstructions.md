# Coupled sign–gyration obstructions at arbitrary even periods

24 December 2026. New theoretical advance following the integrated positive-completion check. The result below is independent of the proposed positive-realization theorem and uniform-lag proof. No computational search, numerical verification, simulation or Lean run was performed.

## 1. Statement

For every integer d>=1 and arbitrary finite cutoff L>=4d, there is an explicitly presented mixing SFT X with exactly two orbits of least period d and no orbits of any other least period at most L. It has an ordered dimension automorphism U of order two, induced by an integral polynomial in its primitive adjacency matrix, with algebraic signed characters

    chi_n(U) = d in Z/(2d), if n=2d;
             = 0, otherwise (n>=2).

Every individual sign–gyration equation is realizable by some shift-commuting bijection of the periodic points of X. But there is no single such bijection realizing all the equations, even just the equations at 2d and 4d. Consequently U does not belong to the dimension-representation image.

The known sign–gyration factorization theorem of Kim–Roush–Wagoner is the dynamical input. We use its unadjusted integral signed version as in Kim and Roush, *The Williams conjecture is false for irreducible subshifts*, Ann. Math. 149 (1999), 545–558, §§5–6, https://www.kurims.kyoto-u.ac.jp/EMIS/journals/Annals/149_2/roush.pdf . The conclusion is not a new proof of non-surjectivity in general (the 1992 paper already gave examples). The new point of this explicit family is that even all the individual missing-period tests pass, while the simultaneous test fails; the coupled obstruction can be placed at any desired even period with arbitrarily long initial period gaps. I have not established historical priority for this exact phenomenon. Boyle's Problem 4.1 asks for the whole range; this result does not refute or prove sufficiency of the *simultaneous* SGCC test.

## 2. Explicit mixing graph

Let E>=6 be even and choose it large enough that (E-1)d>L. Set s=t^d. Take two base vertices. A weighted arrow of length a is realized by a chain of a unit edges with private interior; parallel weighted arrows have different private chains. Put the weighted adjacency matrix

    M_0(t) = [[s+3s^E+s^(3E+1), s^(E-1)+s^E],
              [s^(E-1)+s^E,      s+s^E     ]].

Add to the first diagonal entry the polynomial

    h(t) = t^((E-1)d+1) (1+t^d)^2.

All coefficients are nonnegative integers. Write M for the resulting matrix and A for the adjacency matrix after subdivision. This is a finite explicit description of A; no search for A or for a conjugacy is involved.

The two base vertices communicate in both directions. Each private interior vertex belongs to such a communicating graph. The graph contains cycles of duration d and (E-1)d+1, so the common period divides gcd(d,(E-1)d+1)=1. Thus A is primitive. Its entropy is positive because it is strongly connected with branching. Among weighted arrows, only the two base loops have duration <=L, and both have duration d. A periodic path using any other arrow has least period greater than L: the unit subdivision has private interior, so such a path must traverse the full arrow before repeating. (All such arrows have duration greater than L>=4.) Therefore X_A has exactly two d-orbits at periods <=L and no others. They are the two disjoint short cycles; repeated traversals of either do not produce new least periods.

## 3. An integral involution in the dimension centralizer

Define

    a(s)=1-s-3s^E-s^(3E+1),
    b(s)=1-s-s^E,
    c(s)=s^(E-1)+s^E,
    p_0(s)=a(s)b(s)-c(s)^2.

At s=-1, parity of E gives

    a(-1)=0, b(-1)=1, c(-1)=0,
    a'(-1)=-1+3E-(3E+1)=-2.

Hence p_0(-1)=0 and p_0'(-1)=-2. In particular p_0(s)=(s+1)q_0(s), with q_0 an integral polynomial and q_0(-1)=-2.

Eliminating the private unit interiors (each has diagonal 1 in I-tA) gives

    p(t)=det(I-tA)=det(I-M(t))=p_0(t^d)-h(t)b(t^d).

Write Phi(t)=1+t^d. By the definition of h,

    p(t)=Phi(t) Q_0(t),       Q_0(t) = -2 mod Phi(t).

Let N be the order of A. Its characteristic polynomial satisfies

    det(xI-A)=x^N p(1/x)=Phi(x) Q(x),
    Q(x) = -2 x^(N-d) mod Phi(x).

The last congruence follows by replacing t with x^-1 in the quotient ring, where x is invertible because x^d=-1. The factor Phi is monic and square-free; Q has no common rational root with Phi. Choose s0>=0 so that N-d+s0 is divisible by 2d, and put f(x)=-x^s0. Then fQ=2 modulo Phi.

Let W=ker Phi(A) over Q. Its characteristic polynomial for the restricted time is exactly Phi, because Phi is square-free, appears as a factor with multiplicity one, and is coprime to Q. In particular dim W=d, A^d|W=-I. Cayley–Hamilton gives Phi(A)Q(A)=0, so f(A)Q(A) maps the entire rational space into W. On W it is 2I. It follows that

    P = (1/2) f(A)Q(A)

is the projection onto W. Define

    U = I-2P = I-f(A)Q(A).

This matrix is integral, commutes with A, is -I on W, is identity on the quotient by W, and satisfies U^2=I. It therefore induces an automorphism of the integral direct limit of A (and is its own inverse), nontrivial because time is invertible on W. This argument does not assume A is rationally nonsingular.

If lambda>1 is the Perron root, then Phi(lambda)!=0, so Q(lambda)=0. Thus the positive left Perron row w obeys wU=w. In a primitive dimension group the positive cone is zero and those classes of positive Perron evaluation (eventual positivity under powers of A). The identity wU=w proves orderedness of the direct-limit automorphism. The same holds in the standard row convention by inverse duality, or simply by applying the analogous argument to the right Perron column. Thus the involution is an actual positive dimension automorphism, not only a real centralizer element.

## 4. Exact character sequence

We give two short general signed-cost facts to make the character computation independent of any proposed sufficiency theorem.

### 4.1. Signed cost of a power of time

For an integral square matrix T, set

    a_n(T) = (1/n) sum_{e|n} mu(n/e) tr(T^e).

This is the signed version of the least-orbit count. It is integral even for signed T: replace T by a nonnegative congruent lift modulo n, use the ordinary periodic Möbius formula, and observe that the numerator changes by a multiple of n. The signed elementary edge (R,S)=(T,I) goes from T to T. With the column convention of UL it induces inverse time. For a nonnegative matrix its standard edge code is the shift, whose gyration at n is a_n(T) and whose orbit permutation signs all vanish. For a signed matrix use a nonnegative congruent lift of T modulo a common multiple of n^2 and the signed-cost modulus at n; keep S=I. The signed-cost extension agrees with the nonnegative lift, and by the trace identity a_n(T) agrees with the lifted a_n modulo n. Therefore, for a time power on the direct limit,

    chi_n(T^r) = -r a_n(T) modulo n.

The opposite convention changes the global minus sign, immaterial for the order-two characters here. This computation uses only the signed edge extension and additivity, not a graph for the signed T.

### 4.2. Triangular restriction

For an integral T and integral commuting invertible U, take a rational common invariant subspace W and a basis adapted to the saturated lattice W intersect Z^N. Saturation follows because W is a rational linear subspace; such a primitive sublattice extends to an integral basis. The matrices are block upper triangular in this basis. A signed loop representing U uses the factor pair (U^-1,UT) (or the inverse edge convention). Its factors are block upper triangular, and the diagonal blocks represent the time and automorphisms on the invariant subgroup and quotient. The signed cost is the sum of those of the blocks: lift the signed factors congruently to nonnegative block upper triangular factors, keeping the zero blocks zero. Each periodic orbit of the lifted graph lies entirely in one diagonal block; the same block order can be used at both endpoints, so gyrations and permutation signs add. The signed character extension proves the same statement for the signed edge. Before this calculation the integral basis change is a signed elementary path with its inverse; composition of the relative character cocycle shows that transport of the loop does not change its character. This is also the flag rule in the earlier notes, but here only one invariant subspace is needed.

Apply this to the W of §3. The U-action on W equals T^d, where T denotes the time on W, and the action on the quotient is identity. The quotient cost is zero, because an elementary identity loop has zero signed cost. The characteristic polynomial of T is x^d+1, so its trace powers satisfy

    tr(T^e) = tr(C_(2d)^e) - tr(C_d^e),

where C_k is the permutation matrix of a k-cycle. This follows by factoring x^(2d)-1=(x^d-1)(x^d+1) and counting eigenvalues with multiplicity, or by the geometric root sum. Möbius inversion gives signed orbit counts a_(2d)(T)=1, a_d(T)=-1 and all other a_n(T)=0. Multiplication by -d kills the d-th residue and yields d modulo 2d at n=2d. Thus the full signed character sequence is exactly as claimed in §1. QED for the algebraic computation.

No integral decomposition of the adjacency matrix into those two cyclic permutation matrices has been asserted. Only the rational characteristic polynomial of the invariant block was used for trace powers. The integral basis adapted to W is needed for the triangular signed-cost rule; the projector construction is what guarantees the actual integral involution on the full primitive matrix.

## 5. The simultaneous obstruction

A shift-commuting bijection of the periodic points has orbit permutation parities s_i in Z/2 and total gyrations g_i in Z/i. The sign–gyration factor at n is

    gamma_n = g_n + (n/2) sum_{u>=1, 2^u|n} s_(n/2^u) mod n,

with the sum absent for odd n. At a missing least period the gyration is zero. At an absent or singleton orbit set the sign is zero.

Here n=2d and n=4d are both missing, and among their strictly smaller dyadic divisors only d has any orbits. Consequently any single periodic bijection must have

    gamma_(2d) = d s_d (mod 2d),
    gamma_(4d) = 2d s_d (mod 4d).

To match chi_(2d)(U) one needs s_d=1; to match chi_(4d)(U)=0 one needs s_d=0. This contradiction proves that no such simultaneous periodic bijection exists. By the known factorization theorem U is not realized by any automorphism of X_A.

Nevertheless for the equation at 2d alone, interchange the two d-cycles equivariantly (choose any consistent base phases); for every other equation alone take the identity on the periodic set. Thus every single equation is compatible with a shift-commuting periodic bijection, not merely with formal bounds on its possible values. The difference is the necessity of a *shared* choice of signs. This example does not produce a pair of nonconjugate mixing shifts with isomorphic dimension triples. The obstruction is to one specified automorphism of a single triple; identity is of course realized on that same shift.

## 6. A closed-form quotient for the simultaneous missing-period test

This second result gives an exact group form of the existing finite bit-feasibility criterion. It is unconditional as a statement about possible periodic bijections. Its sufficiency for actual conjugacy is exactly the proposed positive-realization theorem, which is not established by this note.

Let a_i be the number of least-i orbits of a nontrivial mixing SFT. Let B cover all missing least periods; e.g., use any of the established primitive cutoffs. Let J={j:2<=j<=B, a_j=0}. Set C=product_(j in J) Z/j and let K be the subgroup of compatible character vectors on the missing periods. It is generated by a vector for each period i with a_i>=2: the vector has component j/2 at missing j of the form 2^u i, u>=1, and zero otherwise. To see exactness, arbitrary signs at periods with >=2 orbits are realized by orbit transpositions; at a present period choose one orbit's phase to supply the desired total gyration regardless of the signs at shorter periods. Thus the full character vector is periodic-compatible iff its restriction to J lies in K. No further constraint comes from the present lengths.

For the explicit quotient C/K, treat odd missing lengths as independent cyclic factors Z/j. For each odd core u, list the *even* missing lengths along its doubling chain in increasing order:

    n_1=u 2^r1 < ... < n_t=u 2^rt,   1<=r1<...<rt.

For l=1 call the gap active if some period i=u 2^v with 0<=v<r1 has at least two orbits. For l>1 call it active if some such i with r_(l-1)<=v<r_l has at least two orbits. The lower endpoint n_(l-1) is missing and cannot itself contribute. Set m_l=n_l/2 for active gaps and m_l=n_l otherwise. Then

    C/K  is isomorphic to
    product_(odd j in J) Z/j  times
    product_(odd cores u) product_(l=1..t(u)) Z/m_l.

The homomorphism on a missing-period cost vector x is the identity on odd coordinates and, on this even chain,

    x_1 mod m_1,
    (x_l - (n_l/n_(l-1))x_(l-1)) mod m_l,   l>=2.

Proof: before quotienting, the successive-difference transformation (with modulus n_l instead of m_l) is an automorphism of the product of cyclic groups. Each ratio is an integer, and the induced map from the preceding cyclic group to the current one is well-defined. Inverse recursion reconstructs x. A sign generator is a suffix vector whose first nonzero coordinate is n_l/2 and all later coordinates are their respective half-periods. Under the transformation only the first nonzero coordinate survives. These suffixes begin precisely at the active gaps; multiple choices in the same gap give the same suffix and no new generator. Quotienting each active coordinate by its order-two subgroup gives Z/(n_l/2). Empty chains and the case n_l=2 with m_l=1 are harmless. Odd missing periods have no sign generator. This proves the claimed isomorphism and projection, including the case J empty.

Consequences:

* The unmarked SGCC obstruction group has exact order product_(j in J) j divided by 2^g, where g is the number of active gaps. It is not in general the product of the coordinatewise obstruction quotients. The example above exhibits the difference on a genuine algebraic automorphism, not only on formal character vectors.
* The ordered dimension automorphism group maps to this finite group by the signed-character homomorphism followed by the displayed projection. The true dimension-representation image is contained in its kernel. If the proposed mixing realization theorem holds, the image equals that kernel and its index is the order of the image of this finite homomorphism, at most |C/K|. With the algebraically effective signed generating list in the earlier notes, that index is then effective. This index conclusion does not assert that every obstruction-group element is attained by a dimension map.
* For comparing two different shifts with compatible orbit counts use the same quotient at both ends, with the chosen relative bases. The character coset of the ordered isomorphisms projects to a coset in C/K. The necessary test is whether that coset contains zero. If the realization theorem is proved, this is also sufficient. The affine character-coset question is distinct from membership of one given dimension automorphism.
* In the unmarked uniform finite signed graph argument of UL §11.2, only this quotient coordinate and the orientation need to be recorded. Under the same uniform signed-graph coverage lemma, shortest-path bounds can use |C/K| instead of B!, with the remaining matrix-state count unchanged. No added dependence on the isomorphism is required. This is a compression of the conditional decision reduction, not a new uniform signed graph or a proof of the positive step.

The existing Lean Checker/MissingDecision modules already eliminate signs by propagating parity requests. The quotient coordinates above are a further group-theoretic normal form of that criterion. A clean formalization should establish the kernel equality without using an assumed positive-realization input.

## 7. Status and next target

This advance gives an unconditional new test family for the dimension-range program using the known signed factorization theorem. It does not settle general mixing conjugacy or the all-period sufficiency claim. The earlier integrated positive-realization and uniform arithmetic manuscript remains a proof candidate, not an end-to-end checked theorem. The 312-state Baker profile was not revisited; the family above has short period gaps, unlike Baker. Nothing was run to test the construction: the mixing, gap, centralizer and character identities are the provided proofs. No kernel-checked Lean theorem or historical novelty claim is attached to this increment.

The most useful next theoretical target remains the actual construction of positive integral realization in the simultaneous-compatible case. This family is an explicit negative control on the interface: a proof that realizes all ordered maps merely after checking missing coordinates separately would be incorrect. The positive-completion approach in UL uses the shared periodic matching and therefore is not refuted by these examples. The quotient formula gives a simpler way to state the unmarked arithmetic decision interface and the obstruction group in the eventual paper.

## 8. Arbitrarily many independent coupled obstructions in one mixing SFT

**Stronger theorem.** For every r>=1 there is a mixing SFT with an elementary abelian two-subgroup H of rank r in its ordered dimension automorphism group, such that:

1. Every element of H passes every individual sign–gyration equation in isolation (in the periodic-bijection sense of §5).
2. H intersects the actual dimension-representation image only in the identity.

In particular the index of the actual image is at least 2^r, and these distinct cosets cannot be separated from the identity by any of the individual missing-period tests alone. This is unconditional; no finite-index or positive-realization theorem is required. General non-surjectivity is classical, and no historical priority is asserted for arbitrary index bounds. The feature here is the simultaneous-only obstruction for an entire arbitrarily large subgroup.

**Proof.** Choose pairwise distinct odd positive integers d_1,...,d_r and L>=4 max d_i. Construct the primitive matrices A_i and integral commuting involutions U_i of §§2–3 with this common L. At periods <=L each X_(A_i) has only two d_i-orbits and no other least periods. Write W_i for its d_i-dimensional rational (-1)-eigenspace for U_i, on which the time matrix satisfies A_i^(d_i)=-I.

We now join the graphs while extending all involutions. The rational fixed subspace of U_i contains a strictly positive right Perron column of A_i, and its rational fixed row subspace contains the strictly positive left Perron row: both assertions follow from U_i being a polynomial in A_i that takes value one at its Perron root. Since these are rational linear subspaces, rational approximation within them and clearing denominators give strictly positive integral column v_i and row w_i with

    U_i v_i=v_i,      w_i U_i=w_i.

For r=1 no joining is necessary. For r>=2, start with the disjoint union of the unit graphs for A_i. For each i, add a separate directed chain from block i to block i+1 cyclically (r+1 means 1), with L+1 private internal vertices, deterministic unit edges between successive internal vertices, multiplicities v_i into the first internal vertex from the vertices of A_i, and multiplicities w_(i+1) from the last internal vertex into block i+1. These positive integer choices are just existence choices by exact rational linear algebra. No computational search is needed. The resulting adjacency matrix A is nonnegative, strongly connected, and primitive because it contains the primitive A_i graphs as subgraphs. All new excursions have duration >L, and their internal vertices cannot occur on a periodic path of least period <=L. Hence the short periodic orbit counts are exactly two at each d_i and zero at all other lengths <=L. In particular every 2d_i and 4d_i is missing.

On the rational column space of A define V_i to act by U_i on old block i and by identity at every other vertex, including all new chain vertices. It is an integral involution. The coupling matrices commute with it: for the outgoing column this is U_i v_i=v_i and for the incoming row it is w_i U_i=w_i. All remaining blocks are unchanged. Thus V_i commutes with A. Its (-1)-eigenspace is W_i, embedded by zero elsewhere. The time on that subspace remains A_i|W_i. Indeed the only coupling row out of that column block is proportional to w_i, and w_i annihilates W_i because w_i U_i=w_i and U_i=-I there. Its complement need not be a block decomposition for A; only W_i invariance and identity on the quotient are needed. The Perron row of A vanishes on W_i, since its eigenvalue is >1 while W_i is annihilated by 1+A^(d_i). Therefore it is fixed by V_i and the induced map is ordered. The involutions are independent even on the eventual rational space: W_i is nonzero and time invertible there, V_i negates it, and all other V_j fix it. They commute, so they generate H isomorphic to (Z/2)^r in the actual ordered dimension automorphism group.

The triangular rule and signed time-power calculation of §4 give for each V_i the exact character supported at 2d_i, with value d_i. In particular for v=product_i V_i^(epsilon_i), its only possibly nonzero coordinates are chi_(2d_i)(v)=d_i epsilon_i. For each nonzero epsilon_i this value can be individually matched by transposing the two d_i-orbits. Identity matches any coordinate where the value is zero. This proves property 1, for all lengths, even beyond L.

If epsilon_i=1, simultaneous compatibility fails at 2d_i and 4d_i: since d_i is odd, the only smaller dyadic divisors of 4d_i are 2d_i and d_i; the former is missing and the latter has the two specified orbits. Exactly the same incompatible parity equations as in §5 hold. Thus every nonidentity element of H is excluded by the necessary factorization theorem. This proves property 2, and the index bound follows because distinct elements of H have distinct cosets modulo any subgroup whose intersection with H is trivial. The dimension-representation image need not be assumed normal. QED.

The long joining chains are important: simply adding nonzero off-diagonal blocks between the short cycles could create new small periods, defeating the gap calculation. The rational fixed-vector argument ensures that joining does not destroy the specified integral dimension automorphisms, and the invariant W_i argument ensures that their signed costs are unchanged. These are exact constructions in primitive matrices rather than reducible examples or stabilization by a product shift.
