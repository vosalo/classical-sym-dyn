# A single generating list for the algebraic sign–gyration range

Research note, 23 December 2026. Paper proof. The result uses the integral signed cocycle. It requires no positive realization theorem.

## Statement

For a primitive integral nonnegative matrix $A$, let $M_A$ be its ordered direct limit with time $T_A$. Use a consistent convention for all arrows and fix periodic orbit bases at the endpoints. Write $\chi(U)=(\chi_j(U))_{j\ge2}$ for the relative algebraic signed character, valued in $\prod_{j\ge2}\mathbb Z/j$. We use the version without a change of sign according to a Perron orientation. On ordered isomorphisms the values compose by addition. A finite description of such a sequence below means a finite signed path from which any requested coordinate is computable.

**Theorem.** From primitive $A,B$ one can either decide that there is no ordered isomorphism commuting with time or produce such a map $U_0:M_A\to M_B$ and finitely many ordered time automorphisms $V_i$ of $M_A$ with
$$
 \{ \chi(U):U:M_A\simeq M_B\text{ ordered, commuting with time}\}
 =\chi(U_0)+\sum_i\mathbb Z\,\chi(V_i).
$$
The equality holds for entire sequences. The sum is the ordinary integer span, with one coefficient per generator for the entire sequence. In fact one can at the same time preserve the determinants on all the rational Jordan multiplicity spaces.

The previous finite graph in §10 of SFT-Recutting-and-Decidability.md was chosen for a finite set of periods. The main changes here are a period-independent kernel, an integral proof using a principal kernel for a finite simple quotient, and extraction of a finite generating list from a single graph. We include the details of the finite graph to state precisely the effectiveness and denominators involved. The earlier SFT-determinants-and-sign-gyration.md already proposed factorization through the total primary determinants using local coefficient rings. We give an alternative proof. We do not assume that actual shift automorphisms realize the algebraic range.

## 1. Integral signed loops and exact sequences

We use the integral path properties proved in the signed-path work. For clarity, the inputs are path independence for signed walks inducing the same time map, additivity under composition, and dependence of a single edge cost at a fixed period on its two factors modulo a finite integer. The path is over the integers. In particular these properties do not require a statement over a finite quotient ring. The general integral argument for arbitrary signed presentations is recalled here because auxiliary lattices need not be positive.

Work on the rational eventual space, discarding the generalized zero part. An object has a full finite-rank ordinary lattice $D$ with $TD\subset D$, $T$ rationally invertible, and module $M=\bigcup_{k\ge0}T^{-k}D$. To connect two ordinary lattices presenting the same module take their sum $D'$ and connect each $D$ to $D'$ through $D+T^aD'$ for $a$ decreasing from a sufficiently large integer to zero. Each inclusion with return by time gives an elementary arrow. A rational identification carrying the entire first module to the second gives paths in the same way after transporting the first basis.

For path independence one may replace every vertex lattice by the image of time, changing costs only by endpoint arrows. For adjacent factors $f,g$ with $gf=T,\ fg=T'$ use the intermediate image $fD$ between $T'D'$ and $D'$, and split the two composites from $TD$ into $fD$ with common return $g$. The elementary triangle identity gives the cancellation. Repetition removes all kernels. For an identity loop transport the resulting lattices to a common space. Removing the basis changes leaves inclusions or reversed inclusions. Take the sum $H$ of all lattices and $a$ with $T^aH$ in every lattice. Enlarge each lattice by $T^{a-1}H$ if $a>0$. Each adjacent square splits into two triangles because time carries the enlarged larger lattice into the old smaller one. Endpoint contributions cancel. Continuing contracts the loop. The triangle identity and the finite modulus property follow on integral factors by counting the order types of the finitely many parallel labels in one orbit or a pair of orbits, then using congruent nonnegative lifts of the free triangle factors. An order type uses products of binomial coefficients. For period $j$, the modulus $2j(4j)!$ suffices by the numerator formula for these binomial coefficients. See the accompanying SignedSupport through SignedCharacter sources for the underlying path and finite-count arguments.

Write $c(M,U)$ for the cost of a loop acting by a time automorphism $U$. Conjugate loops have the same cost by path independence. No order condition is imposed here.

**Flag rule.** For an invariant rational subspace $W$ under $T,U$, the cost splits as the sum of the costs on $M\cap W$ and $M/(M\cap W)$. Transport $W$ along the rational maps in a representing loop, pulling it back under the maps to the eventual space if necessary. Both factors preserve the transported flags since their products are time. The ordinary lattice intersections are saturated and admit adapted bases. Choose the same bases at both ends. The diagonal blocks of the resulting triangular path represent the indicated actions, since taking increasing unions under inverse time commutes with the intersection and the quotient. Triangular costs add. Indeed for nonnegative triangular factors every periodic path stays in a diagonal block and the ordered orbit lists concatenate by block, with the same order on both sides. For signed factors choose congruent lifts keeping the zero blocks zero. Basis changes at the two ends cancel. This also proves additivity for a short exact sequence whose quotient is torsion-free, by taking the rational span of the kernel.

In particular unipotents are killed by the flag of kernels of powers of $U-I$. Direct sums add, and elementary transvections have cost zero.

## 2. An integral replacement for the local lattice comparison

**Lemma.** For fixed rational commuting invertible operators $T,U$, the cost is the same on every module of the above form preserved by $U$ and $U^{-1}$.

Two modules are commensurable. Indeed ordinary full lattices bound one another by integer multiples and the bounds persist under inverse time. The quotient of such a union by a nonzero integer multiple is finite, as it is the direct limit of a finite group under one endomorphism. Intermediate invariant modules between such bounds are again of the stated form. Intersect them with an upper bounding ordinary lattice and take the union under inverse time. It therefore suffices by intersection and a composition series to treat $M'\subset M$ with simple finite quotient $F$ for the commuting actions of $T^{\pm1},U^{\pm1}$.

The image of the commutative action ring on a nonzero simple module is a finite field and the module has dimension one over it. Write $F=\mathbb F_p(\xi)$ with $\xi$ a generator of $F^\times$. The two actions on $F$ are $\xi^a,\xi^b$ with $a\ge1,b\ge0$, also when one of the actions is identity. Let $h$ be a monic integral lift of the minimal polynomial of $\xi$ over $\mathbb F_p$. Put
$$
 D=\mathbb Z[z]/(z h(z)+p),\qquad N=D[1/z],\qquad T_N=z^a,\quad U_N=z^b.
$$
This is an eligible auxiliary object. The monic relation gives a finite free ordinary lattice. Its nonzero constant term makes $z$ rationally invertible, and inverting $T_N$ gives $N$. Reduction $z\mapsto\xi$ has kernel precisely $hN$, since quotienting by $h$ also imposes $p=0$. Multiplication by $h$ is injective, as $zh=-p$ and $N$ is torsion-free, and identifies $N$ equivariantly with $hN$.

Take the fiber product $P=M\times_F N$. It is a finite-index invariant submodule of $M\oplus N$. The two projections give torsion-free quotients. The flag rule gives
$$
 c(M',U)+c(N,U_N)=c(P)=c(M,U)+c(hN,U_N).
$$
The last summand equals $c(N,U_N)$, proving the lemma. No irreducibility of $zh+p$ over the rationals was used. This is a global integral argument even for a simple quotient at a bad prime.

## 3. Vanishing on determinant-one blocks

We first prove a free-module statement. Let $K=\mathbb Q(\alpha)$, where $\alpha$ is a nonzero algebraic integer, let $R$ be any order in $K$ containing $\alpha$, and $S=R[1/\alpha]$. Use time multiplication by $\alpha$ on $S^s$. For $w\in\mathrm{SL}_s(S)$ we claim $c(S^s,w)=0$.

Fix a single period and a cost modulus $b\ge2$. Put $N=|\mathrm N_{K/\mathbb Q}\alpha|$ and let $\Lambda$ be the localization of $\mathbb Z$ inverting the integers coprime to $bN$. The ring $D=S\otimes\Lambda$ is semilocal. Indeed a nonzero element can be multiplied into $R$ and then by its multiplication adjugate to obtain a nonzero integer. Each nonzero maximal ideal therefore lies above a prime dividing $bN$, and there are only finitely many since $S/pS$ is a localization of a finite ring. If zero is maximal the ring is a field.

Over a semilocal commutative ring determinant-one matrices are products of transvections. In a unimodular column one may add multiples of the other entries to the top entry to make it a unit, choosing the multiples independently in the finitely many residue fields and combining by the Chinese remainder theorem. Clear the column and continue. A diagonal pair $(u,u^{-1})$ is the product of upper, lower, upper, lower shears with labels $1,u-1,-1/u,-u(u-1)$. The case $s=1$ is immediate.

Write $w=e_1\cdots e_d$ over $D$, with each shear label of the form $\alpha^{-a_i}z_i/m_i$, $z_i\in R$, $a_i\ge0$, $(m_i,bN)=1$. Take $a_0$ with $N^{a_0}w$ integral over the chosen lattice, meaning entrywise in $R$. This is possible since $N/\alpha\in R$. Set $A=\sum_{i=0}^d a_i$. Replace $1/m_i$ by an integer inverse of $m_i$ modulo $bN^A$, obtaining $e_i'$ over $S$. With $w'=e_1'\cdots e_d'$ we have
$$
 w(w')^{-1}-I\in bM_s(R).
$$
To check the denominators, telescope the expression $w e_d^{-1}\cdots e_1^{-1}=I$ with $w$ kept fixed. A changed factor gains $bN^A$ and loses at most $N^{a_i}$ in the denominator, all other factors together losing at most $N^{A-a_i}$, in $R\otimes\Lambda$. The actual difference is also in $R[1/N]$. Its intersection with $b(R\otimes\Lambda)$ is $bR$ by Bézout in a basis. Approximating only the difference $w-w'$ would leave an uncontrolled inverse in this argument.

The residual matrix and its inverse are now ordinary integral basis changes on $R^s$, both congruent to identity modulo $b$. With return map time times inverse this edge has the cost of the identity edge. The elementary factors of $w'$ vanish by the flag rule. The asserted vanishing follows for every period, using localization only for Gaussian elimination and never to define a character.

**Corollary.** For an arbitrary integral dimension module, $c(M,U)$ factors through the determinants of $U$ on the whole rational primary spaces, taken over their respective fields.

Filter first by rational primaries, then by kernels of increasing powers of the irreducible polynomial on each primary. The graded pieces carry scalar time $\alpha$. Their direct sum for that primary has the sum of their costs and the product of their determinants. Its module is finite over $\mathbb Z[\alpha,1/\alpha]$. Both $U$ and its inverse are integral over this ring by the determinant trick on a finite generating list. The coefficients of the invariant factors over $K$ of $U$ and of its inverse are integral over the same ring, by splitting over an algebraic closure and taking symmetric polynomials in integral roots. After multiplication by suitable powers of $\alpha$ the finitely many coefficients become algebraic integers, by clearing the denominators in their monic equations. Adjoin these algebraic integers to $\mathbb Z[\alpha]$ to obtain an order $R$. In rational canonical coordinates for $U$, every companion block and its inverse preserve the free $S$-module. Indeed its polynomial coefficients and the reciprocal of its constant coefficient lie in $S$, the latter by the reciprocal factors of the inverse. The lemma of §2 allows this change of lattice. If the total determinant is one the free-module result applies. To compare two automorphisms with equal determinants apply the result to their quotient.

In particular, on split Jordan chains of time $\alpha+J$ the determinant on the whole primary is the product of the multiplicity determinants at length $i$ raised to powers $i$. This follows by filtering by $J^j$ and ordering the surviving chains by length on each quotient. Equality of all multiplicity determinants is sufficient. Orientation on a simple real Perron line is then preserved as well.

## 4. A period-independent finite graph of isomorphisms

The remaining construction adapts §§10.2–10.4 of SFT-Recutting-and-Decidability.md. We need to preserve the multiplicity determinants exactly, rather than approximate the costs at a chosen precision.

Discard the zero primary parts. Rational similarity of time is necessary and decidable by rational canonical form. Fix common coordinates on the remaining space, decomposed by fields $K=\mathbb Q(\alpha)$ with time $\alpha+J$, where $J$ is in split nilpotent Jordan form. These coordinates can be obtained by the separable semisimple decomposition over $\mathbb Q$ and ordinary linear algebra over each field. The semisimple part is polynomial in time, so commuting maps are field linear and commute with $J$. In this section take $R=\mathbb Z[\alpha]$, $S=R[1/\alpha]$ in each field. Let $L_0,L$ be the sums of the free chains over $R,S$ respectively. Inverting time on $L_0$ gives precisely $L$, by the finite expansion of $(\alpha+J)^{-1}$ and by the fact that $(\alpha+J)^k$ clears any fixed power of $\alpha$ in a denominator for large $k$.

Use $n$ for the total rational dimension. Clearing basis denominators in both directions gives an effective $c\ge2$ with $cL\subset M_i\subset c^{-1}L$ for both endpoint modules. Write $E$ for the product over fields of $\operatorname{End}_{S,J}(L)$ on that field component. The coordinates on $E$ are free. A map from a length $i$ chain to a length $h$ chain sends a generator to any combination of $J^j$ times a generator for $\max(0,h-i)\le j<h$. Projection to the constant matrices between equal-length chains is a ring homomorphism to a product of matrix rings, split by acting along the chains. Its kernel $I$ is nilpotent, since on the quotient modulo $J$ it strictly lowers length, so $I^nL\subset JL$ and $I^{n^2}=0$. A section below means this particular blockwise lifting.

### 4.1. Replace the determinant-one factor by a finite list

If $gM_1=M_2$ commutes with time then $g,g^{-1}\in c^{-2}E$. For each multiplicity block of size $s$, its determinant $\delta$ satisfies $m\delta,m/\delta\in S$, with $m=c^{2s}$. Write $g=D_\delta h$ where $D_\delta$ scales the first chain in each block by $\delta$. Then $qh,qh^{-1}\in E$ for $q=c^{2n+2}$, and $h$ has all multiplicity determinants one.

We construct a finite list containing $h_0$ with those same determinants and $h_0-h\in BE$, where $B=c^2q$. It follows that
$$
 v=h^{-1}h_0\in 1+c^2 E.
$$
This element and its inverse preserve $M_1$ by the sandwich bounds. Indeed $v$ is invertible in $E$ by the adjugates on the multiplicity quotient and nilpotence, so $v^{-1}-1$ is also in $c^2 E$. All its character values vanish by §3. It fixes the Perron factor. Thus $D_\delta h_0=gv$ works simultaneously at all periods.

Here are construction details including the case of split primes. Put $N=n+2$ and $\Lambda_B=\mathbb Z[1/s:(s,B)=1]$. Enumerate representatives $A$ for $E/B^N E$ in the chain coordinates using ordinary $R$ entries. Indeed multiplication by $\alpha$ on $R/B^NR$ has a finite eventual image on which it is bijective, so the localized quotient is covered by ordinary representatives. Put $W=A/q$. For the correct representative of $qh$,
$$
 W-h\in B^{N-1} E,\qquad
 z=\det\pi_s(W)\in 1+B^{N-s}S,
$$
where $\pi_s$ denotes any one multiplicity block. This follows by taking determinants before dividing by $q^s$. Work independently in each field. If one such $z$ is zero, $B$ is already a unit in $S$ there, and identity works for that entire component. Include this option in every field. Otherwise the correct $z$ are all units of $S\otimes\Lambda_B$, since all nonzero maximal ideals lie above primes of $B$ and the field case needs only nonvanishing. Multiply on the left by the section scaling the first chain of each block by $z^{-1}$. The resulting $W'$ has determinant one on each block and $W'-h\in B(E\otimes\Lambda_B)$ since $N-s\ge2$ and multiplying by $W$ loses at most one power of $B$.

For each candidate with nonzero determinants factor $W'$ over the fields into elementary section factors and one $1+X$ with $X$ in the rational radical, using Gaussian elimination on the projections. For factor $i$ choose $e_i\ge0$ so $B^{e_i}$ times all its parameters have ordinary power-basis denominators prime to $B$. Use the free radical coordinates for $X$. Set $k=1+\sum e_i$. Replace each such scaled parameter by an ordinary $R$ element agreeing modulo $B^k(R\otimes\Lambda_B)$ by inverting the denominator modulo $B^k$, then divide back by $B^{e_i}$. Form the resulting product $h_0$. Multiplicity determinants are still one. In the telescoping difference each changed factor gains $B^k$ and all factors together lose at most $\sum e_i$ powers of $B$. Thus $h_0-h$ belongs to $B(E\otimes\Lambda_B)$. Both terms are in $E[1/B]$, and $E[1/B]\cap B(E\otimes\Lambda_B)=BE$ by Bézout. This proves the claimed finite list without any prior bound on an unknown elimination word.

### 4.2. Scalar words with bounded intermediate lattices

For a fixed field and fixed $m$ as above we give a finite alphabet of nonzero scalars. Each eligible $\delta$ is a product of letters with prefix images of $S$ bounded between $C^{-1}_0 S$ and $C_0 S$ in the sense $C_0 S\subseteq\text{image}\subseteq C_0^{-1} S$, for a computable integer $C_0$ independent of $\delta$.

Choose $N_0\ge0$ with $\beta=\alpha^{N_0}m/\delta\in R$, then $a\ge1$ arbitrarily large with $\alpha^a m^2/\beta\in R$. Use the ideals
$$
 H_i=\beta R+\alpha^i R,\qquad h_i=[R:H_i],\qquad 0\le i\le a .
$$
Each localizes to $S$, and $\alpha H_i\subset H_{i+1}\subset H_i$. Thus $1\le h_{i+1}/h_i\le|\mathrm N\alpha|$ and $[H_a:\beta R]\le m^{2d}$ for $d=[K:\mathbb Q]$, since $m^2H_a\subset\beta R$.

For each archimedean place put $u_{i,v}=(|\beta|_v/|\mathrm N\beta|^{1/d})^{i/a}$, counting complex places twice in products. Increase $a$ so the successive ratios lie in $[1/2,2]$. There are nonzero $y_i\in H_i$ with
$$
 C^{-(d-1)}h_i^{1/d}u_{i,v}
 \le |y_i|_v \le C h_i^{1/d}u_{i,v}
$$
for a computable integer $C$ depending only on the field presentation and $m$. In real embedding coordinates take a box of side lengths $(C/2)h_i^{1/d}u_{i,v}$, using two coordinates for each complex place. Its volume exceeds the covolume of $H_i$ once $(C/2)^d$ exceeds that of $R$. Two points then agree modulo the lattice by translating pieces into a fundamental domain. Their difference gives the upper bounds and $|\mathrm N y_i|\ge h_i$ gives the lower bounds. Take $y_0=1,y_a=\beta$ by increasing $C$ to at least $m^2$.

Now $R\subset J_i=H_i/y_i\subset F^{-1}R$ with $F=(C^d)!$, since $[J_i:R]\le C^d$. For $z_i=y_i/y_{i+1}$ we have $\alpha z_i J_i\subset J_{i+1}$. Consequently $z_i\in(\alpha F)^{-1}R$ with all archimedean absolute values at most $2C^d$. A finite superset of the possible nonzero letters is computed by bounding power-basis coordinates of $\alpha Fz_i$ using the inverse embedding matrix. A strict rational upper bound suffices. The prefix through $i$ is $1/y_i$, so its image of $S$ lies between $S$ and $F^{-1}S$ by localization of $J_i$. The total word gives $1/\beta$. Append $N_0$ copies of $\alpha$ and finally $m$, giving exactly $\delta$. Include these letters and take $C_0=mF$. The choices depending on $\delta$ prove coverage only. The finite alphabet and the envelope do not depend on them.

### 4.3. Generators and actual witnesses

Apply a finite-list map $h_0$ and then the scalar letters on the distinguished chains. A common ordinary denominator for the list and its inverses, multiplied by $c$ and all the $C_0$ bounds, gives an effective $C_*$ with
$$
 C_*L\subset M\subset C_*^{-1}L
$$
at every necessary intermediate module. This follows by applying each prefix to both sandwich inclusions, even if $M$ does not split. Use all subgroups of the finite quotient $C_*^{-1}L/C_*L$ invariant under $T,T^{-1}$ as vertices, taking preimages. The quotient is computed in each field by the eventual image of multiplication by $\alpha$ modulo $C_*^2$ in $R$. A sufficiently large idempotent power is the projection onto that image, where $\alpha$ is invertible. This evaluates all fractions. Endpoint vertices are obtained by closing the images of their ordinary lattice generators under inverse time.

Include a directed edge for each list map or scalar letter carrying one module onto another, and freely add inverse edges. To check equality use a common denominator $D$ of the map and its inverse. Both candidate modules then lie inside $(DC_*)^{-1}L$ and contain $DC_*L$. Compare their finite images there by taking lifts of subgroup generators and a basis for $C_*L_0$, mapping them as appropriate and closing under inverse time. This is exact because those lifts and that basis generate a vertex under inverse time and addition.

At each vertex choose the ordinary lattice $M\cap C_*^{-1}L_0$, computable from its finite image. Its inverse-time union is $M$. Give edges their signed paths by the sum-of-lattices construction of §1, and connect the original endpoints to these lattices, retaining any zero-primary removal steps. Track the sign on the simple real Perron line in a two-sheeted graph. Fix the two endpoint signs according to the given positive cones. The eventual order consists of zero and the classes with positive Perron evaluation, by primitivity, so exactly the desired walks have the correct sign. This sign is decidable by real algebraic arithmetic. The one-point case can equivalently be treated separately.

Reachability now decides existence of an ordered time isomorphism. If one exists, take one connecting walk, giving $U_0$. In the source component choose a spanning tree. For each edge take the loop consisting of the tree path to its tail, the edge and the reversed tree path from its head. Transport these loops back to the original source by the endpoint connector. These are the $V_i$ in the theorem. Every walk differs from the base walk by a product of these loops and inverses, by inserting cancelling tree paths. Conversely their arbitrary words followed by the base walk give genuine ordered isomorphisms. Every desired isomorphism has a walk with identical determinants and identical character sequence by §4.1. This proves the theorem, including simultaneous coverage at all periods.

### 4.4. From the list to a finite test

For the unmarked obstruction restrict the base and generator rows to the finitely many missing least periods of the source above one. A finite cutoff is available by primitive periodic growth, or by the orbit argument in the Lean project. Form the subgroup generated by the restricted rows in the product of the corresponding cyclic groups. A simultaneous sign choice is allowed at length $i$ only if at least two orbits of length $i$ occur. A missing odd length requires zero. A missing even length $j$ requires $(j/2)\sum_{u\ge1,\,2^u\mid j}s_{j/2^u}$ modulo $j$. Test the single translated subgroup against these vectors. A present length can supply its required turn on one orbit. When no period above one is missing only existence of the initial ordered map remains on the algebraic side.

If the smaller list used by SignedGenerators is wanted, at each coordinate restrict to the elements zero on earlier coordinates. For the least positive residue if present, retain a word producing it. The finite table decides absence as well. This supplies the arithmetic input on paper. There is no claim here that a compatible periodic action extends to a conjugacy, or that the ordered automorphisms produced around the tree come from shift automorphisms. This distinction is essential even when every period is present.
