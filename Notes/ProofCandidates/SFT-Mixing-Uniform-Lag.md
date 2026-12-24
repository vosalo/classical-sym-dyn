# Conjugacy of mixing shifts of finite type and a uniform bound on compatible lag

Private proof for review · 23 December 2026

**Status.** This manuscript gives an end-to-end mathematical argument for primitive matrices. It is a proposed proof. The full argument is neither kernel-checked nor independently refereed. The attached Lean source for the new numerical bound is a draft. In particular the proposition called FirstOnPrimitive in the existing formalization is a hypothesis there.

**Abstract.** We give a criterion for realizing an ordered dimension isomorphism by a conjugacy of mixing shifts of finite type with prescribed finite periodic data. The criterion consists of the sign–gyration equations. We give an explicit singly exponential bound on the lag needed to test compatibility for matrices in binary, and a polynomial-space decision procedure.

## 1. Statement

Let $A,B$ be primitive nonnegative integer matrices. Write $X_A,X_B$ for their two-sided edge shifts. Use the dimension groups of columns under multiplication by the matrices, with their direct limit orders and time operators. We call an order isomorphism intertwining the time operators an ordered isomorphism. The variable $t$ acts by inverse matrix time. In this convention the **forward** action of the left shift is $t$.

An orbit basis at length $i$ consists of an ordering of the orbits of least period $i$ and a point on each. Let $a_i$ be their number. Given a shift-commuting bijection $p$ of the periodic sets up to length $b$, let $s_i(p)$ be the parity of the orbit permutation, and $g_i(p)$ the sum of the shifts of the distinguished points from their target distinguished points. For $2\le j\le b$ put

$$
 \gamma_j(p)=g_j(p)+
 \begin{cases}
 0& j\text{ odd},\\
 (j/2)\displaystyle\sum_{u\ge1,\ 2^u\mid j}s_{j/2^u}(p)&j\text{ even}
 \end{cases}
 \quad\text{in }\mathbb Z/j .
$$

Write $\chi_j(U)$ for the relative signed sign–gyration value of an ordered isomorphism $U$ in these bases, defined in §2. Use the algebraic cocycle without a Perron sign adjustment.

**Theorem 1 (realization).** Suppose $X_A,X_B$ are nontrivial. Let $w\ge0$ and prescribe a shift-commuting bijection $p$ on all points of least period at most $w$. Let $b\ge\max(1,w)$ be a cutoff beyond which no least period is missing. An ordered isomorphism $U$ is induced by a conjugacy extending $p$ if and only if $p$ admits an extension $p_b$ to the periodic points through $b$ with

$$
                 \gamma_j(p_b)=\chi_j(U)\qquad(2\le j\le b).
 \tag{1}
$$

The result also applies to a bijection on a finite union of orbits by trying completions on the other orbits up to $w$. An ordered isomorphism forces the two lists of orbit counts to agree.

**Theorem 2 (decision).** There is a terminating algorithm for conjugacy of two-sided edge shifts of primitive nonnegative integer matrices, also with a prescribed finite periodic bijection. For two nontrivial shifts without any prescription the test is existence of an ordered isomorphism and one list of bits $s_i$, with $s_i=0$ if $a_i<2$, satisfying

$$
 \chi_j(U)=
 \begin{cases}
 0&j\text{ odd},\\
 (j/2)\displaystyle\sum_{u\ge1,\ 2^u\mid j}s_{j/2^u}&j\text{ even}
 \end{cases}
 \pmod j \quad\text{whenever }j\ge2,\ a_j=0.
 \tag{2}
$$

For $A=B$ the same test on a specified ordered automorphism gives the image of the dimension representation. In particular with all periods from two on, the image is the entire ordered automorphism group. For two different shifts there is an additional existence question for the initial ordered isomorphism. The finite arithmetic procedure in §§10–11 handles both cases.

Indeed (2) is the elimination of the free periodic choices from (1). Choose the indicated signs first. At each available period one orbit can then supply the entire required turn. All equations with the same shorter sign use the same bit. Increasing $b$ when all subsequent periods occur creates no restriction, since the turns can be chosen successively. Necessity follows from §2. Sufficiency occupies §§3–9.

**Theorem 3 (direct realization).** Suppose every integer $d\ge2$ is a least period in $X_A$. Every ordered isomorphism from $A$ to $B$ is realized by a time-one conjugacy. The bijection of fixed points may be prescribed arbitrarily. In particular for two such primitive systems, ordinary shift equivalence over the nonnegative integers suffices for strong shift equivalence over the nonnegative integers.

Here ordinary shift equivalence gives an ordered isomorphism since the partner intertwiner, shifted by inverse time to the lag, gives the inverse. Conversely one can take stage representatives of the map and its inverse, then advance both to kill the finite discrepancies in the four equations. Section 11 also gives a quantitative version for the existence problem. The equivalence of conjugacy and strong shift equivalence uses Williams' theorem.

**Theorem 4 (bounded signed paths and compatible lag).** Let $d\ge 2$ bound both matrix orders and $a\ge1$ their entries. Every ordered isomorphism can be replaced by one with exactly the same maps on the multiplicity spaces of all rational Jordan blocks and the same sign–gyration values at **every** period, represented by an integral signed elementary path of orders $\le d$ and entry bit lengths polynomial in $d+\log(1+a)$. No length bound is asserted with these exact multiplicity maps. If only the values through $b$ are required, one can bound the signed length and the lag of a nonnegative shift equivalence by $2^{\mathrm{poly}(d+b+\log(1+a))}$. The formula in §11 does not require the isomorphism as input. For the unmarked decision take $b=2d^2$.

**Proof outline.** A periodic orbit of least period $d$ can absorb an arbitrary total rotation modulo $d$. A missing period cannot. The issue is to show that after the periodic choices have been made, one can implement the entire ordered map by a finite change of the presentation.

1. Work with a polynomial presentation $F=I-M(t)$, where $t^a$ records a path of duration $a$. A pair $LF_1=F_2R$ records a specified isomorphism by its left action on the column quotient. Even when $L$ and $R$ equal identity to high order, they can carry different classes modulo the normal subgroup generated by late elementary matrices. Sections 3 and 4 identify the discrepancy with sign–gyration.
2. Match the first-return series at two distinguished vertices. Extract the short orbits away from them as separate loops, then move one cut at each available length so that the transported isomorphism has zero signed costs through the desired precision (§6).
3. The common returns give a comparison by convergent series. We match the left elementary word of this comparison at any prescribed precision, and adjust its right word on two auxiliary coordinates without changing its series product (§8). Both truncated words can now be continued to the required polynomial endpoints. Theorem 5.2 tracks a pair of real paths by elementary polynomial steps which reach those endpoints exactly. Its relative error bound is independent of the norms along the paths.
4. One split vertex supplies enough copies of long paths to carry out every one of the resulting operations by conjugacies (§§7 and 9). Only now do we obtain the first conjugacy between the two shifts. The auxiliary identity summands are implemented inside the split graphs and removed. The conclusion concerns the original time-one systems.
5. For the arithmetic question, replace an isomorphism by one reachable through small signed matrices. Transport the actual lattices along the semisimple part of the map and correct the unipotent part just once (§10). Shorten the path at fixed residues and make its two signed intertwiners positive by a uniform number of time steps (§11).

Theorem 3 follows from Theorem 1 with $b=1$. The argument below uses the signed comparison also in this case. It never uses an assumed conjugacy of the original shifts to produce a first conjugacy.

## 2. Conventions, signed costs and published inputs

We use Williams' decomposition of a specified conjugacy into elementary conjugacies and their inverses, and the ordinary dimension action on such conjugacies. See [Boyle and Schmieding, *Symbolic dynamics and the stable algebra of matrices*, Theorem 1.8.4, Remark 1.11.20 and §7](https://arxiv.org/pdf/2006.01051). For the signed cocycle and factorization see [Kim and Roush, *The Williams conjecture is false for irreducible subshifts*, §§3–6](https://arxiv.org/pdf/math/9907095). The range problem is [Boyle, *Open problems in symbolic dynamics*, Problem 4.1](https://terpconnect.umd.edu/~mboyle/papers/openfinalsub3nov2007.pdf). We include the details of the signed argument needed for the cutoff. We use standard elementary linear algebra, Perron–Frobenius theory and exact arithmetic of algebraic numbers.

An elementary edge from $RS$ to $SR$ sends $(r_i s_i)$ to $(s_i r_{i+1})$ in the nonnegative case. Its column map is $R^{-1}=tS$ on the limits. Traversing the edge backwards has map $R$ and negated cost. Choose canonical bases by ordering arrows by source, target and copy, numbering product arrows lexicographically by middle vertex and copies, and sorting the least rotations. An edge has cost $\gamma$ on this regrouping. Changes to other bases give the corresponding endpoint corrections. Composition adds costs.

A transposition of parallel labels has zero cost. For the induced involution $\tau$ let $v_i$ count exchanged pairs of $i$-orbits and $u_i$ orbits on which it is a half-turn, zero for odd $i$. Applying $\tau$ on alternate blocks of length $r$ identifies $\sigma^r x=x$ with $\sigma^r x=\tau x$ since endpoints are preserved. Subtract the points fixed by $\tau$ to get
$$
 \sum_{i\mid r} i(2v_i+u_i)
   =\sum_{j\mid r,\ r/j\ {\rm odd}}2j u_{2j}.
$$
Completing the right divisor sum adds $\sum_{i\mid r} i u_i$. Divisor inversion gives $u_{2r}=v_r+u_r$, precisely the cancellation modulo two needed for the assertion. Consequently regrouping three factors gives the triangle identity
$$
 \chi_j(UV,W)=\chi_j(U,VW)+\chi_j(V,WU)
$$
where arguments here are the factors of an edge. The identity edge with first factor identity has zero cost.

For any finite cutoff $b$, use the modulus $b_0=2\operatorname{lcm}(1,\ldots,b)^2$, with empty lcm one. Costs through $b$ depend only on the two factors modulo $b_0$. To see this, one phase involves one alternating word with $j$ copies of either kind, and a sign comparison two words of length at most $j/2$. Group terms by the number and order of distinct parallel copies used at each pair of vertices. Increasing renumbering preserves every comparison, primitivity and least rotation. Counts are sums of products of binomial coefficients with lower indices at most $j$. For $p^e\Vert j$, Vandermonde's formula and $k\binom hk=h\binom{h-1}{k-1}$ give period $p^{e+\lfloor\log_p j\rfloor}$ modulo $p^e$. This proves the claimed common modulus. Use congruent nonnegative lifts to define signed costs over $\mathbb Z$ or $\Lambda=\mathbb Z[1/s:(s,b_0)=1]$. The triangle identity follows by lifting its three free factors simultaneously. Only the two factors of each edge need to be lifted.

Here is the path argument over either PID. Use column arrows $f:L\to M$, $g:M\to L$, $gf=T_L$, $fg=T_M$. Such an arrow has the negative cost of the edge with first factor $f$ from $fg$ to $gf$. If $f$ factors as $f_2 f_1$, the return maps of the split edges are $g f_2$ and $f_1g$. This is the triangle rule. A basis change has return map inverse followed by time, and an inclusion has return time when time maps the larger lattice into the smaller.

Replace each lattice by its time image. The cost of the path changes just by the terminal inclusions. In fact set $L'=gfL,\ M'=fgM,\ H=fL$. Split $f$ through $H$ and $M'\hookrightarrow M$ through $H$. The two paths $L'\to L\to H$ and $L'\to M'\to H$ have the same composite with common return $g|_H$ into $L'$. Applying the triangle rule gives the assertion. Repeat until time is injective.

For a loop inducing identity, identify all the resulting lattices in their common rational eventual space by transport along the loop. Each arrow is now an inclusion $L\subset M$ with $TM\subset L$ or its reverse. Changes of bases telescope by triangles. For their sum $D$ choose $q$ such that $T^q D$ is in every lattice, using equality of the inverse-time unions and finite generation. If $q>0$ enlarge each lattice by $T^{q-1}D$. The old and new arrows bound two triangles with common diagonal $L\hookrightarrow M+T^{q-1}D$ since time sends this last lattice into $L$. Vertical costs cancel. Repetition contracts the loop. Conversely, after removing kernels and identifying two lattices $D_i$ by any time isomorphism, connect each to their sum $D$ by $D_i+T^aD$ with $a$ decreasing to zero from a sufficiently large value. This constructs a signed path.

Thus the cost belongs to the isomorphism with its based endpoints. Extension of an integral path to $\Lambda$ preserves its value. No path independence over a nonreduced finite ring is required. On an actual conjugacy the cost is that of its periodic bijection, by decomposition. This proves necessity in (1).

To compare conventions, the row dimension action on an elementary conjugacy is right multiplication by $R$. On the rational eventual spaces, paired by row-column evaluation, this is the inverse dual of the displayed forward column map. Both statements follow as well from the past and future descriptions. For example, take all pasts with fixed future beginning at a vertex $v$ at time zero. After regrouping, the images split at time $-1$ according to $s_{-1}:u\to v$, giving $t\sum_u S_{uv}e_u$. A one-step move of a fixed future to time $-1$ gives the factor $t$ by the column relation. For the inverse dual identification of isomorphisms, every signed path induces both maps. The construction by inclusions works for the row limits as well, so every time isomorphism in either convention has this partner in the other. The signs on the two Perron lines agree since the multipliers are reciprocal under the pairing of positive eigenvectors. This transfers the range statement to the usual row convention.

For weighted graphs a length-$d$ arrow contributes $t^d$ to $M$, and represents $d$ ticks with private interior. Put $F=I-M$. Its column cokernel over $\mathbb Z[t]$ is the usual limit by eliminating the interior generators. In a unit graph with time matrix $A$, $tA=I$ on the quotient and $[v,n]\mapsto t^n v$ gives the direct limit identification. The same elimination gives the determinant of the unit presentation. Deleting a source or sink preserves the quotient by elementary elimination. At a positive entropy mixing presentation the order is detected by the left Perron evaluation at $\rho=1/\lambda$, with zero separately, by eventual positivity. All our essential weighted graphs before the positive path are conjugate to the original shifts.

## 3. Two lemmas on polynomial matrices

Write $D=\mathbb Z[t]$, $x_{ij}(a)=I+a e_i e_j^*$ for $i\ne j$, and $E_r=E_r(D)$ for the group they generate. The delay of a series is its order at zero, infinity for zero. Use entrywise delay on increments. Throughout, saying a parameter has delay $l$ means delay at least $l$. A positive-degree root has parameter in $tD$. Define
$$
 N_j=\langle\!\langle x_{ab}(t^jD)\rangle\!\rangle_{E_r},
 \qquad G_j=E_r/N_j,\qquad
 C_j=(E_r\cap (I+t^j M_r(D)))/N_j .
$$
We write $[P]_j$ for the image of such a congruence matrix. Congruence to identity alone does not assert membership in $N_j$.

**Lemma 3.1.** In rank $r\ge3$, $C_j$ is central in $G_j$, $C_1=0$, and every element of $N_{2q}$ is a product of ordinary roots of delay at least $q$. The kernel of $C_n\to C_{n-1}$, $n\ge2$, is cyclic generated by $[x_{12}(t^{n-1}),x_{21}(t)]$ of order dividing $n$.

*Proof.* Write $[A,B]=ABA^{-1}B^{-1}$. For $g\in\mathrm{GL}_r(D)$ put
$u=ge_i,\ v=e_j^*g^{-1},\ w=e_i^*g^{-1}$. Then $vu=0$, $wu=1$ and
$$
 v=\sum_{p<q} v^{pq},\qquad
 v^{pq}=(v_p w_q-v_qw_p)(u_q e_p^*-u_p e_q^*).
$$
The coefficient of $e_p^*$ in the sum is $v_p(wu)-w_p(vu)$. Each row in the sum kills $u$. Thus $I+a u v$ is the product over these rows of $I+a u v^{pq}$. Fix one such row $z$, let $u_0$ be the part of $u$ on $p,q$, and put $u_1=u-u_0$. Both are killed by $z$. Choose $k$ outside $p,q$. For any $a=bc$ we have
$$
 I+a u z=(I+a u_1z)\,[I+b u_0e_k^*,I+c e_k z]. \tag{3}
$$
This follows by multiplication since the reverse product of the two increments is zero. Each displayed input is a product of commuting ordinary roots, by disjoint supports.

Use two versions of (3).

* With $b=a,c=1$, in a fixed order retaining zero letters, this gives a word $\Phi(g,i,j,a)$ for $g x_{ij}(a)g^{-1}$ whose root indices and length depend only on $r,i,j$. All labels are polynomials in $g,g^{-1},a$. This works over every commutative ring.
* With $a\in t^{2l}D$, take $b=t^l,c=a/t^l$. It follows that $N_{2l}$ is contained in the subgroup generated by ordinary delay-$l$ roots. It is important here that the latter subgroup need not be normal.

One further consequence will be used in Lemma 3.2. A transvection $I+uv$ with $vu=0$ and $u$ a unimodular column is elementary. Use any $w$ with $wu=1$ in the same proof. The corresponding statement for a unimodular row follows by transposition.

Use $[x,y]=xyx^{-1}y^{-1}$. The centrality of $C_n$ in $G_n$ follows from (3). Concretely, the same root list factors $g x_{ij}(a)g^{-1}$ and $x_{ij}(a)$ with congruent labels when $g\equiv I\bmod t^n$. At $n=1$, evaluating each label at zero gives $C_1=0$.

Work in $G_n$, $n\ge2$, with labels in $D/(t^n)$. For $ab=0$ there define $c(a,b)=[x_{ij}(a),x_{ji}(b)]$. Centrality and determinant-one signed permutations make this independent of the ordered pair. The spare position absorbs any determinant sign. It is skew and additive whenever the individual products vanish.

If $abc=0$, then
$$
 c(a,bc)=c(ab,c)+c(ac,b).
$$
Indeed conjugate $[x_{jk}(b),x_{ki}(c)]$ by $x_{ij}(a)$. The extra factors $x_{ik}(ab)$ and $x_{kj}(-ca)$ commute with each other and the old commutator. The two cross commutators are central and contribute $c(ab,c)$ and $c(b,-ca)=c(ca,b)$. Hence $c(t^p,t^q)=q c(t^{p+q-1},t)$ for $p+q\ge n$, $q>0$. With $p=0,q=n$ this gives $n c_n=0$ for $c_n=c(t^{n-1},t)$.

Temporarily divide $G_n$ by $\langle c_n\rangle$. Write $\epsilon=t^{n-1}$, $y_{ij}=x_{ij}(\epsilon)$ and
$$
 Y_{ij}=I+\epsilon(e_i+e_j)(e_i^*-e_j^*)=
 x_{ij}(1)y_{ji}x_{ij}(-1).
$$
All displayed matrices here are exact products over $D$ before passing to the quotient. In particular $Y_{ij}=Y_{ji}^{-1}$ holds exactly. Write $S$ for the subgroup generated by all the $y$ and $Y$.

1. Every positive-degree root centralizes all $y$ by the preceding formula and the ordinary nonopposite root relations. It centralizes $Y_{ij}$ too. Use either orientation of $Y_{ij}$ so the conjugating constant root is not opposite to the acting root. Conjugation of the acting root by that constant then gives a product of positive-degree roots.
2. The group $S$ is abelian. To see that $Y_{ij}$ commutes with $Y_{pq}$, identical unordered pairs are immediate. Otherwise conjugate the two by $x_{ij}(-1)$. The first becomes $y_{ji}$. In the second, at most one of the column and covector changes, by adding or subtracting a coordinate outside $\{p,q\}$. By additivity in that argument the result is $Y_{pq}$ times ordinary $y$ factors. These all commute with $y_{ji}$ by step 1.
3. For three distinct indices, put $u=e_i+e_j+e_k$. Expand the transvection with column $\epsilon u$ and covector $e_i^*-e_k^*$ as the product using $e_i^*-e_j^*$ and $e_j^*-e_k^*$. Split off the unused coordinate in each column. These identities are exact because the row kills both summands in each splitting. Thus
$$
 (Y_{ij}y_{ki}y_{kj}^{-1})(Y_{jk}y_{ij}y_{ik}^{-1})
   =Y_{ik}y_{ji}y_{jk}^{-1}.
$$
In additive notation $H_{ij}=Y_{ij}-y_{ji}+y_{ij}$ satisfies $H_{ik}=H_{ij}+H_{jk}$. Hence $S$ is generated by the $y_{ij}$ and $H_{ir}$ for $i<r$. Their coefficients of $\epsilon$ modulo $t^n$ are exactly the off-diagonal matrix units and $E_{ii}-E_{rr}$, a free integral basis of the trace-zero lattice. This coefficient map is well-defined since the killed commutator maps to identity modulo $t^n$. It identifies $S$ isomorphically with the trace-zero lattice.
4. For $T=x_{ab}(1)$, conjugation sends $S$ into $S$. On the $y$ use the root relations and $T y_{ba}T^{-1}=Y_{ab}$. On $Y_{pq}$ with a different unordered pair use the one-argument splitting from step 2. Eliminate the exceptional $Y_{ab}$ by the three-index relation. The image is **all** of $S$, because the induced map on the trace-zero lattice is conjugation by the integral unimodular matrix $T$. This also handles inverse constant generators without any generation assertion for a positive monoid.

The kernel of reduction to $G_{n-1}$ in this temporary quotient is normally generated by the $y_{ij}$. By steps 1 and 4 it is exactly $S$, since each $Y$ is a conjugate and every root splits into constant and positive-degree factors. The coefficient map is injective there, so
$$
 \ker(C_n\to C_{n-1})=\langle c_n\rangle,\qquad
 |\ker(C_n\to C_{n-1})|\le n .
$$
In particular $|C_n|\le n!$ even without surjectivity of the reduction maps. ∎

**Lemma 3.2.** For $r\ge4$, $\mathrm{SL}_r(D)=E_r$. We include the elementary argument to make the required rank independent of polynomial degrees.

**Shortening a row.** For a unimodular row $(w,z)$ one may replace $w$ by $w+za$ so it is unimodular, using any three specified positions of $w$ and leaving the others unchanged. For $z=0$ this is automatic. Otherwise arrange $w'_1\ne0$. At each irreducible factor of $w'_1$ which does not divide $z$, avoid divisibility of $w'_2$ by that factor. One choice for $a_2$ is the sum, over factors on this list dividing $w_2$, of the products of all other distinct factors on the list. This works modulo each factor by primality.

There are only finitely many maximal ideals containing $w'_1,w'_2$ and avoiding $z$. In fact their polynomial gcd divides a power of $z$. Divide it out. The two remaining polynomials generate a nonzero integer by clearing denominators in a Bézout identity over $\mathbb Q[t]$. For each prime dividing that integer at least one polynomial is nonzero modulo the prime since the two polynomials have no common integer prime factor. A nonzero polynomial in one variable over a finite field belongs to only finitely many maximal ideals there. At each remaining maximal ideal avoiding $z$, choose $a_3$ to make $w'_3$ nonzero in the residue field and combine the choices by the Chinese remainder theorem. Maximal ideals containing $z$ are already avoided by unimodularity of the full row. This proves the assertion. Consequently $E_n$ acts transitively on unimodular rows for $n\ge4$. Shorten, add a combination of the shortened coordinates into the last to make it one, and clear the others.

**Descending one stabilization.** Let $n\ge4$ and let
$$
 A=\begin{pmatrix}X&u\\w&z\end{pmatrix}\in{\rm GL}_{n+1}(D),\quad
 D(a)=\begin{pmatrix}I&0\\a&1\end{pmatrix},\quad
 U(b)=\begin{pmatrix}I&b\\0&1\end{pmatrix}.
$$
Here $D(a)$ denotes a shear only in this paragraph. Choose $a$ with $v=w+za$ unimodular and a column $b$ with $vb=1-z$. Then $A D(a) U(b) D(-v)$ has last row $(0,1)$ and top left block
$$
 Y=X_a-(u+X_a b)v,\qquad X_a=X+ua .
$$
We show the coset $Y E_n$ is independent of the choices and of right elementary multiplication on $A$.

Changing $b$ by $d$ with $vd=0$ replaces $Y$ by $Y(I-dv)$ since $Yd=X_a d$. The last factor is elementary by the unimodular-row version of (3). To compare $a,a'$, right multiplication by $\operatorname{diag}(H,1)$ with $H\in E_n$ carries the corresponding choices to $aH,H^{-1}b$, the rows to $vH,v'H$, and the outputs to $YH$. We may arrange that $v_1=1$ by transitivity, then make the tail of $v'$ unimodular by adding multiples of its first coordinate to its tail. This does not change $v_1$. Change $a$ to $a'$ a coordinate at a time, first coordinates $2,\ldots,n$ and then coordinate one. At each change the untouched entries of the current row are unimodular, so $b$ may be supported there. If the change is $a\mapsto a+e$ then $eb=0$ and direct multiplication gives $Y\mapsto Y(I-be)$, a product of disjoint roots. This proves independence.

Right multiplication by a lower shear changes only the initial choice of $a$, and the block diagonal case was just checked. For $U(c)$ with $c$ supported at index $i$, choose $a_i=0$ by shortening with the other three or more coordinates. Since $ac=0$,
$$
 D(a)U(c)=U(c)D(a)\operatorname{diag}(I-ca,1)
$$
with $I-ca$ elementary. Thus we can first make $w$ unimodular. Now choose $a=0$ and replace $b$ by $b-c$ after the upper shear, which preserves the output. These operations cover all elementary generators. For $\operatorname{diag}(X,1)$ take $a$ unimodular and $b=0$ to obtain $Y=X$. Comparing with the identity proves that if $\operatorname{diag}(X,1)$ is elementary then $X$ is elementary.

**Stable elementarity.** Normalize a determinant-one polynomial matrix at zero using integral elementary operations, available by the Euclidean algorithm. If its degree is $d\ge2$ and its top term $t^d A_d$, the block matrix
$$
 \begin{pmatrix}A-t^d A_d&t^{d-1}A_d\\-tI&I\end{pmatrix}
$$
is elementary equivalent to $\operatorname{diag}(A,I)$ by clearing the off-diagonal blocks. Its degree is smaller and its constant term is identity. Iterating gives $I-tN$ of determinant one. Cayley–Hamilton gives nilpotence of $N$. An integral nilpotent matrix is integrally similar to a strictly upper triangular one. Choose a primitive integral vector in its kernel, extend to an integral basis and induct on the quotient. A unitriangular polynomial matrix is elementary and conjugating each root back preserves elementarity by (3). Descend the stabilizations one coordinate at a time. This proves $\mathrm{SL}_r(\mathbb Z[t])=E_r$ for $r\ge4$. ∎

## 4. From zero signed cost to equal congruence classes

**Lemma 4.1.** Suppose $F,F'$ are weighted graph presentations of the same size $r\ge4$, possibly padded by identities. Let $LF=F'R$ with $L,R\in E_r$ both identity modulo $t^k$, where $k\ge2m+2$. Identify paths of length at most $m$ by the common low coefficients and use common orbit bases there. If the isomorphism induced by $L$ has zero signed costs through $m$, then
$$
                          [L]_m=[R]_m.
 \tag{4}
$$
Neither a positive path nor an isomorphism between the original unrecoded shifts by a code is assumed in this lemma.

*Linearization and grouping.* For signed polynomial presentations $F=I-\sum_{d\ge1}M_dt^d$ take prefix chains. At vertex $(i,h)$ advance by one tick to $(i,h+1)$ when present and reset to $(j,0)$ with signed multiplicity $(M_{h+1})_{ij}$. Use depths $0,\ldots,D_0-1$ with $D_0$ at least the degree. The column relations give $e_{i,h}=t^h e_{i,0}$. Suffix chains are the transposed construction on the transpose. In either case elimination gives the same presentation on the bases.

Padding by unused ticks adds sinks, or sources on the other side. For an added sink, $\left(\begin{smallmatrix}A&C\\0&0\end{smallmatrix}\right)=\binom I0 (A\ C)$. Use the reverse edge with first factor the inclusion to add it. For sources use the projection as first factor from the small graph. These paths preserve base classes and visits. One can switch between prefix and suffix presentations as follows. Split internal vertices by outgoing choices working from the ends backwards, to get one private path per ordered pair and duration $d\ge2$ through the chosen depth. Keep the entire signed weight as a single terminal choice, including zero choices. Transfer it one position earlier at a time by $DV\to VD$, with $D$ diagonal equal to that weight at the intervening vertex and one elsewhere, and the two relevant entries of $V$ one. Then merge paths into suffixes. The diagonal first factor fixes all base generators on pullback. With positive multiplicities the physical arrow label moves along its private path without changing the times of base visits.

For nonnegative presentations the weighted endpoints here can be identified with the unit subdivisions having a private interior per individual edge. After making the paths private per pair and duration, split once more by the individual terminal labels, working backwards along each path. This preserves the times and classes at the bases. Use the reversed construction on the suffix side.

For $i\ne j$, left multiplication by $x_{ij}(t^d)$ subtracts one reset of length $d$ from $i$ to $j$ and adds the departures of $j$ shifted by $d$. Take $D_0\ge d$ also and pad the $i$ chain through depth $D_0+d-1$. Split off one incoming unit at the $j$ base from $(i,d-1)$, retaining the remaining weight, and duplicate the outgoing row. Split the later $j$ ticks by the incoming unit from the preceding duplicate. All reset targets are retained bases. The first copy has the same incoming column as $(i,d)$. Merge them by summing departures, then do the same at each next depth. This gives exactly the desired prefix presentation. In an incoming split the matrices change from $WP$ to $PW$, where $P$ projects the copies to the old vertex in the graph and $W$ has the separated columns. Use the reverse edge with first factor $P$. The forward column map $P$ sends the old generator to the sum of its copies. The extra base copy represents $t^d e_i$. All subsequent changes fix base generators. Thus the induced map is the left multiplier. Negative additions reverse the construction.

For right multiplication by $x_{ij}(t^d)$ take the transposed reversed graph construction on suffix chains. The first split now divides outgoing choices, with the old generator represented by the retained copy. Indeed $P^\top$ is the first factor of the forward edge and maps the retained generator back to the old one. Thus the right change acts by identity on base classes. The positive codes use the incoming or outgoing split directions preserving surviving vertex times. These computations include any unused ticks by padding. With nonnegative data and a unit available, the operations just group the selected arrow with its successor on the left or its predecessor on the right, with an invertible labeling of the pairs.

If $d>m$ and the presentations have nonnegative data through $m$, these signed changes have zero cost in common short bases. For each single change choose sufficiently large nonnegative congruent lifts of the high weights of its starting presentation so the unit is available. For a negative monomial use the starting side of the reversed positive construction. All high coefficients within the chosen depth, including zero at the selected duration, may be raised by multiples of the modulus. Keep the low coefficients and the extra padding beyond that depth unchanged. The rectangular factors in the construction are polynomial in these weights. The corresponding positive change never groups any arrow on a short orbit. The same applies to a switch of linearizations with one common choice of lifts throughout that switch. In prefix order by depth, vertex and copy, the labels and relative order on short orbits depend only on the short coefficients. At a signed endpoint this means using the correction from the canonical order computed with the common low data. Congruence of edge costs from §2 therefore gives zero for the signed change. One uses independent lifts for successive changes with the same short endpoint corrections, without assuming existence of a positive lift of the whole signed path.

More explicitly, fix the two chain depths at least $m$ before making the lifts, order the vertices by depth, original vertex and copy, and retain every zero-weight branch in the prefix-to-suffix construction. Use the same endpoint order wherever a presentation recurs as the end of one change and the start of the next. In either chain convention every periodic word through $m$ has a base visit. Consecutive visits are separated by a duration at most $m$. No choice at a larger duration can affect the words, their relative lexicographic order, or the choice of phase. Interior orbit bases during a switch can be chosen arbitrarily and cancel in the sum. This is why the endpoint corrections for two independently lifted changes agree. Padding to new depths between changes is harmless by the source and sink operations above. The zero cost is the corrected sum for the complete change. There is no need for the separate elementary edges to have zero cost in their own canonical bases.

*The forward implication at high precision.* Write $\delta_j=[L]_j-[R]_j$. If $\delta_k=0$, append $r$ identities and take the pair
$$
             \operatorname{diag}(L,L^{-1}),\qquad
             \operatorname{diag}(R,L^{-1}).
$$
Both lie in $N_k$ in the larger rank by centrality and a determinant-one signed permutation moving one block to the other. Any sign correction is placed off the transported block. The map on the quotient is unchanged. By (3) both are products of ordinary roots of delay at least $m+1$. Split labels into signed monomials. Apply the left product and the inverse right product to the presentation. Intermediate low coefficients agree throughout, so the preceding calculation and path independence give $\chi_j=0$ for $2\le j\le m$.

*Isolated cycles.* At any $2\le i\le k$ take a cycle and a dummy, $F_*=\operatorname{diag}(q,1)$, $q=1-t^i$. For $0<d<i$ put $a=t^d,\ b=t^{i-d}$, write $E,H$ for upper and lower roots and $s=E(1)H(-1)E(1)$. Then
$$
 A_*=sH(b)E(-a)=\begin{pmatrix}b&q\\-1&a\end{pmatrix},\qquad
 B_*=H(a)sH(b)=\begin{pmatrix}b&1\\-q&a\end{pmatrix},
 \qquad A_*F_*=F_*B_* .
$$
Choose $p=1+t^i+\cdots+t^{(k-1)i}$. In the expanded left word substitute
$$
 E(x)\mapsto(E(qpx),E(px)),\qquad H(x)\mapsto(H(x),H(qx)).
$$
The resulting pair $A_0,B_0$ preserves $F_*$ and acts trivially on the quotient. It agrees with the given pair modulo $t^k$ by the left labels and invertibility of $F_*$ there. The normalized pair $A_*A_0^{-1},B_*B_0^{-1}$ has cost $-d$ at $i$ and zero elsewhere. Indeed its action on the cycle quotient is multiplication by $t^{i-d}$, the action of that power of the shift, and the cycle has just one orbit. Use identity for $d=0$.

At any level $j\le i$ the two normalizing words have identical labels. The difference class of the normalized pair there is represented by
$$
 A_*B_*^{-1}=s[H(b),E(-a)]s^{-1}.
$$
By §3 this is $-d c_i$ at level $i$ and zero below.

*Conclusion.* Subtract the normalized difference classes of orders $2,\ldots,k$ successively from $\delta_k$, always using the same two positions in the original rank. At order $i$ the remainder vanishes one level lower, so some $0\le d_i<i$ suffices by Lemma 3.1. The final remainder is zero. To evaluate the signed cost, take the direct sum of the given pair with disjoint inverse isolated models with those digits. Centrality permits moving each model to its own slots after stabilization. Thus the total difference at $k$ is zero. Costs add under direct sums ordered by component at both ends, since no orbit crosses components. For signed edges take lifts keeping off-block entries zero. The high-precision implication now gives $\chi_i=-d_i$ for $2\le i\le m$. If the costs vanish these digits all vanish. All the later models disappear on reduction to $m$, proving (4) in the original rank. We never infer equality at smaller rank from a stabilized equality. ∎

**An exact description of the obstruction.** We record a strengthening, which also gives an alternative way of removing the discrepancy in §6. The loss of precision in the proof of Lemma 4.1 does not lose any information about the group $C_m$.

**Proposition 4.2.** In every rank $r\ge3$ there is an isomorphism
$$
                 C_m\ \simeq\ \prod_{i=2}^{m}\mathbb Z/i
$$
compatible with reducing $m$ and adding identity coordinates. On pairs as in Lemma 4.1 it sends $[L]_m-[R]_m$ to the list $(\chi_i)_{2\le i\le m}$. In particular the cyclic layer at $i$ has order exactly $i$.

*Proof.* Fix $k\ge2m+2$. For a vector $(v_i)$ add in $C_k$ the normalized isolated-cycle differences just constructed, in two fixed positions, choosing $-d_i=v_i\bmod i$. Project the sum to $C_m$. This defines a set map into $C_m$.

Here is the point that makes the construction faithful. Any signed sum of the models with indices at most $m$ which vanishes after projection to $C_m$ can be cancelled in $C_k$ by adding models **only at indices above $m$**. Start the layer-by-layer subtraction at $m+1$ and continue through $k$. Now put all the models in disjoint positions by stabilization and take their direct sum, using inverse maps for negative signs. Their difference at $k$ is zero by functoriality and centrality. Stabilize to rank at least four if necessary. The high-precision implication in the proof of Lemma 4.1 shows that the total costs through $m$ vanish. The extra models have zero costs there. Thus the original signed sum of vectors is zero.

In particular the set map is injective. The upper bound $|C_m|\le m!$ proves surjectivity. Applying the same argument to the sum of two model representatives minus the representative of its class shows that the inverse is additive. Applying it with two different high precisions uses the larger precision for both, since the low labels of the normalizing words agree. Reduction discards precisely the higher models. Adding coordinates transports the same representatives. Finally the subtraction argument of Lemma 4.1 identifies the inverse on any given pair with its signed cost vector. ∎

This calculation is for the quotient by the normal elementary subgroup. Replacing that subgroup by all matrices congruent to identity would erase the obstruction entirely.

## 5. Polynomial paths with prescribed endpoints

We need an exact endpoint and an estimate relative to the current vertex, even on paths of arbitrarily large norm.

Let $\beta>1$. Write $\mathcal A$ for the Banach algebra of real series of finite norm $\|f\|=\sum |f_i|\beta^{-i}$ and $\mathcal A_{\mathbb Z}$ for its closed subring of integral series. Use the maximum row sum of entry norms for matrices. For an elementary series word $W$ with integral labels, $W[N]$ means its polynomial product after cutting each label at degrees $<N$. This respects word products and inverses. The product converges to the matrix of $W$. Every cutoff $N\ge j$ gives the same element of $G_j$, by agreement of individual labels modulo $t^j$.

### 5.1. A two-coordinate choice at low precision

On two distinct coordinates use the word
$$
 D(s,b)=x_{12}(s)x_{21}(b)x_{12}(-s/u)x_{21}(-bu),\qquad u=1+sb .
$$
It gives $\operatorname{diag}(u,u^{-1})$ for a unit $u$.

**Lemma 5.1.** Put $m=2l$, $l\ge1$. Given $H\ge m$ and $z\in C_H$ zero on reduction to $C_m$, on any two designated coordinates there is an elementary series word $Z$ over $\mathcal A_{\mathbb Z}$ with matrix identity and $[Z[N]]_H=z$ for every $N\ge H$. All labels have delay at least $l$. Every partial product of $Z$ or its inverse differs from identity by at most $C_\beta\beta^{-l}$ in norm, uniformly in $H,z$ and the rank.

*Proof.* For $m<n\le H$ use the eight letters
$$
 Z_n=D(t^l,t^{n-l})D(t^{l+1},t^{n-l-1})^{-1}.
$$
The diagonal matrices cancel exactly. At level $n$ each four-letter word reduces to an opposite-root commutator. Lemma 3.1 gives the class $(n-l)c_n-(n-l-1)c_n=c_n$. Every lower class vanishes by the same calculation. Starting at $m+1$, subtract multiples of these classes one level at a time through $H$. This gives the required product in the actual rank. All labels have norm $O_\beta(\beta^{-l})$ by the geometric series for $(1+t^n)^{-1}$. Each complete block is identity, leaving at most one unfinished block in a partial product, also on reversal. $\square$

### 5.2. Exact tracking

**Theorem 5.2.** Fix $r\ge3$ and $\beta>1$. There are constants $q_0,K$ depending only on these choices with the following property. Let $q\ge q_0$ and $H=4q$. Suppose
$$
 A:[0,1]\longrightarrow {\rm SL}_r(\mathcal A),\qquad
 A(0)=I,\qquad A(s)\equiv I\bmod t^H,\qquad A(1)=M\in N_H
$$
is norm continuous. There is a finite walk from $I$ to **exactly** $M$ by left multiplication by $x_{ij}(\pm t^d)$, $d\ge q$. Its vertices $X$ can be assigned nondecreasing times $s$ from zero to one with
$$
                       \|XA(s)^{-1}-I\|\le K\beta^{-q}.
$$
The error has delay at least $q$. For any finite family of paths in that rank we can advance just one walk per step with the same bound at a common time, allowing waits and requiring visits to any prescribed finite set of times. No bound on the paths or initial elementary factorizations enters $K$.

*Proof.* Three facts will be used.

**Rounding.** If $P\in\mathrm{SL}_r(\mathcal A)$ and $P\equiv I\bmod t^a$, then for sufficiently large $a$ there is $P'=P(I+E)$ in $\mathrm{SL}_r(\mathcal A_{\mathbb Z})$ with $E$ of delay $a$ and $\|E\|=O_{r,\beta}(\beta^{-a})$. To start, choose successive coefficients of a matrix $E_0$ of delay $a$ so that $P(I+E_0)$ is integral. Each new coefficient enters with coefficient one, so every correction can be taken between $-1/2$ and $1/2$. This gives the norm bound for $E_0$. The determinant of the product is the integral series $\det(I+E_0)$, within $O_{r,\beta}(\beta^{-a})$ of one. Its inverse exists by the Neumann expansion and is integral. Divide one column of the product by this determinant. The combined right correction has the same bounds. Leave integral vertices unchanged.

**Small edges.** For fixed $C$, an integral determinant-one series matrix differing from identity by delay $2a$ and norm at most $C\beta^{-2a}$ has a word of bounded length with label delays $a$ and label norms $O_{r,\beta,C}(\beta^{-a})$, for sufficiently large $a$. Gaussian elimination uses unit pivots close to one, with pivot errors and off-diagonal labels of the original delay and order of magnitude. This follows by induction through the bounded number of eliminations, inverting each pivot by the Neumann expansion. Pair the final diagonal entries with one reference coordinate using $D(t^a,(u-1)/t^a)$ for each pivot $u$. Division by $t^a$ costs $\beta^a$ in norm.

**Shortening an identity word.** Let $V$ be any finite integral series word with matrix identity whose individual labels have delay $2q$ and norm at most $C\beta^{-2q}$. For all sufficiently large $N$ the polynomial $V[N]$ admits a factorization by signed monomial roots of delay $q$ such that
$$
               \limsup_{N\to\infty}\ \max_{\text{prefix }P}\|P-I\|
                         \le K_0\beta^{-q}.
$$
Here $K_0$ depends only on $r,\beta,C$, with $q$ sufficiently large in these data. The starting cutoff may depend on the whole word.

First observe why conjugating a small completed loop costs arbitrarily little extra. Call any integral series identity word good if it has this factorization property for a fixed $K_0$. Finite concatenation preserves goodness with the *same* constant, since completed words tend to identity. Inversion does too, since each reversed inverse prefix is the inverse total times an original prefix. Goodness is preserved by conjugation by any fixed elementary integral series word $G$. To prove it, put $Z=V[N]$ for the good word and $B=G[N]$. We need
$$
                         B Z B^{-1}=[B,Z]Z .
$$
The commutator $B(ZBZ^{-1})^{-1}$ has a factorization with every prefix tending uniformly to identity. Indeed expand the letters of $B$ and their $Z$-conjugates by the same formula $\Phi$ in (3), with conjugators $I,Z$ respectively. This gives lists $A_i,B_i$ of matching root positions, of fixed finite length, bounded labels, and label differences tending to zero. With $P_i=A_1\cdots A_i$, the ratio of the two products is
$$
               \prod_{i=d,\ldots,1} P_{i-1}(A_iB_i^{-1})P_{i-1}^{-1}.
$$
Each difference label $x$ is integral polynomial with norm tending to zero. Factor $x=t^j(x/t^j)$, choosing $j$ tending to infinity so slowly that $\beta^j\|x\|\to0$ and $j\le\operatorname{ord}(x)$, omitting zero labels. This is possible since $\|x\|\ge\beta^{-\operatorname{ord}(x)}$ when $x\ne0$. Use this factorization in (3). The conjugators and their inverses are bounded for the chosen word. All resulting labels tend to zero in norm, and their delays go to infinity. Splitting them into signed monomials preserves the bound within each label, since a partial sum in coefficient order has no larger norm. There are boundedly many labels before splitting, independently of $N$. This proves the assertion about the commutator and hence about conjugation.

For the shortening itself take all successive vertices of $V$ and substitute $t\mapsto \sigma t$ for $0\le\sigma\le1$. These paths are continuous by polynomial approximation and contractivity. Round the vertices on the right at delay $2q$, with both ends fixed at $I$. If $P_i(\sigma)$ denotes an unrounded vertex, consecutive right increments before rounding are small since they are single contracted letters. This remains true, up to a uniform constant, for adjacent vertices taken at nearby parameter values $\sigma,\tau$. Indeed
$$
 P_i(\sigma)^{-1}P_{i+1}(\tau)
 =P_i(\sigma)^{-1}P_i(\tau)\cdot P_i(\tau)^{-1}P_{i+1}(\tau)
$$
and we can make the first factor within $\beta^{-2q}$ of identity at all the finitely many vertices. Right rounding multiplies the increment on the left and right by small corrections. Each mixed rounded edge therefore has a word by the small-edge assertion with at most $B_0$ letters of delay $q$ and norm at most $C_0\beta^{-q}$. These constants depend only on $r,\beta,C$. Keep the original one-letter edges at one and the empty words at zero.

All identity words of at most $4B_0$ such letters are good for one common $K_0$, by the bounded product estimate and monomial splitting. At nearby parameters replace just one rounded interior vertex at a time, using mixed edges. The old two-edge route followed by the reverse of the new one is such a short identity word. The ratio of the two full loop words is a conjugate of this short word, with the common suffix cancelling. This equality holds after every label truncation, since inverse occurrences are kept as inverses. The same applies to changing just the edge words at fixed vertices. By the closure properties, goodness of the full loop is locally constant in $\sigma$, with no continuity required of the rounding choices. At zero it holds for the empty word. Connectedness proves goodness at one. This proves the shortening assertion.

**Constructing the walk.** Write $B(s)=A(s)^{-1}$ and take a finite partition so fine that $\|B(s)^{-1}B(t)-I\|\le\beta^{-H}$ for any two times in a common subinterval. This can be done simultaneously for the given paths. Round $B_i=B(s_i)$ on the right at delay $H$, obtaining $H_i=B_i(I+E_i)$, exact at both ends. The successive right increments $H_i^{-1}H_{i+1}$ have delay $H$ on their errors and norm error $O_{r,\beta}(\beta^{-H})$. Write them as bounded-length words with delay $2q$ and label norms $O_{r,\beta}(\beta^{-2q})$. Their concatenation $W$ has product $M^{-1}$.

By Lemma 3.1, $M^{-1}$ also has a polynomial word $D$ of signed monomial letters of delay at least $2q$. Apply the shortening assertion to $D W^{-1}$. For $N$ exceeding all degrees in $D$, the resulting polynomial product is exactly $Y_N=M^{-1}W[N]^{-1}$. First perform this shortened word at time zero and then follow $W[N]$, multiplying on the right. The endpoint is exactly $M^{-1}$. At a partition vertex the cumulative product $X'$ satisfies
$$
             B_i^{-1}X'\longrightarrow B_i^{-1}H_i=I+E_i
$$
as $N$ increases. Choose $N$ after the whole partition and all words, so this extra approximation error is below $\beta^{-H}$ at every vertex simultaneously. This is the step that allows unbounded vertex norms. Within an edge the relative error is still $O_{r,\beta}(\beta^{-2q})$ by bounded length, even after splitting the labels into signed monomials. Each walk can wait at an endpoint of an edge while another traverses its edge. The variation bound across that interval gives the same estimate throughout.

Finally invert every vertex, writing $X=(X')^{-1}$. Then $XA(s_i)^{-1}=(B_i^{-1}X')^{-1}$, the steps are left multiplications, and the walk ends at $M$. The initial shortening costs at most $(K_0+1)\beta^{-q}$ for large $N$ before inversion. Increasing the uniform constant once proves all claims. $\square$

## 6. Matching short orbits and removing the congruence obstruction

Fix $U$ and a completion as in (1). We first arrange common returns, then move cuts so that the transported isomorphism has zero signed costs. The polynomial lift will be made only after fixing the finite graphs and the precision in §8.

### 6.1. A common return series

First pass independently to higher-block graphs with a distinguished edge on each side whose spanning deletion is primitive of positive entropy. Here is one construction. Take a periodic walk containing an edge with an alternative having the same terminal vertex and an edge with an alternative having the same initial vertex. Such a walk exists by branching and strong connectivity. Use a sufficiently long word along it starting with the former and ending with the latter, as one edge of the higher-block graph. Bypass it from its prefix to its suffix by taking the alternative last edge, fixed connectors around a long stretch of a different periodic orbit, and the alternative first edge leading into the suffix. Take the middle stretch longer than twice the word. A forbidden occurrence overlapping either old end for at least one least period must have the old phase, contradicting the adjacent alternative. An occurrence with only shorter overlaps contains an arbitrarily long common piece with the other periodic orbit, impossible for sufficiently long words on these two fixed distinct orbits. The bypass gives strong connectivity. Choose two other distinct periodic orbits of consecutive large lengths before fixing the word length. Both survive by the same bounded common piece argument. This gives period one and positive entropy.

Keep the notation $A,B$ for the current unit graphs. There is a strictly positive integer matrix $R$ with $AR=RB$. Indeed the product of a positive right Perron column of $A$ and a positive left Perron row of $B$ is a real solution. The linear system has rational coefficients. Approximate inside its solution space by a strictly positive rational matrix and clear denominators. Only the common Perron root is needed for this step. Let $i$ be the terminal vertex of the distinguished edge in $A$, $j$ the initial vertex of that in $B$. Choose $L>b,w$ so large that the two spanning deletions each have at least two orbits of every least period $\ge L$. For each $a$ choose $R_{aj}$ distinct paths of length $L$ from $a$ ending with the first distinguished edge and otherwise avoiding it. Dually choose $R_{ib'}$ paths of length $L$ to each $b'$ starting with the second distinguished edge and otherwise avoiding it. The spanning deletions supply these paths for all sufficiently large $L$. Choose $L$ with unselected paths still available on both sides for an ordinary reset.

Put a hub $o$ after each match on the first side, before each on the second. Realize the first rule by a suffix graph reset by the distinguished edge. Keep at most $L-1$ trailing avoiding edges, remembering the actual vertex. At a reset distinguish a match from an ordinary reset, with identical departures. The match status is decided by the preceding suffix. The second graph uses the reversed rule on reversed paths. Use just the states that occur. The labels determine the states in bounded windows. Deleting the match state leaves a primitive graph. On the first side reach ordinary reset by an avoiding connector, an unselected avoiding prefix and the special edge. From ordinary reset replay any short suffix since reset, or use an avoiding connector and replay a full suffix. Avoiding periodic paths give closed walks of all sufficiently large lengths. The reverse argument applies on the second side.

In particular the bound $L$ on the onset of multiple primitive orbits was chosen on the two distinguished-edge deletions, before the match graphs existed. Every avoiding orbit has its unique periodic suffix labeling, or the reversed labeling on the other side, and avoids the hub. Hence the same bound works on the new hub deletions. This order of choice will allow rotations at every length above $b$.

Matches cannot overlap since the distinguished edge occurs just once at the specified end of a word. The number of all returns to $o$ at length $n$ vanishes for $0<n<L$, and for $n\ge L$ is
$$
                 (A^{n-L}R)_{ij}=(RB^{n-L})_{ij}.
$$
For example on the first side the prefix before the final match is arbitrary, and reading from reset is deterministic. The common series of *first* returns $H_o$ follows by unique concatenation. The full determinants agree by equality of the rational nonzero time operators, or by the trace identity. The Schur complement at $o$ is $1-H_o$, so the deleted determinants agree too.

Take $1<\alpha<\beta<\lambda$ with $\alpha$ above both hub deletion radii and $\beta$ above all non-Perron eigenvalue moduli of the full graphs. This is possible by strict Perron monotonicity. We have $[t^n]H_o\le C\alpha^n$. Since $H_o(1/\lambda)=1$ and the return lengths have gcd one, reserve a finite family of direct first returns with gcd one and sum of weights at $1/\beta$ greater than one. Also reserve a finite number of additional distinct returns, including any fixed number of equal length. The primitive positive-entropy hub deletion gives unbounded counts for all sufficiently large lengths. All reservations here become direct loops by the expansions below.

For the sizes, let $g$ be at least the larger of the two original matrix orders. Allow $g$ common generator slots, one spare for lifting and determinant signs, and two fresh slots $x,y$ for §8.2, with $y$ also used in §8.3. We can reserve more. Use one twin per such slot and two additional twin anchors, each with a distinct direct return of the same length. Reserve separate loops for $o$, a supplier $s$ and a distributor $r$ in §7 as well as the finite family already chosen. The thresholds for movements just among twins in §7 depend only on these choices and $\beta$. Choose $l>w$ sufficiently large for these thresholds and $4C_\beta\beta^{-l}<1/8$ from Lemma 5.1, with $m=2l\ge L,b$. Take $k\ge2m+2$.

### 6.2. Extracting the cycles

All groupings here concatenate a selected nonloop with its successor or its predecessor, tracking the individual copies. Occurrences of that same nonloop cannot be consecutive. The pair carries its two labels and keeps its time interval, so this is a conjugacy also on the unit subdivision. We do not group through the hub. An outsplit chooses copies of a vertex by a partition of departures and duplicates arrivals, including the targets of any loops. All these moves preserve hub visits and times.

First equalize the two nonhub orders to a common number at least four. In either deletion some vertex has at least two outgoing deletion edges, by strong connectivity and positive entropy. Split that vertex in the full graph into two parts, each receiving at least one such departure. The new deletion is exactly the corresponding outsplit of the old one. It is still strongly connected, since from any assigned part one can take an assigned edge, follow an old connecting path and choose the desired final copy at arrival. It has the same periodic orbits and entropy by the splitting code. This operation increases the nonhub order by one and leaves hub visits unchanged. Repeat as necessary. Call the resulting nonhub positions ordinary, and mark four of them. All ordinary positions will be treated alike.

Take $E>k+m$ much larger than $k$ and the reserved return lengths. Expand arrows out of $o$ forward until length $E$ or return, then arrows into $o$ backward until length $E$ or arrival at $o$ on the backwards walk. The mixing deletion supplies arbitrarily many length-$E$ entrances from the hub and exits to the hub at each old nonhub vertex for large $E$. By extending distinct surplus copies along fixed walks of lengths $j\le m$ in the deletion, reserve entrances and exits at every ordinary vertex of lengths $E+j$ for $0\le j\le m$. Retain the other branches. For example, to increase an entrance length follow one fixed avoiding walk ending at the desired vertex and expand one fresh entrance at its initial vertex along that walk. For an exit use the reverse rule. Walks of each of the finitely many lengths exist since the deletion has incoming and outgoing arrows at every vertex. These reservations are possible because each original vertex has as many independent length-$E$ copies as needed.

Set a large extraction threshold $h>k$. Take a final precision $n$ sufficiently large compared with $h,E,m$ and use a raw precision $P\ge n+m$ above all tagged degrees. A precision means we operate on the indicated surplus edges below that degree and leave all other edges in the graph. The resulting graphs are finite.

Process internal ordinary edges of length less than $h$ in increasing length. Group a nonloop forward once. To extract a loop of length $d$ at $i$, outsplit $i$ by that departure alone. The new vertex $c$ has the principal $d$-loop and a $d$-edge to $i$. Arrivals are copied. At $c$ proceed as follows.

1. For $d\le m$ keep a copied entrance from $o$ of each length $E+j$, $0\le j\le m$. For $d>m$ keep one of length $E$. Group all other copied arrivals except the principal loop forward through $c$ until none remain below $P$. The loop may be traversed repeatedly.
2. Now group $c\to i$ forward through $i$ once. All remaining arrows from $i$ to $c$ have length at least $P$, so extra loops at $c$ are that late. From the old reserved exits keep at $c$ exits of each length $E+d+j$ for $0\le j\le m$ if $d\le m$, and just $E+d$ otherwise.
3. Group all surplus nonloop departures below $P$ backward through $c$. Below $P$ their predecessors are now only the retained entrances and principal loop. The original reservations at $i$ have survived and can be copied anew.

This leaves $c$ isolated below $P$ except for the principal loop and retained hub connections. An arrow already of length at least $P$ stays that late under all groupings and copying. In an outsplit all nonselected departures stay on the old side. New active edges created in handling degree $d$ are strictly longer than $d$. In each clearing pass degrees strictly increase along every branch. This proves finiteness by induction on degree and shows that below any fixed cutoff the choices can be kept consistent as $P$ grows. Clear surplus ordinary hub entrances forward and exits backward, keeping one of each at length $E$. A surplus arrival at a vertex is paired with all its departures, never a selected subset.

The deleted determinant modulo $t^h$ is now $\prod_c(1-t^{d_c})$. The deletion determinant stays exactly the original one by cancellation of $1-H_o$ in formal series, since all moves preserve the full determinant and first returns. Successive coefficients give the same numbers of extracted loops of each length below $h$ on the two sides. These multiplicities equal the least-orbit counts of the hub deletion below $h$ by the periodic product identity, equivalently by factoring the formal trace identity into contributions of primitive periodic orbits. In particular every orbit through $w$ is a principal loop since $L>w$, and at every length $L\le d\le m$ there are at least two principal loops.

### 6.3. Recutting on the actual graph

Call the presentations at this stage raw. Their coefficients agree modulo $t^k$. For the internal blocks this follows from extraction, and the borders have delay at least $E$. Up to degree $k-1$ the direct loops are counted by the common first returns, since a return using any nonhub vertex uses a long entrance. Transport the map and the periodic matching through $b$ by the actual two codes, obtaining $U_{\rm raw}$ and the transported matching. All orbits through $b$ are principal loops.

**Moving cuts.** Assign potentials $0\le r_c<d_c$ at principal vertices of length $\le m$ and zero elsewhere. Change every duration $a$ on a directed edge $v\to u$ to
$$
                          a+r_u-r_v.
$$
This takes the old cut at $\tau$ and vertex $v$ to the new cut at $\tau+r_v$, retaining the edge name. Principal loops keep their lengths. Tagged exits remain positive, entrances lengthen and all other affected edges have length at least $P-m\ge n$ after the change. The new cuts are strictly increasing. Moving them back gives the inverse. Both codes are local by the finite duration bound and bounded potentials. The phase from the old to the new loop basis is $-r_c$ in the left shift convention. The code fixes the times of visits to $o$. These moves may be made one vertex at a time.

First do this only through $b$, and rename the equal-length vertices, so that the specified matching through $b$ becomes identity in the new common bases. More precisely, apply its permutation and phases on the source, using the target basis for the new names. All phases occur. The graphs still agree modulo $t^k$. For $b>1$ the transported ordered map now has zero signed costs through $b$ by (1) and composition. For $b=1$ the initial step just names the fixed points and we need no signed assertion.

For each $b<d\le m$ choose one principal $d$-loop. If $d<L$, all such orbits avoid the hub and one exists by the choice of $b$. For $d\ge L$, the deletion supplies one even if other $d$-orbits meet the hub. Use the common low labels of all periodic paths through $m$ on the two sides.

The only short trajectory through the chosen vertex is its principal loop, since a distinct trajectory must use an incident nonprincipal edge of duration greater than $m$. Recutting at this vertex has zero permutation signs in the common names and changes just one phase by $-r$. By the necessity and composition result of §2 the cost of the transported map changes by $+r$ at $d$ and is unchanged at every other length through $m$. The common bases for all other paths can be retained since their arrows and durations are unchanged. Choose these cuts to make every cost through $m$ zero.

**Cleanup.** On each side, for each such short vertex of length $d\le m$ with potential $r_c$ (zero on the target), keep the entrance with $j=m-r_c$ and the exit with $j=r_c$. Their new lengths are exactly $E+m$ and $E+d$. Group all other short hub entrances forward through $c$ to precision $n$, retaining every bypass. Next group the surplus short hub exits backward to precision $n$. Below $n$ the only predecessors at that point are the loop and the retained entrance. No residual interaction can enter the range, and all nonhub internal arrows below $n$ apart from the loops are unchanged. Neither pass changes the pure loop or a short direct hub path.

The cleanup only groups edges longer than $m$, so it acts identically on every short name. The cleaned presentations still agree modulo $t^k$. For the codes $C_1,C_2$ from raw to cleaned graphs, the new ordered map $U'=C_{2*}U_{\rm raw}C_{1*}^{-1}$ has zero costs through $m$ by composition. The required periodic matching through $w$ in the common bases is identity. No choice of a matrix lifting $U'$ has been made. All estimates below are uniform over these cuts at fixed $h$.

### 6.4. Estimates on the cleaned graphs

Write their presentations in hub-first order as
$$
 F_i=\begin{pmatrix}q_i&-x_i\\-y_i&T_i\end{pmatrix}.
$$
The identities $\det T_1=\det T_2$ and $q_i-x_i T_i^{-1}y_i=1-H_o$ hold at every finite precision. The matrices $T_i^{-1}$ have integral series of finite $\beta$-norm since the common deletion determinant has no root in the closed disk $|t|\le1/\beta$.

Put $\tau=\alpha/\beta<1$. For a nonhub pair append its fixed entrance and exit to each edge. This injects the edges into first returns of length increased by the two connector lengths. Use one or zero connectors when one or both endpoints are the hub. Thus all tails from degree $n$ are bounded in norm by $O_h(\tau^n)$, uniformly at fixed $h$. The ordinary pair shift is exactly $2E$, independent of $h$. The ordinary block has fixed size. Write $D_i$ for the **actual** ordinary principal submatrix of $T_i$ and put $Q=\operatorname{diag}_c(1-t^{d_c})$. Let $x,y$ be the common rows and columns given by the retained entrances and exits alone. At finite precision we have
$$
 \begin{split}
 D_i&\equiv I\bmod t^h,\qquad \|D_i-I\|=O(\tau^h),\\
 T_i&=D_i\oplus Q+\Delta_i,\qquad
 x_i=x+\xi_i,\qquad y_i=y+\upsilon_i .
 \end{split}                                                    \tag{5}
$$
The three errors have delay $n$ and norm $O_h(\tau^n)$. The first line has a constant independent of $h$. We can also bound the inverse errors directly by the return series. For each nonhub vertex $u$ choose its retained entrance and exit of lengths $p_u,q_u$. For any family of internal paths from $u$ to $v$ counted by a matrix $P(t)$, the chosen entrance and exit give
$$
      \sum_{u,v}\alpha^{-p_u-q_v}\|P_{uv}\|_\alpha\le H_o(1/\alpha).
$$
Indeed these are first returns, and their first and last edges recover the chosen connectors. This works even for empty internal paths. For the ordinary paths counted by $D_i^{-1}-I$ we have $p_u=q_v=E$ and length at least $h$. Consequently $\|D_i^{-1}-I\|_\beta\le \alpha^{2E}H_o(1/\alpha)\tau^h$. For $T_i^{-1}-(D_i\oplus Q)^{-1}$ the paths counted are exactly those using at least one omitted internal edge. Their length is at least $n$, while $p_u\le E+m$ and $q_v\le E+h$. This bounds even the sum of all entry norms by $\alpha^{2E+m+h}H_o(1/\alpha)\tau^n$. At fixed $h$ the actual inverse is uniformly bounded in $n$ and its difference from the model inverse has delay $n$. Finally $q_1-q_2=x_1 T_1^{-1}y_1-x_2 T_2^{-1}y_2$ has delay at least $h+2E$ for large $n$.

## 7. A single finite preparation for all intermediate graphs

A presentation is admissible if it is $I-M$ with $M$ nonnegative and without constant term. A rectangle is a polynomial increment $Y$ with zero constant and disjoint sets of nonzero rows and nonzero columns. In particular $Y^2=0$.

**Lemma 7.1.** If $F'=(I+Y)F$ and $F,F'$ are admissible, there is a conjugacy with column action $I+Y$. On the right the action is identity. If the delay of $Y$ exceeds $w$, the common paths of period at most $w$ can be left unchanged.

*Proof.* Write $Y=Y_+-Y_-$ coefficientwise. The common expansion
$$
                    (I+Y_+)F=(I+Y_-)F'
$$
is admissible. At every position and degree the side with zero direct addition has just the old edge count plus concatenations. On either side process selected nonloop edges by increasing duration. All new concatenations needed for a given duration come from smaller durations already processed, and the operand rows stay fixed by disjoint support. The formula thus ensures availability. A single operation groups the selected arrow with every successor. Here is a direct check on the column action. For a selected $i\to j$ of duration $a$, pasts with fixed future at $j$ split according as the selected arrow immediately precedes the cut or does not. The latter pasts give exactly the new pasts at $j$. The former give all pasts at $i$ with fixed concatenated future starting at time $-a$, of class $t^a e_i$. Other base generators are unchanged since no other cut is removed. Thus the action is $x_{ij}(t^a)$. For grouping with the predecessor, only a future starting with the selected arrow loses its initial cut. Split by the previous arrow $u\to i$ of duration $d$. The classes sum to $\sum_{u\to i} t^d e_u=e_i$ by the unchanged column at $i$. The action is identity. One can read this argument first on vertices admitting right-infinite futures. Any remaining classes are determined from these and the zero classes of sources by the column relations on the finite acyclic remainder. More explicitly, on the subgraph of vertices having no right-infinite future the adjacency is nilpotent. Remove its vertices in reverse topological order, eliminating the sink generator by its incoming relation. The vertex classes with futures generate before the removal since the removed classes have been so expressed. In a forward grouping, every old future can be grouped from its initial cut. For backward grouping at $i$, if every future starts with the selected arrow, use the displayed incoming relation, which remains valid whether or not a future at $i$ survives. Alternatively use the elementary incoming and outgoing split calculations of §4, which on nonnegative weights require only the column relations. Compose and reverse the second expansion. The right version uses predecessors. A selected edge longer than $w$ cannot lie on a path of period $\le w$ on the unit subdivision, since the edge has private interior. In the common expansion identify all short names identically. ∎

### 7.1. Splitting the hub

Outsplit $o$ into a retained copy $o$, supplier $s$, distributor $r$ and the twins of §6. Give $s$ the reserved mixing family and a distinct loop of duration $d_0$. Give $r$ a reserved loop and one entrance to every old nonhub vertex. Use length $E$ at ordinary and long-cycle vertices and $E+m$ at cycles of length $\le m$. Give each twin its one reserved equal-length loop and keep another loop at $o$. Remaining departures stay at $o$. Duplicate incoming targets including those of the split loops. Expand the $s\to r$ copy of the $d_0$ loop forward through $r$.

Let $C$ have columns $e_o$ indexed by the new copies and let $D_0$ have their assigned departure rows before duplicating targets. Set
$$
 K_0=\begin{pmatrix}I&-C\\0&I\end{pmatrix},
 \qquad K=(I+t^{d_0} e_s e_r^*) K_0,
 \qquad T=\begin{pmatrix}I&0\\-D_0&I\end{pmatrix}K_0^{-1}.
$$
Direct multiplication gives $\mathcal F_i=K(F_i\oplus I)T$. Both $K,T$ are common. The outsplit acts on the quotient by $K_0$ because the pullback sends every copy to the old generator. For weighted arrows, first put distinct unit interiors on all edges and split by initial segments, duplicating the last arrow of arrivals. When a last arrow to the split vertex has been duplicated, split its preceding private vertices by departure backwards along that edge to restore private interiors. These splits fix all base classes on pullback except the stated identification of copies. The subsequent expansion acts by its left multiplier. Thus the split and expansion together act by $K$ on the stabilized quotient. This also follows from the outgoing-split factor with first factor the projection from fine columns to coarse ones.

The row $\ell=e_s^*\mathcal F_i$ is fixed, because $e_s^*K=e_s^*+t^{d_0}e_r^*$ uses only new positions. The supplier has an exit to each other vertex, by its loops and the expansion through $r$. Each other row has one common seed arrow to $s$. For old nonhub vertices these are the duplicated exits, of degrees $E$ at ordinary vertices and $E+d$ at extracted cycles of length $d$. For the hub and new copies use the assigned loops.

### 7.2. The supply inequalities

Let $a_i$ now be the multiplicities by duration of the selected mixing family at $s$, with maximum duration $D$. Take $\gamma>\beta$ with $c=\sum a_i\gamma^{-i}-1>0$. For a nonsupplier row $u$, start from one designated arrival to $s$ of duration $p_u$. Measure age relative to $p_u$. Expanding only descendants along the selected family until a switch age gives counts
$$
 R_0=1,\qquad R_j=\sum_i a_iR_{j-i}\quad(j>0),\qquad R_j=0\quad(j<0).
$$
All $R_j$ are positive from some $t_0$ on. Indeed the selected lengths generate every residue modulo $D$ by nonnegative sums since their gcd is one, and one can then add $D$. Put $A=\min_{t_0\le j<t_0+D}R_j\gamma^{-j}>0$. From age $t_0+D$ on expand exactly $\lceil A\gamma^j\rceil$ arrivals at age $j$. Their availability follows by induction since the preceding $D$ ages generate at least $A(1+c)\gamma^j$ arrivals. The leftovers at $s$ are at least $Ac\gamma^j-1$.

Choose $r\ge t_0+D$ with $Ac\gamma^r\ge2$ and let $\kappa=\min(1,A,Ac/2)$. Pick one exit of degree $f_v$ to each $v\ne s$, and set $f_s=0$. There are at least $\kappa\gamma^j$ edges to $v$ at duration $p_u+j+f_v$ for $j\ge r$. One schedule supplies all the columns, including the leftovers for $s$. Take $J\ge r$ with $\kappa(\gamma/\beta)^J\ge1$ and $(\gamma/\beta)^{J-1}\ge\beta$. Thus
$$
 b_{uv}=J(1+p_u+f_v)
$$
suffices to provide $\beta^a$ edges in every degree $a\ge b_{uv}$ through any chosen finite stopping degree. Expand through that degree in each row, keeping all surplus. Indeed $j\ge J+(J-1)(p_u+f_v)$ in the asserted range. The twin thresholds are independent of $l,m,E,h,n$. In the square on ordinary vertices, the hub and fixed copies they are independent of $h,n$.

This preparation is $I+B$ on the left with $B$ supported in column $s$ off its diagonal. The polynomial $B$ is common to both endpoints. For any proposed intermediate polynomial matrix $Z$ with row $e_s^*Z=\ell$,
$$
                    (I+B)Z=Z+B\mathcal F_i .                 \tag{6}
$$
In particular compare $Z$ with either endpoint prior to preparation. It suffices that each nonsupplier error entry have norm at most one and delay at least its $b_{uv}$. Indeed its coefficient at degree $a$ has absolute value at most $\beta^a$. Stop beyond all degrees of the errors. This works also for an entire finite path, by taking the last stop *after* the unprepared path is fixed. A left rectangle $Y$ with row $s$ zero becomes $Y-YB$ after conjugation by $I+B$, still a rectangle since the only new column is $s$ and $s$ is absent from the source rows. Right steps are unchanged. Lemma 7.1 therefore implements the prepared path with no norm estimate on $B$.

### 7.3. Acting on the old graph and on spare coordinates

We refer to the coordinates of $F_i$ and its abstract identity stabilization as the logical coordinates. Realize each spare slot $j$ using a different twin, with column $d_j=e_j-e_b$ and dual $g_j=e_j^*-e_{b'}^*$ for two distinct unused twin anchors $b,b'$. These satisfy $g_i d_j=\delta_{ij}$. Extend the action by identity on their common complementary kernel in the new coordinates. This is an integral direct summand, with the indicated duals. Both the columns and duals are fixed by $K,T$ and their inverses, by equality of the twin departure rows and the cancellation of the copies of $e_o$. Also $\mathcal F_i d_j=d_j$ and $g_j\mathcal F_i=g_j$.

Conjugate a logical left step by $K$ and a right one by $T^{-1}$ after this embedding. For a transported root $I+xuv$, $vu=0$. On the left $e_s^*u=0$ and on the right $\ell u=0$ because
$$
                 \ell T^{-1}=e_s^*+t^{d_0}e_r^* .
$$
For each of the column $u$ and the row $v$ at most one of the four marked ordinary positions is in its support. Indeed $K$ has no added ordinary rows or columns, $T^{-1}$ applied to an old basis vector adds only hub and copy directions, and the old rows of $T$ add only copy positions. Twin differences are fixed. Choose two missed marked positions $p,q$. For $d=e_p-e_q,\ g=e_p^*$ one has $gd=1,\ gu=vd=0$, and $\ell d=0$ because $s$ has equal exits to the two via the distributor, both of duration $d_0+E$. Then
$$
                 I+xuv=[I+t^a ug,\ I+(x/t^a)dv].             \tag{7}
$$
Both factors are rectangles, including the disjoint-support condition, and preserve the required row on the respective side. For a parameter with increasing delay and norm tending to zero, choose $a$ tending to infinity so slowly that $\beta^a\|x\|\to0$ and $\operatorname{ord}(x)-a\to\infty$. At fixed graph size every intermediate step is then small and late. Between distinct logical twin slots no such splitting is necessary since the anchors differ. We make every physical step have delay $>w$.

The following distinction will be used in applying (6). The estimate at fixed size allows constants depending on the entire finite graph. Before fixing $h$, only the entries explicitly bounded in §8.1 can use a uniform estimate. In particular the row of the distributor can have unbounded norm as $h$ grows.


## 8. Integral comparison on the chosen finite graphs

We work in the ring of integral series of finite $\beta$-norm and its real counterpart, with the norm in §5.1. In a fixed size, a sequence of integral errors tending to zero has increasing delay automatically. We record delays separately since they also matter for real paths and prescribed congruences. A series root is eventually implemented by truncating its label, never by an infinite code.

### 8.1. Finite comparison at two precisions

For the unprepared cleaned graphs set
$$
 C_L=\begin{pmatrix}1&(x_1-x_2)T_1^{-1}\\0&T_2T_1^{-1}\end{pmatrix},
 \qquad
 C_R=\begin{pmatrix}1&0\\T_2^{-1}y_2-T_1^{-1}y_1&I\end{pmatrix}.
$$
By the common first returns, $C_L F_1=F_2 C_R$. The determinants are one by equality of the deletion determinants. The normalized left null row $(1,x_2T_2^{-1})(\rho)$ of $F_2(\rho)$ is sent by $C_L(\rho)$ to the corresponding row of $F_1(\rho)$.

Work first with a finite model of $F_1$ with its **actual** $q_1$ and blocks $x,y,D_1\oplus Q$ in place of $x_1,y_1,T_1$. Its error has delay $n$ and norm $O_h(\tau^n)$.

On the ordinary block set $Z=D_2 D_1^{-1}$. By (5), $Z-I$ has norm $O(\tau^h)$ and delay $h$. Also $\det Z-1$ has norm $O_h(\tau^n)$ and delay $n$. Indeed expand $\det T_1=\det T_2$ by (5) at fixed $h$ and cancel the common invertible $\det Q$ and then $\det D_1$. Multiply one ordinary row of $Z$ by $(\det Z)^{-1}$ to give $Z_0$ of determinant one. This normalization costs $O_h(\tau^n)$ of delay $n$, and also $O(\tau^h)$ uniformly by the determinant estimate in the fixed ordinary size.

Take $C_L^0=\operatorname{diag}(1,Z_0,I)$ and let $C_R^0$ add $(D_2^{-1}-D_1^{-1})y_{\rm ord}$ in the ordinary part of the hub column of identity. By (5) both residual multipliers
$$
                     C_L(C_L^0)^{-1},\qquad C_R(C_R^0)^{-1}
$$
are identity up to errors of delay $n$ and norm $O_h(\tau^n)$. We require no exact intertwining identity for the model multipliers.

Both model multipliers have deviations of delay $h$ and norm $O(\tau^h)$ on fixed-size blocks. Gaussian elimination on the ordinary block gives a bounded number of small late roots. All pivots $z$ are close to one, and for a diagonal pair use the four factors $D(t^a,(z-1)/t^a)$ of §5.1 with $a$ growing slowly enough that $\beta^a\tau^h\to0$ and $h-a\to\infty$. Identity blocks can be left alone. All logical labels can be taken of delay at least $k$.

We bound the partial deviations from the first split endpoint using the finite model. On the left the ordinary roots remain ordinary under $K$, and their operand rows in the split model are bounded and supported only on ordinary vertices, $o$ and the fixed copies. This follows from (5), their one retained exit, and target duplication. Use these roots directly. On the right each ordinary addition, allowing its inverse as required, uses
$$
 u_i=T^{-1}e_i=e_i+t^E(e_r-e_o),\qquad
 v=e_o^*T=e_o^*+\sum_{\rm new\ copies}e_j^* .
$$
For the model the operand $\mathcal F_1 u_i=K(F_1\oplus I)e_i$ is uniformly bounded and supported on ordinary vertices and the hub. Also $\mathcal F_1 d$ for $d=e_p-e_q$ on two missed marked ordinary positions is supported on the ordinary vertices with value $D_1 d$ there, since the identical entrance terms cancel. In (7) take $g=e_p^*$. We have $v u_i=v d=g u_i=0$ and $gd=1$. The input columns are just $u_i,d$, and covectors are supported at the marked positions, hub and copies. Completed right additions fix all these input columns.

To see why no dependence on the number of cycles enters, let $S_0$ consist of the ordinary positions, the hub and the fixed copies. In the model every ordinary operand row for left operations vanishes outside $S_0$. These operations therefore change entries only in $S_0\times S_0$. For right operations the only columns used are the products with $u_i$ and $d$. Both vanish off $S_0$, and so do the two covectors. Subsequent changes to either product use only the accumulated deviation on this fixed square. The number of such operations before treating the residual multipliers is bounded in terms of its size. In detail, for the split model $A$ and a partial deviation $\Delta$ in this square, each next physical step of scalar norm $\delta$ gives an error bounded by $(1+C\delta)\|\Delta\|+C\delta$ with fixed $C$. This follows by expanding the rank-one increment on $A+\Delta$ using the operand estimates. Thus no bound is needed on the distributor row outside the square. Choose their splitting exponents from the bounds in $h$ alone. Consequently every partial deviation on the model tends uniformly to zero with increasing delay on this fixed set. Off this square the model deviation is identically zero. We can choose $h$ so these errors have norm below $1/8$ and delay beyond the relevant thresholds of §7, and all physical steps have delay $>w$. This choice precedes the final choice of $n$.

At this fixed $h$ all graph sizes and thresholds are fixed. The model prefix multipliers are uniformly bounded in $n$ by the preceding construction. Replacing the model input by the actual graph changes its partial deviations by $O_h(\tau^n)$ of delay at least $n$, by finite multiplication. Now factor the two residual multipliers on the target side of the respective products. Gaussian pivots and (7) again give a bounded number of steps with partial errors tending to zero and delays increasing, since the rank is now fixed and the input presentation norms are bounded at fixed $h$. The resulting endpoint is exactly the second split graph. Choose a finite $n$ large enough that every partial error from the first endpoint is below $1/4$ and beyond the appropriate thresholds. All logical comparison labels still have delay at least $k$. The finite graphs and $U'$ are now fixed.

### 8.2. Matching the two elementary words before approximation

Let $W_L,W_R$ be the comparison words of §8.1, with products $C_L,C_R$ and all labels of delay at least $k$. We use the convention that a pair of accumulated multipliers $A,B$ gives the presentation $AF_1B^{-1}$. A step multiplies either accumulated multiplier on the left. The two words act on the old graph and are extended by identity.

Take any determinant-one polynomial lift $L_0 F_1=F_2 R_0$ of $U'$ on the block omitting the two fresh identity positions $x,y$. Here is its construction.

A common list of $g$ generators suffices over $\mathbb Z[t]$, using the original columns, with zeros allowed. Identify the quotients by the given map. On each list of basis images first replace $g$ added zero entries by the common generators using the old images. Then subtract combinations of the new entries to kill the old images. These are invertible list operations on both sides. The resulting identification of free modules induces the prescribed map. Explicitly, with quotient rows $p_i$ in the identified module, these list operations give invertible matrices $H_i$ such that $p_1 H_1=p_2 H_2$. Thus the left lift is $H_2H_1^{-1}$. The two square presentation maps are injective since their determinants have constant term one, and their images are the kernels of the quotient maps. The identification thus induces an invertible map of the relation modules too. The determinant signs are the same by equality of presentation determinants. Correct both by a common sign on a spare identity.

Both matrices are elementary by Lemma 3.2. There is no low-order condition on either lift. Now include the two identity positions.

**Lemma 8.2.** For any $H\ge k$ there is an exact elementary polynomial lift $L,R$ of the same isomorphism, fixing $y$, and an integral series word $Z$ of matrix identity on $x,y$ as in Lemma 5.1, such that for every $N\ge H$
$$
 \begin{split}
 LF_1&=F_2R,\\
 L W_L[N]^{-1}&\in N_H,\qquad R\big(Z[N]W_R[N]\big)^{-1}\in N_H.
 \end{split}                                                     \tag{8}
$$
In particular $L\equiv C_L$ and $R\equiv C_R\bmod t^H$. The word $Z$ will be performed on the right, with inverse action, immediately after the comparison.

*Proof.* Write $F=F_2$ on the initial block. Take a polynomial elementary word for $W_L[H]L_0^{-1}$. For each of its roots $I+pv$ write $p$ as a column supported in one coordinate and $v$ as a row supported in another. Let $l(a),u(v)$ be lower-column and upper-row shears through $x$, ordering $x$ first. Choose a polynomial column $a$ with $Fa\equiv p\bmod t^H$ using $F(0)=I$. Use the pair
$$
                  J_i=[l(Fa),u(v)],\qquad K_i=[l(a),u(vF)] .
$$
Each corresponding pair of letters intertwines $1\oplus F$ with itself, and the left letters act trivially on the quotient. In $G_H$ the first shear $l(Fa)$ can be replaced by $l(p)$, one label at a time. Since $vp=0$ we have the exact polynomial identity
$$
                    [l(p),u(v)]=1\oplus(I+pv).
$$
Hence for the products $J,K$ in the given order, $L=JL_0$ agrees with $W_L[H]$ **in $G_H$**. Put $R=KR_0$. This gives the first two assertions of (8) and the left congruence. Since $C_L F_1=F_2 C_R$ and $F_2$ is invertible modulo $t^H$, it gives the right congruence too.

At this point both $L$ and $R$ equal identity modulo $t^k$, since the comparison labels have that delay and $H\ge k$. Their induced isomorphism is still $U'$. Apply Lemma 4.1 **now** to this pair and the cleaned endpoints, using $k\ge2m+2$ and the zero costs through $m$ from §6.3. It gives $[L]_m=[R]_m$. Moreover the left word identity in $G_H$ gives $[L]_m=0$ since all letters of $W_L[H]$ have delay at least $k$. We have thereby avoided comparing the two normalizing words at low order.

Now $R W_R[H]^{-1}$ is congruent to identity modulo $t^H$. Its class $z\in C_H$ reduces to zero at $m$, since $[L]_m$ is trivial by the left word identity and both comparison words have only late letters. Choose $Z$ by Lemma 5.1 on $x,y$ in the full rank. For $N\ge H$ we have
$$
 R\big(Z[N]W_R[N]\big)^{-1}=R W_R[N]^{-1}Z[N]^{-1}\in N_H .
$$
All labels retain their classes when the cutoff is raised. This proves (8). $\square$

### 8.3. Real paths preserving the target presentation

Put $G_1=LC_L^{-1}$ and $J_1=RC_R^{-1}$ on the coordinates other than $y$, which both matrices fix. These satisfy $G_1F_2=F_2J_1$. With $\rho=1/\lambda$, the only determinant zero on the closed disk $|t|\le1/\beta$ is simple at $\rho$. For the normalized left null row $w_2$ of $F_2(\rho)$ one has $w_2G_1(\rho)=u w_2$ with $u>0$ by orientation. Indeed evaluation of the left lift of $U'$ gives a positive multiple of the source row and the series comparison preserves the normalization.

Use $G_z(t)=G_1(zt)$ for $0\le z\le1$, $a_z=1-z+zu$ and $v_z=a_z w_2G_z(\rho)^{-1}$. These are continuous, including for the inverse matrices since determinant is one. Choose a real column $e$ with $w_2e=1$ and put
$$
 f_z=e+G_z(\rho)e\,a_z^{-1}(1-v_z e).
$$
Then $v_z f_z=1$. With $U,V$ now denoting upper-column and lower-row shears through the last path slot, $b(t)=(t/\rho)^H$ and $F=F_2\oplus1$, set
$$
 \mathcal L_z=U(be)V(b(v_z-w_2))U(-bf_z)\operatorname{diag}(G_z,1),
 \qquad \mathcal R_z=F^{-1}\mathcal L_z F .
$$
At $\rho$ the first three factors take $(w_2,0)$ through $(w_2,1),(v_z,1),(v_z,0)$, so $(w_2,0)\mathcal L_z(\rho)=a_z(w_2,0)$. At both parameter endpoints the three factors cancel identically. Thus the endpoints are identity and the desired pair $(G_1,J_1)$, extended by one slot. Both increments from identity have delay at least $H$.

In the real series norm $\mathcal R_z$ is continuous. The adjugate numerator vanishes at $\rho$, since every row of the adjugate there is proportional to the null row. Division of a series vanishing there by $t-\rho$ is bounded, by summing $(t^j-\rho^j)/(t-\rho)$ with norm at most $\beta^{1-j}/(1-\beta\rho)$. The rest of the denominator has inverse of finite norm by the strict spectral gap. This proves the assertion without continuing a path through singular matrices. Both determinants are one. For $\mathcal R_z$ this follows in the formal series ring by the defining relation.

## 9. From the comparison to a time-one conjugacy

The integer $q$ below is chosen large **after** the graph of §8.1 is fixed. Set $H=4q\ge k$. Take (8) and the real paths of §8.3, whose initial values are $I,I$. We use the notation $F=F_2$ with all identity coordinates included.

### 9.1. The first polynomial segment

Perform the comparison words of §8.1, then multiply the accumulated right multiplier by $Z$ on the left. At the series level this last word gives a loop at $F$. Its intermediate deviations have only the two auxiliary rows and columns, since $F$ acts there by identity. In the split graph an increment $(a_{ij})$ on the two slots becomes $\sum a_{ij}d_i g_j$, supported entirely among twins. Each individual root is already a rectangle. Its delay is at least $l$. The partial deviations have norm at most $4C_\beta\beta^{-l}$ by Lemma 5.1 and the two-coordinate embedding. We required this to be below $1/8$ and $l$ beyond the twin thresholds when choosing $l$.

Cut the three series words label by label at $N\ge H$, using the same exponents in (7) as before. Set
$$
     A=W_L[N],\qquad B=Z[N]W_R[N],\qquad X_*=AF_1B^{-1}.
$$
Every physical prefix converges in norm to its series counterpart as $N$ increases, with the difference of increasing delay. This follows by finite multiplication, with fixed divisions by monomials in (7). Thus the first segment can be taken to obey (6) with deviations below $1/2$ and beyond all relevant thresholds, comparing to the first split endpoint for the comparison and the second for the added loop. For the endpoint, (8) gives
$$
                  M=LA^{-1}\in N_H,\qquad P=RB^{-1}\in N_H.
                                                               \tag{9}
$$
Neither $A$ nor $B$ has to induce the prescribed isomorphism by itself.

### 9.2. The second polynomial segment

A potential problem is amplification of the error $X_*-F$ by the large matrices between the ends of the real paths. Remove that error on the real path *before* following the stabilizer. Put
$$
                    D=C_L A^{-1},\qquad E=C_R B^{-1}.
$$
These are determinant-one integral series matrices, equal to identity modulo $t^N$, tending in norm to identity. Choose $N$ large enough also for both norm errors to be at most $\beta^{-H}$. We have the exact series equality $D X_* E^{-1}=F$.

Join $(I,I)$ to $(M,P)$ by the two successive paths of pairs
$$
    \big(D(\sigma t),E(\sigma t)\big),\quad 0\le\sigma\le1,
    \qquad
    \big(\mathcal L_z D,\mathcal R_z E\big),\quad 0\le z\le1 .
$$
Their entries differ from the identity by delay $H$ or more, and the final values follow from $\mathcal L_1=LC_L^{-1}$ and $\mathcal R_1=RC_R^{-1}$. On the first path the presentation stays within $O_F(\beta^{-H})$ of $F$, by contractivity of substitution, inversion near identity and $X_*=D^{-1}FE$. On the second path the presentation is **identically** $F$. On both paths its difference from $F$ has delay at least $H$.

Apply Theorem 5.2 simultaneously to the two paths, using (9). At each step the accumulated pair is of the form $((I+U)A_s,(I+V)B_s)$ for a common time and the corresponding real pair $(A_s,B_s)$. Both errors have norm $O_{r,\beta}(\beta^{-q})$ and delay at least $q$. Therefore the actual intermediate presentation
$$
                (I+U)\big(A_s X_* B_s^{-1}\big)(I+V)^{-1}
$$
differs from $F$ by delay $q$ and norm $O_{F,r,\beta}(\beta^{-q})$. This estimate is independent of the norms of the real multipliers and the length of the walk.

Transport to the split graph by §7.3. All matrices used for this change are fixed before $q$ is chosen. For each monomial use $a=\lfloor q/2\rfloor$ in (7) if a splitting is needed. The two labels then have delay at least $\lfloor q/2\rfloor$ and norm at most $\beta^{-\lfloor q/2\rfloor}$. At any intermediate step inside a commutator we start from a presentation uniformly close to the split endpoint and perform at most four such small multiplications with fixed directions. Hence the deviation is $O(\beta^{-\lfloor q/2\rfloor})$ with delay at least $\lfloor q/2\rfloor$, with constants depending only on the already fixed graph, coordinate changes and $\beta$. We choose $q$ large enough for these norm errors to be below $1/2$, the delays beyond all supply thresholds, and every physical step longer than $w$. The estimates show that this choice can precede (8), the real path, $N$ and the meshes of Theorem 5.2. The polynomial endpoint is exactly
$$
                      M X_* P^{-1}=L F_1 R^{-1}=F_2 .          \tag{10}
$$

### 9.3. Positivity and the map realized

All intermediate physical matrices are now polynomial with constant identity and the fixed supplier row. At each one we have the deviation requirements of (6) relative to one of the two split endpoints. Choose a common finite stopping degree beyond every polynomial deviation, and perform the path after the supply expansion. Lemma 7.1 realizes each rectangle by a conjugacy. Undo the preparation at the second endpoint. This is a finite composition of time-one conjugacies.

For the dimension action, identify the logical stabilized presentations with the prepared ones by the left change $(I+B_{\rm prep})K$ after the direct summand identification of §7.3, where $B_{\rm prep}$ denotes the supplier expansion in (6). The physical left steps are precisely the conjugates by this change, factored into rectangles with the same product. Right steps have identity column action, as do the right coordinate changes. Thus after undoing the preparations the accumulated left action is $MA=L$ exactly. The factors added in Lemma 8.2 act trivially on the quotient, so the induced isomorphism is the prescribed $U'$ of §6.3.

Every comparison rectangle has delay $>w$, even after (6). The hub split and the supply expansions leave all the principal loops through $w$ unchanged, because the grouped edges are away from those pure loop paths or are their nonloop exits. Use the same short labels throughout. Undo the separate codes of §6. This gives the prescribed periodic map and the original ordered isomorphism, proving Theorems 1 and 3.

**Order of choices.** Choose the cutoff, distinguished edges, match length, growth rates, reserved loops and number of auxiliary coordinates first. They determine the twin thresholds. Choose $l$ using just those thresholds and Lemma 5.1, then $m=2l$, $k\ge2m+2$ and the ordinary entrance length $E$. Use only the fixed ordinary square with the hub and fixed copies to choose $h$. Then choose the finite graph precisions $n,P$ of §6.2, uniformly over the cut choices. For this fixed graph choose $q$, then $H=4q$, the lift, the series identity word and the real stabilizer path. Choose $N$ for the preliminary polynomial segment, then the approximation in Theorem 5.2, and only finally the stopping degree for the supply expansion. The finite decision test uses no quantitative upper bound from this existence argument.

## 10. Small signed paths preserving all periods simultaneously

Use the column convention. On a column arrow $f$ with partner $g$ we use the cost of the reversed elementary edge as in §2. Traversing this arrow backwards uses $f^{-1}$ on the limit, represented by $g$ with one inverse-time offset. All intermediate matrices here may have negative entries.

Here is the arithmetic statement we need. For two integral matrices of orders at most $d$, every time isomorphism of their direct limits has a replacement with all of the following properties.

* The replacement induces the same maps on the top spaces defined in §10.2. In particular it has the same orientation when the endpoints are primitive.
* The quotient of the two isomorphisms on the target is unipotent. The signed costs agree at every length.
* It can be represented by an integral elementary path of orders at most $d$ whose vertex and factor entries have a uniform polynomial bit bound depending only on the two input sizes and heights.

For the zero eventual space one just removes kernels on both sides, allowing an empty square matrix. In the application the eventual space is nonzero. We use a metric argument on the semisimple spaces alone. The extension from them to general time is important because the corresponding exact statement for all isomorphisms is false.

### 10.1. A graph bound for semisimple time

In this subsection only, use right modules and rows. Transposing all the matrices gives the column version, with the same height bounds. We will need only a product of fields as the rational algebra, with the operator a root of a square-free polynomial.

Let R be an order in a finite dimensional semisimple rational algebra S. Fix a central z in R invertible in S. Let D and E be unital right R-lattices, free of finite rank over the integers, with bases given. Write D[z⁻¹] for the increasing union of D z⁻ʲ in the rational span. A localized isomorphism extends uniquely by rational linearity. Use the same list of operators on both modules, consisting of a basis of R and also 1 and z.

**Claim.** One can decide whether D[z⁻¹] and E[z⁻¹] are isomorphic as right R[z⁻¹]-modules, produce one such isomorphism when possible, and compute a finite generating set of the automorphism group of D[z⁻¹]. Every isomorphism comes from a walk in the following graph.

Different ranks preclude an isomorphism. Use the source alone for the automorphism computation in this case. Rank zero is immediate. Otherwise let n be the common positive rank. Choose an integer K ≥ 2 bounding Euclidean operator norms of every listed matrix in the two given bases, for instance 2 plus n times the maximum absolute entry. Set

    Q = 4nK + 1,      δ = 1/(2 Q^n),       N = (nK)^n,
    R₀ = (n+1)^n K,   B = (n+1)R₀,         μ = δ²/(NB),
    H = ceil(2 K B^n (n/μ)^n).

Use all tuples of integral n by n matrices of entry magnitudes ≤ H as vertices. For two tuples A and A' use all integral pairs F,G with the same bound, satisfying Aᵢ F = F A'ᵢ and A'ᵢ G = G Aᵢ for every listed operator, and one of

* FG = GF = I,
* FG = A_z, GF = A'_z.

Require invertible rational z-matrices at the two ends of each edge. Use both the arrow labelled F and its **formal inverse** labelled by G in the first case and (A'_z)⁻¹ G in the second. Starting at a genuine tuple, the operator laws transfer by conjugation. Each reachable edge thus identifies the localized lattices. The two matrices in a pair of the second kind are generally not inverses before division by z.

#### Normalizing a metric

On the real span of a lattice L as above suppose a Euclidean norm g makes each listed operator have norm at most K. Let W(t) be the submodule over the real algebra S ⊗ ℝ generated by lattice vectors of length ≤ t. Write

    0 = W₀ ⊊ W₁ ⊊ … ⊊ Wₛ = V

for the distinct spaces, with positive jump radii r₁ < … < rₛ. They are spanned by lattice vectors multiplied by single listed operators, since the list spans the algebra and contains the identity. Thus Wᵢ has an adapted real basis of lattice vectors of length ≤ K rᵢ, extending those chosen at previous jumps.

For each W that can occur, choose a fixed module-linear projection onto W. This requires only semisimplicity. Each W is spanned by lattice vectors and is the real extension of a rational submodule, which has a rational complement. For instance one can solve the linear equations for a retraction and set the free variables to zero, always using the same basis selection for the same W. No orthogonality or commutation between different projections is required. Write Pᵢ for the projection onto Wᵢ.

For a fixed cutoff b ≥ 0 let λᵢ = max(b,rᵢ). Put

    T = ∑ᵢ (1/λᵢ − 1/λᵢ₊₁) Pᵢ,      1/λₛ₊₁ = 0,
    h(v) = g(Tv).

On Wᵢ/Wᵢ₋₁ this acts by 1/λᵢ. Indeed terms with smaller index land in the preceding space, and each later projection fixes the vector. Thus T is invertible. Because T commutes with the operators, h retains their bound K. If W(b) = V and b > 0 then T = I/b.

For L fixed, h varies continuously with the positive definite form defining g. Locally it suffices to sort finitely many vectors. A fixed lattice basis gives a uniform spanning radius in a neighborhood, where all norms are uniformly equivalent. At a tie each intervening projection whose subspace depends on the ordering has coefficient tending to zero. There are finitely many such subspaces locally, and the final subspace of a tied block is independent of the order. The same argument applies to the cutoff. We need no effective bound on any Pᵢ.

**Lower estimate.** For v ∈ L ∩ (Wᵢ ∖ Wᵢ₋₁) its g-distance to Wᵢ₋₁ is at least δ rᵢ. Express its orthogonal projection in an adapted basis of Wᵢ₋₁ of dimension m, with each basis vector of length ≤ K rᵢ. Multiply these coordinates by 0,…,Q^m and place the fractional parts in Q^m cells of side 1/Q. Two occupy the same cell. Subtracting them gives a multiple d v, with 1 ≤ d ≤ Q^m, and an integral combination u of the basis such that if the asserted estimate failed,

    g(d v − u) < Q^m δ rᵢ + m K rᵢ / Q < rᵢ.

This is a lattice vector outside Wᵢ₋₁, a contradiction. This includes m = 0. Passing to the quotient shows h(v) ≥ δ rᵢ/λᵢ. Hence the h-minimum is at least δ for b = 0, and at least δ min(1,min_g(L)/b) for b > 0.

**Upper estimate.** There exist n independent lattice vectors of h-length at most R₀. At jump i choose a basis modulo Wᵢ₋₁ from vectors of g-length at most K rᵢ in Wᵢ. After T their perpendicular components to Wᵢ₋₁ have length at most K. Reduce the remaining components by rounding their coordinates in the T-images of the already chosen lattice vectors forming a basis of the *real space* Wᵢ₋₁. Subtract the corresponding integral combinations before applying T. This costs at most n/2 times the previous bound, and preserves independence modulo Wᵢ₋₁. The recursion C₀ = 0, Cᵢ ≤ K + n Cᵢ₋₁/2 gives the displayed R₀. This reduction is needed because a bound on the quotient alone need not bound a chosen lift.

#### Changing bases and changing lattices

A lattice with n independent vectors of length ≤ R₀ has an integral basis of length ≤ B. Intersect the lattice with the successive spans of these vectors. Each next quotient is free of rank one. The perpendicular component of a lift of its generator has length ≤ R₀ since an integral multiple gives the projection of the next vector. Reduce the component along the preceding span by rounding coordinates in the original independent vectors, at cost ≤ nR₀/2. These adjusted generators form an integral basis by induction.

In a lattice of minimum at least μ with basis lengths ≤ B, the coordinates of a vector of length U are bounded by U B^(n−1) (n/μ)^n. Here is the direct argument used in OrderGraph.AtlasHeight.coordinate. Isolate a nonzero coordinate aᵢ in v = ∑ aⱼ wⱼ. Put C = B/μ and Q' = n C, both integers for our constants. Apply the same box argument to the n−1 ratios aⱼ/aᵢ, j ≠ i. For 1 ≤ d ≤ (Q')^(n−1), the vector dv/aᵢ differs by at most (n−1)B/Q' from a lattice vector with i-coordinate d. Thus μ ≤ dU/|aᵢ| + (n−1)μ/n. This gives the asserted bound. For n = 1 take d = 1.

Call L ⊂ L' neighbors if L'z ⊂ L. Use any ambient metric with the K bound and normalize it on the smaller lattice L at cutoff zero. The bigger lattice has minimum at least δ/N since its index over L is at most |det z| ≤ N and multiplying by this **actual index** takes L' into L. The independent short vectors of L work for L' as well. Choose bases of length ≤ B for both. The displayed coordinate bound applies to each operator, the inclusion, and the return map by z. Their entries are at most H. This gives an edge of the second kind.

At a fixed lattice we may have to join two different choices of metric and basis. At both ends the minimum is ≥ δ/N, all the listed operators have norm ≤ K and the prescribed bases have length ≤ B. This includes the original endpoint bases with their own Euclidean metrics. Interpolate the squared norms linearly. This preserves the lower bound and operator bounds. Normalize each interpolated metric afresh at cutoff B. At the ends this divides the norms by B. Along the resulting continuous path the minimum is ≥ μ and bases of length ≤ B exist. By compactness, take a finite subdivision such that adjacent norms are within a factor two of each other on every vector. Choose short bases at subdivision points and retain the prescribed bases at the ends. The coordinate bound gives entries ≤ H for both basis changes at each step and for all operator matrices. This gives edges of the first kind. No mesh has to be computed. The constants are reset at every change of lattice.

Given an actual localized isomorphism f, pull the target lattice and its metric back by f to the rational source space, calling the pulled lattice E'. We have D z^j ⊂ E' and E' z^j ⊂ D for some common j by finite generation. Join D and E' via D + E' using the lattices D + E' z^i and E' + D z^i for i from j down to 0. Consecutive lattices are neighbors. Use the fixed source metric before normalizing on each smaller lattice and the preceding interpolation between consecutive choices. The resulting walk represents f itself, since the maps between ambient spaces are identifications, and the final coordinates are read in the pulled target basis. This proves completeness.

A path to the target supplies one isomorphism. Choose paths pᵤ from the source to each reachable vertex u, with empty source path. The loops pᵤ e pᵥ⁻¹ for all arrows e from u to v generate all based loops by cancellation. Their labels therefore generate the entire localized automorphism group. A simple choice of paths gives loop lengths at most twice the vertex count minus one.

### 10.2. The top spaces and their lattices

Pass from each integer lattice to the image of the $d$-th power of time, always using the saturated *rational space* of that image but keeping the actual image as the lattice. This takes at most $d$ inclusion edges in reverse, with time in the opposite direction. At each step choose an integral basis of the image. These paths identify the direct limits. We recover the originally specified isomorphism by transporting it into these coordinates before making any replacement.

Write $L_i$ for the resulting lattice, $V_i$ for its rational span, $T_i$ for its nonsingular time, and
$$
 M_i=\bigcup_{j\ge0}T_i^{-j} L_i.
$$
Any time isomorphism $f:M_1\to M_2$ extends by rational linearity. Thus the rational times are similar. The following definitions apply separately on each side.

Let $F$ be the square-free part of the characteristic polynomial of $T$, and $N=F(T)$. Then $N^d=0$. Define
$$
 W_s=\ker N^s/(\ker N^{s-1}+N\ker N^{s+1}),\qquad
 D_s=\operatorname{image}(L\cap\ker N^s\longrightarrow W_s),
 \quad 1\le s\le d .
$$
The denominator of the quotient is taken over the rationals. The induced time $S_s$ on $W_s$ is annihilated by $F$ and preserves $D_s$. Intersecting with these kernels and projecting commutes with the increasing union under inverse time. Thus the top maps $u_s$ of $f$ are isomorphisms of the localized lattices $D_s[S_s^{-1}]$, without any index correction or change of scale.

Here and below top maps respect composition, as follows directly by functoriality of kernels and images. A product of $d^2$ endomorphisms commuting with $T$ and zero on all the tops is zero. Indeed filter $V/NV$ by the images of $\ker N^s$. The consecutive quotients are exactly $W_s$, since
$$
 \ker N^s\cap NV=N\ker N^{s+1}.
$$
Each map lowers this filtration by one. A product of $d$ maps therefore has image in $NV$, and the maps commute with $N$. Iterating proves the assertion. This argument also applies to a single map raised to a power.

Choose rational coordinates in which the time and the reference lattice are
$$
 T^\circ=\bigoplus_s (S_s^{\oplus s}+J_s),
 \qquad C^0=\bigoplus_s D_s^{\oplus s}.
$$
Here $J_s$ sends each copy identically to the next and annihilates the last. The coordinate identification is required to induce the identity on the stated top spaces, with the first copy representing the top of its chain.

To see existence, on a Jordan block at a root $\alpha$, $F(T)$ is the nilpotent shift times an invertible polynomial in it, because $F'(\alpha)\ne0$. Thus $W_s$ has one coordinate for each length-$s$ block and no other contributions. This also identifies the tops of the displayed model with the stated first copies. Over a splitting field choose the Jordan bases with the required top coordinates, by making the same change on all copies of each chain length at each eigenvalue. The intertwining equations and the prescribed top equations are rational linear equations on the change of coordinates. Their affine solution space has a rational parametrization by elimination. Its determinant polynomial of degree at most $d$ is nonzero by the splitting-field construction. It cannot vanish on the entire parameter grid $\{0,\ldots,d\}$ in every variable, by successive univariate interpolation. Thus one may choose small rational coordinates. The argument does not assert an integral Jordan decomposition.

Use these coordinates henceforth, writing $T$ for $T^\circ$. The inverse-time union $C$ of $C^0$ is the direct sum of the $s$ copies of the separate localizations. The finite geometric expansion of the inverse gives one inclusion. For the other, in a power of $S_s^{\oplus s}+J_s$, each surviving term contains at least the exponent minus $s-1$ factors of $S_s^{\oplus s}$. This clears any fixed inverse powers. Clear denominators of the basis changes and their inverses by one positive integer $c\ge2$ on both sides. We have
$$
 c C_i^0\subset L_i\subset c^{-1} C_i^0,\qquad
 c C_i\subset M_i\subset c^{-1} C_i .
 \tag{11}
$$
In the sequel actual lattices need not split into chains.

### 10.3. Transporting the actual group along the top maps

Apply §10.1 separately to each nonzero pair of $s$-tops, using the order generated by $S_s$ with basis the powers below the degree of its minimal polynomial. The common rational algebra is semisimple because that polynomial divides $F$. Include time itself in the list. This gives a walk representing the **specified** $u_s$. Move one length at a time. At each step apply the current change of coordinates identically to all copies of that length, fixing all other chains. Call the resulting overall rational isomorphism $u$. Its top maps are those of $f$ and it takes $C_1$ onto $C_2$. Our convention for a formal inverse is the rational inverse, including the time offset.

For a current product of these changes, transport the actual group $M_1$ by that product and denote the result by $M$. The inclusions $c C\subset M\subset c^{-1}C$ persist, since each step identifies the corresponding localized reference groups. Choose the ordinary representative
$$
 E=M\cap c^{-1} C^0.
$$
It contains $c C^0$, is stable under time, and has inverse-time union $M$. This last assertion follows by clearing each vector into $c^{-1}C^0$ with a power of time. We need only existence of the intermediate lattices, not the long products in their coordinates.

Consider a forward step $P$ of the walk extended to chains, from model time $T$ to $T'$. It satisfies
$$
 P C^0\subset C'^0,\qquad (T')^d C'^0\subset P C^0 .
$$
For a basis change this is immediate. Otherwise on the moving length the semisimple time on the target sends its lattice into the image under the forward factor, by the return equation in §10.1. Every term of the $d$-th power surviving on a chain has at least one such time factor. On stationary lengths the map is identity. Intersecting with the transported groups now gives
$$
 (T')^d E'\subset P E\subset E'.
$$
Join $E$ to $PE$ by a basis isomorphism with return time times its inverse. Then join $PE$ to $E'$ using $PE+(T')^jE'$ with $j$ decreasing from $d$ to zero. Neighbor inclusions have time as return. For a backwards step use the reversed chain. This is the reason an edge in the semisimple graph need not be a single edge after extension.

Every intermediate lattice on the target side of this step is inside $c^{-1}C'^0$ with index at most $c^{2d}|\det P|$, since it contains $c P C^0$. In particular the sizes depend only on a single bounded step. The path ends at an ordinary representative of $uM_1$. There is no assertion that $uM_1=M_2$.

### 10.4. One correction at the target

Set $h=fu^{-1}=I+X$ in the target coordinates. The endomorphism $X$ vanishes on all tops and commutes with time. Let $\mathcal R^0$ be the additive lattice of integral matrices in these coordinates which commute with time and are zero on all tops. Set $\mathcal R=\mathcal R^0[T^{-1}]$, with time acting by multiplication. This localization comprises precisely the rational top-zero centralizers taking $C_2$ into itself, by clearing the images of a finite basis. By (11), $h(cC_2)\subset c^{-1} C_2$, so $c^2 X\in\mathcal R$.

The image of $\mathcal R^0$ in $\mathcal R/c^4\mathcal R$ is finite, is mapped into itself by $T$, and $T$ acts injectively on the quotient because it is invertible there. It therefore maps that finite image onto itself. All inverse translates are already in the image. Consequently there is $X_0\in\mathcal R^0$ with
$$
 X_0-c^2 X\in c^4\mathcal R .
$$
In any integral basis of $\mathcal R^0$ take the coefficients of $X_0$ between zero and $c^4-1$. Put $h'=I+c^{-2}X_0$. The finite geometric sum gives its inverse. We have
$$
 (h'h^{-1}-I)M_2=(h'-h)uM_1\subset c^2\mathcal R(c^{-1}C_2)\subset c C_2\subset M_2 .
$$
The endomorphism on the left vanishes on the tops, so is nilpotent. Its finite inverse correction preserves $M_2$ too. This proves **equality** $h'uM_1=M_2$. The new map $f'=h'u$ and $f$ have the same top maps. Their quotient is unipotent and hence acts by $+1$ on a simple Perron line when there is one.

We explain how to make the last move as a small signed path. For any two ordinary time-stable lattices $D,D'$ with equal localized group put $U=D+D'$. Time acts nilpotently on the two finite quotients $U/D, U/D'$, by clearing a finite set of generators. The chains $D+T^jU$ and $D'+T^jU$ therefore join them to their sum, with each edge an inclusion with return time. In a finite group the nonzero successive images under a nilpotent operator strictly decrease, by factors of at least two. This also bounds the necessary exponents by the bit lengths of the indices. Use this rule at the start for $L_1$ and the initial $E$. At the end first map the last $E$ isomorphically to $h'E$ and use this rule for $h'E$ and $L_2$. All lattices of the last joining lie between $c^{2d-1} C_2^0$ and $c^{-3} C_2^0$. Indeed $(h'-I)^d=0$ by nilpotence in dimension at most $d$, so $(h')^{-1}$ has denominator dividing $c^{2(d-1)}$. This handles the possible change of ordinary representative under $h'$.

**Why no period costs change.** If $I+Y$ preserves a localized lattice in both directions, commutes with time and $Y^d=0$, take the ordinary lattice $\sum_{i=0}^{d-1}Y^iL$. It has the same localization and is stable under time and both directions of $I+Y$. In a basis adapted to the saturated kernel flag of $Y$, this automorphism and its return $(I+Y)^{-1}T$ are block triangular, the automorphism having identity diagonal blocks. Use one signed edge. At any finite cutoff take nonnegative lifts retaining the triangular zeros and these diagonal identities. All closed paths remain in a single diagonal block. There the regrouping with an identity factor has zero cost in the common bases. Ordering by blocks shows the whole cost is zero. Transport to and from this lattice cancels by §2. Applying this to $f'f^{-1}$ proves equality of all costs with **one** replacement, without any dependence on the chosen cutoff.

### 10.5. An explicit uniform entry bound

Here is a deliberately loose cap, to make the decision test independent of carrying out any of the constructions of §§10.1–10.4. For input orders at most $d\ge2$ and entry magnitudes at most $a\ge1$ put
$$
 w_0=20+d+1+\lfloor\log_2 a\rfloor,\qquad
 w_{i+1}=w_i^{64},\qquad H=2^{w_{100}} .
 \tag{12}
$$
This $H$ is a bound on the absolute entries of **both** the signed vertices and their rectangular factors. Its bit length is polynomial, with a large fixed exponent. It is unrelated to the precision $H$ of §§5–9.

We give details on height bookkeeping because a finite but nonuniform bound on the intermediate bases would leave a gap in the test. Say that a rational array is bounded at $w$ if its dimensions and its individual numerator and denominator bit lengths are at most $w$. Use coordinates in the given integral bases. In the following estimates $w\ge20$ and the original dimensions are at most $w$.

* A product of at most $w$ matrices bounded at $w$ has entries of bit length at most $w^6$. One can clear denominators of each matrix with at most $w^3+1$ bits, then count at most $w^w$ terms per entry. A minor after clearing denominators of one matrix has at most $w^6$ bits, including the denominator. The same estimates with exponent 10 cover inversion, rational solution spaces and rational bases of kernels and images, by taking a maximal nonsingular minor and setting free variables to zero or one in turn. They also cover the affine grid choice of §10.2. Integral powers through the dimension and characteristic polynomials satisfy these bounds by multiplication or minors. Monic integral factors have small coefficients as well, since the roots have modulus at most $w 2^w$ and the elementary symmetric sums have at most $2^w$ terms.
* For a lattice generated by the columns of a rational matrix, clear denominators and project onto a set of independent rows without losing rank. The resulting integer lattice in its rank has index bounded by a nonzero maximal minor. A triangular Hermite basis has entries at most the index, since the diagonal entries multiply to it and the off-diagonal entries can be reduced. Lifting back uses the rational inverse of the projection on the span, given by a submatrix of columns and an inverse minor. For the integral kernel of a rational matrix, project onto the free coordinates in a maximal-minor solution. The projected lattice lies in the standard integer lattice and contains its multiple by the absolute pivot determinant after clearing denominators. Its index is at most that determinant raised to the number of free coordinates. Apply the same triangular bound and lift by the solution matrix. Thus each of these lattice operations fits within one update $w\mapsto w^{64}$, even including the products on lifting. These arguments prove bounds on bases, without requiring that a particular elimination algorithm keep all its intermediate expressions small.
* An equation on a matrix can be written on its entries. For clarity, in counting updates below we first form the individual coefficient matrices, then allow an update to assemble up to $d^4$ scalar rows and columns, and then one for solving. All the indicated intersections use an integral kernel in the current basis. Images into a rational quotient are obtained by choosing complementary columns in a rational basis and projecting with the inverse matrix.

Here is an allocation of the updates. All operations at different lengths, vertices or exponents in a row of this table are done from the same previous bounds.

| Updates | Objects bounded by the end of the range |
|---|---|
| 1–10 | Powers of the input through $d$, bases for their images, coordinate matrices of inclusions and time by minors, the characteristic polynomial, its square-free part, $N$ and the powers of $N$. |
| 11–25 | Kernel bases, the denominator spaces of $W_s$, adapted rational coordinates, intersection with the ordinary lattice, projection to the quotient, bases of $D_s$, the matrices $S_s$ and their powers. |
| 26–40 | Chain models, the intertwining equations including prescribed top maps, their grid solution, the inverse, and a common $c$ from the product of the denominators on both sides. |
| 41–50 | The semisimple graph bound of §10.1 and the individual extended operators $P,T,T'$. |
| 51–65 | The linear equations for $\mathcal R^0$, their integral kernel basis, the bounded combination $X_0$ and $h'$ and its inverse. |
| 66–80 | The sandwich indices for each ordinary lattice used in §10.3 or §10.4, triangular bases in the reference coordinates, and their inverses. |
| 81–100 | Coordinate matrices of the individual arrows, their partners and time itself. |

To detail the sizes in this allocation, one may take the top equations on an adapted basis of $\ker N^s$ using the projection to $W_s$ on the target. There are at most $d^3$ of these scalar equations in addition to the intertwining equations. The top-zero equations use the first-copy projection in the model on the corresponding kernel, with the other lengths projected away. In §10.1, with all input arrays bounded at $w$, use $K=2+w2^w$. Then $Q\le 2^{4w}$, and $N,R_0,B,\delta^{-1}$ there are at most $2^{6w^2}$. The formula for the local graph height gives a bit bound $100 w^4$. Thus even the whole graph height formula fits one update. No projection chosen in the metric argument is included in the integer witnesses. For §10.3 the index in $c^{-1} C'^0$ is bounded by $c^{2d}|\det P|$. For §10.4 the last index in $c^{-3} C_2^0$ is at most $c^{(2d+2)d}$. In these coordinates the triangular basis estimate applies directly. Time and the factors in a pair of successive bases are products of a basis matrix, an ambient map and an inverse basis matrix. For the map onto $h'E$ or $PE$ the partner uses the inverse map and time. No update is iterated over the length of a walk. This proves (12).

**Limitation of the bound.** The top maps really are a weaker demand than the full action. For example take
$$
 T=2I+3\mathbf1\mathbf1^{\mathsf T}+Y,\qquad
 Y=(1,-1,0)^{\mathsf T}(1,1,-2)
$$
in order three, with $\mathbf1$ the all-ones column. This positive matrix has a simple eigenvalue 11 and a single length-two Jordan block at 2. Its rational centralizer is commutative, by cyclicity. We have $Y^2=0$ and $TY=2Y$, so $I+zY$ preserves the time localization in both directions for every $z\in\mathbb Z[1/2]$. It preserves orientation. Thus the ordered automorphism group contains a copy of the non-finitely-generated additive group $\mathbb Z[1/2]$ and is abelian. It cannot be the image of the based loops of any one finite signed graph, since the loop images of a finite graph are finitely generated. In contrast, the bound above realizes the exact top actions and all the characters simultaneously.

## 11. A single compatible lag and the decision procedure

### 11.1. An elementary period cutoff

For an input of order at most $d$, a primitive time matrix has all powers at exponents $\ge d^2$ strictly positive. To see this, choose a simple cycle of length $g\le d$ at the initial vertex. The graph augmented with a counter in $\mathbb Z/g$ incremented on each edge is strongly connected by primitivity. To the required endpoint in any residue there is a path of length at most $dg-1$. Pad at the initial vertex by the chosen cycle.

Except for the single fixed point system there is a vertex with at least two departures. Choose a simple cycle $C_0$ through it of length $g$ and an alternative departing edge $e$ absent from that cycle. For any $j>2d^2$, start with $e$ and close to its initial vertex in the residue $j\bmod g$ by the same counter graph. The resulting nonempty walk has length at most $dg$. Pad it to length $j$ with copies of $C_0$. All occurrences of $e$ are confined to an interval of length less than $j/2$. In a word of proper cyclic period the translates of any one occurrence by the period are equally spaced and cannot be so confined. The walk gives a point of least period $j$. For a primitive matrix with no branching, the graph is a cycle of period one, hence the $1$ by $1$ matrix with entry one. This case is decided directly.

### 11.2. Shortening a signed path with prescribed finite values

Let $b\ge1$ be any finite cutoff. In the signed graph of §10 keep the current matrix, all costs through $b$ and an orientation bit. At every reachable vertex the common Perron eigenvalue of the primitive endpoints is a simple positive eigenvalue by the identity of nonzero spectra along an edge. Choose either orientation of its real eigenline at each vertex, the positive one at each primitive endpoint. Every edge identifies these lines since the product of its two factors acts by that positive eigenvalue. The bit records the orientation of the composed action. The same sign tests order at the endpoints by the Perron description of the cone.

For $H$ as in (12), the number of complete states is at most
$$
 V=2(d+1)(2H+1)^{d^2} b! .
$$
A repetition of a complete state can be cut out, preserving the endpoint costs and orientation. Thus every attainable finite vector is attained by a path of length at most $V$. This shortening need not keep the top maps. It involves no estimate on the size of the original isomorphism.

Compose the signed factors along that path, swapping the factors on inverse steps and recording the corresponding inverse-time offsets. Equivalently, on the column limits a directed map $f$ has partner $g$ with $gf=T_{\rm source}$ and $fg=T_{\rm target}$. Its inverse is $T_{\rm source}^{-1}g$. Consequently the two integer products $P,Q$, in the order $P$ from the $B$ columns to the $A$ columns, satisfy
$$
 AP=PB,\qquad BQ=QA,\qquad PQ=A^\ell,\qquad QP=B^\ell,
 \qquad 0\le \ell\le V .
$$
The two delays add to $\ell$, one contributed per edge. Put $R=(dH)^V$. Every entry of either product has magnitude at most $R$, including the empty product. The maps with their two offsets are mutually inverse and ordered. In particular every column of $P$ and $Q$ becomes strictly positive after sufficiently many applications of the respective time matrix. Indeed a basis vector at a primitive endpoint is positive and nonzero in the limit, and the same is true of its image. Positivity in the direct limit gives a nonnegative representative at a later stage, which a positive power makes strictly positive.

### 11.3. Uniformly clearing signs

Here is a quantitative step independent of the Jordan argument. Set
$$
 p=2d^2,\quad C=(da)^p,\quad
 m=d+C+(d+H)V,\quad j=2+2m,\quad k=Cj,\quad t=pk .
$$
Every entry of $A^p,B^p$ lies in $[1,C]$. We claim $A^tP$ and $B^tQ$ are strictly positive.

For any column $x$ of $P$ put
$$
 z_i(r)=\frac{(A^{rp}x)_i}{(A^{rp}\mathbf1)_i}.
$$
Each new ratio is a convex combination of the old ones. Writing $v=A^{rp}\mathbf1$, every row of weights dominates the common weights $v_i/(C\sum v_i)$, whose total is $1/C$. Thus
$$
 \max z(r)-\min z(r)\le 2R(1-1/C)^r .
$$
If the column at $r=k$ contains a nonpositive entry, eventual strict positivity makes the maximum positive, so the absolute value of every ratio is at most the displayed range.

Let $D=\operatorname{tr} A^t=\operatorname{tr} B^t>0$. The trace equality holds along the signed elementary path at all positive powers. For $A^t=A^p A^{t-p}$ each column has maximum at most $C$ times its diagonal entry. Hence $\max A^t\mathbf1\le CD$. Choose a row of $B^t$ with diagonal entry at least $D/d$. From $B^t=B^{t-p}B^p$ all entries in that row are at least $D/(d C)$. Right multiplication by $B^\ell$ preserves this lower bound since every column has integer sum at least one. But
$$
 Q A^t P=B^{t+\ell}
$$
and for the purported bad column every entry on the left has magnitude at most $2dR^2 CD (1-1/C)^k$. This is a contradiction because
$$
 2(d C R)^2(1-1/C)^k<1 .
$$
Indeed $(1-1/C)^C\le1/2$ by the first two binomial terms, with $C=1$ immediate, and $d C R\le 2^m$ since each natural $x$ is at most $2^x$. The proof for $Q$ is identical with the endpoints exchanged.

Adding $t$ to each of the two delays keeps the ordered maps unchanged. The two positive matrices are therefore an ordinary shift equivalence realizing the given finite character vector at a total lag bounded by
$$
                    \boxed{\mathcal L(d,a,b)=V+2pk.} \tag{13}
$$
This is a bound on compatible **shift equivalence**. It is not a bound on the number of positive elementary moves. The bit length of $\mathcal L$ is polynomial in $d+b+\log(1+a)$ by the definitions, even though the auxiliary $R$ can have exponentially many bits. The formula for $\mathcal L$ does not evaluate $R$.

### 11.4. Termination and correctness

Handle the singleton first. In the absence of a periodic prescription use $b=2d^2$. For a prescription through $w$ take $b=\max(2d^2,w)$. The following are two implementations of the same criterion.

1. Enumerate signed integral matrices and pairs of factors with dimensions at most $d$ and absolute entries at most $H$ from (12), allowing both edge directions. Track the costs and orientation from §11.2. Accept when a positive orientation at $B$ and a vector admitting the finite periodic matching (1) are reachable. Terminate after the finite graph search. Necessity follows from §2 and the replacement in §10. Conversely a path gives an ordered dimension isomorphism with the indicated costs. Sections 3–9 give the time-one conjugacy.
2. Alternatively enumerate ordinary shift equivalences with both delays totaling at most (13). This is a finite test. If $P,Q$ are nonnegative and $PQ=A^\ell, QP=B^\ell$, neither can have a zero row by primitivity. For each $P_{ij}$ choose a positive entry $Q_{jk}$. Then $P_{ij}\le (A^\ell)_{ik}$, and likewise for $Q$. Compute the isomorphism's cost by §2 and use (1). Sections 10–11 prove that a suitable witness exists within the bound whenever it exists at all. For the unmarked question one can even use just total lag $\mathcal L$ and a fixed split, since changing the split by a time power composes with a shift, and increasing a reverse delay and multiplying its factor by the corresponding time power leaves the forward map alone. The fixed split assertion is not needed for prescribed periodic data.

The finite periodic test uses the orbit counts from traces and divisor inversion. A compatible time map forces equality of the rational nonzero time operators up to similarity, so all these counts agree. One can complete a partial periodic prescription by finite enumeration. For the unmarked question the equations (2) suffice. A prescribed ordered isomorphism can instead be tested directly by §2 with the same cutoff, without replacing that map by another. Taking equal endpoints gives a membership criterion for the dimension representation. Taking different endpoints requires the existence test just proved. These implications complete the proposed proofs of Theorems 2 and 4.

For explicit binary matrices the first implementation uses polynomial space. A node, a pair of factors, a complete cost vector and the binary bound on path length use polynomially many bits. For each edge, take the lifts modulo the number in §2 and stream one or two cyclic words at a time to compute phases and inversion parities. The lengths and the copy indices of each letter have polynomial bit size, and here the lengths themselves are polynomial. The orientation at an intermediate vertex can be chosen by the first nonzero coordinate of an eigenvector at the common positive eigenvalue. Signs are tests on minors at a real algebraic root, by elimination. Equivalently isolate the largest real root of the original characteristic polynomial, test zeros by gcd and use rational interval refinement on the remaining minors. Root isolation uses polynomial space, for instance by the discriminant bound on the square-free part of the product with the polynomial under test and scanning a fine dyadic grid. The square-free part has polynomial bit height by the same factor estimates as above, and all its distinct real roots are simple. Treat grid endpoints which are roots separately. Recursive midpoint reachability to a depth logarithmic in the number of states gives deterministic polynomial space. This space bound is for deciding existence, without outputting block rules.

One can obtain actual rules on a yes instance by enumerating pairs of finite local rules, checking admissibility and the two inverse identities on finite allowed words. Every path in a primitive presentation extends to a two-sided point. Thus these tests are exact, and existence from §9 ensures termination. For a prescribed map one may instead enumerate nonnegative elementary paths with bijections, checking the action on the rational eventual spaces and on the designated periodic orbits. This uses decomposition of a specified conjugacy. The lag estimate supplies no runtime bound for that extraction.

### 11.5. Scope and formal status

The argument uses the earlier polynomial comparison and tracking construction. The changes here are the single application of Lemma 4.1 after matching the left word, the elementary common supply thresholds, the all-period replacement preserving the multiplicity spaces, and the explicit uniform compatible lag. The semisimple metric lemma is carried over from the earlier arithmetic note. The short signed-path method and the polynomial-space target were also in earlier work. No claim of priority or of a matching complexity lower bound is made.

In the existing Lean project, the intended unmarked application of (13) is LagModulus.Limit with $d=\max(2,i,j)$, $a=\max(1,c)$ and $b=2d^2$ for the input box of orders $i,j$ and entry bound $c$. The argument in §§10–11 would establish its validity independently of positive realization. It does not need the general CornerDecision.Supply constructor. The intended application of §§3–9 is ConjugacyFront.FirstOnPrimitive. The existing Main.primitive_conditional takes both inputs. Neither universal input has yet been supplied to the kernel by this manuscript or by the numerical source accompanying it. The result here concerns primitive inputs. No reduction for general systems with wandering points is asserted.

## 12. Consequences and scope

**Unipotent actions.** Taking equal endpoints, §10.4 shows that an ordered unipotent dimension automorphism has zero cost at every period. By Theorem 1 it can be realized while fixing pointwise any prescribed finite union of periodic orbits. This is a separate existence assertion for each finite set. Fixing every periodic point at once would force the identity by density. In the example of §10.5 the conclusion concerns each $I+zY$ individually and asserts no group section.

**Nonwandering systems.** The same decision result extends to irreducible systems of any period and to nonwandering SFTs. For an irreducible graph of period $p$, its vertices split into cyclic classes permuted transitively by the shift. On a class the $p$-th power is the mixing edge shift given by $p$-step paths starting in that class. Period is invariant, for example by the gcd of periods. A conjugacy carries classes to classes, since the classes are exactly the transitive components for the $p$-th power. Conversely extend a return conjugacy $h$ on a class by sending $\sigma^j x$ to $\sigma^j h(x)$ for $0\le j<p$ and $x$ in that class. This is well-defined on disjoint clopen pieces, and commutation at the last piece is exactly the return equation. If there are no wandering points, after removing unused edges no edge can connect distinct strongly connected components, since its cylinder would be wandering. Conjugacy thus reduces to matching a finite list of irreducible components. This argument leaves open the case of transitions between components.

**Application to the Baker family.** Let $k\ge1$ and put
$$
 A_k=\begin{pmatrix}1&k+1\\ k&1\end{pmatrix},\qquad
 B_k=\begin{pmatrix}1&k(k+1)\\ 1&1\end{pmatrix},\qquad
 U_k=\begin{pmatrix}1&k+1\\1&k\end{pmatrix}.
$$
The identities $A_kU_k=U_kB_k$ and $\det U_k=-1$ give an integral time isomorphism on columns from $B_k$ to $A_k$. It has positive orientation since $U_k$ is positive, hence is ordered in both directions. Each graph has a fixed point at each vertex. For each $j\ge2$ use one edge in each direction and $j-2$ loops at one vertex. The unique occurrence of the chosen edge in the first direction forces least period $j$. Thus Theorem 3 would realize this particular dimension action for every $k$, including 11, and either bijection on fixed points. This conclusion depends on the full realization argument. The intertwiner by itself gives only the dimension isomorphism and ordinary shift equivalence. There is no assertion that its entries directly count a synchronizing presentation of the conjugacy.
