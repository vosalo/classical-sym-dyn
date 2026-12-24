# Elementary polynomial paths with unequal delays

Private research note, 23 December 2026. This is a mathematical proof. It has not been formalized in Lean.

The common-delay argument of §5.3 of *SFT-Mixing-Exact-Endpoints* uses one depth for all off-diagonal entries and twice that depth on every diagonal. The following result allows arbitrary directed lower bounds on the degrees of the elementary steps. Two changes are essential. One has to protect determinants of cuts in place of the individual diagonal entries. The ambiguity at the first possible closed walk is a group of cycle sums. Neither the order formula for the congruence groups in the earlier manuscript nor a symbolic realization theorem is used here.

## 1. Statement

Fix a rank $r\ge3$, $D=\mathbb Z[t]$, and $x_{ij}(a)=I+a e_i e_j^*$ for $i\ne j$. Write $E$ for the elementary group over $D$. Let $N_s$ be the normal closure in $E$ of the roots of degree at least $s$ (parameters in $t^sD$), $K_s=E\cap(I+t^s M_r(D))$, $C_s=K_s/N_s$ and $G_s=E/N_s$. Write $c_s$ for the class in $C_s$ of
$$
 [x_{12}(t^{s-1}),x_{21}(t)], \qquad [A,B]=ABA^{-1}B^{-1}.
$$

Prescribe positive integers $d_{ij}$ for $i\ne j$ satisfying the directed triangle inequalities, and put $d_{ii}=0$. Define

$$
 H_d=\langle x_{ij}(\pm t^n):n\ge d_{ij}\rangle,\qquad
 w_{ij}=d_{ij}+d_{ji},\qquad m=\min_{i\ne j} w_{ij}.
$$

For a nonempty proper subset $S$ of the index set write $\Delta_S(A)=\det A[S,S]$ and $w(S)=\min_{i\in S,j\notin S} w_{ij}$. A determinant-one matrix is **filtered** if $A(0)=I$ and
$$
 t^{d_{ij}}\mid A_{ij}\quad(i\ne j),\qquad
 t^{w(S)}\mid\Delta_S(A)-1\quad(\varnothing\ne S\subsetneq\{1,\ldots,r\}).
 \tag{1}
$$
This definition applies over series rings as well. The group and algebraic quotient assertions below concern polynomial matrices over the integers. Write $F_d$ for the filtered part of $E$. Use the undirected graph $\Gamma$ with edges exactly the pairs of weight $m$. Let
$$
 B_\Gamma=\left\langle \left(\sum_{ij\ {\rm along}\ C} d_{ji}\right)c_m :
       C \text{ an oriented cycle of }\Gamma\right\rangle \subset C_m .
$$
Reversal changes the sign, since $m c_m=0$. One may use the fundamental cycles of any spanning forest.

**Theorem A.** The subgroup $H_d$ is normal in $F_d$, with a canonical isomorphism
$$
                      F_d/H_d \simeq C_m/B_\Gamma.
$$
For $M\in F_d$, choose any allowed word $W$ agreeing with $M$ through degree $m$, inclusive. Such a word always exists. Its obstruction is the class of $MW^{-1}$ in $C_m/B_\Gamma$. The word must match the diagonal at degree $m$ as well.

When the minimum graph is a forest the cycle correction is zero. For constant $d_{ij}=q$ the graph is complete and the subgroup is $\langle q c_{2q}\rangle$, recovering the common-delay correction. For a nonuniform symmetric table with minimum $q$, the correction is zero if the minimum graph is bipartite, and is $\langle q c_{2q}\rangle$ otherwise. These are identifications of subgroups. No assumption about the exact order of $c_m$ is necessary.

**Theorem B.** Fix $\beta>1$, put $s=\beta^{-1}$, and use the real series algebra with norm $\|x\|=\sum |x_n|s^n$. There are constants $q_0,C$ depending only on $r,\beta$. Suppose $\min d_{ij}\ge q_0$ and $A(u)$ is a continuous path of filtered matrices starting at $I$ and ending at $M\in E$. There is an exact walk by left multiplications by the prescribed signed monomial roots, from $I$ to $M$, tracking this path if and only if the obstruction of Theorem A vanishes. More precisely, the walk vertices $X$ have nondecreasing assigned times from zero to one, with any prescribed finite visits, and $P=XA(u)^{-1}$ satisfies
$$
 \|P_{ij}\|\le C s^{d_{ij}}\quad(i\ne j),\qquad
 \|\Delta_S(P)-1\|\le C s^{w(S)}\quad(\varnothing\ne S\subsetneq\{1,\ldots,r\}).
 \tag{2}
$$
In particular the constant does not depend on the spread of delays. The subdivision and truncation precision may depend on the entire input.

## 2. Cuts and a tree

For any directed closed walk crossing $S$, one of its crossings $i\to j$ costs $d_{ij}$ and the rest of the walk costs at least $d_{ji}$. Thus its length is at least $w(S)$. In the Cauchy–Binet expansion of $\Delta_S(AB)$ every term other than $\Delta_S(A)\Delta_S(B)$ contains a closed walk crossing the cut. For a different intermediate set $T$, follow the two bijections $S\to T\to S$ until returning to the starting index. This proves closure of (1) under products. For the inverse, complementary principal minors give the cut assertion. An off-diagonal cofactor of the inverse formula for entry $ij$ contains a directed path from $i$ to $j$ and possibly extra cycles. This proves the delay assertion. Each allowed root satisfies (1).

The very same expansions show that the product of a bounded number of matrices satisfying (2) satisfies (2) with another constant depending only on the initial constant, rank and number of factors. Inverses also obey such bounds. The singletons bound diagonal entries. For arbitrary fixed factors one may use their actual norms in ordinary norm convergence arguments, without asserting uniform estimates on long products.

Fix a minimum spanning tree of the complete graph with weights $w_{ij}$. Root it and write $S_v$ for each rooted subtree. For a nonroot vertex $v$ and its parent $p$, $w(S_v)=w_{vp}$ by the exchange property. The following are coordinates on formal matrices with constant term $I$ and determinant one:

* the off-diagonal entries,
* the values $\Delta_{S_v}-1$ for nonroot $v$.

At each positive degree the dependence on the new diagonal coefficients is by sums over the subtrees, including the full tree with prescribed determinant one. The inverse subtracts the sums of the child subtrees from the sum at each vertex. This proves existence and uniqueness coefficient by coefficient and preserves integrality in both directions.

The subtree tests imply all cut tests. Delete the tree edges of weight at least $h$. For each component $U$ its highest vertex $v$ has $S_v$ equal to $U$ together with disjoint maximal removed branches. Each such branch has crossing weight at least $h$. In the expansion of a principal determinant, terms mixing branches with their complements vanish modulo $t^h$. Thus $\Delta_U\equiv1\bmod t^h$ by taking the determinant on $S_v$ and removing those branches. For a cut of weight $h$ the set $S$ is a union of components, and $\Delta_S$ is the product of their determinants modulo $t^h$. To justify the last assertion, every edge between different components has weight at least $h$ by minimality of the tree. The closed-walk argument now applies.

The same reasoning gives (2) from the coordinate estimates for off-diagonal entries and subtree determinants, provided the entries are uniformly bounded. Every discarded product is $O(s^h)$. One can subtract the branch product from one and use boundedness of the remaining determinant to obtain $\Delta_U-1=O(s^h)$ without dividing by any small number. Only boundedly many terms occur for fixed rank.

## 3. Congruence facts used below

Here are details of the elementary facts needed from the common-delay argument. In exponents below $D_{\max}$ denotes the largest prescribed delay. They also specify the orientation of the symbol.

For invertible $g$ set $u=ge_i$, $v=e_j^*g^{-1}$ and $w=e_i^*g^{-1}$. Then $vu=0$, $wu=1$ and
$$
 v=\sum_{p<q}(v_pw_q-v_qw_p)(u_qe_p^*-u_pe_q^*).
$$
Indeed the $p$ coordinate is $v_p(wu)-w_p(vu)$. Each summand $z$ kills $u$, so $g x_{ij}(a)g^{-1}$ is the product of $I+auz$. Write $u=u_0+u_1$ with $u_0$ supported on $p,q$ and $u_1$ zero there. For $k$ outside $p,q$ and $a=bc$ one has
$$
 I+auz=(I+au_1z)[I+bu_0e_k^*,I+ce_kz].
 \tag{3}
$$
Within each factor before taking the commutator the supports are disjoint, giving commuting roots. Using $b=a,c=1$ gives a fixed word pattern polynomial in $a,g,g^{-1}$. Thus matrices congruent to identity modulo $t^n$ centralize all roots in $G_n$, by comparing that expansion with the one at $g=I$. In particular $C_n$ is central. Taking $b=t^{D_{\max}},c=a/t^{D_{\max}}$ for $a$ divisible by $t^{2D_{\max}}$ gives $N_{2D_{\max}}\subset H_d$ for $D_{\max}=\max d_{ij}$.

In $G_n$ root labels may be read modulo $t^n$. If $ab=0$ in this ring, the opposite commutator $c(a,b)=[x_{ij}(a),x_{ji}(b)]$ lies in $C_n$. It is independent of the ordered pair by determinant-one signed permutation conjugations, using the spare index to adjust the determinant. It is skew and additive in each argument whenever the separate products vanish. When $abc=0$ one has
$$
 c(a,bc)=c(ab,c)+c(ac,b).
$$
Conjugate $[x_{jk}(b),x_{ki}(c)]$ by $x_{ij}(a)$. The extra roots are $x_{ik}(ab)$ and $x_{kj}(-ca)$. They commute with each other and with $x_{ji}(bc)$, and the two cross commutators are central. Removing the old commutator gives the displayed formula. Induction therefore gives
$$
 c(t^p,t^q)=q c(t^{p+q-1},t) \quad (p+q\ge n,\ q\ge1)
$$
by taking the two factors $t^{q-1}$ and $t$. Taking $p=0,q=n$ gives $n c_n=0$.

For clarity, the one-layer fact used here is
$$
 \ker(C_n\longrightarrow C_{n-1})=\langle c_n\rangle \quad(n\ge2).
 \tag{4}
$$
In $G_n/\langle c_n\rangle$ put $\epsilon=t^{n-1}$, $y_{ij}=x_{ij}(\epsilon)$ and
$$
 Y_{ij}= I+\epsilon(e_i+e_j)(e_i^*-e_j^*)=x_{ij}(1)y_{ji}x_{ij}(-1).
$$
The equality holds as polynomial matrices and $Y_{ij}=Y_{ji}^{-1}$. All positive-degree roots commute with the $y$ by the symbol formula and ordinary root relations. They commute with $Y$ by choosing the orientation whose conjugating constant root is not opposite to the acting root. Conjugation of the acting root by that constant then gives positive-degree roots.

The subgroup generated by $y,Y$ is abelian. To compare two $Y$ on different unordered pairs conjugate by the inverse constant root for the first. It becomes a $y$ and in the second at most one of the column and covector changes, by an extra coordinate outside its two indices. Splitting off that coordinate gives the old $Y$ times $y$ factors. In additive notation put $H_{ij}=Y_{ij}-y_{ji}+y_{ij}$. Then $H_{ij}+H_{jk}=H_{ik}$ for distinct indices. Indeed split $e_i^*-e_k^*$ through $e_j^*$ in the transvection with column $\epsilon(e_i+e_j+e_k)$, then split off the unused coordinate in each column. The resulting equality is
$$
 (Y_{ij} y_{ki} y_{kj}^{-1})(Y_{jk} y_{ij} y_{ik}^{-1})
       =Y_{ik}y_{ji}y_{jk}^{-1}.
$$
Hence the subgroup is generated by the $y$ and the $H_{ir}$ for $i<r$. Their coefficients of $\epsilon$ give the usual integral basis of the trace-zero lattice, so this coefficient map is injective there.

Conjugation by a constant root $x_{ab}(1)$ preserves that subgroup. On $y$ this follows from the root relations and the formula for $Y$. On a $Y$ supported on a different pair use the same splitting of an extra coordinate as above. For the exceptional pair use the three-index identity. The induced map is onto because conjugation on the trace-zero lattice is invertible. This subgroup is therefore normal and is the full kernel of reduction to $G_{n-1}$ in the temporary quotient, since that kernel is normally generated by the $y$. Its coefficient map has trivial kernel. This proves (4). In particular $C_1=0$ by evaluating root words at zero, and $|C_n|\le n!$.

## 4. Proof of Theorem A

**Matching jets.** First suppose $R$ is filtered and $R\equiv I\bmod t^n$. Write $U$ for its degree-$n$ coefficient. Its off-diagonal entries can only occur at $d_{ij}\le n$. For the diagonal, form the graph of all pairs of weight at most $n$. On each component the sum of the $U_{ii}$ is zero. This follows from the cut test at that component, or from determinant one if it is the whole graph. Consequently the diagonal is an integral sum of edge differences $E_{ii}-E_{jj}$ on this graph. For example, transfer the sum on each subtree to its parent.

Realize each off-diagonal entry directly at degree $n$. On an edge of weight at most $n$ realize the diagonal difference by
$$
        [x_{ij}(t^{d_{ij}}),x_{ji}(t^{n-d_{ij}})].
$$
Its degree-$n$ coefficient is exactly $E_{ii}-E_{jj}$ and all earlier ones vanish. Negative coefficients use inverse words. Thus an allowed word agreeing with $R$ at degree $n$ can be removed, leaving a filtered residual equal to $I$ through degree $n$. Starting at degree one proves existence of $W$ in the statement.

**The first possible cycle.** Consider the simultaneous image of $H_d$ in
$$
              G_m\times {\rm SL}_r(D/(t^{m+1})).
$$
The opposite commutator of two allowed monomials has total degree at least $m$. It vanishes in both factors above that degree. At degree $m$ its image for the oriented edge $ij$ is
$$
        \left(d_{ji} c_m,\ I+t^m(E_{ii}-E_{jj})\right).
 \tag{5}
$$
It is central in the simultaneous image. Indeed the second coordinate commutes with every matrix equal to identity modulo $t$. Nonopposite commutators are trivial or a root of summed degree, which is allowed by the triangle inequality.

For precision about collecting words, divide out the central subgroup generated by (5). In the resulting quotient let $U_n$ be generated by roots of degrees at least $n$. Each $U_n$ is normal in the image by the preceding commutator formulas, and $U_n/U_{n+1}$ is generated additively by the degree-$n$ roots. Moreover $U_{m+1}=1$. A word equal to identity modulo $t^{m+1}$ lies successively in these $U_n$. At each stage the sums of the exponents in each position vanish by reading the off-diagonal coefficient of degree $n$ in the second coordinate. Multiplication by (5) affects none of these coefficients through $m$. This proves that the original simultaneous image of such a word is a product of (5).

For the second coordinate of that product to be identity its integer edge coefficients must have zero divergence. Integer circulations are generated by cycles, by subtracting the fundamental cycles to leave a circulation on a forest. Conversely the commutators around any cycle have cancelling degree-$m$ diagonals. Therefore
$$
              {\rm image}_{C_m}(H_d\cap K_{m+1})=B_\Gamma .
 \tag{6}
$$
This is where just reading the available opposite pairs individually would give a wrong answer for a forest.

**Removing all higher layers.** Fix any minimum pair $ij$ and let $n>m$. Write $p=d_{ij}$, $q=n-p$. Both $q$ and $q-1$ are admissible in position $ji$. The word
$$
 T_n=[x_{ij}(t^p),x_{ji}(t^q)]
       [x_{ij}(t^{p+1}),x_{ji}(t^{q-1})]^{-1}
$$
lies in $H_d\cap K_{n+1}$ and represents $c_n$ in $C_n$. Its two leading diagonal coefficients cancel, whereas the symbol coefficients differ by one.

Suppose $R\in F_d\cap K_{m+1}$ has zero class at level $m$. At stage $n=m+1,m+2,\ldots$ maintain $R\in F_d\cap K_n$ of zero class at level $n-1$. Match its degree-$n$ coefficient as above with an allowed word $V\in K_n$. Every factor used for $V$ has zero class at level $n-1$, by the symbol formula for total degree $n$ and the triviality of direct degree-$n$ roots. Thus $RV^{-1}\in K_{n+1}$ has class in $\ker(C_n\to C_{n-1})$. Remove a power of $T_n$ using (4). Stop once the residual is in $N_{2D_{\max}}$, where $D_{\max}=\max d_{ij}$. If $m=2D_{\max}$ this already holds before the induction. By (3) the residual is allowed. Hence $R\in H_d$.

**The quotient.** Independence of $W$ follows from (6). For two inputs take the product of their matching words. The residual classes add because $C_m$ is central in $G_m$. The kernel contains $H_d$. Conversely if the obstruction vanishes, first remove a product of cycle words using (6) and then apply the higher-layer argument. For surjectivity take any representative in $K_m$. At each degree $n\ge m$ its leading trace-zero error can be eliminated inside $N_n$ by direct roots and constant conjugates of degree-$n$ roots. The latter span the diagonal differences as in the proof of (4). Thus one can keep the level-$m$ class while raising the degree past $2D_{\max}$. The result satisfies (1) with matching word $I$. This proves Theorem A.

The statement is an algebraic quotient description. The bound $|C_m|\le m!$ alone is insufficient to supply a uniform algorithm for recognizing equality in a presentation of these groups.

## 5. Proof of Theorem B

Call a family of filtered errors controlled if it satisfies (2) with a uniform constant. We give the analytic argument because algebraic reachability only gives an uncontrolled polynomial word. In this section a series word is a finite list of roots with series labels. Its cut at $N$ replaces each label by its part of degree below $N$. The product is taken after this replacement.

### Right rounding in the cut coordinates

Given any real filtered series matrix $P$ as in the theorem, there is a controlled real filtered $E$ with $PE$ integral. There is no norm bound required on $P$. If $P$ is integral use $E=I$.

To construct $E$, at each positive degree choose its coordinates from §2 in the interval $[-1/2,1/2]$ to make the corresponding coordinates of $PE$ integral. With all lower coefficients fixed, a new coordinate of $E$ enters the corresponding coordinate of $PE$ with coefficient one and enters the other coordinates with coefficient zero. Indeed $P(0)=I$ and the new determinant coefficient is the sum of the new diagonal entries plus already known terms. At forbidden degrees choose zero. To justify this choice, extend all still unchosen coordinates temporarily by zero. The resulting formal $E$ is filtered by §2, so the forbidden coordinate of $PE$ vanishes automatically. Formal reconstruction now gives integrality of all entries of $PE$.

We justify convergence of this coordinate construction. Each prescribed coordinate with threshold $l$ has norm at most $s^l/(2(1-s))$. Denote the off-diagonal matrix by $U$, the unknown diagonal deviations by $y$, and the prescribed subtree increments, including zero for the root, by $z$. Their equations are
$$
                  L y + N(U,y)=z ,
$$
where $L$ is the invertible subtree-sum map and all terms of $N$ have total degree at least two. In the complete weighted series norm, using the maximum over entries, the map $y\mapsto L^{-1}(z-N(U,y))$ is a contraction on a sufficiently small fixed ball of series with zero constant term, when $\|U\|,\|z\|$ are sufficiently small. In detail the difference bound on a ball of radius $\delta\le1$ with $\|U\|\le\delta$ is $C_r\delta\|y-y'\|$ by telescoping the finitely many monomials. Choose $C_r\delta<1/2$ and then make the image of zero at most $\delta/2$. Only finitely many tree shapes occur. Formal uniqueness identifies this solution with the chosen coefficients. The cut estimates of §2 now prove (2).

### Small edges

A controlled integral filtered matrix has an exact word of bounded length in integral series roots with labels of delay at least $d_{ij}$ and norm at most $C' s^{d_{ij}}$ in their respective positions. Here $C'$ and the required minimum delay depend only on the control constant, rank and $\beta$.

Clear one pivot column at a time by row additions. The pivot stays a unit with inverse of norm at most two, by the singleton estimate and geometric expansion. Its inverse is integral because its constant term is one. The entry being cleared already has the required order and bound. Each row shear is itself controlled, so the next matrix is controlled by §2. There are at most $r^2$ such operations. Choose the initial minimum delay large enough for these finitely many estimates.

For the resulting diagonal matrix let $u_v$ be the product of the diagonal entries on $S_v$. Its difference from one has delay and estimate at $w_{vp}$ for parent $p$. The diagonal matrix is the product over tree edges of the pairs $u_v,u_v^{-1}$ at $v,p$, since child contributions cancel and the full determinant is one. Each pair equals the product
$$
 x_{vp}(a)x_{pv}(b)x_{vp}(-a/u_v)x_{pv}(-bu_v),
 \qquad a=t^{d_{vp}},\qquad b=(u_v-1)/a .
$$
Division by the monomial costs exactly $s^{-d_{vp}}$, leaving the required $s^{d_{pv}}$ bound. This is the purpose of the minimum spanning tree. Reversing the row operations gives the word, of length at most $r^2+4(r-1)$.

### Cutting identity words

Suppose $V$ is a finite integral series word with value $I$, each label at position $ij$ of delay at least $d_{ij}$ and norm at most $C_0 s^{d_{ij}}$. For all sufficiently large $N$, its cut $V[N]$ can be reached from $I$ by allowed monomials with every prefix controlled by a constant depending only on $r,\beta,C_0$. The threshold on $N$ may depend on the entire word and delay table.

First, the cut of any identity word of bounded length and with these label bounds has this property. Split each polynomial label into its signed monomials. Within one letter all partial labels have norm no greater than the original by choosing terms without cancellation. Apply the bounded-product estimate.

Second, conjugating the cut of a fixed identity word by the cut of any fixed series word adds arbitrarily little to the prefix estimates. To see this, write $Z=V[N]\to I$, $B=G[N]$. The commutator $[B,Z]=B(ZBZ^{-1})^{-1}$ has a factorization whose prefixes tend to $I$ uniformly. Expand each letter and its $Z$-conjugate by the fixed pattern in (3) with $b=a,c=1$, using conjugators $I,Z$. Corresponding labels differ by integral polynomials tending to zero. If the two lists of roots are $A_i,B_i$ and $P_i=A_1\cdots A_i$, the ratio is the reverse-ordered product of
$$
                   P_{i-1}(A_iB_i^{-1})P_{i-1}^{-1}.
$$
The conjugators and inverses have bounded norms for the fixed word. For a nonzero difference label $x$ choose $j\to\infty$ so slowly that $s^{-j}\|x\|\to0$ and $\operatorname{ord}(x)-j\to\infty$. This is possible by integrality, since $\|x\|\ge s^{\operatorname{ord}(x)}$. Use (3) with $b=t^j,c=x/t^j$. Every new label tends to zero and eventually has delay above the largest prescribed delay. There are boundedly many labels before monomial splitting. Zero differences require no letters. This proves the prefix assertion. Since $BZB^{-1}=[B,Z]Z$, it proves the claim on conjugation. Here $d$ is fixed while $N\to\infty$, so ordinary convergence suffices even for the most expensive cut.

Third, contract the exact prefix products of $V$ by the substitutions $t\mapsto ut$, $0\le u\le1$, and round them on the right as above. Substitution is contractive and continuous by polynomial approximation. Use a sufficiently fine common subdivision of the parameter for these finitely many unrounded paths. At one parameter, consecutive unrounded prefixes differ on the right by a single contracted root. Across adjacent parameters the right difference for the same prefix can be made arbitrarily small, in particular controlled at every threshold in the fixed table. All these differences are filtered. Rounding on the right adds only one controlled inverse and one controlled factor. Thus both the horizontal and mixed increments between rounded rows are integral and controlled. By small-edge elimination choose bounded-length words for them. The initial row can use empty edges, the terminal row the original letters, and both endpoints stay fixed.

Sweep from one row to the next by changing one vertex at a time, using the mixed edge at the moving boundary. The two alternatives at each replacement differ by an exact identity word of at most four edge lengths, conjugated by the common prefix. This factorization of the ratio remains exact after cutting because one retains inverse occurrences as inverses. There are finitely many replacements. Each completed cut identity, including its conjugation, tends to $I$. At any prefix only one such patch is unfinished. The product of earlier patches tends uniformly to $I$ over this finite list as $N\to\infty$. Consequently the bound can be taken to be the bound for a single short identity plus one, independent of the number of replacements. This proves the cutting assertion.

### Exact endpoint

Work with $B(u)=A(u)^{-1}$. Choose a partition, including prescribed visits, so that every relative increment inside a partition interval is controlled. This is possible by continuity for the fixed finite table. Round $B_i=B(u_i)$ to $H_i=B_i E_i$, keeping both endpoints unchanged. The increments $H_i^{-1}H_{i+1}$ are integral and controlled. Write them by small-edge elimination and concatenate the edge words into $W$, of value $M^{-1}$.

By Theorem A there is an allowed polynomial monomial word $D$ for $M^{-1}$. The word $V=DW^{-1}$ is an exact identity and its letters satisfy the bounds used above. First perform the controlled correction to $V[N]$ at time zero with right steps. Next perform $W[N]$ with right steps. The endpoint is exactly $M^{-1}$ once the cutoff contains $D$. At a partition vertex the relative error tends to $E_i$ as $N\to\infty$, because the initial correction tends to $I$ and the fixed cut prefixes tend to their exact values. Choose the precision after fixing the finite partition and all words. The bounded length of each edge before splitting gives (2) also at its interior steps. Inverting every vertex gives the requested left steps and relative errors. The reverse implication follows immediately from the exact endpoint.

## 6. Consequence for local restrictions

Entry restrictions can be imposed even when the original delay table does not satisfy the triangle inequalities. Replace it by its directed shortest-path closure. This preserves $H_d$ because a shortest path can be chosen simple, and a monomial at its endpoints splits by $[x_{ik}(a),x_{kj}(b)]=x_{ij}(ab)$, distributing the excess degree to one edge. Recursing has bounded depth for fixed rank. Intermediate products of the substituted words obey (2) for the closed table by the bounded-product estimate. No endpoint change is involved.

In the SFT application the table could encode different available supplies in different matrix positions. The theorem characterizes a restricted polynomial word problem. It does not show that the shortest-path closure respects the physical supply bounds of a specific recoding. Nor does it prove that an arbitrary compatible dimension isomorphism produces the required endpoints, the integral comparison, or a time-one conjugacy. The next step is to choose a tree and thresholds on a common preparation whose realized single-root expansions meet the supplier inequalities, including the intermediate steps in a commutator.

