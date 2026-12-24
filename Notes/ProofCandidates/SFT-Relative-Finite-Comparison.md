# Extending a subsystem conjugacy by finite polynomial comparison

23 December 2026. Research argument for review. No Lean check is claimed.

## 1. Statement and scope

Let $X_1,X_2$ be nontrivial mixing edge shifts, let $f:Y_1\to Y_2$ be a conjugacy of proper subshifts, possibly empty, and let $U$ be an ordered time isomorphism of their **ambient** dimension groups from 1 to 2. Use dimension columns and inverse time $t$. Write $\chi_j(U)$ for the relative algebraic sign–gyration value in fixed ambient orbit bases. For an equivariant matching $p$ of the points of least periods through $b$ write
$$
 \gamma_j(p)=g_j(p)+\frac j2 \sum_{a\ge1:\,2^a\mid j}s_{j/2^a}(p)
                   \pmod j.
$$
Here $g_j$ is the sum of phase changes, $s_i$ the parity of the permutation of the $i$-orbits, and the second term is defined as zero at odd $j$.

Choose $b\ge1$ so at every $j>b$ at least one orbit of least period $j$ is outside $Y_1$. This exists since forbidding a word missed by $Y_1$ lowers the entropy strictly, while the number of ambient points of least period $j$ is asymptotic to $\lambda^j$ by the trace formula. Ambient counts agree by rational eventual similarity, and counts inside agree by $f$.

**Relative realization claim.** Under the polynomial and signed lemmas specified below, there is a conjugacy extending $f$ with action $U$ exactly when some such $p$ agrees with $f$ on the indicated points in $Y_1$ and satisfies
$$
                 \chi_j(U)=\gamma_j(p),\qquad 2\le j\le b.             \tag{1}
$$
In fact any such $p$ can be imposed. No initial ambient conjugacy occurs in the construction. For $X_1=X_2$ and $f$ the identity on $Y$, write $c_i$ for the number of ambient $i$-orbits outside $Y$. The test then reduces to one bit $s_i$ per level with $s_i=0$ if $c_i<2$, and the equations
$$
       \chi_j(U)=\frac j2\sum_{a\ge1:\,2^a\mid j}s_{j/2^a}\pmod j
                        \quad(2\le j\le b,\ c_j=0).                  \tag{2}
$$
Indeed at an available level rotate one free orbit after choosing all the signs. For $c_j=0$ all its orbits are fixed pointwise. This describes the candidate **exact** pointwise image, beyond the finite-index result of SFT-Logarithmic-Radius.md.

This note replaces the comparison of infinite integral series words in §§8.1 and 9 of SFT-Mixing-Uniform-Lag.md, here called UL. The new comparison takes place in a finite truncated ring on the fixed ordinary vertices. There is no second Gaussian elimination on the growing graph. The error is removed by a real shear at the single Perron zero, with a bound independent of the order of agreement. A relative version of cycle extraction leaves an entire named graph in place. In the pointwise case even the finite Gaussian comparison can be omitted.

**Inputs.** The proof uses UL §2 for signed path independence and necessity, Lemmas 3.1–3.2 on elementary polynomial matrices, Lemma 4.1 on signed costs and the congruence kernel, Lemma 5.1 on short corrections and Theorem 5.2 on exact tracking. Their precise uses are specified below. These are previous mathematical arguments, not assumptions that realization or a decision result has been proved. Neither the old comparison theorem nor an extension theorem for inert automorphisms is used. This is a separate proof of the passage from these inputs to relative realization. It does not independently certify all the inputs. In particular arithmetic existence of $U$ for an unmarked question is a separate issue.

## 2. The real correction for nearby presentations

Give real series the norm $\sum |a_i|\beta^{-i}$, and matrices its maximum row sum. Delay $n$ means divisibility by $t^n$. Fix the size, a bound on matrix norms, and a common determinant $p$ of constant term one, whose only zero in $|t|\le1/\beta$ is a simple real zero $\rho\in(0,1/\beta)$. Let $F,X$ have this determinant. Suppose the left null row $w$ of $F(\rho)$ is normalized at index $o$ by $we_o=1$ and is bounded. Suppose also that the minor deleting row and column $o$ at $\rho$ is bounded away from zero. Let $X-F$ have delay $n$ and norm $\epsilon$.

**Perron shear lemma.** For sufficiently small $\epsilon$ there are real determinant-one matrices $D,E$ satisfying
$$
 DX=FE,\qquad D-I,E-I\in t^n,\qquad
             \|D-I\|+\|E-I\|\le C\epsilon.                          \tag{3}
$$
The constant is uniform in $n$. The left change sends $w$ at $\rho$ to the likewise normalized null row of $X(\rho)$. A common direct identity slot away from $o$ can be left alone.

**Proof.** Write $v$ for that normalized row of $X$. Since the minor is invertible with uniformly bounded inverse, solving on the other columns gives
$$
  |v-w|\le C\|(X-F)(\rho)\|\le C(\beta\rho)^n\epsilon .
$$
The remaining column equation follows from the vanishing determinant. Set
$$
       D=I+(t/\rho)^n e_o(v-w),\qquad E=F^{-1}DX .
$$
The increment squares to zero since $(v-w)e_o=0$, and its norm is at most $C\epsilon$. The apparent exponential loss of evaluating the monomial cancels exactly. In $E-I=\operatorname{adj}(F)(DX-F)/p$ the numerator vanishes at $\rho$ because every adjugate row there is a multiple of $w$ and $vX(\rho)=0$. Division on that subspace by $t-\rho$ is bounded by $\beta/(1-\beta\rho)$, by the monomial divided differences. The other factor of $p$ has inverse of finite norm. This proves the estimate. Formal inversion at zero gives the delay and determinants give $\det E=1$. The row difference vanishes on an unused identity slot. $\square$

The lemma involves no integral lift. It applies even to a signed $X$ that has no prescribed graph interpretation. Exact tracking below uses the real changes along a path only.

## 3. Putting the prescribed system inside the two graphs

First adjoin the remaining finitely many matched orbits through $b$ to $Y_i$, with the prescribed rule. This is a conjugacy on the enlarged subshifts by disjoint compactness. They remain proper by transitivity. On each ambient space label a site by the pair of its letter and the other letter predicted by the local rule, in source-target order. Extend the forward and inverse tables arbitrarily off their domains. The first projection on side 1 and the second on side 2 give inverses. The two ambient images are SFTs, and the enlarged systems give the same graph of the map $Z$.

We may protect a common proper SFT $H$ containing $Z$. Here is the relevant detail for $Z$ not of finite type. Choose one word on each side present in the ambient image and absent in $Z$. The ambient orbits containing that word include points of every sufficiently large least period by the entropy gap. For the finite interval above $b$ before that threshold choose one outside orbit of each length on each side, and choose a word on it absent in $Z$. Forbid all chosen words on both sides and intersect the two ambient images. This SFT contains $Z$, and there remains a complementary orbit at **every** length above $b$ on both sides. Take an essential presentation of the intersection, allowing the empty graph. A common long block length presents it as a named subgraph of both graphs. On it the desired identification is now letter by letter.

### Matching hubs without losing the subgraph

Use the matched hubs of UL §6.1 with the following choices. In each graph take a periodic walk containing a word outside $H$ with alternative arrival and departure edges as in the bypass construction. Use a sufficiently long segment as the special edge in a higher block graph. The spanning deletion is primitive by the bypass argument, contains $H$, and has entropy strictly above $H$ since it is primitive and $H$ is a proper subgraph. To ensure strictness, preserve also a periodic orbit outside $H$ distinct from the chosen walk. Long segments of one periodic orbit cannot occur on a different fixed periodic orbit. One may use the same higher block lengths with different phase choices, or refine on $H$ as below.

For clarity, the bypass goes from the prefix to the suffix of the chosen segment using the alternative last edge, connectors around a sufficiently long stretch of a second periodic orbit, and the alternative first edge. An overlap with either prescribed end of at least one period forces the phase of the old walk, contrary to the alternative. Shorter overlaps force an arbitrarily long common segment of distinct periodic orbits. Two surviving periodic orbits of consecutive large lengths give aperiodicity.

For the resulting matrices $A,B$ choose a positive integral intertwiner $AR=RB$ by approximating the positive outer product of Perron vectors inside the rational solution space. Write $i$ for the terminal vertex of the special edge in $A$, $j$ for the initial one in $B$. Fix $L>b$ large enough that on **both** spanning deletions there is an orbit outside $H$ of every length at least $L$. Choose $R_{aj}$ distinct paths from $a$ of length $L$ ending in the special edge and otherwise avoiding it, and on the other side $R_{ib'}$ paths ending at $b'$ starting with the special edge and otherwise avoiding it. Leave surplus choices. Mark a hub $o$ after each match on side 1 and before each match on side 2. The first automaton remembers the last at most $L-1$ avoiding edges since the special edge and resets at the special edge, separating a successful reset from the ordinary reset. Reverse time on side 2. The hub deletion is primitive. From each ordinary state one can reach an unselected reset along the spanning deletion, and from reset one can replay any ordinary suffix, using connectors for a full suffix. Avoiding periodic paths lift with their periods. No match overlaps another. The counts of returns with intermediate visits allowed agree at length $d\ge L$ by
$$
                (A^{d-L}R)_{ij}=(RB^{d-L})_{ij}
$$
and vanish at smaller positive lengths. Thus the first-return series $P$ agree, and the deleted determinants agree by the Schur complement $1-P$ and equality of the full determinants.

There is a presentation issue here. The first reset remembers past and the second remembers future. On $H$ the special edges never occur, so each ordinary vertex there records a full finite interval of the original pair symbols, possibly a different interval on the two sides. Enlarge both intervals to a common one. To add a future position outsplit each ordinary vertex according to its departing deletion edge, assigning any departures to the hub to an existing group. To add a past position use the reversed operation. On the deletion these are ordinary block refinements, retaining primitivity. On $H$ a vertex now records the corresponding extra symbol and an edge one further overlapping symbol. Take the initial blocks long enough that vertices record at least one letter and the protected edge relation presents $H$ exactly. The hub stays unsplit. This gives identical named protected graphs including the site alignment. For equalizing ordinary sizes one can repeatedly split an ordinary vertex with at least two deletion departures, keeping protected departures together if possible. More explicitly take a vertex on $H$ with a departure leaving $H$ and a protected departure, or a branching vertex off $H$. Such a choice exists by strong connectivity and properness if $H$ is nonempty, and by positive entropy otherwise. A nonprotected edge between protected vertices counts as leaving the named edge set. All groups have a deletion departure. Iterate until the sizes agree and at least four ordinary vertices are present. All these moves preserve hub visits and first returns.

Below $L$ every ambient orbit misses the hub. From $L$ onward use the surviving orbits of the spanning deletion. Consequently the hub deletion has at least one orbit **outside** $H$ at each length greater than $b$. This is where the choice of the special edge matters.

## 4. Extracting only the unprotected cycles

Choose $1<\alpha<\alpha'<\beta<\lambda$ with $\alpha$ above the deletion radii and $\beta$ above all non-Perron spectral moduli. Reserve a finite mixing family of hub returns with sum of weights $\beta^{-d}$ greater than one, using $P(1/\lambda)=1$ and gcd one. Reserve finitely many additional returns as in §6 below. Select the coarse delay $l>b$ using only the reserved loops, set $m=2l$, and take $k\ge2m+2$. Take $E>k+m$ sufficiently large. Expand departures from the hub forward to length $E$ or first return, then arrivals backward to length $E$ or the hub. At every ordinary vertex reserve entrances from the hub and exits to the hub at lengths $E+j$, $0\le j\le m$. The primitive deletion gives arbitrarily many length-$E$ choices. Extend fresh copies by fixed avoiding walks of the indicated extra lengths, keeping all other branches. These steps never consume a protected edge as the selected edge.

Use $h>k$ and precision $n$ large after $h$, with raw precision at least $n+m$ above all the tags. On the ordinary vertices process **only edges outside the named graph** of degree less than $h$, by increasing degree. Group a nonloop forward once. To process a loop of degree $d$ outsplit its vertex $i$ by that departure alone, giving $c$ with that loop and a $d$-edge to $i$. Arrivals are duplicated. The old copies of protected arrivals and departures stay at the old positions. The new copies are unprotected.

* At $c$ keep one copied hub entrance of each tagged length for $d\le m$, and only length $E$ otherwise. Group all other arrivals besides the principal loop forward through $c$ to raw precision.
* Group $c\to i$ forward through $i$ once. New self-loops at $c$ are late, since $i\to c$ has been cleared. Keep exits to the hub of lengths $E+d+j$ for the same tags.
* Group surplus nonloop departures backward through $c$ to raw precision. The only short predecessors are the retained entrances and the principal loop.

All newly created active ordinary edges have degree greater than $d$. In each clearing pass degrees strictly increase. Edges beyond precision stay beyond it. Finish by clearing surplus ordinary hub entrances forward and exits backward, retaining one of each at $E$. Each selection is a nonloop, and a path entirely in the protected graph is unchanged. The deleted determinant modulo $t^h$ now equals
$$
              \det(I-tH)\prod_c(1-t^{d_c}),
$$
where $H$ denotes the named adjacency padded with zeros. Cancellation determines identical multiplicities on the two sides. Counting primitive closed words gives precisely the complementary least-orbit counts of the hub deletion below $h$.

The presentations agree modulo $t^k$. All short hub returns are direct, and the protected graph is identical. In common short names the transported isomorphism has zero signed costs through $b$ by (1), since every such point is protected. For $b<d\le m$ recut one principal $d$-loop on side 1 at potential $0\le r_c<d$, replacing each edge duration $a:v\to u$ by $a+r_u-r_v$ with all other potentials zero unless selected. The new cuts are strictly increasing by the tags and raw precision. No other orbit through $m$ visits $c$. The phase change is $-r_c$ in the left-shift convention, hence the transported cost changes by $+r_c$ there only. Choose the potentials to kill all costs through $m$. On both sides retain tag $m-r_c$ on arrival and $r_c$ on exit, taking zero potential on side 2. The retained lengths become $E+m,E+d$. Clear surplus hub entrances forward and exits backward through the principal vertex to precision $n$. Every such selection is longer than $m$. The ordinary internal blocks below $n$ do not change in this cleanup. All protected paths are still identical.

Denote the cleaned matrices by
$$
 F_i=\begin{pmatrix}q_i&-x_i\\-y_i&T_i\end{pmatrix},\qquad
 T_i\equiv D_i\oplus Q,\quad x_i\equiv x,\quad y_i\equiv y\pmod{t^n}.
$$
Here $D_i$ are the actual ordinary blocks, $Q=\operatorname{diag}(1-t^{d_c})$, and $x,y$ list the retained connectors. Then
$$
 D_i\equiv I-tH\bmod t^h,\qquad \det D_1\equiv\det D_2\bmod t^n.
$$
The latter follows by cancelling $\det Q$. At fixed $h$ all ranks, connector lengths and endpoint norms at $\alpha'$ are bounded independently of $n$. In fact prefixing and suffixing internal paths with retained connectors injects them into first returns. On the ordinary block these connectors both have length $E$, so $\|D_i^{-1}\|_\alpha$ is bounded independently even of $h$. The same bound for the edge counts gives
$$
                  \|D_2-D_1\|_{\alpha'}=O((\alpha/\alpha')^h).
$$
For all the other entries at fixed $h$ the same argument with the actual connector lengths suffices. The common hub-deleted determinant at $\rho$ is nonzero and fixed. These facts supply the uniform hypotheses of §2.

## 5. A finite comparison on the ordinary vertices

Take all inversions and products in this paragraph in $\mathbb Z[t]/(t^n)$, using the representative of degree $<n$. The truncated norm at $\alpha'$ is submultiplicative. Define
$$
      Z=D_2D_1^{-1},\qquad z=(D_2^{-1}-D_1^{-1})y_{\rm ord}.
$$
Let $A$ act by $Z$ on the ordinary rows and as identity elsewhere. Let $B$ be identity with $z$ added in the ordinary part of the hub column. Then
$$
                       AF_1=F_2B\pmod{t^n}.                        \tag{4}
$$
The ordinary hub column equation is $-D_2D_1^{-1}y_{\rm ord}=-y_{\rm ord}+D_2z$. The hub scalar equation follows from the common Schur complement $q_i-x_iT_i^{-1}y_i=1-P$. The other blocks agree immediately. Importantly, $\det Z=1$ **in this finite ring**, without any row rescaling.

Both increments start in degree $h$ and have norm $O((\alpha/\alpha')^h)$ at $\alpha'$. Eliminate $Z$ in the fixed ordinary size by row additions using its unit pivots close to one. Inverses have bounded truncated norm by the geometric series. The resulting diagonal units pair with a reference coordinate since their product is one. For a pivot $u$ use
$$
 x_{12}(s)x_{21}(b')x_{12}(-s/u)x_{21}(-b'u)
       =\operatorname{diag}(u,u^{-1}),\qquad
 s=t^a,\quad b'=(u-1)/t^a .
$$
Here $a$ tends to infinity slowly enough that $h-a\to\infty$ and $(\alpha')^a(\alpha/\alpha')^h\to0$. Division uses the indicated polynomial representative, not division by a unit. The number of letters is bounded in the fixed ordinary size. Use the individual additions for $B$. Lift the letters as polynomials of degree $<n$ and now write $A,B$ for the **actual products**. They have determinant one, satisfy (4), have letter delays at least $k$ for large $h$, and all their prefix norms and inverse norms at $\alpha'$ are bounded uniformly in $n$. Therefore
$$
       X_0=AF_1 B^{-1},\qquad
       X_0-F_2\in t^n,\qquad
       \|X_0-F_2\|_\beta\le C_h(\alpha'/\beta)^n.                    \tag{5}
$$
This tail estimate uses only boundedness at the smaller parameter and vanishing of the first $n$ coefficients. Neither determinant normalization in a series ring nor a second factorization of a residual matrix on the full vertex set is necessary.

For the pointwise image take identical graph choices on both sides, with the original desired identity on $Y$. A chosen matching on complementary short orbits need not be identity. In this case **do not** adjoin them to the protected system at the start. Protect a common outer approximation excluding all complementary orbits through $b$ as well as the witnesses above $b$. Choose $L>b$. All complementary orbits through $b$ become principal loops. Permute their names and recut on the first side to give exactly their prescribed phases and permutation in the final common names. All their tags have the same schedules at a given degree. This makes the transported costs through $b$ zero as before. Use the remaining cuts as above. The ordinary blocks agree modulo $t^n$ because the only subsequent operations were potential changes at the extracted vertices and cleanup of their hub edges. Any incident nonprincipal nonhub edge is too late to contribute. The Schur complement then forces $q_1\equiv q_2\bmod t^n$. Thus one can take $A=B=I$ for this case, even with nontrivial complementary periodic data.

## 6. The physical supports

Here are details on the use of (4) before fixing $h$. Logical positions are the old vertices and a fixed number of identity slots. The common generators used in §7 can be taken from the original unit presentations, so their number does not depend on $h$ or $n$. Use one twin per spare slot and two twin anchors. Split the hub into a retained copy, supplier $s$, distributor $r$ and the twins. Give $s$ the reserved mixing family and a distinct loop of duration $d_0$, each twin a single reserved loop of one common length, $r$ a reserved loop and one retained hub departure to each nonhub vertex, and keep a loop at the retained hub. Duplicate arrival targets. Group the $s\to r$ copy of the $d_0$ loop forward through $r$. These are the operations of UL §7. With $C$ having columns $e_o$ and $D$ the assigned rows before target duplication, write
$$
 K_0=\begin{pmatrix}I&-C\\0&I\end{pmatrix},\quad
 K=(I+t^{d_0}e_s e_r^*)K_0,\quad
 T=\begin{pmatrix}I&0\\-D&I\end{pmatrix}K_0^{-1}.
$$
The physical endpoints are $K(F_i\oplus I)T$ with the same $K,T$. The row $\ell$ at $s$ is common and $\ell T^{-1}=e_s^*+t^{d_0}e_r^*$. A logical identity slot $j$ uses column $e_j-e_u$ and dual $e_j^*-e_v^*$ for distinct twin anchors $u,v$. These are dual and fixed by the coordinate changes. Left steps transport by $K$, right steps by $T^{-1}$.

A transported root $I+xuv$ has $vu=0$ and $e_s^*u=0$ on the left or $\ell u=0$ on the right. Each direction $u,v$ touches at most one ordinary position. Choose two of four marked ordinary positions $p,q$ missed by both. For $d=e_p-e_q$, $g=e_p^*$,
$$
      I+xuv=[I+t^a ug,\ I+(x/t^a)dv].                              \tag{6}
$$
The two increments each have disjoint row and column supports. Both preserve the required row because $e_s^*d=\ell d=0$. Choose $a$ slowly increasing with the available delay so both factors are late and small. In the high precision walk where $x=\pm t^j$ with $j\ge q_*$ one can take $a=\lfloor q_*/2\rfloor$.

To check the bounds for §5, first ignore errors of delay $n$ in $T_1,x_1,y_1$ by replacing them by $D_1\oplus Q,x,y$. This operation leaves the actual $q_1$ alone. The following facts about the resulting model are uniform in $h$.

* On the left the ordinary roots remain ordinary. Their operand rows are bounded and supported in the fixed square on ordinary vertices, hub and split copies.
* On the right each added column uses $u_i=T^{-1}e_i=e_i+t^E(e_r-e_o)$, $v=e_o^*T=e_o^*+\sum_{\rm copies}e_j^*$. The model applied to $u_i$ is the old column $i$ transported by $K$, so is bounded and zero outside that square. The same holds for the product with $d$ in (6), by cancellation of the equal ordinary entrances. All output covectors are supported in the square.

Thus even inside (6) the change is supported in this fixed square. For a partial change $\Delta$ its next norm is at most $(1+C\delta)\|\Delta\|+C\delta$ with $\delta$ the scalar label norm, since the current operand differs by application of a bounded direction to $\Delta$. There are boundedly many such changes. This argument never estimates the whole distributor row uniformly in $h$. The ignored errors have norm $O_h((\alpha'/\beta)^n)$ and delay $n$ by the connector estimate, also after the split and any prefix, since those factors are bounded at fixed $h$.

For use below, the supply argument is as follows. Expand a designated entrance to $s$ in each other row along the selected loops at $s$. If their counts are $a_i$, choose $\gamma>\beta$ with $\sum a_i\gamma^{-i}=1+\eta>1$. Full expansion has eventually positive counts by gcd one. After a consecutive positive interval of maximum loop length expand exactly $\lceil c\gamma^j\rceil$ arrivals at relative age $j$, with $c>0$ small enough for the initial interval. At least $(1+\eta)c\gamma^j$ arrive and $\eta c\gamma^j-1$ remain. Each exit to another column supplies it with a fixed delay. Thus in each nonsupplier position there are at least $\beta^j$ arrows of duration $j$ from a threshold to any finite stop. The thresholds among twins depend just on the reservations. Those on the fixed square are independent of $h,n$. At fixed $h$ all thresholds are independent of $n$.

This expansion is $I+B_{\rm prep}$ on the left with support off the diagonal in column $s$. Since the supplier row is fixed, deviations are unchanged by preparation. Hence a deviation of norm below one in degrees above its position thresholds is allowed. Left rectangle increments $W$ become $W-WB_{\rm prep}$, still rectangles since row $s$ is absent. Right ones stay unchanged. Choose $h$ so the model prefixes have deviations below $1/8$ above the fixed-square thresholds with individual steps longer than $b$. Take $n$ large later for the ignored tail. The endpoints after preparation will both be genuine graph presentations.

## 7. Exact polynomial endpoint and the sole high-precision walk

We give the assembly to make explicit where the old algebraic inputs enter. Fix the rank at the chosen $h$. Write $N_j$ for the normal closure of the elementary roots of delay $j$ and $C_j$ for the congruence kernel modulo $N_j$ inside the elementary group. By UL Lemma 3.1 the latter is central, and its successive layers are cyclic generated by $[x_{12}(t^{j-1}),x_{21}(t)]$. For the cutoff $m=2l$ use $l$ larger than the twin thresholds and so large that the correction loop of UL Lemma 5.1 has physical partial deviations below $1/8$. This is possible **before** choosing $E,h,n$, because that loop uses only two twin slots with a norm distortion at most four. The lemma represents any class of $C_H$ trivial at $m$ by a series identity word on two positions of delay $l$ with every partial norm error $O_\beta(\beta^{-l})$. It uses the difference of the two diagonal words of §5 with $s=t^l,t^{l+1}$ and $u=1+t^j$, successively for $j>m$. Their diagonal products cancel and at level $j$ their difference generates the cyclic layer. A polynomial truncation at any order at least $H$ retains the class at $H$.

Choose $q_*$ large and $H_*=4q_*\ge k$ for exact tracking. This can precede $n$ since at fixed $h$ the endpoint norms, inverse minor at the Perron zero, coordinate changes and supply thresholds are bounded independently of $n$. In detail the null rows normalized at the hub are $(1,x_iT_i^{-1})(\rho)$, the deleted minors are fixed nonzero, and the first component stays one under $A^{-1}$ acting on the right of that row. Choose $n\ge H_*$ so large that (5) has norm below $\beta^{-H_*}/2$ and all the earlier tail tests hold. The following operations are now on these finite graphs.

Take an exact determinant-one pair $L_0 F_1=F_2R_0$ inducing the transported $U'$, using identity slots and reserving $x,y$ unused. To recall the lift, identify the two quotients by $U'$. Use a common generating list on the spare slots. On each side first add combinations of the old columns to the zero slots to give that list on the quotient, then subtract combinations of the list to zero the old images. If $p_i$ are the quotient rows this gives $p_1 H_1=p_2 H_2$ with elementary $H_i$. Take $L_0=H_2H_1^{-1}$. The free relation bases give invertible $R_0$ with equal determinant. Use UL Lemma 3.2 for elementarity in rank at least four.

Normalize the left class to $A$ modulo $N_{H_*}$. For each elementary letter $I+pv$ of $A L_0^{-1}$, $vp=0$, choose $a$ with $F_2 a\equiv p\bmod t^{H_*}$. Use through slot $x$ the commutator pair
$$
       [l(F_2a),u(v)],\qquad [l(a),u(vF_2)]
$$
where $l,u$ are lower-column and upper-row shears with slot $x$ first. Corresponding factors preserve the presentation pair and the left factors act trivially on the quotient. Modulo $N_{H_*}$ one may replace $F_2a$ in individual labels by $p$, giving exactly the desired root since $vp=0$. Multiplying these pairs onto $L_0,R_0$ yields $L,R$ fixing $y$, with
$$
 LF_1=F_2R,\quad LA^{-1}\in N_{H_*},\quad R\equiv B\bmod t^{H_*}.
$$
The last congruence uses (4). Both $L,R$ are identity modulo $t^k$. Apply UL Lemma 4.1 to these actual **nonnegative endpoint graphs** with the common short labels and zero costs through $m$. It gives $[L]_m=[R]_m$. The left class is trivial there because the individual letters of $A$ have delay at least $k$. Thus $RB^{-1}$ lies in the congruence kernel at $H_*$ and its class reduces to zero at $m$.

Use the two-position correction above on the right, with class $[RB^{-1}]_{H_*}$. Take a polynomial truncation $Z$ so late that its physical partial deviations from the target when starting at the target are below $1/4$, and
$$
 X=AF_1(ZB)^{-1},\qquad
 X-F_2\in t^{H_*},\qquad \|X-F_2\|_\beta\le\beta^{-H_*}.
$$
This works since the full correction product tends to identity with increasing delay. While starting at $X_0$ rather than the target, the additional error has delay at least $n$ and stays small by (5) and the uniform partial bounds on the two slots, also for the inverse order actually used. At fixed $h$ take the initial $n$ large enough for these bounds. There is no bound required on the number of correction letters. Set
$$
              M=LA^{-1},\qquad P_*=R(ZB)^{-1}.
$$
Both are in $N_{H_*}$, and $MX=F_2P_*$. The left factor still fixes the final slot $y$.

Apply §2 to $F_2,X$ at delay $H_*$. The row $w$ of the target is sent by $M(\rho)$ to a positive multiple of the normalized row of $X(\rho)$, because $L$ is ordered and $A$ preserves the normalization. The normalized row of $X$ vanishes on $y$ even if $Z$ uses that position, since right multiplication by an invertible matrix preserves the left null space. Thus $D$ fixes $y$. Put $G=MD^{-1}$. It preserves $w$ up to a positive scale $u$ at $\rho$ and fixes the last slot.

For clarity, join identity to the stabilizing pair $(G,P_*E^{-1})$ as follows. Suppress $y$ in $G,w$, choose $we=1$, and put
$$
 G_z=G(zt),\quad a_z=1-z+zu,\quad v_z=a_z wG_z(\rho)^{-1},
 \qquad f_z=e+G_z(\rho)e\, a_z^{-1}(1-v_z e).
$$
Then $v_zf_z=1$. With $b'=(t/\rho)^{H_*}$ form the upper-column and lower-row shears through $y$,
$$
 \mathcal L_z=U(b'e)V(b'(v_z-w))U(-b'f_z)\operatorname{diag}(G_z,1),
 \qquad \mathcal R_z=F_2^{-1}\mathcal L_z F_2.
$$
At $\rho$ the row $(w,0)$ passes via $(w,1),(v_z,1),(v_z,0)$ to $a_z(w,0)$. Hence the divided-difference argument in §2 proves continuity of the right path. The shears cancel at both ends. The final right factor follows from $GF_2=F_2P_*E^{-1}$. No fixed-slot assumption on the right factor was needed.

First follow $(D(\sigma t),E(\sigma t))$ from $\sigma=0$ to 1, then $(\mathcal L_zD,\mathcal R_z E)$. The real presentation starts at $X$, stays within $O_h(\beta^{-H_*})$ of $F_2$ on the first part, and equals $F_2$ throughout the second. Its error has delay at least $H_*$. The two paths have determinant one and end at $M,P_*$. UL Theorem 5.2 supplies simultaneous integral polynomial walks by signed monomial roots of delay at least $q_*$ with these **exact** endpoints. The current multipliers are $(I+J_1)A_s,(I+J_2)B_s$ for the real pair at a common time, with the $J_i$ of delay $q_*$ and norm $O_{h,\beta}(\beta^{-q_*})$. Thus their current presentation is
$$
             (I+J_1)(A_s X B_s^{-1})(I+J_2)^{-1}.
$$
The estimate is independent of the stabilizing path norms. After transport and (6) the error is $O_h(\beta^{-\lfloor q_*/2\rfloor})$ with delay at least $\lfloor q_*/2\rfloor$. This explains the advance choice of $q_*$. At the end the presentation is exactly $F_2$ and the accumulated left action is $MA=L$.

Finally stop the common supply preparation beyond every degree of every polynomial deviation. The prepared endpoints of every rectangle are admissible. For $J'=(I+W)J$ use $(I+W_+)J=(I+W_-)J'$, where $W_\pm$ are the coefficientwise positive and negative parts. At each position and degree the side with zero direct removal has nonnegative resulting edge counts. Group in increasing degree. The operand rows are unchanged by disjoint supports. Right moves group with predecessors. The left move acts on past classes by the displayed shear, splitting according to the final selected arrow, and the right acts by the incoming-edge relation, hence trivially on columns. Every selected duration in these comparison moves exceeds $b$. Identify short names consistently. This keeps every path of the named unit graph, including nonperiodic paths, and also the complementary loops through $b$ in the pointwise version. The hub split and supply do not affect those paths. Undo the recodings on both sides. The resulting conjugacy extends the required map and has action $U$. This completes the implication from the stated inputs.

## 8. Consequences and the remaining audit

For the pointwise image one can use **any** proper finite-type overapproximation of $Y$ which retains a complementary orbit at every length above $b$ and excludes all complementary periodic points through $b$. Indeed the bits and equations (2) are then identical. This strengthens the earlier abstract stabilization with an explicit sufficient condition. For an SFT or sofic $Y$ specified by a graph these complementary counts through $b$ and a sufficient cutoff are effective. One may use a forbidden word, a primitive trace bound for the ambient graph and the strictly smaller spectral radius after excluding the word, then finite periodic tests. There is no uniform effectiveness assertion for subshifts given without an effective presentation.

For distinct shifts take the proper subshifts empty. The proof of (1) then gives the proposed first-conjugacy criterion, and one still needs the arithmetic existence test for the signed values of ordered maps. The analytic input in this version has been isolated to exact tracking on a fixed graph and the single real correction (3). The argument would fail if ordinary matrix congruence were used instead of the elementary quotient in §7. It would also fail if the order $n$ had to be chosen before the high tracking delay. No unmarked decision for general inputs is certified by checking just the finite comparison.

The next audit should isolate UL Lemma 4.1 and Theorem 5.2 as separate formal targets. In particular the identity-word shortening in the latter must give the same relative bound for arbitrarily many letters. Pointwise norm convergence for a previously fixed lift would be insufficient. No computational verification, formal check, or priority claim is made here.
