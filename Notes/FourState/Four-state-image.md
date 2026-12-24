# A mixing shift with a surjective, non-finitely generated dimension image

23 December 2026. A direct construction on paper.

**24 December update:** The r=2 surjectivity and non-finite-generation
theorems are now kernel-checked. See [the release note](../RELEASE-FOURSTATE-RANGE-2026-12-24.md).
The full family and extra stabilizer/radius claims remain mathematical arguments.

## Statement

Let $r\ge2$ be even, $D=\mathbb Z[1/r]$, and let $\omega(r)$ count the distinct prime divisors of $r$. Use the four columns
$$
 {\bf1}=(1,1,1,1)^\top,\quad w=(1,1,-1,-1)^\top,\quad
 u=(1,-1,0,0)^\top,\quad v=(0,0,1,-1)^\top .
$$
Define
$$
 P={\bf1}{\bf1}^\top/4,\quad Q=ww^\top/4,\quad
 C=I-P-Q,\quad N=uv^\top,\qquad
 A=r^{12}P+r^6Q+r^4 C+r^3 N .
$$

**Theorem.** The positive integral matrix $A$ presents a mixing two-sided edge shift. Its dimension representation is onto. Its image is abelian, isomorphic to
$$
 \mathbb Z^{3\omega(r)}\times(\mathbb Z/2)^2\times (D,+).
$$
For every proper subshift $Y\subsetneq X_A$, the dimension image of the pointwise stabilizer of $Y$ contains the entire last direct factor, and therefore has it as a direct factor. In particular neither image is finitely generated.

For every $n\ge2$ the shear $I+r^{-4n}N$ has a lift with both coding radii at most $9n+10$. For all sufficiently large $n$ depending on $Y$, there is such a lift fixing $Y$ pointwise with both radii at most $9n+10+O_Y(1)$. Every lift and its inverse have memory at least $n$ in the column convention below.

This answers the finite-generation question in Boyle and Schmieding, [*Symbolic dynamics and the stable algebra of matrices*, Problem 7.8.4](https://arxiv.org/pdf/2006.01051), in the negative. [Boyle's Problem 4.1](https://www.math.umd.edu/~mboyle/papers/openfinalsub3nov2007.pdf) asks for the image in general. The theorem determines it for this family. It uses no general lifting theorem for unipotents or compatible dimension maps. I make no claim of bibliographic priority.

For $r=2$ the matrix is
$$
 \begin{pmatrix}
 1048&1032&1016&1000\\
 1032&1048&1000&1016\\
 1008&1008&1048&1032\\
 1008&1008&1032&1048
 \end{pmatrix}.
$$

## 1. The target group

The projectors $P,Q,C$ are pairwise orthogonal and sum to identity. We have $C=(uu^\top+vv^\top)/2$, $CN=NC=N$, $N^2=0$, and $AN=NA=r^4 N$. The entries of $A$ are multiples of $r$, and are at least
$$
 r^{12}/4-r^6/4-r^4/2-r^3>r^4+2.
$$
Its determinant is $r^{26}$. Hence the column direct limit $\bigcup_{j\ge0}A^{-j}\mathbb Z^4$ equals $D^4$. One inclusion uses the determinant and the other uses divisibility by $r$. Time acts by $A$, and $t$ denotes inverse time. The order cone consists of zero and the classes with positive coordinate sum, by the Perron projection $P$ and strict dominance over the other blocks.

Every additive automorphism extends rationally. Commutation with time is equivalent to preserving the two simple eigenspaces and centralizing the single two-dimensional Jordan block. Since the four displayed columns form a basis over $D$ (the inverse has only powers of two in its denominators), the ordered time automorphisms are exactly
$$
 aP+bQ+cC+fN,\qquad a,b,c\in D^\times,\quad a>0,\quad f\in D .
$$
Indeed on $u,v$ the off-diagonal entry is $2f$, and 2 is a unit. The coordinate $f/c$ adds under multiplication. Taking prime exponents of the three units and the two free signs gives the claimed abstract group. This computation alone says nothing about which elements occur dynamically.

## 2. Lifting the units

Take triples $(a,b,c)$ with all entries 1, or one entry replaced by a prime divisor of $r$, or one of the last two entries replaced by $-1$. Put
$$
 R=r^6 aP+r^3 bQ+r^2 cC,\qquad
 S=(r^6/a)P+(r^3/b)Q+(r^2/c)C+(r/c)N .
$$
Then $RS=SR=A$. All coefficients of $P,Q$ are divisible by 4 and those of $C$ by 2, using that a positive replacement divides $r$ and $r$ is even. Both matrices are positive. Lower bounds on individual entries of $R,S$ are respectively
$$
 r^6/4-r^4/4-r^3/2,\qquad
 r^5/4-r^3/4-r^2/2-r,
$$
both strictly positive for $r\ge2$.

The usual elementary conjugacy splits each $A$-edge into an $R$-edge and an $S$-edge, then regroups with the next $R$-edge. The forward column action is $R^{-1}=tS$. Indeed the first $R$-edge of the fixed future is fixed, and the previous $S$-edge is free, giving the indicated sum of past classes at time $-1$. Using the inverse conjugacy places $R$ in the image. Taking its ratio with the all-ones choice of parameters realizes $aP+bQ+cC$. Products and inverses give the whole unit part of the target.

## 3. Two regroupings in physical time

We recall the dimension calculation to specify exactly which automorphisms are constructed. A finite graph with a named edge of duration $d$ is read by giving that edge a private chain of $d$ unit edges. A unit symbol can equivalently be recorded as its edge name and offset. Write $F=I-M(t)$, where the entry $M_{ij}$ lists the edges from $i$ to $j$ by duration, counted with multiplicity. The column dimension module is presented by $F$ with $t$ acting by inverse time, by eliminating the private internal vertices. Concretely $e_j$ represents all pasts of a fixed right ray beginning at vertex $j$ at time zero. Moving the beginning of that ray to time $-d$ multiplies the class by $t^d$. Partitioning by the last edge gives $e_j=\sum_i M_{ij}(t)e_i$. This agrees with the direct limit on the unit subdivision.

Selecting a nonloop $i\to j$ of duration $d$ and grouping it with every successor multiplies $F$ on the left by $I+t^d e_i e_j^\top$. Every occurrence is paired. Two selected occurrences cannot be consecutive. The pair retains both names and all ticks, so the resulting code is invertible. Its forward action on columns is precisely the left multiplier. In fact at $j$ the pasts ending in the selected edge lose their cut and contribute $t^d e_i$ in addition to the surviving pasts at $j$. At $i$ the preceding cut survives because $i\ne j$. The other vertex classes do not change. Equivalently, on pullback one subtracts the removed pasts from the old $j$-class.

Grouping with every predecessor multiplies $F$ on the right by the same elementary matrix. Its column action is identity. One can choose at each vertex a fixed future beginning with an unselected edge. The cut then survives for every past and its inverse on pasts is unrestricted. In the applications below every vertex has many untouched short departures. The same arguments apply simultaneously to selected edges whose source and target sets are disjoint. An identification of parallel names preserving endpoints and lengths acts trivially on these classes.

## 4. Lifting the additive factor

Fix $n\ge2$. Let $p=r^4$ and
$$
 B=(e_1+e_2)e_3^\top(t+\cdots+t^{n+1}),\quad
 F=I-tA,\qquad G=(I+B)F .
$$
For $i=1,2$ group one chosen unit edge $i\to3$ forward. Among the resulting edges select one ending at 3 by a specified loop at 3. Group it forward and repeat, using one chosen arrival at each length through $n+1$. This gives exactly $G$. No two operand rows interfere. In particular the preparation and its inverse are time-one codes.

Only the first two rows change. At every degree $2\le d\le n+1$, their new edge counts in column $j$ are $A_{3j}-\mathbf1_{j=3}$. They exceed $p$. At degree $n+2$ one has all the last continuations. Now
$$
 X=I+t^nN,\qquad G'=XG=GX=G+t^n(1-pt)N
$$
because $BN=NB=0$ and $AN=NA=pN$. The displayed supply proves $G'$ is an actual edge presentation with nonnegative counts, since the changes are of magnitude at most 1 at degree $n$ and $p$ at degree $n+1$.

Write
$$
 N_+=e_1e_3^\top+e_2e_4^\top,\qquad
 N_-=e_1e_4^\top+e_2e_3^\top .
$$
All pairwise products of these matrices vanish and $N=N_+-N_-$. The two identities
$$
 (I+t^nN_+)G=(I+t^nN_-)G',\qquad
 G(I+t^nN_+)=G'(I+t^nN_-)
$$
give two genuine common expansions. At degree $n$ the selected edges exist on both sides. Use the first identity to go from $G$ to $G'$ by grouping with successors and undoing the opposite grouping. The column action is $(I+t^nN_-)^{-1}(I+t^nN_+)=X$. Use the second to return from $G'$ to $G$ by grouping with predecessors and undoing. Its column action is identity.

Undo preparation. The total action is $(I+B)^{-1}X(I+B)=X$, hence on the original module it is
$$
                       I+A^{-n}N=I+p^{-n}N.
$$
Since $N^2=0$, these elements, for any cofinal set of $n$, generate every $I+xN$ with $x\in D$. Together with §2 this proves surjectivity. In particular the actual group image projects onto $D$, which cannot be finitely generated because any finite additive generating set has bounded denominators.

## 5. Fixing an arbitrary proper subshift

Let $Y\subsetneq X_A$. Choose a path absent from $Y$ and extend it on both ends to a path $W$ from 3 to 3 of length $d\ge1$. Choose distinct unit loops $a,b$ at 3 and $K>d$. The words
$$
 L_1=a^K b^{d+2+K},\qquad L_2=a^K b W b^{K+1}
$$
have the same endpoints and length. They have no proper suffix-prefix overlap, including with themselves. At overlap length at most $K$ the final $b$ forbids it. A longer overlap would require a second occurrence of $a^K$ in the first word of the overlapping pair, excluded by the two $b$ fences and $d<K$. Interchanging all their occurrences is therefore an involutory automorphism $J$. Since $Y$ avoids $L_2$, $J(Y)$ avoids $L_1$.

Choose $n$ with $n-2\ge |L_1|$. In the preparation choose the first $n-2$ specified loops so their sequence begins with $L_1$. Every prepared edge of duration at least $n$ contains $L_1$ in its expanded name. Thus the image of $J(Y)$ uses only edges of duration below $n$. In both common expansions all edges of duration below $n$ are untouched. Identify those names identically. A bi-infinite path made entirely from those edges stays fixed at every tick of the middle loop. Undo preparation and conjugate by $J$. This fixes $Y$ pointwise and has the same dimension action, since the target group in §1 is abelian. The pointwise stabilizer image contains the entire additive factor. A subgroup of a direct product containing a whole factor splits off that factor by projection.

## 6. Coding radii

Use the original edge alphabet, with memory and anticipation measured in unit ticks. The preparation can be read in radius $n+2$ by locating a seed $i\to3$ followed by its specified string of loops up to the first departure from that string or the final continuation. A seed cannot occur among those loops or as the first divergent edge, since the latter starts at 3. If the seed lies farther away than the maximal prepared edge length its grouping cannot contain the site. Decoding the prepared name and offset takes radius zero. Each middle grouping involves an edge of length $n$ and a neighbor of length at most $n+2$. Radius $2n+2$ suffices for either direction by inspecting the two names and offsets. Four such maps and the preparation give $9n+10$ in either direction. The two fixed marker interchanges add a constant depending on $Y$ only.

For the converse bound let $\phi$ have memory $m$ and $\phi^{-1}$ have memory $m'$. The image of the past set of a fixed future at time zero has fixed future from time $m$ onward. Membership in it depends only on the output from time $-m'$ onward, by applying the inverse rule. It is therefore a finite disjoint union of past sets at time $-m'$. In the direct limit $A^{m'}\phi_*$ has integral columns. For the shear in §4 this matrix is $A^{m'}+p^{m'-n}N$, impossible over the integers if $m'<n$ since $N$ has an entry 1. Applying the same argument to the inverse with the minus sign gives $m\ge n$.

The proof concerns the original shift at time one. Weighted names never accelerate time. It does not establish a general conjugacy radius bound or a decision procedure for arbitrary primitive matrices.
