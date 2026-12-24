# Stable small commutators and two-spare tracking
Research increment, 24 December 2026. Theory and Lean only.

This note supplements §§3–5 of SFT-Mixing-Uniform-Lag.md. It does not assert
that the manuscript's main theorem has been established. It gives a new,
shorter proof of the small conjugated-word estimate, with stabilization
explicit; it also simplifies the high-precision direction of §4. The
existing checked abstract tracking/serialization and finite mass estimates
remain in force.

## 1. Stable vanishing commutators

Let D=Z[t], with the weighted coefficient norm at 0<r<1; equip matrices
with the maximum row-sum norm. Fix a dimension d and a minimum delay q.
Suppose B_N and Z_N are polynomial matrices with polynomial inverses,
B_N and B_N^{-1} are norm bounded, and Z_N -> I. For every ε>0, for all
sufficiently large N, diag([B_N,Z_N],I_d) has a factorization into ordinary
signed monomial elementary matrices of delay at least q, all of whose
partial products are at distance <ε from identity. The threshold may
depend on the sequences and ε. No bound on a factorization of B_N is
needed. The endpoint is exact.

Proof. Given a small δ>0, first choose j>=q with r^j sufficiently small
in terms of δ and the bounds on B_N^{±1}. For N sufficiently large,
Z_N-I is divisible coefficientwise by t^{2j}: a nonzero integral
coefficient in degree i<2j would contribute at least r^i>r^{2j} to an
entry norm. Set a=t^j I, b=(Z_N-I)/t^j. Both labels have delay j,
||a||=r^j and ||b||=r^{-j}||Z_N-I||. The latter tends to zero for
this fixed j. Since Z_N -> I, its inverse is bounded by the geometric
series estimate at late N.

With U(a) and L(b) the upper and lower block shears, direct multiplication
gives
    diag(Z_N,Z_N^{-1}) = U(a)L(b)U(-Z_N^{-1}a)L(-Z_N b).
This uses ab=ba=Z_N-I. Put C_N=diag(B_N,I_d).
Conjugating U(x) by C_N replaces x by B_N x, and conjugating L(x)
replaces x by x B_N^{-1}. Thus
    [C_N,diag(Z_N,Z_N^{-1})]=diag([B_N,Z_N],I_d)
is the product of those four conjugated shears and the inverses of
the original four in reverse order. Every block label is delayed by
j and has norm below δ, provided j is chosen first and N large enough
afterwards. Each block shear is a product of at most d² commuting
scalar shears, because products of any two matrix units in the same
off-diagonal rectangular block vanish. Splitting scalar polynomials
into signed monomials need not increase any partial coefficient norm.
At every prefix the norm distance from identity is bounded by
(1+δ)^{8d²}-1. Choose δ to make this less than ε. This proves the
claim, with no truncation approximation at the endpoint.

## 2. Two fixed spare coordinates rather than a second full block

For applications in which d is not yet fixed at the time spare slots must
be reserved, the preceding dimension-doubling construction can be avoided.

Let u be a column, v a row, with vu=0. On one added coordinate s, write
U(u) for the shear from s into the old space and L(v) for the reverse.
Then [U(u),L(v)] acts by I+uv on the old space and fixes s. In particular
if P is invertible on the old coordinates and x_{ij}(f)=I+f e_i e_j^*,
then its conjugate, stabilized by one spare, is
    [ U(P e_i f), L(e_j^* P^{-1}) ].
Each input block is a list of d ordinary commuting scalar roots.
In this formula all positions and their order can be kept fixed even
if some labels vanish. For convergent polynomial invertible P and
polynomial labels f, the output factors and their inverses converge.

For a matched root ratio x_{ij}(f_N) tending to identity conjugated
by bounded convergent polynomial invertibles P_N, reserve a *second*
coordinate s' outside the rank of the first formula. Choose j fixed
and large and split f_N=t^j g_N; at late N, g_N has delay >=j and
norm tending to zero. Then the conjugate is, exactly,
    [ U(P_N e_i t^j), L(g_N e_j^* P_N^{-1}) ].
Again the two labels have arbitrarily small norm and delay at least q.
Expand into scalar roots as before. This is the conjugated-single-root
bound needed by LoopCommutator.RootBound, in the enlarged rank.

To see precisely how to use this for words in the old rank, expand the
letters of B_N and Z_N B_N Z_N^{-1} by the first formula, using s with
conjugators I and Z_N respectively. Use exactly the same ordered list
of positions for each pair. Since Z_N^{±1}->I, the two lists have equal
limits letter by letter; every ratio in a matched position is one
shrinking ordinary root. For products A_1...A_m and D_1...D_m the ratio
is the reverse-ordered product of conjugates of A_i D_i^{-1} by the
prefixes A_1...A_{i-1}. These prefixes and inverses converge, and fix s'.
The second formula therefore realizes each of these conjugated ratios
by arbitrarily small moves. The number of factors before monomial
splitting is finite and fixed as N varies. Their total is exactly the
stabilized [B_N,Z_N]. Neither auxiliary coordinate is changed by the
completed commutator.

## 3. Application to the tracking and signed arguments

The stable commutator estimate supplies the conjugation step in the
proof of §5.2 of the manuscript, with the original rounding, small edge
elimination and endpoint word on the original rank. Embed all these
words by two identities. In the contraction mesh argument every loop
ratio is either a short identity word or a conjugate of one by a fixed
prefix word in the original coordinates. The new estimate handles those
conjugates with vanishing prefix error, so the same uniform constant
used for the short words (enlarged by an arbitrary fixed slack) works
for concatenation and inverse. The argument does not assert the
original same-rank theorem without its original conjugation proof.
The resulting walks have endpoints exactly diag(M,I_2) and track
diag(A(s),I_2). Two spare slots can be reserved before cycle extraction,
independent of how many extracted loops there will be. In §7.3 the
manuscript represents identity slots by twin differences; two more
twins can therefore be reserved at the initial stage, not after h.
The norm bounds for the second physical segment may depend on the
completed graph since q is chosen afterwards. This observation does not
by itself certify the physical expansions or their reserve estimates.

There is also a simplification of the forward high-precision step of
Lemma 4.1. Suppose L,R are integral polynomial units congruent to
identity modulo t^k, and R L^{-1} belongs to N_k, the normal subgroup
generated by elementary roots with labels in t^k D. Put k>=2j.
The block formula directly factors diag(L,L^{-1}) by scalar roots of
delay >=j. For each conjugate P x_{ab}(f) P^{-1} contributing to
R L^{-1}, use the one-spare formula with f=t^j(f/t^j) and split into
ordinary scalar roots. Extend that spare by unused identity coordinates.
Then diag(R,L^{-1}) = diag(R L^{-1},I) diag(L,L^{-1}) has a similar
factorization (in a dimension with one more spare). No centrality
or descent of K-theory classes is used in this argument. Provided the
signed graph linearization and long-root zero-cost statement are proved,
this supplies the high-precision zero-cost implication of §4. This does
not prove the converse or the independent signed-cost calculation on
the isolated models.

## 4. Checked scope

New Lean modules:
- StableSmallComm.lean: exact block identity four_exact, conjUpper,
  conjLower, stable_comm; the one-spare commutator identities one_spare
  and split_spare. These are stated for arbitrary additive modules
  with a time endomorphism, avoiding reliance on unspecified matrix
  inverse existence.
- StableTrackingNorm.lean: weighted coefficient bound, discrete_delay,
  fixed_split, fixed_split_bound and integral_fixed_split_bound. The
  actual integrality hypothesis is sufficient, without assuming
  positive-degree coefficients bounded by hand.

Replay:
    lake build SFTDimension.StableSmallComm SFTDimension.StableTrackingNorm
    lake env lean -DwarningAsError=true Audit/StableTracking.lean

Both succeeded on Lean 4.28.0. Audit/StableTracking.lean prints the
axiom dependencies of all displayed new results. Logs/StableTracking.log
records them: only standard Lean axioms, no sorryAx. The mathematical
norm-convergence proof and its connection to the abstract Control
and Local APIs are not one integrated Lean theorem yet.

Still outstanding: concrete Banach-series group/Control instance
and norm estimates for arbitrary paths and splitting, signed
linearization costs (including the low-precision comparison), and
generating the actual positive preparation/expansion data from every
primitive pair. These are substantive mathematical/formal dependencies,
not merely a solver taking longer than expected. The arithmetic
compatible-lag theorem is also not completely formalized. Neither
conjugacy decidability, dimension representation surjectivity nor a
complexity bound is claimed by this increment. Baker 11 is unchanged.
