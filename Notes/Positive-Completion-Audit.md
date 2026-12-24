# Positive completion: exact endpoints, fixed supply, and a finite tracking mesh

24 December 2026. This note proves a controlled completion theorem with a finite-mesh tracking argument and the two-spare commutator identity. The application uses the weighted-graph preparation in [SFT-Mixing-Uniform-Lag.md](ProofCandidates/SFT-Mixing-Uniform-Lag.md) (UL) and the [finite comparison](ProofCandidates/SFT-Relative-Finite-Comparison.md).

## 1. Controlled exact tracking, with two spare coordinates

Write D=Z[t], and let A_beta denote the real power series of finite norm

    |a|_beta = sum_j |a_j| beta^(-j),    beta>1.

For matrices take the maximum row sum of the entry norms. Let N_h be the normal closure in the elementary group over D of the roots with labels in t^h D. A matrix increment has delay h if all of its entries are divisible by t^h. For an elementary series word W, W[N] denotes the polynomial word obtained by truncating the labels below degree N. Keep inverses as inverses when truncating words. This convention is crucial: equalities of series products alone do not imply equalities of truncated products.

**Tracking lemma.** Fix the original rank r and beta. For all sufficiently large q there is a constant K(r,beta), independent of the path, such that the following holds. Let A(s), 0<=s<=1, be a continuous path in SL_r(A_beta), identity modulo t^(4q), from I to M in N_(4q). After adding two identity slots there is a finite walk of left multiplications by signed monomial roots of delay at least q from I to diag(M,I_2). Its vertices can be assigned nondecreasing times, with relative errors

    |X diag(A(s),I_2)^(-1)-I|_beta <= K beta^(-q).

The errors have delay at least q. Any finite collection of these paths can be tracked at common times with one monomial step at a time.

Here are the details of the exact-endpoint part of the proof. They avoid a continuity assumption on a choice of integral coefficients and make the required uniformity visible.

**Rounding.** If P is identity modulo t^a and determinant one, choose the coefficients of E, starting in degree a, so that P(I+E) is integral. At each coefficient, the new unknown enters with coefficient one; choose it in [-1/2,1/2]. Thus |E|<=C beta^(-a). The determinant of the integral product differs from one by O(beta^(-a)), since det P=1. Divide one column by this determinant, whose inverse is an integral series given by its convergent geometric expansion. This preserves the right-relative bound and the delay, and gives determinant one. If P is already integral, use P itself. All constants here depend on rank and beta only.

**Bounded local factorizations.** An integral series matrix of determinant one with delay 2a and norm error <=C beta^(-2a) is a product of boundedly many elementary series roots whose labels have delay a and norm O(beta^(-a)). Gaussian elimination uses pivots close to one, with their inverses given by convergent geometric series. The resulting diagonal units pair with a reference slot. A pair diag(u,u^-1) is factored by

    x_12(s) x_21(b) x_12(-s/u) x_21(-bu),
    s=t^a, b=(u-1)/t^a, u=1+sb.

All estimates are uniform for the indicated small input ball. Smaller ranks can be padded; the tracking application has rank at least four.

**Short identity words.** For a fixed number of letters with label norms <=C beta^(-q) and delay q, the polynomial truncation admits signed monomial prefixes with norm distance O(beta^(-q)) from I. Indeed, expand a label into its signed monomials; the norm of every partial label is at most the full norm. The bound is the finite product estimate (1+C beta^(-q))^length-1. If the word is a series identity, its full polynomial product tends to I. In particular the assertion does not depend on the degrees or coefficient magnitudes separately.

**Conjugating a completed loop.** Suppose a fixed series identity word V has such an exact factorization of V[N], with limsup prefix error at most K_0 beta^(-q). For any fixed elementary series word G in the original rank, the same statement holds after two-slot stabilization for G[N]V[N]G[N]^-1, with the *same* constant K_0. Here a stabilized factorization of V[N] is permitted from the outset. To prove this let B=G[N], Z=V[N], so Z tends to I. Use

    B Z B^-1 = [B,Z] Z.

We show that the stabilized commutator has exact factorizations with all prefix errors tending to zero. Expand each letter of B and Z B Z^-1 using the same two-block shear list through the first spare slot:

    diag(P x_ij(f) P^-1,1) = [U(P e_i f), L(e_j^* P^-1)].

Here U(u) adds a column from the spare to the old block, L(v) adds a covector from the old block to the spare, and vu=0. This identity follows by block multiplication. Use P=I or Z. Each block shear is a fixed list of commuting ordinary roots, including formal zero labels. Their paired labels converge to the same limits. The ratio of the two products is exactly the reverse-ordered product of conjugates of the individual shrinking root ratios by the old prefixes. Each prefix and its inverse is bounded, because the list has fixed length and its labels converge.

For a shrinking ratio x_ij(f_N) conjugated by such a prefix P_N, use the *second*, unused spare. There is a sequence j_N tending to infinity with

    ord(f_N)>=2j_N,    beta^(j_N)|f_N| -> 0.

For example one can choose j_N by a diagonal argument: for each fixed j both inequalities hold eventually, using integrality for the first. Factor its conjugate by

    [ U(P_N e_i t^j_N), L((f_N/t^j_N)e_j^* P_N^-1) ].

Both block labels tend to zero in norm and have delay tending to infinity. Split into ordinary monomials. The input prefix fixes the second spare, so the complete product has exactly the required action in the first-spare rank and fixes the second. Since there are only finitely many matched ratios before this splitting, the entire commutator has vanishing maximal prefix error. Multiplying it by the stabilized factorization of Z gives the assertion. This argument also proves that finite concatenation and inverse of good completed loops preserve the very same limsup bound (not a bound multiplied by the number of loops). Completed products tend to I. These are the two-spare identities also developed in `StableTracking.md`; the present use specifies the errors for a finite contraction mesh.

**Finite mesh contraction.** Suppose V is any finite integral elementary series identity word in the original rank and its original labels all have delay 2q and norm <=C beta^(-2q). Denote its cumulative right products by P_i. Contract each vertex by t -> sigma t, 0<=sigma<=1. This is a continuous path in the norm, including at the boundary, by uniform polynomial approximation. For every fixed i the vertices and inverses are continuous. There is a finite mesh of sigma such that every relative increment from P_i(sigma) to P_i(tau), at adjacent mesh parameters, has norm error <=beta^(-2q). Every same-row or between-adjacent-rows increment from i to i+1 is then within O(beta^(-2q)) of I, since the original contracted edge is small. Round all vertices on this finite mesh at delay 2q; fix the endpoints (which are I) and leave all vertices on the first and last mesh rows unchanged (they are integral). The rounded increments along the same edges are still uniformly small in the *right-relative* norm. The bounded local factorization therefore supplies words of bounded length and label norm O(beta^(-q)) for all these increments. Retain the original letters in the final row and empty words in the first row.

Now go from one full row of the mesh to the next by replacing interior vertices one at a time. Along the resulting mixed row use the corresponding same-row or mixed-edge words. Each replacement affects just two edges. The old two-edge route followed by the reverse of the new route is a series identity word of at most four times the bounded local length, with small labels. The ratio of the full two loop words is a conjugate of this short identity word by their common prefix (the suffix cancels). The equality is an equality of words after the appropriate cancellations, so is exact after any truncation. Changing just the word on one edge, if necessary, is another short identity loop. Thus the final loop is a *finite* product of conjugates of bounded-length small identity words, with inverse allowed. This mesh and its number of cells are chosen before N. The preceding two paragraphs show that V[N] has an exact stabilized factorization satisfying one uniform limsup bound K_0 beta^(-q) for all sufficiently large N. The constant K_0 is independent of the number of letters of V and the number of mesh cells.

**Actual path and endpoint.** Work with B(s)=A(s)^-1 and choose a mesh fine enough that B(s_i)^-1 B(s) has norm error <=beta^(-4q) for s in the i-th interval. Round B(s_i) on the right at delay 4q. Fix both endpoints. Consecutive rounded vertices have right increments of error norm O(beta^(-4q)) and delay 4q. Use the bounded local factorizations at a=2q to obtain one integral series word W with product M^-1. Every label has delay 2q and norm O(beta^(-2q)). Since M^-1 is in N_(4q), write it as a product of conjugates of ordinary roots of delay 4q. It has a polynomial factorization in the original rank by roots of delay 2q: the fixed-rank conjugation formula (UL (3)) splits the label into two factors of delay 2q, with the remaining directions polynomial. Equivalently use the first-spare commutator and reserve two additional slots for the tracking mesh; the number of spare slots is constant. Split these roots into signed monomials to obtain D, with individual norm <=beta^(-2q).

The word D W^-1 is a series identity word of the preceding type. First perform its shortened polynomial truncation at time zero. Then follow W[N]. The endpoint is exactly M^-1 (with the spare slots fixed), since D[N]=D for all sufficiently large N. At any prescribed mesh vertex the product tends to the rounded vertex, including after the initial correction. There are finitely many vertices: choose N after the entire mesh to have right-relative approximation error <=beta^(-4q) at every one, regardless of the norms of the vertices. During each small edge, the relative error is O(beta^(-2q)), even if its monomial split is long. Invert all vertices to pass to left tracking of A. The initial corrected loop gives error bounded by K beta^(-q), with K chosen once in rank r and beta. For several paths choose a common mesh and sufficiently late cutoffs and insert waits. This proves the tracking lemma.

## 2. A finite reservoir converts bounded signed deviations to genuine conjugacies

Use weighted directed multigraphs with positive integral durations, presented by F=I-M(t). An actual shift is the time-one edge shift of the graph subdividing each weighted edge with its own interior. A rectangle is a zero-constant polynomial matrix Y whose nonzero row set and nonzero column set are disjoint.

**Positive rectangle lemma.** If F and (I+Y)F are both admissible (nonnegative arrow counts), then the two subdivisions are conjugate, with column action I+Y. Similarly a right rectangle has identity column action. Indeed let Y=Y_+-Y_- be the coefficientwise positive and negative parts. The common expansion (I+Y_+)F=(I+Y_-)(I+Y)F is admissible: at any coefficient position with a subtraction on one side, the other side has no direct subtraction there. Both operand row sets are unchanged. Process selected arrows in increasing duration, grouping each with every successor. Productions of an arrow of duration d use a selected arrow of duration strictly less than d, because all durations are positive. Thus the final nonnegative count ensures that each selected arrow is available when it is processed. The reverse side gives the other code. The grouping is invertible on subdivided paths by the names and time intervals of the pairs; it removes a cut only between two arrows, never time. The column action is the signed long-root calculation for one grouping (which in this case has an available positive arrow). The right version is obtained using predecessors, or the right-root calculation. Degrees greater than w leave all short names through w unchanged.

**Common supply lemma.** Let two admissible presentations P_1,P_2 have the same row ell at a designated vertex s. This vertex has a finite chosen family of loops of lengths with gcd one, with sum_j a_j beta^(-j)>1. It has a designated exit to every other vertex, of length f_v. Each u != s has a common designated arrow into s of length p_u. Set f_s=0. There are thresholds b_uv depending only on these loop and connector data, not on other edges, with the following property.

Suppose a finite sequence of integral polynomial presentations Z_j starts at P_1 and ends at P_2, has constant term identity and the fixed row ell, and uses rectangle steps on either side. Every left rectangle has zero row s. Every non-supplier-row entry of Z_j-P_i, for at least one of the two endpoints i (the endpoint may vary with j), has delay >=b_uv and norm <=1. Then the two endpoints are conjugate, by a common finite graph preparation followed by honest positive rectangles. The conjugacy induces the algebraic product of the original left actions, relative to the endpoint preparations.

Proof of supply: choose gamma>beta close enough that sum_j a_j gamma^(-j)=1+c with c>0. The number R_d of words of total length d on the chosen loops is eventually positive (the lengths generate all sufficiently large integers). Start from the chosen incoming arrow at u. At each relative age expand descendants of this arrow along all exits of s, using the descendants along the chosen loop family to continue. Up to some fixed initial age fully expand only this tracked family. Choose A>0 so that R_j>=A gamma^j on a whole initial positive interval of maximum loop length, before the controlled schedule begins. From the next age j onward expand exactly ceil(A gamma^j) tracked arrows. The previous loop branches supply at least (1+c)A gamma^j arrows at age j, so the selection is possible. Leftovers number at least cA gamma^j-1. At sufficiently large ages this and the number expanded both exceed a fixed multiple of gamma^j. Nonselected exits and other loops can simply be retained. At age j the chosen exit to v produces at least A gamma^j arrows at duration p_u+j+f_v, and leftovers give the same estimate with another constant for v=s. Since gamma>beta, these bounds exceed beta^d for all d beyond thresholds depending only on p_u,f_v and the loop family. This holds simultaneously in every nonsupplier row through any finite stopping degree, with a schedule using only the fixed data.

Let B be the sum of the polynomial increments of these groupings, supported off the diagonal in column s. Then B^2=0, and the supplier row was never changed. For any proposed Z_j with that same row,

    (I+B)Z_j = (I+B)P_i + (Z_j-P_i).

Choose the stopping degree after the finite sequence is given, at least the largest degree of all differences. The prepared endpoint counts at every late position and degree d are >=beta^d, while the possible negative count error has magnitude <=beta^d by the norm and delay hypotheses. Other coefficients already agree with the corresponding endpoint. Thus every prepared vertex is admissible. A left increment Y becomes (I+B)Y(I-B)=Y-YB because BY=0. This remains a rectangle: the only possibly added column is s, not among the nonzero rows of Y. Right rectangles stay unchanged. The positive rectangle lemma applies to every prepared step, including its endpoint, so one obtains a finite composition of time-one conjugacies. Undo the endpoint preparations; their common column change is I+B and cancels in computing the original algebraic product.

This lemma is the precise reason that path length and the degree of the signed lifts do not constrain the amount of available positive material. The stopping degree, unlike its onset threshold, is deliberately unbounded until the very end.

## 3. Local completion with a prescribed integral endpoint

We now combine these lemmas with the real correction at the Perron zero. The statement below separates the high-precision completion from the low-precision comparison, so the former does not require the original graph sizes to have been bounded before cycle extraction.

Let F be a polynomial presentation with constant identity and determinant p(t) whose only zero in the closed disk |t|<=1/beta is simple, at rho in (0,1/beta). Fix a normalized left null row w at rho, with w e_o=1. The minor deleting o is nonsingular there. Reserve one unused identity slot y in F. Suppose X has the same determinant, has constant identity, and differs from F only at delay H=4q with norm <=beta^(-H). Suppose M,P are determinant-one polynomial elementary units in N_H, with

    M X = F P.

Assume M fixes row and column y, and the normalized left null row v of X(rho) vanishes on y. Suppose w M(rho) is a positive multiple of v. Under the physical embedding conditions of UL §7.3, the following holds: with q sufficiently large depending only on the norm bounds on the prepared graph and the supply thresholds (not on M,P), X can be taken to F by the high-precision completion, with left action exactly M. The statement about actual positive graphs concerns the common-prepared physical images, not X alone, which may have signed coefficients.

Here is the analytic correction in detail. Because the deleted minor is nonsingular, the normalized row v depends Lipschitz-continuously on the matrix at rho in a fixed small ball, by solving for its other coordinates using the minor. Quantitatively

    |v-w| <= C |(X-F)(rho)| <= C (beta rho)^H |X-F|_beta.

Set D=I+(t/rho)^H e_o(v-w), E=F^-1 D X. The first is a determinant-one shear since (v-w)e_o=0; it fixes y. Its norm error is <=C|X-F|_beta, since |(t/rho)^H|_beta=(beta rho)^(-H). This cancellation is what prevents an exponential loss. The numerator of E-I in adjugate form vanishes at rho: w D(rho)=v and v X(rho)=0. Division by t-rho on series vanishing there is bounded in this norm by beta/(1-beta rho), using the divided differences of monomials. The other factor of p has an inverse of finite norm by the strict spectral gap. Thus E-I has delay H and norm <=C'|X-F|_beta. All constants only need bounds on F, the inverse deleted minor and the fixed determinant. Determinants show E has determinant one. Formal inversion at zero gives the stated delay.

Put G=M D^-1, J=P E^-1. Then GF=FJ, and wG(rho)=u w, u>0. The left G fixes y. Suppress y temporarily and let G_z=G(zt), a_z=1-z+zu, v_z=a_z wG_z(rho)^-1. Choose e with we=1 and put

    f_z=e+G_z(rho)e (1-v_z e)/a_z.

Then v_z f_z=1. Restore y and use the shears through it

    L_z=U(b e)V(b(v_z-w))U(-b f_z) diag(G_z,1),
    R_z=F^-1 L_z F,    b=(t/rho)^H.

At rho the row (w,0) passes through (w,1),(v_z,1),(v_z,0) to a_z(w,0). Thus the numerator of R_z is divisible by t-rho in the Banach algebra; the estimate just proved shows norm continuity. All factors have determinant one, and L_z,R_z equal identity modulo t^H. At z=0 and z=1 the three shears cancel, because v_z=w and f_z=e. The paths thus run from I,I to G,J. No bound on their maximum norms is claimed or needed.

The pair paths to M,P are first (D(s t),E(s t)), 0<=s<=1, then (L_z D,R_z E). On the first part the presentation remains within O(beta^(-H)) of F and differs only from degree H onward, using the smallness of D,E and their inverses under contraction. On the second part the presentation is identically F. Apply the tracking lemma to the two multiplier paths, with the same mesh (add the same two identities on both sides). At every vertex the actual presentation has the form

    (I+U)(A_s X B_s^-1)(I+V)^-1

where U,V have norm O(beta^(-q)) and delay q. Consequently the presentation error relative to F has exactly the same bounds, with constants depending on the fixed matrix norms, not on M,P or on the mesh. The endpoint is exactly M X P^-1=F. This proves the claimed controlled signed completion.

For clarity, the physical embedding required for this step is the following. The logical graph coordinates and finitely many abstract identity slots are embedded with a section and retraction on the split graph. All the left roots after transport have the form I+xuv with vu=0 and e_s^*u=0; all the right roots satisfy vu=0 and ell u=0. Each support of u,v meets at most one of four marked ordinary vertices, all of which have the same entry in ell. Two untouched marked positions p,q exist. With d=e_p-e_q and g=e_p^*, one has gd=1, gu=vd=0 and e_s^*d=ell d=0. Therefore

    I+xuv = [I+t^a u g, I+(x/t^a)d v].

Each input is a rectangle (the two supports lie in disjoint sets of positions); it preserves the supplier row in the required sense. Use a=floor(q/2) for the high-precision monomials. The two labels then have delay at least floor(q/2) and norm O(beta^(-floor(q/2))). Each commutator has just four rectangle steps before monomial splitting. The embedding and its inverse are fixed and bounded independently of the subsequent integral lifts, and the presentation at the start of each commutator is already within O(beta^(-q)) of the physical target. Expanding one of the four increments on that presentation gives error O(beta^(-floor(q/2))) at every partial step, with delay at least floor(q/2). Thus choose q in advance so these errors meet the supply thresholds of §2 and each selected duration is greater than the desired protected cutoff. This is the only bound required by the common supply lemma. It is not necessary to bound the number of tracking moves or their degrees.

## 4. Checking the input to local completion for the original primitive pair

The earlier notes use two successive precisions. Here we record explicitly why the above local completion can be applied without knowing the signed lifts in advance. We use the elementary congruence calculation of UL §3.1 (or the independently checked stable calculation and finite-rank stability in `Intrinsic-Congruence-Defect.md`), the signed long-root realization in `Signed-Long-Root-Realization.md`, and the corresponding identification of the rotation basis with the finite relative sign-gyration cost. These are algebraic inputs, not positive realization assumptions.

The graph preparation of UL §6 has the following concrete output, at an extraction threshold h and a finer cutoff n. Here F_i are the two cleaned weighted graphs, with block form

    F_i = [[q_i,-x_i],[-y_i,T_i]],
    q_i-x_i T_i^-1 y_i = 1-P_o,
    det T_1=det T_2,
    T_i = D_i direct_sum Q + O(t^n),
    x_i=x+O(t^n), y_i=y+O(t^n).

The common first-return language counts at the distinguished vertex o have growth bounded by C alpha^j for a fixed alpha<beta<lambda. The ordinary blocks D_i have fixed size >=4 and D_i=I modulo t^h. Q is the diagonal matrix of the common extracted loops. The retained entrances and exits at every ordinary position have length E, while those at the extracted positions have lengths at most E+m and E+h. At fixed h the rank and all connector shifts are fixed; the remaining entries and their inverses admit uniform bounds in the beta norm, even at any fixed intermediate alpha' in (alpha,beta).

The reason is elementary: append a particular retained entrance and exit to each internal path. The path and its endpoints are recovered from the resulting first return to o. Thus the sum of coefficients weighted by alpha^-duration and by alpha^(-lengths of connectors) is bounded by the fixed first-return series at 1/alpha. On ordinary positions the connector shifts are fixed independently of h; errors in degrees >=h have alpha'-norm O((alpha/alpha')^h). For errors of degree >=n the analogous constant may depend on h. This argument also bounds inverse matrices T_i^-1 by counting paths, and permits transient vertices. The same bound on the scalar hub entries follows by counting direct first returns. These estimates are independent of n, as required.

Prepare each shift separately. The positive integer intertwiner used to match first returns exists by rational approximation of the positive outer product of Perron vectors inside the rational space AR=RB. The matched patterns do not overlap since each contains its distinguished edge only at its end (or beginning on the reversed side). The total return counts are (A^(j-L)R)_ab=(RB^(j-L))_ab and determine the first returns by the usual renewal identity. A spanning-deletion primitive graph can be obtained by forbidding one sufficiently long periodic block with alternative arrival and departure; the bypass argument of UL §6.1 ensures connectivity and retains two distinct orbits of consecutive lengths. The successive cycle extractions and cleanup terminate by increasing duration within each finite cutoff; they preserve hub visits and first-return words with their times. The chosen principal loops supply all available periods through the algebraic cutoff m, after accounting for the direct hub words. Retiming each principal loop by a potential shifts its phase independently; the extra tagged entrances/exits E+j allow the two cleaned connector lists to become identical again after the retimings. The previously audited signed-cost calculation makes the transported ordered map have cost zero through m. The resulting graphs agree below k>=2m+2.

For the physical graph, split the hub into a retained copy, supplier s, distributor r and finitely many twins, with a pair of twin anchors. Give s a reserved loop family of gcd one and a weight sum at 1/beta exceeding one, plus one distinct loop of length d_0; give r one reserved loop and one retained entrance to every ordinary or extracted position. Each twin has one distinct loop of a common length. Keep one loop at the retained hub. The reserved loops are first-return words chosen before h. All remaining departures stay at the retained hub. Expand the s->r copy of the d_0-loop forward through r. This gives an exit from s to every other vertex, common seeds to s, and equal supplier entries at the four marked ordinary positions. In block notation its physical presentation is K(F_i direct_sum I)T, where

    K_0=[[I,-C],[0,I]], K=(I+t^d0 e_s e_r^*)K_0,
    T=[[I,0],[-D_0,I]] K_0^-1,

C records the hub copies and D_0 their assigned departure rows before duplicating targets. These formulas follow from multiplying the outgoing split matrices; both K,T are common. The fixed supplier row ell has ell T^-1=e_s^*+t^d0 e_r^*. Spare logical coordinates are represented by e_j-e_a, with dual e_j^*-e_b^* for distinct twin anchors a,b; K,T and the presentations act identically on these pairs. Reserve common-generator slots, two slots for the congruence correction, and the two tracking spares before choosing h. The number of common generators needed does not grow with h because the module is that of the initial presentation. A common list of original generators works. Ordinary left roots stay ordinary; the right root directions involve at most one marked ordinary position and hub and copy directions. Thus the section/retraction and rectangular hypotheses used in §3 hold by the displayed formulas.

### 4.1. Low-precision finite comparison, without a series endpoint

Work modulo t^n, with the truncated coefficient norm at alpha'. Put Z=D_2 D_1^-1 and z=(D_2^-1-D_1^-1)y_ord. Let A act by Z on the ordinary rows and as I elsewhere; let B be I with z added to the ordinary part of its hub column. Then

    A F_1 = F_2 B (mod t^n),    det Z=1 (mod t^n).

The ordinary block and hub column equations are immediate; the hub scalar equation is the common Schur complement. Cancellation of det Q and the common deleted determinant gives the determinant assertion. Crucially, one takes this factorization in the finite truncated ring *before* lifting the labels to D. Gaussian elimination on the fixed ordinary block and diagonal-pair shears as in §1 give a bounded-length word of roots with norm and delay tending respectively to zero and infinity as h increases. For the diagonal pairs use a slowly growing monomial t^a with h-a -> infinity and (alpha')^a (alpha/alpha')^h -> 0. Lift every series label as its polynomial representative below n; the resulting determinant-one polynomial products A,B satisfy the same congruence. Their norms and inverse norms at alpha' are uniformly bounded. Thus

    X_0=A F_1 B^-1,
    X_0-F_2 has delay n and beta-norm O_h((alpha'/beta)^n).

This is the finite comparison from RFC: it avoids determinant normalization of a series matrix and a second elimination on a graph whose rank grows with h.

We must also bound physical prefixes before fixing h. Replace the three tails of F_1 by their model blocks D_1 direct_sum Q,x,y, leaving its actual scalar hub entry. On this model ordinary left roots act only on a fixed square consisting of ordinary positions, hub and fixed copies. The operand rows are bounded at alpha', since their only nonordinary exits are the retained exits, duplicated to the fixed copies. For the right shear adding z in the hub column, its direction at an ordinary position i is

    u_i=T^-1 e_i=e_i+t^E(e_r-e_o),    v=e_o^*T=e_o^*+sum_newcopy e_j^*.

The model applied to u_i is K F_1 e_i in the ordinary square, so is uniformly bounded there and zero outside that square. The same holds for the two marked-position difference d used in the commutator, because the two identical ordinary entrances cancel in the hub row. The covectors are supported on the fixed square. Hence the model errors even at partial commutator steps stay on that square. The recursion for the size of the error after a step of label norm delta is at most (1+C delta) times its previous size plus C delta, with a uniform constant. No estimate on the distributor row norm is used (it may grow with h). There are boundedly many logical steps and four physical steps per transported root. This proves that the model partial deviations tend to zero uniformly and start at increasing degrees. At fixed h the true tails add O_h((alpha'/beta)^n) to the errors, with increasing delay. This proves the low-precision part of the reservoir bounds with h selected before n.

### 4.2. Matching the exact lift and the correction class

Here the choice of q and H is now legitimate: fixing h fixes the rank, the connector thresholds, and uniform norm bounds for all just-described endpoint data and embeddings. Choose q large enough for §3 independently of n and take n>=H sufficiently late that all preceding error bounds hold and |X_0-F_2|_beta<= beta^(-H)/2. The normalized Perron row of X_0 is w_1 A^-1 at rho; it is normalized because A acts only on ordinary rows. This will give the positivity of the real stabilizer multiplier regardless of the initial choice of U.

Take an exact determinant-one polynomial lift L_0 F_1=F_2 R_0 of the prescribed ordered module map, using the common-generator list in old-plus-spare coordinates. To see the lift directly, identify the two cokernels by the map. Fill the identity slots by the common generator list using old images; use these new generators to kill the old images. These are elementary changes of lists. The resulting identified free generator modules have their kernels identified too; injectivity of the square relation maps (their determinants have constant term one) gives the invertible relation change R_0. Determinant-one on the left gives determinant-one on the right, since the presentation determinants agree. Stable elementarity, or UL Lemma 3.2 at rank >=4, applies. Leave two fresh correction slots x,y unused.

Normalize the left lift to the finite comparison A modulo N_H, using the trivial-on-quotient commutator correction of UL §8.2. Explicitly for a root I+p v of A L_0^-1 with vp=0, choose a with F_2 a congruent to p mod t^H. Through x use the paired words

    [l(F_2 a),u(v)],    [l(a),u(v F_2)].

Every paired letter intertwines 1 direct_sum F_2 with itself and its left action on the quotient is trivial. On the left this word is the desired root in the quotient by N_H, because labels can be replaced individually by congruent ones and vp=0. Composing all letters gives L,R fixing the unused slot y, inducing the same U, with

    LF_1=F_2R, LA^-1 in N_H, R=B mod t^H.

Since all comparison labels have delay >=k, L,R are identity modulo t^k. The signed long-root and rotation-basis results identify the vanishing signed cost through m with equality of their classes in the central congruence group C_m. The left class is trivial there, hence z=[RB^-1]_H reduces to zero at m. Finite-rank stability is important here; otherwise the stable equality would not justify an assertion about a previously chosen rank. Use the fixed two-slot series identity correction (UL Lemma 5.1): at layer j>m the difference of the two diagonal words D(t^l,t^(j-l)) and D(t^(l+1),t^(j-l-1)) has matrix identity and generates that cyclic layer. Thus z has a representative Z consisting of these loop words with delay l=m/2 and uniform prefix norm O(beta^-l), regardless of the number of layers. This word uses only the two correction twins and fixes the supplier row; choose l before h using only their supply thresholds. Truncate it at a cutoff N>=H so large that its full product differs from I by arbitrarily small norm (and delay N). Insert it on the right. Then

    X=A F_1 (Z[N]B)^-1,   M=LA^-1,   P=R(Z[N]B)^-1,
    M,P in N_H,    MX=F_2P.

Choose N to achieve |X-F_2|_beta<=beta^(-H), as well as the reservoir bounds during the inserted loops. The norm of X_0-F_2 is already <= beta^(-H)/2, and the new error is controlled by choosing N late. The right inverse prefixes used inside the correction word are bounded by the same small-loop estimate; multiplication of X_0-F_2 by these prefixes does not cause a length-dependent amplification. Since the correction acts only on twins, the loop model perturbations are supported entirely on the twins; the earlier X_0-F_2 tail is still controlled at fixed h. Both X, F_2 have the same determinant and the difference has delay H. Their normalized left rows vanish on y because A fixes it and the subsequent right multiplication does not change a left null space. M fixes y since L and A do. The equality w_2 M(rho)=u v with u>0 is exactly positivity of the ordered map L and the stated normalization for X_0. These check *all* the local completion hypotheses of §3.

### 4.3. Finite time-one endpoint

Use §3 to reach F_2 exactly, with left action M. All preceding and subsequent graph perturbations obey the common supply hypothesis. For the initial comparison use the source as reference, then the target for the small correction and high-precision walk. Stop the common supply beyond every degree of every one of these finitely many errors. Apply §2 to turn the entire signed physical walk into a positive time-one code, and undo the separate preparations. The accumulated logical left action is M A=L and induces the prescribed dimension action. Every selected comparison duration exceeds the protected period cutoff, and the preparatory cuts were used only to match the required shorter orbits. Subdivision, grouping, and cut changes preserve the time-one shift.

## 5. Order of choices

Choose the common matching hub and reserve loops and slots. Then choose the twin delay $l$ and the parameters $m,k,E$, the extraction precision $h$, the tracking parameters $q,H$, and the finer comparison precision $n$, in that order. Construct the exact lifts and correction word, choose label cutoffs and the tracking mesh, and finally choose the stopping degree for the supply. Auxiliary identity coordinates are realized by physical twin differences. The application to primitive inputs uses the graph preparation and finite congruence hypotheses in §4.

## 6. All-period specialization without the signed-cost identification

The all-period specialization uses [the cut dial](Direct-Congruence-Dial.md) §§2–5 and the cyclic-layer upper bound of UL §3.1. Choose the cuts before the finer comparison precision.

At the raw extraction stage the two F_i agree modulo t^k. Normalize an exact lift of the desired ordered map on the left to the identity class in G_k using the trivial-on-quotient commutators; this makes both matrices identity modulo t^k. For each i=2,...,m, there is a principal i-loop: below L every such orbit avoids the hub, and at and above L there are surviving avoiding orbits of every sufficiently large period by the initial spanning deletion. Since the previous layers have been cleared, the remaining class at i is a multiple of c_i, whose order divides i. A real cut rotation of one such principal vertex changes the difference by -d c_i for any 0<=d<i and preserves earlier layers. The exact two-slot matrices and the normalization establishing this fact are given in the direct dial note. Briefly if f is the diagonal entry at that vertex and a=t^d, b=(1-f)/a, the top blocks are [[b,f],[-1,a]] and [[b,1],[-f,a]], with the long incident border corrections specified there. Their quotient action is the actual recutting map, and their difference at level i is the opposite-root commutator on labels t^{i-d},-t^d. Low classes vanish. After each recut compose the new requested comparison with the inverse of that lift. The left stays trivial in G_k. All recut potentials are <m and the untouched outgoing/incoming borders remain late enough; the retained tag cleanup preserves the zero class modulo m since its roots have delay >=k. This yields the cleaned pair and a coarse normalized lift with left class I at k and right class I at m.

Now carry out the finite comparison of §4.1 on these cleaned graphs. Its words have delay >=k. Normalize the coarse lift at the finer H using an additional unused slot. Importantly, the normalizing word A L_coarse^-1 lies in N_k; express it by ordinary roots with delay >=floor(k/2)>=m+1 using UL (3). In each trivial-on-quotient commutator the lower-column labels then have delay >m, on both sides. Thus the whole correction has zero class at m, even though its upper-row labels need not be late. The finer pair still has zero discrepancy at m, exactly what is needed for the two-twin identity correction in §4.2. Complete §§3–4 as written. The number of extra reserved slots for this alternative is constant before h, and all norm estimates are uniform over the raw cut choices. This variant needs no signed-cocycle assertion for the first-conjugacy step.

For the Baker pair, take the strictly positive intertwiner T=[[1,k+1],[1,k]], with determinant -1 and A_k T=T B_k. By the primitive Perron asymptotics, T^-1 A_k^n is eventually strictly positive because its Perron direction is the positive one for B_k. It is integral and the SE identities hold. Both shifts have every least period (for n>=2 a word with a single traversal from the first vertex to the second and a single return is primitive, inserting n-2 loops at the first). Thus the proposed all-period implication would give conjugacy for the Baker pair for every k>=2.
