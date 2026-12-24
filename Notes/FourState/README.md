# Four-state example and signed arithmetic

## Mathematical notes

- **Four-state-image.md** constructs a family with a surjective, non-finitely generated dimension image. The additive direct factor can be realized while fixing any specified proper subshift pointwise. It gives explicit upper and lower bounds on coding windows. The proof uses time-one recodings. The [Lean proof for $r=2$](../RELEASE-FOURSTATE-RANGE-2026-12-24.md) covers surjectivity and non-finite-generation.
- **All-period-range.md** gives a proof on paper that one can effectively produce a base ordered time isomorphism, when one exists, and a finite list of ordered source automorphisms spanning the signed character differences simultaneously at **all** periods. This strengthens the finite-cutoff construction. The new integral argument for independence of the lattice avoids extending the character to other coefficient rings. The generators are ordered time automorphisms of the dimension group.
- **Delayed-correction.md** identifies exactly which high congruence classes can be represented by small words in delayed roots. Two coordinates suffice for the residual discrepancy in §9 of SFT-Recutting-and-Decidability.md. A directed triangle on three coordinates accounts for a possible half-turn at the boundary degree. This shortens one part of the positive construction. The note states its inputs from the comparison draft.
## Lean scope

The library uses Lean 4.28.0 and Std. Run `lake build` from the
project root. [EarlierImports.txt](EarlierImports.txt) records the
imports covered by [earlier-build.log](earlier-build.log).
The later umbrella includes ArithMixAny, SignedCriterion,
SignedEffective, SignedScreen and SignedGenerators, checked as
individual modules with warnings treated as errors.

Read theorem statements in the namespace SFTDimension. The formalization uses the row direct limit. The transposed convention and direction of time must be tracked when comparing the column presentation in the draft.

| Source in SFTDimension | Result and boundary |
|---|---|
| AllSFT.lean | AllSFT.conjugate_iff relates conjugacy of two-sided edge shifts to strong shift equivalence. |
| SignedLift.lean | Signed.IntegralSE.direct factors an integral shift equivalence of positive lag into exactly that many signed elementary steps with both prescribed products. Signed.lift_iso gives a representing signed walk. |
| SignedIndependence.lean, SignedCharacter.lean | Signed.represents_independent, chi_comp, readout and necessity give the signed character, its composition rule and the periodic obstruction. The prescribed-map formalism uses explicit path actions and block-code traversals. Identifying that convention with a separately defined classical dimension functor on all conjugacies is a distinct interface. |
| SignedScreen.lean | Signed.Effective.screen takes matrices X,Y,P,Q and delays k,l. It returns none exactly when the shift equivalence equations at k+l fail. On primitive inputs a valid map returns some true exactly for compatibility with periodic orbit permutations at every period. Rejection excludes that map. Lean proves the specification of the algorithm. |
| SignedGenerators.lean | Signed.Effective.Data.enough_exists bounds the number of source maps needed by the number of missing periods in the finite table. Its minimal-residue choices are existential. The paper proof in All-period-range.md suggests an independent way to find an initial generating list and then reduce that list in the finite group. |
| SignedDecision.lean, SignedCriterion.lean | Signed.decide_with needs arithmetic coverage and an unmarked positive realization implication. Signed.correct uses the stronger Descent. Signed.descent_iff identifies the latter with the prescribed-map criterion. |
| RetimingEndpoint.lean, SignedEndpoints.lean | Recutting and transport of short periodic data given suitable input charts. |
| UnitDecision.lean | For two nonnegative two-by-two matrices with source determinant ±1, conjugacy is equivalent to one elementary equivalence on two states. UnitDecision.prescribed realizes each ordered time isomorphism by a path. The one-step statement is unmarked. |
| ArithMixZero.lean, ArithMixDescent.lean | Two singular two-state inputs are classified by trace. ArithMixDescent.solve recognizes a larger domain by reductions. Its accepts and rejects theorems distinguish a decision from returning none. |
| ArithMixLength.lean, ArithMixAny.lean | A fixed elementary length can be tested for primitive inputs without a separate width parameter. For general inputs anyTest has an additive slack of twice the smaller presentation size. |
| NoLocalGlobal.lean | Primitive matrices passing all one-step residue tests, with identical periodic counts and every period present, can fail even integral shift equivalence. The obstruction comes before testing a character on an ordered isomorphism. |

### Two short proof records

For the signed factorization use function composition. At lag k+1 let R go from A to B and S return. Take the free subgroup of pairs (v,u) with Rv=Bu and A^k v=Su. Define Ux=(Ax,Rx), V(v,u)=v, W(v,u)=u and Zy=(Sy,B^k y). Then VU=A and C=UV acts by (Av,Bu). Also WU=R, VZ=S, ZW=C^k and WZ=B^k. This removes one step with both products fixed. The subgroup need not have a basis for which all four maps are nonnegative.

For the modular counterexamples take any integer $q\ge0$ and
$$
 L=\begin{pmatrix}1&1\\72q+8&72q+9\end{pmatrix},
 \qquad H=\begin{pmatrix}2&3\\48q+5&72q+8\end{pmatrix}.
$$
If $LR=RH$ and the top row of $R$ is $(x,y)$, then
$$
 3\det R=(3x+(36q+3)y)^2-8(9q+1)(18q+3)y^2.
$$
Squares modulo eight exclude determinant ±1, required by any integral shift equivalence since $\det L=1$. The nonnegative factors P,Q displayed in NoLocalGlobal.lean give $PQ=D L,\ QP=D H$ with $D=(24q+4)y^2+(72q+12)y+3$. For modulus $m$ take $y$ to be the factor of $m$ prime to 3 after removing all powers of 3. Then $D$ is a unit modulo $m$, so rescaling Q works. The cases $y=0,1$ also give two coprime scalar stabilizations.
