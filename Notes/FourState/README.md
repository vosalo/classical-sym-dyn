# Mixing SFT conjugacy research checkpoint

## What the archive establishes

This is a research snapshot, with Lean sources and three subsequent mathematical arguments. There is no unconditional Lean decision theorem for arbitrary primitive matrices in this archive. There is no complexity classification here.

- **Four-state-image.md** constructs a family with a surjective, non-finitely generated dimension image. The additive direct factor can be realized while fixing any specified proper subshift pointwise. It gives explicit upper and lower bounds on coding windows. The proof uses genuine time-one recodings independently of the general comparison.
- **All-period-range.md** gives a proof on paper that one can effectively produce a base ordered time isomorphism, when one exists, and a finite list of ordered source automorphisms spanning the signed character differences simultaneously at **all** periods. This strengthens the finite-cutoff construction. The new integral argument for independence of the lattice avoids extending the character to other coefficient rings. The conclusion concerns algebraic maps. A generating list for the image of the dimension representation of actual shift automorphisms would require another argument.
- **Delayed-correction.md** identifies exactly which high congruence classes can be represented by small words in delayed roots. Two coordinates suffice for the residual discrepancy in §9 of SFT-Recutting-and-Decidability.md. A directed triangle on three coordinates accounts for a possible half-turn at the boundary degree. This shortens one part of the positive construction. The note states its inputs from the comparison draft.
- The other files are the Lean checkpoint from before the return to theory-only work. The mathematical notes above have not been formalized. No code checking or experiments were performed in the theory-only phase.

## Lean scope

The project uses Lean 4.28.0 and the standard library. The project root is the directory containing lakefile.toml. The normal build command is `lake build`. This is a reproduction instruction. The archive excludes the build cache. EarlierImports.txt records the root imports for the earlier aggregate build reported in earlier-build.log. ArithMixAny, SignedCriterion, SignedEffective, SignedScreen and SignedGenerators were subsequently checked as individual modules with warningAsError enabled. The current umbrella import includes them. There is no fresh full clean build or complete axiom audit of this exact bundle on record.

Read theorem statements in the namespace SFTDimension. The formalization uses the row direct limit. The transposed convention and direction of time must be tracked when comparing the column presentation in the draft.

| Source in SFTDimension | Result and boundary |
|---|---|
| AllSFT.lean | AllSFT.conjugate_iff relates conjugacy of two-sided edge shifts to strong shift equivalence. |
| SignedLift.lean | Signed.IntegralSE.direct factors an integral shift equivalence of positive lag into exactly that many signed elementary steps with both prescribed products. Signed.lift_iso gives a representing signed walk. |
| SignedIndependence.lean, SignedCharacter.lean | Signed.represents_independent, chi_comp, readout and necessity give the signed character, its composition rule and the periodic obstruction. The prescribed-map formalism uses explicit path actions and block-code traversals. Identifying that convention with a separately defined classical dimension functor on all conjugacies is a distinct interface. |
| SignedScreen.lean | Signed.Effective.screen takes matrices X,Y,P,Q and delays k,l. It returns none exactly when the shift equivalence equations at k+l fail. On primitive inputs a valid map returns some true exactly for compatibility with periodic orbit permutations at every period. Rejection excludes that map. The algorithm is defined and its specification proved. No runtime or complexity claim is made. |
| SignedGenerators.lean | Signed.Effective.Data.enough_exists bounds the number of source maps needed by the number of missing periods in the finite table. Its minimal-residue choices are existential. The paper proof in All-period-range.md suggests an independent way to find an initial generating list and then reduce that list in the finite group. |
| SignedDecision.lean, SignedCriterion.lean | Signed.decide_with needs arithmetic coverage and an unmarked positive realization implication. Signed.correct uses the stronger Descent. Signed.descent_iff identifies the latter with the prescribed-map criterion. These are conditional statements. |
| RetimingEndpoint.lean, SignedEndpoints.lean | Recutting and transport of short periodic data given suitable input charts. The construction of those charts from two arbitrary inputs and the positive path joining the prepared presentations are separate tasks. |
| UnitDecision.lean | For two nonnegative two-by-two matrices with source determinant ±1, conjugacy is equivalent to one elementary equivalence on two states. UnitDecision.prescribed realizes each ordered time isomorphism by a path. The one-step statement is unmarked. |
| ArithMixZero.lean, ArithMixDescent.lean | Two singular two-state inputs are classified by trace. ArithMixDescent.solve recognizes a larger domain by reductions. Its accepts and rejects theorems distinguish a decision from returning none. |
| ArithMixLength.lean, ArithMixAny.lean | A fixed elementary length can be tested for primitive inputs without a separate width parameter. For general inputs anyTest has an additive slack of twice the smaller presentation size. Neither result bounds a sufficient length in terms of the inputs alone. |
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
Squares modulo eight exclude determinant ±1, required by any integral shift equivalence since $\det L=1$. The nonnegative factors P,Q displayed in NoLocalGlobal.lean give $PQ=D L,\ QP=D H$ with $D=(24q+4)y^2+(72q+12)y+3$. For modulus $m$ take $y$ to be the factor of $m$ prime to 3 after removing all powers of 3. Then $D$ is a unit modulo $m$, so rescaling Q works. The cases $y=0,1$ also give two coprime scalar stabilizations. This does not contradict a criterion that starts with an actual integral ordered isomorphism.

## Next target

For unmarked decidability it suffices to obtain some nonnegative path from an accepted isomorphism. To characterize the dimension image one must additionally preserve the map. The next target is an independent proof and formalization of the passage from two arbitrary primitive inputs to a common prepared weighted presentation on each side and of the complete positive comparison between them. The algebra of delayed correction addresses only part of that comparison. Proofs of necessity, equality of all periodic data, and conjugacies after taking powers or full-shift products do not themselves give this implication.
