# Mixing SFT proof checkpoint, 23 December 2026

The `ConjugacyChecked` snapshot covers unipotent characters and uniform
lag reductions. The seven sources in `Additional` form a separate
arithmetic supplement.

The recorded build includes strict checking of the 36 files listed in
`Logs/StrictQuant.log` and a fresh kernel replay of `ConjugacyChecked`.
`Logs/Audit.log` reports 352 modules including the umbrella, 19,921
declarations and 12,923 theorem declarations, with `Quot.sound`,
`propext` and `Classical.choice` as the transitive axioms.
`Logs/KeyResults.log` predates the 36 modules.

## What was proved in the main project

* Signed.unipotent_iff_rep and Signed.chi_unipotent, in UnipotentRep and UnipotentCharacter. On any nonnegative square matrix, a unipotent ordered dimension automorphism has zero signed character at every positive period. Padding clears the action on the eventual kernel. The auxiliary lattice consists of sequences with A^k v_{i+1} = N v_i ending in zero. Its nilpotent shift becomes triangular in an adapted basis. Closed paths contribute only diagonal terms. This gives periodic compatibility.
* Signed.TopLayers.product_zero and Signed.TopLayers.SameTops.characters, in TopLayers and TopComparison. If N^t = 0 for t positive, any 2t−1 endomorphisms commuting with N and zero on each rational top have zero product. For K_s = ker N^s, the weight s+t−2i on N^i K_s drops at least one on each summand in the top decomposition. Multipliers are cleared by torsion freeness. No commutation among the factors is needed. Two ordered isomorphisms between different presentations agreeing on these tops have equal characters in all positive periods.
* SignedBox.chain_of_transport in SlicePath bounds intermediate orders by the sum of input orders. Its height depends on the transport. SignedBox.some_cover gives a finite height covering the relevant finite character data for each pair, without a stopping rule. SignedBox.scan_hit and scan_eventual describe exactly what testing a specified height proves.
* Signed.Transport.positive_iff_at and boundedData in QuantLag convert a positively oriented signed transport to ordinary shift equivalence at specified delays given bounds on both factors. SignedBox.Chain.representative in QuantBox combines compression with this result. The shortening step retains the gap characters and may change the dimension action. SignedBox.HeightRule.limit and SignedBox.fromLimit give conversions in both directions between a height rule and a lag rule.
* SignedBox.compare_correct in TopComparison proves correctness given a bounded comparison for each conjugate pair and an implication from compatible data to a first conjugacy.

## Further arithmetic files

BetweenLattices handles transport by one extended semisimple step. SmallResidue, NilImage, ScaleInverse, BoundedCorrection and MutualCorrection treat correction by a nil ideal. In particular two independently chosen inclusions of nilpotent type force equality. Their composite restricts to identity plus a nilpotent on an invariant subgroup and has a finite geometric inverse. EntryMap handles extending inclusions to inverse-time unions.
