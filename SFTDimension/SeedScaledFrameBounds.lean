import SFTDimension.SeedScaledCompletion
import SFTDimension.SeedScaledChart

/-! Upgrade ordinary transposed chart bounds to the weighted physical
compiler assumptions. The only rank-dependent datum is the sum of
source weights, bounded in the common reference preparation. -/
namespace SFTDimension.HubChart.ProtectedHub
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open IntegralRounding (sum power_nonneg)
open RankFreeCapNorm
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {d : Nat} {r b c S : K} {w : Fin d→Nat}
variable {L : CopyLayout d} {T : Twins L} {V : M Int d} (H : ProtectedHub L T V)

/-- The uniform cap 1+b+(1+b)S is valid for both norms of every
chart, because each nonidentity row in physical convention has
weight zero. -/
theorem weightedChart (rp : 0≤r) (bp : 0≤b) (Sp : 0≤S) (sw : weightSum r w≤S)
    {P : M Int d} (p : NormBound r b (sc P)) (z : ZeroRows w (sub P I)) :
    NormBound r (1+b+(1+b)*S) (sc P) ∧
    RightWeightBound r (1+b+(1+b)*S) (fun j=>r^w j) (sc P) := by
  have t := norm_sub rp p (norm_I r)
  have t' : NormBound r (b+1) (sub (sc P) I) := t
  have support (i j : Fin d) (n : Nat) (ne : w j≠0) : sub (sc (K:=K) P) I i j n=0 := by
    rw [←sc_I,←sc_sub]
    change ((sub P I j i n : Int) : K)=0
    rw [z j i n ne,Ring.intCast_zero]
  have t'' := RightWeightBound.chart w rp (show 0≤b+1 by grind) t' support
  have neg := OrderedRing.mul_nonneg (show 0≤1+b by grind) Sp
  refine ⟨norm_mono p (by grind),?_⟩
  intro n j
  apply IsPreorder.le_trans _ _ _ (t'' n j)
  apply OrderedRing.mul_le_mul_of_nonneg_right _ (power_nonneg rp _)
  change 1+(b+1)*weightSum r w≤1+b+(1+b)*S
  have k := OrderedRing.mul_le_mul_of_nonneg_left sw (show 0≤b+1 by grind)
  grind

/-- Assemble the required frame from ordinary transpose bounds and the
actual logical reference. Logical reference bounds do not include the
fixed chart factors and are taken from the capped common preparation. -/
theorem scaledFrame_of_ordinary (rp : 0≤r) (bp : 0≤b) (cp : 0≤c) (Sp : 0≤S)
    (sw : weightSum r w≤S) (hub : w H.hub=0) (new : ∀ i,L.old i=false→w i=0)
    (marks : ∀ i,w (H.marked i)=0) {F : M Int d} (filter : SourceFiltered w F)
    (pl : NormBound r b (sc H.Pleft)) (pli : NormBound r b (sc H.PleftInv))
    (pr : NormBound r b (sc H.Pright)) (pri : NormBound r b (sc H.PrightInv))
    (fn : NormBound r c (sc F)) (fw : RightWeightBound r c (fun j=>r^w j) (sc F)) :
    let B := 1+b+(1+b)*S
    H.ScaledFrame w r B (B*c*B) F := by
  dsimp only
  let B:=1+b+(1+b)*S
  have Bp : 0≤B := by
    dsimp [B]; have := OrderedRing.mul_nonneg (show 0≤1+b by grind) Sp; grind
  obtain ⟨l,li,rr,ri⟩ := H.zero_row_charts w hub new
  have pl' := weightedChart rp bp Sp sw pl l
  have pli' := weightedChart rp bp Sp sw pli li
  have pr' := weightedChart rp bp Sp sw pr rr
  have pri' := weightedChart rp bp Sp sw pri ri
  refine ⟨⟨pl'.2,pli'.1,pr'.2,pri'.1⟩,hub,new,marks,filter,?_,?_⟩
  · unfold frame; rw [sc_comp,sc_comp,←mul_assocM]
    exact norm_mul rp Bp (norm_mul rp cp pri'.1 fn) pl'.1
  · unfold frame; rw [sc_comp,sc_comp,←mul_assocM]
    exact RightWeightBound.comp rp (OrderedRing.mul_nonneg Bp cp) (fun _=>power_nonneg rp _)
      (RightWeightBound.comp rp Bp (fun _=>power_nonneg rp _) pri'.2 fw) pl'.2

/-- The constituent chart factors may be bounded separately. For the
supplier/distributor construction C has just one nonzero entry per
transposed row, D is the moved menu, and the two anchor matrices
have fixed sizes. No estimate on the whole coarse graph is used. -/
theorem ordinaryChart_of_factors (rp : 0≤r) (bp : 0≤b)
    (cM : NormBound r b (sc L.C)) (dM : NormBound r b (sc (L.D V)))
    (uM : NormBound r b (sc T.U)) (vM : NormBound r b (sc T.V))
    (bM : NormBound r b (sc (bridgeMatrix H.bridge))) :
    let B := ((1+b)*(1+b))*((1+b)*(1+b))
    NormBound r B (sc H.Pleft) ∧ NormBound r B (sc H.PleftInv) ∧
    NormBound r B (sc H.Pright) ∧ NormBound r B (sc H.PrightInv) := by
  dsimp only
  have p : 0≤1+b := by grind
  have p2 := OrderedRing.mul_nonneg p p
  have plus {M : M Int d} (m : NormBound r b (sc M)) : NormBound r (1+b) (sc (add I M)) := by
    rw [sc_add,sc_I]; exact norm_add rp (norm_I r) m
  have minus {M : M Int d} (m : NormBound r b (sc M)) : NormBound r (1+b) (sc (sub I M)) := by
    rw [sc_sub,sc_I]; exact norm_sub rp (norm_I r) m
  have pair {M N : AnalyticMatrix.M Int d} (m : NormBound r (1+b) (sc M)) (n : NormBound r (1+b) (sc N)) :
      NormBound r ((1+b)*(1+b)) (sc (compose M N)) := by
    rw [sc_comp]; exact norm_mul rp p n m
  have four {M N : AnalyticMatrix.M Int d} (m : NormBound r ((1+b)*(1+b)) (sc M))
      (n : NormBound r ((1+b)*(1+b)) (sc N)) :
      NormBound r (((1+b)*(1+b))*((1+b)*(1+b))) (sc (compose M N)) := by
    rw [sc_comp]; exact norm_mul rp p2 n m
  exact ⟨four (pair (plus bM) (minus cM)) (pair (minus uM) (plus vM)),
    four (pair (minus vM) (plus uM)) (pair (plus cM) (minus bM)),
    four (pair (minus cM) (plus dM)) (pair (minus uM) (plus vM)),
    four (pair (minus vM) (plus uM)) (pair (minus dM) (plus cM))⟩

#print axioms ordinaryChart_of_factors
#print axioms weightedChart
#print axioms scaledFrame_of_ordinary
end SFTDimension.HubChart.ProtectedHub
