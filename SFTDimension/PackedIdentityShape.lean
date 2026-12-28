import SFTDimension.PaidTraceEmbedding
import SFTDimension.WeightedComparisonUnits

/-! The free-stream stable comparison uses a literal identity block
with the same coordinate numbering as the paid board. -/
namespace SFTDimension.PackedIdentityShape
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open Whitehead PresentationModel Precision Stream Interpolate
open StreamBalancedEndpoint FreePolynomialMatrix WeightedComparisonUnits
open ActiveBoard
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
 {d : Nat} {W : Space}

theorem stable_read (P : Presentation (Stream.M d) W) :
    readK (K:=K) (packedPres (d:=d) (e:=d) P.stable).F =
      pad (Fin.castAdd d) (readK P.F) := by
  classical
  have inj : Function.Injective (Fin.castAdd d : Fin d→Fin (d+d)) :=
    fun _ _ e=>Fin.ext (congrArg (fun z : Fin (d+d)=>z.val) e)
  have fresh (i : Fin d) : ¬∃ j : Fin d,Fin.castAdd d j=Fin.natAdd d i := by
    rintro ⟨j,e⟩
    have z := congrArg Fin.val e
    change j.val=d+i.val at z
    omega
  funext i j n
  cases i using Fin.addCases with
  | left i =>
    cases j using Fin.addCases with
    | left j =>
      rw [pad_inside _ inj]
      unfold readK HubChart.castMatrix FreePolynomialMatrix.read
      rw [packedPres,Hom.comp_fn,Hom.comp_fn,unpack_gen_left]
      change HubChart.castLabel (fun k => (packAt d d (P.F (gen j),0)).atN k (Fin.castAdd d i)) n = _
      simp only [packAt,Fin.addCases_left]
    | right j =>
      rw [pad_outside _ _ _ _ (.inr (fresh j))]
      unfold readK HubChart.castMatrix FreePolynomialMatrix.read
      rw [packedPres,Hom.comp_fn,Hom.comp_fn,unpack_gen_right]
      have eq : P.stable.F (0,gen j)=(0,gen j) := by
        change (P.F 0,gen j)=(0,gen j); rw [P.F.zero]
      rw [eq]
      change HubChart.castLabel (fun k => (packAt d d (0,gen j)).atN k (Fin.castAdd d i)) n = _
      simp only [packAt,Fin.addCases_left,HubChart.castLabel,I,identity,if_neg (show Fin.castAdd d i≠Fin.natAdd d j from by intro e; exact fresh j ⟨i,e⟩)]
      change ((0:Int):K)=0
      exact Ring.intCast_zero
  | right i =>
    cases j using Fin.addCases with
    | left j =>
      rw [pad_outside _ _ _ _ (.inl (fresh i))]
      unfold readK HubChart.castMatrix FreePolynomialMatrix.read
      rw [packedPres,Hom.comp_fn,Hom.comp_fn,unpack_gen_left]
      change HubChart.castLabel (fun k => (packAt d d (P.F (gen j),0)).atN k (Fin.natAdd d i)) n = _
      simp only [packAt,Fin.addCases_right,HubChart.castLabel,I,identity,if_neg (show Fin.natAdd d i≠Fin.castAdd d j from by intro e; exact fresh i ⟨j,e.symm⟩)]
      change ((0:Int):K)=0
      exact Ring.intCast_zero
    | right j =>
      rw [pad_outside _ _ _ _ (.inl (fresh i))]
      unfold readK HubChart.castMatrix FreePolynomialMatrix.read
      rw [packedPres,Hom.comp_fn,Hom.comp_fn,unpack_gen_right]
      have eq : P.stable.F (0,gen j)=(0,gen j) := by
        change (P.F 0,gen j)=(0,gen j);rw [P.F.zero]
      rw [eq]
      simp only [packPair,packAt,Fin.addCases_right,gen_coeff,HubChart.castLabel]
      unfold I identity
      have e : Fin.natAdd d i=Fin.natAdd d j ↔ i=j := by
        constructor
        · intro z; apply Fin.ext; have t := congrArg Fin.val z; change d+i.val=d+j.val at t; omega
        · intro z; rw [z]
      rw [show (if Fin.natAdd d i = Fin.natAdd d j then unit K else fun _=>0) n = (if i=j then unit K else fun _=>0) n from by simp only [e]]
      by_cases h : i=j <;> by_cases q : n=0 <;> simp [h,q,SeriesInverse.unit,Ring.intCast_zero,Ring.intCast_one]

#print axioms stable_read
end SFTDimension.PackedIdentityShape

namespace SFTDimension.PackedIdentityShape
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant ActiveBoard
open AnalyticStableTrack PaidTraceEmbedding Rectangle
open Whitehead PresentationModel Precision Stream Interpolate StreamBalancedEndpoint FreePolynomialMatrix
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
 {d b : Nat} {W : Space}

theorem append_pad (A : M K d) : appendSlot A=pad Fin.castSucc A := by
  classical
  have inj : Function.Injective (Fin.castSucc : Fin d→Fin (d+1)) :=
    fun i j e=>Fin.ext (congrArg (fun z : Fin (d+1)=>z.val) e)
  have last : ¬∃ j : Fin d, j.castSucc=Fin.last d := by
    rintro ⟨j,e⟩
    have q:=congrArg Fin.val e
    change j.val=d at q
    omega
  funext i j
  cases i using Fin.lastCases with
  | last =>
    cases j using Fin.lastCases with
    | last => rw [appendSlot_ll,pad_outside _ _ _ _ (.inl last)]
              simp [I,identity]
    | cast j =>
      rw [appendSlot_lc,pad_outside _ _ _ _ (.inl last)]
      unfold I identity
      exact (if_neg (show Fin.last d≠j.castSucc from fun e=>last ⟨j,e.symm⟩)).symm
  | cast i =>
    cases j using Fin.lastCases with
    | last =>
      rw [appendSlot_cl,pad_outside _ _ _ _ (.inr last)]
      unfold I identity
      exact (if_neg (show i.castSucc≠Fin.last d from fun e=>last ⟨i,e⟩)).symm
    | cast j => rw [appendSlot_cc,pad_inside _ inj]

theorem append_pad_old (A : M K d) (le : d≤b) :
    appendSlot (pad (inc le) A)=pad (inc (show d≤b+1 from by omega)) A := by
  rw [append_pad,pad_trans (inc le) Fin.castSucc (RankTiling.inc_inj le)
    (fun _ _ e=>Fin.ext (congrArg (fun z : Fin (b+1)=>z.val) e))]
  rfl

theorem packed_pad_old (A : M K d) (le : d≤b) :
    pad (Fin.castAdd b) (pad (inc le) A)=pad (inc (show d≤b+b from by omega)) A := by
  rw [pad_trans (inc le) (Fin.castAdd b) (RankTiling.inc_inj le)
    (fun _ _ e=>Fin.ext (congrArg (fun z : Fin (b+b)=>z.val) e))]
  rfl

theorem stable_read_old (P : Presentation (Stream.M b) W) (A : M K d) (le : d≤b)
    (eq : readK (K:=K) P.F=pad (inc le) A) :
    readK (K:=K) (packedPres (d:=b) (e:=b) P.stable).F =
      pad (inc (show d≤b+b from by omega)) A := by
  rw [stable_read,eq,packed_pad_old]

#print axioms append_pad
#print axioms stable_read_old
end SFTDimension.PackedIdentityShape
