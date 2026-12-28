import SFTDimension.RectPhysicalPairFactors

/-! A pair-supported model perturbation transports through the actual
chart using only twin anchor differences, never the whole distributor. -/
namespace SFTDimension.HubChart
open Lean.Grind Semiring Std SeriesInverse SeriesDeterminant AnalyticMatrix AnalyticSpare
open IntegralRounding (sum_zero sum_pick magnitude power_nonneg)
open AnalyticSpareBounds Rectangle Rectangle.Positive
open SeriesBlockComparison (Rect rmul rsub radd rneg rz rmul_assoc entry_bound_of_norm)
open CoreComparisonBounds (RNorm rnorm_mul rnorm_add rnorm_sub rnorm_mono rnorm_neg)
open PairCorrectionRoute (InPair Supported)
attribute [local instance] Semiring.natCast Ring.intCast
variable {d : Nat}
local infixl:70 " ⊙ " => SeriesDeterminant.compose
local infixl:65 " +ₘ " => AnalyticMatrix.add
local infixl:65 " -ₘ " => AnalyticMatrix.sub

namespace ProtectedHub
variable {L : CopyLayout d} {T : Twins L} {V : M Int d} (H : ProtectedHub L T V)

theorem frame_add (A E : M Int d) : H.frame (A +ₘ E)=H.frame A +ₘ H.frame E := by
  unfold frame; rw [mul_add_right,mul_add_left]
theorem frame_sub (A E : M Int d) : H.frame (A -ₘ E)=H.frame A -ₘ H.frame E := by
  unfold frame; rw [mul_sub_right,mul_sub_left]

theorem frame_twin_entry {i j : Fin d} (hi : T.slots i=true) (hj : T.slots j=true) (x : Nat→Int) :
    H.frame (sparse i j x)=rmul (rmul (colDiff I i T.a) (scalar x)) (rowDiff I j T.b) := by
  unfold frame
  rw [outer_identity,right_outer,mul_col,right_id,H.twin_left_col hi,left_outer,mul_row,left_id,H.twin_rightInv_row hj]

theorem pair_four {p q : Fin d} (ne : p≠q) {E : M Int d} (e : Supported p q E) :
    E = (sparse p p (E p p) +ₘ sparse p q (E p q)) +ₘ
          (sparse q p (E q p) +ₘ sparse q q (E q q)) := by
  funext i j n
  by_cases ip : i=p
  · subst i
    by_cases jp : j=p
    · subst j; simp [sparse,add,ne]
    · by_cases jq : j=q
      · subst j; simp [sparse,add,ne,Ne.symm ne]
      · rw [e p j (Or.inr (by simp [InPair,jp,jq]))]; simp [sparse,add,jp,jq,ne]
  · by_cases iq : i=q
    · subst i
      by_cases jp : j=p
      · subst j; simp [sparse,add,ne,Ne.symm ne]
      · by_cases jq : j=q
        · subst j; simp [sparse,add,Ne.symm ne]
        · rw [e q j (Or.inr (by simp [InPair,jp,jq]))]; simp [sparse,add,jp,jq,Ne.symm ne]
    · rw [e i j (Or.inl (by simp [InPair,ip,iq]))]; simp [sparse,add,ip,iq]

variable {p q : Fin d} {P : Fin d→Prop} {r e : Rat}

theorem pair_frame_error (rp : 0≤r) (ep : 0≤e) (ne : p≠q)
    (hp : T.slots p=true) (hq : T.slots q=true)
    (cop : ∀ i, L.old i=false→P i) (E : M Int d)
    (supp : Supported p q E) (massE : NormBound r e (castMatrix (K:=Rat) E)) :
    BoardSupported P (H.frame E) ∧ NormBound r (16*e) (castMatrix (K:=Rat) (H.frame E)) := by
  have entry (i j : Fin d) (hi : T.slots i=true) (hj : T.slots j=true) :
      BoardSupported P (H.frame (sparse i j (E i j))) ∧
      NormBound r (4*e) (castMatrix (K:=Rat) (H.frame (sparse i j (E i j)))) := by
    rw [H.frame_twin_entry hi hj]
    have c := twin_col_bound (T:=T) rp cop hi
    have rr := twin_row_bound (T:=T) rp cop hj
    refine ⟨outer_support c.1 rr.1 _,?_⟩
    have z := outer_mass_int rp ep (by grind : (0:Rat)≤1+1) c.2 rr.2
      (fun n=>entry_bound_of_norm rp massE n i j)
    exact norm_mono z (by grind)
  have a := entry p p hp hp
  have b := entry p q hp hq
  have c := entry q p hq hp
  have d := entry q q hq hq
  rw [pair_four ne supp,H.frame_add,H.frame_add,H.frame_add]
  refine ⟨board_add P (board_add P a.1 b.1) (board_add P c.1 d.1),?_⟩
  simp only [cast_add]
  exact norm_mono (norm_add rp (norm_add rp a.2 b.2) (norm_add rp c.2 d.2)) (by grind)

/-- The support and mass statements supplied by PairCorrectionRoute are
already enough over the integers: no additional chart hypothesis. -/
theorem pair_frame_diff (rp : 0≤r) (ep : 0≤e) (ne : p≠q)
    (hp : T.slots p=true) (hq : T.slots q=true)
    (cop : ∀ i, L.old i=false→P i) (X Z : M Int d)
    (supp : Supported p q (castMatrix (K:=Rat) (Z -ₘ X)))
    (massE : NormBound r e (castMatrix (K:=Rat) (Z -ₘ X))) :
    BoardSupported P (H.frame Z -ₘ H.frame X) ∧
      NormBound r (16*e) (castMatrix (K:=Rat) (H.frame Z -ₘ H.frame X)) := by
  rw [←H.frame_sub]
  apply H.pair_frame_error rp ep ne hp hq cop _ _ massE
  intro i j out
  funext n
  apply Rat.intCast_inj.mp
  exact congrFun (supp i j out) n

end ProtectedHub
end SFTDimension.HubChart
