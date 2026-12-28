import SFTDimension.FlexJump
import SFTDimension.FlexCutEndpoint

/-! Exact coverage of the marked graph and elimination of AllAtlases
from the primitive-input program. No scalar hypotheses for completeness. -/
namespace SFTDimension.ClockTrace.Flex.Frame
open Lean.Grind Semiring OrderGraph OrderGraph.RationalCoordinate
open OrderGraph.FibreOperations OrderGraph.LocalizedCornerReadout
open OrderGraph.CoordinateClearance Signed FilteredRadical ShortLayer
open OrderGraph.Normalization (zero plus scale minus)
variable {n m K : Nat} {T : Setup n} {a : RingQ T} {p q s : Node m (count T)}
local notation "E" => End.encoding m
variable {A B : Lat m} {g h : Gauge m} {F G : U (End m)}
variable {u : Arrow (End.encoding m) p q} {v : Arrow (End.encoding m) p s}

theorem moving_flags (L : Frame T a p) (ha : used v A) (k : 0<K) :
    MovingFlags (T:=T) p K A := by
  intro D b pd pb g h u w
  obtain ⟨R,cap,enough⟩ := L.common_radius ha g h b
  have clear := L.used_clear ha 1
  simp only [one_eval] at clear
  obtain ⟨l,_,mem,box⟩ := blend_box u.proper w.proper clear R
  let P : EndPath m := fun t lo hi=>L.normalizer (blend g h t lo hi) b l
  refine ⟨R,P,by have := Rat.natCast_pos.mpr pb; grind,?_,?_,?_,?_⟩
  · exact cutSum_lip (rate g h b) L.hull_proj (fun _=>False) 0 (b:Rat)⁻¹ l (rate_lip g h b pb)
  · intro t lo hi
    let r := rate g h b t
    exact ⟨cut_commute (a₁:=r) _ L.hull_time (fun _=>False) 0 (b:Rat)⁻¹ l,
      fun i=>cut_commute (a₁:=r) _ (fun Q=>L.hull_mark Q i) (fun _=>False) 0 (b:Rat)⁻¹ l,
      L.calibrate ha k pd pb (u.blend_ready w t lo hi) cap (enough t lo hi) mem (box t lo hi)⟩
  · intro x hx small
    have e : (blend g h 0 (by decide) (by decide)).len x≤(b:Rat) := by rwa [blend_start]
    exact cut_endpoint L pb x (fun ne=>box _ _ _ x hx ne (Rat.le_trans e cap)) e
  · intro x hx small
    have e : (blend g h 1 (by decide) (by decide)).len x≤(b:Rat) := by rwa [blend_end]
    exact cut_endpoint L pb x (fun ne=>box _ _ _ x hx ne (Rat.le_trans e cap)) e

theorem exact_coverage (L : Frame T a p) (q : Node m (count T)) :
    L.Covers (atlasBound p q) q :=
  L.cover_of_normalize fun d _ _ ha=>
    ((L.moving_flags ha (K:=2+weight p+weight q) (by omega)).path d (by omega)
      (L.used_closed ha)).normalize
end SFTDimension.ClockTrace.Flex.Frame
