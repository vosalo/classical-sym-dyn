import SFTDimension.FlexUniform

/-! The precise residual geometric task for the primitive-input program.
All finite graph and lattice size estimates have been removed from it. -/
namespace SFTDimension.ClockTrace.Flex.Frame
open Lean.Grind Semiring OrderGraph OrderGraph.RationalCoordinate
open OrderGraph.FibreOperations OrderGraph.LocalizedCornerReadout
open OrderGraph.CoordinateClearance Signed FilteredRadical ShortLayer
open OrderGraph.Normalization (zero plus scale minus)
variable {n m K : Nat} {T : Setup n} {a : RingQ T} {p q s : Node m (count T)}
local notation "E" => End.encoding m
variable {A B : Lat m} {g h : Gauge m} {F G : U (End m)}
variable {u : Arrow (End.encoding m) p q} {v : Arrow (End.encoding m) p s}

def MovingFlags (p : Node m (count T)) (K : Nat) (A : Lat m) :=
  ∀ (D b : Nat), 0<D → 0<b → ∀ g h : Gauge m,
    Ready (T:=T) p K A D g → Ready (T:=T) p K A D h →
    ∃ (R : Rat) (P : EndPath m), 0<R ∧ OperatorLip P ∧
      (∀ t lo hi, let S := P t lo hi
        S*(E).time p=(E).time p*S ∧ (∀ i,S*(E).mark p i=(E).mark p i*S) ∧
        ∃ z : Calibrated A (blend g h t lo hi) S K D b, ∀ i hi,(z.layer i hi).t ≤ R) ∧
      (∀ x,A x→g.len x≤(b:Rat)→P 0 (by decide) (by decide) x=scale (b:Rat)⁻¹ x) ∧
      (∀ x,A x→h.len x≤(b:Rat)→P 1 (by decide) (by decide) x=scale (b:Rat)⁻¹ x)

theorem MovingFlags.path (z : MovingFlags (T:=T) p K A) (d : 0<m) (k : 0<K)
    (l : Super.Closed A) : PathNormalize (T:=T) p K A := by
  intro D b pd pb g h u w
  obtain ⟨R,P,r,lip,cal,start,finish⟩ := z D b pd pb g h u w
  have v := lip.regular (f:=blend g h) (A:=A) (K:=K) (D:=D) (b:=b) r
    (fun t lo hi=>(cal t lo hi).2.2)
  have f := v.blend_comp u.proper w.proper
  have low (H : Gauge m) (x : VecQ m) (hx : H.len x≤(b:Rat)) :
      H.len (scale (b:Rat)⁻¹ x)≤1 := by
    have pos := Rat.natCast_pos.mpr pb
    have e := Rat.le_of_lt (Rat.inv_pos.mpr pos)
    rw [gauge_scale_nonneg H e]
    have t := Rat.mul_le_mul_of_nonneg_left hx e
    rwa [Rat.inv_mul_cancel _ (Rat.ne_of_gt pos)] at t
  refine ⟨_,f,?_,?_,?_⟩
  · intro t lo hi
    obtain ⟨a,j,y,_⟩ := cal t lo hi
    obtain ⟨span,lower⟩ := y.short_lower l d k
    obtain ⟨c,hc,cmp⟩ := f.lower
    exact ⟨⟨⟨c,hc,cmp _ _ _⟩,pre_control (u.blend_ready w t lo hi).control a j,lower⟩,span⟩
  · intro x hx b
    change (blend g h 0 (by decide) (by decide)).len (P 0 (by decide) (by decide) x)≤1
    rw [blend_start,start x hx b]; exact low _ _ b
  · intro x hx b
    change (blend g h 1 (by decide) (by decide)).len (P 1 (by decide) (by decide) x)≤1
    rw [blend_end,finish x hx b]; exact low _ _ b

def Remaining (L : Frame T a p) (q : Node m (count T)) :=
  let _ := L
  1<m → ¬ Simple T p → ∀ v : Arrow E p q, ∀ A, used v A →
    MovingFlags (T:=T) p (2+weight p+weight q) A

theorem coverage (L : Frame T a p) (z : L.Remaining q) :
    L.Covers (atlasBound p q) q := by
  by_cases sim : Simple T p
  · exact L.simple_covers sim q
  have d : 1<m := Nat.lt_of_not_ge (fun e=>sim (simple_low T p e))
  apply L.cover_of_normalize
  intro pos v A h
  exact ((z d sim v A h).path pos (by omega) (L.used_closed h)).normalize

end SFTDimension.ClockTrace.Flex.Frame
