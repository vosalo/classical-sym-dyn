import SFTDimension.ClockUniform

/-! The precise residual geometric task for the primitive-input program.
All finite graph and lattice size estimates have been removed from it. -/
namespace SFTDimension.ClockTrace.Frame
open Lean.Grind Semiring OrderGraph OrderGraph.RationalCoordinate
open OrderGraph.FibreOperations OrderGraph.LocalizedCornerReadout
open OrderGraph.CoordinateClearance Signed FilteredRadical ShortLayer
open OrderGraph.Normalization (zero plus scale minus)
variable {n m K : Nat} {T : End n} {a : RingQ T} {p q s : Node m (count T)}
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

end SFTDimension.ClockTrace.Frame

namespace SFTDimension.ClockTrace
open Lean.Grind Semiring OrderGraph OrderGraph.RationalCoordinate Signed
variable {d e : Nat} {X : Mat d d} {Y : Mat e e}

def sourceSimple (X : Mat d d) (Y : Mat e e) :=
  let P := sourceSide X Y
  Frame.Simple (End.integralMap (diag (integral X) (integral Y))) (P.bundle _ rfl).1

def flags (X : Mat d d) (Y : Mat e e) :=
  let P := sourceSide X Y
  let Q := targetSide X Y
  ∀ eq : Q.ideal.rank=P.ideal.rank, (P.bundle _ rfl).2.Remaining (Q.bundle _ eq).1

theorem flags_atlas (z : flags X Y) : Atlas X Y := by
  intro eq
  exact Frame.coverage _ (z eq)

theorem simple_atlas (s : sourceSimple X Y) : Atlas X Y := by
  apply flags_atlas
  intro _ _ no
  exact (no s).elim

theorem low_atlas (d : (sourceSide X Y).ideal.rank ≤ 1) : Atlas X Y :=
  simple_atlas (Frame.simple_low _ _ d)

theorem simple_complete (px : Primitive X) (py : Primitive Y) (s : sourceSimple X Y)
    (c : Topology.Conjugate X Y) : run X Y = some true := by
  rw [run_on px py,complete px py (simple_atlas s) c]

theorem simple_compatible (px : Primitive X) (py : Primitive Y) (s : sourceSimple X Y) :
    run X Y = some true ↔ ∃ U : Iso X Y, Compatible U := by
  rw [run_on px py,Option.some.injEq,compatible px py (simple_atlas s)]

def AllFlags := ∀ {i j : Nat} (A : Mat i i) (B : Mat j j), Primitive A → Primitive B → flags A B

theorem all_atlases (z : AllFlags) : AllAtlases :=
  fun A B x y=>flags_atlas (z A B x y)

def flagsLimit (z : AllFlags) : LagModulus.Limit := limit (all_atlases z)

open Std AnalyticMatrix PerronRawFactors PreparedActualExistence
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]

theorem simple_conjugacy (arch : Arch K) (compact : ConeAttainment K) (factorization : FiniteFactorization K)
    (px : Primitive X) (py : Primitive Y) (s : sourceSimple X Y) :
    run X Y=some true ↔ Topology.Conjugate X Y := by
  rw [run_on px py,Option.some.injEq,conjugacy arch compact factorization px py (simple_atlas s)]

#print axioms simple_complete
#print axioms simple_compatible
#print axioms all_atlases
end SFTDimension.ClockTrace
