import SFTDimension.FlexHull

/-! A common search box for all interpolated flags. Only one full
rational frame inside the lattice is needed to bound every next jump. -/
namespace SFTDimension.ClockTrace.Flex.Frame
open Lean.Grind Semiring OrderGraph OrderGraph.RationalCoordinate
open OrderGraph.FibreOperations OrderGraph.CoordinateClearance FilteredRadical
open OrderGraph.Normalization (zero)
variable {n m : Nat} {T : Setup n} {a : RingQ T} {p q : Node m (count T)}

private theorem radii_bound (b : Nat) (g h : Gauge m) (l : List (VecQ m)) :
    ∃ R : Rat, (b:Rat)≤R ∧ ∀ x∈l, g.len x ≤ R ∧ h.len x ≤ R := by
  induction l with
  | nil => exact ⟨_,Std.le_refl _,by simp⟩
  | cons y l ih =>
    obtain ⟨R,hR,d⟩ := ih
    refine ⟨max R (max (g.len y) (h.len y)),by grind,?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl|e
    · grind
    · have := d x e; grind

theorem common_radius (L : Frame T a p) {A : Lat m} {v : Arrow (End.encoding m) p q}
    (ha : used v A) (g h : Gauge m) (b : Nat) :
    ∃ R : Rat, (b:Rat)≤R ∧ ∀ t lo hi, ∀ W : Lat m,
      Normalization.Space W → (∃ x, ¬ W x) →
      ∃ x,A x ∧ ¬W x ∧ (blend g h t lo hi).len x ≤ R := by
  obtain ⟨F,z⟩ := L.used_full ha
  let f (i : Fin m) := F.val (End.basis i)
  obtain ⟨R,hR,d⟩ := radii_bound b g h ((List.finRange m).map f)
  refine ⟨R,hR,?_⟩
  rintro t lo hi W hw ⟨y,hy⟩
  have ex : ∃ i, ¬W (f i) := by
    apply Classical.byContradiction
    intro none
    exact hy (space_axes hw F⁻¹ (fun i=>Classical.byContradiction (fun e=>none ⟨i,e⟩)) y)
  obtain ⟨i,wi⟩ := ex
  have le := d (f i) (List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩)
  have e := mix_mono lo hi le.1 le.2
  rw [mix_diag] at e
  exact ⟨f i,z _ ⟨unitVec i,(End.cast_basis i).symm⟩,wi,e⟩

private theorem list_best (P : Lat m) (g : Gauge m) (l : List (VecQ m))
    {x : VecQ m} (hx : P x) :
    ∃ z, P z ∧ g.len z ≤ g.len x ∧ ∀ y∈l, P y→g.len z ≤ g.len y := by
  induction l with
  | nil => exact ⟨x,hx,Std.le_refl _,by simp⟩
  | cons y l ih =>
    obtain ⟨z,hz,d,e⟩ := ih
    by_cases b : P y ∧ g.len y < g.len z
    · refine ⟨y,b.1,Rat.le_trans (Rat.le_of_lt b.2) d,?_⟩
      intro w hw pw
      rcases List.mem_cons.mp hw with rfl|m
      · exact Std.le_refl _
      · exact Rat.le_trans (Rat.le_of_lt b.2) (e w m pw)
    · refine ⟨z,hz,d,?_⟩
      intro w hw pw
      rcases List.mem_cons.mp hw with rfl|m
      · grind
      · exact e w m pw

theorem next_radius {A W : Lat m} {g : Gauge m} {R : Rat} {l : List (VecQ m)}
    (hw : Normalization.Space W) (ex : ∃ x,A x ∧ ¬W x ∧ g.len x ≤ R)
    (box : ∀ x, A x→x≠zero→g.len x ≤ R → x∈l) :
    ∃ x, A x ∧ ¬W x ∧ g.len x≤R ∧ ∀ y,A y→¬W y→g.len x ≤ g.len y := by
  obtain ⟨x,hx,nx,le⟩ := ex
  obtain ⟨z,⟨hz,nz⟩,d,e⟩ := list_best (fun y=>A y ∧ ¬ W y) g l (x:=x) ⟨hx,nx⟩
  have r := Rat.le_trans d le
  refine ⟨z,hz,nz,r,?_⟩
  intro y hy ny
  rcases Std.le_total (a:=g.len y) (b:=R) with t|t
  · exact e y (box y hy (fun eq=>ny (eq ▸ hw.zero)) t) ⟨hy,ny⟩
  · exact Rat.le_trans r t

#print axioms common_radius
#print axioms next_radius
end SFTDimension.ClockTrace.Flex.Frame
