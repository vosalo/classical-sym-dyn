import SFTDimension.FlexClip
import SFTDimension.FlexPickBasis
import SFTDimension.FlexOrbitSpan

/-! Unconditional bounded graph coverage for a simple marked rational
module. The simplicity premise concerns the source only. -/
namespace SFTDimension.ClockTrace.Flex.Frame
open Lean.Grind Semiring OrderGraph OrderGraph.RationalCoordinate
open OrderGraph.FibreOperations OrderGraph.LocalizedCornerReadout
open OrderGraph.CoordinateClearance Signed FilteredRadical ShortLayer
open OrderGraph.Normalization (zero plus scale minus)
variable {n m K : Nat} {T : Setup n} {a : RingQ T} {p q s : Node m (count T)}
local notation "E" => End.encoding m
variable {A B : Lat m} {g h : Gauge m} {F G : U (End m)}
variable {u : Arrow (End.encoding m) p q} {v : Arrow (End.encoding m) p s}

def Simple (T : Setup n) (p : Node m (count T)) :=
  ∀ W : Lat m, Normalization.Space W →
    (∀ i, Stable ((E).mark p i) W) → (∃ y, W y ∧ y≠zero) → ∀ y, W y

variable (L : Frame T a p)

include L in
theorem clip_span (ha : used v A) (sim : Simple T p) (k : 0<K)
    {b : Nat} {r : Rat} (pr : 0<r) (z : Clip A b g r)
    (ctrl : Controlled (T:=T) p K g) :
    Spanned A K (shrink g r pr) := by
  obtain ⟨x,hx,ne,h⟩ := z.attained
  obtain ⟨F,u⟩ := pick_basis (Orbit (T:=T) p x) (L.orbit_span sim ne)
  have f (y) (hy : Orbit (T:=T) p x y) : A y ∧ g.len y ≤ (K:Rat)*r := by
    rcases hy with rfl|⟨j,rfl⟩
    · have l := Rat.mul_le_mul_of_nonneg_right
        (Rat.natCast_le_natCast.mpr (show 1≤K from k)) (Rat.le_of_lt pr)
      exact ⟨hx,Rat.le_trans h (by simpa using l)⟩
    · exact ⟨L.used_mark ha j x hx,Rat.le_trans (ctrl.mark j x)
        (Rat.mul_le_mul_of_nonneg_left h Rat.natCast_nonneg)⟩
  refine ⟨F,fun i=>(f _ (u i)).1,?_⟩
  intro i
  apply Rat.le_of_mul_le_mul_left _ pr
  rw [recover,Rat.mul_comm r]
  apply Rat.le_trans (f _ (u i)).2
  apply Rat.mul_le_mul_of_nonneg_right _ (Rat.le_of_lt pr)
  apply Rat.natCast_le_natCast.mpr
  simpa only [Nat.one_mul,radius] using
    Nat.mul_le_mul_right K (show 1≤(m+1)^m from Nat.pow_pos (by omega))

include L in
theorem simple_normalize (d : 0<m) (k : 0<K) (ha : used v A) (sim : Simple T p) :
    Normalize (T:=T) p K A := by
  intro D b _ pb g h hg hh
  obtain ⟨r,hr,f,f0,fr,live,near⟩ := chain_gauge hg hh
  have ex (i : Nat) : ∃ t, 0<t ∧ Clip A b (f (min i r)) t := by
    obtain ⟨t,c⟩ := L.clip_exists d ha (live _ (Nat.min_le_right i r)).proper b
    exact ⟨t,c.pos pb,c⟩
  obtain ⟨t,ct⟩ := Classical.axiomOfChoice ex
  have z (i) (hi : i≤r) : Clip A b (f i) (t i) := by
    simpa only [Nat.min_eq_left hi] using (ct i).2
  refine ⟨r,hr,fun i=>shrink (f i) (t i) (ct i).1,?_,?_,?_,?_⟩
  · intro i hi
    exact ⟨(z i hi).ready (ct i).1 (live i hi) pb,
      L.clip_span ha sim k (ct i).1 (z i hi) (live i hi).control⟩
  · intro i hi
    exact clip_close (z i (by omega)) (z (i+1) hi) _ _ (near i hi)
  · intro x _ h; exact (z 0 (Nat.zero_le _)).small _ x (by rwa [f0])
  · intro x _ h; exact (z r (Nat.le_refl _)).small _ x (by rwa [fr])

theorem simple_covers (sim : Simple T p) (q : Node m (count T)) :
    L.Covers (atlasBound p q) q :=
  L.cover_of_normalize fun d _ _ ha=> L.simple_normalize d (by omega) ha sim

theorem simple_low (T : Setup n) (p : Node m (count T)) (d : m≤1) : Simple T p := by
  rintro W hw _ ⟨x,hx,ne⟩ y
  have e : ∃ i, x i≠0 := by
    apply Classical.byContradiction; intro h; apply ne
    funext j; exact Classical.byContradiction (fun u=>h ⟨j,u⟩)
  obtain ⟨i,hi⟩ := e
  have eq : scale (y i / x i) x=y := by
    funext j
    rw [show j=i by apply Fin.ext; omega]
    exact Rat.div_mul_cancel hi
  rw [←eq]; exact hw.mul _ hx

#print axioms simple_covers
end SFTDimension.ClockTrace.Flex.Frame
