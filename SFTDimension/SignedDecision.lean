import SFTDimension.SignedLift
import SFTDimension.MoveComplete

/-!
The rows here belong to concrete signed walks, which retain their
representatives and inverse-time delays. This formulation avoids any
hypothesis about path independence in the unmarked decision reduction.
-/
namespace SFTDimension.Signed
open Decision Relative FiniteImage OrbitCount
variable {d e : Nat} {A : Mat d d} {B : Mat e e}

structure Representative (A : Mat d d) (B : Mat e e) where
  iso : Iso A B
  R : Mat d e
  k : Nat
  rep : Represents iso.act R k
  path : Walk (integral A) (integral B) (integral R) k

theorem representative_exists (U : Iso A B) : ∃ t : Representative A B, t.iso = U := by
  obtain ⟨R,k,h,⟨w⟩⟩ := lift_iso U
  exact ⟨⟨U,R,k,h,w⟩,rfl⟩

theorem necessary_iso {U : Iso A B} (p : Path A B U.act) :
    ∃ t : Representative A B, t.iso = U ∧ Feasible (count A) t.path.value := by
  obtain ⟨R,k,w,h,m⟩ := necessary p
  exact ⟨⟨U,R,k,h,w⟩,rfl,feasible_of_match m⟩

theorem necessary_pair (c : Topology.Conjugate A B) :
    ∃ t : Representative A B, Feasible (count A) t.path.value := by
  obtain ⟨_,p⟩ := strong_iff_path.mp (AllSFT.conjugate_iff.mp c)
  obtain ⟨t,_,g⟩ := necessary_iso p
  exact ⟨t,g⟩

/-- Both directions are required in order to call a finite image exact.
A single word works at every missing index simultaneously. -/
structure Image (A : Mat d d) (B : Mat e e) (cs : List Coset) : Prop where
  real : ∀ C ∈ cs, ∀ w, w ⊆ C.alphabet → ∃ t : Representative A B,
    Agrees (counts A) (count A) C w t.path.value
  all : ∀ t : Representative A B, ∃ C ∈ cs, ∃ w, w ⊆ C.alphabet ∧
    Agrees (counts A) (count A) C w t.path.value

variable {cs : List Coset}

theorem finite_iff (ha : Primitive A) (large : Unmarked.tiny A ≠ true) (h : Image A B cs) :
    Unmarked.test A B cs = true ↔ ∃ t : Representative A B, Feasible (count A) t.path.value := by
  rw [Unmarked.test,if_neg large,StageCost.run_eq,Table.accept_iff]
  have pre : (FiniteImage.table (counts A) cs).Prefix (count A) := stored _
  constructor
  · rintro ⟨r,hr,yes⟩
    obtain ⟨C,hC,w,hw,rfl⟩ := (mem_rows _).mp hr
    obtain ⟨t,ag⟩ := h.real C hC w hw
    exact ⟨t,Table.feasible_of_test pre (Unmarked.tail ha large cs)
      ((matches_iff pre C w _).mpr ag) yes⟩
  · rintro ⟨t,f⟩
    obtain ⟨C,hC,w,hw,ag⟩ := h.all t
    exact ⟨_,(mem_rows _).mpr ⟨C,hC,w,hw,rfl⟩,
      Table.test_of_feasible pre ((matches_iff pre C w _).mpr ag) f⟩


/-- The order-isomorphism problem drops out as a special case of the
remaining arithmetic problem whenever no index is missing. -/
theorem no_gaps (ha : Primitive A) (large : Unmarked.tiny A ≠ true)
    (h : Image A B cs) (p : TwoVertex.FullSupply A) :
    Unmarked.test A B cs = true ↔ Nonempty (Iso A B) := by
  rw [finite_iff ha large h]
  constructor
  · rintro ⟨t,_⟩
    exact ⟨t.iso⟩
  · rintro ⟨U⟩
    obtain ⟨t,_⟩ := representative_exists U
    exact ⟨t,TwoVertex.feasible p (OrbitCount.covers A) _⟩

/-- The desired positive descent can be phrased entirely in terms
of forward products after padding by a power at the target. -/
def Descent (A : Mat d d) (B : Mat e e) :=
  ∀ t : Representative A B, Feasible (count A) t.path.value →
    ∃ n, Product A B (t.R.thenM (B.pow n))

theorem prescribed (pos : Descent A B) (U : Iso A B) :
    Path A B U.act ↔ ∃ t : Representative A B, t.iso = U ∧ Feasible (count A) t.path.value := by
  refine ⟨necessary_iso,?_⟩
  rintro ⟨t,rfl,h⟩
  exact (path_iff_product t.rep).mpr (pos t h)

theorem sufficient (pos : Descent A B) (t : Representative A B)
    (h : Feasible (count A) t.path.value) : Topology.Conjugate A B :=
  Topology.of_strong ((path_iff_product t.rep).mpr (pos t h)).strong

theorem decide_with (ha : Primitive A) (hb : Primitive B)
    (arith : Image A B cs)
    (positive : ∀ t : Representative A B, Feasible (count A) t.path.value →
      Topology.Conjugate A B) :
    Unmarked.test A B cs = true ↔ Topology.Conjugate A B := by
  by_cases sm : Unmarked.tiny A = true
  · rw [Unmarked.test,if_pos sm,Unmarked.single hb sm,AllSFT.conjugate_iff]
  rw [finite_iff ha sm arith]
  exact ⟨fun ⟨t,h⟩ => positive t h,necessary_pair⟩

theorem correct (ha : Primitive A) (hb : Primitive B)
    (arith : Image A B cs) (pos : Descent A B) :
    Unmarked.test A B cs = true ↔ Topology.Conjugate A B :=
  decide_with ha hb arith (sufficient pos)

end SFTDimension.Signed
