import SFTDimension.SignedDecision
import SFTDimension.SignedCharacter

/-! Equivalence of the signed-walk and isomorphism formulations of the
remaining decision inputs. In particular signs can be tested using any
signed walk representing the isomorphism, independent of all choices. -/
namespace SFTDimension.Signed
open OrbitCount FiniteImage
variable {d e : Nat} {A : Mat d d} {B : Mat e e} {cs : List Coset}

theorem Representative.read (t : Representative A B) (i : Nat) (hi : 0 < i) :
    t.path.value i = chi t.iso i := (chi_read t.iso t.path t.rep hi).symm

theorem Representative.test_iff (t : Representative A B) :
    Feasible (count A) t.path.value ↔ Feasible (count A) (chi t.iso) := by
  constructor
  · rintro ⟨b,hb,h⟩
    exact ⟨b,hb,fun i hi z => (t.read i (by omega)).symm.trans (h i hi z)⟩
  · rintro ⟨b,hb,h⟩
    exact ⟨b,hb,fun i hi z => (t.read i (by omega)).trans (h i hi z)⟩

theorem Representative.agrees_iff (t : Representative A B) (C : Coset) (w : List Coset.Letter) :
    Agrees (counts A) (count A) C w t.path.value ↔
      Agrees (counts A) (count A) C w (chi t.iso) := by
  constructor
  · exact fun h i hi hu z => (h i hi hu z).trans (t.read i (by omega))
  · exact fun h i hi hu z => (h i hi hu z).trans (t.read i (by omega)).symm

theorem image_iff_arithmetic :
    Image A B cs ↔ Unmarked.Arithmetic (chi (A:=A) (B:=B)) cs := by
  constructor
  · intro h
    constructor
    · intro C hC w hw
      obtain ⟨t,a⟩ := h.real C hC w hw
      exact ⟨t.iso,(t.agrees_iff _ _).mp a⟩
    · intro U
      obtain ⟨t,rfl⟩ := representative_exists U
      obtain ⟨C,hC,w,hw,a⟩ := h.all t
      exact ⟨C,hC,w,hw,(t.agrees_iff _ _).mp a⟩
  · intro h
    constructor
    · intro C hC w hw
      obtain ⟨U,a⟩ := h.real C hC w hw
      obtain ⟨t,rfl⟩ := representative_exists U
      exact ⟨t,(t.agrees_iff _ _).mpr a⟩
    · intro t
      obtain ⟨C,hC,w,hw,a⟩ := h.all t.iso
      exact ⟨C,hC,w,hw,(t.agrees_iff _ _).mpr a⟩

theorem descent_iff :
    Descent A B ↔ ∀ U : Iso A B, Path A B U.act ↔ Feasible (count A) (chi U) := by
  constructor
  · intro h U
    refine ⟨fun p => Decision.feasible_of_match (necessity A B U p),?_⟩
    obtain ⟨t,rfl⟩ := representative_exists U
    exact fun g => (path_iff_product t.rep).mpr (h t (t.test_iff.mpr g))
  · exact fun h t g => (path_iff_product t.rep).mp ((h t.iso).mpr (t.test_iff.mp g))

theorem prescribed_iff (h : Descent A B) (U : Iso A B) :
    Path A B U.act ↔ PeriodicMatch (count A) (chi U) :=
  ⟨necessity A B U,fun p => (descent_iff.mp h U).mpr (Decision.feasible_of_match p)⟩

theorem rejected_character (ha : Primitive A) (hb : Primitive B)
    (arith : Unmarked.Arithmetic (chi (A:=A) (B:=B)) cs)
    (h : Unmarked.test A B cs = false) : ¬ Topology.Conjugate A B := by
  intro p
  have yes := Unmarked.necessary ha hb arith (necessity A B) p
  rw [h] at yes
  contradiction

end SFTDimension.Signed
