import SFTDimension.RecurPhase

/-! Inclusion and restriction of the phase-zero vertices of an irreducible matrix. -/
namespace SFTDimension.Shear.Recur
open Bridge Signed Bipartite BridgeTransport
variable {d : Nat} {P : Mat d d}

def clock (h : Cyclic.Irreducible P) : Layers P h.period :=
  ⟨h.positive,h.color,h.small,h.advances⟩

def inc (h : Cyclic.Irreducible P) : Mat h.vertices.length d :=
  Mat.fromRows (fun i => unitVec (h.vertex i)) (by
    intro i j
    simp only [unitVec]
    split <;> decide)

def cutback (h : Cyclic.Irreducible P) : Mat d h.vertices.length where
  act x i := x (h.vertex i)
  add _ _ _ := rfl
  pos _ hx i := hx (h.vertex i)

theorem inc_unit (h : Cyclic.Irreducible P) (i) :
    inc h (unitVec i) = unitVec (h.vertex i) := by
  rw [inc,Mat.fromRows_unit]

theorem cutback_unit (h : Cyclic.Irreducible P) (i) :
    cutback h (unitVec (h.vertex i)) = unitVec i := by
  funext j
  have eq : h.vertex i = h.vertex j ↔ i = j := ⟨fun e => h.vertex_injective e,congrArg h.vertex⟩
  simp [cutback,unitVec,eq]

theorem inc_cutback (h : Cyclic.Irreducible P) :
    (inc h).thenM (cutback h) = Mat.id h.vertices.length := by
  apply Mat.ext
  apply funext
  apply Mat.by_rows
  intro i
  change cutback h (inc h (unitVec i)) = unitVec i
  rw [inc_unit,cutback_unit]

theorem gate_eq (h : Cyclic.Irreducible P) :
    (cutback h).thenM (inc h) = gate (clock h) 0 := by
  apply Mat.ext
  apply funext
  apply Mat.by_rows
  intro i
  change inc h (cutback h (unitVec i)) = project _ true (unitVec i)
  rw [project_unit]
  by_cases a : h.color i = 0
  · obtain ⟨j,rfl⟩ := (h.vertex_iff i).mpr a
    rw [cutback_unit,inc_unit]
    simp [clock,a]
  · have z : cutback h (unitVec i) = fun _ => 0 := by
      funext j
      have ne : i ≠ h.vertex j := fun e => a ((h.vertex_iff i).mp ⟨j,e.symm⟩)
      simp [cutback,unitVec,ne]
    rw [z,Mat.zero]
    simp [clock,a]

theorem return_eq (h : Cyclic.Irreducible P) :
    ((inc h).thenM (P.pow h.period)).thenM (cutback h) = h.matrix := by
  apply BridgeTransport.mult_ext
  intro i j
  rw [h.entry]
  change ((P.pow h.period) (inc h (unitVec i)) (h.vertex j)).toNat = _
  rw [inc_unit]
  rfl

private theorem comm (h : Cyclic.Irreducible P) :
    ((cutback h).thenM (inc h)).thenM (P.pow h.period) =
      (P.pow h.period).thenM ((cutback h).thenM (inc h)) := by
  rw [gate_eq,gate_power,gate_period]

theorem inc_comm (h : Cyclic.Irreducible P) :
    h.matrix.thenM (inc h) = (inc h).thenM (P.pow h.period) := by
  rw [←return_eq h]
  change (inc h).thenM ((P.pow h.period).thenM ((cutback h).thenM (inc h))) = _
  rw [←comm h]
  change ((inc h).thenM (cutback h)).thenM ((inc h).thenM (P.pow h.period)) = _
  rw [inc_cutback,id_times]

theorem cutback_comm (h : Cyclic.Irreducible P) :
    (P.pow h.period).thenM (cutback h) = (cutback h).thenM h.matrix := by
  rw [←return_eq h]
  change _ = (((cutback h).thenM (inc h)).thenM (P.pow h.period)).thenM (cutback h)
  rw [comm h]
  change _ = ((P.pow h.period).thenM (cutback h)).thenM ((inc h).thenM (cutback h))
  rw [inc_cutback,times_id]

#print axioms inc_unit
#print axioms inc_comm
#print axioms cutback_comm
#print axioms gate_eq
end SFTDimension.Shear.Recur
