import SFTDimension.EmbeddedPeriodicSG

/-!
The finite periodic system of isolated cycle calibration models:
one orbit at every chosen positive length, and no other orbits.
A rotation on each chosen orbit has SG equal to its phase in that
degree; every lower orbit sign is zero. This also computes the
cost after arbitrary phase-origin embeddings in a combined graph.
-/
namespace SFTDimension.Periodic
open Rectangle.Retiming
noncomputable section

def rotorCount (select : Nat→Bool) (j : Nat) : Nat :=
  if select j then 1 else 0

def rotors (select : Nat→Bool) (phase : Nat→Nat) : System (rotorCount select) :=
  fun j=>assemble ⟨id,id,fun _=>rfl,fun _=>rfl⟩ (fun _=>phase j) j

theorem rotors_commutes (select : Nat→Bool) (phase : Nat→Nat) :
    ∀j,Commutes (rotors select phase j) := fun _=>assemble_commutes _ _ _

theorem rotors_sign (select : Nat→Bool) (phase : Nat→Nat) (j : Nat) :
    sign (rotors select phase j)=false := by
  by_cases hn : 0<j
  · have eq : (fun i=>((rotors select phase j).act (atZero hn i)).1)=id := rfl
    unfold sign
    rw [dif_pos hn,eq]
    unfold oddSign
    have e : extend (fun i : Fin (rotorCount select j)=>i.val)=id :=
      funext fun _=>by simp [extend]
    change decide (inversions (extend (fun i : Fin (rotorCount select j)=>i.val))
      (rotorCount select j)%2=1)=false
    rw [e,inversions_id]; rfl
  · simp [sign,hn]

theorem rotors_cost (select : Nat→Bool) (phase : Nat→Nat) {n : Nat}
    (hn : 0<n) :
    sg (rotors select phase) n=if select n then phase n%n else 0 := by
  unfold sg
  rw [show (fun j=>sign (rotors select phase j))=(fun _=>false) from funext (rotors_sign select phase),
    carry_zero,offset]
  simp only [Bool.false_eq_true,if_false,Nat.add_zero]
  unfold gyration phaseSum
  rw [dif_pos hn]
  cases h : select n
  · simp only [rotorCount,h]
    rfl
  · simp only [rotorCount,h,if_true,sumFirst,extend]
    rw [dif_pos (by decide : 0<1),Nat.zero_add]
    change ((0+phase n)%n)%n%n=phase n%n
    simp

/-- Adding the actual isolated-cycle rotations by a commuting
embedding does not require the signed path itself to split by
components. Only the finite periodic permutation splits. -/
theorem rotor_extension_read {A : Nat→Nat} (select : Nat→Bool) (phase : Nat→Nat)
    (f : Inclusion (rotorCount select) A) (inj : ∀j,Function.Injective (f j))
    (comm : ∀ j x,f j (step x)=step (f j x)) (zero : rotorCount select 0≤A 0)
    (u : System A) {n : Nat} (hn : 0<n)
    (inside : ∀j,0<j→j≤n→∀x,(u j).act (f j x)=f j ((rotors select phase j).act x))
    (outside : ∀j,0<j→j≤n→∀y,(∀ x,f j x≠y)→(u j).act y=y) :
    sg u n=if select n then phase n%n else 0 := by
  rw [extension_sg f inj comm zero (rotors select phase) (rotors_commutes select phase) u hn inside outside,
    rotors_cost select phase hn]

#print axioms rotors_cost
#print axioms rotor_extension_read
end
end SFTDimension.Periodic
