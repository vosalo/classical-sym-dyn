import SFTDimension.LocalizedCornerReadout

/-! 26 December 2026.
One common numerator delay iff preservation of the actual localized
coordinate lattice. The clock need not be invertible for this lemma.
All choices of finite common exponent are proof-only. -/
namespace SFTDimension.OrderGraph.CoordinateClearance
open Lean.Grind Semiring Signed
open FibreOperations RationalCoordinate LocalizedCornerReadout
variable {n r : Nat}
local notation "E" => End.encoding n

def Ordinary (x : VecQ n) := ∃ z : Vec n, x=End.castVec z

def Local (p : Node n r) (x : VecQ n) :=
  ∃ k : Nat, Ordinary ((((E).time p)^k) x)

theorem one_eval (x : VecQ n) : (1:End n) x=x := End.scalar_one x

theorem integral_preserves {F : End n} (h : (E).IntEntry F)
    {x : VecQ n} (hx : Ordinary x) : Ordinary (F x) := by
  obtain ⟨A,rfl⟩:=h
  obtain ⟨z,rfl⟩:=hx
  exact ⟨A z,End.integral_eval A z⟩

theorem ordinary_stage (p : Node n r) {x : VecQ n} {k l : Nat}
    (h : Ordinary ((((E).time p)^k) x)) (e : k≤l) :
    Ordinary ((((E).time p)^l) x) := by
  have t:=integral_preserves (time_power p (l-k)) h
  change Ordinary (((((E).time p)^(l-k))*(((E).time p)^k)) x) at t
  rwa [←pow_add,show l-k+k=l by omega] at t

theorem basis_local (p : Node n r) (i : Fin n) : Local p (End.basis i) := by
  exact ⟨0,unitVec i,by rw [pow_zero,one_eval,End.cast_basis]⟩

/-- Common clearance for the set of all finitely many basis vectors. -/
private theorem common (q : Node n r) (F : End n) (l : List (Fin n))
    (h : ∀ i∈l, Local q (F (End.basis i))) :
    ∃ k : Nat, ∀ i∈l, Ordinary ((((E).time q)^k) (F (End.basis i))) := by
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons i l ih =>
    obtain ⟨k,hk⟩:=h i List.mem_cons_self
    obtain ⟨j,hj⟩:=ih (fun u hu=>h u (List.mem_cons_of_mem _ hu))
    refine ⟨max k j,?_⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl|hb
    · exact ordinary_stage q hk (Nat.le_max_left ..)
    · exact ordinary_stage q (hj b hb) (Nat.le_max_right ..)

/-- An integral operator is exactly one taking ordinary basis vectors
to ordinary vectors. The returned integer matrix is the finite floor
table, not a basis selected by choice. -/
theorem integral_basis_iff (F : End n) :
    (E).IntEntry F ↔ ∀ i, Ordinary (F (End.basis i)) := by
  constructor
  · intro h i
    apply integral_preserves h
    exact ⟨unitVec i,(End.cast_basis i).symm⟩
  · intro h
    refine ⟨End.floorRows F,?_⟩
    apply End.eq_basis; intro i j
    obtain ⟨z,hz⟩:=h i
    change F (End.basis i)=End.castVec z at hz
    have e : F.entry i j=(z j:Rat) := congrFun hz j
    dsimp only [End.encoding]
    rw [End.integral_entry,End.floorRows,ZMat.entry_ofRows,e,End.floor_cast]

theorem clear_iff_maps {p q : Node n r} (F : End n)
    (h : F*(E).time p=(E).time q*F) :
    (E).Clear q F ↔ ∀ x, Local p x→Local q (F x) := by
  constructor
  · rintro ⟨l,hl⟩ x ⟨k,hk⟩
    have t:=integral_preserves hl hk
    have e : (((E).time q)^l*F)*((E).time p)^k=((E).time q)^(l+k)*F := by
      rw [mul_assoc,inter_pow h k,←mul_assoc,←pow_add]
    -- Explicit evaluation order: ((time_q^l * F)*time_p^k)(x).
    have t' : Ordinary (((((E).time q)^l*F)*((E).time p)^k) x) := t
    rw [e] at t'
    exact ⟨l+k,t'⟩
  · intro h
    obtain ⟨k,hk⟩:=common q F (List.finRange n)
      (fun i _=>h _ (basis_local p i))
    refine ⟨k,(integral_basis_iff _).2 ?_⟩
    intro i
    exact hk i (List.mem_finRange _)

#print axioms integral_basis_iff
#print axioms clear_iff_maps
end SFTDimension.OrderGraph.CoordinateClearance
