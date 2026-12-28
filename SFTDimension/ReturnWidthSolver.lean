import SFTDimension.ReturnWidthDecision
import SFTDimension.Combine

/-! Any effective bound on the number of different first vertex
return times along one primitive witness yields a decision algorithm.
All quantitative bounds and graph searches downstream are data. -/
namespace SFTDimension.ReturnWidth
variable {d e : Nat} {A : Mat d d} {B : Mat e e}

abbrev Modulus := ∀ {i j : Nat}, Mat i i → Mat j j → Nat

def Enough (f : Modulus) : Prop :=
  ∀ {i j : Nat} (X : Mat i i) (Y : Mat j j), Primitive X → Primitive Y →
    Strong X Y → Route (f X Y) X Y

def solve (f : Modulus) : Combine.Solver :=
  fun {_ _} X Y _ _ => check X Y (f X Y)

theorem correct {f : Modulus} (h : Enough f) : Combine.Correct (solve f) :=
  fun X Y px py => check_iff px py (h X Y px py)

theorem cyclic {f : Modulus} (h : Enough f) (p : Components.Irreducible A)
    (q : Components.Irreducible B) :
    Combine.pair (solve f) A B p q = true ↔ Topology.Conjugate A B :=
  Combine.pair_iff (correct h) p q

theorem nonwandering {f : Modulus} (h : Enough f)
    (p : Components.Antichain A ∨ Components.Antichain B) :
    Combine.reduce (solve f) A B = true ↔ Topology.Conjugate A B :=
  Combine.reduce_iff_either (correct h) p

theorem reject {f : Modulus} (h : Enough f)
    (no : Combine.reduce (solve f) A B = false) : ¬ Topology.Conjugate A B :=
  Combine.reduce_reject (correct h) no

/-- At a failed threshold, every primitive witness must escape that
width. This finite exclusion uses no global modulus. -/
theorem exclusion (pa : Primitive A) (pb : Primitive B) (k : Nat)
    (no : check A B k = false) : ¬ Route k A B :=
  fun w => Bool.noConfusion (no.symm.trans (check_complete pa pb w))

#print axioms correct
#print axioms cyclic
#print axioms nonwandering
#print axioms reject
#print axioms exclusion
end SFTDimension.ReturnWidth
