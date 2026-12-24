import SFTDimension.SignedEffective
import SFTDimension.SignedCriterion
import SFTDimension.FullRange

/-! No path, cost data or proof parameter is input to screen.
The answer "some true" means compatibility on periodic orbit labels.
Extension to the shift is a separate assertion. -/
namespace SFTDimension.Signed.Effective
open OrbitCount
variable {d e k l : Nat} {X : Mat d d} {Y : Mat e e} {P : Mat d e} {Q : Mat e d}

theorem integral_iff {n : Nat} :
    IntegralSE (integral X) (integral Y) (integral P) (integral Q) n ↔ SE X Y P Q n := by
  refine ⟨fun h => ⟨h.forward,h.backward,?_,?_⟩,of_positive⟩
  · have g := h.rs; rw [ZMat.iter_integral] at g; exact g
  · have g := h.sr; rw [ZMat.iter_integral] at g; exact g

instance ordinary {n : Nat} : Decidable (SE X Y P Q n) :=
  decidable_of_iff _ integral_iff

theorem exact (h : SE X Y P Q (k+l)) (x : Primitive X) (y : Primitive Y) :
    test h = true ↔ PeriodicMatch (count X) (chi h.iso) := by
  rw [periodicMatch_iff _ _ (fun n (q : 2 ≤ n) => chi_bound _ (by omega))]
  by_cases sm : Unmarked.tiny X = true
  · have eq := Unmarked.tiny_dim sm
    subst d
    have hh := Unmarked.tiny_one.mp sm
    subst X
    have p := FullRange.transfer (by decide : 0 < 1) (.refl _) (Little.singleton y h.flip).1 h.iso
    exact iff_of_true (path_passes _ _ (map_rep _ h.forward k) p)
      (Decision.feasible_of_match (necessity _ _ _ p))
  · exact ⟨Decision.Table.feasible_of_test (stored []) (Unmarked.tail x sm [])
      (row_matches h.iso (representative h) (map_rep _ h.forward k)),
      Decision.Table.test_of_feasible (stored [])
      (row_matches h.iso (representative h) (map_rep _ h.forward k))⟩

def screen (X : Mat d d) (Y : Mat e e) (P : Mat d e) (Q : Mat e d) (k l : Nat) :
    Option Bool :=
  if h : SE X Y P Q (k+l) then some (test h) else none

theorem invalid : screen X Y P Q k l = none ↔ ¬ SE X Y P Q (k+l) := by
  unfold screen
  split <;> simp_all

theorem accepts (x : Primitive X) (y : Primitive Y) :
    screen X Y P Q k l = some true ↔
      ∃ h : SE X Y P Q (k+l), PeriodicMatch (count X) (chi h.iso) := by
  unfold screen
  split
  next h => simp only [Option.some.injEq, exact h x y]; exact ⟨fun g => ⟨h,g⟩,fun ⟨_,g⟩ => g⟩
  next h => simp [h]

theorem rejects (bad : screen X Y P Q k l = some false) (h : SE X Y P Q (k+l)) :
    ¬ Path X Y h.iso.act := by
  rw [screen,dif_pos h] at bad
  exact obstruction h (Option.some.inj bad)


theorem present (U : Iso X Y) :
    ∃ (P : Mat d e) (Q : Mat e d) (k l : Nat) (h : SE X Y P Q (k+l)),
      U.act = h.iso.act := by
  obtain ⟨k,l,P,Q,p,_,h⟩ := U.shift_equivalence
  have r : Represents h.iso.act P k := map_rep P h.forward k
  refine ⟨P,Q,k,l,h,?_⟩
  funext z
  obtain ⟨n,v,rfl⟩ := Dim.stage_surj z
  rw [p,r]

theorem accepted_maps (x : Primitive X) (y : Primitive Y) (U : Iso X Y) :
    PeriodicMatch (count X) (chi U) ↔
      ∃ (P : Mat d e) (Q : Mat e d) (k l : Nat) (h : SE X Y P Q (k+l)),
        U.act = h.iso.act ∧ screen X Y P Q k l = some true := by
  constructor
  · rintro ⟨p,hp,u⟩
    obtain ⟨P,Q,k,l,h,g⟩ := present U
    exact ⟨P,Q,k,l,h,g,(accepts x y).mpr ⟨h,p,hp,fun n hn =>
      (u n hn).trans (chi_ext U _ g (by omega))⟩⟩
  · rintro ⟨P,Q,k,l,h,g,a⟩
    obtain ⟨_,p,hp,u⟩ := (accepts x y).mp a
    exact ⟨p,hp,fun n hn => (u n hn).trans (chi_ext h.iso U g.symm (by omega))⟩

theorem necessary_screen (x : Primitive X) (y : Primitive Y) (c : Topology.Conjugate X Y) :
    ∃ P Q k l, screen X Y P Q k l = some true := by
  obtain ⟨U,p⟩ := strong_iff_path.mp (AllSFT.conjugate_iff.mp c)
  obtain ⟨P,Q,k,l,_,_,h⟩ := (accepted_maps x y U).mp (necessity _ _ U p)
  exact ⟨P,Q,k,l,h⟩

theorem marked_iff (x : Primitive X) (y : Primitive Y) (pos : Descent X Y)
    (h : SE X Y P Q (k+l)) :
    screen X Y P Q k l = some true ↔ Path X Y h.iso.act := by
  rw [prescribed_iff pos, accepts x y]
  exact ⟨fun ⟨_,p⟩ => p,fun p => ⟨h,p⟩⟩

end SFTDimension.Signed.Effective
