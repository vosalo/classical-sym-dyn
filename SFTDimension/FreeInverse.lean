import SFTDimension.FreeCoordinateElimination

/-! Rational equations with constants. The final coordinate of the
homogeneous kernel either vanishes identically or has a nonzero
projection column which can be normalized to one. -/
namespace SFTDimension.FreeCoordinateElimination
open Lean.Grind Semiring Std
open OrderGraph.Normalization

variable {n : Nat}
namespace Equation
def Solves (eqs : List (Row n × Rat)) (x : Vec n) :=
  ∀ a ∈ eqs, a.1.act x = a.2

def body (z : Vec (n+1)) : Vec n := fun i=>z i.castSucc
def weight (z : Vec (n+1)) := z (Fin.last n)
def augment (x : Vec n) : Vec (n+1) := fun i=>Fin.lastCases 1 x i

theorem body_augment (x : Vec n) : body (augment x) = x := by
  funext i; simp [body,augment]
theorem weight_augment (x : Vec n) : weight (augment x) = 1 := by
  simp [weight,augment]

def homogenize (a : Row n × Rat) : Row (n+1) where
  act z := a.1.act (body z) - weight z * a.2
  add x y := by
    change a.1.act (plus (body x) (body y)) - (weight x + weight y) * a.2 = _
    rw [a.1.add]; grind
  mul b x := by
    change a.1.act (scale b (body x)) - b * weight x * a.2 = _
    rw [a.1.mul]; grind

variable (eqs : List (Row n × Rat))
def chart := Chart.solve (eqs.map homogenize)

theorem homogeneous_iff (z : Vec (n+1)) :
    Chart.Solves (eqs.map homogenize) z ↔ ∀ a ∈ eqs, a.1.act (body z) = weight z * a.2 := by
  constructor
  · intro h a m
    have e := h _ (List.mem_map.mpr ⟨a,m,rfl⟩)
    change a.1.act (body z) - weight z * a.2 = 0 at e
    grind
  · intro h r m
    obtain ⟨a,ma,rfl⟩ := List.mem_map.mp m
    change a.1.act (body z) - weight z * a.2 = 0
    rw [h a ma,AddCommGroup.sub_self]

def normalize (z : Vec (n+1)) := scale (weight z)⁻¹ (body z)

theorem normalize_solves (z : Vec (n+1)) (h : Chart.Solves (eqs.map homogenize) z)
    (nz : weight z ≠ 0) : Solves eqs (normalize z) := by
  intro a ha
  rw [normalize,a.1.mul,(homogeneous_iff eqs z).mp h _ ha,←mul_assoc,
      Field.inv_mul_cancel nz,one_mul]

def seek := (chart eqs).pivot (Row.coordinate (Fin.last n))

def solve : Option (Vec n) :=
  (seek eqs).map fun i=>normalize ((chart eqs).proj (basis i))

theorem sound {x : Vec n} (e : solve eqs = some x) : Solves eqs x := by
  obtain ⟨i,p,rfl⟩ := Option.map_eq_some_iff.mp e
  have ok := List.find?_some (show (List.finRange _).find?
    ((chart eqs).nonzeroAt (Row.coordinate (Fin.last n)))=some i from p)
  apply normalize_solves eqs _ ((Chart.solve_good _).image (basis i))
  simp only [Chart.nonzeroAt,Bool.and_eq_true,decide_eq_true_iff] at ok
  exact ok.2

theorem none_iff : solve eqs = none ↔ ¬∃ x, Solves eqs x := by
  constructor
  · intro e
    rintro ⟨x,hx⟩
    have p : seek eqs=none := by
      cases h : seek eqs with
      | none => rfl
      | some i => simp [solve,h] at e
    have none := List.find?_eq_none.mp (show (List.finRange _).find?
      ((chart eqs).nonzeroAt (Row.coordinate (Fin.last n)))=none from p)
    have h : Chart.Good (chart eqs) (eqs.map homogenize) := Chart.solve_good _
    have van (i : Fin (n+1)) : weight ((chart eqs).proj (basis i))=0 := by
      cases f : (chart eqs).free i with
      | false => rw [h.drop i f]; rfl
      | true =>
        apply Classical.byContradiction
        intro nz
        apply none i (List.mem_finRange i)
        simp only [Chart.nonzeroAt,Bool.and_eq_true,decide_eq_true_iff]
        exact ⟨f,nz⟩
    have sol : Chart.Solves (eqs.map homogenize) (augment x) := by
      rw [homogeneous_iff,body_augment,weight_augment]
      intro a ha
      rw [one_mul,hx a ha]
    have z : weight ((chart eqs).proj (augment x))=0 := by
      rw [(chart eqs).column_expansion h]
      apply IntegralRounding.sum_zero
      intro i
      exact (congrArg (augment x i * ·) (van i)).trans (mul_zero _)
    rw [h.fix _ sol,weight_augment] at z
    contradiction
  · intro no
    cases e : solve eqs with
    | none => rfl
    | some x => exact False.elim (no ⟨_,sound eqs e⟩)

def obtainSolution (yes : ∃ x, Solves eqs x) : {x // Solves eqs x} :=
  match e : solve eqs with
  | none => False.elim ((none_iff eqs).mp e yes)
  | some x => ⟨x,sound eqs e⟩

end Equation

variable (F : Vec n → Vec n) (h : Linear F) (y : Vec n)

def preimageEquations : List (Row n × Rat) :=
  (List.finRange n).map fun i=>((Row.coordinate i).pull F h,y i)

theorem preimageEquations_iff (x : Vec n) :
    Equation.Solves (preimageEquations F h y) x ↔ F x=y := by
  constructor
  · intro z
    funext i
    exact z _ (List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩)
  · intro eq a m
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
    exact congrFun eq i

def preimage := Equation.solve (preimageEquations F h y)

theorem preimage_sound {x : Vec n} (ok : preimage F h y=some x) : F x=y :=
  (preimageEquations_iff F h y x).mp (Equation.sound _ ok)

theorem preimage_none_iff : preimage F h y=none ↔ ¬∃ x, F x=y := by
  simp only [preimage,Equation.none_iff,preimageEquations_iff]

def choosePreimage (yes : ∃ x, F x=y) : {x // F x=y} :=
  let s := Equation.obtainSolution (preimageEquations F h y)
    (by simpa only [preimageEquations_iff] using yes)
  ⟨s.val,(preimageEquations_iff F h y _).mp s.property⟩
end SFTDimension.FreeCoordinateElimination
