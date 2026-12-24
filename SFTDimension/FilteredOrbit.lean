import SFTDimension.FilteredRadicalDensity
import SFTDimension.ImplicitOrbit

/-!
From a finite list generating all finite group images to the effective
orbit solver. We include inverses explicitly. Every finite multiplicative
congruence on a group respects inverses, and hence supplies an honest
finite group homomorphism to which the radical theorem applies.
-/
namespace SFTDimension.FilteredOrbit
open LayerSymbol LayerSymbol.Laws FilteredRadical
variable {G : Type} [Mul G] [One G] [Inv G] [Laws G]

def laws (G : Type) [Mul G] [One G] [Inv G] [Laws G] : ImplicitOrbit.Laws G :=
  ⟨assoc,one_mul⟩

namespace Quot
variable (C : ImplicitOrbit.Congruence G)

theorem inv {x y : G} (h : C.rel x y) : C.rel x⁻¹ y⁻¹ := by
  have t := C.mul (C.equiv.refl x⁻¹) (C.mul (C.equiv.symm h) (C.equiv.refl y⁻¹))
  rw [right_inv,mul_one,←assoc,left_inv,one_mul] at t
  exact t

def set : Setoid G := ⟨C.rel,C.equiv⟩
abbrev Q := Quotient (set C)
def proj (x : G) : Q C := Quotient.mk _ x

instance : One (Q C) := ⟨proj C 1⟩
instance : Mul (Q C) := ⟨Quotient.lift₂ (fun x y => proj C (x*y))
  (fun _ _ _ _ a b => Quotient.sound (C.mul a b))⟩
instance : Inv (Q C) := ⟨Quotient.lift (fun x => proj C x⁻¹)
  (fun _ _ h => Quotient.sound (inv C h))⟩

instance : Laws (Q C) where
  assoc := by
    intro x y z
    induction x using Quotient.ind with | _ x =>
    induction y using Quotient.ind with | _ y =>
    induction z using Quotient.ind with | _ z =>
      exact congrArg (proj C) (assoc x y z)
  one_mul := by
    intro x
    induction x using Quotient.ind with | _ x => exact congrArg (proj C) (one_mul x)
  mul_one := by
    intro x
    induction x using Quotient.ind with | _ x => exact congrArg (proj C) (mul_one x)
  left_inv := by
    intro x
    induction x using Quotient.ind with | _ x => exact congrArg (proj C) (left_inv x)
  right_inv := by
    intro x
    induction x using Quotient.ind with | _ x => exact congrArg (proj C) (right_inv x)

def map : Map G (Q C) := ⟨proj C,rfl,fun _ _ => rfl⟩

omit [One G] [Inv G] [Laws G] in
theorem finite : ∃ l : List (Q C), ∀ x, x ∈ l := by
  obtain ⟨l,h⟩ := C.finite
  refine ⟨l.map (proj C),fun x => ?_⟩
  induction x using Quotient.ind with | _ x =>
    obtain ⟨y,hy,e⟩ := h x
    exact List.mem_map.mpr ⟨y,hy,(@Quotient.sound _ (set C) x y e).symm⟩

end Quot

variable {l : List G} {x y : G}

def alphabet (s : List G) := s ++ s.map (fun x => x⁻¹)

theorem concat (a : ImplicitOrbit.Generated l x) (b : ImplicitOrbit.Generated l y) :
    ImplicitOrbit.Generated l (x*y) := by
  induction b with
  | unit => rw [mul_one]; exact a
  | next _ e ih => rw [←assoc]; exact .next ih e

theorem generated_pair (h : Gen l x) :
    ImplicitOrbit.Generated (alphabet l) x ∧ ImplicitOrbit.Generated (alphabet l) x⁻¹ := by
  induction h with
  | one => rw [←inv_unique (mul_one (1:G))]; exact ⟨.unit,.unit⟩
  | @letter g e =>
    constructor
    · rw [←one_mul g]
      exact .next .unit (List.mem_append.mpr (.inl e))
    · rw [←one_mul g⁻¹]
      exact .next .unit (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨g,e,rfl⟩)))
  | @mul a b _ _ i j =>
    have u : b⁻¹*a⁻¹=(a*b)⁻¹ := by
      apply inv_unique
      rw [assoc,←assoc a⁻¹,left_inv,one_mul,left_inv]
    rw [←u]
    exact ⟨concat i.1 j.1,concat j.2 i.2⟩
  | inv _ ih => rw [inv_inv]; exact ⟨ih.2,ih.1⟩

variable {E : Type} [Lean.Grind.Ring E]

theorem dense (F : Filtration E) (s : List (U E)) (hs : F.Projects s) :
    ImplicitOrbit.Dense (alphabet (s ++ F.radical)) := by
  intro C x
  obtain ⟨l,h⟩ := Quot.finite C
  obtain ⟨y,hy,e⟩ := F.dense s hs (Quot.map C) l h x
  exact ⟨y,(generated_pair hy).1,@Quotient.exact _ (Quot.set C) x y e.symm⟩

/-- Uniform finite-orbit decision from projected generators. Neither
the number of classes nor representatives need be supplied as data. -/
theorem solve_exact (F : Filtration E) (s : List (U E)) (hs : F.Projects s)
    (A : ImplicitOrbit.Action (U E)) (P : ImplicitOrbit.Program (U E))
    (ok : ImplicitOrbit.Correct A P) (letters : P.letters = alphabet (s ++ F.radical)) :
    (ImplicitOrbit.solve P ok).isSome = true ↔ ∃ x, P.hit x = true :=
  ImplicitOrbit.exact (laws _) ok (by rw [letters]; exact dense F s hs)

end SFTDimension.FilteredOrbit
