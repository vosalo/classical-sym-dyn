import SFTDimension.FilteredRadicalDensity

/-!
# Lifting units before finite-image generation

Choose representatives of quotient elements by any algorithm. There is
no morphism requirement on this choice. We keep the chosen lift x of a
unit unchanged and correct the chosen lift y of its inverse, using a
finite geometric series of order at most depth+1. The proof checks both
sides of the inverse in a possibly noncommutative ring.
-/
namespace SFTDimension.FilteredRadical.Filtration
open Lean.Grind LayerSymbol

variable {E S : Type} [Ring E] [Ring S]

/-- Lift an inverse modulo the first ideal. The two one-sided inverses
agree by associativity, so only one geometric sum enters the output. -/
def correct (F : Filtration E) (x y : E)
    (left : (F.N 0).mem (y*x-1)) (right : (F.N 0).mem (x*y-1)) : U E :=
  let a := (F.up left).back * y
  let b := y * (F.up right).back
  have ha : a*x = 1 := by
    have e : (F.up left).val = y*x := by rw [up_val]; grind
    have l := (F.up left).l
    rw [e] at l
    exact (Semiring.mul_assoc _ _ _).trans l
  have hb : x*b = 1 := by
    have e : (F.up right).val = x*y := by rw [up_val]; grind
    have r := (F.up right).r
    rw [e] at r
    exact (Semiring.mul_assoc _ _ _).symm.trans r
  have eq : a = b := by
    rw [← Semiring.mul_one a,← hb,← Semiring.mul_assoc,ha,Semiring.one_mul]
  ⟨x,a,ha,by rw [eq,hb]⟩

@[simp] theorem correct_val (F : Filtration E) (x y : E)
    (left : (F.N 0).mem (y*x-1)) (right : (F.N 0).mem (x*y-1)) :
    (F.correct x y left right).val = x := rfl

theorem correct_back (F : Filtration E) (x y : E)
    (left : (F.N 0).mem (y*x-1)) (right : (F.N 0).mem (x*y-1)) :
    (F.correct x y left right).back = geometric (-(y*x-1)) (F.depth+1)*y := rfl

/-- A quotient of rings by the first ideal, with a choice of preimages.
Preserving subtraction implies additivity. -/
structure Quot (F : Filtration E) (S : Type) [Ring S] where
  π : Map E S
  sub : ∀ a b, π.apply (a-b) = π.apply a - π.apply b
  kernel : ∀ x, (F.N 0).mem x ↔ π.apply x = 0
  pick : S → E
  onto : ∀ s, π.apply (pick s) = s

namespace Quot
variable {F : Filtration E} (q : Filtration.Quot F S)

def project (u : U E) : U S where
  val := q.π.apply u.val
  back := q.π.apply u.back
  l := by rw [← q.π.mul,u.l,q.π.one]
  r := by rw [← q.π.mul,u.r,q.π.one]

def units : Map (U E) (U S) where
  apply := q.project
  one := U.ext q.π.one
  mul x y := U.ext (q.π.mul x.val y.val)

@[simp] theorem units_val (u : U E) : (q.units.apply u).val = q.π.apply u.val := rfl

theorem error {x y : E} (p : q.π.apply x * q.π.apply y = 1) :
    (F.N 0).mem (x*y-1) := by
  rw [q.kernel,q.sub,q.π.mul,q.π.one,p]
  grind

/-- Every preimage of a unit is invertible. No further search over
the preimages is needed. -/
def liftAt (u : U S) (x : E) (p : q.π.apply x = u.val) : U E :=
  F.correct x (q.pick u.back)
    (q.error (by rw [q.onto,p,u.l])) (q.error (by rw [q.onto,p,u.r]))

@[simp] theorem liftAt_val (u : U S) (x : E) (p : q.π.apply x = u.val) :
    (q.liftAt u x p).val = x := rfl

theorem liftAt_spec (u : U S) (x : E) (p : q.π.apply x = u.val) :
    q.units.apply (q.liftAt u x p) = u := U.ext p

def lift (u : U S) : U E := q.liftAt u (q.pick u.val) (q.onto _)

@[simp] theorem lift_val (u : U S) : (q.lift u).val = q.pick u.val := rfl
@[simp] theorem lift_spec (u : U S) : q.units.apply (q.lift u) = u :=
  q.liftAt_spec u _ _

theorem kernel_units (u : U E) :
    q.units.apply u = 1 ↔ (F.N 0).mem (u.val-1) := by
  rw [q.kernel,q.sub,q.π.one]
  constructor
  · intro h
    rw [←q.units_val,h,U.one_val]
    grind
  · intro h
    apply U.ext
    rw [q.units_val,U.one_val]
    grind

theorem unit_iff (x : E) : (∃ u : U E, u.val = x) ↔ ∃ v : U S, v.val = q.π.apply x := by
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨q.units.apply u,rfl⟩
  · rintro ⟨v,hv⟩
    exact ⟨q.liftAt v x hv.symm,rfl⟩

def lifts (l : List (U S)) : List (U E) := l.map q.lift

theorem project_lifts (l : List (U S)) : (q.lifts l).map q.units.apply = l := by
  simp [lifts,List.map_map,Function.comp_def]

theorem projects (l : List (U S)) (gen : ∀ u, Gen l u) : F.Projects (q.lifts l) := by
  refine F.projects_of_image _ q.units (fun a h => (q.kernel_units a).mp h) ?_
  intro a
  rw [q.project_lifts]
  exact gen _

/-- Construct the list once, independently of the finite target group. -/
def generators (l : List (U S)) := q.lifts l ++ F.radical

theorem dense (l : List (U S)) (gen : ∀ u, Gen l u)
    {G : Type} [Mul G] [One G] [Inv G] [Laws G]
    (f : Map (U E) G) (univ : List G) (all : ∀ g, g ∈ univ) (a : U E) :
    ∃ b, Gen (q.generators l) b ∧ f.apply b = f.apply a :=
  F.dense _ (q.projects l gen) f univ all a

theorem same_iff (a b : U E) :
    q.units.apply a = q.units.apply b ↔ (F.N 0).mem (a.val-b.val) := by
  rw [q.kernel,q.sub]
  constructor
  · intro h
    rw [←q.units_val,←q.units_val,h]
    grind
  · intro h
    apply U.ext
    rw [q.units_val,q.units_val]
    grind

/-- For an arbitrary proposed list, the projected-generation hypothesis
is exactly ordinary generation in the quotient. -/
theorem projects_iff (w : List (U E)) :
    F.Projects w ↔ ∀ v : U S, Gen (w.map q.units.apply) v := by
  constructor
  · intro h v
    obtain ⟨b,hb,e⟩ := h (q.lift v)
    have eq := (q.same_iff _ _).mpr e
    rw [q.lift_spec] at eq
    rw [eq]
    exact Gen.map q.units hb
  · intro gen
    exact F.projects_of_image w q.units (fun a h => (q.kernel_units a).mp h)
      (fun a => gen _)

theorem lifts_iff (l : List (U S)) : F.Projects (q.lifts l) ↔ ∀ v, Gen l v := by
  rw [q.projects_iff,q.project_lifts]

/-- Every unit splits as a principal unit times the chosen representative.
This is a set-theoretic decomposition, independent of any splitting of rings. -/
def residue (a : U E) := (a*(q.lift (q.units.apply a))⁻¹).val - 1

theorem residue_mem (a : U E) : (F.N 0).mem (q.residue a) := by
  apply (q.kernel_units _).mp
  rw [q.units.mul,q.units.inv,q.lift_spec,Laws.right_inv]

theorem decompose (a : U E) :
    F.up (q.residue_mem a) * q.lift (q.units.apply a) = a := by
  let b := q.lift (q.units.apply a)
  have e : F.up (q.residue_mem a) = a*b⁻¹ := by
    apply U.ext
    rw [up_val]
    change 1 + ((a*b⁻¹).val - 1) = (a*b⁻¹).val
    grind
  change F.up (q.residue_mem a) * b = a
  rw [e,Laws.assoc,Laws.left_inv,Laws.mul_one]

end Quot
end SFTDimension.FilteredRadical.Filtration
