import SFTDimension.CosetLag
import SFTDimension.CornerLift
import SFTDimension.LoopGenerators
import SFTDimension.TransportAction
import SFTDimension.FullLagLimit

/-!
From a finite graph over the semisimple quotient to a compatible
nonnegative shift equivalence, or a proof that none exists.

The input includes the quotient arithmetic and a path factorization
theorem there. It supplies neither an ordered isomorphism nor generators
of the localized group of units nor a bound for the lag.
-/
namespace SFTDimension.CornerDecision
open FilteredRadical CornerLift Signed Signed.Effective FilteredDecision
open Topology
variable {d e : Nat} {X : Mat d d} {Y : Mat e e}

/-- The full ring used for the pair of idempotents. -/
structure PairData (R S : Type) [Lean.Grind.Ring R] [Lean.Grind.Ring S]
    (X : Mat d d) (Y : Mat e e) where
  F : Filtration R
  π : F.Quot S
  p : R
  q : R
  hp : p*p=p
  hq : q*q=q
  decode : ModuleIso p q → Transport (integral X) (integral Y)
  encode : Data X Y → Nonempty (ModuleIso p q)

namespace PairData
variable {R S : Type} [Lean.Grind.Ring R] [Lean.Grind.Ring S]
  (P : PairData R S X Y)

abbrev Down := ModuleIso (P.π.π.apply P.p) (P.π.π.apply P.q)

def lower (t : ModuleIso P.p P.q) : P.Down := projectIso P.π.π P.hp P.hq t

def lift (t : P.Down) :=
  filteredLiftIso P.π.π P.π.sub P.F P.hp P.hq P.π.pick P.π.onto
    (fun a h => (P.π.kernel a).mpr h) t

def seed (x : Primitive X) (y : Primitive Y) (t : P.Down) : Data X Y :=
  (P.decode (P.lift t).val).ordinary x y

theorem down_iff (x : Primitive X) (y : Primitive Y) :
    Nonempty P.Down ↔ Nonempty (Iso X Y) := by
  constructor
  · exact fun ⟨t⟩ => ⟨(P.seed x y t).iso⟩
  rintro ⟨U⟩
  obtain ⟨s,_⟩ := Data.covers U
  obtain ⟨f⟩ := P.encode s
  exact ⟨P.lower f⟩

end PairData

/-- D represents the source corner, E its quotient. R and S represent
the ambient rings upstairs and downstairs. Keeping these types distinct
allows one to choose independent integral bases. -/
structure Model (R S D E Q G : Type)
    [Lean.Grind.Ring R] [Lean.Grind.Ring S] [Lean.Grind.Ring D] [Lean.Grind.Ring E]
    (X : Mat d d) (Y : Mat e e) where
  pair : PairData R S X Y
  F : Filtration D
  π : F.Quot E
  coords : Transport.Coordinates (U D) X
  graph : LoopGraph E Q G
  goal : Q
  read : graph.T goal → pair.Down
  enter : pair.Down → Nonempty (graph.T goal)
  factors : graph.Exhausts goal

namespace Model
variable {R S D E Q G : Type} [Lean.Grind.Ring R] [Lean.Grind.Ring S]
  [Lean.Grind.Ring D] [Lean.Grind.Ring E] [DecidableEq Q]
  (M : Model R S D E Q G X Y)

theorem connected (x : Primitive X) (y : Primitive Y) :
    (M.graph.solve M.goal).isSome = true ↔ Nonempty (Iso X Y) := by
  rw [← M.pair.down_iff x y]
  constructor
  · intro h
    obtain ⟨p,_⟩ := Option.isSome_iff_exists.mp h
    exact ⟨M.read p.1⟩
  rintro ⟨f⟩
  obtain ⟨t⟩ := M.enter f
  obtain ⟨w,hw,e,_⟩ := M.factors t
  exact (M.graph.solve_iff M.goal).mpr ⟨w,hw,e⟩

def packet (x : Primitive X) (y : Primitive Y) : Packet X Y :=
  (M.graph.solve M.goal).map fun a =>
    (M.pair.seed x y (M.read a.1),
      M.coords.letters x (FilteredOrbit.alphabet (M.π.generators a.2)))

theorem verified (x : Primitive X) (y : Primitive Y) :
    Verified X Y (M.packet x y) := by
  unfold packet
  cases h : M.graph.solve M.goal with
  | none =>
    apply Verified.empty
    intro g
    have r := (M.connected x y).mpr g
    simp [h] at r
  | some a =>
    obtain ⟨t,l⟩ := a
    have gen := ((M.graph.solve_spec M.goal M.factors).2 t l h).2.1
    exact .seed M.F (M.π.lifts l) (M.π.projects l gen) (M.coords.toParam x)
      (M.pair.seed x y (M.read t)) _ (M.coords.encodes x _)

theorem compatible_iff (x : Primitive X) (y : Primitive Y) :
    run (M.packet x y) = true ↔ ∃ U : Iso X Y, Compatible U :=
  ConjugacyFront.periodic_iff x y (M.verified x y)

theorem lag_iff (x : Primitive X) (y : Primitive Y) :
    bounded X Y (CosetLag.budget (M.packet x y)) = true ↔ ∃ U : Iso X Y, Compatible U :=
  CosetLag.packet_iff x y (CosetLag.coverage (M.verified x y))

def find (x : Primitive X) (y : Primitive Y) : Option (Data X Y) :=
  (M.packet x y).bind fun a => CosetLag.select a.1 a.2

theorem find_iff (x : Primitive X) (y : Primitive Y) :
    (M.find x y).isSome = true ↔ ∃ U : Iso X Y, Compatible U := by
  have v := CosetLag.coverage (M.verified x y)
  unfold find
  cases h : M.packet x y with
  | none =>
    rw [h] at v
    exact ⟨fun a => by contradiction,
      fun ⟨U,_⟩ => ((show ¬ Nonempty (Iso X Y) from v) ⟨U⟩).elim⟩
  | some a =>
    rw [h] at v
    exact CosetLag.select_iff a.1 a.2 x y v

theorem find_spec (x : Primitive X) (y : Primitive Y) {s : Data X Y}
    (eq : M.find x y = some s) :
    CosetLag.lag s ≤ CosetLag.budget (M.packet x y) ∧ Compatible s.iso := by
  unfold find at eq
  cases h : M.packet x y with
  | none => simp [h] at eq
  | some a =>
    rw [h] at eq
    exact CosetLag.select_sound a.1 a.2 eq x y

theorem decides_iff (x : Primitive X) (y : Primitive Y) :
    ((M.find x y).isSome = true ↔ Conjugate X Y) ↔ First X Y := by
  rw [M.find_iff x y,← M.compatible_iff x y]
  exact ConjugacyFront.exact_gap x y (M.verified x y)

end Model

/-- The arithmetic data may vary in size, ring and basis with the input.
An elementary dimension mismatch can also be rejected immediately. -/
inductive Input (X : Mat d d) (Y : Mat e e) : Type 1 where
  | mismatch : (¬ Nonempty (Iso X Y)) → Input X Y
  | model {R S D E Q G : Type} [Lean.Grind.Ring R] [Lean.Grind.Ring S]
      [Lean.Grind.Ring D] [Lean.Grind.Ring E] [DecidableEq Q] :
      Model R S D E Q G X Y → Input X Y

namespace Input
def find (x : Primitive X) (y : Primitive Y) : Input X Y → Option (Data X Y)
  | .mismatch _ => none
  | @Input.model _ _ _ _ _ _ _ _ _ _ _ _ _ _ inst m => @Model.find _ _ _ _ _ _ _ _ _ _ _ _ _ _ inst m x y

theorem find_iff (x : Primitive X) (y : Primitive Y) (i : Input X Y) :
    (find x y i).isSome = true ↔ ∃ U : Iso X Y, Compatible U := by
  cases i with
  | mismatch h => exact ⟨fun a => by contradiction,fun ⟨U,_⟩ => (h ⟨U⟩).elim⟩
  | model m => exact m.find_iff x y

theorem sound (x : Primitive X) (y : Primitive Y) (i : Input X Y) {s : Data X Y}
    (eq : find x y i = some s) : Compatible s.iso := by
  cases i with
  | mismatch h => contradiction
  | model m => exact (m.find_spec x y eq).2
end Input

abbrev Supply := ∀ {i j : Nat} (A : Mat i i) (B : Mat j j), Primitive A → Primitive B →
  FullLagLimit.domain A B ≠ true → Input A B

variable (R : Supply)

/-- The graph constructor is never called when either presentation has
eventual rank one. The branch uses the actual gcd-based SE factors. -/
def find (A : Mat d d) (B : Mat e e) (x : Primitive A) (y : Primitive B) :
    Option (Data A B) :=
  if h : FullLagLimit.domain A B = true then
    if ok : FullLagLimit.check A B = true then
      some ⟨FullLagLimit.factor A B, FullLagLimit.factor B A, d-1,e-1,
        FullLagLimit.witness ok⟩
    else none
  else Input.find x y (R A B x y h)

theorem find_iff (x : Primitive X) (y : Primitive Y) :
    (find R X Y x y).isSome = true ↔ ∃ U : Iso X Y, Compatible U := by
  unfold find
  split
  next h =>
    rw [← FullLagLimit.compatible_iff x y h]
    split <;> simp_all
  next => exact Input.find_iff x y _

theorem sound (x : Primitive X) (y : Primitive Y) {s : Data X Y}
    (eq : find R X Y x y = some s) : Compatible s.iso := by
  unfold find at eq
  split at eq
  next h => exact FullLagLimit.automatic x y h s.iso
  next => exact Input.sound x y _ eq

def upper : LagModulus.Upper where
  check A B x y := (find R A B x y).isSome
  supported _ _ x y := (find_iff R x y).mp
  necessary A B x y c := by
    obtain ⟨U,p⟩ := strong_iff_path.mp (AllSFT.conjugate_iff.mp c)
    exact (find_iff R x y).mpr ⟨U,path_compatible (U:=U) p⟩

theorem exact_obligation : Combine.Correct (upper R).check ↔
    ConjugacyFront.FirstOnPrimitive := by
  refine ⟨?_,?_⟩
  · intro h i j A B x y c
    exact (h A B x y).mp ((find_iff R x y).mpr c)
  intro first i j A B x y
  exact ⟨fun h => first A B x y ((find_iff R x y).mp h),(upper R).necessary A B x y⟩

def rules (first : ConjugacyFront.FirstOnPrimitive)
    (A : Mat d d) (B : Mat e e) (x : Primitive A) (y : Primitive B) :=
  MinimalRules.fromDecision A B _ ((exact_obligation R).mpr first A B x y)

theorem rules_iff (first : ConjugacyFront.FirstOnPrimitive)
    (x : Primitive X) (y : Primitive Y) :
    (rules R first X Y x y).isSome = true ↔ Conjugate X Y :=
  MinimalRules.fromDecision_iff _ _

end SFTDimension.CornerDecision

