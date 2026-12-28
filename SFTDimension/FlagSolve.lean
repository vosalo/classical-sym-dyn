import SFTDimension.FlexSample
import SFTDimension.FlagKey
import SFTDimension.FlagEnum

/-! Composition of the finite marked-ideal comparison with signed
triangular transport. The comparison may forget arbitrary nilpotent
errors. Orientation is retained independently on each diagonal. -/
namespace SFTDimension.FlagTriangle
open Bridge Signed Signed.Effective ClockTrace.Flex
variable {d e r f n : Nat}
  {P : Mat d d} {X : Mat d e} {H : Mat e e}
  {Q : Mat r r} {Y : Mat r f} {G : Mat f f}

def splice (u v w : Lift P X H Q Y G) : Lift P X H Q Y G :=
  ⟨(u.val.comp v.val.flip).comp w.val,(u.property.comp v.property.flip).comp w.property⟩

structure Reader (P : Mat d d) (X : Mat d e) (H : Mat e e)
    (Q : Mat r r) (Y : Mat r f) (G : Mat f f)
    {n : Nat} {T : Setup n} (D E : Ideal T) where
  read : Lift P X H Q Y G → Map T D.e E.e
  onto : ∀ x, ∃ u, read u = x
  same : ∀ u v, (read u).pair.x = (read v).pair.x → (u.val.comp v.val.flip).NilError
  triple : ∀ u v w, (read (splice u v w)).pair.x =
    (read w).pair.x * (read v).pair.y * (read u).pair.x

namespace Reader
variable {T : Setup n} {D E : Ideal T}
  (R : Reader P X H Q Y G D E) (ht : (ordinary T).mem (time T))
  (p : Primitive P) (h : Primitive H) (q : Primitive Q) (g : Primitive G)

def lift (x : Map T D.e E.e) :
    {u : Lift P X H Q Y G // (R.read u).pair.x = x.pair.x} := by
  let test := fun u a => decide ((R.read ⟨u,a⟩).pair.x = x.pair.x)
  have ex : ∃ u a, test u a = true := by
    obtain ⟨⟨u,a⟩,he⟩ := R.onto x
    exact ⟨u,a,decide_eq_true (congrArg (fun z => z.pair.x) he)⟩
  let v := obtainData test ex
  exact ⟨v.val,of_decide_eq_true v.property⟩

def row (x : Map T D.e E.e) := key p h q g (R.lift x).val.property

def test (x : Map T D.e E.e) := accept p h q g (R.lift x).val.property

theorem row_mem (x : Map T D.e E.e) :
    R.row p h q g x ∈ states P H :=
  key_mem p h q g _

theorem row_test (x y : Map T D.e E.e) (eq : R.row p h q g x = R.row p h q g y) :
    R.test p h q g x = R.test p h q g y :=
  accept_same p h q g eq

theorem row_read (u : Lift P X H Q Y G) :
    R.row p h q g (R.read u) = key p h q g u.property :=
  key_same p h q g _ _ (R.same _ _ (R.lift (R.read u)).property)

theorem test_read (u : Lift P X H Q Y G) :
    R.test p h q g (R.read u) = true ↔ Eligible u.property.source ∧ Eligible u.property.sink := by
  rw [test,accept_same p h q g (R.row_read p h q g u),accept_iff]

open Lean.Grind Semiring

theorem lift_reverse (y : Map T D.e E.e) :
    (R.read (R.lift y).val).pair.y = y.pair.y := by
  let t := (R.read (R.lift y).val).pair
  have a : t.y=t.y*y.pair.x*y.pair.y := by rw [mul_assoc,y.pair.xy,t.sy.r]
  have b : t.x=y.pair.x := (R.lift y).property
  rw [←b,t.yx,y.pair.sy.l] at a
  exact a

theorem stable : StableKey (R.row p h q g) := by
  intro x y v w eq r s er es
  apply key_compare p h q g ((R.lift x).val.property.comp (R.lift y).val.property.flip)
    eq (R.lift r).val.property (R.lift s).val.property
  · apply R.same _ (splice (R.lift x).val (R.lift y).val (R.lift v).val)
    rw [R.triple,(R.lift r).property,(R.lift x).property,(R.lift v).property,er,R.lift_reverse y]
  · apply R.same _ (splice (R.lift x).val (R.lift y).val (R.lift w).val)
    rw [R.triple,(R.lift s).property,(R.lift x).property,(R.lift w).property,es,R.lift_reverse y]

def run : Bool :=
  D.existsTest E ht (4 * (Data.gaps P).foldr Nat.mul 1 * (Data.gaps H).foldr Nat.mul 1)
    (R.test p h q g)

theorem run_iff : R.run ht p h q g = true ↔ Admits P X H Q Y G := by
  rw [run,← states_length P H,D.existsTest_iff E ht (states P H) (R.row p h q g)
    (R.row_mem p h q g) (R.stable p h q g) _ (R.row_test p h q g)]
  constructor
  · rintro ⟨x,t⟩
    exact ⟨_,(R.lift x).val.property,(accept_iff p h q g _).mp t⟩
  · rintro ⟨u,a,b,c⟩
    exact ⟨R.read ⟨u,a⟩,(R.test_read p h q g _).mpr ⟨b,c⟩⟩

#print axioms stable
#print axioms run_iff
end Reader
end SFTDimension.FlagTriangle
