import SFTDimension.ShearMarked

namespace SFTDimension.Shear
open Bridge Signed Signed.Effective FlagTriangle BridgeGrowth Bipartite
open PreparedActualExistence PeriodicAction PlaqueAction
variable {d e r f k l : Nat} {P : Mat d d} {X : Mat d e} {H : Mat e e}
  {Q : Mat r r} {Y : Mat r f} {G : Mat f f}
  {R : Mat (d+e) (r+f)} {S : Mat (r+f) (d+e)}
local notation "A" => upper P X H
local notation "B" => upper Q Y G

def Domain (P : Mat d d) (X : Mat d e) (H : Mat e e) (Q : Mat r r) (Y : Mat r f)
    (G : Mat f f) := Primitive P ∧ Primitive H ∧ Primitive Q ∧ Primitive G ∧
      PositiveEntry X ∧ PositiveEntry Y

def valid (P : Mat d d) (X : Mat d e) (H : Mat e e) (Q : Mat r r) (Y : Mat r f)
    (G : Mat f f) : Bool := isPrimitive P && isPrimitive H && isPrimitive Q && isPrimitive G &&
      decide (∃ i j, 0 < mult X i j) && decide (∃ i j, 0 < mult Y i j)

theorem valid_iff : valid P X H Q Y G = true ↔ Domain P X H Q Y G := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,isPrimitive_iff,Domain,PositiveEntry,and_assoc]

def testMarked (P : Mat d d) (X : Mat d e) (H : Mat e e) (Q : Mat r r) (Y : Mat r f)
    (G : Mat f f) (R : Mat (d+e) (r+f)) (S : Mat (r+f) (d+e)) (k l : Nat) : Option Bool :=
  if t : valid P X H Q Y G then
    let a := valid_iff.mp t
    if u : SE (upper P X H) (upper Q Y G) R S (k+l) then
      some (accept a.1 a.2.1 a.2.2.1 a.2.2.2.1 (auto_flag a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.2 u))
    else none
  else none

theorem test_spec :
    match testMarked P X H Q Y G R S k l with
    | none => ¬ (Domain P X H Q Y G ∧ SE A B R S (k+l))
    | some b => Domain P X H Q Y G ∧ ∃ a : SE A B R S (k+l),
      (b = true ↔ ∃ F : BlockIso A B, canonical F = a.iso.act) ∧
      (b = true ↔ ∃ N, ∀ i j, N ≤ i → N ≤ j →
        PairedProduct A B (R.thenM ((B).pow i)) (S.thenM ((A).pow j)) (k+l+i+j)) := by
  unfold testMarked
  by_cases v : valid P X H Q Y G = true
  · rw [dif_pos v]
    obtain ⟨p,h,q,g,x,y⟩ := valid_iff.mp v
    by_cases t : SE A B R S (k+l)
    · rw [dif_pos t]; exact ⟨valid_iff.mp v,t,marked p h q g x y t,paired p h q g x y t⟩
    · rw [dif_neg t]; exact fun m => t m.2
  · rw [dif_neg v]; exact fun m => v (valid_iff.mpr m.1)

theorem canonical_range (u : Domain P X H Q Y G) (V : Iso A B) :
    (∃ F : BlockIso A B, canonical F = V.act) ↔
      ∃ (R : Mat (d+e) (r+f)) (S : Mat (r+f) (d+e)) (k l : Nat) (a : SE A B R S (k+l)),
        V.act = a.iso.act ∧ testMarked P X H Q Y G R S k l = some true := by
  obtain ⟨p,h,q,g,x,y⟩ := u
  have t : valid P X H Q Y G = true := valid_iff.mpr ⟨p,h,q,g,x,y⟩
  constructor
  · intro w
    obtain ⟨D,E,i,j,b,c⟩ := present V
    refine ⟨D,E,i,j,b,c,?_⟩
    rw [testMarked,dif_pos t,dif_pos b,Option.some.injEq,marked p h q g x y b]
    rwa [←c]
  · rintro ⟨D,E,i,j,b,c,w⟩
    rw [testMarked,dif_pos t,dif_pos b,Option.some.injEq,marked p h q g x y b] at w
    rwa [c]

#print axioms testMarked
#print axioms test_spec
#print axioms canonical_range
end SFTDimension.Shear
