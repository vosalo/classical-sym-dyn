import SFTDimension.ShortChain

/-!
The converse to encoding a bounded signed chain in the finite graph.
Height one accommodates both the identity at an inapplicable letter
and the sign change at the last vertex. The composite of a decoded word
is the exact transport returned by the graph.
-/
namespace SFTDimension.SignedBox
open Signed Signed.Effective Signed.Transport

variable {d e r s D H : Nat} {X : Mat d d} {Y : Mat e e}

private theorem smallId (one : 1 ≤ H) : small H (integral (Mat.id r)) :=
  fun i j => Nat.le_trans (mag_id i j) one

private theorem smallNegId (one : 1 ≤ H) : small H (opp (integral (Mat.id r))) := by
  intro i j
  rw [opp_entry,Int.natAbs_neg]
  exact smallId one i j

private def legalStep {A : ZMat r r} {B : ZMat s s} (H : Nat) (u : Transport A B) : Prop :=
  small H u.R ∧ small H u.S ∧ u.k+u.l ≤ 1

private theorem legalCast {p q z : Node} (e : q = z) (v : Transport p.2 q.2)
    (h : legalStep H v) : legalStep H (show Transport p.2 z.2 from e ▸ v) := by
  subst z; exact h

private theorem legalMove (one : 1 ≤ H) {V : List Node} {a : Letter}
    (h : a ∈ labels V H) (p : Node) : legalStep H (move p a) := by
  obtain ⟨q,_,h⟩ := List.mem_flatMap.mp h
  obtain ⟨s,_,h⟩ := List.mem_flatMap.mp h
  obtain ⟨R,hR,h⟩ := List.mem_flatMap.mp h
  obtain ⟨S,hS,h⟩ := List.mem_flatMap.mp h
  obtain ⟨kl,hkl,h⟩ := List.mem_filterMap.mp h
  split at h
  · cases h
    unfold move
    split
    · rename_i eq
      change p = q at eq
      subst p
      refine legalCast (p:=q) (q:=s) _ _ ⟨small_of_box hR,small_of_box hS,?_⟩
      change kl.1+kl.2 ≤ 1
      simp only [List.mem_cons,List.not_mem_nil] at hkl
      rcases hkl with h|h|h|h <;> first | contradiction | rw [h]; decide
    · exact legalCast (p:=p) (q:=p) _ _ ⟨smallId one,smallId one,Nat.zero_le _⟩
  · contradiction

theorem Chain.route (one : 1 ≤ H) {w : List Letter}
    (hw : w ⊆ (network X Y D H).sys.letters) :
    let M := network X Y D H
    Chain X Y D H (M.clock (M.sys.eval w)) (M.route w) := by
  induction w with
  | nil => exact .start
  | cons a w ih =>
    obtain ⟨ha,h⟩ := List.cons_subset.mp hw
    let M := network X Y D H
    have mem : M.sys.eval (a::w) ∈ states X Y D H := M.bounded _ ⟨a::w,hw,rfl⟩
    have ok := legalMove one (V:=states X Y D H) ha (M.sys.eval w)
    exact .next (M.edge (M.sys.eval w) a) (ih h) (fits_of_mem mem) ok.1 ok.2.1 ok.2.2

/-- All words on the graph ending at the goal give literal bounded chains,
including inapplicable letters and the final identity. -/
theorem Chain.finish (one : 1 ≤ H) {w : List Letter}
    (hw : w ⊆ (network X Y D H).sys.letters)
    (eq : (network X Y D H).sys.eval w = (network X Y D H).goal) :
    Chain X Y D H (integral Y) ((network X Y D H).finish w eq) := by
  let M := network X Y D H
  have aux (q : Node) (p : M.sys.eval w = q) :
      Chain X Y D H (M.clock q) (M.ending w q p) := by
    subst q
    exact Chain.route one hw
  exact .next M.outlet (aux M.goal eq) (.inr (.inl rfl)) (smallId one) (smallId one)
    (Nat.zero_le _)

private theorem negativeAction {A : ZMat r r} {B : ZMat s s} (u : Transport A B) :
    u.comp (OrderGraph.identity B).opposite = u.opposite := by
  have e : u.comp (OrderGraph.identity B).opposite =
      (u.comp (OrderGraph.identity B)).opposite := by
    simp only [Transport.comp,opposite,mul_opp,opp_mul]
  have i : u.comp (OrderGraph.identity B) = u := by
    cases u
    simp [Transport.comp,OrderGraph.identity,ZMat.mul,Mat.id,integral]
  rw [e,i]

/-- At every endpoint the opposite transport can be realized by appending
a single zero-delay edge with factors -I. -/
theorem Chain.negative {Z : ZMat r r} {u : Transport (integral X) Z}
    (c : Chain X Y D H Z u) (one : 1 ≤ H) : Chain X Y D H Z u.opposite := by
  rw [← negativeAction u]
  exact .next _ c c.fits (smallNegId one) (smallNegId one) (Nat.zero_le _)

theorem Chain.normalize {u : Transport (integral X) (integral Y)}
    (c : Chain X Y D H (integral Y) u) (one : 1 ≤ H) (x : Primitive X) (y : Primitive Y) :
    Chain X Y D H (integral Y) (u.normalize x y).val := by
  rcases (u.normalize x y).property.2 with h|h
  · rw [h]; exact c
  · rw [h]; exact c.negative one

end SFTDimension.SignedBox
