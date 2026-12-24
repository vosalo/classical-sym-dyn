import SFTDimension.TopLayers
import SFTDimension.BoxReplacement

/-!
Comparison between two different presentations. Matching maps on
rational tops can be tested on the source by clearing denominators
separately for each element. The conclusion holds at every period.
-/
namespace SFTDimension.Signed.TopLayers
variable {d e t : Nat} {X : Mat d d} {Y : Mat e e}
variable {U V : Iso X Y} {L : Op X} {M : Op Y}

structure SameTops (L : Op X) (M : Op Y) (t : Nat) (U V : Iso X Y) : Prop where
  linear : Linear M
  neg : ∀ x, M (-x) = -(M x)
  nil : ∀ x, pow M t x = 0
  left : ∀ x, U.act (L x) = M (U.act x)
  right : ∀ x, V.act (L x) = M (V.act x)
  agree : ∀ s, 0 < s → s ≤ t → ∀ x, pow L s x = 0 →
    ∃ (m : Nat) (u v : Dim Y), 0 < m ∧ pow M (s-1) u = 0 ∧ pow M (s+1) v = 0 ∧
      copies m (V.act x + -(U.act x)) = u + M v

theorem SameTops.relative (h : SameTops L M t U V) :
    TopZero M t (UDiff (U.flip.thenIso V) 1) := by
  have inv (y) : U.inv (M y) = L (U.inv y) := by
    have e := h.left (U.inv y)
    rw [U.right] at e
    rw [← e,U.left]
  have pull (s y) : pow L s (U.inv y) = U.inv (pow M s y) := by
    induction s with
    | zero => rfl
    | succ s ih => rw [pow,pow,inv,ih]
  refine ⟨⟨diff_zero _,diff_add _⟩,?_,?_⟩
  · intro y
    change V.act (U.inv (M y)) + -(M y) = M (V.act (U.inv y) + -y)
    rw [inv,h.right,h.linear.add,h.neg]
  · intro s hs ht y hy
    have hz : pow L s (U.inv y) = 0 := by rw [pull,hy,U.backward.zero]
    have a := h.agree s hs ht (U.inv y) hz
    rw [U.right] at a
    exact a

theorem SameTops.unipotent (h : SameTops L M t U V) :
    Unipotent (U.flip.thenIso V) :=
  TopLayers.unipotent h.linear h.nil h.relative

theorem SameTops.characters (h : SameTops L M t U V) :
    ∀ n, 0 < n → chi U n = chi V n :=
  same_characters h.linear h.nil h.relative

theorem SameTops.compatible (h : SameTops L M t U V) :
    Compatible U ↔ Compatible V :=
  compatible_same_target h.unipotent

end SFTDimension.Signed.TopLayers

namespace SFTDimension.SignedBox
open Signed Signed.TopLayers ArithMixReduce Topology
variable {d e : Nat} {X : Mat d d} {Y : Mat e e}

/-- One witness in conjugate instances suffices. The two isomorphisms
need only agree on rational tops, with no bound on the signed word length. -/
def OneComparison (X : Mat d d) (Y : Mat e e) (x : Primitive X) (y : Primitive Y) : Prop :=
  ∃ (U : Iso X Y) (u : Transport (integral X) (integral Y))
    (L : Op X) (M : Op Y) (t : Nat),
    Compatible U ∧ Chain X Y (d+e) (proposed d e (max (cap X) (cap Y))) (integral Y) u ∧
      SameTops L M t U (u.ordinary x y).iso

def compare (X : Mat d d) (Y : Mat e e) : Bool :=
  let a := max (cap X) (cap Y)
  SingleLag.check X Y (scalarLag d (d+e) a (proposed d e a))

theorem compare_sound (x : Primitive X) (y : Primitive Y) (ok : compare X Y = true) :
    ∃ U : Iso X Y, Compatible U := by
  unfold compare at ok
  dsimp only at ok
  rw [SingleLag.check_eq x y] at ok
  exact (LagModulus.eventual x y).mp ⟨_,ok⟩

theorem OneComparison.accept {x : Primitive X} {y : Primitive Y} (p : OneComparison X Y x y) :
    compare X Y = true := by
  obtain ⟨U,u,L,M,t,ok,c,h⟩ := p
  let V := (u.ordinary x y).iso
  have hit : Hit X Y (d+e) (proposed d e (max (cap X) (cap Y))) :=
    ⟨V,_,h.compatible.mp ok,c.normalize (proposed_one ..) x y,(u.normalize x y).property.1,
      fun i hi => (Transport.positiveData_val _ _ (by have := hi.1; omega : 0 < i)).symm⟩
  unfold compare
  dsimp only
  rw [SingleLag.check_eq x y]
  exact hit.bounded x y (Nat.le_add_right ..) (Nat.le_add_left ..) (Nat.le_max_left ..) (Nat.le_max_right ..)

/-- The Boolean function takes just the matrices. Its general correctness
currently depends on the two implications displayed here. -/
theorem compare_correct (x : Primitive X) (y : Primitive Y)
    (arith : Conjugate X Y → OneComparison X Y x y)
    (realization : First X Y) :
    compare X Y = true ↔ Conjugate X Y :=
  ⟨fun ok => realization (compare_sound x y ok),fun c => (arith c).accept⟩

end SFTDimension.SignedBox
