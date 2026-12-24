import SFTDimension.RectPhysical
import SFTDimension.StreamFlatten
import SFTDimension.PositiveRectangle

/-!
# From coordinate rectangles to the support condition on edge lists

Read the position of each signed monomial from the actual entry of
the transported operator on the unit input. The row set and the
column set of the resulting list are disjoint, including for the
complementary support in a commutator.
-/
namespace SFTDimension.Stream.Physical
open Whitehead PresentationModel Precision LayerSymbol DirectCut Shear SeriesSlot
open Lean.Grind AddCommMonoid AddCommGroup
variable {e h : Nat} {m : Fin 4 → Idx e} {P Y : Hom (Board e) (Board e)}

theorem coordinate (hm : Function.Injective m) (hp : Supports m P) (i : Idx e) :
    (∀ x, proj i (P x) = 0) ∨ (∀ x, P (ins i x) = ins i x) := by
  obtain ⟨a,b,ab,hp⟩ := hp
  have ne : m a ≠ m b := fun t => ab (hm t)
  rcases hp with rfl|rfl
  · by_cases s : i=m a ∨ i=m b
    · exact .inr (fun x => (pairSupport _ _ ne i x).trans (if_pos s))
    · left; intro x
      rw [pairEval,if_neg (fun e => s (.inl e)),if_neg (fun e => s (.inr e)),add_zero]
  · by_cases s : i=m a ∨ i=m b
    · left; intro x
      rw [opp,Hom.plus_fn,Hom.ident_fn,Hom.minus_fn,Hom.add,Hom.neg,pairEval]
      rcases s with rfl|rfl
      · rw [if_pos rfl,if_neg ne,add_zero,add_neg_cancel]
      · rw [if_neg ne.symm,if_pos rfl,zero_add,add_neg_cancel]
    · right; intro x
      rw [opp,Hom.plus_fn,Hom.ident_fn,Hom.minus_fn,pairSupport _ _ ne,
        if_neg s,neg_zero,add_zero]

/-- Row i and column i cannot both occur, regardless of duration. -/
theorem disjoint (hm : Function.Injective m) (hp : Supports m P)
    (r : Rect P Y) (i : Idx e) :
    (∀ x, proj i (Y x) = 0) ∨ (∀ x, Y (ins i x) = 0) := by
  rcases coordinate hm hp i with a|b
  · exact .inl (fun x => by rw [←r.1 x,a])
  · exact .inr (fun x => by rw [←b x,r.2])

def coeff (Y : Hom (Board e) (Board e)) (i : Rectangle.Edge (e+2)) : Int :=
  code (Y (ins (position i.dst) scalar)) (position i.src) (i.extra+1)

theorem supportList (hm : Function.Injective m) (hp : Supports m P)
    (r : Rect P Y) {L : List (Rectangle.Edge (e+2))}
    (occ : ∀ i ∈ L, coeff Y i ≠ 0) : Rectangle.Rect L := by
  intro i hi j hj eq
  rcases disjoint hm hp r (position i.src) with a|b
  · apply occ i hi
    rw [coeff,code,a]
    rfl
  · apply occ j hj
    rw [eq] at b
    rw [coeff,b,code,Hom.zero]
    rfl

theorem preparedRow (hm : Function.Injective m) (hp : Supports m P)
    (r : Rect P Y) {A B : Rectangle.Counts (e+2)}
    {U V : List (Rectangle.Edge (e+2))}
    (u : ∀ i ∈ U, 0 < coeff Y i) (v : ∀ i ∈ V, coeff Y i < 0)
    (a : Rectangle.Good A) (b : Rectangle.Good B)
    (act : ∀ j, B j = A j + Rectangle.sum A U j - Rectangle.sum A V j) :
    Nonempty (Rectangle.Row A B) := by
  refine Rectangle.Positive.row a b (supportList hm hp r ?_) act
  intro i hi
  rcases List.mem_append.mp hi with x|x
  · have := u i x; omega
  · have := v i x; omega

/-- Feed the high-precision word equality of §8.2 directly into the
physical construction. At precision 4h the correction is a product
of actual rectangles of delay h. Each factor fixes the supplied row.
The equality is exact on the larger board. -/
theorem physicalEndpoint {d : Nat} {W : Space} {l : Hom (Board e) W}
    (D : Embedding d e l) (j : Fin d) {X Y : Auto (Board d)}
    (eq : EqualAt (4*h-1) X Y) :
    ∃ (n : Nat) (R : Hom (Board e) (Board e)),
      Shear.Word (Supports D.m) l h n R ∧
      R.comp (D.lifted Y.f) = D.lifted X.f := by
  obtain ⟨w,late,fin⟩ := lateFactor (q:=2*h) (h:=4*h) j (by omega) eq
  refine ⟨_,_,D.physical late,?_⟩
  rw [←D.lifted_mul]
  exact congrArg D.lifted (congrArg Auto.f fin)

end SFTDimension.Stream.Physical
