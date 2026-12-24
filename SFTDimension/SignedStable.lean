import SFTDimension.SignedBasis
/-! Construction of the actual lattice system inside a finite integer
module. Time need not be injective. -/
namespace SFTDimension.Signed

open LatticePath
variable {d e : Nat} {T : ZMat d d}

local instance : Add (Vec d) := ⟨fun x y i => x i + y i⟩

theorem ZMat.sum (R : ZMat d e) (x y) : R (x+y) = R x + R y := funext (R.add x y)

@[ext] structure Stable (T : ZMat d d) extends Subgroup d where
  closed : ∀ {u}, has u → has (T u)

namespace Stable
instance : LE (Stable T) := ⟨fun X Y => ∀ u, X.has u → Y.has u⟩

theorem equal {X Y : Stable T} (h : X ≤ Y) (g : Y ≤ X) : X = Y := by
  have he : X.has = Y.has := funext (fun u => propext ⟨h u,g u⟩)
  rcases X with ⟨⟨_,_,_,_⟩,_⟩; rcases Y with ⟨⟨_,_,_,_⟩,_⟩
  simp only at he; subst_vars; rfl

def join (X Y : Stable T) : Stable T where
  has u := ∃ x y, X.has x ∧ Y.has y ∧ x+y = u
  zero := ⟨_,_,X.zero,Y.zero,funext (fun _ => rfl)⟩
  add := by
    rintro _ _ ⟨x,y,hx,hy,rfl⟩ ⟨v,w,hv,hw,rfl⟩
    refine ⟨_,_,X.add hx hv,Y.add hy hw,?_⟩
    funext i
    change x i + v i + (y i + w i) = x i + y i + (v i + w i)
    omega
  neg := by
    rintro _ ⟨x,y,hx,hy,rfl⟩
    refine ⟨_,_,X.neg hx,Y.neg hy,?_⟩
    funext i
    change -x i + -y i = -(x i + y i)
    omega
  closed := by
    rintro _ ⟨x,y,hx,hy,rfl⟩
    exact ⟨_,_,X.closed hx,Y.closed hy,(T.sum x y).symm⟩

def tick (X : Stable T) : Stable T where
  has u := ∃ x, X.has x ∧ T x = u
  zero := ⟨_,X.zero,T.zero⟩
  add := by
    rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact ⟨_,X.add hx hy,T.sum x y⟩
  neg := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨_,X.neg hx,funext (T.neg x)⟩
  closed := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨_,X.closed hx,rfl⟩

def system (T : ZMat d d) : LatticePath.System (Stable T) where
  refl _ _ := id
  trans h g _ u := g _ (h _ u)
  antisymm := equal
  join := join
  left X Y x hx := ⟨x,_,hx,Y.zero,funext (fun i => Int.add_zero (x i))⟩
  right X Y y hy := ⟨_,y,X.zero,hy,funext (fun i => Int.zero_add (y i))⟩
  lub := by
    rintro X Y Z h g _ ⟨x,y,hx,hy,rfl⟩
    exact Z.add (h _ hx) (g _ hy)
  T := tick
  stable := by
    rintro X _ ⟨x,hx,rfl⟩
    exact X.closed hx
  T_join X Y := by
    apply equal
    · rintro _ ⟨_,⟨x,y,hx,hy,rfl⟩,rfl⟩
      exact ⟨_,_,⟨x,hx,rfl⟩,⟨y,hy,rfl⟩,(T.sum x y).symm⟩
    · rintro _ ⟨_,_,⟨x,hx,rfl⟩,⟨y,hy,rfl⟩,rfl⟩
      exact ⟨_,⟨x,y,hx,hy,rfl⟩,T.sum x y⟩

noncomputable def rank (X : Stable T) := Classical.choose X.toSubgroup.basis
noncomputable def basis (X : Stable T) : ZMat X.rank d :=
  Classical.choose (Classical.choose_spec X.toSubgroup.basis)

theorem inj (X : Stable T) : Function.Injective X.basis.act :=
  (Classical.choose_spec (Classical.choose_spec X.toSubgroup.basis)).1

theorem mem (X : Stable T) (u) : X.has u ↔ ∃ x, X.basis x = u :=
  (Classical.choose_spec (Classical.choose_spec X.toSubgroup.basis)).2 u

theorem vec (X : Stable T) (u) : X.has (X.basis u) := (X.mem _).mpr ⟨u,rfl⟩

noncomputable def coords (T : ZMat d d) : Coordinates (system T) T.act where
  rank := rank
  basis X := X.basis.act
  inject := inj
  add X := X.basis.sum
  sub := by
    intro X Y h u
    exact (Y.mem _).mp (h _ (X.vec u))
  time X u := ((tick X).mem _).mp ⟨_,X.vec u,rfl⟩
  linear := T.sum

def image (Q : ZMat e d) (h : ∀ x, ∃ y, Q y = T (Q x)) : Stable T where
  has u := ∃ x, Q x = u
  zero := ⟨_,Q.zero⟩
  add := by rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩; exact ⟨_,Q.sum x y⟩
  neg := by rintro _ ⟨x,rfl⟩; exact ⟨_,funext (Q.neg x)⟩
  closed := by rintro _ ⟨x,rfl⟩; exact h x

end Stable
end SFTDimension.Signed
