import SFTDimension.Stable

/-!
The cofactor comparison of §1, as identities on modules.  We can use
modules over any ring by forgetting to additive groups with a chosen t
action.  Block inverses are data on the deleted block only. In particular
we do not assume the Schur complement or the full presentation invertible.
-/
namespace SFTDimension.Comparison
open Whitehead Lean.Grind AddCommMonoid AddCommGroup

variable {H V : Space}

structure Border (H V : Space) where
  q : Hom H H
  x : Hom V H
  y : Hom H V
  T : Auto V

def F (A : Border H V) : Hom (direct H V) (direct H V) :=
  join ((A.q.comp (first H V)).plus (A.x.comp (second H V)).minus)
       ((A.T.f.comp (second H V)).plus (A.y.comp (first H V)).minus)

def schur (A : Border H V) : Hom H H :=
  A.q.plus (A.x.comp (A.T.g.comp A.y)).minus

/-- Left normalization, giving the normalized left null row after specialization. -/
def row (A : Border H V) := moveLeft (A.x.comp A.T.g)
def col (A : Border H V) := moveRight (A.T.g.comp A.y)

theorem row_formula (A : Border H V) (u : H) (v : V) :
    (row A).f (F A (u,v)) = (schur A u, A.T.f v - A.y u) := by
  change (A.q u + -A.x v + A.x (A.T.g (A.T.f v + -A.y u)),
    A.T.f v + -A.y u) = (A.q u + -A.x (A.T.g (A.y u)), _)
  rw [A.T.g.add, A.T.left, A.T.g.neg, A.x.add, A.x.neg, sub_eq_add_neg,
      add_assoc (A.q u), ← add_assoc (-A.x v), neg_add_cancel, zero_add]

theorem diagonalize (A : Border H V) (u : H) (v : V) :
    (row A).f (F A ((col A).f (u,v))) = (schur A u, A.T.f v) := by
  change (row A).f (F A (u,v+A.T.g (A.y u))) = _
  rw [row_formula, A.T.f.add, A.T.right, add_sub_cancel]

def over (H : Space) (M : Auto V) : Auto (direct H V) where
  f := join (first H V) (M.f.comp (second H V))
  g := join (first H V) (M.g.comp (second H V))
  left z := Prod.ext rfl (M.left z.2)
  right z := Prod.ext rfl (M.right z.2)

variable (A B : Border H V)

def W := B.T.comp A.T.inv
def C := (row B).inv.comp ((over H (W A B)).comp (row A))
def Q := (col B).comp (col A).inv

theorem C_formula (u : H) (v : V) :
    (C A B).f (u,v) =
    (u + (A.x (A.T.g v) - B.x (A.T.g v)), B.T.f (A.T.g v)) := by
  change (u + A.x (A.T.g v) + -B.x (B.T.g (B.T.f (A.T.g v))), _) = _
  rw [B.T.left, add_assoc,sub_eq_add_neg]
  rfl

theorem Q_formula (u : H) (v : V) :
    (Q A B).f (u,v) =
    (u,v - (A.T.g (A.y u) - B.T.g (B.y u))) := by
  change (u,v + -A.T.g (A.y u) + B.T.g (B.y u)) = _
  rw [sub_eq_add_neg,sub_eq_add_neg,neg_add,neg_neg,add_assoc]

theorem comparison (s : ∀ u, schur A u = schur B u) (z : direct H V) :
    (C A B).f (F A z) = F B ((Q A B).f z) := by
  have hc : z = (col A).f ((col A).g z) := ((col A).right z).symm
  rw [hc]
  generalize (col A).g z = y
  obtain ⟨u,v⟩ := y
  change (row B).g ((over H (W A B)).f ((row A).f (F A ((col A).f (u,v))))) =
    F B ((col B).f ((col A).g ((col A).f (u,v))))
  rw [diagonalize, (col A).left,s]
  change (row B).g (schur B u, B.T.f (A.T.g (A.T.f v))) = _
  rw [A.T.left, ← diagonalize, (row B).left]

theorem normalized_row (z : direct H V) :
    ((row B).f ((C A B).f z)).1 = ((row A).f z).1 := by
  change ((row B).f ((row B).g ((over H (W A B)).f ((row A).f z)))).1 = _
  rw [(row B).right]
  rfl

theorem no_hub_change (hx : A.x = B.x) (z : direct H V) :
    (C A B).f z = (over H (W A B)).f z := by
  obtain ⟨u,v⟩ := z
  rw [C_formula, hx,sub_self,add_zero]
  rfl

/-- Only basic determinant laws are needed.  The cofactors themselves can
be viewed as determinants of the whole module after replacing the hub by I. -/
structure Det (H V : Space) (D : Type) [Mul D] [OfNat D 1] where
  det : Hom (direct H V) (direct H V) → D
  one_mul : ∀ x : D, 1 * x = x
  mul_one : ∀ x : D, x * 1 = x
  mul : ∀ g f, det (Hom.comp g f) = det g * det f
  upper_one : ∀ a : Hom V H, det (moveLeft a).f = 1
  lower_one : ∀ a : Hom H V, det (moveRight a).f = 1

variable {D : Type} [Mul D] [OfNat D 1]

theorem hom_ext {X Y : Space} {f g : Hom X Y} (h : ∀ x, f x = g x) :
    f = g := by
  cases f; cases g
  congr
  exact funext h

theorem special (δ : Det H V D)
    (s : ∀ u, schur A u = schur B u)
    (he : δ.det (F A) = δ.det (F B))
    (nz : Function.Injective (fun y => y * δ.det (F A))) :
    δ.det (C A B).f = 1 ∧ δ.det (Q A B).f = 1 ∧
    δ.det (over H A.T).f = δ.det (over H B.T).f := by
  have hq : δ.det (Q A B).f = 1 := by
    change δ.det (((moveRight (B.T.g.comp B.y)).f).comp
      (moveRight (A.T.g.comp A.y).minus).f) = _
    rw [δ.mul, δ.lower_one, δ.lower_one,δ.one_mul]
  have hc : δ.det (C A B).f = 1 := by
    have e : (C A B).f.comp (F A) = (F B).comp (Q A B).f :=
      hom_ext (comparison A B s)
    have h := congrArg δ.det e
    rw [δ.mul, δ.mul,hq,δ.mul_one,← he] at h
    apply nz
    exact h.trans (δ.one_mul _).symm
  refine ⟨hc,hq,?_⟩
  have hw : δ.det (over H (W A B)).f = 1 := by
    change δ.det ((moveLeft (B.x.comp B.T.g).minus).f.comp
      ((over H (W A B)).f.comp (moveLeft (A.x.comp A.T.g)).f)) = 1 at hc
    rwa [δ.mul,δ.mul,δ.upper_one,δ.upper_one,δ.one_mul,δ.mul_one] at hc
  have e : (over H (W A B)).f.comp (over H A.T).f = (over H B.T).f := by
    apply hom_ext
    intro z
    exact Prod.ext rfl (congrArg B.T.f.fn (A.T.left z.2))
  have h := congrArg δ.det e
  rwa [δ.mul,hw,δ.one_mul] at h

end SFTDimension.Comparison
