import SFTDimension.StreamAction
import SFTDimension.DelaySort

/-!
# Transporting logical polynomial words to physical rectangles

The section and retraction include the logical coordinates in a larger
board. They need not be coordinate maps or square matrices. Four
ordinary positions with equal supplier coefficients suffice whenever
each transported row and column touches at most one of them.
-/
namespace SFTDimension.Stream.Physical
open Whitehead PresentationModel Precision LayerSymbol DirectCut Shear
open Lean.Grind AddCommMonoid AddCommGroup
variable {d e h p : Nat} {W : Space}

theorem diagonal (i : Idx e) (x : T) : proj i (ins i x) = x := by
  apply PresentationModel.ext
  intro n; funext j
  rw [show j=0 by omega]
  exact (ins_code x i i n).trans (if_pos rfl)

/-- The only two possible row supports of a split are a pair of marked
positions or its complement. -/
def pairProj (i j : Idx e) : Hom (Board e) (Board e) :=
  ((ins i).comp (proj i)).plus ((ins j).comp (proj j))

def Supports (m : Fin 4 → Idx e) (P : Hom (Board e) (Board e)) : Prop :=
  ∃ i j : Fin 4, i ≠ j ∧
    (P = pairProj (m i) (m j) ∨ P = opp (pairProj (m i) (m j)))

theorem pairEval (i j k : Idx e) (x : Board e) :
    proj k (pairProj i j x) =
      (if k=i then proj i x else 0) + (if k=j then proj j x else 0) := by
  rw [pairProj,Hom.plus_fn,Hom.comp_fn,Hom.comp_fn,Hom.add]
  congr 1
  · split
    next eq => subst k; exact diagonal _ _
    next ne => exact proj_zero (Ne.symm ne) _
  · split
    next eq => subst k; exact diagonal _ _
    next ne => exact proj_zero (Ne.symm ne) _

/-- Coordinate-level rectangle condition on every scalar entry. -/
theorem pairSupport (i j : Idx e) (ne : i ≠ j) (k : Idx e) (x : T) :
    pairProj i j (ins k x) = if k=i ∨ k=j then ins k x else 0 := by
  rw [pairProj,Hom.plus_fn,Hom.comp_fn,Hom.comp_fn]
  by_cases a : k=i
  · subst k; rw [diagonal,proj_zero ne,Hom.zero,add_zero,if_pos (Or.inl rfl)]
  by_cases b : k=j
  · subst k; rw [diagonal,proj_zero a,Hom.zero,zero_add,if_pos (Or.inr rfl)]
  rw [proj_zero a,proj_zero b,Hom.zero,Hom.zero,zero_add,if_neg (by simp [a,b])]

def sparePair (i j : Idx e) (ne : i ≠ j) (l : Hom (Board e) W)
    (same : ∀ x, l (ins i x) = l (ins j x)) : Spare (pairProj i j) l T where
  d := (ins i).plus (ins j).minus
  g := proj i
  pair x := by
    rw [Hom.plus_fn,Hom.minus_fn,Hom.add,Hom.neg,diagonal,proj_zero ne.symm,neg_zero,add_zero]
  col x := by
    rw [Hom.plus_fn,Hom.minus_fn,Hom.add,Hom.neg,pairSupport i j ne,pairSupport i j ne,
      if_pos (Or.inl rfl),if_pos (Or.inr rfl)]
  row x := by rw [pairEval,if_pos rfl,if_neg ne,add_zero]
  killed x := by rw [Hom.plus_fn,Hom.minus_fn,Hom.add,Hom.neg,same,add_neg_cancel]

theorem twoAway (x y : Fin 4) :
    ∃ a b : Fin 4, a ≠ b ∧ a ≠ x ∧ a ≠ y ∧ b ≠ x ∧ b ≠ y := by
  have fresh (x y z : Fin 4) : ∃ a : Fin 4, a ≠ x ∧ a ≠ y ∧ a ≠ z := by
    apply Classical.byContradiction; intro f
    have e (i : Fin 4) : i = x ∨ i = y ∨ i = z := by
      by_cases a : i=x
      · exact .inl a
      by_cases b : i=y
      · exact .inr (.inl b)
      exact .inr (.inr (Classical.byContradiction fun c => f ⟨i,a,b,c⟩))
    have := e 0
    have := e 1
    have := e 2
    have := e 3
    omega
  obtain ⟨a,i,j,_⟩ := fresh x y x
  obtain ⟨b,k,l,t⟩ := fresh x y a
  exact ⟨a,b,t.symm,i,j,k,l⟩

structure Embedding (d e : Nat) (l : Hom (Board e) W) where
  f : Hom (Board d) (Board e)
  g : Hom (Board e) (Board d)
  gf : ∀ x, g (f x) = x
  killed : Kills l f
  m : Fin 4 → Idx e
  distinct : Function.Injective m
  equal : ∀ a b x, l (ins (m a) x) = l (ins (m b) x)
  column : ∀ i, ∃ a : Fin 4, ∀ b, b ≠ a → ∀ x, proj (m b) (f (ins i x)) = 0
  row : ∀ j, ∃ a : Fin 4, ∀ b, b ≠ a → ∀ x, proj j (g (ins (m b) x)) = 0

namespace Embedding
variable {l : Hom (Board e) W} (D : Embedding d e l)

def lifted (A : Hom (Board d) (Board d)) :=
  step (D.f.comp ((A.plus (Hom.ident _).minus).comp D.g))

theorem lifted_eval (A : Hom (Board d) (Board d)) (x : Board e) :
    D.lifted A x = x + D.f (A (D.g x) + -D.g x) := rfl

theorem lifted_g (A : Hom (Board d) (Board d)) (x : Board e) :
    D.g (D.lifted A x) = A (D.g x) := by
  rw [lifted_eval,D.g.add,D.gf,add_left_comm,add_neg_cancel,add_zero]

theorem lifted_one : D.lifted (Hom.ident _) = Hom.ident _ := by
  apply Shear.ext; intro x
  rw [lifted_eval,Hom.ident_fn,add_neg_cancel,Hom.zero,add_zero,Hom.ident_fn]

theorem lifted_mul (A B : Hom (Board d) (Board d)) :
    D.lifted (A.comp B) = (D.lifted A).comp (D.lifted B) := by
  apply Shear.ext; intro x
  rw [Hom.comp_fn,D.lifted_eval A,lifted_g,lifted_eval,lifted_eval,Hom.comp_fn,
    add_assoc,←D.f.add,add_comm (B _),add_assoc (-D.g x),add_left_comm (B _),
    add_neg_cancel,add_zero,add_comm (-D.g x)]

theorem lifted_root (i j : Idx d) (ij : i ≠ j) (hp : 2*h ≤ p) :
    Shear.Word (Supports D.m) l h 4 (D.lifted (letter i j p).f) := by
  obtain ⟨x,hx⟩ := D.column i
  obtain ⟨y,hy⟩ := D.row j
  obtain ⟨a,b,ab,ax,ay,bx,by'⟩ := twoAway x y
  let P := pairProj (D.m a) (D.m b)
  let u := D.f.comp (ins i)
  let v := (proj j).comp D.g
  have pu : Kills P u := by
    intro z
    simp only [P,u,pairProj,Hom.plus_fn,Hom.comp_fn,hx a ax,hx b bx,Hom.zero,add_zero]
  have vp : Kills v P := by
    intro z
    simp only [P,v,pairProj,Hom.plus_fn,Hom.comp_fn,Hom.add,hy a ay,hy b by',add_zero]
  have vu : Kills v u := by
    intro z
    simp only [u,v,Hom.comp_fn,D.gf,proj_zero ij]
  have late : Deep h (T.power (p-h)) := by
    intro z
    exact DirectCut.weaken (show Multiple (p-h) (T.power (p-h) z) from ⟨z,rfl⟩) (by omega)
  have w := one_split (Z:=Supports D.m) (l:=l)
    (sparePair _ _ (fun t => ab (D.distinct t)) l (D.equal a b))
    ⟨a,b,ab,.inl rfl⟩ ⟨a,b,ab,.inr rfl⟩ pu vp vu
    (fun z => D.killed (ins i z)) (T.power h) (T.power (p-h)) (fun z => ⟨z,rfl⟩) late
  have eq : D.lifted (letter i j p).f = step (u.comp ((T.power h).comp ((T.power (p-h)).comp v))) := by
    apply Shear.ext
    intro z
    rw [lifted_eval,letter,dif_neg ij]
    change z + D.f (D.g z + ins i (T.power p (proj j (D.g z))) + -D.g z) =
      z + D.f (ins i (T.power h (T.power (p-h) (proj j (D.g z)))))
    rw [add_comm (D.g z),add_assoc,add_neg_cancel,add_zero,←DirectCut.power_add,
      Nat.add_sub_of_le (by omega)]
  exact eq.symm ▸ w

theorem lifted_zero (h : Nat) :
    Shear.Word (Supports D.m) l h 1 (D.lifted (Hom.ident _)) := by
  let z := Slots.nil (Board e) (Board e)
  have e₀ : D.lifted (Hom.ident _) = step z := by
    rw [lifted_one]; apply Shear.ext; intro x; exact (add_zero _).symm
  rw [e₀]
  exact .one ⟨0,1,by decide,.inl rfl⟩ ⟨fun _ => Hom.zero _,fun _ => rfl⟩
    (fun _ => l.zero) (fun _ => ⟨0,(Hom.zero _).symm⟩)

theorem lifted_inverse {U : Auto (Board d)} {n : Nat}
    (w : Shear.Word (Supports D.m) l h n (D.lifted U.f)) :
    Shear.Word (Supports D.m) l h n (D.lifted U.g) := by
  obtain ⟨X,p,_,r⟩ := w.invert
  have inv : U.f.comp U.g = Hom.ident _ := Shear.ext U.right
  have m : (D.lifted U.f).comp (D.lifted U.g) = Hom.ident _ := by
    rw [←lifted_mul,inv,lifted_one]
  have e : X = D.lifted U.g := by
    apply Shear.ext
    intro x
    have e₁ := r ((D.lifted U.g) x)
    change X (((D.lifted U.f).comp (D.lifted U.g)) x) = _ at e₁
    rw [m,Hom.ident_fn] at e₁
    exact e₁
  exact e ▸ p

/-- Count a zero or diagonal generator as one harmless identity rectangle.
Every genuine signed monomial consumes four rectangles. -/
def cost : Stream.Word d → Nat
  | .one => 1
  | .e i j _ _ => if i=j then 1 else 4
  | .mul a b => cost a + cost b

theorem physical {w : Stream.Word d} (e : Poly.DelaySort.Delayed (2*h) w) :
    Shear.Word (Supports D.m) l h (cost w) (D.lifted (run w).f) := by
  induction e with
  | one => exact D.lifted_zero h
  | e i j p s hp =>
    rw [cost]
    split
    next ij =>
      subst j
      rw [run,letter,dif_pos rfl]
      cases s <;> exact D.lifted_zero h
    next ij =>
      cases s
      · exact D.lifted_root i j ij hp
      · exact D.lifted_inverse (U:=letter i j p) (D.lifted_root i j ij hp)
  | @mul a b _ _ i j =>
    change Shear.Word _ _ _ (cost a + cost b) (D.lifted ((run a).f.comp (run b).f))
    rw [lifted_mul]
    exact .comp i j

end Embedding
end SFTDimension.Stream.Physical
