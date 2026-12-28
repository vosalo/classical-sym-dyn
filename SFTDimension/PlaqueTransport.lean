import SFTDimension.TrackedWindows

/-! Local conjugacies transport left-infinite past cylinders to finitely many
past cylinders. We identify the exact image under an elementary traversal.
Counting and independence in the dimension quotient are separate steps. -/
namespace SFTDimension.PlaqueTransport
open Bipartite
variable {d e : Nat} {A : Mat d d} {B : Mat e e}

/-- Same left-infinite past up to, but excluding, coordinate k. -/
def Past (x : Point A) (k : Int) (y : Point A) : Prop :=
  ∀ i : Int, i < k → y.word i = x.word i

theorem Past.refl (x : Point A) (k : Int) : Past x k x := fun _ _ => rfl

theorem Past.symm {x y : Point A} {k : Int} (h : Past x k y) :
    Past y k x := fun i hi => (h i hi).symm

theorem Past.trans {x y z : Point A} {k : Int} (h : Past x k y) (g : Past y k z) :
    Past x k z := fun i hi => (g i hi).trans (h i hi)

theorem Past.mono {x y : Point A} {k l : Int} (h : Past x k y) (hkl : l ≤ k) :
    Past x l y := fun i hi => h i (by omega)

theorem transport_local {f : Point A → Point B} {m : Nat} (hf : Local m f)
    {x y : Point A} {k : Int} (h : Past x k y) :
    Past (f x) (k-m) (f y) := by
  intro i hi
  apply hf y x i i
  intro t lo up
  exact h _ (by omega)

/-- Bounded inverse windows give exact saturation: whether the inverse
belongs to the old plaque is unchanged by replacing the future past
coordinate k+n in the new point. -/
theorem inverse_saturation (F : BlockIso A B) (x : Point A) (k : Int)
    {y z : Point B} (h : Past y (k+F.n) z) :
    Past x k (F.inv y) ↔ Past x k (F.inv z) := by
  have g : Past (F.inv y) k (F.inv z) := by
    have := transport_local F.backward h
    simpa only [show k+(F.n:Int)-(F.n:Int)=k by omega] using this
  exact ⟨fun p => p.trans g,fun p => p.trans g.symm⟩

theorem target_past (F : BlockIso A B) (x : Point A) (k : Int) (y : Point B)
    (h : Past x k (F.inv y)) : Past (F.act x) (k-F.m) y := by
  have := transport_local F.forward h
  rw [F.right] at this
  exact this

variable {R : Mat d e} {S : Mat e d}
variable (rs : R.thenM S=A) (sr : S.thenM R=B)

theorem slide_halves (x : Point A) (i : Int) :
    (unpack sr ((Bipartite.slide rs sr x).word i)).left =
      (unpack rs (x.word i)).right ∧
    (unpack sr ((Bipartite.slide rs sr x).word i)).right =
      (unpack rs (x.word (i+1))).left := by
  simp only [Bipartite.slide,unpack_pack,and_self]

theorem inverse_halves (y : Point B) (i : Int) :
    (unpack rs (((elementary rs sr).inv y).word i)).left =
      (unpack sr (y.word (i-1))).right ∧
    (unpack rs (((elementary rs sr).inv y).word i)).right =
      (unpack sr (y.word i)).left := by
  simp only [elementary,Point.shift,Bipartite.slide,unpack_pack]
  rw [show -1+i=i-1 by omega,show i-1+1=i by omega]
  exact ⟨rfl,rfl⟩

theorem tile_ext {T : Mat d e} {U : Mat e d} (a b : Tile T U)
    (hl : a.left=b.left) (hr : a.right=b.right) : a=b := by
  cases a; cases b; simp_all

/-- Exact elementary image: the old past up to k is carried to the
new past up to k-1 with the S-half of the boundary edge fixed. The
R-half of that edge is free, subject only to admissibility. This
formula is valid without any fullness or irreducibility hypothesis. -/
theorem elementary_plaque (x : Point A) (k : Int) (y : Point B) :
    Past x k ((elementary rs sr).inv y) ↔
      Past (Bipartite.slide rs sr x) (k-1) y ∧
      (unpack sr (y.word (k-1))).left = (unpack rs (x.word (k-1))).right := by
  constructor
  · intro h
    have eq : Bipartite.slide rs sr ((elementary rs sr).inv y)=y :=
      (elementary rs sr).right y
    refine ⟨fun i hi => ?_,?_⟩
    · have h₀ := h i (by omega)
      have h₁ := h (i+1) (by omega)
      rw [←eq]
      simp only [Bipartite.slide,h₀,h₁]
    · have e := (slide_halves rs sr ((elementary rs sr).inv y) (k-1)).1
      rw [eq] at e
      rw [e,h _ (by omega)]
  · rintro ⟨h,g⟩
    have left := (elementary rs sr).left x
    have h₀ : ∀ i, i < k →
        (unpack sr (y.word (i-1))).right =
          (unpack sr ((Bipartite.slide rs sr x).word (i-1))).right := by
      intro i hi
      rw [h _ (by omega)]
    have h₁ : ∀ i, i < k →
        (unpack sr (y.word i)).left =
          (unpack sr ((Bipartite.slide rs sr x).word i)).left := by
      intro i hi
      by_cases last : i=k-1
      · subst i
        rw [g,(slide_halves rs sr x _).1]
      · rw [h _ (by omega)]
    intro i hi
    have a := inverse_halves rs sr y i
    have b := inverse_halves rs sr (Bipartite.slide rs sr x) i
    change (unpack rs (((elementary rs sr).inv (Bipartite.slide rs sr x)).word i)).left = _ ∧
      (unpack rs (((elementary rs sr).inv (Bipartite.slide rs sr x)).word i)).right = _ at b
    change (elementary rs sr).inv (Bipartite.slide rs sr x) = x at left
    rw [left] at b
    have he := tile_ext _ _ (a.1.trans ((h₀ i hi).trans b.1.symm))
      (a.2.trans ((h₁ i hi).trans b.2.symm))
    exact (pack_unpack rs _).symm.trans ((congrArg (pack rs) he).trans (pack_unpack rs _))

/-- The inverse image condition singles out the boundary R-arrow's
source, the former cut vertex, even when some candidate branches are dead. -/
theorem plaque_boundary_source (x : Point A) (k : Int) (y : Point B)
    (h : Past x k ((elementary rs sr).inv y)) :
    (unpack sr (y.word (k-1))).right.src=(x.word k).src := by
  have g := ((elementary_plaque rs sr x k y).mp h).2
  calc
    _ = (unpack sr (y.word (k-1))).left.dst := (unpack sr _).ok.symm
    _ = (unpack rs (x.word (k-1))).right.dst := congrArg Arrow.dst g
    _ = (x.word (k-1)).dst := (fields rs _).2
    _ = (x.word (k-1+1)).src := x.next _
    _ = (x.word k).src := by rw [show k-1+1=k by omega]

end SFTDimension.PlaqueTransport
