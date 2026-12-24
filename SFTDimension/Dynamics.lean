import SFTDimension.Bipartite

/-! Two-sided edge shifts and finite-window conjugacies. Equal windows
at different centers yield equal output symbols. This includes covariance.
No topology library and no matrix classification theorem are assumed. -/
namespace SFTDimension
open Bipartite
variable {d e f : Nat} {A : Mat d d} {B : Mat e e} {C : Mat f f}

@[ext] structure Point (A : Mat d d) where
  word : Int → Arrow A
  next : ∀ i, (word i).dst = (word (i+1)).src

namespace Point
def shift (x : Point A) (n : Int) : Point A where
  word i := x.word (n+i)
  next i := by rw [← Int.add_assoc]; exact x.next _
end Point

/-- Symmetric radii in symbols, in the original time. -/
def Local (r : Nat) (F : Point A → Point B) : Prop :=
  ∀ (x y : Point A) (i j : Int),
    (∀ k : Int, -(r:Int) ≤ k → k ≤ r → x.word (i+k) = y.word (j+k)) →
    (F x).word i = (F y).word j

theorem Local.comp {r s} {F : Point A → Point B} {G : Point B → Point C}
    (h : Local r F) (g : Local s G) : Local (r+s) (G ∘ F) := by
  intro x y i j agree
  apply g
  intro k lo hi
  apply h
  intro l lo' hi'
  rw [Int.add_assoc,Int.add_assoc]
  exact agree _ (by omega) (by omega)

theorem Local.shift {r} {F : Point A → Point B} (h : Local r F) (x : Point A) (n : Int) :
    F (x.shift n) = (F x).shift n := by
  apply Point.ext; funext i
  apply h (x.shift n) x i (n+i)
  intro k _ _
  exact congrArg x.word (Int.add_assoc n i k).symm

structure BlockIso (A : Mat d d) (B : Mat e e) where
  act : Point A → Point B
  inv : Point B → Point A
  left : ∀ x, inv (act x) = x
  right : ∀ y, act (inv y) = y
  m : Nat
  n : Nat
  forward : Local m act
  backward : Local n inv

def BlockIso.ident (A : Mat d d) : BlockIso A A :=
  let loc : Local 0 (@id (Point A)) := by
    intro x y i j h
    simpa using h 0 (by omega) (by omega)
  ⟨id,id,fun _ => rfl,fun _ => rfl,0,0,loc,loc⟩

def BlockIso.thenIso (F : BlockIso A B) (G : BlockIso B C) : BlockIso A C :=
  ⟨G.act ∘ F.act, F.inv ∘ G.inv,
    by intro x; simp [G.left,F.left], by intro y; simp [F.right,G.right],
    F.m+G.m,G.n+F.n,F.forward.comp G.forward,G.backward.comp F.backward⟩

def BlockIso.flip (F : BlockIso A B) : BlockIso B A :=
  ⟨F.inv,F.act,F.right,F.left,F.n,F.m,F.backward,F.forward⟩

theorem BlockIso.period (F : BlockIso A B) (x : Point A) (n : Int) :
    (F.act x).shift n = F.act x ↔ x.shift n = x := by
  rw [← F.forward.shift]
  constructor
  · intro h
    simpa only [F.left] using congrArg F.inv h
  · exact congrArg _
namespace Bipartite
variable {R : Mat d e} {S : Mat e d}
variable (rs : R.thenM S = A) (sr : S.thenM R = B)

/-- Normalized regrouping (r_i,s_i) to (s_i,r_{i+1}). -/
def slide (x : Point A) : Point B where
  word i := pack sr ⟨(unpack rs (x.word i)).right,(unpack rs (x.word (i+1))).left,
    (fields rs _).2.trans ((x.next i).trans (fields rs _).1.symm)⟩
  next i := (unpack rs (x.word (i+1))).ok

theorem slide_local : Local 1 (slide rs sr) := by
  intro x y i j h
  have a : x.word i = y.word j := by simpa using h 0 (by omega) (by omega)
  have b := h 1 (by omega) (by omega)
  simp only [slide]
  congr 1
  simp only [a,b]

theorem slide_twice (x : Point A) :
    slide sr rs (slide rs sr x) = x.shift 1 := by
  apply Point.ext; funext i
  simp only [slide,unpack_pack,Point.shift]
  rw [Int.add_comm 1 i]
  exact pack_unpack rs _

/-- Swapping the two factors gives the inverse only after a one-step delay. -/
def elementary : BlockIso A B where
  act := slide rs sr
  inv y := (slide sr rs y).shift (-1)
  left x := by
    rw [slide_twice]
    apply Point.ext; funext i
    exact congrArg x.word (by omega : (1:Int) + (-1+i) = i)
  right y := by
    rw [(slide_local rs sr).shift,slide_twice]
    apply Point.ext; funext i
    exact congrArg y.word (by omega : (1:Int) + (-1+i) = i)
  m := 1
  n := 1
  forward := slide_local rs sr
  backward := by
    intro x y i j h
    have a := h (-1) (by omega) (by omega)
    rw [Int.add_comm i,Int.add_comm j] at a
    have b : x.word i = y.word j := by simpa using h 0 (by omega) (by omega)
    simp only [Point.shift,slide]
    congr 1
    simp only [a, show -1+i+1=i by omega, show -1+j+1=j by omega,b]

end Bipartite

/-- Every positive SSE chain produces mutual local rules on the two full
edge spaces. No primitivity or irreducibility is required. -/
theorem Strong.block (h : Strong A B) : Nonempty (BlockIso A B) := by
  induction h with
  | refl => exact ⟨.ident _⟩
  | step _ _ rs sr => exact ⟨Bipartite.elementary rs sr⟩
  | trans _ _ ih jh =>
    obtain ⟨F⟩ := ih
    obtain ⟨G⟩ := jh
    exact ⟨F.thenIso G⟩

end SFTDimension
