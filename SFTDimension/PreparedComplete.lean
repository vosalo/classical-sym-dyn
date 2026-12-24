import SFTDimension.Flexible

/-!
## Exact scope of the repaired endpoint condition

For an elementary factorization RS, SR the three-edge words r,s,r'
give a common presentation. It is an outsplit of the RS presentation
and an insplit of the SR presentation. All extra vertices are isolated.
The argument gives completeness of the enlarged move class, without
a bound on the number of moves or on the ambient vertex count.
-/

namespace SFTDimension.Rectangle
open Bipartite
namespace Common
variable {d e D : Nat} {A : Mat d d} {B : Mat e e} {R : Mat d e} {S : Mat e d}

def arrows (R : Mat d e) : List (Arrow R) :=
  (List.finRange d).flatMap fun i => (List.finRange e).flatMap fun j =>
    (List.finRange (mult R i j)).map (fun c => ⟨i,j,c⟩)

theorem mem (a : Arrow R) : a ∈ arrows R := by
  obtain ⟨i,j,c⟩ := a
  exact List.mem_flatMap.mpr ⟨i,List.mem_finRange _,List.mem_flatMap.mpr
    ⟨j,List.mem_finRange _,List.mem_map.mpr ⟨c,List.mem_finRange _,rfl⟩⟩⟩

private theorem index_inj {α : Type} [DecidableEq α] (l : List α) {x y : α}
    (hx : x ∈ l) (hy : y ∈ l) (e : l.idxOf x = l.idxOf y) : x = y := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    by_cases px : a = x <;> by_cases py : a = y
    · exact px.symm.trans py
    · subst x
      simp [List.idxOf_cons,beq_eq_false_iff_ne.mpr py] at e
    · subst y
      simp [List.idxOf_cons,beq_eq_false_iff_ne.mpr px] at e
    · apply ih
      · exact (List.mem_cons.mp hx).resolve_left (Ne.symm px)
      · exact (List.mem_cons.mp hy).resolve_left (Ne.symm py)
      · simpa [List.idxOf_cons,beq_eq_false_iff_ne.mpr px,beq_eq_false_iff_ne.mpr py] using e

def index (w : (arrows R).length ≤ D) (a : Arrow R) : Fin D :=
  ⟨(arrows R).idxOf a, Nat.lt_of_lt_of_le (List.idxOf_lt_length_iff.mpr (mem a)) w⟩

theorem index_eq {w : (arrows R).length ≤ D} {a b : Arrow R}
    (e : index w a = index w b) : a = b :=
  index_inj _ (mem a) (mem b) (congrArg Fin.val e)

structure Triple (R : Mat d e) (S : Mat e d) where
  x : Arrow R
  y : Arrow S
  z : Arrow R
  xy : x.dst = y.src
  yz : y.dst = z.src

def step (R : Mat d e) (S : Mat e d) (u : d ≤ D) (t : Tile R S) : Edge D :=
  ⟨inc u t.left.src,inc u t.right.dst,0⟩

def mid (w : (arrows R).length ≤ D) (t : Triple R S) : Edge D :=
  ⟨index w t.x,index w t.z,0⟩

theorem tiled (rs : R.thenM S = A) (u : d ≤ D) :
    Move (unit A u) (step R S u) :=
  .rename (unpack rs) (pack rs) (pack_unpack rs) (unpack_pack rs) (fun x =>
    Edge.ext (congrArg (inc u) (fields rs x).1) (congrArg (inc u) (fields rs x).2) rfl)

private theorem inc_eq {u : d ≤ D} {i j : Fin d} (h : inc u i = inc u j) : i = j :=
  Fin.ext (congrArg (@Fin.val D) h)

def forward (u : d ≤ D) (w : (arrows R).length ≤ D) :
    Outsplit (step R S u) (mid (S:=S) w) where
  proj t := ⟨t.x,t.y,t.xy⟩
  copy a := index w a.left
  src _ := rfl
  len _ := rfl
  compatible := by
    intro b a' h
    exact congrArg (inc u) (b.yz.trans (congrArg Arrow.src (index_eq h)))
  lift := by
    intro a b h
    exact ⟨⟨a.left,a.right,b.left,a.ok,inc_eq (u:=u) h⟩, rfl,rfl⟩
  unique := by
    intro b c a' p x y
    have e : b.z = c.z := index_eq (w:=w) (x.trans y.symm)
    have f : b.x = c.x := congrArg Tile.left p
    have g : b.y = c.y := congrArg Tile.right p
    cases b; cases c
    simp only at e f g
    subst_vars
    rfl
  bound := 1
  bounded _ := Int.le_refl _

def backward (v : e ≤ D) (w : (arrows R).length ≤ D) :
    Outsplit (op (step S R v)) (op (mid (S:=S) w)) where
  proj t := ⟨t.y,t.z,t.yz⟩
  copy a := index w a.right
  src _ := rfl
  len _ := rfl
  compatible := by
    intro b a' h
    exact congrArg (inc v) (b.xy.symm.trans (congrArg Arrow.dst (index_eq h)))
  lift := by
    intro a b h
    exact ⟨⟨b.right,a.left,a.right,(inc_eq (u:=v) h).symm,a.ok⟩, rfl,rfl⟩
  unique := by
    intro b c a' p x y
    have e : b.x = c.x := index_eq (w:=w) (x.trans y.symm)
    have f : b.y = c.y := congrArg Tile.left p
    have g : b.z = c.z := congrArg Tile.right p
    cases b; cases c
    simp only at e f g
    subst_vars
    rfl
  bound := 1
  bounded _ := Int.le_refl _
