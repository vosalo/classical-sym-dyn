import SFTDimension.RenameSG

/-!
# Reassociation of packed triples

The two ways to number a composite of three arrows may give different
copy indices. The following permutation changes the grouping while
preserving the outer vertices and each of the three underlying arrows.
-/

namespace SFTDimension.Associator
open Bipartite RenameSG

variable {a b c : Nat} {R : Mat a b} {T : Mat b c} {W : Mat c a}
  {A : Mat a a} {Z : Mat a c} {S : Mat b a}

/-- A packed arrow is determined by the two arrows it decodes to. -/
theorem unpack_ext (rt : R.thenM T = Z) {x y : Arrow Z}
    (hl : (unpack rt x).left = (unpack rt y).left)
    (hr : (unpack rt x).right = (unpack rt y).right) : x = y := by
  have tile_ext (u v : Tile R T) (l : u.left = v.left) (r : u.right = v.right) : u = v := by
    cases u
    cases v
    congr
  rw [← pack_unpack rt x, ← pack_unpack rt y, tile_ext _ _ hl hr]

variable (rt : R.thenM T = Z) (tw : T.thenM W = S)
  (zw : Z.thenM W = A) (rs : R.thenM S = A)

private def rightGroup (e : Arrow A) : Arrow A :=
  let pair := unpack zw e
  let head := unpack rt pair.left
  let tail : Tile T W := ⟨head.right, pair.right, (fields rt pair.left).2.trans pair.ok⟩
  pack rs ⟨head.left, pack tw tail, head.ok⟩

private def leftGroup (e : Arrow A) : Arrow A :=
  let pair := unpack rs e
  let tail := unpack tw pair.right
  let head : Tile R T := ⟨pair.left, tail.left, pair.ok.trans (fields tw pair.right).1.symm⟩
  pack zw ⟨pack rt head, tail.right, tail.ok⟩

/-- Repack the arrow corresponding to ((r,t),w) as (r,(t,w)). -/
def assoc : Relabel A where
  p :=
    { act := rightGroup rt tw zw rs
      undo := leftGroup rt tw zw rs
      left := by
        intro e
        apply unpack_ext zw
        · apply unpack_ext rt <;> simp only [leftGroup, rightGroup, unpack_pack]
        · simp only [leftGroup, rightGroup, unpack_pack]
      right := by
        intro e
        apply unpack_ext rs
        · simp only [leftGroup, rightGroup, unpack_pack]
        · apply unpack_ext tw <;> simp only [leftGroup, rightGroup, unpack_pack] }
  src e := (fields rt (unpack zw e).left).1.trans (fields zw e).1
  dst e := (fields zw e).2

@[simp] theorem assoc_left (e : Arrow A) :
    (unpack rs ((assoc rt tw zw rs).p.act e)).left =
      (unpack rt (unpack zw e).left).left := by
  simp only [assoc, rightGroup, unpack_pack]

@[simp] theorem assoc_middle (e : Arrow A) :
    (unpack tw (unpack rs ((assoc rt tw zw rs).p.act e)).right).left =
      (unpack rt (unpack zw e).left).right := by
  simp only [assoc, rightGroup, unpack_pack]

@[simp] theorem assoc_right (e : Arrow A) :
    (unpack tw (unpack rs ((assoc rt tw zw rs).p.act e)).right).right =
      (unpack zw e).right := by
  simp only [assoc, rightGroup, unpack_pack]

@[simp] theorem undo_left (e : Arrow A) :
    (unpack rt (unpack zw ((assoc rt tw zw rs).p.undo e)).left).left =
      (unpack rs e).left := by
  simp only [assoc, leftGroup, unpack_pack]

@[simp] theorem undo_middle (e : Arrow A) :
    (unpack rt (unpack zw ((assoc rt tw zw rs).p.undo e)).left).right =
      (unpack tw (unpack rs e).right).left := by
  simp only [assoc, leftGroup, unpack_pack]

@[simp] theorem undo_right (e : Arrow A) :
    (unpack zw ((assoc rt tw zw rs).p.undo e)).right =
      (unpack tw (unpack rs e).right).right := by
  simp only [assoc, leftGroup, unpack_pack]

end SFTDimension.Associator
