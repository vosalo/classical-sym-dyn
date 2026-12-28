import SFTDimension.SignedStationaryReps

/-! Compatibility of the canonical bipartite packing with actual disjoint
sums of positive factors. Middle vertices from the other summand have
zero rows, so the copy number is unchanged on each summand. -/
namespace SFTDimension.Signed.StationarySum
open RelationTail Bipartite OrbitCount PeriodBound Periodic PeriodicAction
variable {d e f a b c : Nat}

theorem sumN_then (R : Mat d e) (S : Mat e f) (T : Mat a b) (U : Mat b c) :
    (sumN R T).thenM (sumN S U)=sumN (R.thenM S) (T.thenM U) := by
  apply Mat.ext
  funext x
  change join (S (first (join (R (first x)) (T (last x)))))
      (U (last (join (R (first x)) (T (last x))))) = _
  rw [first_join,last_join]
  rfl

def tileL (R : Mat d e) (S : Mat e f) (T : Mat a b) (U : Mat b c) (x : Tile R S) :
    Tile (sumN R T) (sumN S U) :=
  ⟨arrowL R T x.left, arrowL S U x.right, congrArg left x.ok⟩

def tileR (R : Mat d e) (S : Mat e f) (T : Mat a b) (U : Mat b c) (x : Tile T U) :
    Tile (sumN R T) (sumN S U) :=
  ⟨arrowR R T x.left, arrowR S U x.right, congrArg right x.ok⟩

private theorem finRange_cast {m n : Nat} (h : m=n) :
    List.finRange n=(List.finRange m).map (Fin.cast h) := by
  subst n
  simp

private theorem row_left (R : Mat d e) (S : Mat e f) (T : Mat a b) (U : Mat b c)
    (i : Fin d) (j : Fin f) (k : Fin e) :
    row (sumN R T) (sumN S U) (left i) (left j) (left k) =
      (row R S i j k).map (tileL R S T U) := by
  unfold row
  rw [finRange_cast (mult_ll R T i k).symm,List.flatMap_map,List.map_flatMap]
  congr 1
  funext r
  rw [finRange_cast (mult_ll S U k j).symm,List.map_map,List.map_map]
  rfl

private theorem row_right (R : Mat d e) (S : Mat e f) (T : Mat a b) (U : Mat b c)
    (i : Fin a) (j : Fin c) (k : Fin b) :
    row (sumN R T) (sumN S U) (right i) (right j) (right k) =
      (row T U i j k).map (tileR R S T U) := by
  unfold row
  rw [finRange_cast (mult_rr R T i k).symm,List.flatMap_map,List.map_flatMap]
  congr 1
  funext r
  rw [finRange_cast (mult_rr S U k j).symm,List.map_map,List.map_map]
  rfl

private theorem row_lr_empty (R : Mat d e) (S : Mat e f) (T : Mat a b) (U : Mat b c)
    (i : Fin d) (j : Fin f) (k : Fin b) :
    row (sumN R T) (sumN S U) (left i) (left j) (right k) = [] := by
  unfold row
  have h := finRange_cast (mult_lr R T i k).symm
  rw [h]; rfl

private theorem row_rl_empty (R : Mat d e) (S : Mat e f) (T : Mat a b) (U : Mat b c)
    (i : Fin a) (j : Fin c) (k : Fin e) :
    row (sumN R T) (sumN S U) (right i) (right j) (left k) = [] := by
  unfold row
  have h := finRange_cast (mult_rl R T i k).symm
  rw [h]; rfl

/-- All tiles of a first-summand pair retain their actual enumeration. -/
theorem tiles_left (R : Mat d e) (S : Mat e f) (T : Mat a b) (U : Mat b c)
    (i : Fin d) (j : Fin f) :
    tiles (sumN R T) (sumN S U) (left i) (left j) =
      (tiles R S i j).map (tileL R S T U) := by
  unfold tiles
  rw [finRange_append e b,List.flatMap_append,List.flatMap_map,List.flatMap_map,List.map_flatMap]
  simp only [row_left,row_lr_empty]
  have nil : (List.finRange b).flatMap (fun _ => ([] : List (Tile (sumN R T) (sumN S U)))) = [] := by simp
  rw [nil,List.append_nil]

/-- All tiles of a second-summand pair retain their actual enumeration. -/
theorem tiles_right (R : Mat d e) (S : Mat e f) (T : Mat a b) (U : Mat b c)
    (i : Fin a) (j : Fin c) :
    tiles (sumN R T) (sumN S U) (right i) (right j) =
      (tiles T U i j).map (tileR R S T U) := by
  unfold tiles
  rw [finRange_append e b,List.flatMap_append,List.flatMap_map,List.flatMap_map,List.map_flatMap]
  simp only [row_right,row_rl_empty]
  have nil : (List.finRange e).flatMap (fun _ => ([] : List (Tile (sumN R T) (sumN S U)))) = [] := by simp
  rw [nil,List.nil_append]

private theorem elem_congr {α : Type} {l m : List α} (he : l=m) {i : Nat}
    (hl : i<l.length) (hm : i<m.length) : l[i]=m[i] := by subst m; rfl

theorem unpack_left (R : Mat d e) (S : Mat e f) (T : Mat a b) (U : Mat b c)
    (x : Arrow (R.thenM S)) :
    unpack (sumN_then R S T U) (arrowL (R.thenM S) (T.thenM U) x) =
      tileL R S T U (unpack rfl x) := by
  have old : x.copy.val < (tiles R S x.src x.dst).length := by rw [tiles_size rfl]; exact x.copy.isLt
  have eq := tiles_left R S T U x.src x.dst
  change (tiles (sumN R T) (sumN S U) (left x.src) (left x.dst))[x.copy.val]'_ = _
  calc
    _ = ((tiles R S x.src x.dst).map (tileL R S T U))[x.copy.val]'(by simpa only [List.length_map] using old) :=
      elem_congr eq _ _
    _ = _ := by rw [List.getElem_map]; rfl

theorem unpack_right (R : Mat d e) (S : Mat e f) (T : Mat a b) (U : Mat b c)
    (x : Arrow (T.thenM U)) :
    unpack (sumN_then R S T U) (arrowR (R.thenM S) (T.thenM U) x) =
      tileR R S T U (unpack rfl x) := by
  have old : x.copy.val < (tiles T U x.src x.dst).length := by rw [tiles_size rfl]; exact x.copy.isLt
  have eq := tiles_right R S T U x.src x.dst
  change (tiles (sumN R T) (sumN S U) (right x.src) (right x.dst))[x.copy.val]'_ = _
  calc
    _ = ((tiles T U x.src x.dst).map (tileR R S T U))[x.copy.val]'(by simpa only [List.length_map] using old) :=
      elem_congr eq _ _
    _ = _ := by rw [List.getElem_map]; rfl

theorem pack_left (R : Mat d e) (S : Mat e f) (T : Mat a b) (U : Mat b c)
    (x : Tile R S) :
    pack (sumN_then R S T U) (tileL R S T U x) =
      arrowL (R.thenM S) (T.thenM U) (pack rfl x) := by
  have z := unpack_left R S T U (pack rfl x)
  rw [unpack_pack] at z
  rw [←z,pack_unpack]

theorem pack_right (R : Mat d e) (S : Mat e f) (T : Mat a b) (U : Mat b c)
    (x : Tile T U) :
    pack (sumN_then R S T U) (tileR R S T U x) =
      arrowR (R.thenM S) (T.thenM U) (pack rfl x) := by
  have z := unpack_right R S T U (pack rfl x)
  rw [unpack_pack] at z
  rw [←z,pack_unpack]

variable (R : Mat d e) (S : Mat e d) (T : Mat a b) (U : Mat b a)

def sumCode := elementary (sumN_then R S T U) (sumN_then S R U T)

theorem code_left (x : Point (R.thenM S)) :
    (sumCode R S T U).act ((leftEmbed (R.thenM S) (T.thenM U)).point x) =
      (leftEmbed (S.thenM R) (U.thenM T)).point ((code R S).act x) := by
  apply Point.ext
  funext i
  simp only [sumCode,code,elementary,Bipartite.slide,RankEmbed.point,leftEmbed]
  rw [←pack_left]
  apply congrArg (pack (sumN_then S R U T))
  unfold tileL
  exact (Tile.mk.injEq _ _ _ _ _ _).mpr ⟨
    congrArg Tile.right (unpack_left R S T U (x.word i)),
    congrArg Tile.left (unpack_left R S T U (x.word (i+1)))⟩

theorem code_right (x : Point (T.thenM U)) :
    (sumCode R S T U).act ((rightEmbed (R.thenM S) (T.thenM U)).point x) =
      (rightEmbed (S.thenM R) (U.thenM T)).point ((code T U).act x) := by
  apply Point.ext
  funext i
  simp only [sumCode,code,elementary,Bipartite.slide,RankEmbed.point,rightEmbed]
  rw [←pack_right]
  apply congrArg (pack (sumN_then S R U T))
  unfold tileR
  exact (Tile.mk.injEq _ _ _ _ _ _).mpr ⟨
    congrArg Tile.right (unpack_right R S T U (x.word i)),
    congrArg Tile.left (unpack_right R S T U (x.word (i+1)))⟩

#print axioms unpack_left
#print axioms unpack_right
#print axioms code_left
#print axioms code_right
end SFTDimension.Signed.StationarySum
