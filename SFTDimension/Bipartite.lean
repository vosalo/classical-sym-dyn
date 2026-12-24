import SFTDimension.Strong

/-! The bipartite graph code, including the parallel-edge bijections.
All edges are indexed by actual entries of the matrix. -/
namespace SFTDimension
namespace Bipartite
variable {d e f : Nat} {R : Mat d e} {S : Mat e f} {A : Mat d f}

def mult (R : Mat d e) (i : Fin d) (j : Fin e) := (R (unitVec i) j).toNat

theorem mult_cast (R : Mat d e) (i j) : (mult R i j : Int) = R (unitVec i) j := by
  apply Int.toNat_of_nonneg
  exact R.pos _ (by intro k; unfold unitVec; split <;> simp) j

theorem mul_sum (R : Mat d e) (S : Mat e f) (i j) :
    mult (R.thenM S) i j =
      ((List.finRange e).map (fun k => mult R i k * mult S k j)).sum := by
  have he : S = Mat.fromRows (fun k => S (unitVec k))
      (fun k => S.pos _ (by intro l; unfold unitVec; split <;> simp)) := by
    apply Mat.ext
    apply funext
    apply Mat.by_rows
    intro k
    rw [Mat.fromRows_unit]
  apply Int.natCast_inj.mp
  rw [mult_cast]
  change S (R (unitVec i)) j = _
  conv => lhs; rw [he]
  simp only [Mat.fromRows]
  induction List.finRange e with
  | nil => simp
  | cons k ks ih =>
    simp only [List.map_cons,List.sum_cons,Int.natCast_add,Int.natCast_mul,mult_cast,ih]

structure Arrow (R : Mat d e) where
  src : Fin d
  dst : Fin e
  copy : Fin (mult R src dst)
  deriving DecidableEq

structure Tile (R : Mat d e) (S : Mat e f) where
  left : Arrow R
  right : Arrow S
  ok : left.dst = right.src
  deriving DecidableEq

def fixed (R : Mat d e) (S : Mat e f) (i : Fin d) (j : Fin f) (k : Fin e)
    (r : Fin (mult R i k)) (s : Fin (mult S k j)) : Tile R S :=
  ⟨⟨i,k,r⟩,⟨k,j,s⟩,rfl⟩

def row (R : Mat d e) (S : Mat e f) (i : Fin d) (j : Fin f) (k : Fin e) :=
  (List.finRange (mult R i k)).flatMap fun r =>
    (List.finRange (mult S k j)).map (fixed R S i j k r)

def tiles (R : Mat d e) (S : Mat e f) (i : Fin d) (j : Fin f) : List (Tile R S) :=
  (List.finRange e).flatMap (row R S i j)

theorem row_size (R : Mat d e) (S : Mat e f) (i j k) :
    (row R S i j k).length = mult R i k * mult S k j := by
  unfold row
  have h (l : List (Fin (mult R i k))) :
      (l.flatMap (fun r => (List.finRange (mult S k j)).map (fixed R S i j k r))).length =
        l.length * mult S k j := by
    induction l with
    | nil => simp
    | cons r l ih =>
      rw [List.flatMap_cons,List.length_append, List.length_map, List.length_finRange,
          ih,List.length_cons,Nat.succ_mul,Nat.add_comm]
  rw [h,List.length_finRange]

theorem tiles_size (h : R.thenM S = A) (i j) :
    (tiles R S i j).length = mult A i j := by
  rw [← h,mul_sum,tiles]
  induction List.finRange e with
  | nil => simp
  | cons k l ih => rw [List.flatMap_cons,List.length_append,row_size,ih]; rfl

theorem in_row {i j k} {x : Tile R S} (h : x ∈ row R S i j k) :
    ∃ r s, x = fixed R S i j k r s := by
  obtain ⟨r,_,ht⟩ := List.mem_flatMap.mp h
  obtain ⟨s,_,hx⟩ := List.mem_map.mp ht
  exact ⟨r,s,hx.symm⟩

theorem in_tiles {i j} {x : Tile R S} :
    x ∈ tiles R S i j ↔ x.left.src = i ∧ x.right.dst = j := by
  constructor
  · intro h
    obtain ⟨k,_,hr⟩ := List.mem_flatMap.mp h
    obtain ⟨r,s,rfl⟩ := in_row hr
    exact ⟨rfl,rfl⟩
  · obtain ⟨⟨a,k,r⟩,⟨k',b,s⟩,hk⟩ := x
    change k = k' at hk
    subst k'
    change a = i ∧ b = j → _
    rintro ⟨rfl,rfl⟩
    exact List.mem_flatMap.mpr ⟨k,List.mem_finRange _,List.mem_flatMap.mpr
      ⟨r,List.mem_finRange _,List.mem_map.mpr ⟨s,List.mem_finRange _,rfl⟩⟩⟩

private theorem nd (n : Nat) : (List.finRange n).Nodup := by
  unfold List.Nodup; rw [List.pairwise_iff_getElem]; simp; intros; omega

theorem distinct (R : Mat d e) (S : Mat e f) (i j) : (tiles R S i j).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro k _
    apply List.pairwise_flatMap.mpr
    constructor
    · intro r _
      apply List.pairwise_map.mpr
      refine List.Pairwise.imp ?_ (nd _)
      intro s t ne h
      exact ne (Fin.ext (congrArg (fun x => x.right.copy.val) h))
    · refine List.Pairwise.imp ?_ (nd _)
      intro r r' ne x hx y hy he
      obtain ⟨s,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨s',_,rfl⟩ := List.mem_map.mp hy
      exact ne (Fin.ext (congrArg (fun x => x.left.copy.val) he))
  · refine List.Pairwise.imp ?_ (nd _)
    intro k k' ne x hx y hy he
    obtain ⟨r,s,rfl⟩ := in_row hx
    obtain ⟨r',s',rfl⟩ := in_row hy
    exact ne (congrArg (fun x => x.left.dst) he)

private theorem index {α : Type} [DecidableEq α] (l : List α) (h : l.Nodup)
    (n : Nat) (hn : n < l.length) : l.idxOf l[n] = n := by
  induction l generalizing n with
  | nil => simp at hn
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.nodup_cons.mp h
    cases n with
    | zero => simp
    | succ n =>
      have hn' : n < l.length := by simpa using hn
      have ne : a ≠ l[n] := by
        intro he; exact ha (he.symm ▸ List.getElem_mem hn')
      simp [List.idxOf_cons,show (a == l[n]) = false from beq_eq_false_iff_ne.mpr ne,ih hl n hn']

def unpack (h : R.thenM S = A) (x : Arrow A) : Tile R S :=
  (tiles R S x.src x.dst)[x.copy.val]'(by rw [tiles_size h]; exact x.copy.isLt)

theorem fields (h : R.thenM S = A) (x : Arrow A) :
    (unpack h x).left.src = x.src ∧ (unpack h x).right.dst = x.dst :=
  in_tiles.mp (List.getElem_mem _)

def pack (h : R.thenM S = A) (x : Tile R S) : Arrow A :=
  ⟨x.left.src,x.right.dst,⟨(tiles R S x.left.src x.right.dst).idxOf x, by
    rw [← tiles_size h]
    exact List.idxOf_lt_length_iff.mpr (in_tiles.mpr ⟨rfl,rfl⟩)⟩⟩

@[simp] theorem unpack_pack (h : R.thenM S = A) (x : Tile R S) :
    unpack h (pack h x) = x := by
  have aux {α : Type} [DecidableEq α] (l : List α) (hl : l.Nodup)
      (x : α) (hx : x ∈ l) (hk : l.idxOf x < l.length) : l[l.idxOf x] = x := by
    obtain ⟨⟨n,hn⟩,rfl⟩ := List.get_of_mem hx
    change l[l.idxOf l[n]] = l[n]
    apply congrArg (fun i : Fin l.length => l.get i)
    exact Fin.ext (index l hl n hn)
  exact aux _ (distinct _ _ _ _) x (in_tiles.mpr ⟨rfl,rfl⟩) _

@[simp] theorem pack_unpack (h : R.thenM S = A) (x : Arrow A) :
    pack h (unpack h x) = x := by
  obtain ⟨i,j,⟨n,hn⟩⟩ := x
  have ⟨hi,hj⟩ := fields h ⟨i,j,⟨n,hn⟩⟩
  have hh : n < (tiles R S i j).length := by rw [tiles_size h]; exact hn
  have ext (x y : Arrow A) (h₁ : x.src = y.src) (h₂ : x.dst = y.dst)
      (h₃ : x.copy.val = y.copy.val) : x = y := by
    obtain ⟨i,j,k⟩ := x; obtain ⟨u,v,w⟩ := y
    change i = u at h₁; change j = v at h₂; subst u; subst v
    rw [show k = w from Fin.ext h₃]
  apply ext _ _ hi hj
  change (tiles R S _ _).idxOf _ = n
  rw [hi,hj]
  exact index _ (distinct _ _ _ _) n hh
end Bipartite
end SFTDimension
