import SFTDimension.EdgePart
import SFTDimension.RenameSG

/-!
Parallel-arrow permutations as actual canonical RS traversals.

The first RS step passes to the edge graph. The copy number used by
Bipartite.unpack need not match a separately chosen name for an arrow.
We take the intermediate vertex of unpack itself as the name. A
permutation of those vertices then implements the desired relabelling.
The last step is the exact inverse of the first, with its time delay.
-/
namespace SFTDimension.ParallelTraversal
open Bipartite Williams Williams.EdgeNames PeriodicAction
noncomputable section
open Classical

variable {d n m : Nat} {A : Mat d d}

private theorem incidence {r : Fin n → Fin m → Prop} (x : Arrow (inc r)) :
    r x.src x.dst := by
  have h := Nat.lt_of_lt_of_eq x.copy.isLt (mult_inc r _ _)
  split at h
  · assumption
  · omega

private theorem simple_arrow {r : Fin n → Fin m → Prop} {x y : Arrow (inc r)}
    (hs : x.src = y.src) (ht : x.dst = y.dst) : x = y := by
  obtain ⟨i,j,k⟩ := x
  obtain ⟨a,b,c⟩ := y
  change i = a at hs
  change j = b at ht
  subst a; subst b
  have eq : k = c := by
    apply Fin.ext
    have h := Nat.lt_of_lt_of_eq k.isLt (mult_inc r _ _)
    have g := Nat.lt_of_lt_of_eq c.isLt (mult_inc r _ _)
    split at h <;> split at g <;> omega
  rw [eq]

private def graph (A : Mat d d) := inc (consecutive (A:=A))

/-- The vertex chosen by the actual canonical incidence slide. -/
def vertex (x : Arrow A) : Name A := (unpack (src_dst A) x).right.src

private def tile (v : Name A) : Tile (src A) (dst A) where
  left := ⟨(read v).src,v,⟨0,by simp [src,mult_inc]⟩⟩
  right := ⟨v,(read v).dst,⟨0,by simp [dst,mult_inc]⟩⟩
  ok := rfl

private def letter (v : Name A) : Arrow A := pack (src_dst A) (tile v)

private theorem vertex_letter (v : Name A) : vertex (letter v) = v := by
  unfold vertex letter
  rw [unpack_pack]; rfl

private theorem unique_tile (t : Tile (src A) (dst A)) :
    tile t.right.src = t := by
  obtain ⟨x,y,h⟩ := t
  have hx : x.src = (read x.dst).src := incidence x
  have hy : (read y.src).dst = y.dst := incidence y
  have xl : (tile y.src).left = x := by
    apply simple_arrow (r:=fun i j => i = (read (A:=A) j).src)
    · change (read y.src).src = x.src
      rw [← h,hx]
    · exact h.symm
  have yr : (tile y.src).right = y := by
    apply simple_arrow (r:=fun i j => (read (A:=A) i).dst = j)
    · rfl
    · exact hy
  change tile y.src = ⟨x,y,h⟩
  generalize he : tile y.src = u at *
  cases u
  simp_all

private theorem letter_vertex (x : Arrow A) : letter (vertex x) = x := by
  unfold letter vertex
  rw [unique_tile,pack_unpack]

private def perm (g : RenameSG.Relabel A) (v : Name A) : Name A :=
  vertex (g.p.act (letter v))

private theorem perm_left (g : RenameSG.Relabel A) (v : Name A) :
    perm g.inverse (perm g v) = v := by
  unfold perm
  rw [letter_vertex]
  change vertex (g.p.undo (g.p.act (letter v))) = _
  rw [g.p.left,vertex_letter]

private theorem perm_right (g : RenameSG.Relabel A) (v : Name A) :
    perm g (perm g.inverse v) = v := by
  unfold perm
  rw [letter_vertex]
  change vertex (g.p.act (g.p.undo (letter v))) = _
  rw [g.p.right,vertex_letter]

private theorem src_perm (g : RenameSG.Relabel A) (v : Name A) :
    (read (perm g v)).src = (read v).src := by
  change (letter (perm g v)).src = (letter v).src
  rw [perm,letter_vertex,g.src]

private theorem dst_perm (g : RenameSG.Relabel A) (v : Name A) :
    (read (perm g v)).dst = (read v).dst := by
  change (letter (perm g v)).dst = (letter v).dst
  rw [perm,letter_vertex,g.dst]

private def T (g : RenameSG.Relabel A) : Mat (OrbitCount.alphabet A).length (OrbitCount.alphabet A).length where
  act x i := x (perm g.inverse i)
  add _ _ _ := rfl
  pos _ h i := h (perm g.inverse i)

private theorem T_unit (g : RenameSG.Relabel A) (i : Name A) :
    T g (unitVec i) = unitVec (perm g i) := by
  funext j
  have e : i = perm g.inverse j ↔ perm g i = j := by
    constructor
    · intro h; rw [h,perm_right]
    · intro h; rw [← h,perm_left]
  change unitVec i (perm g.inverse j) = unitVec (perm g i) j
  simp only [unitVec,e]

private theorem RT (g : RenameSG.Relabel A) : (src A).thenM (T g) = src A := by
  apply Mat.ext
  apply funext
  apply Mat.by_rows
  intro i
  funext j
  change src A (unitVec i) (perm g.inverse j) = src A (unitVec i) j
  simp [src,inc,Mat.fromRows_unit,src_perm]

private theorem TS (g : RenameSG.Relabel A) : (T g).thenM (dst A) = dst A := by
  apply Mat.ext
  apply funext
  apply Mat.by_rows
  intro i
  change dst A (T g (unitVec i)) = dst A (unitVec i)
  rw [T_unit]
  funext j
  simp [dst,inc,Mat.fromRows_unit,dst_perm]

private theorem tb (g : RenameSG.Relabel A) : (T g).thenM (graph A) = graph A := by
  unfold graph
  rw [← dst_src]
  change ((T g).thenM (dst A)).thenM (src A) = _
  rw [TS]

private theorem bt (g : RenameSG.Relabel A) : (graph A).thenM (T g) = graph A := by
  unfold graph
  rw [← dst_src]
  change (dst A).thenM ((src A).thenM (T g)) = _
  rw [RT]

private theorem first (A : Mat d d) : SE A (graph A) (src A) (dst A) 1 :=
  elementary_of_factors _ _ (src_dst A) (dst_src A)

private theorem middle (g : RenameSG.Relabel A) : SE (graph A) (graph A) (T g) (graph A) 1 :=
  elementary_of_factors _ _ (tb g) (bt g)

private theorem middle_src (g : RenameSG.Relabel A) (x : Point (graph A)) (i : Int) :
    (((PeriodicAction.slide (middle g)).act x).word i).src = perm g (x.word i).src := by
  let t := unpack (tb g) (x.word i)
  change t.right.src = _
  rw [← t.ok]
  have hs : t.left.src = (x.word i).src := (fields (tb g) _).1
  rw [← hs]
  by_cases h : t.left.dst = perm g t.left.src
  · exact h
  exfalso
  have hz : mult (T g) t.left.src t.left.dst = 0 := by
    rw [mult,T_unit,unitVec,if_neg (Ne.symm h)]
    rfl
  exact Nat.not_lt_zero _ (Nat.lt_of_lt_of_eq t.left.copy.isLt hz)

private theorem commute (g : RenameSG.Relabel A) (x : Point A) :
    (PeriodicAction.slide (middle g)).act ((PeriodicAction.slide (first A)).act x) =
      (PeriodicAction.slide (first A)).act ((RenameSG.code g).act x) := by
  let y := (PeriodicAction.slide (middle g)).act ((PeriodicAction.slide (first A)).act x)
  let z := (PeriodicAction.slide (first A)).act ((RenameSG.code g).act x)
  have heads (i : Int) : (y.word i).src = (z.word i).src := by
    unfold y
    rw [middle_src]
    change perm g (vertex (x.word i)) = vertex (g.p.act (x.word i))
    rw [perm,letter_vertex]
  change y = z
  apply Point.ext
  funext i
  apply simple_arrow (r:=consecutive (A:=A))
  · exact heads i
  · exact (y.next i).trans ((heads (i+1)).trans (z.next i).symm)

/-- Every permutation of parallel arrows is implemented by a three-step
canonical traversal with the identity action on the dimension group. -/
theorem relabel (g : RenameSG.Relabel A) :
    ∃ F : BlockIso A A, Traversal A A id F ∧ F.act = (RenameSG.code g).act := by
  have t := ((Traversal.edge (first A)).append (.edge (middle g))).append (.back (first A))
  have eq : (Dim.delay ∘ Dim.map (dst A) (first A).backward) ∘
      (Dim.map (T g) (middle g).forward ∘ Dim.map (src A) (first A).forward) =
      @id (Dim A) := by
    funext x
    obtain ⟨k,v,rfl⟩ := Dim.stage_surj x
    simp only [Function.comp_apply,Dim.map_stage,Dim.delay_stage,id_eq]
    have rt : T g (src A v) = src A v := congrArg (fun M => M.act v) (RT g)
    rw [rt]
    have rs : dst A (src A v) = A v := congrArg (fun M => M.act v) (src_dst A)
    rw [rs]
    exact Dim.stage_move k 1 v
  rw [eq] at t
  refine ⟨_,t,?_⟩
  funext x
  change (PeriodicAction.slide (first A)).inv ((PeriodicAction.slide (middle g)).act
    ((PeriodicAction.slide (first A)).act x)) = _
  rw [commute,BlockIso.left]

end
end SFTDimension.ParallelTraversal
