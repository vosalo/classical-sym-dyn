import SFTDimension.LoopRealize
import SFTDimension.LoopBinary
import SFTDimension.LoopEquations
import SFTDimension.MarkedScalarRange

/-! No oracle for the lag of a shift equivalence. After the finite vertex
matching, only additive equations on nonnegative unknowns remain. -/
namespace SFTDimension.LoopTransfer
open VertexRelabel Bipartite LocalDecision
variable {d e : Nat} {A : Mat d d} {B : Mat e e}

def names (d e : Nat) : List (Names d e) :=
  (vectors (List.finRange e) d).flatMap fun f =>
    (vectors (List.finRange d) e).filterMap fun g =>
      if h : (∀ i, g (f i) = i) ∧ (∀ j, f (g j) = j) then
        some ⟨f,g,h.1,h.2⟩ else none

theorem mem_names (q : Names d e) : q ∈ names d e := by
  refine List.mem_flatMap.mpr ⟨q.sigma,mem_vectors List.mem_finRange _,
    List.mem_filterMap.mpr ⟨q.rho,mem_vectors List.mem_finRange _,?_⟩⟩
  rw [dif_pos (And.intro q.left q.right)]

def indices (d e : Nat) : List (IJ d e) :=
  (List.finRange d).flatMap fun i => (List.finRange e).map fun j => (i,j)

theorem mem_indices (t : IJ d e) : t ∈ indices d e :=
  List.mem_flatMap.mpr ⟨t.1,List.mem_finRange _,List.mem_map.mpr ⟨t.2,List.mem_finRange _,rfl⟩⟩

def equations (d e : Nat) : List (EqIdx d e) :=
  (indices d e).map Sum.inl ++
    ((indices d e).map Sum.inl ++ (List.finRange d).map Sum.inr).map Sum.inr

theorem mem_equations (t : EqIdx d e) : t ∈ equations d e := by
  rcases t with x|(y|z)
  · exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨x,mem_indices _,rfl⟩))
  · exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨.inl y,
      List.mem_append.mpr (.inl (List.mem_map.mpr ⟨y,mem_indices _,rfl⟩)),rfl⟩))
  · exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨.inr z,
      List.mem_append.mpr (.inr (List.mem_map.mpr ⟨z,List.mem_finRange _,rfl⟩)),rfl⟩))

def run (A : Mat d d) (B : Mat e e) : Bool :=
  (names d e).any fun q =>
    LoopBinary.check (indices d e) (equations d e) (lin A B A q) (rhs d e)

theorem run_iff (a : UnitTri A) (b : UnitTri B) :
    run A B = true ↔ Topology.Conjugate A B := by
  rw [AllSFT.conjugate_iff,criterion a b,run,List.any_eq_true]
  apply exists_congr
  intro q
  exact (and_iff_right (mem_names _)).trans
    ((LoopBinary.check_iff _ _ _ _ mem_indices mem_equations (lin_add A B A q)).trans
      (lin_iff A B A q))

theorem all_path (a : UnitTri A) (b : UnitTri B) (U : Iso A B) : Path A B U.act := by
  obtain ⟨k,l,R,S,r,_,h⟩ := U.shift_equivalence
  obtain ⟨m,p⟩ := delayed a b h
  have eq : (A.pow m).thenM R = R.thenM (B.pow m) :=
    Mat.ext (funext (Dim.commute_pow R h.forward m))
  rw [eq] at p
  exact (path_iff_product r).mpr ⟨_,p⟩

theorem all_maps (a : UnitTri A) (b : UnitTri B) (U : Iso A B) :
    ∃ F : BlockIso A B, PlaqueAction.canonical F = U.act :=
  (PreparedActualExistence.realizes_iff_path U).mpr (all_path a b U)

#print axioms run_iff
#print axioms all_maps
end SFTDimension.LoopTransfer
