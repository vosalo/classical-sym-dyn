import SFTDimension.FedRestriction

/-! Enumerate all sink alignments, including the empty matching. -/
namespace SFTDimension.CycleFire
open Bridge BridgeTransport BridgeDecompose Bipartite MultiBridgeImage ArithMixMod ArithMixReduce LocalDecision

variable {d e f : Nat} {P : Mat d d} {X : Mat d e} {H : Mat e e} {G : Mat f f}
  {E : Mat e f} {F : Mat f e}

private instance decEqMat (A B : Mat d e) : Decidable (A = B) :=
  decidable_of_iff (∀ i j, mult A i j = mult B i j)
    ⟨AllSFT.by_mult, fun h => by rw [h]; intros; rfl⟩

private theorem listed_inverse (a : E.thenM F = Mat.id e) (b : F.thenM E = Mat.id f) :
    E ∈ candidates 2 e f := by
  have bound (i : Fin e) (j : Fin f) : mult E i j < 2 := by
    obtain ⟨k,p,_⟩ := split_pos (show 0 < mult (F.thenM E) j j by
      rw [b]; simp [mult,Mat.id,unitVec])
    have u := Nat.le_trans (Nat.le_mul_of_pos_right _ p) (term_le E F i j k)
    rw [a] at u
    by_cases h : i = k <;> simp [mult,Mat.id,unitVec,h] at u ⊢ <;> omega
  let w : Fin e → Fin f → Fin 2 := fun i j => ⟨_,bound i j⟩
  have eq : Signed.matrix (fun i j => (w i j).val) = E :=
    Signed.mat_ext fun i j => Signed.mult_matrix _ i j
  exact List.mem_map.mpr ⟨w,mem_vectors (mem_vectors List.mem_finRange) _,eq⟩

def alignments (H : Mat e e) (G : Mat f f) : List (Mat e f) :=
  (candidates 2 e f).filter fun E =>
    ((candidates 2 f e).any fun F => decide (E.thenM F = Mat.id e ∧ F.thenM E = Mat.id f)) &&
      decide (H.thenM E = E.thenM G)

theorem mem_alignments : E ∈ alignments H G ↔
    (∃ F, E.thenM F = Mat.id e ∧ F.thenM E = Mat.id f) ∧ H.thenM E = E.thenM G := by
  simp only [alignments,List.mem_filter,Bool.and_eq_true,List.any_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨_,⟨F,_,h⟩,q⟩
    exact ⟨⟨F,h⟩,q⟩
  · rintro ⟨⟨F,a,b⟩,q⟩
    exact ⟨listed_inverse a b,⟨F,listed_inverse b a,a,b⟩,q⟩

theorem alignment_product (h : E ∈ alignments H G) : Product H G E := by
  obtain ⟨⟨F,a,b⟩,q⟩ := mem_alignments.mp h
  refine .edge (elementary_of_factors _ (F.thenM H) ?_ ?_)
  · change (E.thenM F).thenM H = H
    rw [a]; rfl
  · change F.thenM (H.thenM E) = G
    rw [q]
    change (F.thenM E).thenM G = G
    rw [b]; rfl

theorem Fed.rename (a : Fed P X H) (h : E ∈ alignments H G) : Fed P (X.thenM E) G := by
  obtain ⟨⟨F,_,b⟩,q⟩ := mem_alignments.mp h
  obtain ⟨k,c,p⟩ := a
  have w : (upper P X H).thenM (upper (Mat.id d) (zero d f) E) =
      (upper (Mat.id d) (zero d f) E).thenM (upper P (X.thenM E) G) := by
    simp [Bridge.product,q]
  have z : ((upper P X H).pow k).thenM (upper (Mat.id d) (zero d f) E) =
      (upper (Mat.id d) (zero d f) E).thenM ((upper P (X.thenM E) G).pow k) :=
    Mat.ext (funext (Dim.commute_pow (A:=upper P X H) (B:=upper P (X.thenM E) G) (upper (Mat.id d) (zero d f) E) (fun x => congrArg (fun M => M x) w) k))
  simp only [power_upper,Bridge.product,c,id_times,times_zero,zero_times,zero_left,zero_right] at z
  obtain ⟨_,u,v⟩ := upper_injective z
  refine ⟨k,?_,?_⟩
  · have g := congrArg (fun D => F.thenM D) v
    change F.thenM E = (F.thenM E).thenM (G.pow k) at g
    rw [b,id_times] at g
    exact g.symm
  · intro i j
    rw [←u]
    obtain ⟨l,_,s⟩ := split_pos (show 0 < mult (F.thenM E) j j by
      rw [b]; simp [mult,Mat.id,unitVec])
    exact then_pos (p i l) s

#print axioms mem_alignments
#print axioms alignment_product
#print axioms Fed.rename
end SFTDimension.CycleFire
