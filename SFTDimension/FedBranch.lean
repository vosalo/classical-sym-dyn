import SFTDimension.FedClass
import SFTDimension.BridgeImageEncoding
import SFTDimension.BridgeSigned

/-! Exact unmarked criterion with two primitive components, including
the one-point case. Both diagonal products are needed in general. -/
namespace SFTDimension.CycleFire
open Bridge BridgeTransport BridgeEnds BridgeDecompose BridgeGrowth BridgeSum Bipartite

variable {d e r f : Nat} {P : Mat d d} {Q : Mat r r} {H : Mat e e} {G : Mat f f}
  {X : Mat d e} {Y : Mat r f}

theorem branch_extract (p : Primitive P) (h : Primitive H) (q : Primitive Q)
    (g : Primitive G) (y : PositiveEntry Y)
    (s : Strong (upper P X H) (upper Q Y G)) :
    ∃ D E, Product P Q D ∧ Product H G E ∧ Same P G (X.thenM E) (D.thenM Y) := by
  obtain ⟨W,a⟩ := s.product
  obtain ⟨b,hb,cw,masks,V,m,se,cv⟩ := transport a (down d e) (down_closed P X H)
  have he := BridgeImageEncoding.transported_sink p h q g y hb cw cv se
  subst b
  have low (i : Fin e) (j : Fin r) : mult W (i.natAdd d) (j.castAdd f) = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro pos
    have t := cw _ _ (down_right i) pos
    rw [down_left] at t
    contradiction
  obtain ⟨D,T,E,rfl⟩ := decompose W low
  obtain ⟨pd,pe⟩ := BridgeUnpad.unpad masks
  exact ⟨D,E,pd,pe,T,zero d f,BridgeDecompose.balance se⟩

theorem primitive_transfer (p : Primitive P) (g : Primitive G)
    {W Z U V : Mat d f} (w : PositiveEntry W) (z : PositiveEntry Z)
    (a : Balance P G W Z U V) : Strong (upper P W G) (upper P Z G) := by
  by_cases b : Branching P ∨ Branching G
  · obtain ⟨M,go⟩ := Bridge.thick P G
    obtain ⟨L,full⟩ := simultaneous p g b w z M.toNat
    have middle := go _ _ _ _ (a.spread_all L)
      (by
        rintro ⟨i,j⟩
        have u := (full L (Nat.le_refl _) i j).1

        unfold mult at u
        have v := val_nonneg (spread P G L W) (i,j)
        simp only [val,spread] at v ⊢
        omega)
      (by
        rintro ⟨i,j⟩
        have u := (full L (Nat.le_refl _) i j).2

        unfold mult at u
        have v := val_nonneg (spread P G L Z) (i,j)
        simp only [val,spread] at v ⊢
        omega)
    exact ((enlarge P G L W).trans middle).trans (enlarge P G L Z).symm
  · have c := (no_branching p (fun u => b (.inl u))).2
    have l := (no_branching g (fun u => b (.inr u))).2
    have eq : W = Z := by
      rw [Balance,c,l,id_times,id_times,times_id,times_id] at a
      apply Mat.ext
      funext x j
      have t := congrArg (fun M => M x j) a
      simp only [plus] at t
      omega
    rw [eq]
    exact .refl _

theorem branch_iff (p : Primitive P) (h : Primitive H) (q : Primitive Q)
    (g : Primitive G) (x : PositiveEntry X) (y : PositiveEntry Y) :
    Strong (upper P X H) (upper Q Y G) ↔
      ∃ D E, Product P Q D ∧ Product H G E ∧ Same P G (X.thenM E) (D.thenM Y) := by
  refine ⟨branch_extract p h q g y,?_⟩
  rintro ⟨D,E,pd,pe,U,V,a⟩
  exact BridgeProducts.glue q h pd pe x y a (fun _ _ _ _ => primitive_transfer p g)

#print axioms primitive_transfer
#print axioms branch_extract
#print axioms branch_iff
end SFTDimension.CycleFire
