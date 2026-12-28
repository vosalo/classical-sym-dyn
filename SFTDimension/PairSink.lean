import SFTDimension.PairCompress
import SFTDimension.LagBound

/-! Delete the zero rows of a prescribed rectangular factor. The
identity path padded on the reverse side admits a simultaneous
restriction with the whole graph on the left and the nonzero rows on
the right. Only the two indicated matrix equations are needed. -/
namespace SFTDimension.ExactPair
open Bipartite ArithMixDescent BridgeTransport MultiBridgeImage
variable {d e k : Nat} {A : Mat d d} {B : Mat e e} {R : Mat d e} {S : Mat e d}

theorem drop_rows_of_support (fw : A.thenM R = R.thenM B)
    (support : ∀ i j, 0 < mult (A.pow k) i j → ∃ l, 0 < mult R i l) :
    ∃ (f : Nat) (u : Fin f → Fin d),
      PairedProduct A (sub u u A) (sub id u (Mat.id d)) (sub u id (A.pow k)) k ∧
      (sub id u (Mat.id d)).thenM (sub u id R) = R ∧
      Listing ⟨fun _ => True, fun i => ∃ j, 0 < mult R i j⟩ u := by
  classical
  let Z : Zone d := ⟨fun _ => True, fun i => ∃ j, 0 < mult R i j⟩
  have p : Links (whole d) Z (Mat.id d) := fun _ _ _ => ⟨fun _ => trivial,fun _ => trivial⟩
  have q : Links Z (whole d) (A.pow k) := by
    intro i j h
    exact ⟨fun _ => trivial,fun _ => support i j h⟩
  have r : Links Z (whole e) R := fun _ j t => ⟨fun _ => trivial,fun _ => ⟨j,t⟩⟩
  have a : Links (whole d) (whole d) A := fun _ _ _ => ⟨id,id⟩
  have b : Links Z Z A := by
    intro i j t
    refine ⟨id,?_⟩
    rintro ⟨l,u⟩
    have v := then_pos t u
    rw [fw] at v
    obtain ⟨m,w,_⟩ := split_pos v
    exact ⟨m,w⟩
  by_cases hk : k = 0
  · subst k
    have z : Listing Z id := by
      refine ⟨fun _ => trivial,fun i => (q i i ?_).2 trivial,fun _ _ => rfl⟩
      simp [Mat.pow,Mat.id,mult,unitVec]
    refine ⟨d,id,?_,((Listing.whole d).mul z (Listing.whole e) p r).trans (sub_self _),z⟩
    rw [sub_id,sub_id,sub_id]
    exact .nil _
  let mask (i : Fin d) := decide (Z.src i ∧ Z.dst i)
  have z : Listing Z (kept mask).get := Listing.kept mask (by intro i; simp [mask])
  have w : PairedProduct A A (Mat.id d) (A.pow k) k := by
    have v := (PairedProduct.nil A).padL k
    rw [Nat.zero_add] at v
    exact v
  have step := restrict_both w (Nat.pos_of_ne_zero hk) a b p q (Listing.whole d) z
  rw [sub_id] at step
  exact ⟨_,_,step,((Listing.whole d).mul z (Listing.whole e) p r).trans (sub_self _),z⟩

theorem drop_rows_exact (fw : A.thenM R = R.thenM B) (rs : R.thenM S = A.pow k) :
    ∃ (f : Nat) (u : Fin f → Fin d),
      PairedProduct A (sub u u A) (sub id u (Mat.id d)) (sub u id (A.pow k)) k ∧
      (sub id u (Mat.id d)).thenM (sub u id R) = R ∧
      Listing ⟨fun _ => True, fun i => ∃ j, 0 < mult R i j⟩ u := by
  apply drop_rows_of_support fw
  intro i j h
  rw [←rs] at h
  obtain ⟨l,g,_⟩ := split_pos h
  exact ⟨l,g⟩

/-- Zero rows of R are killed in the source by time d, independently
of the lag in the given shift equivalence. -/
theorem drop_rows_bound (h : SE A B R S k) :
    ∃ (f : Nat) (u : Fin f → Fin d),
      PairedProduct A (sub u u A) (sub id u (Mat.id d)) (sub u id (A.pow d)) d ∧
      (sub id u (Mat.id d)).thenM (sub u id R) = R ∧
      Listing ⟨fun _ => True, fun i => ∃ j, 0 < mult R i j⟩ u := by
  have fw : A.thenM R = R.thenM B := Mat.ext (funext h.forward)
  apply drop_rows_of_support fw
  intro i j t
  apply Classical.byContradiction
  intro dead
  have z : R (unitVec i) = fun _ => 0 := by
    funext l
    have e : mult R i l = 0 := Nat.eq_zero_of_not_pos (fun p => dead ⟨l,p⟩)
    rw [←mult_cast, e, Int.natCast_zero]
  have killed : A.pow k (unitVec i) = fun _ => 0 := by
    rw [←h.rs, z, Mat.zero]
  rw [mult, LagBound.kernel_stable killed] at t
  exact Nat.lt_irrefl _ t

theorem drop_rows (h : SE A B R S k) :
    ∃ (f : Nat) (u : Fin f → Fin d) (Y : Mat f f) (P : Mat d f) (Q : Mat f d) (n : Nat),
      n ≤ k ∧ PairedProduct A Y P Q n ∧ P.thenM (sub u id R) = R ∧ Y = sub u u A ∧
      Listing ⟨fun _ => True, fun i => ∃ j, 0 < mult R i j⟩ u := by
  have fw : A.thenM R = R.thenM B := Mat.ext (funext h.forward)
  have rs : R.thenM S = A.pow k := Mat.ext (funext h.rs)
  obtain ⟨f,u,w,r,z⟩ := drop_rows_exact fw rs
  exact ⟨f,u,_,_,_,k,Nat.le_refl _,w,r,rfl,z⟩

#print axioms drop_rows_exact
#print axioms drop_rows_bound
#print axioms drop_rows
end SFTDimension.ExactPair
