import SFTDimension.ArithMix
import SFTDimension.FullRange

/-!
Every singular two-by-two nonnegative matrix admits a one-step
equivalence to the one-vertex presentation whose multiplicity is
its trace. This includes the all-zero matrix and nilpotent systems.
It gives both the numerical classification and the realization of
every ordered time isomorphism by an RS traversal.
-/
namespace SFTDimension.ArithMix

open TraceZero Little PeriodicAction

variable {A B : Two}

private def emptyMat (d e : Nat) : Mat d e where
  act _ _ := 0
  add _ _ _ := by simp
  pos _ _ _ := Int.le_refl _

private theorem singular_rank (ha : det A = 0)
    (live : ∃ i j, 0 < A (unitVec i) j) : RankOne A := by
  refine ⟨live,?_⟩
  intro i r j s
  change entry A i j * entry A r s = entry A i s * entry A r j
  unfold det at ha
  rcases two_cases i with rfl|rfl <;> rcases two_cases r with rfl|rfl <;>
    rcases two_cases j with rfl|rfl <;> rcases two_cases s with rfl|rfl <;> grind

/-- An elementary factorization through a one-vertex shift, allowing
zero as the target multiplicity. -/
theorem zero_factor (ha : det A = 0) :
    ∃ (R : Mat 2 1) (S : Mat 1 2), R.thenM S = A ∧ S.thenM R = full (tr A).toNat := by
  by_cases live : ∃ i j, 0 < A (unitVec i) j
  · have step : ∃ R S, SE A (full (tr A).toNat) R S 1 := by
      apply Little.shift (k := 1) (singular_rank ha live)
      intro i j
      change entry (A.thenM A) i j = ((tr A).toNat : Int) * entry A i j
      simp [square_entry, ha, Int.toNat_of_nonneg (tr_nonneg A)]
    obtain ⟨R,S,h⟩ := step
    exact ⟨R,S,Mat.ext (funext h.rs),Mat.ext (funext h.sr)⟩
  · have hz (i j : Fin 2) : entry A i j = 0 :=
      Int.le_antisymm (Int.le_of_not_gt (fun p => live ⟨i,j,p⟩)) (entry_nonneg _ _ _)
    refine ⟨emptyMat 2 1, emptyMat 1 2, ?_, ?_⟩
    · exact Mat.ext (funext (Mat.by_rows (fun i => funext (fun j => (hz i j).symm))))
    · apply Mat.ext
      funext x i
      simp [tr,hz,Mat.thenM,emptyMat,full]

theorem zero_full (ha : det A = 0) : Strong A (full (tr A).toNat) := by
  obtain ⟨R,S,h,g⟩ := zero_factor ha
  exact .step R S h g

theorem zero_block (ha : det A = 0) (ht : tr A = tr B) (hb : det B = 0) :
    ∃ F : BlockIso A B, F.m = 2 ∧ F.n = 2 := by
  obtain ⟨_,_,p,q⟩ := zero_factor ha
  obtain ⟨_,_,r,s⟩ := zero_factor hb
  rw [ht] at q
  exact ⟨(Bipartite.elementary p q).thenIso (Bipartite.elementary s r),rfl,rfl⟩

theorem zero_iff (ha : det A = 0) :
    Topology.Conjugate A B ↔ tr A = tr B ∧ det B = 0 := by
  constructor
  · intro c
    obtain ⟨_,_,_,h⟩ := se_of_conjugate c
    obtain ⟨ht,hd⟩ := invariants_all h
    exact ⟨ht,hd.symm.trans ha⟩
  · rintro ⟨ht,hb⟩
    have q := zero_full ha
    rw [ht] at q
    exact AllSFT.conjugate_iff.mpr (q.trans (zero_full hb).symm)

/-- Extend transfer along a full shift to the empty one-vertex shift.
In that case the target dimension group has a single element. -/
theorem transfer_full {d e n : Nat} {P : Mat d d} {Q : Mat e e}
    (a : Strong P (full n)) (b : Strong Q (full n)) (U : Iso P Q) :
    Path P Q U.act := by
  by_cases hn : 0 < n
  · exact FullRange.transfer hn a b U
  have hn' := Nat.eq_zero_of_not_pos hn
  subst n
  have collapse (x : Dim (full 0)) : x = 0 := by
    obtain ⟨k,v,rfl⟩ := Dim.stage_surj x
    rw [← Dim.stage_move k 1 v]
    have vanish : (full 0).pow 1 v = fun _ => 0 := by
      funext i
      simp [Mat.pow_succ,full]
    rw [vanish, Dim.stage_zero]
  obtain ⟨V,_⟩ := strong_iff_path.mp b
  obtain ⟨W,p⟩ := strong_iff_path.mp (a.trans b.symm)
  have he : W.act = U.act := by
    funext x
    exact (V.left _).symm.trans ((congrArg V.inv
      ((collapse _).trans (collapse _).symm)).trans (V.left _))
  rwa [he] at p

theorem zero_path (ha : det A = 0) (U : Iso A B) : Path A B U.act := by
  obtain ⟨_,_,_,_,_,_,h⟩ := U.shift_equivalence
  obtain ⟨ht,hd⟩ := invariants_all h
  have p := zero_full ha
  rw [ht] at p
  exact transfer_full p (zero_full (hd.symm.trans ha)) U

theorem zero_prescribed (ha : det A = 0) (U : Iso A B) :
    ∃ F, Traversal A B U.act F :=
  path_iff_traversal.mp (zero_path ha U)

end SFTDimension.ArithMix
