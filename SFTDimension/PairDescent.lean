import SFTDimension.DenseImage

/-!
Comparison and automorphisms have separate logical roles. This module
proves exactly what sufficiency for prescribed maps adds to ordinary
unmarked sufficiency. It does not assume positivity of signed moves.
-/
namespace SFTDimension.Signed
open OrbitCount Topology
variable {d e : Nat} {A : Mat d d} {B : Mat e e} {n : Nat}

def Compatible (U : Iso A B) := Feasible (count A) (chi U)

def First (A : Mat d d) (B : Mat e e) : Prop :=
  (∃ U : Iso A B, Compatible U) → Conjugate A B

theorem path_compatible {U : Iso A B} (h : Path A B U.act) : Compatible U :=
  Decision.feasible_of_match (necessity A B U h)

theorem chi_diff (U V : Iso A B) (hn : 0 < n) :
    chi (U.thenIso V.flip) n = (chi U n + n - chi V n) % n := by
  let W := U.thenIso V.flip
  have he : (W.thenIso V).act = U.act := funext (fun x => V.right (U.act x))
  have h := chi_ext _ _ he hn
  rw [chi_comp _ _ hn] at h
  have ha := chi_bound W hn
  have hb := chi_bound V hn
  change chi W n = _
  by_cases small : chi W n + chi V n < n
  · rw [Nat.mod_eq_of_lt small] at h
    rw [← h,show ∀ x y : Nat, x+y+n-y = x+n by intros; omega,
      Nat.add_mod_right,Nat.mod_eq_of_lt ha]
  rw [Nat.mod_eq_sub_mod (Nat.le_of_not_gt small),Nat.mod_eq_of_lt (by omega)] at h
  rw [show chi U n + n - chi V n = chi W n by omega,Nat.mod_eq_of_lt ha]

theorem Compatible.diff {U V : Iso A B} (a : Compatible U) (b : Compatible V) :
    Compatible (U.thenIso V.flip) := by
  obtain ⟨s,hs,r⟩ := a
  obtain ⟨t,ht,q⟩ := b
  refine ⟨fun i => s i ^^ t i,?_,?_⟩
  · intro l hl
    by_cases h : s l = true
    · exact hs l h
    exact ht l (by simpa [h] using hl)
  · intro i hi z
    rw [chi_diff _ _ (by omega),r i hi z,q i hi z,offset_sub i hi]

theorem offset_add (hn : 2 ≤ n) (s t : Nat → Bool) :
    (offset n (carry s n) + offset n (carry t n)) % n =
      offset n (carry (fun i => s i ^^ t i) n) := by
  rw [← offset_sub n hn]
  by_cases he : n % 2 = 0
  · cases h : carry t n
    · simp [offset]
    · simp only [offset,if_true]
      congr 1
      omega
  · have e : carry t n = false := by rw [carry,if_neg (by omega),if_neg he]
    simp [offset,e]

theorem Compatible.pre {U : Iso A A} {V : Iso A B} (a : Compatible U) (b : Compatible V) :
    Compatible (U.thenIso V) := by
  obtain ⟨s,hs,r⟩ := a
  obtain ⟨t,ht,q⟩ := b
  refine ⟨fun i => s i ^^ t i,?_,?_⟩
  · intro l hl
    by_cases h : s l = true
    · exact hs l h
    exact ht l (by simpa [h] using hl)
  · intro i hi z
    rw [chi_comp _ _ (by omega),r i hi z,q i hi z,offset_add hi]

/-- With one positive path, sufficiency for all marked maps is exactly
the range problem for the source. This needs no primitivity assumption. -/
theorem descent_at_conjugacy (h : Conjugate A B) :
    Descent A B ↔ Descent A A := by
  obtain ⟨V,p⟩ := strong_iff_path.mp (AllSFT.conjugate_iff.mp h)
  have v := path_compatible (U := V) p
  constructor
  · intro H
    apply descent_iff.mpr
    intro W
    refine ⟨fun q => path_compatible (U := W) q,fun u => ?_⟩
    have r := (descent_iff.mp H (W.thenIso V)).mpr (Compatible.pre (U := W) u v)
    have t := r.append (Path.reverse (U := V) p)
    rw [show V.inv ∘ (W.thenIso V).act = W.act from funext (fun x => V.left _)] at t
    exact t
  · intro H
    apply descent_iff.mpr
    intro W
    refine ⟨fun q => path_compatible (U := W) q,fun u => ?_⟩
    exact (first_path_iff_loop V p W).mpr
      ((descent_iff.mp H _).mpr (Compatible.diff (U := W) u v))

theorem descent_split :
    Descent A B ↔ First A B ∧ ((∃ U : Iso A B, Compatible U) → Descent A A) := by
  constructor
  · intro H
    have first : First A B := by
      rintro ⟨U,u⟩
      exact of_strong ((descent_iff.mp H U).mpr u).strong
    exact ⟨first,fun p => (descent_at_conjugacy (first p)).mp H⟩
  · rintro ⟨first,loop⟩
    by_cases p : ∃ U : Iso A B, Compatible U
    · exact (descent_at_conjugacy (first p)).mpr (loop p)
    · apply descent_iff.mpr
      exact fun U => ⟨fun h => path_compatible (U := U) h,fun h => (p ⟨U,h⟩).elim⟩

end SFTDimension.Signed

