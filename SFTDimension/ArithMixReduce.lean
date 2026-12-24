import SFTDimension.ArithMixMod

/-!
Recognition of rectangular nonnegative factorizations A = R S
with a prescribed inner dimension. Even if a factor has unbounded
entries paired with zero rows or columns, reducing both factors
modulo one more than the maximum entry leaves the product unchanged.
The search returns the actual factors on success.
-/
namespace SFTDimension.ArithMixReduce
open Bipartite ArithMixMod LocalDecision

variable {d e r : Nat} {A : Mat d e} {R : Mat d r} {S : Mat r e}

private def entries (A : Mat d e) : List Nat :=
  (List.finRange d).flatMap (fun i => (List.finRange e).map (mult A i))

def cap (A : Mat d e) : Nat := (0 :: entries A).max (by simp)

theorem le_cap (A : Mat d e) (i : Fin d) (j : Fin e) : mult A i j ≤ cap A := by
  have mem : mult A i j ∈ 0 :: entries A := List.mem_cons_of_mem 0
    (List.mem_flatMap.mpr ⟨i,List.mem_finRange _,List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩⟩)
  exact List.le_max_of_mem mem

theorem term_le (R : Mat d r) (S : Mat r e) (i : Fin d) (t : Fin r) (j : Fin e) :
    mult R i t * mult S t j ≤ mult (R.thenM S) i j := by
  rw [mul_sum]
  have aux (l : List (Fin r)) (h : t ∈ l) :
      mult R i t * mult S t j ≤ (l.map (fun k => mult R i k * mult S k j)).sum := by
    induction l with
    | nil => simp at h
    | cons k ks ih =>
      rw [List.map_cons,List.sum_cons]
      rcases List.mem_cons.mp h with rfl|ht
      · exact Nat.le_add_right _ _
      · exact Nat.le_trans (ih ht) (Nat.le_add_left _ _)
  exact aux _ (List.mem_finRange _)

private def cut (n : Nat) (R : Mat d e) : Mat d e :=
  Mat.fromRows (fun i j => ((mult R i j % n : Nat) : Int)) (fun _ _ => Int.natCast_nonneg _)

private theorem cut_entry (n : Nat) (R : Mat d e) (i j) :
    mult (cut n R) i j = mult R i j % n := by
  rw [mult,cut,Mat.fromRows_unit,Int.toNat_natCast]

private theorem cut_mem (n : Nat) (R : Mat d e) : cut (n+1) R ∈ candidates (n+1) d e := by
  let w : Fin d → Fin e → Fin (n+1) :=
    fun i j => ⟨mult R i j % (n+1),Nat.mod_lt _ (Nat.succ_pos _)⟩
  exact List.mem_map.mpr ⟨w,mem_vectors (mem_vectors List.mem_finRange) _,rfl⟩

private theorem cut_term {a b n : Nat} (h : a*b < n) :
    a % n * (b % n) = a*b := by
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  have p := Nat.le_mul_of_pos_right a (Nat.pos_of_ne_zero hb)
  have q := Nat.le_mul_of_pos_left b (Nat.pos_of_ne_zero ha)
  rw [Nat.mod_eq_of_lt (by omega : a < n),Nat.mod_eq_of_lt (by omega : b < n)]

private theorem by_entries (X Y : Mat d e) :
    (∀ i j, mult X i j = mult Y i j) ↔ X = Y := by
  constructor
  · intro h
    apply Mat.ext
    apply funext
    apply Mat.by_rows
    intro i
    funext j
    rw [← mult_cast,← mult_cast,h]
  · rintro rfl i j
    rfl

private theorem cut_exact (h : R.thenM S = A) :
    (cut (cap A+1) R).thenM (cut (cap A+1) S) = A := by
  subst A
  apply (by_entries _ _).mp
  intro i j
  rw [mul_sum,mul_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro k _
  rw [cut_entry,cut_entry]
  exact cut_term (Nat.lt_succ_of_le (Nat.le_trans (term_le R S i k j) (le_cap _ i j)))

/-- The factor list sizes are (cap A + 1)^(d r) and (cap A + 1)^(r e).
Using findSome? avoids forming their entire Cartesian product. -/
def factor (r : Nat) (A : Mat d e) : Option (Mat d r × Mat r e) :=
  let xs := candidates (cap A+1) d r
  let ys := candidates (cap A+1) r e
  xs.findSome? fun X =>
    (ys.find? fun Y => decide (∀ i j, mult (X.thenM Y) i j = mult A i j)).map (Prod.mk X)

theorem factor_sound (h : factor r A = some (R,S)) : R.thenM S = A := by
  obtain ⟨_,X,_,_,hp,_⟩ := List.findSome?_eq_some_iff.mp h
  obtain ⟨Y,hy,eq⟩ := Option.map_eq_some_iff.mp hp
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  have pass := List.find?_some hy
  exact (by_entries _ _).mp (of_decide_eq_true pass)

def Factors (r : Nat) (A : Mat d e) : Prop :=
  ∃ (R : Mat d r) (S : Mat r e), R.thenM S = A

/-- Recognition requires neither a bound on the supplied witnesses nor
any nonzero row or column hypothesis. -/
theorem factor_iff : (factor r A).isSome = true ↔ Factors r A := by
  constructor
  · intro h
    obtain ⟨⟨R,S⟩,hp⟩ := Option.isSome_iff_exists.mp h
    exact ⟨R,S,factor_sound hp⟩
  · rintro ⟨R,S,h⟩
    simp only [factor,List.findSome?_isSome_iff,Option.isSome_map,
      List.find?_isSome,decide_eq_true_eq]
    exact ⟨_,cut_mem (cap A) R,_,cut_mem (cap A) S,(by_entries _ _).mpr (cut_exact h)⟩

instance (r : Nat) (A : Mat d e) : Decidable (Factors r A) :=
  decidable_of_iff _ factor_iff

end SFTDimension.ArithMixReduce
