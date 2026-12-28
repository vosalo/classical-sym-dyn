import SFTDimension.OrbitCount

/-!
A lower bound for fitting two prescribed windows into one orbit.
If the first window has symbol a at both endpoints and the second
avoids a, any period must be at least twice the window length.
-/
namespace SFTDimension.WindowSeparation

variable {d m n : Nat} {C : Mat d d}

/-- Normalize the second center modulo the period starting at i−2m.
For a shorter period it lies within distance m of one of i−m or i+m. -/
theorem apart (hm : 0 < m) (hn : 0 < n) (small : n < 2*(2*m+1))
    (x : Point C) (per : x.shift (n:Int) = x) (i j : Int) (a : Bipartite.Arrow C)
    (p : ∀ k : Int, -(m:Int) ≤ k → k ≤ m → k ≠ 0 → x.word (i+k) = a)
    (q : ∀ k : Int, -(m:Int) ≤ k → k ≤ m → x.word (j+k) ≠ a) : False := by
  let o := i-2*(m:Int)
  let c := o + (j-o) % (n:Int)
  have eq : x.shift c = x.shift j := by
    unfold c
    rw [← OrbitCount.shift_add, OrbitCount.reduce (OrbitCount.shift_period per o),
      OrbitCount.shift_add, show o+(j-o)=j by omega]
  have lo : i-2*(m:Int) ≤ c := by
    have h := Int.emod_nonneg (j-o) (by omega : (n:Int) ≠ 0)
    unfold c; omega
  have hi : c ≤ i+2*(m:Int) := by
    have h := Int.emod_lt_of_pos (j-o) (by omega : 0 < (n:Int))
    unfold c; omega
  obtain ⟨e,he,lb,ub⟩ : ∃ e : Int, (e = -(m:Int) ∨ e = m) ∧
      -(m:Int) ≤ i+e-c ∧ i+e-c ≤ m := by
    by_cases h : c ≤ i
    · exact ⟨-(m:Int),Or.inl rfl,by omega,by omega⟩
    · exact ⟨m,Or.inr rfl,by omega,by omega⟩
  apply q (i+e-c) lb ub
  change (x.shift j).word (i+e-c) = a
  rw [← eq]
  change x.word (c+(i+e-c)) = a
  rw [show c+(i+e-c)=i+e by omega]
  exact p e (by omega) (by omega) (by omega)

end SFTDimension.WindowSeparation
