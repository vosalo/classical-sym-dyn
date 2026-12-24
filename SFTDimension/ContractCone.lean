import SFTDimension.TransportCone

/-!
Quantitative version of the cone argument. A signed matrix dominated
entrywise by a positive reference matrix contracts its relative bound
by a factor (r²-1)/r² at every step where the output still has both
signs. Only the comparison of entries after multiplication is used.
The integer formulation avoids divisions, including in dimension one.
-/
namespace SFTDimension.Signed.Transport.Cone

variable {d e : Nat} {A : ZMat d d} {B : ZMat e e}
local infixl:70 " ⬝ " => ZMat.mul

private theorem cmp_cap {M : ZMat d e} {C : Nat}
    (h : Strict M) (g : ∀ i j, M.entry i j ≤ (C : Int)) (i j k l) :
    M.entry i j ≤ (C : Int) * M.entry k l := by
  apply Int.le_trans (g i j)
  have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ M.entry k l from h k l)
    (Int.natCast_nonneg C)
  rwa [Int.mul_one] at this

theorem mix_cmp_cap {C : Nat} (a : Strict A) (b : Strict B)
    (ha : ∀ i j, A.entry i j ≤ (C : Int)) (hb : ∀ i j, B.entry i j ≤ (C : Int))
    (M : ZMat d e) (h : NN M) (i j k l) :
    (A ⬝ M ⬝ B).entry i j ≤ (↑(C*C) : Int) * (A ⬝ M ⬝ B).entry k l := by
  have row (m : Fin e) : (A ⬝ M).entry i m ≤ (C : Int) * (A ⬝ M).entry k m := by
    rw [ZMat.formula,ZMat.formula,← Int.one_mul (((List.finRange d).map _).sum)]
    apply sum_le
    intro w
    rw [Int.one_mul,← Int.mul_assoc]
    exact Int.mul_le_mul_of_nonneg_right (cmp_cap a ha i w k w) (h w m)
  rw [ZMat.formula,ZMat.formula,← Int.one_mul (((List.finRange e).map _).sum)]
  apply sum_le
  intro m
  rw [Int.one_mul,Int.natCast_mul,show (C:Int)*C*((A ⬝ M).entry k m * B.entry m l) =
    (C*(A ⬝ M).entry k m)*(C*B.entry m l) by ac_rfl]
  exact Int.mul_le_mul (row m) (cmp_cap b hb m j m l) (b.nn m j)
    (Int.mul_nonneg (Int.natCast_nonneg _) ((a.nn.mul h) k m))

/-- The nonpositive witness in the output bounds the mixed slack from
below. Comparing two entries of the slack and of the reference matrix
loses one factor r for each comparison. -/
theorem shrink_relative {r : Int} (hr : 0 < r)
    (h : ∀ M : ZMat d e, NN M → ∀ i j k l,
      (A ⬝ M ⬝ B).entry i j ≤ r * (A ⬝ M ⬝ B).entry k l)
    {c t : Int} {M V : ZMat d e}
    (hc : 0 ≤ c) (hv : NN V)
    (hm : ∀ i j, t * M.entry i j ≤ c * V.entry i j)
    (w : ∃ k l, t * (A ⬝ M ⬝ B).entry k l ≤ 0) (i j) :
    (r*r*t) * (A ⬝ M ⬝ B).entry i j ≤ ((r*r-1)*c) * (A ⬝ V ⬝ B).entry i j := by
  obtain ⟨k,l,hw⟩ := w
  have g : NN (diff c V t M) := by
    intro u v
    rw [diff,ZMat.entry_ofRows]
    exact Int.sub_nonneg.mpr (hm u v)
  have cmp := h _ g k l i j
  rw [diff_left,diff_right,diff,ZMat.entry_ofRows,ZMat.entry_ofRows] at cmp
  have bound : c * (A ⬝ V ⬝ B).entry i j ≤
      r*r*(c * (A ⬝ V ⬝ B).entry i j - t * (A ⬝ M ⬝ B).entry i j) := by
    apply Int.le_trans (Int.mul_le_mul_of_nonneg_left (h V hv i j k l) hc)
    rw [Int.mul_left_comm c, Int.mul_assoc r r]
    apply Int.mul_le_mul_of_nonneg_left _ (Int.le_of_lt hr)
    apply Int.le_trans _ cmp
    omega
  rw [Int.mul_sub,← Int.mul_assoc,← Int.mul_assoc] at bound
  rw [Int.sub_mul,Int.one_mul,Int.sub_mul]
  omega

theorem contract_step {r t c : Nat} {M V : ZMat d e} (hr : 0 < r)
    (h : ∀ M : ZMat d e, NN M → ∀ i j k l,
      (A ⬝ M ⬝ B).entry i j ≤ (r:Int) * (A ⬝ M ⬝ B).entry k l)
    (ht : 0 < t) (hv : NN V) (hm : Bound t M c V)
    (hmi : Mixed (A ⬝ M ⬝ B)) :
    Bound (↑(r*r*t)) (A ⬝ M ⬝ B) (↑((r*r-1)*c)) (A ⬝ V ⬝ B) := by
  obtain ⟨⟨i,j,hi⟩,⟨k,l,hl⟩⟩ := hmi
  have hh : 1 ≤ r*r := Nat.mul_pos hr hr
  rw [Int.natCast_mul,Int.natCast_mul,Int.natCast_mul,
    Int.ofNat_sub hh,Int.natCast_mul,Int.natCast_one]
  have hr' : 0 < (r : Int) := by omega
  have ht' : 0 < (t : Int) := by omega
  intro x y
  constructor
  · exact shrink_relative hr' h (Int.natCast_nonneg c) hv (fun i j => (hm i j).1)
      ⟨i,j,Int.le_of_lt (Int.mul_neg_of_pos_of_neg ht' hi)⟩ x y
  · rw [← Int.neg_mul,← Int.mul_neg]
    apply shrink_relative hr' h (Int.natCast_nonneg c) hv
    · intro i j
      rw [Int.neg_mul]
      exact (hm i j).2
    · exact ⟨k,l,Int.le_of_lt (Int.mul_neg_of_neg_of_pos (by omega) hl)⟩

theorem contract_iter {p r m n : Nat} {M V : ZMat d e} (hr : 0 < r)
    (h : ∀ M : ZMat d e, NN M → ∀ i j k l,
      (A.iter p ⬝ M ⬝ B.iter p).entry i j ≤ (r:Int) * (A.iter p ⬝ M ⬝ B.iter p).entry k l)
    (ap : NN (A.iter p)) (bp : NN (B.iter p))
    (hv : NN V) (hm : Bound 1 M m V)
    (hmi : ∀ i ≤ n, Mixed (A.iter (p*i) ⬝ M ⬝ B.iter (p*i))) :
    Bound (↑((r*r)^n)) (A.iter (p*n) ⬝ M ⬝ B.iter (p*n))
      (↑((r*r-1)^n*m)) (A.iter (p*n) ⬝ V ⬝ B.iter (p*n)) := by
  have re (i : Nat) (N : ZMat d e) :
      A.iter (p*(i+1)) ⬝ N ⬝ B.iter (p*(i+1)) =
      A.iter p ⬝ (A.iter (p*i) ⬝ N ⬝ B.iter (p*i)) ⬝ B.iter p := by
    rw [Nat.mul_succ,← powers,← powers]
    rw [show A.iter (p*i) ⬝ A.iter p = A.iter p ⬝ A.iter (p*i) by
      rw [powers,powers,Nat.add_comm]]
    rfl
  have hn (i : Nat) : NN (A.iter (p*i) ⬝ V ⬝ B.iter (p*i)) := by
    induction i with
    | zero => rw [Nat.mul_zero]; exact hv
    | succ i ih => rw [re]; exact (ap.mul ih).mul bp
  induction n with
  | zero =>
    simp only [Nat.pow_zero,Nat.mul_zero,Nat.one_mul,Int.natCast_one]
    exact hm
  | succ n ih =>
    have prev := ih (fun i le => hmi i (by omega))
    have mix := hmi (n+1) (Nat.le_refl _)
    rw [re] at mix
    rw [re,re]
    rw [show (r*r)^(n+1) = r*r*(r*r)^n by rw [Nat.pow_succ,Nat.mul_comm]]
    rw [show (r*r-1)^(n+1)*m = (r*r-1)*((r*r-1)^n*m) by rw [Nat.pow_succ]; ac_rfl]
    exact contract_step hr h (Nat.pow_pos (Nat.mul_pos hr hr)) (hn n) prev mix

end SFTDimension.Signed.Transport.Cone
