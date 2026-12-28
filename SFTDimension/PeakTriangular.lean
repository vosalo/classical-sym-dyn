import SFTDimension.PeakFinal

/-! A reducible family with a sharp length formula even with no
restriction on intermediate dimensions. -/
namespace SFTDimension.Peak.Triangular
open RawMatrixDecision Signed ExactPair

def upper (a r : Nat) : Rect 2 2 :=
  fun i j => if i = 0 then (if j = 0 then 1 else a) else (if j = 0 then 0 else r)

abbrev T (a : Nat) := upper a 2

theorem two (R S : Rect 2 2) (i j : Fin 2) :
    mul R S i j = R i 0 * S 0 j + R i 1 * S 1 j := by
  simp [mul,List.finRange,List.ofFn_succ]

theorem times (a b r s : Nat) :
    mul (upper a r) (upper b s) = upper (b+a*s) (r*s) := by
  funext i j
  have split (t : Fin 2) : t = 0 ∨ t = 1 := by omega
  rcases split i with rfl|rfl <;> rcases split j with rfl|rfl <;> simp [two,upper]

theorem diagonal (a k : Nat) :
    pow (T a) k 0 0 = 1 ∧ pow (T a) k 1 0 = 0 ∧ pow (T a) k 1 1 = 2^k := by
  induction k with
  | zero => simp [pow]
  | succ k ih => simp [pow,two,ih.1,ih.2.1,ih.2.2,Nat.pow_succ,T,upper]

variable {a b k : Nat}

theorem lower (p : RawMatrixDecision.Chain (T a) (T b) k) : b ≤ a * 2^k := by
  obtain ⟨R,S,h⟩ := chain_iff_pair.mp p
  obtain ⟨eq,_,rs,_⟩ := (valid_iff _ _ _ _ _).mpr h.toPaired.se
  have zero := congrFun (congrFun eq 1) 0
  have off := congrFun (congrFun eq 0) 1
  have one := congrFun (congrFun rs 0) 0
  have top := congrFun (congrFun rs 1) 1
  simp only [two,T,upper,ite_true,show (1 : Fin 2) ≠ 0 by decide,ite_false,
    Nat.zero_mul,Nat.mul_zero,Nat.one_mul,Nat.mul_one,Nat.zero_add,Nat.add_zero] at zero off
  have bot := congrFun (congrFun rs 1) 0
  rw [two,(diagonal a k).2.1] at bot
  rw [two,(diagonal a k).1] at one
  rw [two,(diagonal a k).2.2] at top
  have z : R 1 0 = 0 := by omega
  rw [z,Nat.zero_mul,Nat.zero_add] at top bot
  have pos : 0 < 2^k := Nat.pow_pos (by decide)
  have r : 0 < R 1 1 := by
    by_cases h : R 1 1 = 0
    · rw [h,Nat.zero_mul] at top;omega
    · omega
  have s : 0 < S 1 1 := by
    by_cases h : S 1 1 = 0
    · rw [h,Nat.mul_zero] at top;omega
    · omega
  have y : S 1 0 = 0 := (Nat.mul_eq_zero.mp bot).resolve_left (Nat.ne_of_gt r)
  rw [y,Nat.mul_zero,Nat.add_zero] at one
  have f : R 0 0 = 1 := by
    have u : 0 < S 0 0 := by
      by_cases f : S 0 0 = 0
      · rw [f,Nat.mul_zero] at one;omega
      · omega
    have t := Nat.le_mul_of_pos_right (R 0 0) u
    by_cases v : R 0 0 = 0
    · rw [v,Nat.zero_mul] at one;omega
    · omega
  rw [f,Nat.one_mul] at off
  exact Nat.le_trans (show b ≤ a * R 1 1 by omega)
    (Nat.mul_le_mul_left _ (Nat.le_trans (Nat.le_mul_of_pos_right _ s) (Nat.le_of_eq top)))

theorem step (l : a ≤ b) (h : b ≤ 2*a) : WidthChain 2 (T a) (T b) 1 := by
  let R := upper (2*a-b) 2
  let S := upper (b-a) 1
  have x : mul R S = T a := by
    rw [times,show b-a+(2*a-b)*1=a by omega]
  have y : mul S R = T b := by
    rw [times,show 2*a-b+(b-a)*2=b by omega]
  rw [←x,←y]
  exact .cons R S (Nat.le_refl _) (.nil _ (Nat.le_refl _))

theorem ascending (l : a ≤ b) (h : b ≤ a * 2^k) : WidthChain 2 (T a) (T b) k := by
  induction k generalizing a with
  | zero =>
    simp at h
    obtain rfl := Nat.le_antisymm l h
    exact .nil _ (Nat.le_refl _)
  | succ k ih =>
    let c := min b (2*a)
    have z : b ≤ c * 2^k := by
      unfold c
      by_cases h' : b ≤ 2*a
      · rw [Nat.min_eq_left h']
        exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
      · rw [Nat.min_eq_right (by omega),Nat.mul_comm 2 a,Nat.mul_assoc,←Nat.pow_succ']
        exact h
    have head := step (a:=a) (b:=c) (by unfold c;omega) (Nat.min_le_right _ _)
    have tail := ih (Nat.min_le_left _ _) z
    rw [width_iff,Nat.add_comm]
    exact head.fits.append tail.fits

theorem flip {w n : Nat} {x y : Node} (p : Walk (Edge w) x y n) :
    Walk (Edge w) y x n := by
  induction p with
  | nil => exact .nil _
  | cons g _ ih =>
    obtain ⟨l,r,t,rfl,rfl⟩ := g
    exact ih.append (.cons ⟨r,l,⟨_,_,t.S,t.R⟩,rfl,rfl⟩ (.nil _))

theorem exact_length :
    RawMatrixDecision.Chain (T a) (T b) k ↔ a ≤ b * 2^k ∧ b ≤ a * 2^k := by
  constructor
  · intro p
    have q : RawMatrixDecision.Chain (T b) (T a) k := chain_iff.mpr p.toSteps.symm
    exact ⟨lower q,lower p⟩
  · rintro ⟨h,g⟩
    by_cases l : a ≤ b
    · exact (ascending l g).chain
    · have p := (ascending (Nat.le_of_not_ge l) h).fits
      exact (width_iff.mpr ⟨p.2.1,p.1,flip p.2.2⟩ : WidthChain 2 (T a) (T b) k).chain

theorem sharp (n : Nat) :
    WidthChain 2 (T 1) (T (2^n)) n ∧
    ∀ j, j < n → ¬ RawMatrixDecision.Chain (T 1) (T (2^n)) j := by
  refine ⟨ascending (Nat.pow_pos (by decide)) (by simp),?_⟩
  intro j hj p
  have q := lower p
  rw [Nat.one_mul] at q
  exact Nat.not_le_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) hj) q

theorem same_traces (n m : Nat) (p : 0 < m) :
    MultiBridgeImage.tr ((matrix (T 1)).pow m) =
    MultiBridgeImage.tr ((matrix (T (2^n))).pow m) :=
  trace_power (sharp n).1.chain.toSteps.strong m p

#print axioms exact_length
#print axioms sharp
#print axioms same_traces
end SFTDimension.Peak.Triangular
