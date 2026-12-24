import SFTDimension.FullRange
import SFTDimension.Steps

/-!
# Reallocating crossing multiplicities with a full-shift factor

Starting from q copies of every edge, transfer d from one crossing to
the other in one swap whenever d divides q. Successive swaps can
reuse the same factor of q. At the first step we may exchange the
two vertices within the same swap.
-/
namespace SFTDimension.Baker

def colored (q x y : Nat) := square q (q*x) (q*y) q

private theorem indices (j : Fin 2) : j = 0 ∨ j = 1 := by omega

theorem crossing {q d : Nat} (hd : d ∣ q) (x y : Nat) :
    Steps (colored q x (d*y)) (colored q (d*x) y) 1 ∧
    Steps (colored q (d*y) x) (colored q (d*x) y) 1 := by
  obtain ⟨z,rfl⟩ := hd
  let r := d*z
  constructor
  · apply Steps.step (square 1 0 0 d) (square r (r*x) (r*y) z)
    all_goals
      apply Mat.ext
      funext v i
      rcases indices i with rfl|rfl <;>
        simp [r, colored, Mat.thenM, square] <;> grind
  · apply Steps.step (square 0 d 1 0) (square (r*x) r z (r*y))
    all_goals
      apply Mat.ext
      funext v i
      rcases indices i with rfl|rfl <;>
        simp [r, colored, Mat.thenM, square] <;> grind

/-- Each power of q permits one step, even when the crossing
multiplicity itself does not divide q. -/
theorem transfer {q r : Nat} (hq : 0 < q) (t : Nat) (hr : r ∣ q^t) (x y : Nat) :
    Steps (colored q x (r*y)) (colored q (r*x) y) t := by
  induction t generalizing r x with
  | zero =>
    rw [Nat.pow_zero] at hr
    rw [Nat.eq_one_of_dvd_one hr,Nat.one_mul,Nat.one_mul]
    exact .refl _
  | succ t ih =>
    obtain ⟨a,b,rfl,ha,hb⟩ := FullRange.peel hq t hr
    rw [Nat.mul_assoc a b y,show a*b*x=b*(a*x) by grind,Nat.add_comm t 1]
    exact (crossing ha x (b*y)).1.trans (ih hb (a*x))

/-- The two-sided stabilized Baker shifts. The bounds are on coding
radii in both directions. No claim of optimality is intended. -/
theorem stabilized (k q t : Nat) (hq : 0 < q) (ht : 0 < t)
    (divides : k ∣ q^t ∨ k+1 ∣ q^t) :
    ∃ F : BlockIso (colored q (k+1) k) (colored q (k*(k+1)) 1),
      F.m = t ∧ F.n = t := by
  apply Steps.block
  rcases divides with h|h
  · simpa only [Nat.mul_one] using transfer hq t h (k+1) 1
  · cases t with
    | zero => omega
    | succ t =>
      obtain ⟨a,b,eq,ha,hb⟩ := FullRange.peel hq t h
      rw [eq,show k*(a*b)=b*(a*k) by grind,Nat.add_comm t 1]
      apply (crossing ha k b).2.trans
      simpa only [Nat.mul_one] using transfer hq t hb (a*k) 1

end SFTDimension.Baker

