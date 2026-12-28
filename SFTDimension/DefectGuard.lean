import SFTDimension.WanderExtraOrbits
import SFTDimension.PointSamples

namespace SFTDimension.Defect

def Bad {d : Nat} {A : Mat d d} (p : Nat) (x : Point A) (i : Int) := x.word i ≠ x.word (i+(p:Int))

def Narrow {d : Nat} (A : Mat d d) (p w : Nat) := ∀ (x : Point A) (i j : Int), Bad p x i → Bad p x j → j-i ≤ (w:Int)

variable {d : Nat} {A : Mat d d} {p w : Nat}

instance (p : Nat) (x : Point A) (i : Int) : Decidable (Bad p x i) := by
  unfold Bad
  infer_instance

/-- Deleting an interval of length p at a nondefective site.
The equality of the two named edges gives the only required splice. -/
def cut (x : Point A) (s : Int) (h : ¬Bad p x s) : Point A where
  word i := if i < s then x.word i else x.word (i+p)
  next i := by
    by_cases b : i < s
    · rw [if_pos b]
      split
      · exact x.next _
      next c =>
        have e : x.word s = x.word (s+p) := Classical.byContradiction h
        rw [show i+1=s by omega,←e,x.next,show i+1=s by omega]
    · rw [if_neg b,if_neg (by omega),show i+1+(p:Int)=i+p+1 by omega]
      exact x.next _

/-- If two defects lie more than w apart, this occurs with gap at most
w+2p. At the first position after both w and p, either there is a second
defect already or we may excise p edges while retaining the two defects. -/
theorem short_gap (x : Point A) (n : Nat) (a : Bad p x 0) (b : Bad p x n)
    (lo : w < n) :
    ∃ (y : Point A) (m : Nat), w < m ∧ m ≤ w+2*p ∧ Bad p y 0 ∧ Bad p y m := by
  induction n using Nat.strongRecOn generalizing x with
  | ind n ih =>
    by_cases bounded : n ≤ w+2*p
    · exact ⟨x,n,lo,bounded,a,b⟩
    have pos : 0 < p := by
      by_cases z : p=0
      · exact False.elim (a (by simp [z]))
      omega
    by_cases s : Bad p x ↑(w+p+1)
    · exact ⟨x,w+p+1,by omega,by omega,a,s⟩
    refine ih (n-p) (by omega) (cut x _ s) ?_ ?_ (by omega)
    · unfold Bad cut
      simp only [if_pos (show (0:Int) < ↑(w+p+1) by omega),
        if_pos (show (0:Int)+p < ↑(w+p+1) by omega)]
      exact a
    · unfold Bad cut
      simp only [if_neg (show ¬ (↑(n-p):Int) < ↑(w+p+1) by omega),
        if_neg (show ¬ (n:Int) < ↑(w+p+1) by omega),
        show (↑(n-p):Int)+p = n by omega]
      exact b

/-- Only defects with first site 0 and second site at most w+2p
need be tested. The last inspected symbol is therefore at most w+3p. -/
def guard (A : Mat d d) (p w : Nat) : Bool :=
  (PointSamples.samples A (w+3*p)).all fun x =>
    (List.range (w+2*p+1)).all fun m =>
      decide (Bad p x 0 → Bad p x m → m ≤ w)

theorem guard_iff (A : Mat d d) (p w : Nat) : guard A p w = true ↔ Narrow A p w := by
  simp only [guard,List.all_eq_true,List.mem_range,decide_eq_true_iff]
  constructor
  · intro test x i j a b
    by_cases bound : j-i ≤ (w:Int)
    · exact bound
    have bad : Bad p (x.shift i) (j-i).toNat := by
      unfold Bad Point.shift
      simp only [show i+((j-i).toNat:Int) = j by omega,
        show i+(((j-i).toNat:Int)+p) = j+p by omega]
      exact b
    obtain ⟨y,m,lo,hi,u,v⟩ := short_gap (w:=w) (x.shift i) _ (by simpa [Bad,Point.shift] using a)
      bad (by omega)
    obtain ⟨z,hz,eq⟩ := PointSamples.covers (w+3*p) y 0
    simp only [Int.zero_add] at eq
    have c := test z hz m (by omega)
    unfold Bad at c
    rw [eq 0 (by omega) (by omega),eq (0+p) (by omega) (by omega),
      eq m (by omega) (by omega),eq (m+p) (by omega) (by omega)] at c
    exact False.elim (Nat.not_le_of_lt lo (c u v))
  · intro h x _ m _ a b
    have := h x _ _ a b
    omega

#print axioms guard_iff
end SFTDimension.Defect
