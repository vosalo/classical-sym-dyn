import SFTDimension.OrbitCount

/-!
Close two prescribed edge windows into one periodic point. A bridge of
length b in either direction suffices. The resulting period may be a
multiple of its least period.
-/
namespace SFTDimension.TwoWindows
open Bipartite PeriodBound

variable {d n l : Nat} {A : Mat d d} {u v w : Fin d}

/-- Concatenate walks. The edge at the terminal index is only a witness
for the final vertex, so the second walk supplies the edge at the seam. -/
def join (p : Walk A u v n) (q : Walk A v w l) : Walk A u w (n+l) where
  edge k := if k < n then p.edge k else q.edge (k-n)
  start := by
    split
    · exact p.start
    · have h : n = 0 := by omega
      subst n
      exact q.start.trans (p.stop.symm.trans p.start)
  stop := by
    rw [if_neg (by omega), show n+l-n = l by omega]
    exact q.stop
  next k hk := by
    by_cases h : k+1 < n
    · rw [if_pos (by omega),if_pos h]
      exact p.next k (by omega)
    rw [if_neg h]
    split
    · rw [p.next k (by omega), show k+1=n by omega, Nat.sub_self]
      exact p.stop.trans q.start.symm
    · rw [show k+1-n = k-n+1 by omega]
      exact q.next _ (by omega)

theorem join_left (p : Walk A u v n) (q : Walk A v w l) (k : Nat) (hk : k < n) :
    (join p q).edge k = p.edge k := if_pos hk

theorem join_right (p : Walk A u v n) (q : Walk A v w l) (k : Nat) :
    (join p q).edge (n+k) = q.edge k := by
  simp [join,show ¬ n+k < n by omega]

/-- The length-n edge path beginning at coordinate i. -/
def segment (x : Point A) (i : Int) (n : Nat) :
    Walk A (x.word i).src (x.word (i+n)).src n where
  edge k := x.word (i+k)
  start := by simp
  stop := rfl
  next k _ := by rw [x.next,Int.natCast_succ,Int.add_assoc]

/-- A single orbit with period dividing 2(2m+1+b) visits any two
specified radius-m windows at fixed positions half a period apart. -/
theorem pair_fixed {b : Nat} (bridge : ∀ u v : Fin d, Nonempty (Walk A u v b))
    (m : Nat) (x y : Point A) (i j : Int) :
    ∃ z : Point A, z.shift (↑(2*(2*m+1+b) : Nat) : Int) = z ∧
      (∀ k : Int, -(m:Int) ≤ k → k ≤ m → x.word (i+k) = z.word ((m:Int)+k)) ∧
      (∀ k : Int, -(m:Int) ≤ k → k ≤ m → y.word (j+k) =
        z.word ((↑(2*m+1+b : Nat) : Int)+m+k)) := by
  let r := 2*m+1
  let a := segment x (i-m) r
  let c := segment y (j-m) r
  obtain ⟨p⟩ := bridge (x.word (i-m+r)).src (y.word (j-m)).src
  obtain ⟨q⟩ := bridge (y.word (j-m+r)).src (x.word (i-m)).src
  let loop := join (join a p) (join c q)
  have pos : 0 < (r+b)+(r+b) := by unfold r; omega
  refine ⟨loop.repeatPoint pos, ?_, ?_, ?_⟩
  · rw [Nat.two_mul]
    exact loop.shift_repeat pos
  · intro k lo hi
    let h := ((m:Int)+k).toNat
    have hr : h < r := by unfold h r; omega
    rw [show (m:Int)+k = (h:Int) by unfold h; omega,
        Walk.symbol loop pos h (by omega)]
    unfold loop
    rw [join_left _ _ _ (by omega),join_left _ _ _ hr]
    change x.word (i+k) = x.word (i-m+h)
    congr 1; unfold h; omega
  · intro k lo hi
    let h := ((m:Int)+k).toNat
    have hr : h < r := by unfold h r; omega
    rw [show (↑(r+b) : Int)+m+k = (↑(r+b+h) : Int) by unfold h; omega,
        Walk.symbol loop pos (r+b+h) (by omega)]
    unfold loop
    rw [join_right,join_left _ _ _ hr]
    change y.word (j+k) = y.word (j-m+h)
    congr 1; unfold h; omega

end SFTDimension.TwoWindows
