import SFTDimension.LagBound
import SFTDimension.PeriodicAction

/-!
# Realization in a full-shift component

For a one-vertex shift every prescribed dimension automorphism lifts.
An integral representative r divides a power of the alphabet size n.
Peel off gcd(r,n) at each step. Each peeled divisor is the forward
factor of a one-vertex elementary loop. Time corrections are inverse
traversals. The argument transports along a supplied strong equivalence.
-/
namespace SFTDimension.FullRange
open Little Bipartite PeriodicAction

variable {n r d e : Nat} {A : Mat d d} {B : Mat e e}

theorem scalar (R : Mat 1 1) : R = full (mult R 0 0) := by
  apply Mat.ext
  funext x i
  rw [single i,one_action R x]
  change x 0 * R (unitVec 0) 0 = (mult R 0 0 : Int) * x 0
  rw [mult_cast, Int.mul_comm]

theorem multiply (a b : Nat) : (full a).thenM (full b) = full (a*b) := by
  apply Mat.ext
  funext x i
  change (b : Int) * (a * x i) = ((a*b : Nat) : Int) * x i
  rw [Int.natCast_mul, ← Int.mul_assoc, Int.mul_comm (b : Int)]

theorem loop_divisor (h : r ∣ n) : Product (full n) (full n) (full r) := by
  obtain ⟨s,rfl⟩ := h
  exact Product.edge (elementary_of_factors (full r) (full s)
    (multiply _ _) (by rw [multiply,Nat.mul_comm]))

theorem peel (hn : 0 < n) (k) (hr : r ∣ n^(k+1)) :
    ∃ a b, r = a*b ∧ a ∣ n ∧ b ∣ n^k := by
  let a := Nat.gcd n r
  have ha : 0 < a := Nat.gcd_pos_of_pos_left _ hn
  obtain ⟨b,hb⟩ : a ∣ r := Nat.gcd_dvd_right _ _
  refine ⟨a,b,hb,Nat.gcd_dvd_left _ _,?_⟩
  apply Nat.dvd_of_mul_dvd_mul_left ha
  have hd : r ∣ Nat.gcd (n^k*n) (n^k*r) :=
    Nat.dvd_gcd (by rwa [← Nat.pow_succ]) (Nat.dvd_mul_left _ _)
  rw [Nat.gcd_mul_left] at hd
  rw [← hb,Nat.mul_comm a]
  exact hd

theorem product_power (hn : 0 < n) (k) (hr : r ∣ n^k) :
    Product (full n) (full n) (full r) := by
  induction k generalizing r with
  | zero =>
    rw [Nat.pow_zero] at hr
    rw [Nat.eq_one_of_dvd_one hr]
    exact loop_divisor (Nat.one_dvd _)
  | succ k ih =>
    obtain ⟨a,b,rfl,ha,hb⟩ := peel hn k hr
    rw [← multiply]
    exact (loop_divisor ha).append (ih hb)

theorem surjective (hn : 0 < n) (U : Iso (full n) (full n)) : InImage U := by
  obtain ⟨k,l,R,S,rep,_,h⟩ := U.shift_equivalence
  have hd : mult R 0 0 ∣ n^(k+l) := by
    have e : R.thenM S = (full n).pow (k+l) := Mat.ext (funext h.rs)
    rw [scalar R,scalar S,multiply] at e
    have eq := congrArg (fun M => mult M 0 0) e
    dsimp only at eq
    rw [full_power] at eq
    have hm (w : Nat) : mult (full w) 0 0 = w := by simp [mult,full,unitVec]
    rw [hm] at eq
    exact ⟨_,eq.symm⟩
  have prod := product_power hn _ hd
  rw [← scalar R] at prod
  exact prod.realizes rep

theorem transfer (hn : 0 < n) (a : Strong A (full n)) (b : Strong B (full n))
    (U : Iso A B) : Path A B U.act := by
  obtain ⟨P,p⟩ := strong_iff_path.mp a
  obtain ⟨Q,q⟩ := strong_iff_path.mp b
  let V := (P.flip.thenIso U).thenIso Q
  have t := (p.append (surjective hn V)).append q.reverse
  have same : Q.inv ∘ (V.act ∘ P.act) = U.act := by
    funext x
    change Q.inv (Q.act (U.act (P.inv (P.act x)))) = _
    rw [P.left,Q.left]
  rwa [same] at t

/-- A concrete block isomorphism with an RS traversal carrying the
prescribed action. This conclusion needs no sign or graph hypothesis. -/
theorem prescribed (hn : 0 < n) (a : Strong A (full n)) (b : Strong B (full n))
    (U : Iso A B) : ∃ F, Traversal A B U.act F :=
  path_iff_traversal.mp (transfer hn a b U)

theorem small (hn : 0 < n) (da : d ≤ 2) (db : e ≤ 2)
    (a : test A n d = true) (b : test B n e = true)
    (U : Iso A B) : ∃ F, Traversal A B U.act F :=
  prescribed hn ((LagBound.strong_test_small da hn).mp a)
    ((LagBound.strong_test_small db hn).mp b) U

end SFTDimension.FullRange

