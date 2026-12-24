import SFTDimension.ContractCone
import SFTDimension.EntryCap
import SFTDimension.UniformSignedLag

/-!
Quantitative sign clearing by two-sided contraction.

Let a be a common positive power and L bound its entries. A surviving
mixed sign contracts the comparison with a moving positive matrix by
(1 - 1/L⁴) per sandwich. Inverse identities give a lower bound with no
dependence on the lag k. All constants are naturals, including at L = 1.
-/
namespace SFTDimension.Signed.Transport.Cone
variable {d e k a D L F : Nat}
local infixl:70 " ⬝ " => ZMat.mul

def leftCost (D L F : Nat) := D + ((D + ((D + (L+0)) + L)) + F)
def rightCost (D L F : Nat) := D + ((D + (F+L)) + 0)
def extraCost (D L : Nat) := D + (L+L)
def blocks (D L F : Nat) :=
  (leftCost D L F + F) + ((F + rightCost D L F) + extraCost D L) + 1
def steps (D L F : Nat) := (L*L)*(L*L) * blocks D L F

private theorem damping {r : Nat} (hr : 0 < r) (y : Nat) :
    2^y * (r-1)^(r*(y+1)) < r^(r*(y+1)) := by
  have h := UniformSignedLag.many_blocks hr (y+1)
  by_cases z : (r-1)^(r*(y+1)) = 0
  · rw [z,Nat.mul_zero]
    exact Nat.pow_pos hr
  have u := Nat.mul_le_mul_right ((r-1)^(r*(y+1)))
    (Nat.succ_le_of_lt (Nat.pow_lt_pow_right (by decide : 1 < (2:Nat)) (Nat.lt_succ_self y)))
  rw [Nat.succ_mul] at u
  have := Nat.le_trans u h
  omega

private theorem threshold (hL : 0 < L) (D F : Nat) :
    let n := steps D L F
    let r := (L*L)*(L*L)
    (↑(2^leftCost D L F : Nat) : Int)*↑(2^F : Nat)*
      (↑((r-1)^n*2^F : Nat)*↑(2^rightCost D L F : Nat))*↑(2^extraCost D L : Nat) <
      ↑(r^n : Nat) := by
  dsimp only
  simp only [← Int.natCast_mul]
  apply Int.ofNat_lt.mpr
  have h := damping (Nat.mul_pos (Nat.mul_pos hL hL) (Nat.mul_pos hL hL))
    ((leftCost D L F + F) + ((F + rightCost D L F) + extraCost D L))
  apply Nat.lt_of_le_of_lt _ h
  apply Nat.le_of_eq
  change _ = 2^((leftCost D L F + F) + ((F + rightCost D L F) + extraCost D L)) *
    (L*L*(L*L)-1)^steps D L F
  simp only [Nat.pow_add]
  ac_rfl

private theorem stretch {A : ZMat d d} {B : ZMat e e} {J : ZMat d e}
    (na : NN (A.iter (k+a))) (nj : NN J) (nb : NN (B.iter k))
    (h : Strict (B.iter a)) (m : Mag L (B.iter a)) (he : e ≤ D) :
    let V := A.iter (k+a) ⬝ J ⬝ B.iter (k+a)
    Bound 1 (V ⬝ B.iter a) (↑(2^extraCost D L : Nat)) V := by
  dsimp only
  rw [← powers B k a]
  have t := (nn_bound ((na.mul nj).mul nb)).mul ((m.mul m he).bound h)
  simp only [Int.one_mul] at t
  exact t

set_option maxHeartbeats 1200000 in
theorem bounded_barrier {X : Mat d d} {Y : Mat e e} {R : ZMat d e} {S : ZMat e d}
    (se : IntegralSE (integral X) (integral Y) R S k)
    (dx : 0 < d) (ey : 0 < e) (hd : d ≤ D) (he : e ≤ D)
    (ha : 0 < a) (hL : 0 < L)
    (hx : Strict ((integral X).iter a)) (hy : Strict ((integral Y).iter a))
    (ax : ∀ i j, ((integral X).iter a).entry i j ≤ (L:Int))
    (ay : ∀ i j, ((integral Y).iter a).entry i j ≤ (L:Int))
    (hR : Mag F R) (hS : Mag F S) :
    ¬ ∀ i ≤ steps D L F, Mixed ((integral X).iter (a*i) ⬝ R ⬝ (integral Y).iter (a*i)) := by
  intro mix
  let b := a
  have hb : 0 < b := ha
  let A := integral X
  let B := integral Y
  let J := ones d e
  let V := A.iter (k+a) ⬝ J ⬝ B.iter (k+b)
  have vs (u v) : Strict (A.iter u ⬝ V ⬝ B.iter v) := by
    have eq : A.iter u ⬝ V ⬝ B.iter v =
        A.iter (u+k+a) ⬝ J ⬝ B.iter (v+k+b) := by
      rw [show v+k+b = (k+b)+v by omega, Nat.add_assoc u,← powers A u (k+a),← powers B (k+b) v]
      rfl
    rw [eq]
    exact ((eventually ha hx _).mul ones_strict dx).mul (eventually hb hy _) ey
  have v0 : Strict V := vs 0 0
  have mx := mag_strict hx ax
  have my := mag_strict hy ay
  have mj : Mag 0 J := mag_ones
  have g := ((((mx.mul mj hd).mul my he).mul hS he).bound hx)
  have z := hR.bound (show Strict J from ones_strict)
  have q := ((hS.mul mx hd).mul mj hd).bound hy
  have j := stretch (power_nn X (k+a)) (show NN J from ones_strict.nn) (power_nn Y k) hy my he
  let n := steps D L F
  let u := a*n
  let v := a*n
  let r := L*L
  let T : Int := ↑((r*r)^n : Nat)
  let C : Int := ↑((r*r-1)^n*2^F : Nat)
  let c : Int := ↑(2^leftCost D L F : Nat)
  let f : Int := ↑(2^F : Nat)
  let w : Int := ↑(2^rightCost D L F : Nat)
  let p : Int := ↑(2^extraCost D L : Nat)
  have hr : 0 < r := Nat.mul_pos hL hL
  have pt : 0 < T := Int.ofNat_lt.mpr (Nat.pow_pos (Nat.mul_pos hr hr))
  have cp : 0 ≤ C := Int.natCast_nonneg _
  have hc : 0 < c := Int.ofNat_lt.mpr (Nat.pow_pos (by decide : 0 < (2:Nat)))
  have hf : 0 < f := Int.ofNat_lt.mpr (Nat.pow_pos (by decide : 0 < (2:Nat)))
  have hw : 0 < w := Int.ofNat_lt.mpr (Nat.pow_pos (by decide : 0 < (2:Nat)))
  have big : c*f*(C*w)*p < T := threshold hL D F
  have sm := contract_iter hr (mix_cmp_cap hx hy ax ay) hx.nn hy.nn v0.nn (hR.bound v0) mix
  let U := A.iter u ⬝ V ⬝ B.iter v
  let W := A.iter u ⬝ R ⬝ B.iter v
  -- V_n = X^(u+k) (X^a J Y^b S) X^v R
  have eu : A.iter (u+k) ⬝ (A.iter a ⬝ J ⬝ B.iter b ⬝ S) ⬝ A.iter v ⬝ R = U := by
    apply zeq
    intro x
    change R (A.iter v (S (B.iter b (J (A.iter a (A.iter (u+k) x))))) ) =
      B.iter v (B.iter (k+b) (J (A.iter (k+a) (A.iter u x))))
    have eq : A.iter a (A.iter (u+k) x) = A.iter (k+a) (A.iter u x) := by
      rw [iter_add,iter_add]
    rw [eq,se.power,se.sr]
    change B.iter v (B.iter k (B.iter b _)) = _
    rw [← iter_add B b k, Nat.add_comm b k]
  -- X^(u+k) X^a X^v J = W_n S X^a J
  have ew : A.iter (u+k) ⬝ A.iter a ⬝ A.iter v ⬝ J = W ⬝ (S ⬝ A.iter a ⬝ J) := by
    apply zeq
    intro x
    change J (A.iter v (A.iter a (A.iter (u+k) x))) =
      J (A.iter a (S (B.iter v (R (A.iter u x)))))
    rw [se.power_back,se.rs]
    change _ = J (A.iter a (A.iter v (A.iter k (A.iter u x))))
    rw [← iter_add A a v,← iter_add A v a,Nat.add_comm a,iter_add A u k]
  have step1 := (((nn_bound (power_nn X (u+k))).mul g).mul (nn_bound (power_nn X v))).mul z
  change Bound _ (A.iter (u+k) ⬝ (A.iter a ⬝ J ⬝ B.iter b ⬝ S) ⬝ A.iter v ⬝ R)
    _ (A.iter (u+k) ⬝ A.iter a ⬝ A.iter v ⬝ J) at step1
  rw [eu,ew] at step1
  simp only [Int.one_mul,Int.mul_one] at step1
  have step2 := sm.mul q
  simp only [Int.mul_one] at step2
  have step3 := ((nn_bound (power_nn X u)).mul j).mul (nn_bound (power_nn Y v))
  simp only [Int.one_mul,Int.mul_one] at step3
  have ec : A.iter u ⬝ (V ⬝ B.iter b) ⬝ B.iter v = U ⬝ B.iter b := by
    apply zeq
    intro x
    change B.iter v (B.iter b (V (A.iter u x))) = B.iter b (B.iter v (V (A.iter u x)))
    rw [← iter_add,← iter_add,Nat.add_comm]
  change Bound _ (A.iter u ⬝ (V ⬝ B.iter b) ⬝ B.iter v) _ U at step3
  rw [ec] at step3
  let i : Fin d := ⟨0,dx⟩
  let l : Fin e := ⟨0,ey⟩
  have s1 := (step1 i l).1
  have s2 := (step2 i l).1
  have s3 := (step3 i l).1
  rw [Int.one_mul] at s1 s3
  have e1 := Int.mul_le_mul_of_nonneg_left s1 (Int.le_of_lt pt)
  rw [Int.mul_left_comm T] at e1
  have e2 := Int.mul_le_mul_of_nonneg_left s2 (Int.le_of_lt (Int.mul_pos hc hf))
  have e3 := Int.mul_le_mul_of_nonneg_left s3 (Int.mul_nonneg (Int.le_of_lt (Int.mul_pos hc hf))
    (Int.mul_nonneg cp (Int.le_of_lt hw)))
  rw [Int.mul_assoc (c*f)] at e3
  have fin := Int.le_trans e1 (Int.le_trans e2 e3)
  have imposs := Int.mul_lt_mul_of_pos_right big (vs u v i l)
  rw [Int.mul_assoc _ p] at imposs
  exact Int.not_le_of_gt imposs fin

end SFTDimension.Signed.Transport.Cone
