import SFTDimension.FedScalar
import SFTDimension.FedPad

/-! A finite modulus annihilating the gluing group for scalar sources. -/
namespace SFTDimension.CycleFire
open Bridge Bipartite

theorem scalar_primitive {a : Nat} (ha : 0 < a) : Primitive (scalar a) := by
  refine ⟨Nat.zero_lt_one,1,Nat.zero_lt_one,?_⟩
  intro i j
  change 0 < scalar a (unitVec i) j
  rw [← mult_cast,scalar_mult]
  omega

theorem scalar_pow (a n : Nat) : (scalar a).pow n = scalar (a^n) := by
  rw [scalar_read ((scalar a).pow n),scalar_full a,Little.full_power]

private theorem scalar_sum {e : Nat} (Y : Mat 1 e) (x y : Nat) :
    plus ((scalar x).thenM Y) ((scalar y).thenM Y) = (scalar (x+y)).thenM Y := by
  have sum : scalar (x+y) = plus (scalar x) (scalar y) := by
    apply Signed.mat_ext
    intro i j
    change _ = atPos _ (i,j)
    rw [read]
    simp only [atPos,scalar_mult]
  rw [sum]
  apply Mat.ext
  funext v i
  exact (Y.add _ _ i).symm

private theorem residue {a n e : Nat} {G : Mat e e} (Y : Mat 1 e)
    (cy : G.pow n = Mat.id e) (x : Nat) :
    Same (scalar a) G ((scalar (x % (a^n-1))).thenM Y) ((scalar x).thenM Y) := by
  let m := a^n-1
  let q := x / m
  have eq : x% m + (a^n*q) = x + q := by
    by_cases h : a^n = 0
    · simp [q,m,h]
    have b : a^n = m+1 := by unfold m; omega
    rw [show a^n*q = m*q + q by rw [b,Nat.succ_mul],←Nat.add_assoc,Nat.mod_add_div]
  have z : plus ((scalar (x % m)).thenM Y) ((scalar (a^n*q)).thenM Y) =
      plus ((scalar x).thenM Y) ((scalar q).thenM Y) := by
    rw [scalar_sum,scalar_sum,eq]
  have t := Same.shift (P:=scalar a) ((scalar q).thenM Y) cy
  rw [scalar_pow] at t
  change Same (scalar a) G _ (((scalar (a^n)).thenM (scalar q)).thenM Y) at t
  rw [scalar_mul] at t
  obtain ⟨U,V,b⟩ := t
  refine ⟨U,V,Mat.ext ?_⟩
  funext v j
  have p := congrArg (fun M => M v j) b
  have r := congrArg (fun M => M v j) z
  change _ = _
  simp only [plus,Mat.thenM,m] at p r ⊢
  omega

theorem scalar_same {a x y n e : Nat} {G : Mat e e} (Y : Mat 1 e)
    (cy : G.pow n = Mat.id e) (h : x % (a^n-1) = y % (a^n-1)) :
    Same (scalar a) G ((scalar x).thenM Y) ((scalar y).thenM Y) := by
  have s := residue (a:=a) Y cy x
  rw [h] at s
  exact s.symm.trans (residue Y cy y)

#print axioms scalar_primitive
#print axioms scalar_same
end SFTDimension.CycleFire
