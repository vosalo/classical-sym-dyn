import SFTDimension.HubClock

/-!
## Bit costs of the succinct comparison

The output bound counts the header and both circuit trees. Each node
costs at most four tag bits and one literal of the declared word width.
The workspace bound includes the binary fuel counter of the total
comparison in addition to the scan and the expression interpreter.
-/
namespace SFTDimension.Hub.Succinct.Bits
open Tape

def budget (X : Instance) : Nat :=
  3*X.b+2+(X.b+4)*(X.first.nodes+X.second.nodes)

/-- Written bits, one step per generated table instruction, one input
pass, and the fixed context allowance. -/
def printBound (R : Recognizer) : Poly :=
  let b := R.address
  let header := Poly.add (.mul (.const 3) b) (.const 2)
  let trees := Poly.mul (.add b (.const 4)) (.mul (.const 2) R.nodePolynomial)
  .add (.add (.add (.add header trees) (Generator.tableTicks R)) .arg) (.const 320)

theorem print_bound (R : Recognizer) (x : List Bool) :
    budget (R.output x) + (Generator.tableTicks R).val x.length + x.length + 320 ≤
      (printBound R).val x.length := by
  rw [R.output_eq]
  have h := R.nodes_le x false
  have g := R.nodes_le x true
  apply Nat.add_le_add_right
  apply Nat.add_le_add_right
  apply Nat.add_le_add_right
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_left
  change ((R.program x).compile false).nodes + ((R.program x).compile true).nodes ≤
    2 * R.nodePolynomial.val x.length
  omega

/-- All remaining fuel values, including the initial power of two,
fit in the extra bit allocation. -/
theorem fuel_fits (b k : Nat) (h : k ≤ Clock.ticks b) :
    k < 2^(Clock.exponent b + 1) :=
  Nat.lt_of_le_of_lt h (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))

theorem workspace (X : Instance) (n : Nat) (h : X.size ≤ n) :
    storage X + (Clock.exponent X.b + 1) ≤ (18*n+50)*(2*n+5) := by
  have hb : X.b ≤ n := by unfold Instance.size at h; omega
  have hs : storage X ≤ (9*n+24)*(2*n+5) :=
    Nat.le_trans (quadratic X) (Nat.mul_le_mul (by omega) (by omega))
  have hc : Clock.exponent X.b ≤ (9*n+25)*(2*n+5) := by
    rw [Clock.exponent,Nat.mul_comm]
    exact Nat.mul_le_mul (by omega) (by omega)
  rw [show 18*n+50 = (9*n+24)+((9*n+25)+1) by omega, Nat.add_mul,
    Nat.succ_mul (9*n+25) (2*n+5)]
  omega

end SFTDimension.Hub.Succinct.Bits
