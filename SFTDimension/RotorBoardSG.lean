import SFTDimension.RotorBoardPeriod
import SFTDimension.RotorBoardFactor
import SFTDimension.RotorCalibrationOrder
import SFTDimension.PhysicalCountdownSigned

/-! The selected-chain elementary bipartite loop has its exact
signed SG charge: one in the selected duration and zero elsewhere.
Its other factor is the complementary identity on that chain. -/
namespace SFTDimension.RotorBoard
open Rectangle UnitPhase Bipartite Signed Signed.Countdown PhysicalCountdown OrbitCount PeriodBound
open Periodic PeriodicAction
noncomputable section
variable {d H : Nat} (pos : 0<H) (D : Fin d→Nat)
open RotorBoardFactor

theorem diagonal : Diagonal (r (H:=H) D) := by
  intro i j h ne
  simp [r,ne]

theorem single : UnitCounts (r (H:=H) D) := by
  intro i j h
  simp only [r]; split <;> omega

theorem departure (i : Fin d) (hi : 0<D i) (hle : D i≤H) :
    ∀ j : Fin H,r D i i j=if j=⟨D i-1,by omega⟩ then 1 else 0 := by
  intro j
  have eq : j.val+1=D i ↔ j=⟨D i-1,by omega⟩ := by
    constructor
    · intro h; apply Fin.ext; change j.val=D i-1; omega
    · intro h; subst j; change D i-1+1=D i; omega
  simp [r,eq]

def rotate (a : Fin d) := rotation pos (r D) (diagonal D) a

variable (inj : ∀ i j, 0<D i → D i=D j → i=j)
variable (a : Fin d) (ha : 1<D a) (hle : D a≤H)

include inj in
theorem index_action {n : Nat} (p : PeriodicAction.Index (G pos D) n) :
    (action (rotate pos D a) n).act p = if n=D a then step p else p := by
  have hx := (decode (G pos D) n p).property
  have time:=least_chain_period pos D _ hx
  have hw : chain pos ((decode (G pos D) n p).val.word 0).src=a ↔ n=D a := by
    constructor
    · intro eq; rw [eq] at time; exact time.symm
    · intro eq
      apply inj _ _ (by rw [time]; exact hx.1)
      exact time.trans eq
  have e := action_spec (rotate pos D a) n p
  have re (q : PeriodicAction.Index (G pos D) n) : reindex (count_eq (rotate pos D a) n) q=q := by
    have ep : count_eq (rotate pos D a) n = rfl := Subsingleton.elim _ _
    rw [ep]; rfl
  change (decode (G pos D) n (reindex (count_eq (rotate pos D a) n) ((action (rotate pos D a) n).act p))).val=_ at e
  rw [re,rotate,rotation_act pos (r D) (diagonal D) (single D) a] at e
  change _ = (if chain pos ((decode (G pos D) n p).val.word 0).src=a then (decode (G pos D) n p).val.shift 1 else (decode (G pos D) n p).val) at e
  simp only [hw] at e
  apply decode_injective (G pos D) n
  apply Subtype.ext
  split
  next h=>rw [if_pos h] at e; rw [decode_step]; exact e
  next h=>rw [if_neg h] at e; exact e

include inj ha hle in
theorem rotor_sg (n : Nat) (hn : 0<n) :
    sg (action (rotate pos D a)) n=if n=D a then 1 else 0 := by
  have s (p : Nat) : sign (action (rotate pos D a) p)=false := by
    cases t : sign (action (rotate pos D a) p) with
    | false=>rfl
    | true=>
      have z:=sign_allowed _ t
      change 2≤count (G pos D) p at z
      have l:=count_le_one pos D inj p; omega
  have ph : phaseSum (action (rotate pos D a) n) =
      count (G pos D) n * (if n=D a then 1%n else 0) := by
    unfold phaseSum
    rw [dif_pos hn]
    have aux (k : Nat) (hk:k≤count (G pos D) n) :
        sumFirst (Periodic.extend (fun i => ((action (rotate pos D a) n).act (atZero hn i)).2.val)) k =
          k * (if n=D a then 1%n else 0) := by
      induction k with
      | zero=>simp [sumFirst]
      | succ k ih=>
        rw [sumFirst,ih (by omega),Periodic.extend,dif_pos (show k<count (G pos D) n by omega),index_action pos D inj a]
        split <;> simp [step,advance,atZero,Nat.succ_mul]
    exact aux _ (Nat.le_refl _)
  unfold sg gyration
  rw [ph,show (fun i => sign (action (rotate pos D a) i)) = fun _=>false from funext s,carry_zero,offset]
  simp only [Bool.false_eq_true,if_false,Nat.add_zero,Nat.mod_mod]
  by_cases e:n=D a
  · rw [if_pos e,if_pos e,e,count_eq_one pos D inj a (by omega) hle]
    simp [Nat.mod_eq_of_lt ha]
  · simp [e]

#print axioms rotor_sg
end
end SFTDimension.RotorBoard
