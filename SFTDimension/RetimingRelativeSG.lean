import SFTDimension.RetimingReturnSG
import SFTDimension.RetimingPrepared

/-! Relative SG matching after inserting any hub-neutral periodic
substitution.  This isolates the finite-group calculation from the
actual chart and signed algebraic readout. -/
namespace SFTDimension.Rectangle.Retiming
open Periodic

variable {a : Nat→Nat}
theorem sg_conjugate (p q : System a)
    (hp : ∀j,Commutes (p j)) (hq : ∀j,Commutes (q j))
    (n : Nat) (hn : 0<n) :
    sg (fun j=>composePerm (composePerm (q j) (p j)) (reverse (q j))) n=sg p n := by
  have inv : sg (fun j=>composePerm (q j) (reverse (q j))) n=0 := by
    have e : (fun j=>composePerm (q j) (reverse (q j)))=identity a := by
      funext j
      have e : (fun x=>(q j).undo ((q j).act x))=id := funext (q j).left
      unfold composePerm reverse identity
      dsimp only
      congr 1
    rw [e,identity_sg a hn]
  have add := sg_comp q (fun j=>reverse (q j)) hq
    (fun j=>reverse_commutes _ (hq j)) n hn
  rw [inv] at add
  rw [sg_comp _ _ (fun j=>composePerm_commutes _ _ (hq j) (hp j))
    (fun j=>reverse_commutes _ (hq j)) n hn,sg_comp _ _ hq hp n hn]
  rw [Nat.mod_add_mod,show sg q n+sg p n+sg (fun j=>reverse (q j)) n=
      sg p n+(sg q n+sg (fun j=>reverse (q j)) n) by omega]
  rw [←Nat.add_mod_mod,←add,Nat.add_zero,Nat.mod_eq_of_lt (by unfold sg; exact Nat.mod_lt _ hn)]

/-- If the principal chosen action gives the cost of the desired
periodic matching, an additional hub-neutral action does not change
the required relative cancellation. The theorem does not impose
commutation between the two actions. -/
theorem neutral_adjustment (p q hub : System a)
    (hp : ∀j,Commutes (p j)) (hq : ∀j,Commutes (q j))
    (hh : ∀j,Commutes (hub j)) (n : Nat) (hn : 0<n)
    (goal : sg q n=sg p n) (zero : sg hub n=0) :
    sg (residual p (fun j=>composePerm (q j) (hub j))) n=0 := by
  apply residual_zero p _ hp (fun j=>composePerm_commutes _ _ (hq j) (hh j)) hn
  rw [sg_comp q hub hq hh n hn,zero,Nat.add_zero,goal,
    Nat.mod_eq_of_lt (by unfold sg; exact Nat.mod_lt _ hn)]

#print axioms sg_conjugate
#print axioms neutral_adjustment
end SFTDimension.Rectangle.Retiming
