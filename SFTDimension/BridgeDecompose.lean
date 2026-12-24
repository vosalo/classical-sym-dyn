import SFTDimension.Bridge

/-!
# Extracting the transfer from a block-preserving intertwiner

The downstream to upstream block vanishes by the support condition.
Taking the upper-right block of the forward intertwining equation then
gives the transfer equation, without any condition on the reverse factor.
-/

namespace SFTDimension.BridgeDecompose
open Bipartite Bridge

variable {d e f g k : Nat} {D : Mat d f} {T : Mat d g} {E : Mat e g}

private theorem from_left (i : Fin d) :
    top (unitVec (i.castAdd e)) = unitVec i ∧
    bot (unitVec (i.castAdd e)) = (fun _ : Fin e => 0) := by
  constructor
  · funext j
    simp [top,unitVec,Fin.ext_iff]
  · funext j
    have ne : i.castAdd e ≠ j.natAdd d := by
      intro w
      have z := congrArg Fin.val w
      simp only [Fin.val_castAdd,Fin.val_natAdd] at z
      omega
    simp [bot,unitVec,ne]

private theorem from_right (i : Fin e) :
    top (unitVec (i.natAdd d)) = (fun _ : Fin d => 0) ∧
    bot (unitVec (i.natAdd d)) = unitVec i := by
  constructor
  · funext j
    have ne : i.natAdd d ≠ j.castAdd e := by
      intro w
      have z := congrArg Fin.val w
      simp only [Fin.val_castAdd,Fin.val_natAdd] at z
      omega
    simp [top,unitVec,ne]
  · funext j
    simp [bot,unitVec,Fin.ext_iff]

theorem tl (i : Fin d) (j : Fin f) :
    mult (upper D T E) (i.castAdd e) (j.castAdd g) = mult D i j := by
  simp [mult,upper,cat,(from_left i).1]

theorem tr (i : Fin d) (j : Fin g) :
    mult (upper D T E) (i.castAdd e) (j.natAdd f) = mult T i j := by
  simp [mult,upper,cat,(from_left i).1,(from_left i).2]

theorem bl (i : Fin e) (j : Fin f) :
    mult (upper D T E) (i.natAdd d) (j.castAdd g) = 0 := by
  simp [mult,upper,cat,(from_right i).1]

theorem br (i : Fin e) (j : Fin g) :
    mult (upper D T E) (i.natAdd d) (j.natAdd f) = mult E i j := by
  simp [mult,upper,cat,(from_right i).1,(from_right i).2]

/-- Restrict the rows and columns according to the given index maps. -/
def block {a b : Nat} (R : Mat a b) (r : Fin d → Fin a) (c : Fin f → Fin b) : Mat d f :=
  Mat.fromRows (fun i j => (mult R (r i) (c j) : Int)) (by intro i j; exact Int.natCast_nonneg _)

theorem block_mult {a b : Nat} (R : Mat a b) (r : Fin d → Fin a) (c : Fin f → Fin b)
    (i : Fin d) (j : Fin f) : mult (block R r c) i j = mult R (r i) (c j) := by
  rw [mult,block,Mat.fromRows_unit,Int.toNat_natCast]

theorem decompose (R : Mat (d+e) (f+g))
    (h : ∀ i : Fin e, ∀ j : Fin f, mult R (i.natAdd d) (j.castAdd g) = 0) :
    ∃ D : Mat d f, ∃ T : Mat d g, ∃ E : Mat e g, R = upper D T E := by
  refine ⟨block R (fun i => i.castAdd e) (fun j => j.castAdd g),
    block R (fun i => i.castAdd e) (fun j => j.natAdd f),
    block R (fun i => i.natAdd d) (fun j => j.natAdd f),?_⟩
  apply AllSFT.by_mult
  intro i j
  cases i using Fin.addCases <;> cases j using Fin.addCases
  · rw [tl,block_mult]
  · rw [tr,block_mult]
  · rw [bl,h]
  · rw [br,block_mult]

theorem upper_injective {D' : Mat d f} {T' : Mat d g} {E' : Mat e g}
    (h : upper D T E = upper D' T' E') : D = D' ∧ T = T' ∧ E = E' := by
  refine ⟨AllSFT.by_mult ?_,AllSFT.by_mult ?_,AllSFT.by_mult ?_⟩
  · intro i j
    rw [← tl (T:=T) (E:=E),h,tl]
  · intro i j
    rw [← tr (D:=D) (E:=E),h,tr]
  · intro i j
    rw [← br (D:=D) (T:=T),h,br]

variable {P : Mat d d} {Q : Mat e e} {P' : Mat f f} {Q' : Mat g g}
  {X : Mat d e} {Y : Mat f g} {S : Mat (f+g) (d+e)}

theorem balance_of_forward
    (h : (upper P X Q).thenM (upper D T E) = (upper D T E).thenM (upper P' Y Q')) :
    Balance P Q' (X.thenM E) (D.thenM Y) T (zero d g) := by
  rw [product,product] at h
  have off := (upper_injective h).2.1
  rw [Balance,times_zero,zero_times,zero_right,zero_right,← off,commute_plus]

theorem balance (h : SE (upper P X Q) (upper P' Y Q') (upper D T E) S k) :
    Balance P Q' (X.thenM E) (D.thenM Y) T (zero d g) :=
  balance_of_forward (P':=P') (Q:=Q) (Mat.ext (funext h.forward))

end SFTDimension.BridgeDecompose
