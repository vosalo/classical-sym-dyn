import SFTDimension.Bridge
import SFTDimension.BridgeGrowth

/-!
# Identifying the sink block after transport

In an upper triangular presentation with primitive diagonal blocks and
at least one connecting edge, the lower block is the unique nonempty
proper set of vertices closed under successors. The product identity for
a shift equivalence ensures that a transported set is nonempty and proper.
-/

namespace SFTDimension.BridgeEnds
open Bipartite Bridge BridgeGrowth

variable {d e f g k : Nat}
variable {P : Mat d d} {X : Mat d e} {Q : Mat e e}
variable {P' : Mat f f} {Y : Mat f g} {Q' : Mat g g}

def down (d e : Nat) : Fin (d+e) → Bool :=
  Fin.addCases (motive := fun _ => Bool) (fun _ => false) (fun _ => true)

@[simp] theorem down_left (i : Fin d) : down d e (i.castAdd e) = false := by
  simp [down]

@[simp] theorem down_right (j : Fin e) : down d e (j.natAdd d) = true := by
  simp [down]

private theorem left_unit (i : Fin d) :
    top (unitVec (i.castAdd e)) = unitVec i ∧ bot (unitVec (i.castAdd e)) = fun _ => 0 := by
  constructor
  · funext j
    unfold top unitVec
    simp [Fin.ext_iff]
  · funext j
    unfold bot unitVec
    simp [Fin.ext_iff]; omega

private theorem right_unit (i : Fin e) :
    top (unitVec (i.natAdd d)) = (fun _ => 0) ∧ bot (unitVec (i.natAdd d)) = unitVec i := by
  constructor
  · funext j
    unfold top unitVec
    simp [Fin.ext_iff]; omega
  · funext j
    unfold bot unitVec
    simp [Fin.ext_iff]

theorem upper_ll (P : Mat d d) (X : Mat d e) (Q : Mat e e) (i j : Fin d) :
    mult (upper P X Q) (i.castAdd e) (j.castAdd e) = mult P i j := by
  simp only [mult,upper,cat,Fin.addCases_left,(left_unit i).1]

theorem upper_lr (P : Mat d d) (X : Mat d e) (Q : Mat e e) (i : Fin d) (j : Fin e) :
    mult (upper P X Q) (i.castAdd e) (j.natAdd d) = mult X i j := by
  simp only [mult,upper,cat,Fin.addCases_right,(left_unit i).1,(left_unit i).2,
    Mat.zero,Int.add_zero]

theorem upper_rl (P : Mat d d) (X : Mat d e) (Q : Mat e e) (i : Fin e) (j : Fin d) :
    mult (upper P X Q) (i.natAdd d) (j.castAdd e) = 0 := by
  simp [mult,upper,cat,(right_unit i).1]

theorem upper_rr (P : Mat d d) (X : Mat d e) (Q : Mat e e) (i j : Fin e) :
    mult (upper P X Q) (i.natAdd d) (j.natAdd d) = mult Q i j := by
  simp only [mult,upper,cat,Fin.addCases_right,(right_unit i).1,(right_unit i).2,
    Mat.zero,Int.zero_add]

theorem down_closed (P : Mat d d) (X : Mat d e) (Q : Mat e e) :
    ∀ i j, down d e i = true → 0 < mult (upper P X Q) i j → down d e j = true := by
  intro i j
  cases i using Fin.addCases with
  | left i => simp
  | right i =>
    cases j using Fin.addCases with
    | left j => simp [upper_rl]
    | right j => simp

private theorem factor {A : Mat d f} {R : Mat d e} {S : Mat e f}
    (h : R.thenM S = A) {i : Fin d} {j : Fin f} (p : 0 < mult A i j) :
    ∃ k, 0 < mult R i k ∧ 0 < mult S k j := by
  let a : Arrow A := ⟨i,j,⟨0,p⟩⟩
  let t := unpack h a
  have src : t.left.src = i := (fields h a).1
  have dst : t.right.dst = j := (fields h a).2
  refine ⟨t.left.dst, ?_, ?_⟩
  · rw [← src]
    exact Nat.zero_lt_of_lt t.left.copy.isLt
  · rw [← dst, t.ok]
    exact Nat.zero_lt_of_lt t.right.copy.isLt

private theorem propagate {p : Fin d → Bool}
    (closed : ∀ i j, p i = true → 0 < mult P i j → p j = true) (n : Nat)
    (i j : Fin d) (edge : 0 < mult (P.pow n) i j) (hi : p i = true) : p j = true := by
  induction n generalizing j with
  | zero =>
    have eq : i = j := by
      by_cases e : i = j
      · exact e
      · simp [mult,unitVec,e] at edge
    rwa [← eq]
  | succ n ih =>
    obtain ⟨k,a,b⟩ := factor (show (P.pow n).thenM P = P.pow (n+1) by rfl) edge
    exact closed k j (ih k a) b

private theorem full (hp : Primitive P) {p : Fin d → Bool}
    (closed : ∀ i j, p i = true → 0 < mult P i j → p j = true)
    (i : Fin d) (hi : p i = true) (j : Fin d) : p j = true := by
  obtain ⟨n,_,pos⟩ := powers_positive hp
  exact propagate closed n i j (pos n (Nat.le_refl _) i j) hi

/-- Classify successor-closed sets using the bridge in its specified direction. -/
theorem unique (hp : Primitive P) (hq : Primitive Q) (hx : PositiveEntry X)
    {q : Fin (d+e) → Bool}
    (closed : ∀ i j, q i = true → 0 < mult (upper P X Q) i j → q j = true)
    (someIn : ∃ i, q i = true) (someOut : ∃ j, q j ≠ true) :
    q = down d e := by
  have first (i j : Fin d) (hi : q (i.castAdd e) = true) (edge : 0 < mult P i j) :
      q (j.castAdd e) = true :=
    closed _ _ hi (by rw [upper_ll]; exact edge)
  have last (i j : Fin e) (hi : q (i.natAdd d) = true) (edge : 0 < mult Q i j) :
      q (j.natAdd d) = true :=
    closed _ _ hi (by rw [upper_rr]; exact edge)
  obtain ⟨u,v,bridge⟩ := hx
  have no_top (i : Fin d) : q (i.castAdd e) ≠ true := by
    intro hi
    have topAll := full hp (p := fun j => q (j.castAdd e)) first i hi
    have hv : q (v.natAdd d) = true :=
      closed _ _ (topAll u) (by rw [upper_lr]; exact bridge)
    obtain ⟨j,hj⟩ := someOut
    apply hj
    cases j using Fin.addCases with
    | left j => exact topAll j
    | right j => exact full hq (p := fun t => q (t.natAdd d)) last v hv j
  obtain ⟨j,hj⟩ := someIn
  cases j using Fin.addCases with
  | left j => exact (no_top j hj).elim
  | right j =>
    funext i
    cases i using Fin.addCases with
    | left i => simpa using no_top i
    | right i =>
      rw [down_right]
      exact full hq (p := fun t => q (t.natAdd d)) last j hj i

