import SFTDimension.FedExponent

/-! Decide the torsion of one connector class even when the entire
Sylvester cokernel has infinite exponent. -/
namespace SFTDimension.CycleFire
open Bridge Bipartite LoopTransfer
variable {r f z : Nat} {Q : Mat r r} {G : Mat f f} {Y : Mat r f}

def Torsion (Q : Mat r r) (Y : Mat r f) (G : Mat f f) (z : Nat) :=
  Same Q G ((scaleId r z).thenM Y) (Bridge.zero r f)

private abbrev TorIdx (r f : Nat) := Option (Bool × IJ r f)
private def torVal (x : TorIdx r f → Nat) (b : Bool) : Mat r f :=
  Signed.matrix fun i j => x (some (b,i,j))

private theorem torSum (x y : TorIdx r f → Nat) (b : Bool) :
    torVal (fun i => x i + y i) b = plus (torVal x b) (torVal y b) := by
  apply Signed.mat_ext
  intro i j
  change _ = atPos _ (i,j)
  rw [read]
  simp only [atPos,torVal,Signed.mult_matrix]

private def torLine (Q : Mat r r) (Y : Mat r f) (G : Mat f f)
    (x : TorIdx r f → Nat) (j : IJ r f) : Int :=
  let U := torVal x true
  let V := torVal x false
  let u := unitVec j.1
  (U.thenM G) u j.2 + (Q.thenM V) u j.2 - (Q.thenM U) u j.2 - (V.thenM G) u j.2 -
    Y (scaleId r (x none) u) j.2

private theorem torAdd (Q : Mat r r) (Y : Mat r f) (G : Mat f f)
    (x y : TorIdx r f → Nat) (j : IJ r f) :
    torLine Q Y G (fun i => x i + y i) j = torLine Q Y G x j + torLine Q Y G y j := by
  simp only [torLine,torSum,plus,Mat.thenM,scaleId,Int.natCast_add,Int.add_mul,Mat.add]
  omega

def finiteOrder (Q : Mat r r) (Y : Mat r f) (G : Mat f f) :=
  LoopBinary.check (none :: ([true,false].flatMap fun b =>
    (indices r f).map fun i => some (b,i))) (indices r f) (torLine Q Y G)
    (fun j => Y (unitVec j.1) j.2)

theorem finiteOrder_iff :
    finiteOrder Q Y G = true ↔ ∃ z, 0 < z ∧ Torsion Q Y G z := by
  rw [finiteOrder,LoopBinary.check_iff _ _ _ _ _ mem_indices (torAdd _ _ _)]
  · constructor
    · rintro ⟨x,u⟩
      refine ⟨x none+1,Nat.succ_pos _,torVal x true,torVal x false,
        Mat.ext (funext (Mat.by_rows ?_))⟩
      intro i
      funext j
      have h := u (i,j)
      simp only [torLine,plus,zero,Mat.thenM,scaleId,Int.natCast_add,Int.natCast_one,
        Int.add_mul,Int.one_mul,Mat.add] at h ⊢
      omega
    · rintro ⟨_|q,p,U,V,h⟩
      · contradiction
      let x : TorIdx r f → Nat := fun t => match t with
        | none => q
        | some (b,i,j) => mult (if b then U else V) i j
      have a : torVal x true = U := Signed.mat_ext fun i j => Signed.mult_matrix _ i j
      have b : torVal x false = V := Signed.mat_ext fun i j => Signed.mult_matrix _ i j
      refine ⟨x,fun j => ?_⟩
      have g := congrArg (fun M => M (unitVec j.1) j.2) h
      simp only [torLine,a,b,show x none = q from rfl,plus,zero,Mat.thenM,scaleId,
        Int.natCast_succ,Int.add_mul,Int.one_mul,Mat.add] at g ⊢
      omega
  · intro j
    cases j with
    | none => simp
    | some t =>
      exact List.mem_cons_of_mem none (List.mem_flatMap.mpr ⟨t.1,by cases t.1 <;> simp,
        List.mem_map.mpr ⟨t.2,mem_indices _,rfl⟩⟩)

def torsionTest (Q : Mat r r) (Y : Mat r f) (G : Mat f f) (z : Nat) :=
  decide (0 < z) && sameTest Q G ((scaleId r z).thenM Y) (Bridge.zero r f)

theorem torsionTest_iff : torsionTest Q Y G z = true ↔ 0 < z ∧ Torsion Q Y G z := by
  rw [torsionTest,Bool.and_eq_true,decide_eq_true_eq,sameTest_iff,Torsion]

private theorem exists_tor (h : finiteOrder Q Y G = true) :
    ∃ z, torsionTest Q Y G z = true := by
  obtain ⟨z,a⟩ := finiteOrder_iff.mp h
  exact ⟨z,torsionTest_iff.mpr a⟩

def torsionOrder (Q : Mat r r) (Y : Mat r f) (G : Mat f f) : Option Nat :=
  if h : finiteOrder Q Y G = true then
    some (MinimalRules.least (torsionTest Q Y G) (exists_tor h) 0 (by intros; omega)).val
  else none

theorem torsion_none : torsionOrder Q Y G = none ↔ ¬ ∃ z, 0 < z ∧ Torsion Q Y G z := by
  rw [←finiteOrder_iff,torsionOrder]
  split <;> simp_all

theorem torsion_sound (h : torsionOrder Q Y G = some z) : 0 < z ∧ Torsion Q Y G z := by
  unfold torsionOrder at h
  split at h
  next b =>
    cases Option.some.inj h
    exact torsionTest_iff.mp (MinimalRules.least (torsionTest Q Y G) (exists_tor b) 0
      (by intros; omega)).property.1
  next => contradiction

theorem torsion_le (h : torsionOrder Q Y G = some z) {t : Nat} (ht : 0 < t) (u : Torsion Q Y G t) :
    z ≤ t := by
  unfold torsionOrder at h
  split at h
  next b =>
    cases Option.some.inj h
    exact Nat.le_of_not_gt fun lt => (MinimalRules.least (torsionTest Q Y G) (exists_tor b) 0
      (by intros; omega)).property.2 t lt (torsionTest_iff.mpr ⟨ht,u⟩)
  next => contradiction

#print axioms torsionOrder
#print axioms torsion_none
#print axioms torsion_sound
#print axioms torsion_le
end SFTDimension.CycleFire
