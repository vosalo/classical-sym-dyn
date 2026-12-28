import SFTDimension.CommonFirstMass
import SFTDimension.PaidSupplierUniform

/-! Scale order for actual common preparation: finite supplier before
entrance payment; entrance payment before inventories; arbitrary
small numerical tolerances and the requested lower delay after
these fixed choices; extraction depth and fine precision later. -/
namespace SFTDimension.CommonHubMatching
open Bipartite ReturnRenewal Rectangle CoreSchedule
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open IntegralRounding (sum sum_zero sum_add sum_pick magnitude power_nonneg)
open ReturnPathMass hiding Path
open PrepaidPorts.Board
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {d ee : Nat} {A : Mat d d} {B : Mat ee ee}
variable {s M : K}

def supplyRadius (U V : Nat) : K := (V:K)/(U:K)

theorem supplyRadius_pos {U V : Nat} (pos : 0<V) (rate : V<U) :
    0<supplyRadius (K:=K) U V := by
  have p : (0:K)<(V:K) := by simpa only [Semiring.natCast_zero] using
    (OrderedRing.natCast_lt_natCast_of_lt (R:=K) 0 V pos)
  have q : (0:K)<(U:K) := by simpa only [Semiring.natCast_zero] using
    (OrderedRing.natCast_lt_natCast_of_lt (R:=K) 0 U (by omega))
  unfold supplyRadius
  rw [Field.div_eq_mul_inv]
  exact OrderedRing.mul_pos p (Field.IsOrdered.inv_pos_iff.mpr q)

private theorem div_bound (s M : K) (sp : 0<s) (mp : 0≤M) (n : Nat) :
    0≤M/s^n ∧ M=s^n*(M/s^n) := by
  have sn : 0<s^n := by
    induction n with
    | zero=>rw [pow_zero]; exact OrderedRing.zero_lt_one
    | succ n ih=> rw [pow_succ]; exact OrderedRing.mul_pos ih sp
  constructor
  · rw [Field.div_eq_mul_inv]
    exact OrderedRing.mul_nonneg mp (Field.IsOrdered.inv_nonneg_iff.mpr (by grind))
  · rw [CommSemiring.mul_comm,Field.div_mul_cancel (by grind)]

/-- A common spectral input needs only a strict based count and a
larger-radius first-return mass at one old graph. The common finite
menu, literal connector budget threshold, numeric inventory bounds,
and future arbitrarily fine retimed-extraction inputs follow. -/
theorem PreparedPair.uniform_supplier_inputs (P : PreparedPair A B)
    {c : Nat} (ha : P.r≤c) (hb : P.s≤c) (o : Fin c) (m U V : Nat)
    (pos : 0<V) (rate : V<U)
    (rich : ∃n,U^n<mult (P.C.matrix.pow n) P.C.hub P.C.hub*V^n)
    (arch : Arch K) (sp : 0<s) (ss : s≤1) (less : supplyRadius (K:=K) U V<s) (mp : 0≤M)
    (left : FullFirstMassBound P.C.table P.C.hub s M) :
    let r:=supplyRadius (K:=K) U V
    let u:=r/s
    0<r ∧ 0<u ∧ u<1 ∧ s*u=r ∧
    ∃ (F : Supply.Family) (l L : Nat),
      F.A=P.firstCount ∧ F.u=U ∧ F.v=V ∧ F.D<l ∧ l+3≤L ∧
      0<P.firstCount l ∧ 0<P.firstCount (l+1) ∧ 7≤P.firstCount (l+2) ∧ 0<P.firstCount (l+3) ∧
      ∀ E≥L, ∃ S0 x : K, 0≤S0 ∧ 0≤x ∧
      M≤s^(2*(E+1))*S0 ∧ M≤s^(E+1)*x ∧
      ∀ (a b e y : K) (Hmin : Nat),
        0<a→0<b→0<e→0<y→
        ∃ H, Hmin≤H ∧ ∀ h≥H,
          u^(h+1)*M≤s^(2*(E+1))*a ∧ ∀ N,
          ∃ dep : PaidReferenceScales.SmallDepths s u M a b e y E h N,
          ∃ (Q : RichExtract.AlignedPair c o h dep.n dep.n E h E h E (2*m) P.f),
          (∃ f : RankTiling.Iso (lab P.C.table) (lab Q.Y.table), RankTiling.Keeps P.C.hub (Q.Y.hub o) f) ∧
          (∃ g : RankTiling.Iso (lab P.D.table) (lab Q.right), RankTiling.Keeps P.D.hub (Q.Y.hub o) g) ∧
          FullFirstMassBound Q.Y.table (Q.Y.hub o) s M ∧
          FullFirstMassBound Q.right (Q.Y.hub o) s M := by
  intro r u
  have rp : 0<r := supplyRadius_pos pos rate
  have up : 0<u := by unfold u; rw [Field.div_eq_mul_inv]; exact OrderedRing.mul_pos rp (Field.IsOrdered.inv_pos_iff.mpr sp)
  have us : u<1 := by
    unfold u
    rw [Field.div_eq_mul_inv]
    have z := OrderedRing.mul_lt_mul_of_pos_right less (Field.IsOrdered.inv_pos_iff.mpr sp)
    rw [Field.mul_inv_cancel (show s≠0 by grind)] at z
    exact z
  have eq : s*u=r := by unfold u; rw [CommSemiring.mul_comm,Field.div_mul_cancel (show s≠0 by grind)]
  refine ⟨rp,up,us,eq,?_⟩
  obtain ⟨F,l,fa,fu,fv,sep,lk,ds,tw,hs⟩ := P.finite_common_menu U V pos rate rich
  obtain ⟨L,hL⟩ := P.uniform_after_entrance (K:=K) ha hb o m
  let L' := max L (l+3)
  refine ⟨F,l,L',fa,fu,fv,sep,by unfold L';omega,?_,?_,?_,?_,?_⟩
  · simpa [PreparedPair.firstCount,show l≠0 by omega] using lk
  · simpa [PreparedPair.firstCount,show l+1≠0 by omega] using ds
  · simpa [PreparedPair.firstCount,show l+2≠0 by omega] using tw
  · simpa [PreparedPair.firstCount,show l+3≠0 by omega] using hs
  · intro E lo
    obtain ⟨S0p,inv⟩ := div_bound s M sp mp (2*(E+1))
    obtain ⟨xp,ex⟩ := div_bound s M sp mp (E+1)
    refine ⟨M/s^(2*(E+1)),M/s^(E+1),S0p,xp,by rw [←inv];exact IsPreorder.le_refl _,by rw [←ex];exact IsPreorder.le_refl _,?_⟩
    intro a b e y Hmin ap bp ep yp
    exact hL E (by dsimp [L'] at lo; omega) s u M a b e y Hmin arch sp ss up us mp ap bp ep yp left (P.common_mass left)

#print axioms PreparedPair.uniform_supplier_inputs
end SFTDimension.CommonHubMatching
