import SFTDimension.RestrictedPowerRadius
import SFTDimension.PreparedSupplierScales

/-! The two numerical hypotheses in the common paid supplier input
are now unconditional for the literal prepared charts, over Rat. The
prepared pair's nonempty primitive deletion guarantees branching of the
full graph; comparison of deletion eigenvectors is not needed. -/
namespace SFTDimension.CommonHubMatching
open Bipartite ReturnRenewal Rectangle CoreSchedule
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open ReturnPathMass hiding Path
open PrepaidPorts.Board
attribute [local instance] Semiring.natCast Ring.intCast

variable {d ee : Nat} {A : Mat d d} {B : Mat ee ee}

theorem PreparedPair.chart_branch (P : PreparedPair A B) :
    BridgeGrowth.Branching P.C.matrix := by
  apply BridgeGrowth.of_order P.primA
  let i:=P.σ ⟨0,P.deleteA.1⟩
  have ne : i≠P.C.hub := (P.coverA i).mp ⟨⟨0,P.deleteA.1⟩,rfl⟩
  have hi:=i.isLt
  have hh:=P.C.hub.isLt
  by_cases q:1<P.r
  · exact q
  · exfalso
    apply ne
    apply Fin.ext
    omega

theorem PreparedPair.spectral_inputs (P : PreparedPair A B) :
    ∃ (U V : Nat) (s M : Rat), 0<V ∧ V<U ∧
      (∃ n,U^n<mult (P.C.matrix.pow n) P.C.hub P.C.hub*V^n) ∧
      0<s ∧ s≤1 ∧ supplyRadius (K:=Rat) U V<s ∧
      0≤M ∧ FullFirstMassBound P.C.table P.C.hub s M :=
  P.C.spectral_inputs P.primA P.chart_branch

/-- All the actual common supplier input data, scale order, and
arbitrarily fine paid-extraction witnesses in uniform_supplier_inputs,
without imposing any spectral input premise. The input pair is the
one already produced by general_prepared_of_iso. -/
theorem PreparedPair.uniform_supplier_exists (P : PreparedPair A B)
    {c : Nat} (ha : P.r≤c) (hb : P.s≤c) (o : Fin c) (m : Nat) :
    ∃ (U V : Nat) (s M : Rat),
      0<V ∧ V<U ∧
      (∃ n,U^n<mult (P.C.matrix.pow n) P.C.hub P.C.hub*V^n) ∧
      0<s ∧ s≤1 ∧ supplyRadius (K:=Rat) U V<s ∧
      0≤M ∧ FullFirstMassBound P.C.table P.C.hub s M ∧
      let r:=supplyRadius (K:=Rat) U V
      let u:=r/s
      0<r ∧ 0<u ∧ u<1 ∧ s*u=r ∧
      ∃ (F : Supply.Family) (l L : Nat),
        F.A=P.firstCount ∧ F.u=U ∧ F.v=V ∧ F.D<l ∧ l+3≤L ∧
        0<P.firstCount l ∧ 0<P.firstCount (l+1) ∧ 7≤P.firstCount (l+2) ∧ 0<P.firstCount (l+3) ∧
        ∀ E≥L, ∃ S0 x : Rat, 0≤S0 ∧ 0≤x ∧
        M≤s^(2*(E+1))*S0 ∧ M≤s^(E+1)*x ∧
        ∀ (a b e y : Rat) (Hmin : Nat),
          0<a→0<b→0<e→0<y→
          ∃ H, Hmin≤H ∧ ∀ h≥H,
            u^(h+1)*M≤s^(2*(E+1))*a ∧ ∀ N,
            ∃ dep : PaidReferenceScales.SmallDepths s u M a b e y E h N,
            ∃ (Q : RichExtract.AlignedPair c o h dep.n dep.n E h E h E (2*m) P.f),
            (∃ f : RankTiling.Iso (lab P.C.table) (lab Q.Y.table), RankTiling.Keeps P.C.hub (Q.Y.hub o) f) ∧
            (∃ g : RankTiling.Iso (lab P.D.table) (lab Q.right), RankTiling.Keeps P.D.hub (Q.Y.hub o) g) ∧
            FullFirstMassBound Q.Y.table (Q.Y.hub o) s M ∧
            FullFirstMassBound Q.right (Q.Y.hub o) s M := by
  obtain ⟨U,V,s,M,vp,rate,rich,sp,ss,less,mp,left⟩:=P.spectral_inputs
  exact ⟨U,V,s,M,vp,rate,rich,sp,ss,less,mp,left,
    P.uniform_supplier_inputs ha hb o m U V vp rate rich rationalArch sp ss less mp left⟩

#print axioms PreparedPair.chart_branch
#print axioms PreparedPair.spectral_inputs
#print axioms PreparedPair.uniform_supplier_exists
end SFTDimension.CommonHubMatching
