import SFTDimension.ComparisonPaddingRotor
import SFTDimension.SignedStationaryCost

/-! Lift the isolated calibration readout to arbitrary weighted boards.
Literal stationary extension preserves signed costs, and the newly
introduced linear algebra padding can now be performed unconditionally.
No first conjugacy and no isolated rows of either original table are
assumed. -/
namespace SFTDimension.Signed.Countdown.ComparisonPadding
open LayerSymbol LayerSymbol.Poly RelativeRankDescent RelativeFiniteCover RelativeCardinality
open RotationStage.Family IsolatedRotorExtension StationarySum
variable {d a H : Nat}
variable {M Q : Table d} {u : W (Fin d)} {row : Nat→Nat} {pos : 0<H}

theorem cost_pad (p : CrossActs pos M Q u row) (C : Table a) (n : Nat) (hn : 0<n) :
    (flatExtension C p).value n=row n := by
  rw [flatExtension,extend_value p.walk _ hn,p.cost n hn]

/-- No isolated component of either input is required. All calibration
components are appended as a common stationary summand and removed
algebraically by stable relative descent. -/
theorem general_comparison_iff
    (T : Triple (Fin d)) {N b : Nat} (hb : 0<b) (depth : 2*(b+1)≤N+1)
    {u w : W (Fin d)} (hu : Jet N u) (hw : Jet N w)
    (M Q : Table d) (D : Nat) (bm : TableBound M D) (bq : TableBound Q D)
    (nonnegQ : ∀ i j k,0≤Q i j k) (costRow : Nat→Nat)
    (eq : leftApply u (presentation M)=rightApply w (presentation Q))
    (actual : ∀ H (pos : 0<H),D<H→∃ row : Nat→Nat, Nonempty (CrossActs pos M Q u row) ∧
      ∀ p,0<p→p≤b→row p=costRow p)
    (boundedCost : ∀ p,0<p→costRow p<p) :
    Rel (b-1) false (u*w⁻¹) 1 ↔ ∀ p,0<p→p≤b→costRow p=0 := by
  let C := tailTable N
  let P := augmented M N
  let R := augmented Q N
  let E := max D (N+1)
  let Ts := augmentedMarks d N
  let Tr := augmentedDummy d N
  have br : TableBound R E := augmented_bound Q bq N
  have nr : ∀ i j h,0≤R i j h := augmented_nonneg Q nonnegQ N
  have ro : ∀ H (pos : 0<H),E<H→Nonempty (ClockRotors pos R Ts N) := by
    intro H pos big
    apply clockRotors_of_table pos R nr (fun i j k hk=>br i j k (by omega)) Ts N
    · exact iso_mark Q N
    · exact fun k _=>iso_spare Q N k
  have actual' : ∀ H (pos : 0<H),E<H→∃ row : Nat→Nat, Nonempty (CrossActs pos P R (padW u (N+3)) row) ∧
      ∀ p,0<p→p≤b→row p=costRow p := by
    intro H pos big
    obtain ⟨row,⟨p⟩,ag⟩:=actual H pos (by dsimp [E] at big;omega)
    refine ⟨fun n=>(flatExtension C p).value n,⟨paddedActs C p⟩,?_⟩
    intro n hn le
    exact (cost_pad p C n hn).trans (ag n hn le)
  have algeq : leftApply (padW u (N+3)) (presentation P)=rightApply (padW w (N+3)) (presentation R) := exact_pad C eq
  have rel := isolated_comparison_flexible_iff Tr Ts hb depth
    (padJet hu (N+3)) (padJet hw (N+3)) P R E (augmented_bound M bm N) costRow algeq actual' ro boundedCost
    (augmentedPeriod d N) (period_positive d N) (markPeriod d N) (fun k _=>sparePeriod d N k)
    (fun k hk=>agreesRotor R (Ts k).a (Ts k).b (k+2) _ (markPeriod d N k hk) (sparePeriod d N k) (iso_mark Q N k hk) (iso_spare Q N k))
    (agreesDummy R Tr.a Tr.b (iso_dummy_a Q N) (iso_dummy_b Q N))
    (fun H p _=>zeroBase p R Tr.a (iso_dummy_a Q N))
    (fun H p _=>zeroBase p R Tr.b (iso_dummy_b Q N))
  rw [←pad_inv,←pad_mul,pad_rel_iff T (b-1) (N+3)] at rel
  exact rel

#print axioms general_comparison_iff
end SFTDimension.Signed.Countdown.ComparisonPadding
