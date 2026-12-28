import SFTDimension.WeightedPhysicalLegality

/-! Source-discounted delays for physical rectangles. These are the
transpose of the destination-weighted analytic precision. -/
namespace SFTDimension.HubChart
open Lean.Grind Semiring Std SeriesInverse SeriesDeterminant AnalyticMatrix AnalyticSpare
open IntegralRounding (sum sum_zero sum_pick magnitude)
open AnalyticSpareBounds Rectangle Rectangle.Positive
open AsymmetricGridRounding WeightFilteredAlgebra WeightedPerronLift
attribute [local instance] Semiring.natCast Ring.intCast
variable {K : Type} [CommRing K] {d h : Nat}

def transM (A : M K d) : M K d := fun i j=>A j i

theorem transM_comp (A B : M K d) : transM (compose A B)=compose (transM B) (transM A) := by
  funext i j n
  unfold transM compose
  apply congrArg (sum d)
  funext k
  rw [SeriesInverse.comm]

theorem SourceFiltered.ident (w : Fin d→Nat) : SourceFiltered w (I : M K d) := by
  intro i j n hn
  have ne : j≠i := by intro e; subst j; omega
  unfold I identity; dsimp only; rw [if_neg ne]

theorem SourceFiltered.add {w : Fin d→Nat} {A B : M K d} (a : SourceFiltered w A)
    (b : SourceFiltered w B) : SourceFiltered w (add A B) := WA.add a b

theorem SourceFiltered.neg {w : Fin d→Nat} {A : M K d} (a : SourceFiltered w A) :
    SourceFiltered w (neg A) := WA.neg a

theorem SourceFiltered.comp {w : Fin d→Nat} {A B : M K d} (a : SourceFiltered w A)
    (b : SourceFiltered w B) : SourceFiltered w (compose A B) := by
  change WA w (transM (compose A B))
  rw [transM_comp]
  exact WA.comp b a

theorem SourceFiltered.zero_rows {w : Fin d→Nat} {A : M K d}
    (z : ∀ i j n, w i≠0→A i j n=0) : SourceFiltered w A := by
  intro i j n hn
  exact z j i n (by omega)

theorem SourceDelayed.add {w : Fin d→Nat} {A B : M K d} (a : SourceDelayed w h A)
    (b : SourceDelayed w h B) : SourceDelayed w h (add A B) := WM.add a b

theorem SourceDelayed.neg {w : Fin d→Nat} {A : M K d} (a : SourceDelayed w h A) :
    SourceDelayed w h (neg A) := WM.neg a

theorem SourceDelayed.filtered {w : Fin d→Nat} {A : M K d} (a : SourceDelayed w h A) :
    SourceFiltered w A := WA.weighted_sub a

theorem SourceDelayed.comp_left {w : Fin d→Nat} {A B : M K d} (a : SourceDelayed w h A) :
    SourceDelayed w h (compose A B) := by
  change WM (fun _=>0) w h (transM (compose A B))
  rw [transM_comp]
  intro i j n hn
  unfold compose
  apply sum_zero
  intro k
  unfold mul
  apply sum_zero
  intro l
  dsimp only
  unfold transM
  have z := a k j l.val (by dsimp only at hn ⊢; have := l.isLt; omega)
  change A j k l.val=0 at z
  rw [z,Semiring.mul_zero]

theorem SourceDelayed.comp_right {w : Fin d→Nat} {A B : M K d} (a : SourceFiltered w A)
    (b : SourceDelayed w h B) : SourceDelayed w h (compose A B) := by
  change WM (fun _=>0) w h (transM (compose A B))
  rw [transM_comp]
  exact weighted_right b a

theorem source_sparse {w : Fin d→Nat} (i j : Fin d) (x : Nat→K)
    (late : Delay (h+w i) x) : SourceDelayed w h (sparse i j x) := by
  intro a b n hn
  unfold sparse
  dsimp only
  split
  · next e =>
    obtain ⟨eq,_⟩ := e
    subst b
    exact late n (by dsimp only at hn; omega)
  · rfl

theorem firstRect_weighted {w : Fin d→Nat} {P : M K d} (p : SourceFiltered w P)
    (i j : Fin d) (x : Nat→K) (late : Delay (h+w i) x) :
    SourceDelayed w h (firstRect P i j x) :=
  SourceDelayed.comp_right p (source_sparse i j x late)

theorem secondRect_weighted {w : Fin d→Nat} (Q : M K d) (p q j : Fin d) (y : Nat→K)
    (lp : Delay (h+w p) y) (lq : Delay (h+w q) y) :
    SourceDelayed w h (secondRect Q p q j y) :=
  ((source_sparse p j y lp).add (source_sparse q j y lq).neg).comp_left

/-- All four chart transformations respect source filtering provided
the old hub and each added copy have weight zero. No bound on weights
of ordinary/marked vertices is used. -/
theorem ProtectedHub.filtered_charts {L : CopyLayout d} {T : Twins L} {V : M Int d}
    (H : ProtectedHub L T V) (w : Fin d→Nat) (hub : w H.hub=0)
    (new : ∀ i, L.old i=false→w i=0) :
    SourceFiltered w H.Pleft ∧ SourceFiltered w H.PleftInv ∧
    SourceFiltered w H.Pright ∧ SourceFiltered w H.PrightInv := by
  have c : SourceFiltered w (L.C : M Int d) := SourceFiltered.zero_rows (fun i j n wi=>by
    unfold CopyLayout.C
    split
    · next e => have t := H.only_hub j e.1; rw [e.2,t,hub] at wi; contradiction
    · rfl)
  have D : SourceFiltered w (L.D V) := SourceFiltered.zero_rows (fun i j n wi=>by
    unfold CopyLayout.D
    split
    · next e => exact False.elim (wi (new i e))
    · rfl)
  have U : SourceFiltered w T.U := SourceFiltered.zero_rows (fun i j n wi=>by
    unfold Twins.U
    split
    · next e => rw [e.1,new _ T.new_a] at wi; contradiction
    · rfl)
  have W : SourceFiltered w T.V := SourceFiltered.zero_rows (fun i j n wi=>by
    unfold Twins.V
    split
    · next e => exact False.elim (wi (new i (T.new_slot i e.1)))
    · rfl)
  have B : SourceFiltered w (bridgeMatrix H.bridge) := SourceFiltered.zero_rows (fun i j n wi=>by
    unfold bridgeMatrix sparse
    split
    · next e=>rw [e.1,new _ H.new_s] at wi; contradiction
    · rfl)
  have S : SourceFiltered w T.S := ((SourceFiltered.ident w).add U.neg).comp ((SourceFiltered.ident w).add W)
  have Si : SourceFiltered w T.Sinv := ((SourceFiltered.ident w).add W.neg).comp ((SourceFiltered.ident w).add U)
  exact ⟨(((SourceFiltered.ident w).add B).comp ((SourceFiltered.ident w).add c.neg)).comp S,
    Si.comp (((SourceFiltered.ident w).add c).comp ((SourceFiltered.ident w).add B.neg)),
    (((SourceFiltered.ident w).add c.neg).comp ((SourceFiltered.ident w).add D)).comp S,
    Si.comp (((SourceFiltered.ident w).add D.neg).comp ((SourceFiltered.ident w).add c))⟩

#print axioms ProtectedHub.filtered_charts
end SFTDimension.HubChart
