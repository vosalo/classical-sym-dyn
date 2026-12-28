import SFTDimension.SignedChartRelative
import SFTDimension.RotorComparisonFlexible
import SFTDimension.IsolatedRotorExtension

/-! On nonnegative weighted comparisons equipped with isolated
calibration rows, the high-word class is read from the signed character
of the supplied quotient isomorphism relative to the intrinsic short
matching. This is a genuine comparison between different shifts, and
does not suppose a first conjugacy. The isolated rows are explicit
hypotheses; adding them to a prepared comparison with the correct
relative character still requires a padding theorem. -/
namespace SFTDimension.Signed.Countdown
open Rectangle MergeRouteAction Whitehead PresentationModel
open PhysicalCountdown PhysicalCountdown.TableChart
open WeightedPresentation WeightedTableDet FreePolynomialMatrix
open LayerSymbol LayerSymbol.Poly DelaySort RelativeRankDescent RelativeFiniteCover
open Lean.Grind Semiring Std AnalyticMatrix AnalyticRoots
open SeriesInverse SeriesDeterminant WeightedNormalEndpoint OrderedWordEndpoint
open Periodic PeriodicAction RotationStage.Family IsoRelative IsolatedRotorExtension
attribute [local instance] Semiring.natCast Ring.intCast
noncomputable section
set_option linter.unusedSectionVars false

variable {d : Nat} {A B : Counts d}
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {r : {x : K // 0≤x}}

theorem zeroBase {H : Nat} (pos : 0<H) (M : Table d) (i : Fin d)
    (dummy : IsolatedTable M i 0) : same (clock pos M) (0,baseVec pos i) (stZero (d*H)) := by
  unfold same stZero
  refine ⟨1,by omega,by omega,?_⟩
  change clock pos M (baseVec pos i)=clock pos M (fun _=>0)
  rw [ZMat.zero]
  funext v
  change (clock pos M).entry (base pos i) v=0
  rw [clock_entry,level_base,if_pos rfl,chain_base,dummy _ _ _ (.inr rfl)]
  rw [if_neg (by intro h;omega)]

theorem agreesRotor (M : Table d) (a c : Fin d) (m : Nat) (period : Fin d→Option Nat)
    (pa : period a=some m) (pc : period c=none)
    (ia : IsolatedTable M a m) (ic : IsolatedTable M c 0) :
    agreesOn a c (presentation M) (presentation (rotorTable period)) := by
  intro i j k hh
  cases k with
  | zero=>rfl
  | succ k=>
    change -(M i j k)=-(rotorTable period i j k)
    apply congrArg Neg.neg
    unfold rotorTable
    rcases hh with h|h|h|h
    · subst i; rw [ia _ _ _ (.inl rfl),pa]
      by_cases e:a=j <;> simp [e,eq_comm]
    · subst i; rw [ic _ _ _ (.inl rfl),pc]
      simp
    · subst j; rw [ia _ _ _ (.inr rfl)]
      by_cases e:i=a
      · subst i; simp [pa,eq_comm]
      · simp [e]
    · subst j; rw [ic _ _ _ (.inr rfl)]
      by_cases e:i=c
      · subst i; simp [pc]
      · simp [e]

theorem agreesDummy (M : Table d) (a c : Fin d)
    (ia : IsolatedTable M a 0) (ic : IsolatedTable M c 0) :
    agreesOn a c (presentation M) identityPolynomial := by
  intro i j k hh
  cases k with
  | zero=>rfl
  | succ k=>
    change -M i j k=-(0:Int)
    rcases hh with h|h|h|h
    · rw [ia _ _ _ (.inl h),if_neg (by intro h;omega)]
    · rw [ic _ _ _ (.inl h),if_neg (by intro h;omega)]
    · rw [ia _ _ _ (.inr h),if_neg (by intro h;omega)]
    · rw [ic _ _ _ (.inr h),if_neg (by intro h;omega)]

variable (D : Data (lab A)) (J : Data (lab B))
variable (U : SFTDimension.Iso D.graph J.graph)

/-- The cutoff used to compare signed characters can be chosen before
the rotor calibration fixes its (potentially much larger) common clock. -/
theorem isolated_word_cost_iff (ga : Good A) (gb : Good B)
    (T : Triple (Fin d)) (Ts : Nat→Triple (Fin d))
    {N b : Nat} (hb:0<b) (depth:2*(b+1)≤N+1)
    {u w : W (Fin d)} (hu : Jet N u) (hw : Jet N w)
    (F : Hom (Stream.M d) (Stream.M d))
    (read : (readW r u).f=readK (K:=K) F)
    (act : ∀ x,quotientMap J (F x)=U.act (quotientMap D x))
    (eq : leftApply u (presentation (ofCounts A))=rightApply w (presentation (ofCounts B)))
    (he : ∀ i j h,h<b→A ⟨j,i,h⟩=B ⟨j,i,h⟩)
    (period : Fin d→Option Nat) (positive : ∀ i m,period i=some m→0<m)
    (pa : ∀ k,k<N→period (Ts k).a=some (k+2))
    (pb : ∀ k,k<N→period (Ts k).b=none)
    (isolated : ∀ k,k<N→IsolatedTable (ofCounts B) (Ts k).a (k+2))
    (dummy : ∀ k,k<N→IsolatedTable (ofCounts B) (Ts k).b 0)
    (za : IsolatedTable (ofCounts B) T.a 0) (zb : IsolatedTable (ofCounts B) T.b 0)
    {H : Nat} (pos : 0<H) (bigD : D.bound<H) (bigJ : J.bound<H) :
    Rel (b-1) false (u*w⁻¹) 1 ↔ ∀ p,0<p→p≤b→chi (chartOrdered D J pos bigD bigJ U) p=0 := by
  let k := max D.bound J.bound+1
  have ba : TableBound (ofCounts A) k := fun i j h hh=>
    PhysicalCountdown.TableChart.bound (H:=k) D (by dsimp [k];omega) ⟨j,i,h⟩ hh ga
  have bb : TableBound (ofCounts B) k := fun i j h hh=>
    PhysicalCountdown.TableChart.bound (H:=k) J (by dsimp [k];omega) ⟨j,i,h⟩ hh gb
  apply isolated_comparison_flexible_iff T Ts hb depth hu hw (ofCounts A) (ofCounts B) k ba
    (chi (chartOrdered D J pos bigD bigJ U)) eq _ _
    (fun p hp=>chi_bound _ hp) period positive pa pb
    (fun l hl=>agreesRotor _ _ _ _ _ (pa l hl) (pb l hl) (isolated l hl) (dummy l hl))
    (agreesDummy _ _ _ za zb)
    (fun H p _=>zeroBase p _ _ za) (fun H p _=>zeroBase p _ _ zb)
  · intro H' pos' big
    have d':D.bound<H' := by dsimp [k] at big;omega
    have j':J.bound<H' := by dsimp [k] at big;omega
    refine ⟨chi (chartOrdered D J pos' d' j' U),
      chart_word_walk D J pos' d' j' U ga gb u F read act,?_⟩
    intro p hp small
    exact comparison_chi_height_independent D J d' j' pos' U bigD bigJ pos he hp small
  · intro H' pos' big
    exact clockRotors_of_table pos' (ofCounts B) (fun i j h=>gb _) (fun i j h hh=>bb i j h (by omega)) Ts N isolated dummy

/-- Relative phase compatibility on the actual named weighted periods
is equivalent to the vanishing charted character. This statement
requires no high words and no isolated rows. -/
theorem chart_zero_iff_match {H n : Nat} (pos : 0<H) (bigD : D.bound<H) (bigJ : J.bound<H) (hn : 0<n) :
    chi (chartOrdered D J pos bigD bigJ U) n=0 ↔
      sg (IsoRelative.matchSystem D J bigD bigJ pos U) n=chi U n := by
  have t:=relative_sg_formula D J bigD bigJ pos U n hn
  have a:=chi_bound (chartOrdered D J pos bigD bigJ U) hn
  have b : sg (IsoRelative.matchSystem D J bigD bigJ pos U) n<n := Nat.mod_lt _ hn
  constructor
  · intro z
    rwa [z,Nat.zero_add,Nat.mod_eq_of_lt b] at t
  · intro z
    rw [←z] at t
    by_cases small : chi (chartOrdered D J pos bigD bigJ U) n+sg (IsoRelative.matchSystem D J bigD bigJ pos U) n<n
    · rw [Nat.mod_eq_of_lt small] at t;omega
    · rw [Nat.mod_eq_sub_mod (by omega : n≤chi (chartOrdered D J pos bigD bigJ U) n+sg (IsoRelative.matchSystem D J bigD bigJ pos U) n),
          Nat.mod_eq_of_lt (by omega)] at t
      omega

#print axioms isolated_word_cost_iff
#print axioms chart_zero_iff_match
end
end SFTDimension.Signed.Countdown
