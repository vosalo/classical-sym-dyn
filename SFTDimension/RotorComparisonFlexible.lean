import SFTDimension.RotorComparisonReadout

/-! Only low costs must be independent of clock height. This variant
allows the higher costs to vary arbitrarily with the clock chart. -/
namespace SFTDimension.Signed.Countdown.RotationStage.Family
open LayerSymbol LayerSymbol.Laws LayerSymbol.Poly RelativeFiniteCover RelativeRankDescent DelaySort
variable {d n : Nat}
open Lean.Grind Semiring Std AnalyticMatrix AnalyticRoots
open SeriesInverse SeriesDeterminant OrderedWordEndpoint
theorem normalized_comparison_flexible (T : Triple (Fin d)) (Ts : Nat→Triple (Fin d))
    {N b : Nat} (hb:0<b) (depth:2*(b+1)≤N+1)
    {u w : W (Fin d)} (hu : Jet N u) (hw : Jet N w)
    (M Q : Table d) (D : Nat) (bounded : TableBound M D) (costRow : Nat→Nat)
    (eq : leftApply u (presentation M)=rightApply w (presentation Q))
    (actual : ∀ H (pos : 0<H),D<H→∃ row : Nat→Nat, Nonempty (CrossActs pos M Q u row) ∧
      ∀ p,0<p→p≤b→row p=costRow p)
    (rotors : ∀ H (pos : 0<H),D<H→Nonempty (ClockRotors pos Q Ts N))
    (rotorEq : ∀ v : Digits N,leftApply (leftRead Ts N v) (presentation Q)=rightApply (rightRead Ts N v) (presentation Q))
    (dummyEq : ∀ z : Digits N,leftApply (dummyRead T N z) (presentation Q)=rightApply (dummyRead T N z) (presentation Q))
    (dummyNeutral : ∀ H (pos : 0<H),D<H→∀ z : Digits N, Neutral (clock pos Q) (baseVec pos) (dummyRead T N z)) :
    ∃ v : Digits N, Rel N false (u*w⁻¹) (rightRead Ts N v) ∧
      ∀ p,0<p→p≤b→(costRow p+phase v p)%p=0 := by
  obtain ⟨v,z,rel,hL,hR⟩:=normalize_both T Ts hu hw
  obtain ⟨U,lU,eU⟩:=normal_delayed T (show 0<b+1 by omega) depth _ hL
  obtain ⟨V,lV,eV⟩:=normal_delayed T (show 0<b+1 by omega) depth _ hR
  have ex : leftApply U (presentation M)=rightApply V (presentation Q) := by
    rw [right_congr_exact d V _ _ eV,←balanced_exact eq Ts T v z (rotorEq v) (dummyEq z)]
    funext i j p
    exact congrFun (congrFun (eU _) i) p
  let H:=D+2*(wordDegree U+wordDegree V)+2
  have pos : 0<H:=by dsimp [H];omega
  have big : D<H:=by dsimp [H];omega
  obtain ⟨late⟩:=exact_endpoint pos (show 0<b+1 by omega) lU lV M Q D bounded (by dsimp [H];omega) ex
  obtain ⟨row,⟨act⟩,ag⟩:=actual H pos big
  obtain ⟨rr⟩:=rotors H pos big
  let r := readActs N rr.rotor rr.periodic rr.dummy v (Nat.le_refl _)
  let p:=act.walk.comp r.walk
  have base := compose_base act.walk r.walk (baseVec pos) (baseVec pos) (baseVec pos) _ _ act.action r.action
  have baseLate : ∀ i,same (clock pos Q) (push p (0,baseVec pos i)) ((wordExpr U i).eval (clock pos Q) (baseVec pos)) := by
    intro i
    apply (base i).trans
    have neu := (dummyNeutral H pos big z).inv.subst (wordExpr (leftRead Ts N v*u) i)
    apply neu.symm.trans
    apply Expr.same_of_coeff
    rw [←show wordExpr (balancedL Ts T N u v z) i=(wordExpr (leftRead Ts N v*u) i).subst (wordExpr (dummyRead T N z)⁻¹) from rfl,wordExpr_coeff,wordExpr_coeff,eU]
  refine ⟨v,rel,fun j hj jb=>?_⟩
  have cost : p.value j=late.walk.value j := by
    apply p.independent_base pos M late.walk hj
    intro i
    have t := (baseLate i).trans (late.action i).symm
    simpa only [same,push,Nat.zero_add,baseVec] using t
  rw [←ag j hj jb,←act.cost j hj,←read_cost N rr.rotor rr.periodic rr.dummy v (Nat.le_refl _) hj]
  change p.value j=0
  rw [cost]
  exact late.cost_zero j hj (by omega)

theorem isolated_comparison_flexible_iff (T : Triple (Fin d)) (Ts : Nat→Triple (Fin d))
    {N b : Nat} (hb:0<b) (depth:2*(b+1)≤N+1)
    {u w : W (Fin d)} (hu : Jet N u) (hw : Jet N w)
    (M Q : Table d) (D : Nat) (bounded : TableBound M D) (costRow : Nat→Nat)
    (eq : leftApply u (presentation M)=rightApply w (presentation Q))
    (actual : ∀ H (pos : 0<H),D<H→∃ row : Nat→Nat, Nonempty (CrossActs pos M Q u row) ∧
      ∀ p,0<p→p≤b→row p=costRow p)
    (rotors : ∀ H (pos : 0<H),D<H→Nonempty (ClockRotors pos Q Ts N))
    (boundedCost : ∀ p,0<p→costRow p<p)
    (period : Fin d→Option Nat) (positive : ∀ i m,period i=some m→0<m)
    (pa : ∀ k,k<N→period (Ts k).a=some (k+2))
    (pb : ∀ k,k<N→period (Ts k).b=none)
    (isolated : ∀ k,k<N→agreesOn (Ts k).a (Ts k).b (presentation Q) (presentation (rotorTable period)))
    (dummy : agreesOn T.a T.b (presentation Q) identityPolynomial)
    (za : ∀ H (pos : 0<H),D<H→same (clock pos Q) (0,baseVec pos T.a) (stZero (d*H)))
    (zb : ∀ H (pos : 0<H),D<H→same (clock pos Q) (0,baseVec pos T.b) (stZero (d*H))) :
    Rel (b-1) false (u*w⁻¹) 1 ↔ ∀ p,0<p→p≤b→costRow p=0 := by
  obtain ⟨v,rel,cost⟩:=normalized_comparison_flexible T Ts hb depth hu hw M Q D bounded costRow eq actual rotors
    (fun v=>family_presentation_extension Ts N v period positive pa pb _ isolated)
    (fun v=>dummy_presentation T N v _ dummy)
    (fun H pos big v=>dummy_neutral T N v _ _ (za H pos big) (zb H pos big))
  exact low_class_iff_cost T Ts (by omega) v rel costRow boundedCost cost

#print axioms normalized_comparison_flexible
#print axioms isolated_comparison_flexible_iff
end SFTDimension.Signed.Countdown.RotationStage.Family
