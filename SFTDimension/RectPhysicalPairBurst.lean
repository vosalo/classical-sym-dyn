import SFTDimension.RectPhysicalPairError

/-! Four-factor bursts are measured relative to a fixed model, but the
entrance may already carry a uniformly small supported perturbation.
This reset permits arbitrarily many bursts. -/
namespace SFTDimension.HubChart
open Lean.Grind Semiring Std SeriesInverse SeriesDeterminant AnalyticMatrix AnalyticSpare
open IntegralRounding (magnitude power_nonneg)
open AnalyticSpareBounds Rectangle Rectangle.Positive
attribute [local instance] Semiring.natCast Ring.intCast
variable {d h N : Nat}
local infixl:70 " ⊙ " => SeriesDeterminant.compose
local infixl:65 " +ₘ " => AnalyticMatrix.add
local infixl:65 " -ₘ " => AnalyticMatrix.sub

/-- The extra entrance error is charged once per burst, not once per
preceding move. The reference may be the target supplier table. -/
theorem local_burst_close (J : Layout d) {R : Counts d}
    {F A E T : M Int d} {P : Fin d→Prop} {δ q e t b : Rat} {m : Nat}
    {w : List (PhysicalFactor d)} (dp : 0≤δ) (qp : 0≤q)
    (ep : 0≤e) (tp : 0≤t) (len : w.length≤m)
    (good : ∀ f∈w, f.Good F P h (supplyWeight J) δ q)
    (eq : A -ₘ F=E +ₘ T) (sup : BoardSupported P E)
    (early : SeriesDeterminant.Delayed h E) (es : NormBound (supplyWeight J) e (castMatrix (K:=Rat) E))
    (late : SeriesDeterminant.Delayed N T) (ts : NormBound (supplyWeight J) t (castMatrix (K:=Rat) T))
    (refLate : SeriesDeterminant.Delayed N ((I -ₘ adjacency (J.table R)) -ₘ F))
    (refMass : NormBound (supplyWeight J) b (castMatrix (K:=Rat) ((I -ₘ adjacency (J.table R)) -ₘ F)))
    (low : ∀ i : Edge d, P i.src → P i.dst → J.bound 1 i<h)
    (high : ∀ i : Edge d, J.bound 1 i<N)
    (budget : rad δ m*(q+e)+((1+δ)^m*t+t)+(e+t+b)≤1) :
    ∀ Z∈factorSources w A ++ [factorEnd w A], J.Close R (read_presentation Z) := by
  let r := supplyWeight J
  have rp : 0≤r := Rat.le_of_lt (supplyWeight_pos J)
  let G := F +ₘ E
  have AG : A -ₘ G=T := by
    funext i j n
    have g := congrFun (congrFun (congrFun eq i) j) n
    simp [G,sub,add,neg] at g ⊢; omega
  have gg : ∀ f∈w, f.Good G P h r δ (q+e) := by
    intro f mf
    have g := good f mf
    refine ⟨g.rect,g.poly,g.delay,g.supportY,?_,g.sizeY,?_⟩
    · unfold G; rw [f.inc_add]; exact board_add _ g.supportInc (f.inc_supported g.supportY sup)
    · unfold G; rw [f.inc_add,cast_add]
      have z := norm_add rp g.sizeInc (f.inc_norm rp ep dp g.sizeY es)
      exact norm_mono z (by grind)
  intro Z mem
  obtain ⟨D,U,du,ds,dh,uh,bd⟩ := local_word_bound rp dp (by grind : 0≤q+e) tp len gg
    (by rw [AG]; exact late) (by rw [AG]; exact ts) Z mem
  let Ref := (I -ₘ adjacency (J.table R))
  have ar : A -ₘ Ref = E +ₘ (T -ₘ (Ref -ₘ F)) := by
    funext i j n
    have g := congrFun (congrFun (congrFun eq i) j) n
    simp [sub,add,neg] at g ⊢; omega
  have de : Z -ₘ Ref = (D +ₘ E) +ₘ (U +ₘ (T -ₘ (Ref -ₘ F))) := by
    funext i j n
    have g := congrFun (congrFun (congrFun du i) j) n
    have h := congrFun (congrFun (congrFun ar i) j) n
    simp [sub,add,neg] at g h ⊢; omega
  have az : Z -ₘ Ref=(Z -ₘ A)+ₘ (A -ₘ Ref) := by
    funext i j n; simp [sub,add,neg]; omega
  apply close_of_model_tail J P h N de (board_add _ ds sup) (delay_add dh early)
    (delay_add uh (delay_add late (delay_negM refLate))) low high
  have arm : NormBound r (e+t+b) (castMatrix (K:=Rat) (A -ₘ Ref)) := by
    rw [ar,cast_add,cast_sub]
    exact norm_mono (norm_add rp es (norm_sub rp ts refMass)) (by grind)
  rw [az,cast_add]
  exact norm_mono (norm_add rp bd arm) budget

end SFTDimension.HubChart
