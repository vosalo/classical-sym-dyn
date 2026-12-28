import SFTDimension.PerronAppend
import SFTDimension.OrderedWordEndpoint

/-! Lift endpoint words and their exact quotient certificates to an
identity-extended rank. We preserve the derivation of Rel, not merely
a finite coefficient congruence. -/
namespace SFTDimension.PerronAppendWord
open Lean.Grind Semiring Std AnalyticMatrix AnalyticStableTrack AnalyticRoots SeriesDeterminant
open LayerSymbol LayerSymbol.Poly OrderedWordEndpoint LoopShortening
variable {d n : Nat} {b : Bool}

def appendW : W (Fin d) → W (Fin (d+1))
  | .one => 1
  | .e i j p s => .e i.castSucc j.castSucc p s
  | .mul x y => .mul (appendW x) (appendW y)

def crop (v : V (Fin (d+1))) : V (Fin d) := fun i=>v i.castSucc

theorem appendW_crop (w : W (Fin d)) (v : V (Fin (d+1))) :
    crop ((appendW w).act v)=w.act (crop v) := by
  induction w generalizing v with
  | one => rfl
  | e i j p s =>
    funext a k
    unfold crop appendW W.act
    simp only [ne_eq,Fin.castSucc_inj]
  | mul x y hx hy =>
    change crop ((appendW x).act ((appendW y).act v))=x.act (y.act (crop v))
    rw [hx,hy]

theorem appendW_last (w : W (Fin d)) (v : V (Fin (d+1))) :
    ((appendW w).act v) (Fin.last d)=v (Fin.last d) := by
  induction w generalizing v with
  | one => rfl
  | e i j p s =>
    funext k
    unfold appendW W.act
    simp [Ne.symm (cast_ne_last i)]
  | mul x y hx hy =>
    change (appendW x).act ((appendW y).act v) (Fin.last d)=v (Fin.last d)
    rw [hx,hy]

theorem appendW_act {x y : W (Fin d)} (h : ∀ v, x.act v=y.act v) :
    ∀ v, (appendW x).act v=(appendW y).act v := by
  intro v
  funext i k
  cases i using Fin.lastCases
  · rw [appendW_last,appendW_last]
  · rename_i i
    exact congrFun (congrFun (show crop ((appendW x).act v)=crop ((appendW y).act v) by
      rw [appendW_crop,appendW_crop,h]) i) k

theorem appendW_rel {x y : W (Fin d)} (rel : Rel n b x y) :
    Rel n b (appendW x) (appendW y) := by
  induction rel with
  | exactEq h => exact .exactEq (appendW_act h)
  | high i j p hp => exact .high i.castSucc j.castSucc p hp
  | swap i j k l p be hp => exact .swap i.castSucc j.castSucc k.castSucc l.castSucc p be hp
  | sym _ ih => exact .sym ih
  | join _ _ hx hy => exact .join hx hy
  | mul _ _ hx hy => exact .mul hx hy

variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] {r : {x : K // 0≤x}}

theorem appendW_read (w : W (Fin d)) : readW r (appendW w)=appendUnit (readW r w) := by
  induction w with
  | one => exact appendUnit_one.symm
  | e i j p s =>
    by_cases h : i=j
    · subst j
      rw [appendW,readW,dif_pos rfl,readW,dif_pos rfl,appendUnit_one]
    · rw [appendW,readW,dif_neg (fun e=>h (Fin.castSucc_inj.mp e)),readW,dif_neg h]
      apply AnalyticMatrix.Unit.ext
      change shear i.castSucc j.castSucc (atom p s)=appendSlot (shear i j (atom p s))
      exact (appendSlot_shear i j (atom p s)).symm
  | mul x y hx hy =>
    change readW r (appendW x)*readW r (appendW y)=appendUnit (readW r x*readW r y)
    rw [hx,hy,appendUnit_mul]

theorem appendW_endpoint {u : Unit K d r} (w : W (Fin d)) (h : readW r w=u⁻¹) :
    readW r (appendW w)=(appendUnit u)⁻¹ := by
  rw [appendW_read,h,appendUnit_inv]

theorem appendW_certificate {w : W (Fin d)} (h : Rel n b w 1) : Rel n b (appendW w) 1 :=
  appendW_rel h

#print axioms appendW_rel
#print axioms appendW_endpoint
end SFTDimension.PerronAppendWord
