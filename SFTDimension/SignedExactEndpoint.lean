import SFTDimension.SignedWordClock
import SFTDimension.AnalyticStreamBridge
import SFTDimension.WeightedNormalEndpoint
import SFTDimension.CappedCommonModel

/-! Exact analytic weighted comparison implies an actual signed clock
walk, with known normalized-base action and vanishing finite SG cost.
The coefficients are integral and compared exactly, not numerically. -/
namespace SFTDimension.Signed.Countdown
open LayerSymbol.Poly DelaySort
variable {d H : Nat}

theorem exact_endpoint (pos : 0<H) {b : Nat} (hb : 0<b)
    {u v : W (Fin d)} (lu : Delayed b u) (lv : Delayed b v)
    (M N : Table d) (D : Nat) (boundM : TableBound M D)
    (size : D+2*(wordDegree u+wordDegree v)+1≤H)
    (eq : leftApply u (presentation M)=rightApply v (presentation N)) :
    Nonempty (Realizes pos M N b (wordExpr u)) := by
  obtain ⟨p⟩:=left_word_realizes pos hb lu M D boundM (by omega)
  obtain ⟨q⟩:=right_word_realizes pos hb lv.inv (leftTable u M) (D+wordDegree u)
    (leftTable_bound boundM u) (by rw [wordDegree_inv]; omega)
  have he : rightTable v⁻¹ (leftTable u M)=N := by
    unfold rightTable
    rw [left_pres hb lu,eq,rightApply_inv,unpresent_presentation]
  rw [he] at q
  exact ⟨by simpa only [Expr.subst_ident,Nat.min_self] using p.then q⟩

open Lean.Grind Semiring Std AnalyticMatrix AnalyticRoots
open SeriesInverse SeriesDeterminant WeightedNormalEndpoint
open OrderedWordEndpoint
open IntegralRounding (sum)
attribute [local instance] Semiring.natCast Ring.intCast
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {r : {x : K // 0≤x}}
set_option linter.unusedSectionVars false

def castPoly (F : PolynomialMatrix d) : SeriesDeterminant.Mat K d :=
  fun i j n=>(F i j n:K)

def transposeK (F : SeriesDeterminant.Mat K d) : SeriesDeterminant.Mat K d :=
  fun i j n=>F j i n

@[simp] theorem transposeK_twice (F : SeriesDeterminant.Mat K d) :
    transposeK (transposeK F)=F := rfl

theorem transposeK_comp (F G : SeriesDeterminant.Mat K d) :
    transposeK (compose F G)=compose (transposeK G) (transposeK F) := by
  funext i j n
  unfold transposeK compose
  apply congrArg (sum d)
  funext k
  rw [SeriesInverse.comm]

theorem transposeK_identity : transposeK (I : SeriesDeterminant.Mat K d)=I := by
  funext i j n
  simp [transposeK,I,SeriesDeterminant.identity,eq_comm]

theorem transposeK_shear (i j : Fin d) (x : Nat→K) :
    transposeK (shear i j x)=shear j i x := by
  funext u v n
  simp [transposeK,shear,add,sparse,I,SeriesDeterminant.identity,eq_comm,and_comm]

theorem transposeWord_read (w : W (Fin d)) :
    (readW r (transposeWord w)).f=transposeK (readW r w).f := by
  induction w with
  | one=>exact transposeK_identity.symm
  | e i j p s=>
    change (readW r (.e j i p s)).f=transposeK (readW r (.e i j p s)).f
    by_cases q:i=j
    · subst j
      simp only [readW]
      exact transposeK_identity.symm
    · simp only [readW,dif_neg q,dif_neg (Ne.symm q)]
      exact (transposeK_shear i j (atom p s)).symm
  | mul u v hu hv=>
    change compose (readW r (transposeWord v)).f (readW r (transposeWord u)).f=
      transposeK (compose (readW r u).f (readW r v).f)
    rw [hu,hv,transposeK_comp]

theorem leftApply_cast (w : W (Fin d)) (F : PolynomialMatrix d) :
    castPoly (K:=K) (leftApply w F)=compose (readW r w).f (castPoly F) :=
  (readW_action (r:=r) w (fun j i n=>F i j n)).symm

theorem rightApply_cast (w : W (Fin d)) (F : PolynomialMatrix d) :
    castPoly (K:=K) (rightApply w F)=compose (castPoly F) (readW r w).f := by
  change transposeK (castPoly (leftApply (transposeWord w) (transpose F)))=_
  rw [leftApply_cast (r:=r),transposeK_comp,transposeWord_read,transposeK_twice]
  rfl

theorem castPoly_inj : Function.Injective (castPoly (K:=K) (d:=d)) := by
  intro F G eq
  funext i j n
  apply AnalyticStreamBridge.cast_int_inj (K:=K)
  exact congrFun (congrFun (congrFun eq i) j) n

theorem generated_word {a : Nat} {weights : Fin d→Nat}
    {U : AnalyticMatrix.Unit K d r} (gen : Generated a weights U) :
    ∃ u : W (Fin d),Delayed a u ∧ readW r u=U := by
  induction gen with
  | one=>exact ⟨1,.one,rfl⟩
  | atom h=>
    obtain ⟨i,j,ne,k,late,s,rfl⟩:=h
    exact ⟨.e i j k s,.e i j k s (by omega),by rw [readW,dif_neg ne]⟩
  | mul _ _ hu hv=>
    obtain ⟨u,lu,eu⟩:=hu
    obtain ⟨v,lv,ev⟩:=hv
    exact ⟨u*v,.mul lu lv,by rw [show readW r (u*v)=readW r u*readW r v from rfl,eu,ev]⟩

theorem generated_endpoint {b : Nat} (hb : 0<b) {weights : Fin d→Nat}
    {U V : AnalyticMatrix.Unit K d r} (gu : Generated b weights U) (gv : Generated b weights V)
    (M N : Table d) (D : Nat) (boundM : TableBound M D)
    (eq : compose U.f (castPoly (presentation M))=
      compose (castPoly (presentation N)) V.f) :
    ∃ u v : W (Fin d), Delayed b u ∧ Delayed b v ∧ readW r u=U ∧ readW r v=V ∧
      ∀ H (pos : 0<H),D+2*(wordDegree u+wordDegree v)+1≤H→
        Nonempty (Realizes pos M N b (wordExpr u)) := by
  obtain ⟨u,lu,eu⟩:=generated_word gu
  obtain ⟨v,lv,ev⟩:=generated_word gv
  refine ⟨u,v,lu,lv,eu,ev,fun H pos size=>exact_endpoint pos hb lu lv M N D boundM size ?_⟩
  apply castPoly_inj (K:=K)
  rw [leftApply_cast (r:=r),rightApply_cast (r:=r),eu,ev,eq]

#print axioms exact_endpoint
#print axioms generated_endpoint
end SFTDimension.Signed.Countdown
