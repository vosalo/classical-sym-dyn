import SFTDimension.CappedCommonModel

/-! Choose the low-word plan at an analytic larger radius, implement
it physically at the supply radius, and retain the larger-radius
word bound for individual seed-discounted residuals. -/
namespace SFTDimension.HubChart
open Lean.Grind Semiring Std SeriesInverse SeriesDeterminant AnalyticMatrix AnalyticSpare
open IntegralRounding (sum sum_zero sum_pick magnitude power_nonneg)
open AnalyticSpareBounds Rectangle Rectangle.Positive
open SeriesBlockComparison (Rect block hubCol hubRow leftFactor hubWord principalDelete)
open CoreComparisonBounds CoreComparisonResidual
open ProtectedHub
attribute [local instance] Semiring.natCast Ring.intCast

local infixl:70 " ⊙ " => SeriesDeterminant.compose
local infixl:65 " -ₘ " => AnalyticMatrix.sub

/-- The extra h of delay pays the h-power change of radius. The same
physical budget u is therefore valid at the smaller supply radius. -/
theorem cheap_shrink_radius {h : Nat} {s q u : Rat} {x : Nat→Rat}
    (qp : 0≤q) (q1 : q≤1) (sp : 0≤s) (c : Cheap (h+h) s (s^h*u) x) :
    Cheap (h+h) (q*s) ((q*s)^h*u) x := by
  refine ⟨c.1,c.2.1,?_⟩
  intro n
  have t : mass (q*s) x n≤q^h*mass s x n := by
    change sum n (fun k=>weight (q*s) x k.val)≤q^h*sum n (fun k=>weight s x k.val)
    rw [←sum_scalar_mul]
    apply sum_mono
    intro k
    unfold weight
    by_cases small : k.val<h
    · rw [c.1 _ (by omega),show magnitude (0:Rat)=0 by simp [magnitude,IsPreorder.le_refl]]
      grind
    · rw [CommSemiring.mul_pow]
      have b := StableTrackingNorm.power_antitone q qp q1 (Nat.le_of_not_gt small)
      have e := OrderedRing.mul_le_mul_of_nonneg_right b
        (OrderedRing.mul_nonneg (mag_nonneg (x k.val)) (power_nonneg sp k.val))
      grind
  have e := OrderedRing.mul_le_mul_of_nonneg_left (c.2.2 n) (power_nonneg qp h)
  rw [CommSemiring.mul_pow]
  exact IsPreorder.le_trans _ _ _ t (by grind)

namespace LowPlan
variable {F : Supply.Family} {S D c H₀ h₀ : Nat} {s η Mass m B : Rat}
  (plan : LowPlan F S D c H₀ h₀ s η Mass m B)
variable {b N : Nat} {L : CopyLayout ((c+1)+(b+1))} {T : Twins L}
    {V : M Int ((c+1)+(b+1))} (HUB : ProtectedHub L T V)

/-- Run a supplied low-plan built at r+=η*s using strictly cheaper
physical labels at actual supplyWeight=q*r+. Keep the original rational
word and exact cast equalities, rather than silently losing its
larger-radius norm. All physical hypotheses are exactly the preexisting
core route hypotheses at the supply radius. -/
theorem realize_small_radius (J : Layout ((c+1)+(b+1))) {R : Counts ((c+1)+(b+1))}
    (F₀ Q : M Int ((c+1)+(b+1))) (P : Fin ((c+1)+(b+1))→Prop) (q : Rat)
    (qp : 0≤q) (q1 : q≤1) (sp : 0≤η*s)
    (data : LowModels (c+1) b plan.H N s (η*s) Mass m
      (castMatrix (K:=Rat) (I -ₘ L.coarse V)) (castMatrix (K:=Rat) Q))
    (profile : HUB.CoreProfile F₀ (OrdinaryPrefix (c+1) (b+1)) P (q*(η*s)) B)
    (hubEq : Fin.natAdd (c+1) data.hub=HUB.hub)
    (proj : J.proj=L.project) (bridge : J.bridge=HUB.bridge)
    (reserve : J.Reserves R) (assign : ∀ i j n, L.old j=false → R ⟨i,j,n⟩=0)
    (original : V=adjacency R) (poly : Polynomial V)
    (B1 : 1≤B) (family : J.F=F) (w : supplyWeight J=q*(η*s))
    (seed : ∀ i, P i → J.seed i≤S) (duration : ∀ i, P i → J.duration i≤D)
    (modelEq : Prefix N (I -ₘ L.coarse V) F₀)
    (tail : NormBound (q*(η*s)) plan.t (castMatrix (K:=Rat) (HUB.physical -ₘ HUB.frame F₀)))
    (high : ∀ i : Edge ((c+1)+(b+1)), J.bound 1 i<N) :
    ∃ (lI : List (Factor Int (c+1))) (vI : Fin (c+1) → Nat → Int)
      (walk : List (M Int ((c+1)+(b+1)))),
      let X := product (lI.map (leftFactor (b+1))) ⊙ (I -ₘ L.coarse V) ⊙
        product (hubWord data.hub (fun i n=>-vI i n) (c+1))
      Prefix N X Q ∧ MatrixRoute HUB.bridge.src plan.h (I -ₘ adjacency (J.table R)) (HUB.frame X) walk ∧
      (∀ Z∈walk, J.Close R (read_presentation Z)) ∧
      lI.length≤(c+1)*(c+1)+4*(c+1) ∧
      (∀ f∈lI, Cheap (plan.h+plan.h) (η*s) ((η*s)^plan.h*plan.u) (castLabel (K:=Rat) f.label)) ∧
      (∀ i, Cheap (plan.h+plan.h) (η*s) ((η*s)^plan.h*plan.u) (castLabel (K:=Rat) (vI i))) := by
  obtain ⟨l,v,len,gl,gv,eq⟩ := plan.words b N _ _ data
  have ord (i : Fin (c+1)) : OrdinaryPrefix (c+1) (b+1) (Fin.castAdd (b+1) i) := ⟨i,rfl⟩
  have low := plan.localThreshold J P family seed duration
  have delay := HUB.core_tail_delay modelEq
  have splitMass : (q*(η*s))^plan.h≤plan.u := by
    rw [CommSemiring.mul_pow]
    have e := StableTrackingNorm.power_antitone q qp q1 (Nat.zero_le plan.h)
    rw [pow_zero] at e
    have g := OrderedRing.mul_le_mul_of_nonneg_right e (power_nonneg sp plan.h)
    rw [one_mul] at g
    exact IsPreorder.le_trans _ _ _ g plan.splitMass
  have gl' (f : Factor Rat (c+1)) (mf : f∈l) : Cheap (plan.h+plan.h) (q*(η*s)) ((q*(η*s))^plan.h*plan.u) f.label ∧ (∀ k,N≤k→f.label k=0) := ⟨cheap_shrink_radius qp q1 sp (gl f mf).1,(gl f mf).2⟩
  have gv' (i : Fin (c+1)) : Cheap (plan.h+plan.h) (q*(η*s)) ((q*(η*s))^plan.h*plan.u) (v i) ∧ (∀ k,N≤k→v i k=0) := ⟨cheap_shrink_radius qp q1 sp (gv i).1,(gv i).2⟩
  rw [←w] at profile tail splitMass gl' gv'
  obtain ⟨lI,vI,walk,eL,eV,pre,route,close⟩ := HUB.core_low_comparison J profile data.hub hubEq ord proj bridge reserve assign original poly
    B1 (Rat.le_of_lt plan.up) splitMass l v (Rat.le_of_lt plan.tp)
    (show l.length+(c+1)≤(c+1)*(c+1)+5*(c+1) by omega) gl' gv' eq delay tail low high plan.budget
  refine ⟨lI,vI,walk,pre,route,close,?_,?_,?_⟩
  · rw [←eL,List.length_map] at len; exact len
  · intro f mf
    have k : castFactor f∈l := by rw [←eL]; exact List.mem_map_of_mem mf
    exact (gl _ k).1
  · intro i; rw [eV i]; exact (gv i).1

#print axioms cheap_shrink_radius
#print axioms realize_small_radius
end LowPlan
end SFTDimension.HubChart

namespace SFTDimension.HubChart
open Lean.Grind Semiring Std SeriesInverse SeriesDeterminant AnalyticMatrix AnalyticSpare
open IntegralRounding (sum sum_zero sum_pick magnitude power_nonneg)
open AnalyticSpareBounds Rectangle Rectangle.Positive
open SeriesBlockComparison (Rect block hubCol hubRow leftFactor hubWord principalDelete rneg rz hubWord_full)
open CoreComparisonBounds CoreComparisonResidual
open ProtectedHub
attribute [local instance] Semiring.natCast Ring.intCast
local infixl:70 " ⊙ " => SeriesDeterminant.compose
local infixl:65 " -ₘ " => AnalyticMatrix.sub

variable {a b p : Nat}
/-- The actual integral endpoint has the same larger-radius residual
bound as the rational word. In particular a common bound is available
*before* the cutoff N because neither the word length nor its larger
radius label bound depends on N or on spectator rank. -/
theorem integral_low_residual (F Q : M Int (a+b)) (hub : Fin b)
    (l : List (Factor Int a)) (v : Fin a→Nat→Int)
    {r ε H₁ H₂ : Rat} (rp : 0≤r) (ep : 0≤ε) (Hp : 0≤H₁)
    (h₁ : NormBound r H₁ (castMatrix (K:=Rat) F)) (h₂ : NormBound r H₂ (castMatrix (K:=Rat) Q))
    (hl : ∀ f∈l,∀ n,mass r (castLabel (K:=Rat) f.label) n≤ε)
    (hv : ∀ i n,mass r (castLabel (K:=Rat) (v i)) n≤ε) (len : l.length≤p) :
    NormBound r (((1+ε)^p*H₁)*(1+ε)+H₂)
      (castMatrix (K:=Rat) ((product (l.map (leftFactor b)) ⊙ F ⊙
        product (hubWord hub (fun i n=>-v i n) a)) -ₘ Q)) := by
  rw [cast_sub,cast_comp,cast_comp,cast_product,cast_lift_word,cast_product,cast_hub_word]
  have negLabel : (fun i=>castLabel (K:=Rat) (fun n=>-v i n))=(fun i n=>-castLabel (K:=Rat) (v i) n) := by
    funext i n; exact Ring.intCast_neg ..
  rw [negLabel,hubWord_full]
  have eq : hubCol hub (fun i n=>-castLabel (K:=Rat) (v i) n)=rneg (hubCol hub (fun i=>castLabel (K:=Rat) (v i))) := by
    funext i j n; unfold hubCol rneg; by_cases q:j=hub <;> simp [q] <;> grind
  rw [eq]
  have words : ∀ f∈l.map castFactor,∀ n,mass r f.label n≤ε := by
    intro f mf; obtain ⟨g,mg,rfl⟩ := List.mem_map.mp mf; exact hl g mg
  have le := ordinary_word_norm (b:=b) rp ep (l.map castFactor) words (by rwa [List.length_map])
  have re := inverse_shear_norm hub (fun i=>castLabel (K:=Rat) (v i)) ep hv
  exact norm_sub rp (norm_mul rp (by grind : 0≤1+ε) (norm_mul rp Hp le h₁) re) h₂

#print axioms integral_low_residual
end SFTDimension.HubChart
