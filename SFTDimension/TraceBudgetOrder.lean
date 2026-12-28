import SFTDimension.PaidTraceTransport
import SFTDimension.UniformWeightedScales
import SFTDimension.SeedScaledEnvelope

/-! Simultaneous physical and analytic tolerance allocation, independent
of rank, weights, exact endpoint word lengths, and the final cutoff. -/
namespace SFTDimension.TraceBudgetOrder
open Lean.Grind Semiring Std AnalyticMatrix AnalyticSpareBounds
open IntegralRounding (power_nonneg)
open WeightedSmallControl
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]

/-- Allocate the additive endpoint error and the multiplicative prefix
error separately. The coefficient is the actual radius of the word control. -/
theorem allocate (arch : Arch K) {T B C ε : K}
    (tp : 0<T) (bp : 0≤B) (cp : 0≤C) (ep : 0<ε) (k : Nat) :
    ∃ δ e : K, 0<δ ∧ 0<e ∧ e≤1 ∧ ∀ x : K, 0≤x → x≤e →
     x*B+(coefficient T δ k+coefficient T δ k+T*coefficient T δ k*coefficient T δ k)*
        (C+x*B*T)≤ε := by
  have half : 0<ε/2 := by grind
  obtain ⟨e0,e0p,eb⟩ := arch.small (ε/2) half B bp
  let e := if e0≤1 then e0 else 1
  have ep' : 0<e := by unfold e; split <;> grind
  have e1 : e≤1 := by unfold e; split <;> grind
  have ee : e≤e0 := by unfold e; split <;> grind
  have cpos : 0≤C+B*T := by have := OrderedRing.mul_nonneg bp (show 0≤T by grind);grind
  obtain ⟨g,gp,gc⟩ := arch.small (ε/2) half (C+B*T) cpos
  have pos : 0<T*g := OrderedRing.mul_pos tp gp
  obtain ⟨δ,dp,dc⟩ := smaller_radius arch pos (k+k)
  have gd : coefficient T δ (k+k)≤g := by
    unfold coefficient
    have q := OrderedRing.mul_le_mul_of_nonneg_left dc
      (Field.IsOrdered.inv_nonneg_iff.mpr (show 0≤T by grind))
    rw [←mul_assoc,Field.inv_mul_cancel (show T≠0 by grind),Semiring.one_mul] at q
    exact q
  refine ⟨δ,e,dp,ep',e1,?_⟩
  intro x xp xe
  have xb : x*B≤ε/2 := by
    have q := OrderedRing.mul_le_mul_of_nonneg_left (show x≤e0 by grind) bp
    grind
  have xb' : x*B≤B := by
    have q := OrderedRing.mul_le_mul_of_nonneg_right (show x≤1 by grind) bp
    rw [Semiring.one_mul] at q
    exact q
  have q := OrderedRing.mul_le_mul_of_nonneg_right xb' (show 0≤T by grind)
  have zpos : 0≤C+x*B*T := by
    have := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg xp bp) (show 0≤T by grind)
    grind
  rw [←coefficient_add tp]
  have z := OrderedRing.mul_le_mul_of_nonneg_right gd zpos
  have y := OrderedRing.mul_le_mul_of_nonneg_left (show C+x*B*T≤C+B*T by grind) (show 0≤g by grind)
  grind


open HubChart

/-- Select the physical depth and both tracking tolerances before
extracting any finite periodic inventory. The eventual physical bound
holds for every board with the supplied aggregate weight bound. -/
theorem choose (arch : Arch K) {r T B C A D J L S ε : K}
    (rp : 0<r) (r1 : r<1) (tp : 0<T)
    (bp : 0≤B) (cp : 0≤C) (ap : 0≤A) (dp : 0≤D)
    (jp : 0≤J) (lp : 0≤L) (sp : 0≤S) (ep : 0<ε) (N : Nat) :
    ∃ (h : Nat) (δp δv e : K),
      N≤h ∧ 0<h ∧ 0<δp ∧ 0<δv ∧ 0<e ∧ e≤1 ∧
      B*r^(h+h)≤coefficient T δp 1 ∧
      ∀ (x : K), 0≤x → x≤e → ∀ (d : Nat) (w : Fin d→Nat),
      weightSum r w≤S →
      let γv := coefficient T δv 25
      let Ev := A*x+(γv+γv+T*γv*γv)*(D+A*x*T)
      let γp := coefficient T δp 6
      let E := B*Ev*B+(γp+γp+T*γp*γp)*(C+B*Ev*B*T)
      advanceN L (weightSum r w) ((J+J)*r^h) (J*(E+E)*J) 4≤ε := by
  have half : 0<ε/2 := by grind
  have j2p : 0≤J*J:=OrderedRing.mul_nonneg jp jp
  obtain ⟨x0,x0p,x0b⟩ := arch.small (ε/2) half (2*(J*J)) (by grind)
  obtain ⟨δp,u,δpp,up,_,pbound⟩ := allocate arch tp (OrderedRing.mul_nonneg bp bp) cp x0p 6
  obtain ⟨δv,e,δvp,eP,e1,vbound⟩ := allocate arch tp ap dp up 25
  have Spos : 0≤L+ε*S := by
    have := OrderedRing.mul_nonneg (show 0≤ε by grind) sp
    grind
  obtain ⟨z,zp,zb⟩ := arch.small (ε/2) half (4*(L+ε*S)) (by grind)
  obtain ⟨h0,h0b,h0cap⟩ := choose_split arch (show 0≤r by grind) r1 (show 0≤J+J by grind) zp (max N 1)
  have gp : 0<coefficient T δp 1 := by
    rw [coefficient_one]
    exact OrderedRing.mul_pos (Field.IsOrdered.inv_pos_iff.mpr tp) δpp
  obtain ⟨h,hb,hcap⟩ := choose_split arch (show 0≤r by grind) r1 bp gp h0
  have hN : N≤h := by omega
  have hpos : 0<h := by omega
  have hp := StableTrackingNorm.power_antitone r (show 0≤r by grind) (show r≤1 by grind) (show h≤h+h by omega)
  have pp := OrderedRing.mul_le_mul_of_nonneg_left hp bp
  refine ⟨h,δp,δv,e,hN,hpos,δpp,δvp,eP,e1,IsPreorder.le_trans _ _ _ pp hcap,?_⟩
  intro x xp xe d w sw
  let γv := coefficient T δv 25
  let Ev := A*x+(γv+γv+T*γv*γv)*(D+A*x*T)
  let γp := coefficient T δp 6
  let E := B*Ev*B+(γp+γp+T*γp*γp)*(C+B*Ev*B*T)
  have gvp := coefficient_nonneg tp (show 0≤δv by grind) 25
  have gpp := coefficient_nonneg tp (show 0≤δp by grind) 6
  have Evp : 0≤Ev := by
    unfold Ev
    have h := OrderedRing.mul_nonneg ap xp
    have h' := OrderedRing.mul_nonneg h (show 0≤T by grind)
    have h'' := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (show 0≤T by grind) gvp) gvp
    have h''' := OrderedRing.mul_nonneg (show 0≤γv+γv+T*γv*γv by grind) (show 0≤D+A*x*T by grind)
    grind
  have Evb : Ev≤u := by unfold Ev; have := vbound x xp xe; grind
  have Ebase : 0≤B*Ev*B := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg bp Evp) bp
  have Epos : 0≤E := by
    unfold E
    have h := OrderedRing.mul_nonneg Ebase (show 0≤T by grind)
    have h' := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (show 0≤T by grind) gpp) gpp
    have h'' := OrderedRing.mul_nonneg (show 0≤γp+γp+T*γp*γp by grind) (show 0≤C+B*Ev*B*T by grind)
    grind
  have Ebound : E≤x0 := by unfold E; have := pbound Ev Evp Evb; grind
  have wp := weightSum_nonneg (show 0≤r by grind) w
  have dpos := OrderedRing.mul_nonneg (show 0≤J+J by grind) (power_nonneg (show 0≤r by grind) h)
  have zpos := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg jp (show 0≤E+E by grind)) jp
  apply advance_four_bound lp wp dpos zpos (show 0≤ε by grind)
  have first := OrderedRing.mul_le_mul_of_nonneg_right Ebound (show 0≤2*(J*J) by grind)
  have xbound : J*(E+E)*J≤ε/2 := by grind
  have p := StableTrackingNorm.power_antitone r (show 0≤r by grind) (show r≤1 by grind) hb
  have zcap := IsPreorder.le_trans _ _ _ (OrderedRing.mul_le_mul_of_nonneg_left p (show 0≤J+J by grind)) h0cap
  have ws := OrderedRing.mul_le_mul_of_nonneg_left sw (show 0≤ε by grind)
  have q := OrderedRing.mul_le_mul_of_nonneg_left (show L+ε*weightSum r w≤L+ε*S by grind) dpos
  have q' := OrderedRing.mul_le_mul_of_nonneg_right zcap Spos
  have q'' := OrderedRing.mul_le_mul_of_nonneg_left (IsPreorder.le_trans _ _ _ q q') (show (0:K)≤4 by grind)
  grind

#print axioms allocate
#print axioms choose
end SFTDimension.TraceBudgetOrder
