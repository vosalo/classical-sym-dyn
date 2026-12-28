import SFTDimension.AsymmetricHubNorm
import SFTDimension.AnalyticSpareBounds

/-! Each extracted mark contributes one named zero-internal-length
return wrapper. Its entrance tag is uniform, and its exit tag is delayed
by precisely D(v), not by the full extraction cutoff. Hence the sum of
the mark weights s^D(v), not merely each individual weight, is bounded
from the actual common first-return mass. The variable entrance depth
also admits an explicit affine bound in D(v). -/
namespace SFTDimension.CoreExtract
open Rectangle CoreSchedule Lean.Grind Semiring Std AnalyticMatrix
open ReturnPathMass hiding Path
open IntegralRounding (sum power_nonneg)
variable {c h n E t : Nat} {X : State c} {o : Fin c} {D : Fin X.rank→Nat}
variable (g : Mark X o D h n E t)

def Mark.wrapVertex (v : Fin X.rank) : List (Letter X.table) :=
  if hv : v≠X.hub o then [g.reserved.start ⟨v,hv⟩,g.reserved.stop ⟨v,hv⟩] else []

theorem Mark.wrapVertex_inj : Function.Injective g.wrapVertex := by
  intro v w eq
  unfold Mark.wrapVertex at eq
  by_cases hv : v≠X.hub o
  · by_cases hw : w≠X.hub o
    · rw [dif_pos hv,dif_pos hw] at eq
      have e := (List.cons.inj eq).1
      have d := congrArg (fun x : Letter X.table=>x.edge.dst) e
      simpa only [(g.reserved.start_at ⟨v,hv⟩).2,(g.reserved.start_at ⟨w,hw⟩).2] using d
    · rw [dif_pos hv,dif_neg hw] at eq
      simp at eq
  · by_cases hw : w≠X.hub o
    · rw [dif_neg hv,dif_pos hw] at eq
      simp at eq
    · exact (Classical.not_not.mp hv).trans (Classical.not_not.mp hw).symm

theorem Mark.wrapVertex_first (v : Fin X.rank) (ne : v≠X.hub o) :
    First (X.hub o) (g.wrapVertex v) := by
  let p : ReturnPathMass.Path X.table (X.hub o) :=
    ⟨⟨v,ne⟩,⟨v,ne⟩,[],rfl,by simp⟩
  have eq : g.wrapVertex v=wrap g.reserved p := by
    unfold Mark.wrapVertex; rw [dif_pos ne]; rfl
  rw [eq]; exact wrap_first g.reserved p

theorem Mark.wrapVertex_length (v : Fin X.rank) (ne : v≠X.hub o) :
    length (g.wrapVertex v)=2*(E+1)+D v := by
  unfold Mark.wrapVertex; rw [dif_pos ne]
  change E+1+(E+D v+1+0)=_
  omega

variable {K : Type} [CommRing K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
set_option linter.unusedSectionVars false

include g in
/-- Summable actual nonhub weights, uniformly under growing extraction
rank. All distinct vertices consume different named first returns,
even if several vertices have identical principal duration. -/
theorem Mark.inventory_mass (s M : K) (ret : FullFirstMassBound X.table (X.hub o) s M)
    (V : List (Fin X.rank)) (nd : V.Nodup) (nohub : ∀ v∈V,v≠X.hub o) :
    s^(2*(E+1))*(V.map fun v=>s^(D v)).sum≤M := by
  let R := V.map g.wrapVertex
  have ndR : R.Nodup := List.pairwise_map.mpr (nd.imp (fun ne eq=>ne (g.wrapVertex_inj eq)))
  have fst : ∀ w∈R,FirstOrLoop (X.hub o) w := by
    intro w hw; obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
    exact Or.inl (g.wrapVertex_first v (nohub v hv))
  have b := ret R ndR fst
  change ((V.map g.wrapVertex).map fun w=>s^length w).sum≤M at b
  rw [List.map_map] at b
  have fold : ∀ W : List (Fin X.rank), (∀ v∈W,v≠X.hub o) →
      (W.map ((fun w=>s^length w)∘g.wrapVertex)).sum=
        s^(2*(E+1))*(W.map fun v=>s^(D v)).sum := by
    intro W safe
    induction W with
    | nil => simp [Semiring.mul_zero]
    | cons v W ih =>
      have e := g.wrapVertex_length v (safe v (by simp))
      rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons]
      change s^length (g.wrapVertex v)+(W.map ((fun w=>s^length w)∘g.wrapVertex)).sum =
        s^(2*(E+1))*(s^(D v)+(W.map fun v=>s^(D v)).sum)
      rw [e,pow_add,ih (fun w hw=>safe w (by simp [hw]))]
      grind
  rwa [fold V nohub] at b

#print axioms Mark.inventory_mass
end SFTDimension.CoreExtract

namespace SFTDimension.MarkedBorder
open Lean.Grind Semiring Std AnalyticMatrix
open IntegralRounding (power_nonneg)
variable {K : Type} [CommRing K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
set_option linter.unusedSectionVars false

private theorem positive_power (x : K) (xp : 0<x) (n : Nat) : 0<x^n := by
  induction n with
  | zero => rw [pow_zero]; exact OrderedRing.zero_lt_one
  | succ n ih => rw [pow_succ]; exact OrderedRing.mul_pos ih xp

private theorem repeat_power (x : K) (a b : Nat) : x^(a*b)=(x^a)^b := by
  induction b with
  | zero => simp [pow_zero]
  | succ b ih =>
    rw [Nat.mul_succ,pow_add,ih,pow_succ]

private theorem power_mono {x y : K} (xp : 0≤x) (xy : x≤y) (n : Nat) : x^n≤y^n := by
  have yp := IsPreorder.le_trans _ _ _ xp xy
  induction n with
  | zero => rw [pow_zero,pow_zero]; exact IsPreorder.le_refl _
  | succ n ih =>
    rw [pow_succ,pow_succ]
    exact IsPreorder.le_trans _ _ _
      (OrderedRing.mul_le_mul_of_nonneg_right ih xp)
      (OrderedRing.mul_le_mul_of_nonneg_left xy (power_nonneg yp n))

/-- If the retained exit length is affine in D, choose an affine
entrance cutoff uniformly for every possible D. There is no need to
know the largest extracted duration or the number of marks. -/
theorem affine_entrance_depth (arch : Arch K)
    (s u M e : K) (sp : 0<s) (up : 0≤u) (u1 : u<1) (mp : 0≤M) (ep : 0<e)
    (B₀ B₁ Imin slopeMin : Nat) :
    ∃ I₀ m : Nat, Imin≤I₀ ∧ slopeMin≤m ∧
      ∀ D : Nat,u^(I₀+m*D+1)*M≤s^(B₀+B₁*D)*e := by
  obtain ⟨I,imin,base⟩ := AnalyticSpareBounds.choose_split arch up u1 mp
    (OrderedRing.mul_pos (positive_power s sp B₀) ep) Imin
  obtain ⟨m,mmin,step⟩ := AnalyticSpareBounds.choose_split arch (B:=1) up u1
    OrderedRing.zero_le_one (positive_power s sp B₁) slopeMin
  rw [one_mul] at step
  refine ⟨I,m,imin,mmin,?_⟩
  intro D
  have first := AnalyticSpareBounds.pow_antitone up (show u≤1 by grind) (show I≤I+1 by omega)
  have f := OrderedRing.mul_le_mul_of_nonneg_left first mp
  have stepD := power_mono (power_nonneg up m) step D
  have p := OrderedRing.mul_le_mul_of_nonneg_right (IsPreorder.le_trans _ _ _ f base)
    (power_nonneg (power_nonneg up m) D)
  have q := OrderedRing.mul_le_mul_of_nonneg_left stepD
    (OrderedRing.mul_nonneg (power_nonneg (show 0≤s by grind) B₀) (show 0≤e by grind))
  have eq : I+m*D+1=(I+1)+m*D := by omega
  rw [eq,pow_add u (I+1) (m*D),repeat_power u m D,pow_add s B₀ (B₁*D),repeat_power s B₁ D]
  grind

/-- Select the old-core delay first; after that, choose the marked-tail
precision as large as needed. This is the order that avoids the
s^{-h} connector penalty feeding back into its own cutoff. -/
theorem choose_two_tails (arch : Arch K)
    (s u M a b : K) (sp : 0<s) (up : 0≤u) (u1 : u<1) (mp : 0≤M)
    (ap : 0<a) (bp : 0<b) (E Hmin Nmin : Nat) :
    ∃ h n : Nat,Hmin≤h ∧ h≤n ∧ Nmin≤n ∧
      u^(h+1)*M≤s^(2*(E+1))*a ∧ u^(n+1)*M≤s^(2*(E+1)+h)*b := by
  obtain ⟨h,hmin,hbud⟩ := AnalyticSpareBounds.choose_split arch up u1 mp
    (OrderedRing.mul_pos (positive_power s sp (2*(E+1))) ap) Hmin
  obtain ⟨n,nmin,nbud⟩ := AnalyticSpareBounds.choose_split arch up u1 mp
    (OrderedRing.mul_pos (positive_power s sp (2*(E+1)+h)) bp) (max h Nmin)
  have h' := OrderedRing.mul_le_mul_of_nonneg_left
    (AnalyticSpareBounds.pow_antitone up (show u≤1 by grind) (show h≤h+1 by omega)) mp
  have n' := OrderedRing.mul_le_mul_of_nonneg_left
    (AnalyticSpareBounds.pow_antitone up (show u≤1 by grind) (show n≤n+1 by omega)) mp
  exact ⟨h,n,hmin,Nat.le_trans (Nat.le_max_left _ _) nmin,
    Nat.le_trans (Nat.le_max_right _ _) nmin,by grind,by grind⟩

#print axioms affine_entrance_depth
#print axioms choose_two_tails
end SFTDimension.MarkedBorder

namespace SFTDimension.CoreExtract
open Rectangle CoreSchedule
variable {c h n E t : Nat} {X : State c} {o : Fin c} {D : Fin X.rank→Nat}

theorem Mark.duration_le (g : Mark X o D h n E t) (v : Fin X.rank) : D v≤h := by
  by_cases q : v.val<c
  · rw [g.ordinary v q]; omega
  · exact (g.marked v (by omega)).2

/-- An affine-depth policy at every extracted mark has a finite
uniform tag budget depending on h but not on the number of marks. -/
theorem Mark.affine_tags (g : Mark X o D h n E t)
    (I₀ I₁ O₀ O₁ : Nat) (deep : max (I₀+I₁*h) (O₀+O₁*h)≤t) :
    ∀ v : Fin X.rank,(I₀+I₁*D v≤t) ∧ (O₀+O₁*D v≤t) := by
  intro v
  have b := g.duration_le v
  have x := Nat.mul_le_mul_left I₁ b
  have y := Nat.mul_le_mul_left O₁ b
  have l := Nat.le_trans (Nat.le_max_left (I₀+I₁*h) (O₀+O₁*h)) deep
  have r := Nat.le_trans (Nat.le_max_right (I₀+I₁*h) (O₀+O₁*h)) deep
  omega

/-- After both asymmetric sweeps the protected original counts give the
two named reserve edges at their own affine offsets, independently for
each mark. The same proof also applies to higher multiplicity reserves
using the full lower-preservation statement in two_border_col_bound. -/
theorem Mark.protected_affine_connectors (g : Mark X o D h n E t)
    (I O : Fin X.rank→Nat) {B : Counts X.rank}
    (protect : ∀ i,¬MarkedBorder.Entry (X.hub o) I i→¬MarkedBorder.Exit (X.hub o) O i→
      X.table i≤B i)
    (shortI : ∀ v,I v≤t) (shortO : ∀ v,O v≤t) :
    ∀ v,v≠X.hub o→
      0<B ⟨X.hub o,v,E+I v⟩ ∧ 0<B ⟨v,X.hub o,E+O v+D v⟩ := by
  intro v ne
  have ent := (g.connectors v ne (I v) (shortI v)).1
  have ext := (g.connectors v ne (O v) (shortO v)).2
  have a := protect ⟨X.hub o,v,E+I v⟩
    (by intro h; have := h.2.2; change E+I v<I v at this; omega)
    (by intro h; exact ne h.1)
  have b := protect ⟨v,X.hub o,E+O v+D v⟩
    (by intro h; exact ne h.1)
    (by intro h; have := h.2.2; change E+O v+D v<O v at this; omega)
  omega

#print axioms Mark.affine_tags
#print axioms Mark.protected_affine_connectors
end SFTDimension.CoreExtract
