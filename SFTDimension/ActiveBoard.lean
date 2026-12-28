import SFTDimension.CoreSupportTransport
import SFTDimension.RectFieldCompletion

/-! Exact inert extension along an arbitrary injection of a small active
board into a larger physical coordinate set. Padding is by identity,
not by zero, and off-board coordinates are untouched. -/
namespace SFTDimension.ActiveBoard
open Lean.Grind Semiring Std SeriesInverse SeriesDeterminant AnalyticMatrix
open IntegralRounding (sum sum_zero sum_add sum_pick magnitude)
open SeriesBlockComparison CoreSupportTransport CoreComparisonBounds
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
variable {K : Type} [CommRing K] {a D : Nat}
local infixl:70 " ⊙ " => SeriesDeterminant.compose
local infixl:65 " +ₘ " => AnalyticMatrix.add
local infixl:65 " -ₘ " => AnalyticMatrix.sub

def pad (f : Fin a → Fin D) (A : M K a) : M K D := I +ₘ embed f (A -ₘ I)

theorem projection_insertion (f : Fin a → Fin D) (inj : Function.Injective f) :
    rmul (projection (K:=K) f) (insertion f)=I := by
  rw [restrict_product_right]
  funext i j n
  unfold insertion I identity
  by_cases e : i=j
  · subst j; simp
  · rw [if_neg e,if_neg (fun h=>e (inj h))]

theorem embed_add (f : Fin a → Fin D) (A B : M K a) :
    embed f (A +ₘ B)=embed f A +ₘ embed f B := by
  unfold embed
  change rmul (rmul (insertion f) (radd A B)) (projection f)=
    radd (rmul (rmul (insertion f) A) (projection f)) (rmul (rmul (insertion f) B) (projection f))
  rw [rmul_add_right,rmul_add_left]

theorem rmul_neg_left (A : Rect K D a) (B : Rect K a D) :
    rmul (rneg A) B=rneg (rmul A B) := by
  have E : radd A (rneg A)=rz D a := by
    funext i j n; unfold radd rneg rz; grind
  have eq := rmul_add_left A (rneg A) B
  rw [E,zero_left_r] at eq
  funext i j n
  have h := congrArg (fun M => M i j n) eq
  unfold rz radd at h
  change rmul (rneg A) B i j n = -rmul A B i j n
  grind

theorem embed_sub (f : Fin a → Fin D) (A B : M K a) :
    embed f (A -ₘ B)=embed f A -ₘ embed f B := by
  unfold embed
  change rmul (rmul (insertion f) (rsub A B)) (projection f)=
    rsub (rmul (rmul (insertion f) A) (projection f)) (rmul (rmul (insertion f) B) (projection f))
  rw [rmul_sub_right]
  unfold rsub
  rw [rmul_add_left,rmul_neg_left]

theorem embed_zero (f : Fin a → Fin D) : embed f (fun _ _ _ => (0:K)) = fun _ _ _=>0 := by
  change rmul (rmul (insertion f) (rz a a)) (projection f)=rz D D
  rw [zero_right_r,zero_left_r]

theorem embed_comp (f : Fin a → Fin D) (inj : Function.Injective f) (A B : M K a) :
    embed f (compose A B)=compose (embed f A) (embed f B) := by
  unfold embed
  change rmul (rmul (insertion f) (rmul A B)) (projection f)=
    rmul (rmul (rmul (insertion f) A) (projection f)) (rmul (rmul (insertion f) B) (projection f))
  simp only [rmul_assoc]
  rw [←rmul_assoc (projection f) (insertion f),projection_insertion f inj,SeriesBlockComparison.left_id]

theorem pad_sub (f : Fin a → Fin D) (A B : M K a) :
    pad f A -ₘ pad f B=embed f (A -ₘ B) := by
  unfold pad
  rw [embed_sub,embed_sub,embed_sub]
  funext i j n
  simp only [add,sub,neg]; grind

theorem pad_I (f : Fin a → Fin D) : pad f (I : M K a)=I := by
  rw [pad,sub_self,embed_zero]
  funext i j n; simp [add,add_zero]

theorem pad_comp (f : Fin a → Fin D) (inj : Function.Injective f) (A B : M K a) :
    pad f (compose A B)=compose (pad f A) (pad f B) := by
  unfold pad
  rw [embed_sub,embed_comp f inj]
  simp only [mul_add_left,mul_add_right,AnalyticMatrix.left_id,AnalyticMatrix.right_id,←embed_comp f inj,embed_sub]
  rw [mul_sub_left,mul_sub_right,mul_sub_right]
  simp only [←embed_comp f inj,AnalyticMatrix.left_id,AnalyticMatrix.right_id]
  funext i j n
  simp only [add,sub,neg]; grind

theorem pad_sparse (f : Fin a → Fin D) (inj : Function.Injective f) (i j : Fin a) (x : Nat → K) :
    pad f (I +ₘ sparse i j x)=I +ₘ sparse (f i) (f j) x := by
  have e : (I +ₘ sparse i j x) -ₘ I=sparse i j x := by
    funext l m n; simp [add,sub,neg]; grind
  rw [pad,e]
  congr 1
  classical
  funext l m n
  by_cases hl : ∃ k, f k=l
  · obtain ⟨l,rfl⟩ := hl
    by_cases hm : ∃ k, f k=m
    · obtain ⟨m,rfl⟩ := hm
      have h := congrArg (fun M => M l m n) (restrict_embed f inj (sparse i j x))
      change embed f (sparse i j x) (f l) (f m) n=sparse i j x l m n at h
      rw [h]
      unfold sparse
      simp only [inj.eq_iff]
    · rw [embed_supported f _ _ _ (Or.inr hm)]
      unfold sparse
      rw [if_neg (fun z=>hm ⟨j,z.2.symm⟩)]
  · rw [embed_supported f _ _ _ (Or.inl hl)]
    unfold sparse
    rw [if_neg (fun z=>hl ⟨i,z.1.symm⟩)]

#print axioms pad_comp
#print axioms pad_sparse

theorem pad_inside (f : Fin a → Fin D) (inj : Function.Injective f) (A : M K a) (i j : Fin a) :
    pad f A (f i) (f j)=A i j := by
  funext n
  have e := congrArg (fun M => M i j n) (restrict_embed f inj (A -ₘ I))
  change embed f (A -ₘ I) (f i) (f j) n=(A -ₘ I) i j n at e
  unfold pad add
  rw [e]
  unfold sub add neg I identity
  simp only [inj.eq_iff]
  grind

theorem pad_outside (f : Fin a → Fin D) (A : M K a) (i j : Fin D)
    (out : (¬ ∃ k, f k=i) ∨ (¬ ∃ k, f k=j)) :
    pad f A i j=I i j := by
  funext n
  unfold pad add
  rw [embed_supported f _ i j out]
  exact add_zero _

section Norm
variable [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
 {r b : K}

theorem insertion_norm (f : Fin a → Fin D) (inj : Function.Injective f) :
    RNorm r 1 (insertion (K:=K) f) := by
  classical
  intro n i
  by_cases out : ∃ k, f k=i
  · obtain ⟨k,rfl⟩ := out
    have e (j : Fin a) : mass r (insertion f (f k) j) n=if j=k then mass r (unit K) n else 0 := by
      unfold insertion
      by_cases h : j=k
      · subst j; simp
      · simp [if_neg h,if_neg (fun (eq : f k=f j)=>h (inj eq.symm)),AnalyticMatrix.mass_zero]
    simp only [e,sum_pick]; exact AnalyticMatrix.mass_unit r n
  · rw [sum_zero _ (fun j=>by unfold insertion;rw [if_neg (fun e=>out ⟨j,e.symm⟩),AnalyticMatrix.mass_zero])]
    exact OrderedRing.zero_le_one

theorem projection_norm (f : Fin a → Fin D) : RNorm r 1 (projection (K:=K) f) := by
  intro n i
  have e (j : Fin D) : mass r (projection f i j) n=if j=f i then mass r (unit K) n else 0 := by
    unfold projection
    by_cases h : j=f i <;> simp [h,AnalyticMatrix.mass_zero]
  simp only [e,sum_pick]; exact AnalyticMatrix.mass_unit r n

theorem embed_norm (f : Fin a → Fin D) (inj : Function.Injective f)
    (rp : 0≤r) (bp : 0≤b) {A : M K a} (bd : NormBound r b A) :
    NormBound r b (embed f A) := by
  change RNorm r b (rmul (rmul (insertion f) A) (projection f))
  have t := rnorm_mul rp OrderedRing.zero_le_one (rnorm_mul rp bp (insertion_norm (r:=r) f inj) bd)
    (projection_norm (r:=r) f)
  rw [one_mul,mul_one] at t
  exact t

theorem pad_error (f : Fin a → Fin D) (inj : Function.Injective f)
    (rp : 0≤r) (bp : 0≤b) {A B : M K a} (bd : NormBound r b (A -ₘ B)) :
    NormBound r b (pad f A -ₘ pad f B) := by
  rw [pad_sub]
  exact embed_norm f inj rp bp bd

end Norm

theorem cast_pad (f : Fin a → Fin D) (inj : Function.Injective f) (A : M Int a) :
    HubChart.castMatrix (K:=K) (pad f A)=pad f (HubChart.castMatrix (K:=K) A) := by
  classical
  funext i j n
  by_cases hi : ∃ k, f k=i
  · obtain ⟨i,rfl⟩ := hi
    by_cases hj : ∃ k, f k=j
    · obtain ⟨j,rfl⟩ := hj
      unfold HubChart.castMatrix HubChart.castLabel
      rw [pad_inside f inj, pad_inside f inj]
    · unfold HubChart.castMatrix HubChart.castLabel
      rw [pad_outside f A _ _ (Or.inr hj),pad_outside f _ _ _ (Or.inr hj)]
      exact congrArg (fun M : M K D=>M (f i) j n) HubChart.cast_I
  · unfold HubChart.castMatrix HubChart.castLabel
    rw [pad_outside f A _ _ (Or.inl hi),pad_outside f _ _ _ (Or.inl hi)]
    exact congrArg (fun M : M K D=>M i j n) HubChart.cast_I

#print axioms pad_error
#print axioms cast_pad
end SFTDimension.ActiveBoard
