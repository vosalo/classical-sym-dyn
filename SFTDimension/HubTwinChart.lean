import SFTDimension.HubChartSupplier

/-!
Physical identity slots from twin differences. The two anchors are
distinct and all active twin departures agree with the second anchor.
The embedding uses a constant integral unimodular basis change; all
coordinate statements are at the full, untruncated polynomial level.
-/

namespace SFTDimension.HubChart
open Lean.Grind Semiring Std SeriesInverse SeriesDeterminant AnalyticMatrix AnalyticSpare
open IntegralRounding (sum sum_zero sum_pick)
attribute [local instance] Semiring.natCast Ring.intCast
variable {d : Nat}

local infixl:70 " ⊙ " => SeriesDeterminant.compose
local infixl:65 " +ₘ " => AnalyticMatrix.add
local infixl:65 " -ₘ " => AnalyticMatrix.sub

structure Twins (L : CopyLayout d) where
  a : Fin d
  b : Fin d
  distinct : a ≠ b
  slots : Fin d → Bool
  new_a : L.old a = false
  new_b : L.old b = false
  new_slot : ∀ i, slots i = true → L.old i = false
  no_a : slots a = false
  no_b : slots b = false
  common_target : ∀ i, slots i = true → L.project i = L.project a

namespace Twins
variable {L : CopyLayout d} (T : Twins L)

def U : M Int d := fun i j =>
  if i=T.a ∧ T.slots j = true then SeriesInverse.unit Int else fun _ => 0

def V : M Int d := fun i j =>
  if T.slots i = true ∧ j=T.b then SeriesInverse.unit Int else fun _ => 0

def S := (I -ₘ T.U) ⊙ (I +ₘ T.V)
def Sinv := (I -ₘ T.V) ⊙ (I +ₘ T.U)

def Active (i : Fin d) : Prop := L.old i = true ∨ T.slots i = true

theorem U2 : T.U ⊙ T.U = Z := by
  apply zero_product
  intro i j k
  by_cases e : k=T.a
  · subst k; left; simp [U,T.no_a]
  · right; simp [U,e]

theorem V2 : T.V ⊙ T.V = Z := by
  apply zero_product
  intro i j k
  by_cases e : k=T.b
  · subst k; right; simp [V,T.no_b]
  · left; simp [V,e]

theorem VU : T.V ⊙ T.U = Z := by
  apply zero_product
  intro i j k
  by_cases e : k=T.b
  · subst k; right; simp [U,T.distinct.symm]
  · left; simp [V,e]

theorem inverse : T.S ⊙ T.Sinv = I ∧ T.Sinv ⊙ T.S = I := by
  have u := square_inverse T.U2
  have v := square_inverse T.V2
  unfold S Sinv
  constructor
  · rw [mul_assocM,←mul_assocM (I +ₘ T.V),v.2,left_id,u.1]
  · rw [mul_assocM,←mul_assocM (I +ₘ T.U),u.2,left_id,v.1]

theorem Sinv_simple : T.Sinv = I +ₘ T.U -ₘ T.V := by
  unfold Sinv
  rw [mul_sub_left,mul_add_right,mul_add_right,left_id,left_id,right_id,T.VU]
  funext i j n; simp only [add,sub,neg,Z]; omega

/-- On each active slot the column of S is its basis vector minus
the first anchor; an old coordinate is unaffected. -/
theorem S_col (i j : Fin d) (h : T.Active j) :
    T.S i j = if T.slots j = true then
      fun n => I i j n - I i T.a n else I i j := by
  have nb : j ≠ T.b := by
    intro e; subst j
    rcases h with o|v
    · simp [T.new_b] at o
    · simp [T.no_b] at v
  have vz : ∀ k, T.V k j = fun _=>0 := fun k=>by simp [V,nb]
  unfold S
  rw [mul_add_right,right_id]
  funext n
  simp only [add]
  rw [show ((I -ₘ T.U) ⊙ T.V) i j = fun _=>0 by
    funext n; unfold compose; apply sum_zero; intro k; rw [vz,SeriesInverse.comm,zero_left]]
  simp only [sub,add,neg,U]
  cases t : T.slots j
  · simp
  · simp
    by_cases e : i=T.a
    · subst i; simp [I,identity]; omega
    · simp [I,identity,e]

/-- Active rows of the inverse use the *other* anchor. -/
theorem Sinv_row (i j : Fin d) (h : T.Active i) :
    T.Sinv i j = if T.slots i = true then
      fun n => I i j n - I T.b j n else I i j := by
  have na : i ≠ T.a := by
    intro e; subst i
    rcases h with o|v
    · simp [T.new_a] at o
    · simp [T.no_a] at v
  rw [Sinv_simple]
  funext n
  simp only [sub,add,neg,U,V,na,false_and,if_false]
  cases t : T.slots i
  · simp
  · simp
    by_cases e : j=T.b
    · subst j; simp [I,identity]; omega
    · simp [I,identity,Ne.symm e,e]

theorem S_marked_row (i : Fin d) (hi : L.old i = true) :
    ∀ j, T.S i j = I i j := by
  have is : T.slots i = false := by cases h : T.slots i <;> simp_all [T.new_slot i]
  have na : i ≠ T.a := by intro e; subst i; simp [T.new_a] at hi
  unfold S
  rw [row_fixed (B:=I +ₘ T.V) (row_sub_fixed (s:=i) (fun j=>by simp [U,na]))]
  intro j; funext n; simp [add,V,is]

theorem Sinv_marked_column (j : Fin d) (hj : L.old j = true) :
    ∀ i, T.Sinv i j = I i j := by
  have js : T.slots j = false := by cases h : T.slots j <;> simp_all [T.new_slot j]
  have nb : j ≠ T.b := by intro e; subst j; simp [T.new_b] at hj
  rw [Sinv_simple]
  intro i; funext n; simp [sub,add,neg,U,V,js,nb]

/-- S commutes with the padded presentation. No arrow at a newly
allocated coordinate is in the padded adjacency. -/
theorem central (F : M Int d)
    (md : ∀ i j, L.old i = false ∨ L.old j = false → F i j = fun _=>0) :
    T.S ⊙ (I -ₘ F) = (I -ₘ F) ⊙ T.S := by
  have u₁ : T.U ⊙ F = Z := by
    apply zero_product
    intro i j k
    cases t : T.slots k
    · left; simp [U,t]
    · right; exact md _ _ (.inl (T.new_slot k t))
  have u₂ : F ⊙ T.U = Z := by
    apply zero_product
    intro i j k
    by_cases e : k=T.a
    · subst k; exact .inl (md _ _ (.inr T.new_a))
    · exact .inr (by simp [U,e])
  have v₁ : T.V ⊙ F = Z := by
    apply zero_product
    intro i j k
    by_cases e : k=T.b
    · subst k; exact .inr (md _ _ (.inl T.new_b))
    · exact .inl (by simp [V,e])
  have v₂ : F ⊙ T.V = Z := by
    apply zero_product
    intro i j k
    cases t : T.slots k
    · right; simp [V,t]
    · left; exact md _ _ (.inr (T.new_slot k t))
  unfold S
  simp only [mul_sub_left,mul_sub_right,mul_add_left,mul_add_right,left_id,right_id,
    u₁,u₂,v₁,v₂,zero_leftM,zero_right, mul_assocM T.U T.V F,
    ←mul_assocM F T.U T.V]
  funext i j n; simp only [add,sub,neg,Z]; omega

end Twins
end SFTDimension.HubChart
