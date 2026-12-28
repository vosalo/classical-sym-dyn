import SFTDimension.CauchyRatField

/-! Order and Archimedean property on the rational Cauchy quotient. -/
namespace SFTDimension.CauchyRatDraft
open Lean.Grind Semiring Std AnalyticMatrix
open IntegralRounding (magnitude)
attribute [local instance] Semiring.natCast Ring.intCast

def positive : K→Prop :=
  Quotient.lift (fun u : CSeq=>Pos u)
    (by intro u v h;exact propext (pos_congr h))

theorem positive_cls (u : CSeq) : positive (cls u) ↔ Pos u := Iff.rfl

theorem positive_add {x y : K} (hx : positive x) (hy : positive y) :
    positive (x+y) := by
  revert hx hy
  refine Quotient.inductionOn x (fun u : CSeq=>?_)
  refine Quotient.inductionOn y (fun v : CSeq=>?_)
  change Pos u → Pos v → Pos (plus u v)
  rintro ⟨a,ap,M,hm⟩ ⟨b,bp,N,hn⟩
  refine ⟨a+b,by grind,max M N,fun n nn=>?_⟩
  change a+b≤u n+v n
  have p:=hm n (by omega)
  have q:=hn n (by omega)
  grind

theorem positive_mul {x y : K} (hx : positive x) (hy : positive y) :
    positive (x*y) := by
  revert hx hy
  refine Quotient.inductionOn x (fun u : CSeq=>?_)
  refine Quotient.inductionOn y (fun v : CSeq=>?_)
  change Pos u → Pos v → Pos (times u v)
  rintro ⟨a,ap,M,hm⟩ ⟨b,bp,N,hn⟩
  refine ⟨a*b,OrderedRing.mul_pos ap bp,max M N,fun n nn=>?_⟩
  change a*b≤u n*v n
  have p:=hm n (by omega)
  have q:=hn n (by omega)
  have p0 : 0≤u n := by grind
  have t:=OrderedRing.mul_le_mul_of_nonneg_right p (Rat.le_of_lt bp)
  have w:=OrderedRing.mul_le_mul_of_nonneg_left q p0
  grind

theorem not_positive_zero : ¬positive (0:K) := by
  change ¬Pos (constant 0)
  intro h
  exact null_not_pos null_zero h

theorem positive_not_negative {x : K} (h : positive x) : ¬positive (-x) := by
  revert h
  refine Quotient.inductionOn x (fun u : CSeq=>?_)
  change Pos u → ¬Pos (minus u)
  exact pos_not_neg

theorem positive_trichotomy (x : K) :
    x=0 ∨ positive x ∨ positive (-x) := by
  refine Quotient.inductionOn x (fun u : CSeq=>?_)
  rcases trichotomy u with h|h|h
  · exact Or.inl ((cls_eq_rat_zero u).mpr h)
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

theorem positive_rat (a : Rat) : positive (rat a) ↔ 0<a := by
  change Pos (constant a) ↔ 0<a
  constructor
  · rintro ⟨d,dp,N,h⟩
    have e : d≤a := h N (Nat.le_refl _)
    grind
  · intro h
    exact ⟨a,h,0,fun _ _=>Std.le_refl _⟩

instance : LT K where lt x y := positive (y-x)
instance : LE K where le x y := ¬ (y<x)
noncomputable instance : DecidableLE K := fun a b=>Classical.propDecidable (a≤b)

theorem lt_iff_positive (a : K) : 0<a ↔ positive a := by
  change positive (a-0) ↔ positive a
  rw [show ∀ x : K, x-0=x by intro x; grind]

theorem q_lt_irrefl (a : K) : ¬a<a := by
  change ¬positive (a-a)
  rw [show a-a=0 by grind]
  exact not_positive_zero

theorem q_lt_asymm {a b : K} (h : a<b) : ¬b<a := by
  change positive (b-a) at h
  change ¬positive (a-b)
  rw [show a-b= -(b-a) by grind]
  exact positive_not_negative h

theorem q_lt_trans {a b c : K} (h : a<b) (g : b<c) : a<c := by
  change positive (b-a) at h
  change positive (c-b) at g
  change positive (c-a)
  rw [show c-a=(b-a)+(c-b) by grind]
  exact positive_add h g

theorem q_lt_trichotomy (a b : K) : a<b ∨ a=b ∨ b<a := by
  rcases positive_trichotomy (b-a) with h|h|h
  · exact Or.inr (Or.inl (by grind))
  · exact Or.inl h
  · apply Or.inr
    apply Or.inr
    change positive (a-b)
    rw [show a-b= -(b-a) by grind]
    exact h

theorem q_le_iff (a b : K) : a≤b ↔ a<b ∨ a=b := by
  change ¬b<a ↔ a<b ∨ a=b
  constructor
  · intro h
    rcases q_lt_trichotomy a b with t|e|t
    · exact Or.inl t
    · exact Or.inr e
    · exact False.elim (h t)
  · rintro (t|rfl)
    · exact q_lt_asymm t
    · exact q_lt_irrefl _

theorem q_le_refl (a : K) : a≤a := (q_le_iff a a).mpr (Or.inr rfl)

theorem q_le_trans {a b c : K} (h : a≤b) (g : b≤c) : a≤c := by
  apply (q_le_iff a c).mpr
  rcases (q_le_iff a b).mp h with h|rfl
  · rcases (q_le_iff b c).mp g with g|rfl
    · exact Or.inl (q_lt_trans h g)
    · exact Or.inl h
  · exact (q_le_iff _ _).mp g

theorem q_le_antisymm {a b : K} (h : a≤b) (g : b≤a) : a=b := by
  rcases (q_le_iff a b).mp h with t|e
  · exact False.elim (g t)
  · exact e

theorem q_le_total (a b : K) : a≤b ∨ b≤a := by
  rcases q_lt_trichotomy a b with t|e|t
  · exact Or.inl ((q_le_iff a b).mpr (Or.inl t))
  · exact Or.inl ((q_le_iff a b).mpr (Or.inr e))
  · exact Or.inr ((q_le_iff b a).mpr (Or.inl t))

theorem q_lt_iff_le_not_le (a b : K) : a<b ↔ a≤b ∧ ¬b≤a := by
  constructor
  · intro h
    exact ⟨q_lt_asymm h,fun g=>g h⟩
  · rintro ⟨h,g⟩
    rcases (q_le_iff a b).mp h with t|rfl
    · exact t
    · exact False.elim (g (q_le_refl _))

theorem q_lt_add_iff (a b c : K) : a+c<b+c ↔ a<b := by
  change positive ((b+c)-(a+c)) ↔ positive (b-a)
  rw [show (b+c)-(a+c)=b-a by grind]

theorem q_le_add_iff (a b c : K) : a+c≤b+c ↔ a≤b := by
  change ¬(b+c<a+c) ↔ ¬b<a
  rw [q_lt_add_iff]

theorem q_add_le_add_left (a : K) {b c : K} (h : b≤c) :
    a+b≤a+c := by
  rw [show a+b=b+a by grind,show a+c=c+a by grind,q_le_add_iff]
  exact h

theorem q_zero_lt_one : (0:K)<1 :=
  (lt_iff_positive _).mpr ((positive_rat 1).mpr (by grind))

theorem q_mul_pos {a b : K} (ha : 0<a) (hb : 0<b) : 0<a*b := by
  exact (lt_iff_positive _).mpr
    (positive_mul ((lt_iff_positive _).mp ha) ((lt_iff_positive _).mp hb))

theorem q_mul_nonneg {a b : K} (ha : 0≤a) (hb : 0≤b) : 0≤a*b := by
  rcases (q_le_iff 0 a).mp ha with ha|e
  · rcases (q_le_iff 0 b).mp hb with hb|f
    · exact (q_le_iff _ _).mpr (Or.inl (q_mul_pos ha hb))
    · rw [←f,mul_zero]
      exact q_le_refl _
  · rw [←e,zero_mul]
    exact q_le_refl _

theorem q_mul_lt_mul_of_pos_right {a b c : K} (h : a<b) (hc : 0<c) :
    a*c<b*c := by
  change positive (b-a) at h
  change positive (b*c-a*c)
  rw [show b*c-a*c=(b-a)*c by grind]
  exact positive_mul h ((lt_iff_positive _).mp hc)

theorem q_mul_le_mul_of_nonneg_right {a b c : K} (h : a≤b) (hc : 0≤c) :
    a*c≤b*c := by
  rcases (q_le_iff a b).mp h with h|rfl
  · rcases (q_le_iff 0 c).mp hc with hc|e
    · exact (q_le_iff _ _).mpr (Or.inl (q_mul_lt_mul_of_pos_right h hc))
    · rw [←e,mul_zero,mul_zero]
      exact q_le_refl _
  · exact q_le_refl _

theorem rat_lt_iff (a b : Rat) : rat a<rat b ↔ a<b := by
  change positive (rat b-rat a) ↔ a<b
  have e : rat b-rat a=rat (b-a) := by
    rw [show b-a=b+ -a by grind,rat_add,rat_neg,AddCommGroup.sub_eq_add_neg]
  rw [e,positive_rat]
  grind

theorem rat_le_iff (a b : Rat) : rat a≤rat b ↔ a≤b := by
  change ¬(rat b<rat a) ↔ a≤b
  rw [rat_lt_iff]
  grind

theorem q_nat_unbounded : ArchFloor.NatUnbounded K := by
  intro x
  refine Quotient.inductionOn x (fun u : CSeq=>?_)
  obtain ⟨B,hB,h⟩:=bounded u
  obtain ⟨n,hn⟩:=rationalArch.unbounded 1 (by grind) (B+1)
  rw [mul_one] at hn
  refine ⟨n,?_⟩
  change Pos (plus (constant (n:Rat)) (minus u))
  refine ⟨1,by grind,0,fun i _=>?_⟩
  change 1≤(n:Rat)+ -u i
  have e:=h i
  have t : u i≤magnitude (u i):=by unfold magnitude;split<;>grind
  grind

theorem q_ne_zero_of_pos {a : K} (h : 0<a) : a≠0 := by
  intro e
  rw [e] at h
  exact q_lt_irrefl _ h

theorem q_inv_pos {a : K} (h : 0<a) : 0<a⁻¹ := by
  have c:=Field.mul_inv_cancel (q_ne_zero_of_pos h)
  rcases q_lt_trichotomy 0 a⁻¹ with t|e|t
  · exact t
  · rw [←e,mul_zero] at c
    exact False.elim (zero_ne_one c)
  · have tn : 0< -(a⁻¹) := by
      change positive (0-a⁻¹) at t
      change positive (-(a⁻¹)-0)
      rw [show ∀ x : K, x-0=x by intro x; grind]
      rw [show (0:K)-a⁻¹= -(a⁻¹) by grind] at t
      exact t
    have p:=q_mul_pos h tn
    rw [Ring.mul_neg,c] at p
    have a1:positive (1:K):=(lt_iff_positive _).mp q_zero_lt_one
    exact False.elim (positive_not_negative a1 ((lt_iff_positive _).mp p))

/-- The project Arch predicate itself needs only CommRing, LE and LT;
its proof does not depend on first locating the order-wrapper API. -/
theorem q_arch : Arch K := by
  constructor
  · intro e ep b
    obtain ⟨n,hn⟩:=q_nat_unbounded (b/e)
    refine ⟨n,?_⟩
    have t:=q_mul_lt_mul_of_pos_right hn ep
    rwa [Field.div_mul_cancel (q_ne_zero_of_pos ep)] at t
  · intro e ep C cp
    have z := (q_lt_add_iff (0:K) (1:K) C).mpr q_zero_lt_one
    rw [show (0:K)+C=C by grind,show (1:K)+C=C+1 by grind] at z
    have dp : 0<C+1 := by
      rcases (q_le_iff _ _).mp cp with t|eq
      · exact q_lt_trans t z
      · rw [←eq,show (0:K)+1=1 by grind]
        exact q_zero_lt_one
    have hp := q_mul_pos ep (q_inv_pos dp)
    rw [←Field.div_eq_mul_inv] at hp
    refine ⟨e/(C+1),hp,?_⟩
    have t:=q_mul_le_mul_of_nonneg_right
      ((q_le_iff _ _).mpr (Or.inl z)) ((q_le_iff _ _).mpr (Or.inl hp))
    have ee : (C+1)*(e/(C+1))=e := by
      rw [CommSemiring.mul_comm,Field.div_mul_cancel (q_ne_zero_of_pos dp)]
    rwa [ee] at t

#print axioms positive_trichotomy
#print axioms q_le_antisymm
#print axioms q_mul_nonneg
#print axioms q_nat_unbounded
#print axioms q_arch
end SFTDimension.CauchyRatDraft
