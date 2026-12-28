import SFTDimension.AnalyticSpare
import SFTDimension.AnalyticRounding

/-! Integral polynomial units and roots with one unused coordinate. -/
namespace SFTDimension.AnalyticSpareBounds
open Lean.Grind Semiring Std SeriesInverse SeriesDeterminant AnalyticMatrix AnalyticRoots AnalyticSpare
open IntegralRounding (sum sum_zero sum_pick magnitude power_nonneg)
open LayerSymbol.Laws
attribute [local instance] Semiring.natCast Ring.intCast

variable {K : Type} [CommRing K] {d : Nat}

def FiniteLabel (x : Nat → K) : Prop := ∃ L, ∀ k, L≤k → x k=0

theorem finite_zero : FiniteLabel (fun _ => (0:K)) := ⟨0,fun _ _ => rfl⟩

theorem finite_power (J : Nat) : FiniteLabel (powerTerm K J) :=
  ⟨J+1,fun k h => if_neg (by omega)⟩

theorem finite_drop {x : Nat → K} (h : FiniteLabel x) (J : Nat) :
    FiniteLabel (dropTerm J x) := by
  obtain ⟨L,hL⟩ := h
  exact ⟨L,fun k hk => hL (J+k) (by omega)⟩

theorem finite_neg {x : Nat → K} (h : FiniteLabel x) :
    FiniteLabel (fun n => -x n) := by
  obtain ⟨L,hL⟩ := h
  exact ⟨L,fun n hn => by dsimp only; rw [hL _ hn]; grind⟩

theorem finite_sub {x y : Nat → K} (h : FiniteLabel x) (g : FiniteLabel y) :
    FiniteLabel (fun n => x n-y n) := by
  obtain ⟨L,hL⟩ := h
  obtain ⟨M,hM⟩ := g
  exact ⟨max L M,fun n hn => by dsimp only; rw [hL _ (by omega),hM _ (by omega)]; grind⟩

theorem finite_mul {x y : Nat → K} (h : FiniteLabel x) (g : FiniteLabel y) :
    FiniteLabel (mul x y) := by
  obtain ⟨L,hL⟩ := h
  obtain ⟨M,hM⟩ := g
  refine ⟨L+M, fun n hn => ?_⟩
  apply sum_zero
  intro k
  dsimp only
  by_cases hk : M≤k.val
  · rw [hM _ hk,mul_zero]
  · rw [hL _ (by omega),zero_mul]

theorem finite_comp {A B : M K d} (h : Polynomial A) (g : Polynomial B) :
    Polynomial (compose A B) := by
  obtain ⟨L,hL⟩ := h
  obtain ⟨M,hM⟩ := g
  refine ⟨L+M,fun i j n hn => ?_⟩
  apply sum_zero
  intro k
  apply sum_zero
  intro q
  dsimp only
  by_cases hq : M≤q.val
  · rw [hM _ _ _ hq,mul_zero]
  · rw [hL _ _ _ (by omega),zero_mul]

theorem I_poly : Polynomial (I : M K d) := by
  refine ⟨1,fun i j k hk => ?_⟩
  unfold I identity; split
  · exact if_neg (by omega)
  · rfl

theorem I_row (s j : Fin d) : (I : M K d) s j =
    if s=j then unit K else fun _ => 0 := by
  funext n
  by_cases e : s=j <;> simp [I,identity,e]

theorem compose_fix_column {A B : M K d} (s : Fin d)
    (h : ∀ i, A i s=I i s) (g : ∀ i, B i s=I i s) :
    ∀ i, compose A B i s=I i s := by
  intro i
  have eq : compose A B i s=compose A I i s := by
    funext n
    unfold compose
    simp only [g]
  rw [eq,right_id,h]

theorem compose_fix_row {A B : M K d} (s : Fin d)
    (h : ∀ i, A s i=I s i) (g : ∀ i, B s i=I s i) :
    ∀ i, compose A B s i=I s i := by
  intro i
  have eq : compose A B s i=compose I B s i := by
    funext n
    unfold compose
    simp only [h]
  rw [eq,left_id,g]

section Unit
variable [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
  {r : {x : K // 0≤x}}

def PolyUnit (u : AnalyticMatrix.Unit K d r) : Prop :=
  Polynomial u.f ∧ Polynomial u.g ∧ AllIntegral u.f ∧ AllIntegral u.g

def PolyFixed (s : Fin d) (u : AnalyticMatrix.Unit K d r) : Prop :=
  PolyUnit u ∧ FixSlot u s

def PolynomialRoot (s : Fin d) (u : AnalyticMatrix.Unit K d r) : Prop :=
  ∃ (i j : Fin d) (ne : i≠j), i≠s ∧ j≠s ∧
    ∃ (x : Nat → K) (b : AnalyticRoots.RootBound r x), Integral x ∧ FiniteLabel x ∧
      u = rootUnit i j ne x b

theorem PolyUnit.one : PolyUnit (1 : AnalyticMatrix.Unit K d r) :=
  ⟨I_poly,I_poly,I_integral,I_integral⟩

theorem PolyUnit.mul {u v : AnalyticMatrix.Unit K d r} (h : PolyUnit u)
    (g : PolyUnit v) : PolyUnit (u*v) :=
  ⟨finite_comp h.1 g.1, finite_comp g.2.1 h.2.1,
    integral_compM h.2.2.1 g.2.2.1, integral_compM g.2.2.2 h.2.2.2⟩

theorem PolyUnit.inv {u : AnalyticMatrix.Unit K d r} (h : PolyUnit u) : PolyUnit u⁻¹ :=
  ⟨h.2.1,h.1,h.2.2.2,h.2.2.1⟩

theorem fixSlot_one (s : Fin d) : FixSlot (1 : AnalyticMatrix.Unit K d r) s := fun _ =>
  ⟨rfl,rfl,rfl,rfl⟩

theorem fixSlot_mul {s : Fin d} {u v : AnalyticMatrix.Unit K d r}
    (h : FixSlot u s) (g : FixSlot v s) : FixSlot (u*v) s := by
  intro i
  exact ⟨compose_fix_column s (fun k => (h k).1) (fun k => (g k).1) i,
    compose_fix_row s (fun k => (h k).2.1) (fun k => (g k).2.1) i,
    compose_fix_column s (fun k => (g k).2.2.1) (fun k => (h k).2.2.1) i,
    compose_fix_row s (fun k => (g k).2.2.2) (fun k => (h k).2.2.2) i⟩

theorem fixSlot_inv {s : Fin d} {u : AnalyticMatrix.Unit K d r}
    (h : FixSlot u s) : FixSlot u⁻¹ s := fun i =>
  ⟨(h i).2.2.1,(h i).2.2.2,(h i).1,(h i).2.1⟩

theorem PolyFixed.one (s : Fin d) : PolyFixed s (1 : AnalyticMatrix.Unit K d r) :=
  ⟨PolyUnit.one,fixSlot_one s⟩

theorem PolyFixed.mul {s : Fin d} {u v : AnalyticMatrix.Unit K d r}
    (h : PolyFixed s u) (g : PolyFixed s v) : PolyFixed s (u*v) :=
  ⟨h.1.mul g.1,fixSlot_mul h.2 g.2⟩

theorem PolyFixed.inv {s : Fin d} {u : AnalyticMatrix.Unit K d r}
    (h : PolyFixed s u) : PolyFixed s u⁻¹ := ⟨h.1.inv,fixSlot_inv h.2⟩

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] in
theorem shear_poly (i j : Fin d) {x : Nat → K} (h : FiniteLabel x) :
    Polynomial (shear i j x) := by
  obtain ⟨L,hL⟩ := h
  obtain ⟨M,hM⟩ := I_poly (K:=K) (d:=d)
  refine ⟨max L M,fun u v k hk => ?_⟩
  unfold shear add sparse
  rw [hM _ _ _ (by omega)]
  split
  · rw [hL _ (by omega)]; grind
  · grind

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] in
theorem shear_integral (i j : Fin d) {x : Nat → K} (h : Integral x) :
    AllIntegral (shear i j x) := by
  intro u v n
  obtain ⟨a,ha⟩ := I_integral (K:=K) (d:=d) u v n
  obtain ⟨b,hb⟩ := h n
  unfold shear add sparse
  rw [ha]
  split
  · exact ⟨a+b,by rw [hb,Ring.intCast_add]⟩
  · exact ⟨a,by grind⟩

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] in
theorem shear_fix {i j s : Fin d} (is : i≠s) (js : j≠s) (x : Nat → K) :
    (∀ k, shear i j x k s=I k s) ∧ (∀ k, shear i j x s k=I s k) := by
  constructor
  · intro k; funext n; unfold shear add sparse; simp [Ne.symm js,add_zero]
  · intro k; funext n; unfold shear add sparse; simp [Ne.symm is,add_zero]

theorem root_polyUnit (i j : Fin d) (ne : i≠j) (x : Nat → K)
    (b : AnalyticRoots.RootBound r x) (h : Integral x) (g : FiniteLabel x) :
    PolyUnit (rootUnit i j ne x b) :=
  ⟨shear_poly i j g,shear_poly i j (finite_neg g),shear_integral i j h,
    shear_integral i j (negative_integral h)⟩

theorem root_polyFixed {s : Fin d} (i j : Fin d) (ne : i≠j)
    (is : i≠s) (js : j≠s) (x : Nat → K) (b : AnalyticRoots.RootBound r x)
    (h : Integral x) (g : FiniteLabel x) : PolyFixed s (rootUnit i j ne x b) := by
  refine ⟨root_polyUnit i j ne x b h g,fun k => ?_⟩
  exact ⟨(shear_fix is js x).1 k,(shear_fix is js x).2 k,
    (shear_fix is js (fun n => -x n)).1 k,(shear_fix is js (fun n => -x n)).2 k⟩

theorem PolynomialRoot.inv {s : Fin d} {u : AnalyticMatrix.Unit K d r}
    (h : PolynomialRoot s u) : PolynomialRoot s u⁻¹ := by
  obtain ⟨i,j,ne,is,js,x,b,ix,fx,rfl⟩ := h
  let bn : AnalyticRoots.RootBound r (fun n => -x n) := by
    obtain ⟨v,hv,m⟩ := b
    exact ⟨v,hv,fun n => by rw [negative_mass]; exact m n⟩
  exact ⟨i,j,ne,is,js,_,bn,negative_integral ix,finite_neg fx,
    root_inverse i j ne x b bn⟩

end Unit
end SFTDimension.AnalyticSpareBounds
