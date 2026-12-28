import Std

/-! Triangular normalization in the bounded semisimple lattice graph.
Retractions onto nested submodules need not commute with each other.
A weighted sum with successive differences of reciprocals is invertible,
acts by the prescribed scalar on each successive quotient, and commutes
with every operator commuting with the individual retractions. -/
namespace SFTDimension.OrderGraph.Normalization
open Lean.Grind Semiring Std
variable {K : Type} [Field K] {ι : Type}
abbrev V (K ι : Type) := ι → K

def zero : V K ι := fun _ => 0
def plus (x y : V K ι) : V K ι := fun i => x i + y i
def minus (x y : V K ι) : V K ι := fun i => x i - y i
def scale (a : K) (x : V K ι) : V K ι := fun i => a*x i

structure Linear (f : V K ι → V K ι) : Prop where
  add : ∀ x y, f (plus x y) = plus (f x) (f y)
  mul : ∀ a x, f (scale a x) = scale a (f x)

structure Space (W : V K ι → Prop) : Prop where
  zero : W zero
  add : ∀ {x y}, W x → W y → W (plus x y)
  mul : ∀ a {x}, W x → W (scale a x)

theorem Space.sub {W : V K ι → Prop} (h : Space W) {x y : V K ι}
    (a : W x) (b : W y) : W (minus x y) := by
  have t := h.add a (h.mul (-1:K) b)
  have he : plus x (scale (-1:K) y) = minus x y := by
    funext i; simp only [plus,scale,minus]; grind
  rwa [he] at t

theorem Linear.zero {f : V K ι → V K ι} (h : Linear f) : f zero = zero := by
  have t := h.mul 0 Normalization.zero
  have e (x : V K ι) : scale (0:K) x = Normalization.zero := by
    funext i; simp only [scale,Normalization.zero]; grind
  rwa [e,e] at t

theorem Linear.sub {f : V K ι → V K ι} (h : Linear f) (x y : V K ι) :
    f (minus x y) = minus (f x) (f y) := by
  have h₁ : ∀ u v : V K ι, plus u (scale (-1:K) v) = minus u v := by
    intros; funext i; simp only [plus,scale,minus]; grind
  rw [←h₁,h.add,h.mul,h₁]

variable {W : Nat → V K ι → Prop} {P : Nat → V K ι → V K ι} {n : Nat}
/-- Ordinary semisimplicity is used only to supply this finite family of
linear module retractions and its commutation conditions below. -/
structure Flag (W : Nat → V K ι → Prop) (P : Nat → V K ι → V K ι) (n : Nat) : Prop where
  space : ∀ i, Space (W i)
  empty : ∀ x, W 0 x → x = zero
  full : ∀ x, W n x
  nested : ∀ {i j x}, i ≤ j → W i x → W j x
  linear : ∀ i, Linear (P i)
  image : ∀ i x, W i (P i x)
  fix : ∀ i x, W i x → P i x = x

/-- Partial sum of the differences a_i-a_(i+1), indexed by i=1,...,m. -/
def accum (P : Nat → V K ι → V K ι) (a : Nat → K) (x : V K ι) : Nat → V K ι
  | 0 => zero
  | m+1 => plus (accum P a x m) (scale (a (m+1)-a (m+2)) (P (m+1) x))

theorem partial_linear (h : Flag W P n) (a : Nat → K) (m) : Linear (fun x => accum P a x m) := by
  induction m with
  | zero =>
    constructor
    · intro x y; funext i; simp only [accum,plus,zero]; grind
    · intro c x; funext i; simp only [accum,scale,zero]; grind
  | succ m ih =>
    constructor
    · intro x y; rw [accum,ih.add,(h.linear (m+1)).add,accum,accum]
      funext i; simp only [plus,scale]; grind
    · intro c x; rw [accum,ih.mul,(h.linear (m+1)).mul,accum]
      funext i; simp only [plus,scale]; grind

theorem partial_in (h : Flag W P n) (a : Nat → K) (x : V K ι) (m : Nat) : W m (accum P a x m) := by
  induction m with
  | zero => exact (h.space 0).zero
  | succ m ih =>
    rw [accum]
    exact (h.space (m+1)).add (h.nested (Nat.le_succ m) ih)
      ((h.space (m+1)).mul _ (h.image (m+1) x))

/-- Successive quotient formula; no compatible choice of complements is
needed. The terminal term a_(m+1) is kept to state exact telescoping. -/
theorem partial_layer (h : Flag W P n) (a : Nat → K) {j : Nat} {x : V K ι}
    (hx : W (j+1) x) {m : Nat} (hm : j ≤ m) :
    accum P a x m = plus (accum P a x j) (scale (a (j+1)-a (m+1)) x) := by
  induction hm with
  | refl => funext i; simp only [plus,scale]; grind
  | @step m hj ih =>
    have q : P (m+1) x = x := h.fix _ _ (h.nested (Nat.succ_le_succ hj) hx)
    rw [accum,ih,q]
    funext i; simp only [plus,scale]; grind

/-- Quotient error belongs to the lower layer when a_(n+1)=0. -/
theorem layer (h : Flag W P n) (a : Nat → K) (last : a (n+1)=0)
    {j : Nat} {x : V K ι} (hj : j < n) (hx : W (j+1) x) :
    W j (minus (accum P a x n) (scale (a (j+1)) x)) := by
  rw [partial_layer h a hx (by omega),last]
  have e : minus (plus (accum P a x j) (scale (a (j+1)-0) x)) (scale (a (j+1)) x) = accum P a x j := by
    funext i; simp only [minus,plus,scale]; grind
  rw [e]; exact partial_in h _ _ _

/-- An explicit finite-step proof of invertibility. It uses neither a
finite-dimensional rank theorem nor a compatibility of retractions. -/
theorem bijective (h : Flag W P n) (a : Nat → K) (last : a (n+1)=0)
    (nonzero : ∀ j < n, a (j+1) ≠ 0) : Function.Injective (fun x => accum P a x n) ∧ Function.Surjective (fun x => accum P a x n) := by
  let f := fun x => accum P a x n
  have lin : Linear f := partial_linear h a n
  have hker : ∀ j ≤ n, ∀ x, W j x → f x = zero → x = zero := by
    intro j
    induction j with
    | zero => intro _ x hx _; exact h.empty x hx
    | succ j ih =>
      intro hj x hx hz
      have err := layer h a last (by omega) hx
      change W j (minus (f x) (scale (a (j+1)) x)) at err
      rw [hz] at err
      have q := (h.space j).mul (-(a (j+1))⁻¹) err
      have e : scale (-(a (j+1))⁻¹) (minus zero (scale (a (j+1)) x)) = x := by
        funext i; simp only [scale,minus,zero]
        have p := Field.inv_mul_cancel (nonzero j (by omega))
        grind
      rw [e] at q
      exact ih (by omega) x q hz
  have hsur : ∀ j ≤ n, ∀ y, W j y → ∃ x, W j x ∧ f x = y := by
    intro j
    induction j with
    | zero => intro _ y hy; rw [h.empty y hy]; exact ⟨zero,(h.space 0).zero,lin.zero⟩
    | succ j ih =>
      intro hj y hy
      let x := scale ((a (j+1))⁻¹) y
      have hx : W (j+1) x := (h.space _).mul _ hy
      have e : scale (a (j+1)) x = y := by
        funext i; unfold x scale
        rw [←mul_assoc,Field.mul_inv_cancel (nonzero j (by omega)),one_mul]
      have err := layer h a last (by omega) hx
      change W j (minus (f x) (scale (a (j+1)) x)) at err
      rw [e] at err
      obtain ⟨z,hz,hz'⟩ := ih (by omega) _ err
      refine ⟨minus x z,(h.space _).sub hx (h.nested (Nat.le_succ j) hz),?_⟩
      rw [lin.sub,hz']
      funext i; simp only [minus]; grind
  constructor
  · intro x y he
    change f x = f y at he
    have hz : f (minus x y) = zero := by
      rw [lin.sub,he]; funext i; simp only [minus,zero]; grind
    have e := hker n (Nat.le_refl _) (minus x y) (h.full _) hz
    funext i
    have q := congrFun e i
    simp only [minus,zero] at q; grind
  · intro y
    obtain ⟨x,_,e⟩ := hsur n (Nat.le_refl _) y (h.full _)
    exact ⟨x,e⟩

/-- The order module acts through arbitrary linear operators. Neither
mutual commutation of the P_i nor an orthogonal decomposition is assumed. -/
theorem commute {g : V K ι → V K ι} (lin : Linear g)
    (retracts : ∀ i x, g (P i x) = P i (g x)) (a : Nat → K) (m : Nat) (x : V K ι) :
    g (accum P a x m) = accum P a (g x) m := by
  induction m with
  | zero => exact lin.zero
  | succ m ih => rw [accum,lin.add,lin.mul,retracts,ih,accum]

#print axioms partial_layer
#print axioms layer
#print axioms bijective
#print axioms commute
end SFTDimension.OrderGraph.Normalization
