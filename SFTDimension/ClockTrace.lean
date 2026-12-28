import Std

/-! One weighted trace on the original (possibly singular) rational clock.
The arguments only need elementwise nilpotence. They do not use a
classification of algebras or a nilpotence theorem for ideals. -/
namespace SFTDimension.ClockTrace
open Lean.Grind Semiring
variable {C B K : Type} [Ring C] [Ring B] [Zero K]

def Nil (u : C) := ∃ k : Nat, u^k = 0

def RegularPowers (C : Type) [Ring C] :=
  ∀ u : C, ∃ (k : Nat) (z : C), u^(k+1)*z*u^(k+1) = u^(k+1)

structure Detect (tr : C → K) : Prop where
  idempotent : ∀ e, e*e=e → tr e=0 → e=0
  nil : ∀ e, Nil e → tr e=0
  cycle : ∀ x y, tr (x*y)=tr (y*x)

def Null (tr : C → K) (T x : C) := ∀ y, tr (T*x*y) = 0

variable {tr : C → K} {T x : C}

theorem Null.right (h : Null tr T x) (a : C) : Null tr T (x*a) := by
  intro y
  simpa only [mul_assoc] using h (a*y)

theorem Null.left (h : Null tr T x) (a : C) (cyc : Detect tr)
    (cen : ∀ z, T*z = z*T) : Null tr T (a*x) := by
  intro y
  rw [←mul_assoc,cen, mul_assoc,mul_assoc,cyc.cycle]
  simpa only [mul_assoc] using h (y*a)

theorem detect_nil (reg : RegularPowers C) (t : Detect tr) (u : C)
    (h : ∀ v, tr (u*v) = 0) : Nil u := by
  obtain ⟨k,z,eq⟩ := reg u
  have ht : tr (u^(k+1)*z) = 0 := by
    rw [Nat.add_comm k 1,pow_add,pow_succ,pow_zero,one_mul,mul_assoc]
    exact h _
  have id : (u^(k+1)*z)*(u^(k+1)*z) = u^(k+1)*z := by rw [←mul_assoc,eq]
  rw [t.idempotent _ id ht,zero_mul] at eq
  exact ⟨k+1,eq.symm⟩

theorem null_iff (reg : RegularPowers C) (t : Detect tr) :
    Null tr T x ↔ ∀ y, Nil (T*x*y) := by
  constructor
  · intro h y
    apply detect_nil reg t
    intro v
    rw [mul_assoc]
    exact h _
  · exact fun h y => t.nil _ (h y)

theorem Null.nilTime (h : Null tr T x) (reg : RegularPowers C) (t : Detect tr) :
    Nil (T*x) := detect_nil reg t _ h

theorem move_power (u v : C) (comm : u*v=v*u) (n : Nat) : u^n*v=v*u^n := by
  induction n with
  | zero => rw [pow_zero,mul_one,one_mul]
  | succ n ih => rw [pow_succ,mul_assoc,comm,←mul_assoc,ih,mul_assoc]

theorem prod_power (u v : C) (comm : u*v=v*u) (n : Nat) :
    (u*v)^n=u^n*v^n := by
  induction n with
  | zero => rw [pow_zero,pow_zero,pow_zero,mul_one]
  | succ n ih =>
    rw [pow_succ,ih,pow_succ,pow_succ,mul_assoc,←mul_assoc (v^n),
      move_power v u comm.symm,←mul_assoc,←mul_assoc,mul_assoc (u^n*u)]

theorem power_mul (u : C) (m n : Nat) : u^(m*n) = (u^m)^n := by
  induction n with
  | zero => rw [Nat.mul_zero,pow_zero,pow_zero]
  | succ n ih => rw [Nat.mul_succ,pow_add,ih,pow_succ]

theorem transfer (cen : T*x=x*T) (k : Nat) (h : Nil (T*x^k)) : Nil (T*x) := by
  obtain ⟨n,hn⟩ := h
  rw [prod_power T (x^k) (move_power x T cen.symm k).symm,←power_mul] at hn
  refine ⟨k*n+n,?_⟩
  rw [prod_power T x cen,pow_add,pow_add,mul_assoc,←mul_assoc (T^n),hn,
    zero_mul,mul_zero]

theorem saturated (reg : RegularPowers C) (t : Detect tr) (cen : ∀ z, T*z=z*T) :
    Null tr T (T*x) ↔ Null tr T x := by
  refine ⟨fun h y => ?_,fun h => h.left _ t cen⟩
  have z := (null_iff reg t).mp h y
  have eq : T*(T*x)*y=T*(T*(x*y)) := by simp only [mul_assoc]
  rw [eq] at z
  have p : Nil ((x*y)*T^2) := by
    rw [←move_power T (x*y) (cen _) 2,show T^2=T*T by rw [pow_succ,pow_succ,pow_zero,one_mul],
      mul_assoc]
    exact z
  have s := transfer (cen (x*y)).symm 2 p
  rw [←cen (x*y),←mul_assoc] at s
  exact t.nil _ s

/-- A quotient may be specified directly by a row map and a proof that
its zero fibre is the weighted trace kernel. -/
structure Image (tr : C → K) (T : C) (f : C → B) : Prop where
  mul : ∀ a b, f (a*b) = f a * f b
  one : f 1 = 1
  onto : ∀ b, ∃ a, f a = b
  ker : ∀ a, f a = 0 ↔ Null tr T a

namespace Image
variable {f : C → B} (I : Image tr T f)
include I

theorem power (a : C) (n : Nat) : f (a^n) = (f a)^n := by
  induction n with
  | zero => rw [pow_zero,pow_zero,I.one]
  | succ n ih => rw [pow_succ,pow_succ,I.mul,ih]

theorem regular (reg : RegularPowers C) : RegularPowers B := by
  intro b
  obtain ⟨a,rfl⟩ := I.onto b
  obtain ⟨k,z,h⟩ := reg a
  exact ⟨k,f z,by rw [←I.power,←I.mul,←I.mul,h]⟩

theorem clock (reg : RegularPowers C) (t : Detect tr) (cen : ∀ z, T*z=z*T)
    (b : B) : f T*b=0 ↔ b=0 := by
  obtain ⟨a,rfl⟩ := I.onto b
  rw [←I.mul,I.ker,I.ker,saturated reg t cen]

/-- Apply with the regular trace on B. No uniform ideal exponent. -/
theorem nondegenerate (reg : RegularPowers C) (t : Detect tr) (cen : ∀ z, T*z=z*T)
    {K' : Type} [Zero K'] {τ : B → K'} (d : Detect τ) (b : B)
    (h : ∀ c, τ (b*c)=0) : b=0 := by
  obtain ⟨a,rfl⟩ := I.onto b
  apply (I.ker _).mpr
  intro y
  have hh : ∀ v, τ (f (a*y)*v)=0 := by
    intro v
    rw [I.mul,mul_assoc]
    exact h _
  obtain ⟨k,hk⟩ := detect_nil (I.regular reg) d _ hh
  rw [←I.power,I.ker] at hk
  rw [mul_assoc]
  exact t.nil _ (transfer (cen _) k (hk.nilTime reg t))

end Image

/-- Only numerators in the integral order need a nilpotence proof.
Multiplication by any commuting denominator inverse preserves it. -/
theorem delayed_nil {D : Type} [Ring D] (reg : RegularPowers C) (t : Detect tr)
    (h : Null tr T x) (read : C → D)
    (power : ∀ n : Nat, read ((T*x)^n) = (read (T*x))^n)
    (zero : read 0 = 0) (b : D) (comm : b*read (T*x)=read (T*x)*b) :
    Nil (b*read (T*x)) := by
  obtain ⟨n,hn⟩ := h.nilTime reg t
  exact ⟨n,by rw [prod_power _ _ comm,←power,hn,zero,mul_zero]⟩

end SFTDimension.ClockTrace
