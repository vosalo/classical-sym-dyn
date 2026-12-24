import SFTDimension.FilteredRadicalDensity

/-!
Derive the finite denominator and ordinary lattice inputs of the density
theorem from endomorphisms acting on a stationary module.

The underlying additive group V may be the rational space itself. The
ordinary lattice D is given by an additive subgroup and a finite list
spanning it. M is defined by a union over all delays. The proof clears
a common denominator on D, separately for each actual endomorphism.
-/
namespace SFTDimension.FilteredRadical
open Lean.Grind LayerSymbol

variable {E V : Type} [Ring E] [IntModule V]

/-- Endomorphisms acting on the ambient additive group. The action
is allowed to have a kernel. -/
structure Stationary (E V : Type) [Ring E] [IntModule V] where
  act : E → V → V
  one : ∀ v, act 1 v = v
  mul : ∀ a b v, act (a*b) v = act a (act b v)
  plus : ∀ a u v, act a (u+v) = act a u + act a v
  scale : ∀ a (n : Int) v, act a (n • v) = n • act a v
  c : E
  D : V → Prop
  zero : D 0
  add : ∀ {u v}, D u → D v → D (u+v)
  linear : ∀ (n : Int) {v}, D v → D (n • v)
  forward : ∀ {v}, D v → D (act c v)
  basis : List V
  inside : ∀ v ∈ basis, D v
  span : ∀ (Q : V → Prop), Q 0 → (∀ u v, Q u → Q v → Q (u+v)) →
    (∀ (n : Int) v, Q v → Q (n • v)) → (∀ v ∈ basis, Q v) → ∀ v, D v → Q v

namespace Stationary

variable (A : Stationary E V)

def M (v : V) := ∃ n : Nat, A.D (A.act (A.c^n) v)
def Preserves (P : V → Prop) (x : E) := ∀ v, P v → P (A.act x v)

theorem later {v : V} {n k : Nat} (h : A.D (A.act (A.c^n) v)) (hn : n ≤ k) :
    A.D (A.act (A.c^k) v) := by
  induction hn with
  | refl => exact h
  | @step k _ ih =>
    rw [Nat.succ_eq_add_one,Nat.add_comm k 1,Semiring.pow_add,Semiring.pow_succ,Semiring.pow_zero,
      Semiring.one_mul,A.mul]
    exact A.forward ih

theorem enter {v : V} (h : A.D v) : A.M v :=
  ⟨0,by rw [Semiring.pow_zero,A.one]; exact h⟩

/-- A common power works on each finite family, with no bound assumed
in advance on any of its individual denominators. -/
theorem clear_list (x : E) (hx : A.Preserves A.M x) (l : List V)
    (hl : ∀ v ∈ l, A.D v) :
    ∃ n : Nat, ∀ v ∈ l, A.D (A.act (A.c^n) (A.act x v)) := by
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons u us ih =>
    obtain ⟨k,hk⟩ := hx u (A.enter (hl u (by simp)))
    obtain ⟨m,hm⟩ := ih (fun v hv => hl v (List.mem_cons_of_mem u hv))
    refine ⟨k+m,?_⟩
    intro v hv
    rcases List.mem_cons.mp hv with rfl|e
    · exact A.later hk (by omega)
    exact A.later (hm v e) (by omega)

theorem clear (x : E) (hx : A.Preserves A.M x) :
    ∃ n : Nat, A.Preserves A.D (A.c^n*x) := by
  obtain ⟨n,h⟩ := A.clear_list x hx A.basis A.inside
  refine ⟨n,A.span (fun v => A.D (A.act (A.c^n*x) v)) ?_ ?_ ?_ ?_⟩
  · have z := A.scale (A.c^n*x) 0 0
    rw [IntModule.zero_zsmul,IntModule.zero_zsmul] at z
    dsimp; rw [z]; exact A.zero
  · intro u v hu hv
    rw [A.plus]; exact A.add hu hv
  · intro k v hv
    rw [A.scale]; exact A.linear k hv
  · intro v hv
    rw [A.mul]; exact h v hv

/-- The converse uses commutation with time. -/
theorem stationary_iff (x : E) (comm : x*A.c=A.c*x) :
    A.Preserves A.M x ↔ ∃ n : Nat, A.Preserves A.D (A.c^n*x) := by
  refine ⟨A.clear x,?_⟩
  rintro ⟨n,h⟩ v ⟨m,hm⟩
  have move : x*A.c^m=A.c^m*x := by
    clear hm
    induction m with
    | zero => rw [Semiring.pow_zero,Semiring.mul_one,Semiring.one_mul]
    | succ k ih =>
      rw [Semiring.pow_succ,←Semiring.mul_assoc,ih,Semiring.mul_assoc,comm,←Semiring.mul_assoc]
  refine ⟨n+m,?_⟩
  have e := h _ hm
  rw [←A.mul,Semiring.mul_assoc,move,←Semiring.mul_assoc,←Semiring.pow_add,A.mul] at e
  exact e

/-- Given an ordinary spanning list of the ideal on D, derive all the
localization hypotheses used in the residue theorem. -/
def lattice (I : Ideal E) (bs : List E)
    (endo : ∀ x, I.mem x → A.Preserves A.M x)
    (inside : ∀ x ∈ bs, I.mem x)
    (coords : ∀ x, Linear bs x ↔ I.mem x ∧ A.Preserves A.D x) :
    Lattice I A.c where
  basis := bs
  inside := inside
  stable := by
    intro x h
    obtain ⟨a,b⟩ := (coords _).mp h
    exact (coords _).mpr ⟨I.left _ a,fun v hv => by rw [A.mul]; exact A.forward (b v hv)⟩
  clear := by
    intro x h
    obtain ⟨n,e⟩ := A.clear x (endo x h)
    exact ⟨n,(coords _).mpr ⟨I.left _ h,e⟩⟩

/-- Finite-denominator theorem on a stationary module, for every
modulus, including those sharing primes with time. -/
theorem denominator (I : Ideal E) (bs : List E)
    (endo : ∀ x, I.mem x → A.Preserves A.M x)
    (inside : ∀ x ∈ bs, I.mem x)
    (coords : ∀ x, Linear bs x ↔ I.mem x ∧ A.Preserves A.D x)
    {d : E} (dc : d*A.c = 1) {m : Nat} (hm : 0 < m) {x : E} (hx : I.mem x) :
    ∃ y z, I.mem y ∧ A.Preserves A.D y ∧ I.mem z ∧ x=y+(m:Int) • z := by
  obtain ⟨y,z,hy,hz,e⟩ := (A.lattice I bs endo inside coords).onto dc hm hx
  obtain ⟨i,p⟩ := (coords y).mp hy
  exact ⟨y,z,i,p,hz,e⟩

end Stationary
end SFTDimension.FilteredRadical
