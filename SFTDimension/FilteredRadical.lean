import SFTDimension.LayerSymbol

/-!
The finite-denominator argument of §4 of *Filtered isomorphisms*.

The ambient ring need not be commutative. In the intended application it
is the ring of filtered endomorphisms of the stationary module, and the
ideal is the intersection with a power of the rational radical. The
ordinary lattice has a finite integral spanning list. Arbitrarily large
negative powers of time are allowed, with no uniform bound on denominators.
-/

namespace SFTDimension.FilteredRadical

/-- An orbit in a finite list has a repeated term. No decidable equality
on the ambient type, or effective equality on a quotient, is needed. -/
theorem repeats {X : Type} (l : List X) (f : Nat → X) (hf : ∀ n, f n ∈ l) :
    ∃ i j, i < j ∧ f i = f j := by
  induction l generalizing f with
  | nil => simp at hf
  | cons a l ih =>
    by_cases h : ∃ k, f k = a
    · obtain ⟨k,hk⟩ := h
      by_cases h' : ∃ n, f (k+1+n) = a
      · obtain ⟨n,hn⟩ := h'
        exact ⟨k,k+1+n,by omega,hk.trans hn.symm⟩
      obtain ⟨i,j,e,b⟩ := ih (fun n => f (k+1+n)) (by
        intro n
        exact (List.mem_cons.mp (hf _)).resolve_left (fun hn => h' ⟨n,hn⟩))
      exact ⟨k+1+i,k+1+j,by omega,b⟩
    exact ih f fun n => (List.mem_cons.mp (hf n)).resolve_left (fun hn => h ⟨n,hn⟩)

section Exponent
open LayerSymbol LayerSymbol.Laws
variable {G : Type} [Mul G] [One G] [Inv G] [Laws G]

theorem finiteOrder (l : List G) (all : ∀ g, g ∈ l) (x : G) :
    ∃ m : Nat, 0 < m ∧ power x m = 1 := by
  obtain ⟨i,j,h,e⟩ := repeats l (power x) (fun _ => all _)
  refine ⟨j-i,by omega,?_⟩
  apply cancel (c:=power x i)
  rw [←power_add,Nat.sub_add_cancel (by omega),one_mul,e]

theorem orderMultiple {x : G} {m : Nat} (h : power x m = 1) (k : Nat) :
    power x (m*k) = 1 := by
  induction k with
  | zero => rw [Nat.mul_zero,power]
  | succ k ih => rw [Nat.mul_succ,power_add,ih,h,one_mul]

theorem finiteExponent (l : List G) (all : ∀ g, g ∈ l) :
    ∃ m : Nat, 0 < m ∧ ∀ g : G, power g m = 1 := by
  suffices ∀ xs : List G, ∃ m : Nat, 0 < m ∧ ∀ g ∈ xs, power g m = 1 by
    obtain ⟨m,hm,e⟩ := this l
    exact ⟨m,hm,fun g => e g (all g)⟩
  intro xs
  induction xs with
  | nil => exact ⟨1,by omega,by simp⟩
  | cons x xs ih =>
    obtain ⟨m,hm,e⟩ := ih
    obtain ⟨n,hn,f⟩ := finiteOrder l all x
    refine ⟨m*n,Nat.mul_pos hm hn,?_⟩
    intro g hg
    rcases List.mem_cons.mp hg with rfl|a
    · rw [Nat.mul_comm]; exact orderMultiple f m
    exact orderMultiple (e g a) n
end Exponent

open Lean.Grind
variable {E : Type} [Ring E]

/-- Two-sided ideal in the actual endomorphism ring. -/
structure Ideal (E : Type) [Ring E] where
  mem : E → Prop
  zero : mem 0
  add : ∀ {x y}, mem x → mem y → mem (x+y)
  left : ∀ (a) {x}, mem x → mem (a*x)
  right : ∀ {x}, mem x → ∀ a, mem (x*a)

namespace Ideal

variable {I : Ideal E} {x y : E}

theorem neg (h : I.mem x) : I.mem (-x) := by
  rw [show -x = (-1)*x by grind]; exact I.left _ h

theorem sub (h : I.mem x) (g : I.mem y) : I.mem (x-y) := by
  rw [Ring.sub_eq_add_neg]
  exact I.add h (neg g)

theorem scale (k : Int) (h : I.mem x) : I.mem (k • x) := by
  rw [Ring.zsmul_eq_intCast_mul]
  exact I.left _ h

end Ideal

/-- Integral coordinates in a finite list of ordinary generators. -/
def Linear : List E → E → Prop
  | [], x => x = 0
  | b::bs, x => ∃ (k : Int) (y : E), Linear bs y ∧ x = k • b + y

def residues (m : Nat) : List E → List E
  | [] => [0]
  | b::bs => (List.range m).flatMap fun (k : Nat) => (residues m bs).map fun y => (k:Int) • b + y

theorem reduce {m : Nat} (hm : 0 < m) {I : Ideal E} {bs : List E}
    (inside : ∀ b ∈ bs, I.mem b) {x : E} (h : Linear bs x) :
    ∃ r ∈ residues m bs, ∃ z, I.mem z ∧ x = r + (m:Int) • z := by
  induction bs generalizing x with
  | nil =>
    change x=0 at h
    exact ⟨0,by simp [residues],0,I.zero,by rw [h,IntModule.zsmul_zero]; grind⟩
  | cons b bs ih =>
    obtain ⟨k,y,hy,rfl⟩ := h
    obtain ⟨r,hr,z,hz,e⟩ := ih (fun a ha => inside a (List.mem_cons_of_mem _ ha)) hy
    let l := k % (m:Int)
    have h₀ : 0 ≤ l := Int.emod_nonneg _ (by omega)
    have h₁ : l < (m:Int) := Int.emod_lt_of_pos _ (by omega)
    refine ⟨l • b + r,?_,(k / (m:Int)) • b + z, I.add
      (Ideal.scale _ (inside b (by simp))) hz,?_⟩
    · apply List.mem_flatMap.mpr
      refine ⟨l.toNat,List.mem_range.mpr (by omega),List.mem_map.mpr ⟨r,hr,?_⟩⟩
      rw [Int.toNat_of_nonneg h₀]
    · have eq := congrArg (fun u : Int => u • b) (Int.emod_add_mul_ediv k (m:Int))
      simp only [IntModule.add_zsmul,IntModule.mul_zsmul] at eq
      rw [IntModule.zsmul_add,e]
      unfold l
      grind

/-- Localization under left multiplication by the time unit c. -/
structure Lattice (I : Ideal E) (c : E) where
  basis : List E
  inside : ∀ b ∈ basis, I.mem b
  stable : ∀ {x}, Linear basis x → Linear basis (c*x)
  clear : ∀ {x}, I.mem x → ∃ n : Nat, Linear basis (c^n*x)

variable {I : Ideal E} {c d x : E}

theorem Lattice.later (L : Lattice I c) {n : Nat} (h : Linear L.basis (c^n*x))
    (k : Nat) : Linear L.basis (c^(n+k)*x) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [show n+(k+1) = 1+(n+k) by omega,Semiring.pow_add,Semiring.pow_succ,
      Semiring.pow_zero,Semiring.one_mul,Semiring.mul_assoc]
    exact L.stable ih

theorem pow_cancel (dc : d*c=1) (n : Nat) : d^n * c^n = 1 := by
  induction n with
  | zero => rw [Semiring.pow_zero,Semiring.pow_zero,Semiring.one_mul]
  | succ n ih =>
    rw [Semiring.pow_succ, Nat.add_comm n 1,Semiring.pow_add,
      Semiring.pow_succ,Semiring.pow_zero,Semiring.one_mul]
    rw [Semiring.mul_assoc,←Semiring.mul_assoc d,dc,Semiring.one_mul,ih]

/-- Every residue of the localized ideal has an ordinary representative.
Sample the forward orbit at stride n+1, where n clears the given element.
Two equal residues then give a time difference large enough to clear it.
There is no uniform n, and no finiteness assumption on the localization. -/
theorem Lattice.onto (L : Lattice I c) (dc : d*c = 1) {m : Nat} (hm : 0 < m)
    (hx : I.mem x) : ∃ y z, Linear L.basis y ∧ I.mem z ∧ x = y + (m:Int) • z := by
  obtain ⟨n,hn⟩ := L.clear hx
  let t (i : Nat) := n+(n+1)*i
  have rep (i : Nat) := reduce hm L.inside (L.later hn ((n+1)*i))
  let f (i : Nat) := Classical.choose (rep i)
  have spec (i : Nat) : f i ∈ residues m L.basis ∧
      ∃ z, I.mem z ∧ c^(t i)*x = f i + (m:Int) • z := Classical.choose_spec (rep i)
  obtain ⟨i,j,lt,e⟩ := repeats _ f (fun k => (spec k).1)
  obtain ⟨u,hu,eu⟩ := (spec i).2
  obtain ⟨v,hv,ev⟩ := (spec j).2
  have bound : t i + n ≤ t j := by
    have := Nat.mul_le_mul_left (n+1) (show i+1 ≤ j by omega)
    rw [Nat.mul_succ] at this
    unfold t; omega
  let p := t j - t i
  have eq : c^(t i)*x = c^(t i)*(c^p*x) + (m:Int) • (u-v) := by
    rw [←Semiring.mul_assoc,←Semiring.pow_add,show t i+p=t j by unfold p; omega,
      eu,ev,e,Ring.sub_eq_add_neg,IntModule.zsmul_add,IntModule.zsmul_neg]
    grind
  refine ⟨c^p*x,d^(t i)*(u-v),?_,I.left _ (Ideal.sub hu hv),?_⟩
  · have := L.later hn (p-n)
    rw [show n+(p-n)=p by unfold p; omega] at this
    exact this
  have fwd := congrArg (fun a => d^(t i)*a) eq
  simp only [Semiring.left_distrib,←Semiring.mul_assoc,pow_cancel dc,Semiring.one_mul] at fwd
  rw [Ring.zsmul_eq_intCast_mul,Ring.intCast_mul_left_comm,←Ring.zsmul_eq_intCast_mul] at fwd
  exact fwd

end SFTDimension.FilteredRadical
