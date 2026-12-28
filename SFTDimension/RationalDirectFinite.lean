import SFTDimension.OrderGraphNormalization

/-! 2026-12-26.
Finite-coordinate linear direct finiteness by induction on the number
of coordinates, using an explicit pivot swap and quotient by the first
image column. Avoids determinant identities/Mathlib rank machinery.
This supplies the mathematical direct-finiteness condition used in
GraphFibreOperations once the ambient matrix ring is instantiated. -/
namespace SFTDimension.OrderGraph.Normalization
open Lean.Grind Semiring
variable {K : Type} [Field K]

private theorem lin_comp {α β γ : Type} {f : V K β→V K γ} {g : V K α→V K β}
    (hf : ∀ x y, f (plus x y)=plus (f x) (f y))
    (mf : ∀ a x, f (scale a x)=scale a (f x))
    (hg : ∀ x y, g (plus x y)=plus (g x) (g y))
    (mg : ∀ a x, g (scale a x)=scale a (g x)) :
    (∀ x y, f (g (plus x y))=plus (f (g x)) (f (g y))) ∧
    (∀ a x, f (g (scale a x))=scale a (f (g x))) := by
  constructor
  · intro x y; rw [hg,hf]
  · intro a x; rw [mg,mf]

private def swap {n : Nat} (i j : Fin (n+1)) : Fin (n+1) :=
  if j=0 then i else if j=i then 0 else j

private theorem swap_twice {n : Nat} (i j : Fin (n+1)) : swap i (swap i j)=j := by
  by_cases a : j=0 <;> by_cases b : j=i <;> by_cases c : i=0 <;> simp_all [swap]

private def P {n : Nat} (i : Fin (n+1)) (x : V K (Fin (n+1))) : V K (Fin (n+1)) :=
  fun j=>x (swap i j)

private theorem P_linear {n : Nat} (i : Fin (n+1)) : Linear (P (K:=K) i) :=
  ⟨fun _ _=>rfl,fun _ _=>rfl⟩

omit [Field K] in
private theorem P_inj {n : Nat} (i : Fin (n+1)) : Function.Injective (P (K:=K) i) := by
  intro x y eq
  funext j
  have t := congrFun eq (swap i j)
  simpa only [P,swap_twice] using t

omit [Field K] in
private theorem P_surj {n : Nat} (i : Fin (n+1)) : Function.Surjective (P (K:=K) i) := by
  intro x
  refine ⟨P i x,?_⟩
  funext j; simp only [P,swap_twice]

private def pad {n : Nat} (x : V K (Fin n)) : V K (Fin (n+1)) := Fin.cases 0 x
private def head (n : Nat) : V K (Fin (n+1)) := Fin.cases 1 (fun _=>0)

private theorem pad_add {n : Nat} (x y : V K (Fin n)) : pad (plus x y)=plus (pad x) (pad y) := by
  funext j; cases j using Fin.cases <;> simp [pad,plus] <;> grind
private theorem pad_mul {n : Nat} (a : K) (x : V K (Fin n)) : pad (scale a x)=scale a (pad x) := by
  funext j; cases j using Fin.cases <;> simp [pad,scale] <;> grind
private theorem pad_zero (n : Nat) : pad (zero : V K (Fin n))=zero := by
  funext j; cases j using Fin.cases <;> rfl

/-- Quotient coordinates killing a column f with nonzero first entry. -/
private def quotientCol {n : Nat} (f z : V K (Fin (n+1))) : V K (Fin n) :=
  fun i=>z i.succ-(z 0*(f 0)⁻¹)*f i.succ

private theorem quotient_add {n : Nat} (f x y : V K (Fin (n+1))) :
    quotientCol f (plus x y)=plus (quotientCol f x) (quotientCol f y) := by
  funext j; simp only [quotientCol,plus]; grind
private theorem quotient_mul {n : Nat} (f : V K (Fin (n+1))) (a : K) (x : V K (Fin (n+1))) :
    quotientCol f (scale a x)=scale a (quotientCol f x) := by
  funext j; simp only [quotientCol,scale]; grind
private theorem quotient_sub {n : Nat} (f x y : V K (Fin (n+1))) :
    quotientCol f (minus x y)=minus (quotientCol f x) (quotientCol f y) := by
  funext j; simp only [quotientCol,minus]; grind

private theorem kernel_col {n : Nat} {f z : V K (Fin (n+1))} (nz : f 0≠0)
    (h : quotientCol f z=zero) : z=scale (z 0*(f 0)⁻¹) f := by
  funext j
  cases j using Fin.cases with
  | zero =>
    change z 0=(z 0*(f 0)⁻¹)*f 0
    rw [mul_assoc,Field.inv_mul_cancel nz,mul_one]
  | succ j =>
    have t := congrFun h j
    simp only [quotientCol,zero] at t
    simp only [scale]; grind

/-- Finite dimensional injectivity implies surjectivity, with a direct
induction that handles zero rank and requires only field arithmetic. -/
theorem finite_linear_surj (n : Nat) (F : V K (Fin n)→V K (Fin n))
    (lin : Linear F) (inj : Function.Injective F) : Function.Surjective F := by
  induction n with
  | zero => intro y; exact ⟨zero,funext (fun i=>Fin.elim0 i)⟩
  | succ n ih =>
    classical
    have ne : F (head n)≠zero := by
      intro e
      have z := inj (e.trans lin.zero.symm)
      have t := congrFun z 0
      change (1:K)=0 at t
      grind
    have ex : ∃ i : Fin (n+1), F (head n) i≠0 := by
      apply Classical.byContradiction; intro e
      apply ne
      funext i; apply Classical.byContradiction; intro hi; exact e ⟨i,hi⟩
    obtain ⟨i,hi⟩ := ex
    let W := fun x=>P i (F x)
    have Wlin : Linear W := by
      constructor
      · intro x y; unfold W; rw [lin.add,(P_linear i).add]
      · intro a x; unfold W; rw [lin.mul,(P_linear i).mul]
    have Winj : Function.Injective W := fun _ _ e=>inj (P_inj i e)
    let f := W (head n)
    have nz : f 0≠0 := by simpa [f,W,P,swap] using hi
    let G := fun (x : V K (Fin n))=>quotientCol f (W (pad x))
    have Glin : Linear G := by
      constructor
      · intro x y; unfold G; rw [pad_add,Wlin.add,quotient_add]
      · intro a x; unfold G; rw [pad_mul,Wlin.mul,quotient_mul]
    have Ginj : Function.Injective G := by
      intro x y eq
      have e : G (minus x y)=zero := by rw [Glin.sub,eq]; funext k; simp only [minus,zero]; grind
      have z := kernel_col nz e
      let a := W (pad (minus x y)) 0*(f 0)⁻¹
      have p : W (pad (minus x y))=W (scale a (head n)) := by rw [Wlin.mul]; exact z
      have w := Winj p
      funext k
      have t := congrFun w k.succ
      change x k-y k=a*0 at t
      grind
    have sur := ih G Glin Ginj
    intro y
    let z := P i y
    obtain ⟨x,hx⟩ := sur (quotientCol f z)
    have ez : quotientCol f (minus z (W (pad x)))=zero := by
      rw [quotient_sub,show quotientCol f (W (pad x))=quotientCol f z from hx]
      funext j; simp only [minus,zero]; grind
    let a := (minus z (W (pad x))) 0*(f 0)⁻¹
    refine ⟨plus (pad x) (scale a (head n)),?_⟩
    apply P_inj i
    change W (plus (pad x) (scale a (head n)))=z
    rw [Wlin.add,Wlin.mul]
    have k : minus z (W (pad x))=scale a f := kernel_col nz ez
    rw [←k]
    funext j; simp only [plus,minus]; grind

/-- A one-sided inverse between equal-rank rational coordinate spaces
is necessarily two-sided. The maps may be computable; the proof uses
classical existence of a nonzero pivot only. -/
theorem finite_linear_inverse {n : Nat} {F G : V K (Fin n)→V K (Fin n)}
    (lin : Linear F) (h : ∀ x, G (F x)=x) : ∀ x, F (G x)=x := by
  have inj : Function.Injective F := fun _ _ e=>(h _).symm.trans ((congrArg G e).trans (h _))
  intro x
  obtain ⟨z,rfl⟩ := finite_linear_surj n F lin inj x
  rw [h]

#print axioms finite_linear_surj
#print axioms finite_linear_inverse
end SFTDimension.OrderGraph.Normalization
