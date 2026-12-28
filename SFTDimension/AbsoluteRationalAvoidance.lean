import SFTDimension.AbsolutePolynomialPrime

/-! Integer-parameter avoidance of finitely many prime polynomial
divisors over Q. The parameter is an ordinary nonnegative integer,
not an arbitrary rational-polynomial coefficient. -/
namespace SFTDimension.AbsoluteRationalAvoidance
open Lean.Grind Semiring Std
open AbsolutePolynomialRing AbsolutePolynomialEuclid AbsolutePolynomialPrime
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false

theorem const_sub {F : Type} [CommRing F] (a b : F) :
    const (a-b)=const a-const b := by
  apply ext; intro n
  by_cases e : n=0 <;> simp [coeff_const,e,Ring.sub_eq_add_neg,AddCommGroup.neg_zero,Semiring.add_zero]

theorem const_unit {F : Type} [Field F] {a : F} (h : a≠0) :
    const a*const a⁻¹=1 := by rw [←const_mul,Field.mul_inv_cancel h]; rfl

theorem factor_dvd_of_mem (l : List (P Rat)) (f u : P Rat)
    (hf : f=u*prod l) {q : P Rat} (h : q∈l) :
    Dvd q f := by rw [hf]; exact (dvd_prod_of_mem h).mul_left u

/-- After absorbing the original Bezout remainder into h, two different
integer parameters cannot be bad at the same prime. -/
theorem one_bad (f g h x y p : P Rat) (hu : f*x+g*y+h=1)
    (pp : Prime p) (pf : Dvd p f) {m n : Nat}
    (hm : Dvd p (g+const (m:Rat)*h)) (hn : Dvd p (g+const (n:Rat)*h)) :
    m=n := by
  by_cases eq : m=n
  · exact eq
  · exfalso
    have d := hm.sub hn
    have e : (g+const (m:Rat)*h)-(g+const (n:Rat)*h)=const ((m:Rat)-(n:Rat))*h := by
      rw [const_sub]; grind
    rw [e] at d
    have nz : (m:Rat)-(n:Rat)≠0 := by
      intro z
      have q : (m:Rat)=(n:Rat) := by grind
      exact eq (Rat.natCast_inj.mp q)
    have d' := d.mul_left (const (((m:Rat)-(n:Rat))⁻¹))
    have inv := const_unit nz
    have el : const (((m:Rat)-(n:Rat))⁻¹) * (const ((m:Rat)-(n:Rat))*h)=h := by grind
    rw [el] at d'
    have gd := hm.sub (d'.mul_left (const (m:Rat)))
    have eg : g+const (m:Rat)*h - const (m:Rat)*h = g := by grind
    rw [eg] at gd
    apply pp.not_dvd_one
    rw [←hu]
    exact ((pf.mul_right x).add (gd.mul_right y)).add d'

theorem eventually_avoid (f g h x y : P Rat) (hu : f*x+g*y+h=1)
    (l : List (P Rat)) (pl : ∀ p∈l,Prime p ∧ Dvd p f) :
    ∃ B : Nat,∀ n≥B,∀ p∈l,¬Dvd p (g+const (n:Rat)*h) := by
  classical
  induction l with
  | nil => exact ⟨0,fun _ _ _ e=>False.elim (List.not_mem_nil e)⟩
  | cons p l ih =>
    obtain ⟨pp,pf⟩ := pl p (by simp)
    obtain ⟨B,hB⟩ := ih (fun q hq=>pl q (by simp [hq]))
    by_cases bad : ∃ n : Nat,Dvd p (g+const (n:Rat)*h)
    · obtain ⟨m,hm⟩:=bad
      refine ⟨max B (m+1),?_⟩
      intro n hn q hq qbad
      rw [List.mem_cons] at hq
      rcases hq with eq|hq
      · subst q
        have en := one_bad f g h x y p hu pp pf hm qbad
        omega
      · exact hB n (by omega) q hq qbad
    · refine ⟨B,?_⟩
      intro n hn q hq qbad
      rw [List.mem_cons] at hq
      rcases hq with eq|hq
      · subst q
        exact bad ⟨n,qbad⟩
      · exact hB n hn q hq qbad

theorem rational_avoidance (f g h x y : P Rat) (fn : f≠0)
    (hu : f*x+g*y+h=1) :
    ∃ n : Nat,Bezout f (g+const (n:Rat)*h) := by
  obtain ⟨l,u,v,huv,hf,hp⟩ := factorization fn
  obtain ⟨B,hB⟩ := eventually_avoid f g h x y hu l (fun p h=>⟨hp p h,factor_dvd_of_mem l f u hf h⟩)
  refine ⟨B,?_⟩
  apply bezout_of_no_prime _ _ (Or.inl fn)
  intro p pp pf pg
  obtain ⟨q,hq,pq⟩:=prime_in_factorization pp pf huv hf
  exact hB B (Nat.le_refl _) q hq ((pp.associate (hp q hq) pq).trans pg)

#print axioms rational_avoidance
end SFTDimension.AbsoluteRationalAvoidance
