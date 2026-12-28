import SFTDimension.AbsolutePolynomialEuclid

/-! Factorization and avoidance lemmas over a general field. Divisibility
and Bezout identities have finite polynomial witnesses throughout. -/
namespace SFTDimension.AbsolutePolynomialPrime
open Lean.Grind Semiring Std
open AbsolutePolynomialRing AbsolutePolynomialEuclid
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false

variable {F : Type} [Field F]

def Prime (p : P F) : Prop :=
  ∃ d>0,Degree p d ∧ ∀ q k,Degree q k→0<k→Dvd q p→Dvd p q

theorem Prime.ne_zero {p : P F} (h : Prime p) : p≠0 := by
  obtain ⟨_,_,hd,_⟩:=h; exact hd.ne_zero

theorem Prime.not_dvd_one {p : P F} (h : Prime p) : ¬ Dvd p 1 := by
  obtain ⟨d,pos,hd,_⟩:=h
  intro u
  have := u.unit_deg_zero hd
  omega

theorem Prime.associate {p q : P F} (hp : Prime p) (hq : Prime q) (h : Dvd p q) : Dvd q p := by
  obtain ⟨d,pos,hd,_⟩:=hp
  obtain ⟨_,_,_,prop⟩:=hq
  exact prop p d hd pos h

theorem prime_factor {a : P F} {d : Nat} (ha : Degree a d) (pos : 0<d) :
    ∃ p,Prime p ∧ Dvd p a := by
  induction d using Nat.strongRecOn generalizing a with
  | ind d ih =>
    classical
    by_cases small : ∃ q k,Degree q k ∧ 0<k ∧ k<d ∧ Dvd q a
    · obtain ⟨q,k,hq,pk,lk,hqa⟩:=small
      obtain ⟨p,hp,hpq⟩:=ih k lk hq pk
      exact ⟨p,hp,hpq.trans hqa⟩
    · refine ⟨a,⟨d,pos,ha,?_⟩,Dvd.refl _⟩
      intro q k hq pk hqa
      obtain ⟨x,hx⟩:=hqa
      have xn : x≠0 := by
        intro z; rw [z,Semiring.mul_zero] at hx; exact ha.ne_zero hx
      obtain ⟨j,hj⟩:=exists_degree xn
      have he := hq.mul hj
      rw [←hx] at he
      have eq := he.unique ha
      have jz : j=0 := by
        by_cases jz : j=0
        · exact jz
        · exact False.elim (small ⟨q,k,hq,pk,by omega,⟨x,hx⟩⟩)
      subst j
      obtain ⟨y,hy⟩:=hj.zero_unit
      exact ⟨y,by grind⟩

theorem bezout_of_no_prime (a b : P F) (h : a≠0 ∨ b≠0)
    (c : ∀ p,Prime p → Dvd p a → Dvd p b → False) :
    Bezout a b := by
  apply bezout_of_no_nonunit a b h
  intro g d hd pos ga gb
  obtain ⟨p,hp,pg⟩ := prime_factor hd pos
  exact c p hp (pg.trans ga) (pg.trans gb)

theorem Prime.bezout {p a : P F} (hp : Prime p) (h : ¬Dvd p a) :
    Bezout p a := by
  apply bezout_of_no_prime p a (Or.inl hp.ne_zero)
  intro q hq hqp hqa
  exact h ((hq.associate hp hqp).trans hqa)

theorem Prime.dvd_mul {p a b : P F} (hp : Prime p) (h : Dvd p (a*b)) :
    Dvd p a ∨ Dvd p b := by
  classical
  by_cases ha : Dvd p a
  · exact Or.inl ha
  · right
    obtain ⟨x,y,hxy⟩:=hp.bezout ha
    obtain ⟨z,hz⟩:=h
    exact ⟨x*b+y*z,by grind⟩

def prod : List (P F)→P F
  | []=>1
  | x::xs=>x*prod xs

theorem prod_append (l m : List (P F)) : prod (l++m)=prod l*prod m := by
  induction l with
  | nil=>simp [prod,Semiring.one_mul]
  | cons a l ih=>rw [List.cons_append,prod,prod,ih,Semiring.mul_assoc]

theorem Prime.dvd_prod {p : P F} (hp : Prime p) (l : List (P F)) (h : Dvd p (prod l)) :
    ∃ q,q∈l ∧ Dvd p q := by
  induction l with
  | nil=>exact False.elim (hp.not_dvd_one h)
  | cons q l ih =>
    rcases hp.dvd_mul h with hq|hl
    · exact ⟨q,by simp,hq⟩
    · obtain ⟨z,hz,hd⟩:=ih hl
      exact ⟨z,by simp [hz],hd⟩

theorem dvd_prod_of_mem {p : P F} {l : List (P F)} (h : p∈l) : Dvd p (prod l) := by
  induction l with
  | nil=>simp at h
  | cons q l ih=>
    rw [List.mem_cons] at h
    rcases h with e|h
    · subst q; exact ⟨prod l,rfl⟩
    · exact (ih h).mul_left q

/-- Finite factor list with a unit coefficient. -/
theorem factorization_degree {a : P F} {d : Nat} (ha : Degree a d) :
    ∃ (l : List (P F)) (u v : P F),u*v=1 ∧ a=u*prod l ∧ ∀ p∈l,Prime p := by
  induction d using Nat.strongRecOn generalizing a with
  | ind d ih =>
    cases d with
    | zero =>
      obtain ⟨v,hv⟩:=ha.zero_unit
      exact ⟨[],a,v,hv,(Semiring.mul_one a).symm,by simp⟩
    | succ d =>
      obtain ⟨p,hp,hpa⟩:=prime_factor ha (by omega)
      obtain ⟨coef,he⟩:=hpa
      have cn : coef≠0 := by
        intro z; rw [z,Semiring.mul_zero] at he; exact ha.ne_zero he
      obtain ⟨j,hj⟩:=exists_degree cn
      have hp' := hp
      obtain ⟨k,kp,hk,_⟩:=hp
      have pe := hk.mul hj
      rw [←he] at pe
      have de := pe.unique ha
      obtain ⟨l,u,v,hu,hl,H⟩:=ih j (by omega) hj
      refine ⟨p::l,u,v,hu,?_,?_⟩
      · change a=u*(p*prod l)
        grind
      · intro q hq
        rw [List.mem_cons] at hq
        rcases hq with e|hq
        · subst q; exact hp'
        · exact H q hq

theorem factorization {a : P F} (ha : a≠0) :
    ∃ (l : List (P F)) (u v : P F),u*v=1 ∧ a=u*prod l ∧ ∀ p∈l,Prime p := by
  obtain ⟨_,hd⟩:=exists_degree ha; exact factorization_degree hd

theorem prime_in_factorization {a p u v : P F} {l : List (P F)}
    (hp : Prime p) (h : Dvd p a) (hu : u*v=1) (ha : a=u*prod l) :
    ∃ q,q∈l ∧ Dvd p q := by
  rw [ha] at h
  rcases hp.dvd_mul h with h|h
  · exact False.elim (hp.not_dvd_one (by rw [←hu]; exact h.mul_right v))
  · exact hp.dvd_prod l h

/-- A tuple f,g,z generating the unit ideal is shortenable to two
entries over every field polynomial ring, even a finite base field.
Only one coordinate needs modification. -/
theorem field_shortening (f g z x y c : P F) (h : f*x+g*y+z*c=1) :
    ∃ a b u v : P F,(f+z*a)*u+(g+z*b)*v=1 := by
  classical
  by_cases gz : g=0
  · exact ⟨0,1,x,c,by grind⟩
  obtain ⟨l,s,t,hst,hg,hp⟩:=factorization gz
  let L := l.filter (fun q=>decide (¬Dvd q f))
  let a := prod L
  have ap : ∀ p,Prime p → Dvd p f → ¬Dvd p a := by
    intro p pp pf pa
    obtain ⟨q,hq,pq⟩:=pp.dvd_prod L pa
    have e := List.mem_filter.mp hq
    have qf : ¬Dvd q f := of_decide_eq_true e.2
    exact qf ((pp.associate (hp q e.1) pq).trans pf)
  have aq : ∀ p,Prime p → Dvd p g → ¬Dvd p f → Dvd p a := by
    intro p pp pg pf
    obtain ⟨q,hq,pq⟩:=prime_in_factorization pp pg hst hg
    have qf : ¬Dvd q f := fun h=>pf (pq.trans h)
    have hL : q∈L := List.mem_filter.mpr ⟨hq,decide_eq_true qf⟩
    exact pq.trans (dvd_prod_of_mem hL)
  have bez : Bezout (f+z*a) g := by
    apply bezout_of_no_prime _ _ (Or.inr gz)
    intro p pp pe pg
    by_cases pf : Dvd p f
    · have pza : Dvd p (z*a) := by
        have h' := pe.sub pf
        have eq : f+z*a-f=z*a := by grind
        rwa [eq] at h'
      rcases pp.dvd_mul pza with pz|pa
      · apply pp.not_dvd_one
        rw [←h]
        exact ((pf.mul_right x).add (pg.mul_right y)).add (pz.mul_right c)
      · exact ap p pp pf pa
    · have pa := aq p pp pg pf
      have hh := pe.sub (pa.mul_left z)
      have e : f+z*a-z*a=f := by grind
      rw [e] at hh
      exact pf hh
  obtain ⟨u,v,hu⟩:=bez
  exact ⟨a,0,u,v,by grind⟩

#print axioms factorization
#print axioms field_shortening
end SFTDimension.AbsolutePolynomialPrime
