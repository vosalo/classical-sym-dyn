import SFTDimension.AbsolutePolynomialRing

/-! Degree, division and Bezout over an arbitrary coefficient field,
proved directly for the finite-support polynomial ring. -/
namespace SFTDimension.AbsolutePolynomialEuclid
open Lean.Grind Semiring Std
open AbsolutePolynomialRing
open SeriesInverse
open IntegralRounding (sum sum_zero sum_pick)
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false

variable {K : Type} [CommRing K]

def Bound (p : P K) (d : Nat) : Prop := ∀ n,d<n → p.coeff n=0

def Degree (p : P K) (d : Nat) : Prop := Bound p d ∧ p.coeff d≠0

theorem Bound.mono {p : P K} {d e : Nat} (h : Bound p d) (le : d≤e) :
    Bound p e := fun _ hlt=>h _ (by omega)

theorem eq_zero_of_all {p : P K} (h : ∀ n,p.coeff n=0) : p=0 := by
  apply ext; simpa using h

theorem Degree.ne_zero {p : P K} {d : Nat} (h : Degree p d) : p≠0 := by
  intro e; exact h.2 (by rw [e,zero_coeff])

theorem exists_degree_bounded {p : P K} (D : Nat) (h : Bound p D) (pn : p≠0) :
    ∃ d≤D,Degree p d := by
  induction D using Nat.strongRecOn with
  | ind D ih =>
    by_cases nz : p.coeff D=0
    · cases D with
      | zero =>
        exfalso; apply pn; apply eq_zero_of_all
        intro n
        by_cases e : n=0
        · rwa [e]
        · exact h n (by omega)
      | succ D =>
        obtain ⟨d,hd,deg⟩ := ih D (by omega) (by
          intro n hn
          by_cases eq : n=D+1
          · rwa [eq]
          · exact h n (by omega))
        exact ⟨d,by omega,deg⟩
    · exact ⟨D,Nat.le_refl _,h,nz⟩

theorem exists_degree {p : P K} (pn : p≠0) : ∃ d,Degree p d := by
  obtain ⟨D,hD⟩ := p.finite
  obtain ⟨d,_,hd⟩ := exists_degree_bounded D hD pn
  exact ⟨d,hd⟩

theorem Degree.le_bound {p : P K} {d e : Nat} (h : Degree p d) (g : Bound p e) : d≤e := by
  by_cases hn : d≤e
  · exact hn
  · exact False.elim (h.2 (g d (by omega)))

theorem Degree.unique {p : P K} {d e : Nat} (h : Degree p d) (g : Degree p e) : d=e :=
  Nat.le_antisymm (h.le_bound g.1) (g.le_bound h.1)

theorem Bound.mul {a b : P K} {d e : Nat} (h : Bound a d) (g : Bound b e) :
    Bound (a*b) (d+e) := by
  intro n hn
  rw [mul_coeff]
  apply sum_zero
  intro i
  change a.coeff (n-i.val)*b.coeff i.val=0
  by_cases hi : e<i.val
  · rw [g _ hi,Semiring.mul_zero]
  · have := i.isLt
    rw [h _ (by omega),Semiring.zero_mul]

theorem leading_mul {a b : P K} {d e : Nat} (h : Bound a d) (g : Bound b e) :
    (a*b).coeff (d+e)=a.coeff d*b.coeff e := by
  rw [mul_coeff]
  unfold SeriesInverse.mul total
  let j : Fin (d+e+1) := ⟨e,by omega⟩
  rw [←sum_pick j (a.coeff d*b.coeff e)]
  apply congrArg (sum (d+e+1)); funext i
  by_cases eq : i=j
  · subst i
    change a.coeff (d+e-e)*b.coeff e=(if j=j then _ else _)
    rw [if_pos rfl,show d+e-e=d by omega]
  · rw [if_neg eq]
    change a.coeff (d+e-i.val)*b.coeff i.val=0
    by_cases hi : e<i.val
    · rw [g _ hi,Semiring.mul_zero]
    · have hne : i.val ≠ e := fun c=>eq (Fin.ext c)
      have := i.isLt
      rw [h _ (by omega),Semiring.zero_mul]

section Field
variable {F : Type} [Field F]

theorem Degree.mul {a b : P F} {d e : Nat} (h : Degree a d) (g : Degree b e) :
    Degree (a*b) (d+e) := by
  refine ⟨h.1.mul g.1,?_⟩
  rw [leading_mul h.1 g.1]
  intro z
  exact (Field.of_mul_eq_zero z).elim h.2 g.2

theorem zero_or_degree {p : P F} : p=0 ∨ ∃ d,Degree p d := by
  classical
  by_cases h : p=0
  · exact Or.inl h
  · exact Or.inr (exists_degree h)

theorem degree_nonzero_product {a b : P F} (h : a≠0) (g : b≠0) : a*b≠0 := by
  obtain ⟨d,hd⟩ := exists_degree h
  obtain ⟨e,he⟩ := exists_degree g
  exact (hd.mul he).ne_zero

theorem one_degree : Degree (1:P F) 0 :=
  ⟨fun n hn=>by rw [one_coeff,if_neg (by omega)],by
    simp only [one_coeff,if_true]; exact Ne.symm Field.zero_ne_one⟩

theorem mono_degree (a : F) (m : Nat) (h : a≠0) : Degree (mono a m) m :=
  ⟨fun _ hn=>if_neg (by omega),by rwa [coeff_mono,if_pos rfl]⟩

theorem Degree.zero_unit {a : P F} (h : Degree a 0) : ∃ b,a*b=1 := by
  have eq : a=const (a.coeff 0) := by
    apply ext; intro n
    by_cases e : n=0
    · simp [coeff_const,e]
    · rw [coeff_const,if_neg e,h.1 _ (by omega)]
  refine ⟨const (a.coeff 0)⁻¹,?_⟩
  calc a*const (a.coeff 0)⁻¹ = const (a.coeff 0)*const (a.coeff 0)⁻¹ := congrArg (fun x=>x*_) eq
    _ = const ((a.coeff 0)*(a.coeff 0)⁻¹) := (const_mul _ _).symm
    _ = 1 := by rw [Field.mul_inv_cancel h.2]; rfl

/-- Long division terminating by coefficient degree. -/
theorem divrem_bound (a b : P F) (m N : Nat) (hb : Degree b m) (ha : Bound a N) :
    ∃ q r,a=b*q+r ∧ (r=0 ∨ ∃ j<m,Degree r j) := by
  induction N using Nat.strongRecOn generalizing a with
  | ind N ih =>
    by_cases aa : a=0
    · exact ⟨0,0,by simp [aa,Semiring.mul_zero,Semiring.add_zero],Or.inl rfl⟩
    obtain ⟨j,hj,haj⟩:=exists_degree_bounded N ha aa
    by_cases small : j<m
    · exact ⟨0,a,by rw [Semiring.mul_zero,AddCommMonoid.zero_add],Or.inr ⟨j,small,haj⟩⟩
    let x := mono (a.coeff j*(b.coeff m)⁻¹) (j-m)
    have hMx : Degree x (j-m) := mono_degree _ _ (by
      intro e
      rcases Field.of_mul_eq_zero e with q|q
      · exact haj.2 q
      · exact hb.2 (Field.inv_eq_zero_iff.mp q))
    have hbx : Degree (b*x) j := by
      have q := hb.mul hMx
      rwa [show m+(j-m)=j by omega] at q
    have hc : (b*x).coeff j=a.coeff j := by
      change (b*mono (a.coeff j*(b.coeff m)⁻¹) (j-m)).coeff j=_
      rw [CommSemiring.mul_comm,mono_product]
      have e : j-m≤j := by omega
      rw [if_pos e,show j-(j-m)=m by omega]
      rw [Semiring.mul_assoc,Field.inv_mul_cancel hb.2,Semiring.mul_one]
    let c := a-b*x
    have hcz : c.coeff j=0 := by
      change (a-b*x).coeff j=0
      rw [sub_coeff,hc]; grind
    have cb : Bound c j := by
      intro n hn
      change (a-b*x).coeff n=0
      rw [sub_coeff,haj.1 _ hn,hbx.1 _ hn]; grind
    by_cases cz : c=0
    · refine ⟨x,0,?_,Or.inl rfl⟩
      change a-b*x=0 at cz
      grind
    · have jpos : 0<j := by
        by_cases ne : 0<j
        · exact ne
        · exfalso
          apply cz; apply eq_zero_of_all
          intro n
          by_cases e : n=j
          · rwa [e]
          · exact cb _ (by omega)
      have cb' : Bound c (j-1) := by
        intro n hn
        by_cases e : n=j
        · rwa [e]
        · exact cb _ (by omega)
      obtain ⟨q,r,hqr,hr⟩ := ih (j-1) (by omega) c cb'
      refine ⟨x+q,r,?_,hr⟩
      change a-b*x=b*q+r at hqr
      grind

theorem divrem (a b : P F) {m : Nat} (hb : Degree b m) :
    ∃ q r,a=b*q+r ∧ (r=0 ∨ ∃ j<m,Degree r j) := by
  obtain ⟨N,hN⟩ := a.finite
  exact divrem_bound a b m N hb hN

def Dvd (a b : P F) : Prop := ∃ q,b=a*q
def Bezout (a b : P F) : Prop := ∃ x y,a*x+b*y=1

theorem Dvd.refl (a : P F) : Dvd a a := ⟨1,(Semiring.mul_one a).symm⟩

theorem Dvd.trans {a b c : P F} (h : Dvd a b) (g : Dvd b c) : Dvd a c := by
  obtain ⟨x,hx⟩ := h; obtain ⟨y,hy⟩ := g
  refine ⟨x*y,?_⟩; rw [hy,hx,Semiring.mul_assoc]

theorem Dvd.add {a b c : P F} (h : Dvd a b) (g : Dvd a c) : Dvd a (b+c) := by
  obtain ⟨x,hx⟩ := h; obtain ⟨y,hy⟩ := g
  refine ⟨x+y,?_⟩; rw [hx,hy,Semiring.left_distrib]

theorem Dvd.sub {a b c : P F} (h : Dvd a b) (g : Dvd a c) : Dvd a (b-c) := by
  obtain ⟨x,hx⟩ := h; obtain ⟨y,hy⟩ := g
  refine ⟨x-y,?_⟩; rw [hx,hy]; grind

theorem Dvd.mul_right {a b : P F} (h : Dvd a b) (c : P F) : Dvd a (b*c) :=
  h.trans ⟨c,rfl⟩

theorem Dvd.mul_left {a b : P F} (h : Dvd a b) (c : P F) : Dvd a (c*b) := by
  rw [CommSemiring.mul_comm c b]
  exact h.mul_right c

theorem Dvd.degree_le {a b : P F} {d e : Nat} (ha : Degree a d) (hb : Degree b e)
    (h : Dvd a b) : d≤e := by
  obtain ⟨x,hx⟩ := h
  have xn : x≠0 := by
    intro z; rw [z,Semiring.mul_zero] at hx; exact hb.ne_zero hx
  obtain ⟨j,hj⟩:=exists_degree xn
  have de := ha.mul hj
  rw [←hx] at de
  have eq := de.unique hb
  omega

theorem Dvd.unit_deg_zero {a : P F} {d : Nat} (ha : Degree a d) (h : Dvd a 1) : d=0 := by
  have := h.degree_le ha one_degree
  omega

theorem Dvd.unit_of_bezout {a b c : P F} (h : Dvd a b) (g : Dvd a c) (u : Bezout b c) :
    Dvd a 1 := by
  obtain ⟨x,y,hxy⟩:=u
  rw [←hxy]
  exact (h.mul_right x).add (g.mul_right y)

private theorem minimal_pred (Q : Nat→Prop) (n : Nat) (h : Q n) :
    ∃ m,Q m ∧ ∀ j<m,¬Q j := by
  classical
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases q : ∃ j<n,Q j
    · obtain ⟨j,hj,pj⟩:=q
      exact ih j hj pj
    · exact ⟨n,h,fun j hj hq=>q ⟨j,hj,hq⟩⟩

/-- A nonzero minimum-degree element of the two-generated ideal is
Bezout gcd. All divisibilities have polynomial witnesses. -/
theorem gcd_bezout (a b : P F) (h : a≠0 ∨ b≠0) :
    ∃ g x y,g≠0 ∧ g=a*x+b*y ∧ Dvd g a ∧ Dvd g b := by
  let Q : Nat→Prop := fun j=> ∃ (g x y : P F),Degree g j ∧ g=a*x+b*y
  have ex : ∃ j,Q j := by
    rcases h with ha|hb
    · obtain ⟨j,hd⟩:=exists_degree ha
      exact ⟨j,a,1,0,hd,by rw [Semiring.mul_one,Semiring.mul_zero,Semiring.add_zero]⟩
    · obtain ⟨j,hd⟩:=exists_degree hb
      exact ⟨j,b,0,1,hd,by rw [Semiring.mul_zero,Semiring.mul_one,AddCommMonoid.zero_add]⟩
  obtain ⟨j,hj⟩:=ex
  obtain ⟨m,hm,min⟩:=minimal_pred Q j hj
  obtain ⟨g,x,y,hg,he⟩:=hm
  refine ⟨g,x,y,hg.ne_zero,he,?_ ,?_⟩
  · obtain ⟨q,r,hr,rz⟩:=divrem a g hg
    refine ⟨q,?_⟩
    rcases rz with rz|⟨k,hk,hkr⟩
    · rwa [rz,Semiring.add_zero] at hr
    · exfalso
      apply min k hk
      refine ⟨r,1-x*q,-y*q,hkr,?_⟩
      grind
  · obtain ⟨q,r,hr,rz⟩:=divrem b g hg
    refine ⟨q,?_⟩
    rcases rz with rz|⟨k,hk,hkr⟩
    · rwa [rz,Semiring.add_zero] at hr
    · exfalso
      apply min k hk
      refine ⟨r,-x*q,1-y*q,hkr,?_⟩
      grind

theorem bezout_of_no_nonunit (a b : P F) (h : a≠0 ∨ b≠0)
    (c : ∀ g d,Degree g d → 0<d → Dvd g a → Dvd g b → False) :
    Bezout a b := by
  obtain ⟨g,x,y,gn,ge,ga,gb⟩:=gcd_bezout a b h
  obtain ⟨d,hd⟩:=exists_degree gn
  have z : d=0 := by
    by_cases nz : d=0
    · exact nz
    · exact False.elim (c g d hd (by omega) ga gb)
  subst d
  obtain ⟨u,hu⟩:=hd.zero_unit
  exact ⟨x*u,y*u,by grind⟩

end Field
#print axioms divrem
#print axioms gcd_bezout
end SFTDimension.AbsolutePolynomialEuclid
