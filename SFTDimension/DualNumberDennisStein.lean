import SFTDimension.SteinbergSplitKernel

/-! Independent degree-one lower-order detector in the relative
Dennis–Stein presentation of the integral dual numbers. This module
proves the detector's identities directly. It does not import an
unproved comparison of that presentation with the Steinberg kernel. -/
namespace SFTDimension.DualNumberDennisStein

/-- Dual numbers a = a.1 + a.2 ε, with ε²=0. -/
abbrev D := Int × Int

def add (a b : D) : D := (a.1+b.1,a.2+b.2)
def neg (a : D) : D := (-a.1,-a.2)
def sub (a b : D) : D := add a (neg b)
def mul (a b : D) : D := (a.1*b.1,a.1*b.2+a.2*b.1)
def ideal (a : D) : Prop := a.1=0
def valid (a b : D) : Prop := ideal a ∨ ideal b
def dsum (a b c : D) : D := sub (add b c) (mul (mul a b) c)

/-- Congruence modulo 2, using an explicit integer witness. -/
def C (x y : Int) : Prop := ∃ k : Int, x-y=2*k

theorem C.refl (x : Int) : C x x := ⟨0,by omega⟩
theorem C.symm {x y : Int} (h : C x y) : C y x := by
  obtain ⟨k,e⟩:=h; exact ⟨-k,by omega⟩
theorem C.trans {x y z : Int} (h : C x y) (g : C y z) : C x z := by
  obtain ⟨k,e⟩:=h; obtain ⟨l,f⟩:=g; exact ⟨k+l,by omega⟩
theorem C.add {a b c d : Int} (h : C a b) (g : C c d) : C (a+c) (b+d) := by
  obtain ⟨k,e⟩:=h; obtain ⟨l,f⟩:=g; exact ⟨k+l,by omega⟩
theorem C.neg {a b : Int} (h : C a b) : C (-a) (-b) := by
  obtain ⟨k,e⟩:=h; exact ⟨-k,by omega⟩
theorem C.sub {a b c d : Int} (h : C a b) (g : C c d) : C (a-c) (b-d) := by
  obtain ⟨k,e⟩:=h; obtain ⟨l,f⟩:=g; exact ⟨k-l,by omega⟩
theorem C.mul {a b c d : Int} (h : C a b) (g : C c d) : C (a*c) (b*d) := by
  obtain ⟨k,e⟩:=h; obtain ⟨l,f⟩:=g
  exact ⟨k*c+b*l,by grind⟩
theorem C.flip (x : Int) : C x (-x) := ⟨x,by omega⟩
theorem C.twice (x : Int) : C (2*x) 0 := ⟨x,by omega⟩
theorem C.mod_eq {x y : Int} (h : C x y) : x%2=y%2 := by
  obtain ⟨k,e⟩:=h; omega

/-- The parity of the binomial coefficient binom(a,2) is a/2 mod 2.
The floor representative avoids any use of rational coefficients. -/
def half (a : Int) : Int := a/2

theorem C.parity (x : Int) : C x (x%2) := ⟨x/2,by omega⟩
theorem bit (x : Int) : x%2=0 ∨ x%2=1 := by omega

theorem C.square (x : Int) : C (x*x) x := by
  have E := (C.parity x).mul (C.parity x)
  rcases bit x with h|h
  · rw [h] at E
    apply E.trans
    have H := (C.parity x).symm
    rw [h] at H; simpa using H
  · rw [h] at E
    apply E.trans
    have H := (C.parity x).symm
    rw [h] at H; simpa using H

theorem half_add (x y : Int) : C (half (x+y)) (half x+half y+x*y) := by
  let q := x/2
  let s := y/2
  let r := x%2
  let t := y%2
  have hx : x=2*q+r := by dsimp [q,r]; omega
  have hy : y=2*s+t := by dsimp [s,t]; omega
  have E : half (x+y)=q+s+(r+t)/2 := by
    unfold half
    rw [hx,hy]
    omega
  have H : C (x*y) (r*t) := (C.parity x).mul (C.parity y)
  have Rt : (r+t)/2=r*t := by
    rcases bit x with h|h <;> rcases bit y with g|g <;> simp [r,t,h,g]
  rw [E,Rt]
  exact (C.refl (q+s)).add H.symm

theorem half_mul (x y : Int) : C (half (x*y)) (x*half y+y*half x) := by
  let q := x/2
  let s := y/2
  let r := x%2
  let t := y%2
  have hx : x=2*q+r := by dsimp [q,r]; omega
  have hy : y=2*s+t := by dsimp [s,t]; omega
  have Rt : r*t/2=0 := by
    rcases bit x with h|h <;> rcases bit y with g|g <;> simp [r,t,h,g]
  have F : x*y=2*(2*q*s+q*t+s*r)+r*t := by rw [hx,hy]; grind
  have E : half (x*y)=2*q*s+q*t+s*r := by
    unfold half; rw [F]
    omega
  refine ⟨-(q*s),?_⟩
  rw [E,show half y=s from rfl,show half x=q from rfl,hx,hy]
  grind

/-- An integral polynomial-like readout on dual number symbols.
The correction terms with half make the Dennis–Stein nonlinear
addition relation respect parity even over the integers. -/
def value (a b : D) : Int :=
  a.2*b.2+a.2*half b.1+b.2*half a.1

theorem read_left (a b : D) (h : ideal a) :
    value a b=a.2*(b.2+half b.1) := by
  unfold ideal at h
  simp [value,h,half]
  grind

theorem read_right (a b : D) (h : ideal b) :
    value a b=b.2*(a.2+half a.1) := by
  unfold ideal at h
  simp [value,h,half]
  grind

theorem read_sym (a b : D) : value a b=value b a := by
  unfold value; grind

/-- Dennis–Stein skew symmetry (with the 1−ab convention). -/
theorem ds1 (a b : D) : C (value a b) (-value b a) := by
  rw [read_sym a b]
  exact C.flip _

theorem dsum_first (a b c : D) (h : ideal a) :
    (dsum a b c).1=b.1+c.1 := by
  unfold ideal at h; simp [dsum,sub,add,neg,mul,h]

theorem dsum_second (a b c : D) (h : ideal a) :
    (dsum a b c).2=b.2+c.2-a.2*b.1*c.1 := by
  unfold ideal at h; simp [dsum,sub,add,neg,mul,h]; omega

/-- Dennis–Stein nonlinear addition, fixed first coordinate in the ideal. -/
theorem ds2_ideal_first (a b c : D) (h : ideal a) :
    C (value a (dsum a b c)) (value a b+value a c) := by
  rw [read_left a _ h,read_left a b h,read_left a c h,dsum_first _ _ _ h,dsum_second _ _ _ h]
  have E := (C.refl (b.2+c.2-a.2*b.1*c.1)).add (half_add b.1 c.1)
  have H := (C.refl a.2).mul E
  apply H.trans
  obtain ⟨k,K⟩:= (C.square a.2).symm
  refine ⟨k*b.1*c.1,?_⟩
  grind

/-- Dennis–Stein nonlinear addition, both second coordinates in the ideal. -/
theorem ds2_ideal_second (a b c : D) (h : ideal b) (g : ideal c) :
    C (value a (dsum a b c)) (value a b+value a c) := by
  have H : dsum a b c=add b c := by
    unfold ideal at h g
    simp [dsum,sub,add,neg,mul,h,g]
  have I : ideal (add b c) := by unfold ideal add at *; dsimp; omega
  rw [H,read_right a _ I,read_right a b h,read_right a c g]
  have E : (add b c).2=b.2+c.2 := rfl
  rw [E]
  refine ⟨0,?_⟩
  grind

theorem ds2 (a b c : D) (h : valid a b) (g : valid a c) :
    C (value a (dsum a b c)) (value a b+value a c) := by
  rcases h with ha|hb
  · exact ds2_ideal_first a b c ha
  · rcases g with ha|hc
    · exact ds2_ideal_first a b c ha
    · exact ds2_ideal_second a b c hb hc

theorem mul_ideal_l (a b : D) (h : ideal a) : ideal (mul a b) := by
  unfold ideal at *; simp [mul,h]
theorem mul_ideal_r (a b : D) (h : ideal b) : ideal (mul a b) := by
  unfold ideal at *; simp [mul,h]

theorem ds3_ideal_first (a b c : D) (h : ideal a) :
    C (value a (mul b c)) (value (mul a b) c+value (mul a c) b) := by
  rw [read_left a _ h,read_left _ c (mul_ideal_l a b h),read_left _ b (mul_ideal_l a c h)]
  unfold ideal at h
  simp only [mul,h,Int.zero_mul,Int.zero_add]
  have E := (C.refl (b.1*c.2+b.2*c.1)).add (half_mul b.1 c.1)
  have H := (C.refl a.2).mul E
  apply H.trans
  refine ⟨0,?_⟩
  grind

theorem ds3_ideal_second (a b c : D) (h : ideal b) :
    C (value a (mul b c)) (value (mul a b) c+value (mul a c) b) := by
  rw [read_right a _ (mul_ideal_l b c h),read_left _ c (mul_ideal_r a b h),read_right _ b h]
  unfold ideal at h
  simp only [mul,h,Int.zero_mul,Int.mul_zero,Int.zero_add,Int.add_zero]
  have E := (C.refl (a.1*c.2+a.2*c.1)).add ((half_mul a.1 c.1).symm)
  -- Add a corrected expression for the last half.
  have F := (C.refl b.2).mul ((C.refl (a.1*c.2+a.2*c.1)).add (half_mul a.1 c.1))
  have G := (C.refl (a.1*b.2*(c.2+half c.1))).add F
  apply C.trans ?_ G.symm
  refine ⟨-(a.1*b.2*(c.2+half c.1)),?_⟩
  grind

theorem mul_comm (a b : D) : mul a b=mul b a := by
  unfold mul; congr 1 <;> grind

theorem ds3 (a b c : D) (h : ideal a ∨ ideal b ∨ ideal c) :
    C (value a (mul b c)) (value (mul a b) c+value (mul a c) b) := by
  rcases h with ha|hb|hc
  · exact ds3_ideal_first a b c ha
  · exact ds3_ideal_second a b c hb
  · rw [mul_comm b c,Int.add_comm]
    exact ds3_ideal_second a c b hc

def eps : D := (0,1)
theorem eps_ideal : ideal eps := rfl
theorem eps_value : value eps eps=1 := by decide
theorem eps_nonzero : ¬ C (value eps eps) 0 := by
  rw [eps_value]; intro h; obtain ⟨k,e⟩:=h; omega

#print axioms ds1
#print axioms ds2
#print axioms ds3
#print axioms eps_nonzero

end SFTDimension.DualNumberDennisStein
