import SFTDimension.FourStateShears
 
/-! The concrete four-state matrix has a surjective positive-SSE dimension
image. The centralizer is read on four integer vectors; the three unit
coordinates and the delayed square-zero shears are then realized separately.
The argument uses no general positive-realization or sign-gyration claim. -/
namespace SFTDimension.FourState
open Dim Signed TrackedRecut
open Lean.Grind AddCommMonoid AddCommGroup
set_option linter.unusedSimpArgs false

def pv (a : Int) : Vec 4 := fun _ => a
def wv (a : Int) : Vec 4 := fun i => a*w i

theorem wv_values (a : Int) :
    wv a 0=a ∧ wv a 1=a ∧ wv a 2= -a ∧ wv a 3= -a := by
  refine ⟨?_,?_,?_,?_⟩ <;> (first | change a*1=a | change a*(-1)= -a) <;> simp

theorem A_p (a : Int) : A (pv a)=pv (4096*a) := by
  funext j
  rw [eval4]
  rcases finite_cases j with rfl|rfl|rfl|rfl <;>
    (first | change a*1048+a*1032+a*1008+a*1008=4096*a |
      change a*1032+a*1048+a*1008+a*1008=4096*a |
      change a*1016+a*1000+a*1048+a*1032=4096*a |
      change a*1000+a*1016+a*1032+a*1048=4096*a) <;> omega

theorem A_w (a : Int) : A (wv a)=wv (64*a) := by
  funext j
  rw [eval4]
  obtain ⟨e0,e1,e2,e3⟩ := wv_values a
  rw [e0,e1,e2,e3]
  obtain ⟨f0,f1,f2,f3⟩ := wv_values (64*a)
  rcases finite_cases j with rfl|rfl|rfl|rfl <;>
    simp only [f0,f1,f2,f3] <;>
    (first | change a*1048+a*1032+(-a)*1008+(-a)*1008=64*a |
      change a*1032+a*1048+(-a)*1008+(-a)*1008=64*a |
      change a*1016+a*1000+(-a)*1048+(-a)*1032= -(64*a) |
      change a*1000+a*1016+(-a)*1032+(-a)*1048= -(64*a)) <;> omega

theorem scale_p (R : Mat 4 4) (a : Int) (j : Fin 4) :
    R (pv a) j = a*R (pv 1) j := by
  rw [eval4 R (pv a),eval4 R (pv 1)]
  simp [pv]
  grind

theorem scale_w (R : Mat 4 4) (a : Int) (j : Fin 4) :
    R (wv a) j = a*R (wv 1) j := by
  rw [eval4 R (wv a),eval4 R (wv 1)]
  obtain ⟨e0,e1,e2,e3⟩ := wv_values a
  obtain ⟨f0,f1,f2,f3⟩ := wv_values 1
  rw [e0,e1,e2,e3,f0,f1,f2,f3]
  grind

theorem common_eigensums (x : Vec 4) (lam : Int)
    (h : ∀ i, A x i = lam*x i) :
    2080*(x 0+x 1)+2016*(x 2+x 3)=lam*(x 0+x 1) ∧
    2016*(x 0+x 1)+2080*(x 2+x 3)=lam*(x 2+x 3) ∧
    16*(x 0-x 1)=lam*(x 0-x 1) ∧
    16*(x 0-x 1)+16*(x 2-x 3)=lam*(x 2-x 3) := by
  obtain ⟨e0,e1,e2,e3⟩ := eval_A x
  have a0 := e0.symm.trans (h 0); have a1 := e1.symm.trans (h 1)
  have a2 := e2.symm.trans (h 2); have a3 := e3.symm.trans (h 3)
  clear h e0 e1 e2 e3
  refine ⟨?_,?_,?_,?_⟩
  · clear a2 a3
    rw [Int.mul_add lam]
    omega
  · clear a0 a1
    rw [Int.mul_add lam]
    omega
  · clear a2 a3
    rw [Int.mul_sub lam]
    omega
  · clear a0 a1
    rw [Int.mul_sub lam]
    omega

theorem eigen_p (x : Vec 4) (h : ∀ i, A x i = 4096*x i) :
    x=pv (x 0) := by
  obtain ⟨s0,s1,d0,d1⟩ := common_eigensums x 4096 h
  clear h
  have e0 : x 0=x 1 := by clear s0 s1 d1; omega
  have e1 : x 2=x 3 := by clear s0 s1; omega
  have e2 : x 0=x 2 := by clear d0 d1 s1; omega
  funext i
  rcases finite_cases i with rfl|rfl|rfl|rfl <;> simp [pv] <;> omega

theorem eigen_w (x : Vec 4) (h : ∀ i, A x i = 64*x i) :
    x=wv (x 0) := by
  obtain ⟨s0,s1,d0,d1⟩ := common_eigensums x 64 h
  clear h
  have e0 : x 0=x 1 := by clear s0 s1 d1; omega
  have e1 : x 2=x 3 := by clear s0 s1; omega
  have e2 : x 0= -x 2 := by clear d0 d1 s1; omega
  obtain ⟨w0,w1,w2,w3⟩ := wv_values (x 0)
  funext i
  rcases finite_cases i with rfl|rfl|rfl|rfl <;> first | rw [w0] | (rw [w1]; omega) | (rw [w2]; omega) | (rw [w3]; omega)

end SFTDimension.FourState

namespace SFTDimension.FourState
open Dim Signed TrackedRecut
set_option linter.unusedSimpArgs false

def FourAction (R : Mat 4 4) (a b c d : Int) : Prop :=
  (∀ x, R (pv x)=pv (a*x)) ∧ (∀ x, R (wv x)=wv (b*x)) ∧ JAction R c d

theorem centralizer_four (R : Mat 4 4) (h : ∀ x, R (A x)=A (R x)) :
    ∃ a b c d, FourAction R a b c d := by
  obtain ⟨c,d,j⟩ := centralizer_j R h
  let a := R (pv 1) 0
  let b := R (wv 1) 0
  have p : R (pv 1)=pv a := by
    apply eigen_p
    intro i
    rw [←h,A_p,scale_p]
    simp
  have w : R (wv 1)=wv b := by
    apply eigen_w
    intro i
    rw [←h,A_w,scale_w]
    simp
  refine ⟨a,b,c,d,?_,?_,j⟩
  · intro x
    funext i
    rw [scale_p,p]
    simp [pv,Int.mul_comm]
  · intro x
    funext i
    rw [scale_w,w]
    simp [wv]
    grind

theorem four_id : FourAction (Mat.id 4) 1 1 1 0 :=
  ⟨by intro x; simp [Mat.id],by intro x; simp [Mat.id],j_id⟩

theorem four_mul {R S : Mat 4 4} {a b c d e f g h : Int}
    (j : FourAction R a b c d) (k : FourAction S e f g h) :
    FourAction (R.thenM S) (e*a) (f*b) (g*c) (h*c+g*d) := by
  refine ⟨?_,?_,j_mul j.2.2 k.2.2⟩
  · intro x; change S (R (pv x)) = _
    rw [j.1,k.1,Int.mul_assoc]
  · intro x; change S (R (wv x)) = _
    rw [j.2.1,k.2.1,Int.mul_assoc]

theorem four_A : FourAction A 4096 64 16 16 := ⟨A_p,A_w,j_A⟩

theorem four_pow (n : Nat) :
    FourAction (A.pow n) (4096^n) (64^n) (16^n) ((n:Int)*16^n) := by
  refine ⟨?_,?_,j_pow n⟩
  · intro x; induction n with
    | zero => simp
    | succ n ih => rw [Mat.pow_succ,ih,A_p,Int.pow_succ]; congr 1; grind
  · intro x; induction n with
    | zero => simp
    | succ n ih => rw [Mat.pow_succ,ih,A_w,Int.pow_succ]; congr 1; grind

theorem four_unique {R : Mat 4 4} {a b c d e f g h : Int}
    (j : FourAction R a b c d) (k : FourAction R e f g h) :
    a=e ∧ b=f ∧ c=g ∧ d=h := by
  have h1 := congrFun ((j.1 1).symm.trans (k.1 1)) 0
  have h2 := congrFun ((j.2.1 1).symm.trans (k.2.1 1)) 0
  simp [pv] at h1
  rcases wv_values (b*1) with ⟨e0,_,_,_⟩
  rcases wv_values (f*1) with ⟨f0,_,_,_⟩
  rw [e0,f0,Int.mul_one,Int.mul_one] at h2
  exact ⟨h1,h2,j_unique j.2.2 k.2.2⟩

end SFTDimension.FourState

namespace SFTDimension.FourState
open Dim Signed TrackedRecut
set_option linter.unusedSimpArgs false

theorem form_action (T : Mat 4 4) (p q c f : Int)
    (e : ∀ i j, T (unitVec i) j = formula p q c f i j) :
    FourAction T (4*p) (4*q) (2*c) (2*f) := by
  have v3 : (3:Fin 4).val=3 := rfl
  refine ⟨?_,?_,?_⟩
  · intro x
    funext j
    rw [eval4,e,e,e,e]
    rcases finite_cases j with rfl|rfl|rfl|rfl <;> simp [pv,formula,w,u,v,N,v3] <;> grind
  · intro x
    funext j
    rw [eval4,e,e,e,e]
    obtain ⟨e0,e1,e2,e3⟩ := wv_values x
    rw [e0,e1,e2,e3]
    rcases finite_cases j with rfl|rfl|rfl|rfl <;>
      simp [wv,formula,w,u,v,N,v3] <;> grind
  · intro x y
    funext j
    rw [eval4,e,e,e,e,jvec0,jvec1,jvec2,jvec3]
    rcases finite_cases j with rfl|rfl|rfl|rfl <;>
      simp [formula,w,u,v,N,v3,jvec0,jvec1,jvec2,jvec3] <;> grind

theorem R_action (i : Fin 6) : FourAction (R i) (4*rp i) (4*rq i) (2*rc i) 0 :=
  by simpa [re] using form_action (R i) (rp i) (rq i) (rc i) 0 (rEntry i)

theorem S_action : FourAction (S 0) 64 8 4 4 :=
  form_action (S 0) 16 2 2 2 (sEntry 0)

def DimFour (F : Dim A → Dim A) (a b c d : Int) : Prop :=
  (∀ x, F (stage A 0 (pv x))=stage A 0 (pv (a*x))) ∧
  (∀ x, F (stage A 0 (wv x))=stage A 0 (wv (b*x))) ∧
  ∀ x y, F (stage A 0 (jvec x y))=stage A 0 (jvec (c*x) (d*x+c*y))

theorem dimfour_id : DimFour id 1 1 1 0 := by
  repeat' constructor
  all_goals intros; simp

theorem dimfour_comp {F G : Dim A → Dim A} {a b c d e f g h : Int}
    (j : DimFour F a b c d) (k : DimFour G e f g h) :
    DimFour (G ∘ F) (e*a) (f*b) (g*c) (h*c+g*d) := by
  refine ⟨?_,?_,?_⟩
  · intro x; rw [Function.comp_apply,j.1,k.1,Int.mul_assoc]
  · intro x; rw [Function.comp_apply,j.2.1,k.2.1,Int.mul_assoc]
  · intro x y; rw [Function.comp_apply,j.2.2,k.2.2]; congr 2 <;> grind

theorem unit_action (i : Fin 6) (a b c : Int)
    (ap : rp i=16*a) (bp : rq i=2*b) (cp : rc i=2*c) :
    DimFour (unitLift i).act a b c 0 := by
  have r := R_action i
  rw [ap,bp,cp] at r
  have h := four_mul S_action r
  have eq : FourAction ((S 0).thenM (R i)) (4096*a) (64*b) (16*c) (16*c) := by
    have e1 : 4*(16*a)*64=4096*a := by grind
    have e2 : 4*(2*b)*8=64*b := by grind
    have e3 : 2*(2*c)*4=16*c := by grind
    rw [e1,e2,e3] at h
    simpa [Int.mul_comm,Int.mul_assoc,Int.mul_left_comm] using h
  refine ⟨?_,?_,?_⟩
  · intro x
    rw [unitLift_stage]
    change stage A 1 (((S 0).thenM (R i)) (pv x))=_
    rw [eq.1]
    have h := A_p (a*x)
    rw [←Int.mul_assoc] at h
    rw [←h]
    exact stage_move 0 1 _
  · intro x
    rw [unitLift_stage]
    change stage A 1 (((S 0).thenM (R i)) (wv x))=_
    rw [eq.2.1]
    have h := A_w (b*x)
    rw [←Int.mul_assoc] at h
    rw [←h]
    exact stage_move 0 1 _
  · intro x y
    rw [unitLift_stage]
    change stage A 1 (((S 0).thenM (R i)) (jvec x y))=_
    rw [eq.2.2]
    -- the equality needed is just the action of A on this pair
    rw [show jvec (16*c*x) (16*c*x+16*c*y)=A (jvec (c*x) (0*x+c*y)) from by
      rw [jvec_transform]; congr 1 <;> grind]
    exact stage_move 0 1 _

end SFTDimension.FourState

namespace SFTDimension.FourState
open Dim Signed
set_option linter.unusedSimpArgs false

theorem nat_two_factors (n a b : Nat) (h : a*b=2^n) :
    ∃ i j, a=2^i ∧ b=2^j := by
  induction n generalizing a b with
  | zero =>
    simp at h
    have ha := Nat.eq_one_of_mul_eq_one_right h
    have hb := Nat.eq_one_of_mul_eq_one_left h
    subst a; subst b
    exact ⟨0,0,rfl,rfl⟩
  | succ n ih =>
    rw [Nat.pow_succ] at h
    have mod2 : a*b%2=0 := by rw [h]; omega
    rw [Nat.mul_mod] at mod2
    have par : a%2=0 ∨ b%2=0 := by
      by_cases ha : a%2=0
      · exact Or.inl ha
      · right
        have e : a%2=1 := by omega
        simp [e] at mod2
        omega
    rcases par with ha|hb
    · have eq : a=a/2*2 := by omega
      have hh : (a/2)*b=2^n := by
        have h' : (a/2*b)*2=2^n*2 := by calc
          _ = a/2*2*b := by grind
          _ = a*b := by rw [←eq]
          _ = _ := h
        omega
      obtain ⟨i,j,hi,hj⟩ := ih (a/2) b hh
      exact ⟨i+1,j,by rw [Nat.pow_succ,←hi,←eq],hj⟩
    · have eq : b=b/2*2 := by omega
      have hh : a*(b/2)=2^n := by
        have h' : (a*(b/2))*2=2^n*2 := by calc
          _ = a*(b/2*2) := by grind
          _ = a*b := by rw [←eq]
          _ = _ := h
        omega
      obtain ⟨i,j,hi,hj⟩ := ih a (b/2) hh
      exact ⟨i,j+1,hi,by rw [Nat.pow_succ,←hj,←eq]⟩

theorem int_two_factor (n : Nat) (a b : Int) (h : a*b=2^n) :
    ∃ i, a=2^i ∨ a= -(2^i) := by
  have e := congrArg Int.natAbs h
  rw [Int.natAbs_mul,Int.natAbs_pow] at e
  obtain ⟨i,j,hi,hj⟩ := nat_two_factors n a.natAbs b.natAbs e
  refine ⟨i,?_⟩
  by_cases ha : 0≤a
  · left
    have := Int.natAbs_of_nonneg ha
    rw [hi,Int.natCast_pow] at this
    exact this.symm
  · right
    have := Int.eq_neg_natAbs_of_nonpos (by omega : a≤0)
    rw [hi,Int.natCast_pow] at this
    exact this

theorem two_factor_base (n m : Nat) (a b : Int) (h : a*b=(2^m)^n) :
    ∃ i, a=2^i ∨ a= -(2^i) := by
  rw [←Int.pow_mul] at h
  exact int_two_factor _ a b h

theorem four_unit_data (U : Iso A A) :
    ∃ (k : Nat) (T : Mat 4 4), ∃ a b c d,
      Represents U.act T k ∧ FourAction T a b c d ∧
      (∃ i : Nat, a=2^i) ∧ (∃ j : Nat, b=2^j ∨ b= -(2^j)) ∧
      (∃ l : Nat, c=2^l ∨ c= -(2^l)) := by
  obtain ⟨k,l,T,V,t,v,h⟩ := U.shift_equivalence
  obtain ⟨a,b,c,d,tf⟩ := centralizer_four T h.forward
  obtain ⟨e,f,g,j,vf⟩ := centralizer_four V h.backward
  have E : T.thenM V=A.pow (k+l) := Mat.ext (funext h.rs)
  have f0 := four_mul tf vf
  rw [E] at f0
  obtain ⟨p,q,r,_⟩ := four_unique f0 (four_pow (k+l))
  have pa : 0≤a := by
    have hp := T.pos (pv 1) (by intro i; change (0:Int)≤1; decide) 0
    rw [tf.1] at hp
    simpa [pv] using hp
  have p' : a*e=(2^12)^(k+l) := by rw [Int.mul_comm]; exact p
  have q' : b*f=(2^6)^(k+l) := by rw [Int.mul_comm]; exact q
  have r' : c*g=(2^4)^(k+l) := by rw [Int.mul_comm]; exact r
  obtain ⟨i,hi⟩ := two_factor_base (k+l) 12 a e p'
  have ha : a=2^i := by
    rcases hi with h|h
    · exact h
    · have := Int.pow_pos (n:=2) (m:=i) (by decide)
      omega
  exact ⟨k,T,a,b,c,d,t,tf,⟨i,ha⟩,two_factor_base _ 6 b f q',two_factor_base _ 4 c g r'⟩

theorem unit1 : DimFour (unitLift 1).act 2 1 1 0 :=
  unit_action 1 2 1 1 (by decide) (by decide) (by decide)
theorem unit2 : DimFour (unitLift 2).act 1 2 1 0 :=
  unit_action 2 1 2 1 (by decide) (by decide) (by decide)
theorem unit3 : DimFour (unitLift 3).act 1 1 2 0 :=
  unit_action 3 1 1 2 (by decide) (by decide) (by decide)
theorem unit4 : DimFour (unitLift 4).act 1 (-1) 1 0 :=
  unit_action 4 1 (-1) 1 (by decide) (by decide) (by decide)
theorem unit5 : DimFour (unitLift 5).act 1 1 (-1) 0 :=
  unit_action 5 1 1 (-1) (by decide) (by decide) (by decide)

theorem diag_pow (i j k : Nat) :
    ∃ U : Iso A A, InImage U ∧ DimFour U.act (2^i) (2^j) (2^k) 0 := by
  induction i with
  | succ i ih =>
    obtain ⟨U,u,f⟩ := ih
    refine ⟨U.thenIso (unitLift 1),u.append (unitLift_image 1),?_⟩
    have h := dimfour_comp f unit1
    rw [Int.pow_succ]
    simpa [Int.mul_comm] using h
  | zero =>
    induction j with
    | succ j ih =>
      obtain ⟨U,u,f⟩ := ih
      refine ⟨U.thenIso (unitLift 2),u.append (unitLift_image 2),?_⟩
      have h := dimfour_comp f unit2
      rw [Int.pow_succ]
      simpa [Int.mul_comm] using h
    | zero =>
      induction k with
      | zero => exact ⟨Iso.ident A,.nil A,by simpa using dimfour_id⟩
      | succ k ih =>
        obtain ⟨U,u,f⟩ := ih
        refine ⟨U.thenIso (unitLift 3),u.append (unitLift_image 3),?_⟩
        have h := dimfour_comp f unit3
        rw [Int.pow_succ]
        simpa [Int.mul_comm] using h

theorem diag_units (a b c : Int) (ha : ∃ i : Nat, a=2^i)
    (hb : ∃ j : Nat, b=2^j ∨ b= -(2^j))
    (hc : ∃ k : Nat, c=2^k ∨ c= -(2^k)) :
    ∃ U : Iso A A, InImage U ∧ DimFour U.act a b c 0 := by
  obtain ⟨i,ha⟩ := ha; obtain ⟨j,hb⟩ := hb; obtain ⟨k,hc⟩ := hc
  obtain ⟨U,u,f⟩ := diag_pow i j k
  subst a
  have step : ∃ V : Iso A A, InImage V ∧ DimFour V.act (2^i) b (2^k) 0 := by
    rcases hb with rfl|rfl
    · exact ⟨U,u,f⟩
    · exact ⟨U.thenIso (unitLift 4),u.append (unitLift_image 4),by simpa using dimfour_comp f unit4⟩
  obtain ⟨V,v,g⟩ := step
  rcases hc with rfl|rfl
  · exact ⟨V,v,g⟩
  · exact ⟨V.thenIso (unitLift 5),v.append (unitLift_image 5),by simpa using dimfour_comp g unit5⟩

end SFTDimension.FourState

namespace SFTDimension.FourState
open Dim Signed TrackedRecut
open Lean.Grind AddCommMonoid AddCommGroup
set_option linter.unusedSimpArgs false

theorem nil_p (a : Int) : nilMat (pv a)=fun _=>0 := by
  funext j
  change ((List.finRange 4).map (fun i => pv a i * N i j)).sum = _
  rw [range4]
  simp [pv,N,u,v,show (3:Fin 4).val=3 from rfl]
  grind

theorem nil_w (a : Int) : nilMat (wv a)=fun _=>0 := by
  funext j
  change ((List.finRange 4).map (fun i => wv a i * N i j)).sum = _
  rw [range4]
  simp [wv,N,w,u,v,show (3:Fin 4).val=3 from rfl]
  grind

theorem shear_on_diag {F G : Dim A → Dim A} {a b c d z : Int} {n : Nat}
    (j : DimFour F a b c 0) (s : IsShear G n z)
    (e : 2*z*c=16^n*d) :
    DimFour (G ∘ F) a b c d := by
  refine ⟨?_,?_,?_⟩
  · intro x
    rw [Function.comp_apply,j.1,s,nil_p]
    simp [add_zero]
  · intro x
    rw [Function.comp_apply,j.2.1,s,nil_w]
    simp [add_zero]
  · intro x y
    rw [Function.comp_apply,j.2.2,s,j_nil]
    have eq : (fun i => z*jvec 0 (2*(c*x)) i) = A.pow n (jvec 0 (d*x)) := by
      rw [j_pow n]
      funext i
      simp only [jvec]
      grind
    rw [eq,stage_move,←stage_add]
    apply congrArg (stage A 0)
    funext i
    simp only [jvec]
    grind

theorem shear_parameter (c d : Int) (hc : ∃ k : Nat, c=2^k ∨ c= -(2^k)) :
    ∃ n : Nat, ∃ z : Int, 2*z*c=16^n*d := by
  obtain ⟨k,hk⟩ := hc
  have E : (2:Int)^(3*(k+1))*(2^k)*2=16^(k+1) := by
    have e : (3*(k+1)+k).succ = 4*(k+1) := by omega
    rw [←Int.pow_add,←Int.pow_succ,e,Int.pow_mul]
    rfl
  rcases hk with rfl|rfl
  · exact ⟨k+1,2^(3*(k+1))*d,by grind⟩
  · exact ⟨k+1,-(2^(3*(k+1))*d),by grind⟩

theorem any_four_data (a b c d : Int) (ha : ∃ i : Nat, a=2^i)
    (hb : ∃ j : Nat, b=2^j ∨ b= -(2^j))
    (hc : ∃ k : Nat, c=2^k ∨ c= -(2^k)) :
    ∃ U : Iso A A, InImage U ∧ DimFour U.act a b c d := by
  obtain ⟨F,f,ff⟩ := diag_units a b c ha hb hc
  obtain ⟨n,z,e⟩ := shear_parameter c d hc
  obtain ⟨G,g,gg⟩ := shear_all_coefficients n z
  exact ⟨F.thenIso G,f.append g,shear_on_diag (F:=F.act) (G:=G.act) ff gg e⟩

theorem stage_inj (k : Nat) : Function.Injective (stage A k) := by
  intro x y e
  obtain ⟨n,h⟩ := eq_stage.mp e
  exact pow_injective (n-k) (h n (Nat.le_refl _))

theorem four_basis_unique (T V : Mat 4 4)
    (p : T (pv 1)=V (pv 1)) (w : T (wv 1)=V (wv 1))
    (u : T (jvec 1 0)=V (jvec 1 0)) (v : T (jvec 0 1)=V (jvec 0 1)) :
    T=V := by
  apply TrackedRecut.mat_ext
  intro i j
  change T (unitVec i) j = V (unitVec i) j
  have p' := congrFun p j; have w' := congrFun w j
  have u' := congrFun u j; have v' := congrFun v j
  rw [eval4 T (pv 1),eval4 V (pv 1)] at p'
  rw [eval4 T (wv 1),eval4 V (wv 1)] at w'
  rw [eval4 T (jvec 1 0),eval4 V (jvec 1 0)] at u'
  rw [eval4 T (jvec 0 1),eval4 V (jvec 0 1)] at v'
  obtain ⟨w0,w1,w2,w3⟩ := wv_values 1
  simp only [pv,jvec0,jvec1,jvec2,jvec3,w0,w1,w2,w3] at p' w' u' v'
  clear p w u v
  rcases finite_cases i with rfl|rfl|rfl|rfl <;> omega

theorem four_action_match {F : Dim A → Dim A} (f : Morphism F) {R : Mat 4 4}
    {a b c d} (j : DimFour F a b c d) (r : FourAction R a b c d) :
    ∀ x, F (stage A 0 x)=stage A 0 (R x) := by
  obtain ⟨k,T,h⟩ := f.uniform_stage
  have rep_equal (x : Vec 4) (e : F (stage A 0 x)=stage A 0 (R x)) :
      T x = (R.thenM (A.pow k)) x := by
    apply stage_inj k
    change stage A k (T x)=stage A k (A.pow k (R x))
    rw [show stage A k (A.pow k (R x))=stage A 0 (R x) from by simpa only [Nat.zero_add] using stage_move (A:=A) 0 k (R x)]
    simpa only [Nat.zero_add] using (h 0 x).symm.trans e
  have e := four_basis_unique T (R.thenM (A.pow k))
    (rep_equal (pv 1) (by rw [j.1,r.1]))
    (rep_equal (wv 1) (by rw [j.2.1,r.2.1]))
    (rep_equal (jvec 1 0) (by rw [j.2.2,r.2.2]))
    (rep_equal (jvec 0 1) (by rw [j.2.2,r.2.2]))
  intro x
  rw [h,e]
  exact stage_move 0 k _

/-- The concrete r=2 example has surjective dimension representation. -/
theorem four_state_surjective (U : Iso A A) : InImage U := by
  obtain ⟨k,T,a,b,c,d,r,j,ha,hb,hc⟩ := four_unit_data U
  obtain ⟨F,f,ff⟩ := any_four_data a b c d ha hb hc
  have eq := four_action_match F.forward ff j
  have P := f.append (Path.late_path A k)
  have e : (late k ∘ F.act) = U.act := by
    funext x
    obtain ⟨n,v,rfl⟩ := stage_surj x
    rw [Function.comp_apply,TrackedWeighted.morph_stage F.forward,eq,late_stage,late_stage,r,Nat.zero_add]
  change Path A A U.act
  rwa [←e]

end SFTDimension.FourState

namespace SFTDimension.FourState
/-- Surjectivity with the time-one block isomorphism recorded along the same
positive elementary SSE path. -/
theorem four_state_realization (U : Iso A A) :
    ∃ F, PeriodicAction.Traversal A A U.act F :=
  PeriodicAction.path_iff_traversal.mp (four_state_surjective U)

end SFTDimension.FourState
