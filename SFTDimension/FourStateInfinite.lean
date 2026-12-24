import SFTDimension.FourStateTracked

/-! No finite collection of ordered dimension automorphisms generates all
the realized shears of the explicit four-state mixing example.
We use an integral denominator test, avoiding any assumption on the full
dimension range or sign-gyration. -/

namespace SFTDimension.FourState
open Dim Signed TrackedRecut
set_option linter.unusedSimpArgs false

def jvec (a b : Int) : Vec 4 := fun i => a*u i + b*v i

theorem range4 : List.finRange 4 = [0,1,2,3] := by decide

theorem eval4 (R : Mat 4 4) (x : Vec 4) (j : Fin 4) :
    R x j = x 0 * R (unitVec 0) j + x 1 * R (unitVec 1) j +
      x 2 * R (unitVec 2) j + x 3 * R (unitVec 3) j := by
  rw [apply_entries,range4]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,en,Int.add_zero]
  omega

theorem jvec0 (a b : Int) : jvec a b 0 = a := by simp [jvec,u,v]
theorem jvec1 (a b : Int) : jvec a b 1 = -a := by simp [jvec,u,v,Int.mul_neg]
theorem jvec2 (a b : Int) : jvec a b 2 = b := by simp [jvec,u,v]
theorem jvec3 (a b : Int) : jvec a b 3 = -b := by
  change a * 0 + b * (-1) = -b
  simp

theorem jvec_eq (a b : Int) (x : Vec 4) (h0 : x 0=a) (h1 : x 1= -a)
    (h2 : x 2=b) (h3 : x 3= -b) : x=jvec a b := by
  funext i
  rcases finite_cases i with rfl|rfl|rfl|rfl <;> simp [jvec0,jvec1,jvec2,jvec3,h0,h1,h2,h3]

theorem jvec_transform (a b : Int) :
    A (jvec a b) = jvec (16*a) (16*(a+b)) := by
  funext j
  rw [eval4,jvec0,jvec1,jvec2,jvec3]
  rcases finite_cases j with rfl|rfl|rfl|rfl <;>
    simp only [entry,jvec0,jvec1,jvec2,jvec3] <;>
    (first | change a*1048 + -a*1032 + b*1008 + -b*1008 = 16*a |
      change a*1032 + -a*1048 + b*1008 + -b*1008 = -(16*a) |
      change a*1016 + -a*1000 + b*1048 + -b*1032 = 16*(a+b) |
      change a*1000 + -a*1016 + b*1032 + -b*1048 = -(16*(a+b))) <;> omega

theorem eval_A (x : Vec 4) :
    A x 0 = 1048*x 0+1032*x 1+1008*x 2+1008*x 3 ∧
    A x 1 = 1032*x 0+1048*x 1+1008*x 2+1008*x 3 ∧
    A x 2 = 1016*x 0+1000*x 1+1048*x 2+1032*x 3 ∧
    A x 3 = 1000*x 0+1016*x 1+1032*x 2+1048*x 3 := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    rw [eval4]
    simp only [entry]
    first
    | change x 0*1048+x 1*1032+x 2*1008+x 3*1008 = _
    | change x 0*1032+x 1*1048+x 2*1008+x 3*1008 = _
    | change x 0*1016+x 1*1000+x 2*1048+x 3*1032 = _
    | change x 0*1000+x 1*1016+x 2*1032+x 3*1048 = _
    all_goals omega

theorem eigen_v (x : Vec 4) (h : ∀ i, A x i = 16*x i) :
    x = jvec 0 (x 2) := by
  obtain ⟨e0,e1,e2,e3⟩ := eval_A x
  have a0 := h 0; have a1 := h 1; have a2 := h 2; have a3 := h 3
  rw [e0] at a0; rw [e1] at a1; rw [e2] at a2; rw [e3] at a3
  clear h e0 e1 e2 e3
  apply jvec_eq <;> omega

theorem generalized_u (x : Vec 4) (a : Int)
    (h : ∀ i, A x i = 16*x i + 16*jvec 0 a i) :
    x = jvec a (x 2) := by
  obtain ⟨e0,e1,e2,e3⟩ := eval_A x
  have a0 := e0.symm.trans (h 0)
  have a1 := e1.symm.trans (h 1)
  have a2 := e2.symm.trans (h 2)
  have a3 := e3.symm.trans (h 3)
  clear h e0 e1 e2 e3
  rw [jvec0] at a0; rw [jvec1] at a1; rw [jvec2] at a2; rw [jvec3] at a3
  have s0 : 2064*(x 0+x 1)+2016*(x 2+x 3)=0 := by clear a2 a3; omega
  have s1 : 2016*(x 0+x 1)+2064*(x 2+x 3)=0 := by clear a0 a1; omega
  have d0 : x 0-x 1=2*a := by clear a0 a1 s0 s1; omega
  clear a0 a1 a2 a3
  have sum : x 0+x 1+x 2+x 3=0 := by omega
  have sum0 : x 0+x 1=0 := by omega
  clear s0 s1
  apply jvec_eq <;> omega

theorem jvec_linear (R : Mat 4 4) (a b : Int) (i : Fin 4) :
    R (jvec a b) i = a * R (jvec 1 0) i + b * R (jvec 0 1) i := by
  rw [eval4 R (jvec a b),eval4 R (jvec 1 0),eval4 R (jvec 0 1)]
  simp only [jvec0,jvec1,jvec2,jvec3]
  simp
  grind

/-- The doubled eigenvalue has a single Jordan block. Every commuting
integer matrix acts on these two vectors by an equal-diagonal shear. -/
def JAction (R : Mat 4 4) (a b : Int) : Prop :=
  ∀ c d, R (jvec c d) = jvec (a*c) (b*c+a*d)

theorem centralizer_j (R : Mat 4 4) (h : ∀ x, R (A x)=A (R x)) :
    ∃ a b, JAction R a b := by
  let a := R (jvec 0 1) 2
  have v0 : R (jvec 0 1)=jvec 0 a := by
    apply eigen_v
    intro i
    rw [←h,jvec_transform]
    rw [show (16:Int)*0=0 by decide,show (16:Int)*(0+1)=16 by decide,jvec_linear]
    simp
  let b := R (jvec 1 0) 2
  have u0 : R (jvec 1 0)=jvec a b := by
    apply generalized_u
    intro i
    rw [←h,jvec_transform,jvec_linear,v0]
    simp
  refine ⟨a,b,fun c d => ?_⟩
  funext i
  rw [jvec_linear,u0,v0]
  simp only [jvec]
  grind

theorem j_id : JAction (Mat.id 4) 1 0 := by
  intro c d; simp [Mat.id]

theorem j_mul {R S : Mat 4 4} {a b c d : Int}
    (h : JAction R a b) (g : JAction S c d) :
    JAction (R.thenM S) (c*a) (d*a+c*b) := by
  intro x y
  change S (R (jvec x y)) = _
  rw [h,g]
  congr 1 <;> grind

theorem j_A : JAction A 16 16 := by
  intro c d
  rw [jvec_transform,Int.mul_add]

theorem j_pow (n : Nat) : JAction (A.pow n) (16^n) ((n:Int)*16^n) := by
  induction n with
  | zero => simpa using j_id
  | succ n ih =>
    have h := j_mul ih j_A
    change JAction (A.pow (n+1)) _ _ at h
    rw [Int.pow_succ,Int.natCast_succ]
    have e : (16:Int)^n*16 = 16*16^n := by grind
    rw [e]
    have f : ((n:Int)+1)*(16*16^n) = 16*16^n+16*((n:Int)*16^n) := by grind
    rw [f]
    exact h

end SFTDimension.FourState

namespace SFTDimension.FourState
open Dim Signed TrackedRecut
set_option linter.unusedSimpArgs false

theorem j_unique {R : Mat 4 4} {a b c d : Int} (h : JAction R a b) (g : JAction R c d) :
    a=c ∧ b=d := by
  have e := (h 1 0).symm.trans (g 1 0)
  have e0 := congrFun e 0; have e2 := congrFun e 2
  simp only [jvec0,jvec2,Int.mul_one,Int.mul_zero,Int.add_zero] at e0 e2
  exact ⟨e0,e2⟩

theorem j_nonzero {R : Mat 4 4} {a b : Int} (h : JAction R a b) (inj : Function.Injective R.act) : a≠0 := by
  intro hz
  have e := h 0 1
  simp [hz] at e
  have z : jvec 0 0 = fun _ => 0 := by funext i; simp [jvec]
  rw [z,←R.zero] at e
  have eq := congrFun (inj e) 2
  rw [jvec2] at eq
  contradiction

theorem j_nil (x y : Int) : nilMat (jvec x y)=jvec 0 (2*x) := by
  funext j
  change ((List.finRange 4).map (fun i => jvec x y i * N i j)).sum = _
  rw [range4]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,jvec0,jvec1,jvec2,jvec3]
  rcases finite_cases j with rfl|rfl|rfl|rfl <;>
    simp only [jvec0,jvec1,jvec2,jvec3] <;>
    (first | change x*0 + (-x*0 + (y*0 + (-y*0 + 0))) = 0 |
      change x*1 + (-x*(-1) + (y*0 + (-y*0 + 0))) = 2*x |
      change x*(-1) + (-x*1 + (y*0 + (-y*0 + 0))) = -(2*x)) <;> omega

theorem j_shear (q : Nat) :
    JAction (shearFactor q false) (16^(q+1)) (((q+1:Nat):Int)*16^(q+1)+2) := by
  intro x y
  rw [shearFactor_apply,j_pow (q+1) x y,j_nil]
  funext j
  simp only [jvec,Bool.false_eq_true,↓reduceIte]
  grind

theorem shear_rep (q : Nat) : Represents (shearIso q).act (shearFactor q false) (q+1) := by
  intro n x
  rw [shearIso_stage,shearFactor_apply]
  rfl

/-- An integral common denominator for the off-diagonal/diagonal ratio.
Padding a representative adds an integer to the ratio and so does not
affect this bound. -/
def DenBound (D : Int) (F : Dim A → Dim A) : Prop :=
  ∃ k R a b z, Represents F R k ∧ JAction R a b ∧ a≠0 ∧ D*b=a*z

theorem den_exists (U : Iso A A) : ∃ D, D≠0 ∧ DenBound D U.act := by
  obtain ⟨k,l,R,S,r,s,h⟩ := U.shift_equivalence
  obtain ⟨a,b,j⟩ := centralizer_j R h.forward
  have inj : Function.Injective R.act := fun x y e => by
    apply pow_injective (k+l)
    rw [←h.rs,←h.rs,e]
  exact ⟨a,j_nonzero j inj,k,R,a,b,b,r,j,j_nonzero j inj,rfl⟩

theorem den_mul (D E : Int) {F : Dim A → Dim A} (h : DenBound D F) :
    DenBound (D*E) F := by
  obtain ⟨k,R,a,b,z,r,j,ha,hz⟩ := h
  refine ⟨k,R,a,b,z*E,r,j,ha,?_⟩
  calc
    D*E*b = D*b*E := by grind
    _ = a*z*E := by rw [hz]
    _ = a*(z*E) := by grind

theorem den_id (D : Int) : DenBound D id :=
  ⟨0,Mat.id 4,1,0,0,by intro n x; rfl,j_id,by decide,by simp⟩

theorem den_comp {D : Int} {F G : Dim A → Dim A} (h : DenBound D F) (g : DenBound D G) :
    DenBound D (G ∘ F) := by
  obtain ⟨k,R,a,b,z,r,j,ha,hz⟩ := h
  obtain ⟨l,S,c,d,t,s,p,hc,ht⟩ := g
  refine ⟨k+l,R.thenM S,c*a,d*a+c*b,z+t,r.comp s,j_mul j p,Int.mul_ne_zero hc ha,?_⟩
  calc
    D*(d*a+c*b) = (D*d)*a+c*(D*b) := by grind
    _ = (c*t)*a+c*(a*z) := by rw [hz,ht]
    _ = c*a*(z+t) := by grind

theorem den_align {F : Dim A → Dim A} {k l} {R S : Mat 4 4}
    (r : Represents F R k) (s : Represents F S l) :
    R.thenM (A.pow l) = S.thenM (A.pow k) := by
  apply Mat.ext
  funext x
  have h := (r 0 x).symm.trans (s 0 x)
  simp only [Nat.zero_add] at h
  have e := (stage_move (A:=A) k l (R x)).trans
    (h.trans (stage_move (A:=A) l k (S x)).symm)
  rw [Nat.add_comm l k] at e
  obtain ⟨t,ht⟩ := eq_stage.mp e
  exact pow_injective (t-(k+l)) (ht t (Nat.le_refl _))

theorem den_shear {D : Int} (q : Nat) (h : DenBound D (shearIso q).act) :
    (16:Int)^(q+1) ∣ 2*D := by
  obtain ⟨k,R,a,b,z,r,j,ha,hz⟩ := h
  let l := q+1
  have eq := den_align r (shear_rep q)
  have jl := j_mul j (j_pow l)
  have jr := j_mul (j_shear q) (j_pow k)
  change JAction (R.thenM (A.pow l)) _ _ at jl
  rw [eq] at jl
  obtain ⟨e,f⟩ := j_unique jl jr
  have lp : (16:Int)^l ≠ 0 := Int.ne_of_gt (Int.pow_pos (by decide))
  have kp : (16:Int)^k ≠ 0 := Int.ne_of_gt (Int.pow_pos (by decide))
  change (16:Int)^l*a=16^k*16^l at e
  have ae : a=16^k := by
    apply Int.eq_of_mul_eq_mul_left lp
    simpa [Int.mul_comm] using e
  subst a
  change (↑l*(16:Int)^l)*16^k+16^l*b =
    (↑k*16^k)*16^l+16^k*(↑l*16^l+2) at f
  have de : 16^l*b = 16^k * (↑k*16^l+2) := by
    calc
      16^l*b = (↑l*16^l)*16^k+16^l*b - (↑l*16^l)*16^k := by grind
      _ = (↑k*16^k)*16^l+16^k*(↑l*16^l+2) - (↑l*16^l)*16^k := by rw [f]
      _ = 16^k * (↑k*16^l+2) := by grind
  have de2 : 16^k*(16^l*z) = 16^k*(D*(↑k*16^l+2)) := by
    calc
      16^k*(16^l*z) = 16^l*(16^k*z) := by grind
      _ = 16^l*(D*b) := by rw [←hz]
      _ = D*(16^l*b) := by grind
      _ = D*(16^k*(↑k*16^l+2)) := by rw [de]
      _ = 16^k*(D*(↑k*16^l+2)) := by grind
  have de3 := Int.eq_of_mul_eq_mul_left kp de2
  refine ⟨z-D*(k:Int),?_⟩
  change 2*D = (16:Int)^l*(z-D*(k:Int))
  grind

end SFTDimension.FourState

namespace SFTDimension.FourState
open Dim

/-- Finite words in a list of dimension isomorphisms and their inverses.
The generators need not themselves lie in the dimension image. -/
inductive Generated (L : List (Iso A A)) : (Dim A → Dim A) → Prop where
  | ident : Generated L id
  | gen {U} : U ∈ L → Generated L U.act
  | inv {U} : U ∈ L → Generated L U.inv
  | comp {F G} : Generated L F → Generated L G → Generated L (G ∘ F)

theorem den_list (L : List (Iso A A)) :
    ∃ D, D≠0 ∧ ∀ U ∈ L, DenBound D U.act ∧ DenBound D U.inv := by
  induction L with
  | nil => exact ⟨1,by decide,by simp⟩
  | cons U L ih =>
    obtain ⟨D,hD,h⟩ := ih
    obtain ⟨E,hE,e⟩ := den_exists U
    obtain ⟨F,hF,f⟩ := den_exists U.flip
    refine ⟨D*E*F,Int.mul_ne_zero (Int.mul_ne_zero hD hE) hF,fun V hv => ?_⟩
    rcases List.mem_cons.mp hv with rfl|hv
    · constructor
      · have e' := den_mul E (D*F) e
        have eq : E*(D*F)=D*E*F := by grind
        rwa [eq] at e'
      · have f' := den_mul F (D*E) f
        rw [Int.mul_comm F] at f'
        exact f'
    · exact ⟨den_mul (D*E) F (den_mul D E (h V hv).1),
        den_mul (D*E) F (den_mul D E (h V hv).2)⟩

theorem den_generated {L : List (Iso A A)} {F : Dim A → Dim A} {D : Int}
    (h : ∀ U ∈ L, DenBound D U.act ∧ DenBound D U.inv) (g : Generated L F) :
    DenBound D F := by
  induction g with
  | ident => exact den_id D
  | gen hU => exact (h _ hU).1
  | inv hU => exact (h _ hU).2
  | comp _ _ f g => exact den_comp f g

theorem exp_gt (n : Nat) : n < 16^(n+1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ]
    omega

/-- The actual ordered dimension image of this primitive 4-by-4 matrix
is not finitely generated. Indeed no finite collection even from the
whole dimension automorphism group can generate it. -/
theorem image_not_finitely_generated :
    ¬ ∃ L : List (Iso A A), ∀ U : Iso A A, InImage U → Generated L U.act := by
  rintro ⟨L,h⟩
  obtain ⟨D,hD,den⟩ := den_list L
  let q := 2*D.natAbs+1
  have g := h (shearIso q) (shear_image q (by unfold q; omega))
  have dvd := den_shear q (den_generated den g)
  have size : (2*D).natAbs < ((16:Int)^(q+1)).natAbs := by
    rw [Int.natAbs_mul,Int.natAbs_pow]
    change 2*D.natAbs < 16^(q+1)
    have gt := exp_gt q
    unfold q at *
    omega
  have eq := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs dvd size
  exact Int.mul_ne_zero (by decide : (2:Int)≠0) hD eq

/-- The same positive SSE traversal supplies a time-one block isomorphism
and the specified dimension map. -/
theorem shear_traversal (q : Nat) (hq : 0<q) :
    ∃ F, PeriodicAction.Traversal A A (shearIso q).act F :=
  PeriodicAction.path_iff_traversal.mp (shear_image q hq)

end SFTDimension.FourState
