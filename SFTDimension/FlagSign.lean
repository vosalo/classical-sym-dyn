import SFTDimension.TransportAction
import SFTDimension.ClockFinal

/-! Reading a signed arrow before forgetting orientation.
The nilpotent condition uses only the diagonal time and the forward
numerator. It does not impose any full-centralizer trace condition. -/
namespace SFTDimension.Signed.Transport
open Effective ClockTrace.Summand
variable {d e f : Nat} {X : Mat d d} {Y : Mat e e} {Z : Mat f f}
  {u v : Transport (integral X) (integral Y)}
  {w : Transport (integral Y) (integral Z)}

def orientation (u : Transport (integral X) (integral Y))
    (x : Primitive X) (y : Primitive Y) : Bool :=
  decide ((u.normalize x y).val.R = u.R)

theorem orientation_iff (u : Transport (integral X) (integral Y))
    (x : Primitive X) (y : Primitive Y) :
    u.orientation x y = true ↔ u.Positive := by
  rw [orientation,decide_eq_true_eq]
  constructor
  · intro h
    apply u.positive_of_ahead x y
    have a := pos_ahead (u.normalize x y).property.1
    unfold Ahead at *
    rwa [h] at a
  · intro h
    have pos := (u.normalize x y).property.1
    have eq := (u.normalize x y).property.2.resolve_right (fun g =>
      u.opposite_false x h (g ▸ pos))
    rw [eq]

theorem orientation_neg (u : Transport (integral X) (integral Y))
    (x : Primitive X) (y : Primitive Y) :
    u.orientation x y = false ↔ u.opposite.Positive := by
  rw [← Bool.not_eq_true,orientation_iff]
  exact ⟨fun h => (u.dichotomy x y).resolve_left h,fun h g => u.opposite_false x g h⟩

theorem orientation_comp (x : Primitive X) (y : Primitive Y) (z : Primitive Z) :
    (u.comp w).orientation x z = (u.orientation x y == w.orientation y z) := by
  cases a : u.orientation x y <;> cases b : w.orientation y z
  · apply (orientation_iff _ x z).mpr
    have h := positive_comp x z ((orientation_neg _ _ _).mp a) ((orientation_neg _ _ _).mp b)
    simpa only [comp,opposite,mul_opp,opp_mul,opp_opp] using h
  · apply (orientation_neg _ x z).mpr
    have h := positive_comp x z ((orientation_neg _ _ _).mp a) ((orientation_iff _ _ _).mp b)
    simpa only [comp,opposite,mul_opp,opp_mul] using h
  · apply (orientation_neg _ x z).mpr
    have h := positive_comp x z ((orientation_iff _ _ _).mp a) ((orientation_neg _ _ _).mp b)
    simpa only [comp,opposite,mul_opp,opp_mul] using h
  · exact (orientation_iff _ x z).mpr
      (positive_comp x z ((orientation_iff _ _ _).mp a) ((orientation_iff _ _ _).mp b))

theorem orientation_flip (x : Primitive X) (y : Primitive Y) :
    u.flip.orientation y x = u.orientation x y := by
  apply Bool.eq_iff_iff.mpr
  rw [orientation_iff,orientation_iff]
  constructor <;> rintro ⟨i,j,p,q⟩ <;> exact ⟨j,i,q,p⟩

def charRead (u : Transport (integral X) (integral Y))
    (x : Primitive X) (y : Primitive Y) : Nat → Nat :=
  (u.normalize x y).val.val

theorem charRead_eq (u : Transport (integral X) (integral Y))
    (x : Primitive X) (y : Primitive Y) {i : Nat} (hi : 0 < i) :
    u.charRead x y i = chi (u.ordinary x y).iso i :=
  ((u.normalize x y).val.positiveData_val (u.normalize x y).property.1 hi).symm

theorem charRead_comp (x : Primitive X) (y : Primitive Y) (z : Primitive Z)
    {i : Nat} (hi : 0 < i) :
    (u.comp w).charRead x z i = (u.charRead x y i + w.charRead y z i) % i :=
  normalized_comp x y z hi

def passes (u : Transport (integral X) (integral Y))
    (x : Primitive X) (y : Primitive Y) : Bool :=
  let t := u.ordinary x y
  u.orientation x y && decide (screen X Y t.P t.Q t.k t.l = some true)

theorem passes_iff (u : Transport (integral X) (integral Y))
    (x : Primitive X) (y : Primitive Y) :
    u.passes x y = true ↔ u.Positive ∧ Compatible (u.ordinary x y).iso := by
  simp only [passes,Bool.and_eq_true,orientation_iff,decide_eq_true_eq]
  rw [ExactRange.screen_realization x y,←ExactRange.canonical_range x y (u.ordinary x y).iso]
  exact and_congr_right' ⟨fun ⟨_,g⟩ => g,fun g => ⟨(u.ordinary x y).h,g⟩⟩

def NilError {A : ZMat d d} (a : Transport A A) :=
  ∃ m, ∀ b, (errorMap a).iter m b = fun _ => 0

variable {A : ZMat d d}

private theorem power_error (a : Transport A A) (n : Nat) (x : Vec d) :
    A.iter n (errorMap a x) = fun i => A (A.iter n (a.R x)) i - A.iter (a.k+n+1) x i := by
  funext i
  change A.iter n (fun j => A (a.R x) j + -A.iter (a.k+1) x j) i = _
  rw [ZMat.add,ZMat.neg,ZMat.turn,←iter_add,show a.k+1+n=a.k+n+1 by omega]
  rfl

private theorem comm_error (a : Transport A A) (n : Nat) (x : Vec d) :
    errorMap a (A.iter n x) = A.iter n (errorMap a x) := by
  rw [power_error]
  change (fun i => A (a.R (A.iter n x)) i - A.iter (a.k+1) (A.iter n x) i) = _
  rw [a.se.power,←iter_add,show n+(a.k+1)=a.k+n+1 by omega]

theorem NilError.advanced {a : Transport A A} (h : a.NilError) (n : Nat) :
    ∃ m, ∀ b, ((errorMap a).mul (A.iter n)).iter m b = fun _ => 0 := by
  obtain ⟨m,hm⟩ := h
  have act (b : Vec d) (k : Nat) :
      ((errorMap a).mul (A.iter n)).iter k b = A.iter (k*n) ((errorMap a).iter k b) := by
    induction k with
    | zero => rw [Nat.zero_mul]; rfl
    | succ k ih =>
      change A.iter n (errorMap a (((errorMap a).mul (A.iter n)).iter k b)) = _
      rw [ih,comm_error,Nat.succ_mul,iter_add]
      rfl
  exact ⟨m,fun b=>by rw [act,hm,ZMat.zero]⟩

theorem NilError.advance_aligned {a b : Transport A A} (h : a.NilError) (g : a.Aligned b) :
    ∃ n m, ∀ x, ((errorMap b).mul (A.iter n)).iter m x = fun _ => 0 := by
  obtain ⟨k,n,t,p⟩ := g
  have eq : (errorMap b).mul (A.iter n) = (errorMap a).mul (A.iter k) := by
    apply ZMat.ext; funext x
    change A.iter n (errorMap b x) = A.iter k (errorMap a x)
    rw [power_error,power_error,p,show a.k+k+1=b.k+n+1 by omega]
  exact ⟨n,by rw [eq]; exact h.advanced k⟩

private theorem exclude_sum (x : Primitive X) (R : Mat d d) (k : Nat) (N : ZMat d d)
    (formula : ∀ b, (fun i=> -N b i)=(fun i=>R b i + X.pow k b i))
    {m : Nat} (hm : ∀ b, N.iter m b = fun _=>0) : False := by
  have kill (r : Nat) (b : Vec d) (hx : Pos b) (h : N.iter r b=fun _=>0) :
      X.pow (k*r) b=fun _=>0 := by
    induction r generalizing b with
    | zero => rw [Nat.mul_zero]; exact h
    | succ r ih =>
      have p := R.pos _ hx
      have q := (X.pow k).pos _ hx
      have u : Pos (fun i=> -N b i) := by
        rw [formula]
        exact fun i=>Int.add_nonneg (p i) (q i)
      have z : N.iter r (fun i=> -N b i)=fun _=>0 := by
        funext i
        rw [ZMat.neg,ZMat.turn]
        change N (N.iter r b)=_ at h
        rw [h]; rfl
      have a := ih _ u z
      rw [formula] at a
      rw [Nat.mul_succ,Nat.add_comm,Mat.pow_add]
      funext i
      have c := congrFun a i
      rw [Mat.add] at c
      have g := (X.pow (k*r)).pos _ p i
      have j := (X.pow (k*r)).pos _ q i
      omega
  apply no_negative_power x (k*m)
  intro i j
  rw [opp_entry,ZMat.iter_integral]
  change 0 ≤ -X.pow (k*m) (unitVec i) j
  rw [kill m _ (by intro l; unfold unitVec; split <;> omega) (hm _)]
  exact Int.le_refl _

variable {a : Transport (integral X) (integral X)}

theorem NilError.positive (h : a.NilError) (x : Primitive X) : a.Positive := by
  apply (a.dichotomy x x).resolve_right
  intro neg
  obtain ⟨s,w⟩ := neg.data
  have g := aligned_opposite w
  rw [opposite_twice] at g
  obtain ⟨n,m,hm⟩ := h.advance_aligned g
  apply exclude_sum x (s.P.thenM (X.pow (n+1))) (s.k+n+1) _ _ hm
  intro b
  funext i
  change -(integral X).iter n (errorMap (ofData s).opposite b) i = _
  rw [power_error]
  change -(X ((integral X).iter n (fun j=> -s.P b j)) i -
    (integral X).iter (s.k+n+1) b i) = X.pow (n+1) (s.P b) i + X.pow (s.k+n+1) b i
  rw [ZMat.iter_integral,ZMat.iter_integral,Mat.pow_succ]
  simp only [integral,funext (Mat.neg _ _),X.neg]
  omega

theorem NilError.unipotent (h : a.NilError) (x : Primitive X) :
    Unipotent (a.ordinary x x).iso := by
  have eq := (a.normalize x x).property.2.resolve_right (fun g =>
    a.opposite_false x (h.positive x) (g ▸ (a.normalize x x).property.1))
  have g := aligned_ordinary (u:=a) x x
  rw [eq] at g
  obtain ⟨n,m,hm⟩ := h.advance_aligned g
  let s := a.ordinary x x
  have rep : Represents s.iso.act s.P s.k := map_rep _ s.h.forward _
  apply unipotent_of_rep (rep.pad (n+1)) hm
  intro b i
  change X.pow (n+1) (s.P b) i = (integral X).iter (s.k+(n+1)) b i +
    (integral X).iter n (errorMap (ofData s) b) i
  rw [power_error,Mat.pow_succ,ZMat.iter_integral,←Nat.add_assoc]
  change X (X.pow n (s.P b)) i = X.pow (s.k+n+1) b i +
    (X ((integral X).iter n (s.P b)) i - (integral X).iter (s.k+n+1) b i)
  rw [ZMat.iter_integral,ZMat.iter_integral]
  simp only [integral]
  omega

theorem NilError.char_zero (h : a.NilError) (x : Primitive X) {i : Nat} (hi : 0 < i) :
    a.charRead x x i = 0 := by
  rw [charRead_eq _ x x hi,chi_unipotent (h.unipotent x) hi]

theorem NilError.orientation_same (h : (u.comp v.flip).NilError)
    (x : Primitive X) (y : Primitive Y) :
    u.orientation x y = v.orientation x y := by
  have g := (orientation_iff _ x x).mpr (h.positive x)
  rw [orientation_comp x y x,orientation_flip] at g
  exact beq_iff_eq.mp g

theorem NilError.char_same (h : (u.comp v.flip).NilError)
    (x : Primitive X) (y : Primitive Y) {i : Nat} (hi : 0 < i) :
    u.charRead x y i = v.charRead x y i := by
  have av : ((u.comp v.flip).comp v).Aligned u := by
    refine ⟨0,v.k+v.l,?_,fun b=>?_⟩
    · simp only [comp,flip]; omega
    · exact v.se.sr (u.R b)
  have g := normalized_aligned x y av hi
  change ((u.comp v.flip).comp v).charRead x y i = u.charRead x y i at g
  rw [charRead_comp x x y hi,h.char_zero x hi,Nat.zero_add,
    Nat.mod_eq_of_lt (show v.charRead x y i < i from bound _ hi)] at g
  exact g.symm

theorem NilError.passes_same (h : (u.comp v.flip).NilError)
    (x : Primitive X) (y : Primitive Y) :
    u.passes x y = v.passes x y := by
  have e (i : Nat) (hi : 0 < i) :
      chi (u.ordinary x y).iso i = chi (v.ordinary x y).iso i := by
    rw [←charRead_eq _ x y hi,←charRead_eq _ x y hi,h.char_same x y hi]
  apply Bool.eq_iff_iff.mpr
  rw [passes_iff,passes_iff,←orientation_iff _ x y,←orientation_iff v x y,
    h.orientation_same x y]
  refine and_congr_right' ?_
  constructor
  · rintro ⟨p,hp,f⟩
    exact ⟨p,hp,fun j hj z => (e j (by omega)).symm.trans (f j hj z)⟩
  · rintro ⟨p,hp,f⟩
    exact ⟨p,hp,fun j hj z => (e j (by omega)).trans (f j hj z)⟩

#print axioms orientation_comp
#print axioms charRead_comp
#print axioms passes_iff
#print axioms NilError.unipotent
#print axioms NilError.orientation_same
#print axioms NilError.char_same
#print axioms NilError.passes_same
end SFTDimension.Signed.Transport
