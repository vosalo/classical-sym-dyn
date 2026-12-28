import SFTDimension.OrderGraphNormalization
import SFTDimension.IntegralRounding
import SFTDimension.RationalDirectFinite
import SFTDimension.GraphFibreOperations

/-! 26 December 2026.
Concrete executable rational-coordinate composition
ring; integer encoding and floor readout. Equality of represented maps
is tested on the finite table, not by comparing function closures. -/
namespace SFTDimension.OrderGraph.RationalCoordinate
open Lean.Grind Semiring Signed
open Normalization (V Linear zero plus scale)
attribute [local instance] Semiring.natCast Ring.intCast

variable {n : Nat}
abbrev VecQ (n : Nat) := V Rat (Fin n)

@[ext] structure End (n : Nat) where
  run : VecQ n → VecQ n
  lin : Linear run

namespace End

instance : CoeFun (End n) (fun _=>VecQ n→VecQ n) := ⟨End.run⟩

def scalar (a : Rat) : End n where
  run := scale a
  lin := ⟨by intro x y; funext i; simp only [scale,plus]; grind,
    by intro b x; funext i; simp only [scale]; grind⟩

def add (F G : End n) : End n where
  run x := plus (F x) (G x)
  lin := ⟨by intro x y; rw [F.lin.add,G.lin.add]; funext i; simp only [plus]; grind,
    by intro a x; rw [F.lin.mul,G.lin.mul]; funext i; simp only [plus,scale]; grind⟩

def neg (F : End n) : End n where
  run x := scale (-1) (F x)
  lin := ⟨by intro x y; rw [F.lin.add]; funext i; simp only [plus,scale]; grind,
    by intro a x; rw [F.lin.mul]; funext i; simp only [scale]; grind⟩

def mul (F G : End n) : End n where
  run x := F (G x)
  lin := ⟨by intro x y; rw [G.lin.add,F.lin.add],
    by intro a x; rw [G.lin.mul,F.lin.mul]⟩

def power (F : End n) : Nat → End n
  | 0 => scalar 1
  | k+1 => mul (power F k) F

theorem scalar_apply (a : Rat) (x : VecQ n) (i : Fin n) : scalar a x i=a*x i := rfl
theorem add_apply (F G : End n) (x : VecQ n) (i : Fin n) : add F G x i=F x i+G x i := rfl
theorem neg_apply (F : End n) (x : VecQ n) (i : Fin n) : neg F x i=(-1)*F x i := rfl
theorem mul_apply (F G : End n) (x : VecQ n) : mul F G x=F (G x) := rfl

theorem scalar_zero (x : VecQ n) : scalar 0 x=zero := by
  funext i; simp [scalar_apply,zero_mul,zero]

theorem scalar_one (x : VecQ n) : scalar 1 x=x := by
  funext i; simp [scalar_apply,one_mul]

instance : Ring (End n) where
  add := add
  mul := mul
  neg := neg
  sub a b := add a (neg b)
  natCast := ⟨fun k=>scalar (k:Rat)⟩
  ofNat := fun k=>⟨scalar (OfNat.ofNat k:Rat)⟩
  intCast := ⟨fun k=>scalar (k:Rat)⟩
  nsmul := ⟨fun k a=>mul (scalar (k:Rat)) a⟩
  zsmul := ⟨fun k a=>mul (scalar (k:Rat)) a⟩
  npow := ⟨power⟩
  add_zero a := by
    apply End.ext; funext x i
    change a x i + (0:Rat)*x i=a x i
    grind
  add_comm a b := by
    apply End.ext; funext x i
    change a x i+b x i=b x i+a x i
    grind
  add_assoc a b c := by
    apply End.ext; funext x i
    change a x i+b x i+c x i=a x i+(b x i+c x i)
    grind
  mul_assoc _ _ _ := by apply End.ext; rfl
  mul_one a := by
    apply End.ext; funext x
    change a (scalar 1 x)=a x
    rw [scalar_one]
  one_mul a := by
    apply End.ext; funext x
    exact scalar_one (a x)
  right_distrib a b c := by apply End.ext; rfl
  left_distrib a b c := by
    apply End.ext; funext x
    exact a.lin.add (b x) (c x)
  zero_mul a := by
    apply End.ext; funext x
    change scalar 0 (a x)=scalar 0 x
    rw [scalar_zero,scalar_zero]
  mul_zero a := by
    apply End.ext; funext x
    change a (scalar 0 x)=scalar 0 x
    rw [scalar_zero,a.lin.zero]
  pow_zero a := rfl
  pow_succ a n := rfl
  ofNat_succ k := by
    apply End.ext; funext x i
    change (OfNat.ofNat (k+1):Rat)*x i=(OfNat.ofNat k:Rat)*x i+(1:Rat)*x i
    rw [Semiring.ofNat_succ]; grind
  ofNat_eq_natCast k := by
    change scalar (OfNat.ofNat k:Rat)=scalar (k:Rat)
    rw [Semiring.ofNat_eq_natCast]
  nsmul_eq_natCast_mul _ _ := rfl
  neg_add_cancel a := by
    apply End.ext; funext x i
    change (-1:Rat)*a x i+a x i=(0:Rat)*x i
    grind
  sub_eq_add_neg _ _ := rfl
  neg_zsmul k a := by
    apply End.ext; funext x i
    change ((-k:Int):Rat)*a x i=(-1:Rat)*((k:Rat)*a x i)
    rw [Ring.intCast_neg]; grind
  zsmul_natCast_eq_nsmul k a := by
    change mul (scalar ((k:Int):Rat)) a=mul (scalar (k:Rat)) a
    rw [Ring.intCast_natCast]
  intCast_ofNat k := by
    change scalar ((k:Int):Rat)=scalar (OfNat.ofNat k:Rat)
    rw [Ring.intCast_natCast,Semiring.ofNat_eq_natCast]
  intCast_neg k := by
    apply End.ext; funext x i
    change ((-k:Int):Rat)*x i=(-1:Rat)*((k:Rat)*x i)
    rw [Ring.intCast_neg]; grind

def basis (i : Fin n) : VecQ n := fun j=>if i=j then 1 else 0
def entry (F : End n) (i j : Fin n) : Rat := F (basis i) j

/-- Finite basis extensionality, proved by coordinate truncation. -/
theorem eq_basis {F G : End n} (e : ∀ i j, F.entry i j=G.entry i j) : F=G := by
  apply End.ext
  funext x
  have coord (i : Fin n) : F (scale (x i) (basis i))=G (scale (x i) (basis i)) := by
    rw [F.lin.mul,G.lin.mul]
    funext j
    change x i*F.entry i j=x i*G.entry i j
    rw [e]
  have part (k : Nat) (hk : k≤n) :
      F (fun j=>if j.val<k then x j else 0)=G (fun j=>if j.val<k then x j else 0) := by
    induction k with
    | zero =>
      have t : (fun j : Fin n=>if j.val<0 then x j else 0)=zero := by
        funext j; simp [zero]
      rw [t,F.lin.zero,G.lin.zero]
    | succ k ih =>
      let i : Fin n := ⟨k,by omega⟩
      have t : (fun j : Fin n=>if j.val<k+1 then x j else 0)=
          plus (fun j=>if j.val<k then x j else 0) (scale (x i) (basis i)) := by
        funext j
        by_cases h : i=j
        · subst j; simp [i,plus,scale,basis]; grind
        · have ne : j.val≠k := fun eq=>h (Fin.ext eq.symm)
          by_cases lt : j.val<k
          · simp [lt,show j.val<k+1 by omega,h,plus,scale,basis]; grind
          · simp [lt,show ¬j.val<k+1 by omega,h,plus,scale,basis]; grind
      rw [t,F.lin.add,G.lin.add,ih (by omega),coord]
  simpa only [Fin.isLt,↓reduceIte] using part n (Nat.le_refl n)

instance : DecidableEq (End n) := fun F G =>
  if h : ∀ i j, F.entry i j=G.entry i j then isTrue (eq_basis h)
  else isFalse (fun eq=>h (by subst G; intros; rfl))

/-- The basis table gives executable finite equality in both directions. -/
def ofRows (a : Fin n→Fin n→Rat) : End n where
  run x j := ((List.finRange n).map (fun i=>x i*a i j)).sum
  lin := by
    constructor
    · intro x y; funext j
      change ((List.finRange n).map (fun i=>(x i+y i)*a i j)).sum=
        ((List.finRange n).map (fun i=>x i*a i j)).sum+
          ((List.finRange n).map (fun i=>y i*a i j)).sum
      induction List.finRange n with
      | nil => simp; grind
      | cons i l ih => simp only [List.map_cons,List.sum_cons,ih]; grind
    · intro c x; funext j
      change ((List.finRange n).map (fun i=>(c*x i)*a i j)).sum=
        c*((List.finRange n).map (fun i=>x i*a i j)).sum
      induction List.finRange n with
      | nil => simp
      | cons i l ih => simp only [List.map_cons,List.sum_cons,ih]; grind

theorem entry_ofRows (a : Fin n→Fin n→Rat) (i j : Fin n) :
    (ofRows a).entry i j=a i j := by
  have single (l : List (Fin n)) (hl : l.Nodup) :
      (l.map (fun k=>basis i k*a k j)).sum=if i∈l then a i j else 0 := by
    induction l with
    | nil => simp
    | cons k l ih =>
      obtain ⟨hk,ht⟩:=List.nodup_cons.mp hl
      by_cases hi:i=k
      · subst k; rw [List.map_cons,List.sum_cons,ih ht]; simp [hk,basis]; grind
      · rw [List.map_cons,List.sum_cons,ih ht]; simp [basis,hi]; grind
  simpa [entry,ofRows] using single (List.finRange n)
    (by unfold List.Nodup; rw [List.pairwise_iff_getElem]; simp; intros; omega)

theorem table (F : End n) : ofRows F.entry=F :=
  eq_basis (entry_ofRows F.entry)

def castVec (x : Vec n) : VecQ n := fun i=>x i
def integralMap (A : ZMat n n) : End n := ofRows (fun i j=>A.entry i j)

theorem integral_entry (A : ZMat n n) (i j : Fin n) :
    (integralMap A).entry i j=(A.entry i j:Rat) := entry_ofRows _ _ _

theorem cast_basis (i : Fin n) : castVec (unitVec i)=basis i := by
  funext j; by_cases e:i=j <;> simp [castVec,unitVec,basis,e]

/-- Restriction really recovers the original additive integer map. -/
theorem integral_eval (A : ZMat n n) (x : Vec n) :
    integralMap A (castVec x)=castVec (A x) := by
  funext j
  change ((List.finRange n).map (fun i=>(x i:Rat)*(A.entry i j:Rat))).sum=(A x j:Rat)
  have he : (A x j:Rat)=(((List.finRange n).map (fun i=>x i*A.entry i j)).sum:Int) := by
    conv => lhs; rw [←A.expand]
    rfl
  rw [he]
  induction List.finRange n with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons,List.sum_cons,Rat.intCast_add,Rat.intCast_mul,ih]

theorem integralMap_inj : Function.Injective (integralMap (n:=n)) := by
  intro A B eq
  have e : A.entry=B.entry := by
    funext i j
    apply Rat.intCast_inj.mp
    rw [←integral_entry,←integral_entry,eq]
  rw [←A.expand,←B.expand,e]

theorem integral_one : integralMap (integral (Mat.id n))=(1:End n) := by
  apply eq_basis; intro i j
  change integralMap (integral (Mat.id n)) (basis i) j=scalar 1 (basis i) j
  rw [scalar_one,←cast_basis,integral_eval]
  rfl

theorem integral_comp (A B : ZMat n n) :
    integralMap (A.mul B) = integralMap B*integralMap A := by
  apply eq_basis; intro i j
  change integralMap (A.mul B) (basis i) j=
      integralMap B (integralMap A (basis i)) j
  rw [←cast_basis,integral_eval,integral_eval,integral_eval]
  rfl

theorem pow_comm_self (F : End n) (k : Nat) : F*F^k=F^k*F := by
  induction k with
  | zero => rw [pow_zero,mul_one,one_mul]
  | succ k ih => rw [pow_succ,←mul_assoc,ih,mul_assoc]

theorem integral_power (A : ZMat n n) (k : Nat) :
    integralMap (A.iter k)=integralMap A^k := by
  induction k with
  | zero => rw [ZMat.iter,integral_one,pow_zero]
  | succ k ih => rw [ZMat.iter,integral_comp,ih,pow_comm_self,pow_succ]

theorem direct_finite (F G : End n) (h : G*F=1) : F*G=1 := by
  have hl (x : VecQ n) : G (F x)=x := by
    have t:=congrFun (congrArg End.run h) x
    change G (F x)=scalar 1 x at t
    rwa [scalar_one] at t
  apply End.ext
  funext x
  have t:=Normalization.finite_linear_inverse F.lin hl x
  change F (G x)=scalar 1 x
  simpa only [scalar_one] using t

/-- Actual integral readout: the proof data are erased; if successful
the matrix is returned by applying ordinary floor to each coordinate. -/
def floorRows (F : End n) : ZMat n n := ZMat.ofRows (fun i j=>(F.entry i j).floor)

theorem floor_cast (z : Int) : (z:Rat).floor=z := by
  have lo : z≤(z:Rat).floor := Rat.le_floor_iff.mpr (by grind)
  have hi : (z:Rat).floor<z+1 := Rat.floor_lt_iff.mpr (by rw [Rat.intCast_add]; grind)
  omega

theorem integral_floor (A : ZMat n n) : floorRows (integralMap A)=A := by
  unfold floorRows
  have eq : (fun i j=>((integralMap A).entry i j).floor)=A.entry := by
    funext i j; rw [integral_entry,floor_cast]
  rw [eq,A.expand]

def integralTest (F : End n) : Bool := decide (integralMap (floorRows F)=F)

theorem integralTest_exact (F : End n) :
    integralTest F=true ↔ ∃ z : ZMat n n, integralMap z=F := by
  unfold integralTest
  rw [decide_eq_true_eq]
  exact ⟨fun e=>⟨_,e⟩,fun ⟨z,e⟩=>by subst F; rw [integral_floor]⟩

def encoding (n : Nat) : FibreOperations.Encoding (End n) n :=
  ⟨integralMap,integral_one,integral_comp,integral_power,direct_finite⟩

#print axioms eq_basis
#print axioms integral_eval
#print axioms integralTest_exact
#print axioms encoding

end End
end SFTDimension.OrderGraph.RationalCoordinate
