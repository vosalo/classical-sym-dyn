import SFTDimension.SeriesSmallEdge
import SFTDimension.LoopTracking

/-! Concrete formal power-series matrix algebra and weighted finite
mass estimates. Infinite estimates mean bounds at every finite cutoff. -/
namespace SFTDimension.AnalyticMatrix
open Lean.Grind Semiring Std SeriesInverse SeriesDeterminant
open IntegralRounding (sum sum_zero sum_add sum_pick magnitude power_nonneg)
attribute [local instance] Semiring.natCast Ring.intCast

abbrev M (K : Type) (d : Nat) := SeriesDeterminant.Mat K d
variable {K : Type} [CommRing K] {d : Nat}

def add (A B : M K d) : M K d := fun i j l => A i j l+B i j l
def neg (A : M K d) : M K d := fun i j l => -A i j l
def sub (A B : M K d) : M K d := add A (neg B)
def I : M K d := identity K d

theorem right_id (A : M K d) : compose A I = A := by
  funext i j n
  unfold compose
  rw [←sum_pick j (A i j n)]
  apply congrArg (sum d)
  funext k
  by_cases h : k=j
  · subst k; simp [I,identity,mul_unit]
  · simp [I,identity,h,comm (A i k),zero_left]

theorem left_id (A : M K d) : compose I A=A := identity_left _

theorem mul_assocM (A B C : M K d) : compose (compose A B) C=compose A (compose B C) := by
  funext i j n
  unfold compose
  simp only [distribute]
  have t (k : Fin d) : mul (A i k) (fun n => sum d (fun l => mul (B k l) (C l j) n)) =
      fun n => sum d (fun l => mul (A i k) (mul (B k l) (C l j)) n) := by
    rw [comm,distribute]
    funext n; apply congrArg (sum d); funext l; rw [comm]
  simp only [t,SeriesDeterminant.assoc]
  exact swap_sum _

theorem mul_add_left (A B C : M K d) : compose (add A B) C=add (compose A C) (compose B C) := by
  funext i j n
  unfold compose add
  simp only [SeriesDeterminant.left_add,sum_add]

theorem mul_add_right (A B C : M K d) : compose A (add B C)=add (compose A B) (compose A C) := by
  funext i j n
  unfold compose add
  simp only [SeriesDeterminant.right_add,sum_add]

theorem mul_neg_left (A B : M K d) : compose (neg A) B=neg (compose A B) := by
  have h := mul_add_left A (neg A) B
  have e : add A (neg A) = fun _ _ _ => 0 := by funext i j n; unfold add neg; grind
  rw [e] at h
  have z : compose (fun _ _ _ => 0) B = fun _ _ _ => 0 := by
    funext i j n; unfold compose; apply sum_zero; intro k; rw [zero_left]
  rw [z] at h
  funext i j n; have u := congrFun (congrFun (congrFun h i) j) n
  unfold add at u; change compose (neg A) B i j n = -compose A B i j n; grind

theorem mul_neg_right (A B : M K d) : compose A (neg B)=neg (compose A B) := by
  funext i j n
  unfold compose neg
  have e (k : Fin d) : mul (A i k) (fun n => -B k j n) n= -mul (A i k) (B k j) n := by
    rw [comm,left_neg,comm (B k j)]
  simp only [e]
  have q (m : Nat) (f : Fin m → K) : sum m (fun k => -f k) = -sum m f := by
    induction m with
    | zero => simp [sum]; grind
    | succ m ih => simp only [sum,ih]; grind
  exact q _ _

theorem mul_sub_left (A B C : M K d) : compose (sub A B) C=sub (compose A C) (compose B C) := by
  unfold sub; rw [mul_add_left,mul_neg_left]

theorem mul_sub_right (A B C : M K d) : compose A (sub B C)=sub (compose A B) (compose A C) := by
  unfold sub; rw [mul_add_right,mul_neg_right]

section Mass
variable [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {r b c : K} {A B : M K d}


omit [DecidableLE K] in
theorem full_triangle {x y : Nat → K} (hx : ∀ i, 0≤x i) (hy : ∀ i, 0≤y i) (n : Nat) :
    total n (mul x y) ≤ total n x*total n y := by
  induction n generalizing y with
  | zero => rw [initial,initial,initial,zero_mul]; exact IsPreorder.le_refl _
  | succ n ih =>
    have e : total (n+1) (mul x y) = total (n+1) x*y 0 + total n (mul x (tail y)) := by
      rw [first (n:=n) (f:=mul x y),at_zero]
      have eq : (fun i => mul x y (i+1)) = fun i => x (i+1)*y 0+mul x (tail y) i := funext (at_next x y)
      rw [eq,total_add,total_mul,←add_assoc,←right_distrib,←first]
    rw [e,first (n:=n) (f:=y),left_distrib]
    have le : total n x ≤ total (n+1) x := by rw [last]; have := hx n; grind
    exact OrderedAdd.add_le_add (IsPreorder.le_refl _)
      (IsPreorder.le_trans _ _ _ (ih (fun i => hy (i+1)))
        (OrderedRing.mul_le_mul_of_nonneg_right le (positive (fun i => hy (i+1)) n)))

theorem scalar_product (hr : 0≤r) (x y : Nat → K) (n : Nat) :
    mass r (mul x y) n ≤ mass r x n*mass r y n := by
  unfold mass
  have w (i : Nat) : weight r (mul x y) i ≤ mul (weight r x) (weight r y) i := by
    unfold mul weight
    have e := OrderedRing.mul_le_mul_of_nonneg_right (mag_sum (fun j : Fin (i+1) => x (i-j.val)*y j.val)) (power_nonneg hr i)
    change magnitude (total (i+1) (fun j => x (i-j)*y j))*r^i ≤ total (i+1) (fun j => magnitude (x (i-j)*y j))*r^i at e
    rw [← total_mul] at e
    apply IsPreorder.le_trans _ _ _ e
    apply monotone
    intro j hj
    have eq : r^i = r^(i-j)*r^j := by rw [←pow_add,Nat.sub_add_cancel (by omega)]
    rw [mag_mul,eq]
    grind
  exact IsPreorder.le_trans _ _ _ (monotone (fun i _ => w i)) (full_triangle (weight_nonneg hr x) (weight_nonneg hr y) n)

theorem mass_sum_exact (hr : 0≤r) (m n : Nat) (x : Fin m → Nat → K) :
    mass r (fun i => sum m (fun j => x j i)) n ≤ sum m (fun j => mass r (x j) n) := by
  induction m with
  | zero =>
    have e : mass r (fun _ => 0) n=0 := by
      apply sum_zero; intro i; simp [weight,magnitude,show (0:K)≤0 from IsPreorder.le_refl _]; grind
    simpa only [sum,e] using (IsPreorder.le_refl (0:K))
  | succ m ih =>
    simp only [sum]
    exact IsPreorder.le_trans _ _ _ (mass_add hr _ _ n)
      (OrderedAdd.add_le_add (ih (fun j => x j.castSucc)) (IsPreorder.le_refl _))

-- Row sum of finite-prefix entry masses. The bound is uniform over all cutoffs.
def NormBound (r b : K) (A : M K d) : Prop :=
  ∀ n i, sum d (fun j => mass r (A i j) n) ≤ b

omit [LT K] [LawfulOrderLT K] [OrderedRing K] in
theorem norm_mono (h : NormBound r b A) (le : b≤c) : NormBound r c A := fun n i =>
  IsPreorder.le_trans _ _ _ (h n i) le

theorem norm_add (hr : 0≤r) (x : NormBound r b A) (y : NormBound r c B) :
    NormBound r (b+c) (add A B) := by
  intro n i
  have t := sum_mono (f:=fun j => mass r (add A B i j) n)
    (g:=fun j => mass r (A i j) n+mass r (B i j) n) (fun j => mass_add hr _ _ n)
  rw [sum_add] at t
  exact IsPreorder.le_trans _ _ _ t (OrderedAdd.add_le_add (x n i) (y n i))


omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] in
theorem sum_mul_scalar (m : Nat) (f : Fin m → K) (z : K) :
    sum m (fun j => f j*z) = sum m f*z := by
  induction m with
  | zero => simp [sum]; grind
  | succ m ih => rw [sum,ih,sum,right_distrib]

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] in
theorem sum_scalar_mul (m : Nat) (f : Fin m → K) (z : K) :
    sum m (fun j => z*f j) = z*sum m f := by
  induction m with
  | zero => simp [sum]; grind
  | succ m ih => rw [sum,ih,sum,left_distrib]

theorem norm_mul (hr : 0≤r) (bc : 0≤c) (x : NormBound r b A) (y : NormBound r c B) :
    NormBound r (b*c) (compose A B) := by
  intro n i
  have t := sum_mono (f:=fun j => mass r (compose A B i j) n)
    (g:=fun j => sum d (fun k => mass r (A i k) n*mass r (B k j) n)) (fun j =>
      IsPreorder.le_trans _ _ _ (mass_sum_exact hr d n _) (sum_mono (fun k => scalar_product hr _ _ n)))
  rw [swap_sum] at t
  have e (k : Fin d) : (sum d fun j => mass r (A i k) n*mass r (B k j) n) ≤ mass r (A i k) n*c := by
    rw [sum_scalar_mul]
    exact OrderedRing.mul_le_mul_of_nonneg_left (y n k) (mass_nonneg hr (A i k) n)
  have u := sum_mono e
  rw [sum_mul_scalar] at u
  exact IsPreorder.le_trans _ _ _ t (IsPreorder.le_trans _ _ _ u (OrderedRing.mul_le_mul_of_nonneg_right (x n i) bc))

omit [LT K] [LawfulOrderLT K] [OrderedRing K] in
theorem mass_zero (r : K) (n : Nat) : mass r (fun _ => 0) n=0 := by
  apply sum_zero; intro i; simp [weight,magnitude,show (0:K)≤0 from IsPreorder.le_refl _]; grind

theorem mass_unit (r : K) (n : Nat) : mass r (unit K) n ≤ 1 := by
  cases n with
  | zero => rw [mass,initial]; have := OrderedRing.zero_lt_one (R:=K); grind
  | succ n =>
    rw [mass,first]
    have e : (fun i => weight r (unit K) (i+1))=fun _ => 0 := by
      funext i; simp [weight,unit,magnitude,show (0:K)≤0 from IsPreorder.le_refl _]; grind
    rw [e]
    have u := sum_zero (fun _ : Fin n => (0:K)) (fun _ => rfl)
    have v : weight r (unit K) 0=1 := by
      have := OrderedRing.zero_lt_one (R:=K)
      simp only [weight,unit,if_true,pow_zero]; unfold magnitude; split <;> grind
    rw [v,show total n (fun _ => (0:K))=0 from u,add_zero]
    exact IsPreorder.le_refl _

theorem norm_I (r : K) : NormBound (d:=d) r 1 (I : M K d) := by
  intro n i
  have e (j : Fin d) : mass r ((I : M K d) i j) n = if j=i then mass r (unit K) n else 0 := by
    by_cases h : j=i
    · subst j; simp [I,identity]
    · simp [I,identity,h,Ne.symm h,mass_zero]
  simp only [e,sum_pick]; exact mass_unit r n

omit [LT K] [LawfulOrderLT K] [OrderedRing K] in
theorem norm_zero (r : K) : NormBound (d:=d) r 0 (fun _ _ _ => (0:K)) := by
  intro n i; simp only [mass_zero,sum_zero _ (fun _ => rfl)]; exact IsPreorder.le_refl _

theorem norm_neg (x : NormBound r b A) : NormBound r b (neg A) := by
  intro n i
  have e (j : Fin d) : mass r (neg A i j) n=mass r (A i j) n := by
    unfold mass weight neg; simp only [mag_neg]
  simp only [e]; exact x n i

theorem norm_sub (hr : 0≤r) (x : NormBound r b A) (y : NormBound r c B) :
    NormBound r (b+c) (sub A B) := norm_add hr x (norm_neg y)

structure Unit (K : Type) [CommRing K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] (d : Nat) (r : {x : K // 0≤x}) where
  f : M K d
  g : M K d
  left : compose g f=I
  right : compose f g=I
  bounded : ∃ b, 0≤b ∧ NormBound r.val b f ∧ NormBound r.val b g

namespace Unit
variable {r : {x : K // 0≤x}}

def prod (x y : Unit K d r) : Unit K d r where
  f := compose x.f y.f
  g := compose y.g x.g
  left := by rw [mul_assocM,←mul_assocM x.g,x.left,left_id,y.left]
  right := by rw [mul_assocM,←mul_assocM y.f,y.right,left_id,x.right]
  bounded := by
    obtain ⟨b,hb,hf,hg⟩ := x.bounded
    obtain ⟨c,hc,kf,kg⟩ := y.bounded
    exact ⟨b*c,OrderedRing.mul_nonneg hb hc,norm_mul r.property hc hf kf,by
      have e := norm_mul r.property hb kg hg; rwa [show c*b=b*c by grind] at e⟩


def ident : Unit K d r where
  f := I
  g := I
  left := left_id _
  right := left_id _
  bounded := ⟨1,by have := OrderedRing.zero_lt_one (R:=K); grind,norm_I _,norm_I _⟩

def flip (x : Unit K d r) : Unit K d r where
  f := x.g
  g := x.f
  left := x.right
  right := x.left
  bounded := by obtain ⟨b,hb,hf,hg⟩ := x.bounded; exact ⟨b,hb,hg,hf⟩

instance : Mul (Unit K d r) := ⟨prod⟩
instance : One (Unit K d r) := ⟨ident⟩
instance : Inv (Unit K d r) := ⟨flip⟩

theorem ext {x y : Unit K d r} (hf : x.f=y.f) : x=y := by
  have hg : x.g=y.g := by
    calc
      x.g = compose x.g I := (right_id _).symm
      _ = compose x.g (compose y.f y.g) := by rw [y.right]
      _ = y.g := by rw [←hf,←mul_assocM,x.left,left_id]
  cases x; cases y; simp_all

instance : LayerSymbol.Laws (Unit K d r) where
  assoc x y z := ext (mul_assocM x.f y.f z.f)
  one_mul x := ext (left_id x.f)
  mul_one x := ext (right_id x.f)
  left_inv x := ext x.left
  right_inv x := ext x.right

end Unit

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] in
theorem sub_self (A : M K d) : sub A A=fun _ _ _ => 0 := by
  funext i j n; unfold sub add neg; grind

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] in
theorem add_sub (A B : M K d) : add A (sub B A)=B := by
  funext i j n; unfold sub add neg; grind

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] in
theorem sub_product (A B X Y : M K d) :
    sub (compose A B) (compose X Y)=add (compose (sub A X) Y) (compose A (sub B Y)) := by
  rw [mul_sub_left,mul_sub_right]
  funext i j n; unfold sub add neg; grind

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] in
theorem diff_product (A B : M K d) :
    sub (compose A B) I=add (add (sub A I) (sub B I)) (compose (sub A I) (sub B I)) := by
  rw [mul_sub_left,mul_sub_right,mul_sub_right,right_id,left_id,left_id]
  funext i j n; unfold sub add neg; grind

theorem norm_product_diff (hr : 0≤r) (hc : 0≤c)
    (x : NormBound r b (sub A I)) (y : NormBound r c (sub B I)) :
    NormBound r (b+c+b*c) (sub (compose A B) I) := by
  rw [diff_product]; exact norm_add hr (norm_add hr x y) (norm_mul hr hc x y)

/-- Weighted finite-mass convergence, in a form that avoids division
in the scalar ordered ring. Over an ordered field it is precisely the
usual epsilon convergence, tested against arbitrary fixed constants. -/
def Approaches (r : K) (f : Nat → M K d) (x : M K d) : Prop :=
  ∀ ε : K, 0<ε → ∀ C : K, 0≤C → LoopTracking.Late
    (fun n => ∃ a : K, 0≤a ∧ NormBound r a (sub (f n) x) ∧ C*a≤ε)

namespace Approaches
variable {f g : Nat → M K d} {x y : M K d}

theorem constant (r : K) (x : M K d) : Approaches r (fun _ => x) x := by
  intro ε hp C hc
  exact ⟨0,fun _ _ => ⟨0,by grind,by rw [sub_self]; exact norm_zero r,by grind⟩⟩

theorem bounded (hr : 0≤r) (h : Approaches r f x) (m : NormBound r b x) :
    LoopTracking.Late (fun n => NormBound r (b+1) (f n)) := by
  have one : (0:K)<1 := OrderedRing.zero_lt_one
  apply (h 1 one 1 (by grind)).imp
  intro n ⟨a,ha,u,v⟩
  have t := norm_add hr m u
  rw [add_sub] at t
  exact norm_mono t (by grind)

theorem product (hr : 0≤r) (h : Approaches r f x) (k : Approaches r g y)
    (hb : 0≤b) (hc : 0≤c) (bx : NormBound r b x) (byy : NormBound r c y) :
    Approaches r (fun n => compose (f n) (g n)) (compose x y) := by
  intro ε he C hC
  have one : (0:K)<1 := OrderedRing.zero_lt_one
  have h1 := h ε he ((C+C)*c) (OrderedRing.mul_nonneg (by grind) hc)
  have hb1 : 0≤b+1 := by grind
  have h2 := k ε he ((C+C)*(b+1)) (OrderedRing.mul_nonneg (by grind) hb1)
  apply ((h1.both h2).both (bounded hr h bx)).imp
  rintro n ⟨⟨⟨a,ha,fa,ca⟩,⟨z,hz,gz,cz⟩⟩,fn⟩
  refine ⟨a*c+(b+1)*z,?_,?_,?_⟩
  · have := OrderedRing.mul_nonneg ha hc; have := OrderedRing.mul_nonneg hb1 hz; grind
  · rw [sub_product]
    exact norm_add hr (norm_mul hr hc fa byy) (norm_mul hr hz fn gz)
  · rw [show (C+C)*c*a=C*(a*c)+C*(a*c) by grind] at ca
    rw [show (C+C)*(b+1)*z=C*((b+1)*z)+C*((b+1)*z) by grind] at cz
    rw [left_distrib]
    grind

end Approaches

/-- The symmetric geometric balls in the actual finite-mass unit group. -/
def rad (δ : K) (n : Nat) : K := (1+δ)^n-1

omit [DecidableLE K] in
theorem rad_nonneg {δ : K} (hδ : 0≤δ) (n : Nat) : 0≤rad δ n := by
  unfold rad
  have t : 1≤(1+δ)^n := by
    induction n with
    | zero => rw [pow_zero]; exact IsPreorder.le_refl _
    | succ n ih =>
      rw [pow_succ]
      have h := OrderedRing.mul_le_mul_of_nonneg_right ih (by grind : 0≤1+δ)
      rw [one_mul] at h
      grind
  grind

omit [DecidableLE K] in
theorem rad_mono {δ : K} (hδ : 0≤δ) {i j : Nat} (h : i≤j) : rad δ i≤rad δ j := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction k with
  | zero => exact IsPreorder.le_refl _
  | succ k ih =>
    have t := rad_nonneg hδ (i+k)
    have h := OrderedRing.mul_le_mul_of_nonneg_left (by grind : 1≤1+δ)
      (by unfold rad at t; grind : 0≤(1+δ)^(i+k))
    rw [mul_one] at h
    have e : rad δ (i+k+1) = (1+δ)^(i+k)*(1+δ)-1 := by rw [rad,pow_succ]
    rw [Nat.add_succ,e]
    unfold rad at ih ⊢
    grind

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] in
theorem rad_add (δ : K) (i j : Nat) :
    rad δ (i+j)=rad δ i+rad δ j+rad δ i*rad δ j := by
  unfold rad
  rw [pow_add]
  grind

def SymBall {r : {x : K // 0≤x}} (δ : K) (n : Nat) (x : Unit K d r) : Prop :=
  NormBound r.val (rad δ n) (sub x.f I) ∧ NormBound r.val (rad δ n) (sub x.g I)

def UnitApproaches {r : {x : K // 0≤x}} (f : Nat → Unit K d r) (x : Unit K d r) : Prop :=
  Approaches r.val (fun n => (f n).f) x.f ∧ Approaches r.val (fun n => (f n).g) x.g

/-- All analytic control axioms used in the loop tracker hold for actual
units of the finite-mass formal series matrix algebra. -/
def control {r : {x : K // 0≤x}} (δ : K) (hδ : 0<δ) : LoopTracking.Control (Unit K d r) where
  ball := SymBall δ
  one := by
    change NormBound r.val (rad δ 0) (sub I I) ∧ NormBound r.val (rad δ 0) (sub I I)
    rw [sub_self,show rad δ 0=0 by unfold rad; rw [pow_zero]; grind]
    exact ⟨norm_zero r.val,norm_zero r.val⟩
  mono h e := ⟨norm_mono e.1 (rad_mono (by grind) h),norm_mono e.2 (rad_mono (by grind) h)⟩
  mul := by
    intro i j x y e f
    change NormBound r.val (rad δ (i+j)) (sub (compose x.f y.f) I) ∧
      NormBound r.val (rad δ (i+j)) (sub (compose y.g x.g) I)
    rw [rad_add]
    refine ⟨norm_product_diff r.property (rad_nonneg (by grind) _) e.1 f.1,?_⟩
    rw [show rad δ i+rad δ j+rad δ i*rad δ j=rad δ j+rad δ i+rad δ j*rad δ i by grind]
    exact norm_product_diff r.property (rad_nonneg (by grind) _) f.2 e.2
  inv := fun e => ⟨e.2,e.1⟩
  lim := UnitApproaches
  const x := ⟨Approaches.constant r.val x.f,Approaches.constant r.val x.g⟩
  times := by
    intro f g x y e h
    obtain ⟨b,hb,bf,bg⟩ := x.bounded
    obtain ⟨c,hc,cf,cg⟩ := y.bounded
    exact ⟨Approaches.product r.property e.1 h.1 hb hc bf cf,
      Approaches.product r.property h.2 e.2 hc hb cg bg⟩
  inverse := fun h => ⟨h.2,h.1⟩
  small := by
    intro f h
    have p := h.1 δ hδ 1 OrderedRing.zero_le_one
    have q := h.2 δ hδ 1 OrderedRing.zero_le_one
    apply (p.both q).imp
    rintro n ⟨⟨a,_,af,ha⟩,⟨b,_,bf,hb⟩⟩
    have e : rad δ 1=δ := by unfold rad; rw [pow_succ,pow_zero,one_mul]; grind
    rw [one_mul] at ha hb
    exact ⟨norm_mono af (by rw [e]; exact ha),norm_mono bf (by rw [e]; exact hb)⟩


/-- The two elementary scalar order properties used for truncation.
These hold in every Archimedean ordered field; they do not assert
completeness or existence of a sum of an infinite series. -/
structure Arch (K : Type) [CommRing K] [LE K] [LT K] : Prop where
  unbounded : ∀ e : K, 0<e → ∀ b : K, ∃ k : Nat, b < (k:K)*e
  small : ∀ e : K, 0<e → ∀ C : K, 0≤C → ∃ a : K, 0<a ∧ C*a≤e

omit [DecidableLE K] in
theorem monotone_tails (arch : Arch K) (s : Nat → K) (bounded : ∀ n, s n≤b)
    (ε : K) (he : 0<ε) :
    ∃ N, ∀ n, N≤n → s n-s N≤ε := by
  classical
  by_cases h : ∃ N, ∀ n, N≤n → s n-s N≤ε
  · exact h
  exfalso
  have step (N : Nat) : ∃ n, N≤n ∧ ε<s n-s N := by
    by_cases hn : ∃ n, N≤n ∧ ε<s n-s N
    · exact hn
    exfalso
    apply h
    refine ⟨N,fun n le => ?_⟩
    by_cases hn2 : s n-s N≤ε
    · exact hn2
    exact False.elim (hn ⟨n,le,by grind⟩)
  have run (k : Nat) : ∃ n, (k:K)*ε≤s n-s 0 := by
    induction k with
    | zero => exact ⟨0,by grind⟩
    | succ k ih =>
      obtain ⟨N,hN⟩ := ih
      obtain ⟨n,_,hn⟩ := step N
      refine ⟨n,?_⟩
      rw [show ((k+1:Nat):K)=(k:K)+1 by exact Semiring.natCast_succ k, right_distrib,one_mul]
      grind
  obtain ⟨k,hk⟩ := arch.unbounded ε he (b-s 0)
  obtain ⟨n,hn⟩ := run k
  have := bounded n
  grind

/-- Truncation sets all coefficients at and above N to zero. -/
def cut (A : M K d) (N : Nat) : M K d := fun i j l => if l<N then A i j l else 0

def rowMass (r : K) (A : M K d) (i : Fin d) (n : Nat) : K :=
  sum d (fun j => mass r (A i j) n)

theorem mass_monotone (hr : 0≤r) (x : Nat → K) {n m : Nat} (h : n≤m) :
    mass r x n≤mass r x m := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction k with
  | zero => exact IsPreorder.le_refl _
  | succ k ih =>
    rw [Nat.add_succ]
    change mass r x n ≤ total (n+k+1) (weight r x)
    rw [last]
    have t := weight_nonneg hr x (n+k)
    unfold mass at ih ⊢
    grind

theorem row_monotone (hr : 0≤r) (A : M K d) (i : Fin d) {n m : Nat} (h : n≤m) :
    rowMass r A i n≤rowMass r A i m := sum_mono (fun j => mass_monotone hr (A i j) h)

theorem tail_entry (r : K) (A : M K d) (i j : Fin d) (N n : Nat) :
    mass r (sub (cut A N) A i j) n =
      mass r (A i j) n-mass r (A i j) (min n N) := by
  induction n with
  | zero => simp [mass,initial]; grind
  | succ n ih =>
    have e : weight r (sub (cut A N) A i j) n =
        if n<N then 0 else weight r (A i j) n := by
      by_cases h : n<N
      · simp [weight,sub,add,neg,cut,h,magnitude]; grind
      · simp only [weight,sub,add,neg,cut,if_neg h]
        rw [show (0:K)+ -A i j n= -A i j n by grind,mag_neg]
    rw [show mass r (sub (cut A N) A i j) (n+1)=mass r (sub (cut A N) A i j) n + weight r (sub (cut A N) A i j) n by unfold mass; rw [last],ih,e]
    rw [show mass r (A i j) (n+1) = mass r (A i j) n+weight r (A i j) n by unfold mass; rw [last]]
    by_cases h : n<N
    · simp [h,Nat.min_eq_left (by omega : n≤N), Nat.min_eq_left (by omega : n+1≤N)]
      rw [show mass r (A i j) (n+1) = mass r (A i j) n+weight r (A i j) n by unfold mass; rw [last]]
      grind
    · simp [h,Nat.min_eq_right (by omega : N≤n),Nat.min_eq_right (by omega : N≤n+1)]
      grind

theorem row_tail (r : K) (A : M K d) (i : Fin d) (N n : Nat) :
    rowMass r (sub (cut A N) A) i n=rowMass r A i n-rowMass r A i (min n N) := by
  unfold rowMass
  simp only [tail_entry]
  rw [show (fun j => mass r (A i j) n-mass r (A i j) (min n N)) =
       (fun j => mass r (A i j) n+(-1)*mass r (A i j) (min n N)) by funext j; grind,
       sum_add,sum_scalar_mul]
  grind

/-- Bounded finite coefficient mass suffices for norm convergence of
truncations. No infinite summation or choice of a limit is needed. -/
theorem cut_approaches (arch : Arch K) (hr : 0≤r) (A : M K d) (hb : NormBound r b A) :
    Approaches r (cut A) A := by
  intro ε he C hC
  obtain ⟨a,ha,ca⟩ := arch.small ε he C hC
  have t (j : Nat) (hj : j<d) :
      LoopTracking.Late (fun N => ∀ n, N≤n →
        rowMass r A ⟨j,hj⟩ n-rowMass r A ⟨j,hj⟩ N≤a) := by
    obtain ⟨N,hN⟩ := monotone_tails arch (rowMass r A ⟨j,hj⟩) (fun n => hb n _) a ha
    refine ⟨N,fun M hm n hn => ?_⟩
    have le := row_monotone hr A ⟨j,hj⟩ hm
    have lim := hN n (by omega)
    grind
  have tt (j : Nat) (hj : j<d) : LoopTracking.Late
      (fun N => ∀ i : Fin d, i.val=j → ∀ n, N≤n → rowMass r A i n-rowMass r A i N≤a) := by
    apply (t j hj).imp
    intro N h i eq n hn
    have e : i=(⟨j,hj⟩ : Fin d) := Fin.ext eq
    subst i
    exact h n hn
  apply (LoopTracking.Late.finite tt).imp
  intro N h
  refine ⟨a,by grind,?_,ca⟩
  intro n i
  change rowMass r (sub (cut A N) A) i n≤a
  rw [row_tail]
  by_cases hn : N≤n
  · rw [Nat.min_eq_right hn]
    exact h i.val i.isLt i rfl n hn
  · rw [Nat.min_eq_left (by omega : n≤N)]
    grind


def sparse (i j : Fin d) (x : Nat → K) : M K d := fun k l n =>
  if k=i ∧ l=j then x n else 0

def shear (i j : Fin d) (x : Nat → K) : M K d := add I (sparse i j x)

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] in
theorem elementary_eq (f : Factor K d) : elementary f=shear f.target f.source f.label := by
  funext k l n
  unfold elementary shear addRow add sparse I identity
  by_cases h : k=f.target
  · subst k
    by_cases h' : f.source=l
    · subst l; simp [mul_unit]
    · simp only [if_neg h',if_true,true_and]
      rw [comm f.label,zero_left]; grind
  · simp [h]; grind

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] in
theorem shear_cancel (i j : Fin d) (ne : i≠j) (x : Nat → K) :
    compose (shear i j (fun n => -x n)) (shear i j x)=I := by
  rw [←elementary_eq ⟨i,j,ne,fun n => -x n⟩,←elementary_eq ⟨i,j,ne,x⟩]
  unfold elementary
  rw [compose_addRow,identity_left,undo _ _ _ ne]; rfl

omit [LT K] [LawfulOrderLT K] [OrderedRing K] in
theorem sparse_norm (i j : Fin d) (x : Nat → K) (hb : 0≤b) (h : ∀ n, mass r x n≤b) :
    NormBound r b (sparse i j x) := by
  intro n k
  by_cases eq : k=i
  · subst k
    have e (l : Fin d) : mass r (sparse i j x i l) n=if l=j then mass r x n else 0 := by
      by_cases hl : l=j
      · subst l; rw [if_pos rfl]; congr 1; funext m; simp [sparse]
      · rw [if_neg hl,show sparse i j x i l=(fun _ => 0) by funext m; simp [sparse,hl],mass_zero]
    simp only [e,sum_pick]; exact h n
  · have e (l : Fin d) : mass r (sparse i j x k l) n=0 := by rw [show sparse i j x k l=(fun _ => 0) by funext m; simp [sparse,eq],mass_zero]
    rw [sum_zero _ e]; exact hb

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] in
theorem shear_deviation (i j : Fin d) (x : Nat → K) :
    sub (shear i j x) I=sparse i j x := by
  funext k l n; unfold sub shear add neg; grind

/-- An elementary integral or nonintegral series root as a genuine
unit, with its polynomial truncation and inverse sharing the same bound. -/
def rootUnit {r : {x : K // 0≤x}} (i j : Fin d) (ne : i≠j) (x : Nat → K)
    (bound : ∃ b, 0≤b ∧ ∀ n, mass r.val x n≤b) : Unit K d r where
  f := shear i j x
  g := shear i j (fun n => -x n)
  left := shear_cancel i j ne x
  right := by
    have t := shear_cancel i j ne (fun n => -x n)
    rw [show (fun n => - -x n)=x by funext n; grind] at t
    exact t
  bounded := by
    obtain ⟨b,hb,h⟩ := bound
    have e : ∀ n, mass r.val (fun n => -x n) n≤b := by
      intro n
      have e : weight r.val (fun n => -x n)=weight r.val x := by funext k; unfold weight; rw [mag_neg]
      unfold mass at *
      rw [e]; exact h n
    exact ⟨1+b,by have := OrderedRing.zero_le_one (R:=K); grind,
      norm_add r.property (norm_I r.val) (sparse_norm i j x hb h),
      norm_add r.property (norm_I r.val) (sparse_norm i j _ hb e)⟩

def cutLabel (N : Nat) (x : Nat → K) : Nat → K := fun n => if n<N then x n else 0

theorem cut_label_bound (hr : 0≤r) (x : Nat → K) (N n : Nat) :
    mass r (cutLabel N x) n≤mass r x n := by
  apply monotone
  intro k hk
  unfold weight cutLabel
  split
  · exact IsPreorder.le_refl _
  · rw [show magnitude (0:K)=0 by simp [magnitude,IsPreorder.le_refl],zero_mul]
    exact weight_nonneg hr x k

def rootCut {r : {x : K // 0≤x}} (i j : Fin d) (ne : i≠j) (x : Nat → K)
    (bound : ∃ b, 0≤b ∧ ∀ n, mass r.val x n≤b) (N : Nat) : Unit K d r :=
  rootUnit i j ne (cutLabel N x) (by
    obtain ⟨b,hb,h⟩ := bound
    exact ⟨b,hb,fun n => IsPreorder.le_trans _ _ _ (cut_label_bound r.property x N n) (h n)⟩)

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] in
theorem shear_cut_diff (i j : Fin d) (x : Nat → K) (N : Nat) :
    sub (shear i j (cutLabel N x)) (shear i j x)=sub (cut (sparse i j x) N) (sparse i j x) := by
  funext k l m
  unfold sub shear add neg cut sparse cutLabel
  split <;> split <;> grind

theorem root_cut_approaches (arch : Arch K) {r : {x : K // 0≤x}} (i j : Fin d) (ne : i≠j) (x : Nat → K)
    (bound : ∃ b, 0≤b ∧ ∀ n, mass r.val x n≤b) :
    UnitApproaches (rootCut (r:=r) i j ne x bound) (rootUnit i j ne x bound) := by
  obtain ⟨b,hb,h⟩ := bound
  constructor
  · intro ε he C hC
    apply (cut_approaches arch r.property (sparse i j x) (sparse_norm i j x hb h) ε he C hC).imp
    intro N ⟨a,ha,u,v⟩
    refine ⟨a,ha,?_,v⟩
    change NormBound r.val a (sub (shear i j (cutLabel N x)) (shear i j x))
    rwa [shear_cut_diff]
  · have hh : ∀ n, mass r.val (fun n => -x n) n≤b := by
      intro n
      have e : weight r.val (fun n => -x n)=weight r.val x := by funext k; unfold weight; rw [mag_neg]
      unfold mass at *; rw [e]; exact h n
    intro ε he C hC
    apply (cut_approaches arch r.property (sparse i j (fun n => -x n)) (sparse_norm i j _ hb hh) ε he C hC).imp
    intro N ⟨a,ha,u,v⟩
    refine ⟨a,ha,?_,v⟩
    change NormBound r.val a (sub (shear i j (fun n => -cutLabel N x n)) (shear i j (fun n => -x n)))
    rw [show (fun n => -cutLabel N x n)=cutLabel N (fun n => -x n) by funext n; unfold cutLabel; split <;> grind,
      shear_cut_diff]
    exact u


/-- Coefficientwise substitution t ↦ σt. -/
def dilate (σ : K) (A : M K d) : M K d := fun i j n => A i j n*σ^n

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] in
theorem dilate_mul (σ : K) (A B : M K d) :
    dilate σ (compose A B)=compose (dilate σ A) (dilate σ B) := by
  funext i j n
  unfold dilate compose
  rw [←sum_mul_scalar]
  apply congrArg (sum d)
  funext k
  unfold mul
  rw [←total_mul]
  apply total_congr
  intro l hl
  have e : σ^n=σ^(n-l)*σ^l := by rw [←pow_add,Nat.sub_add_cancel (by omega)]
  rw [e]; grind

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] in
theorem dilate_I (σ : K) : dilate σ (I : M K d)=I := by
  funext i j n
  unfold dilate I identity
  by_cases h : i=j
  · subst j
    cases n with
    | zero => simp [unit,pow_zero,mul_one]
    | succ n => simp [unit]; grind
  · simp [h]; grind

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] in
theorem dilate_sub (σ : K) (A B : M K d) :
    dilate σ (sub A B)=sub (dilate σ A) (dilate σ B) := by
  funext i j n; unfold dilate sub add neg; grind

omit [DecidableLE K] in
theorem power_le_one {σ : K} (h : 0≤σ) (le : σ≤1) (n : Nat) : σ^n≤1 := by
  induction n with
  | zero => rw [pow_zero]; exact IsPreorder.le_refl _
  | succ n ih =>
    rw [pow_succ]
    have t := OrderedRing.mul_le_mul_of_nonneg_right ih h
    rw [one_mul] at t
    grind

theorem dilate_norm {σ : K} (h : 0≤σ) (le : σ≤1) (hr : 0≤r) (g : NormBound r b A) :
    NormBound r b (dilate σ A) := by
  intro n i
  apply IsPreorder.le_trans _ _ _ (sum_mono (g:=fun j => mass r (A i j) n) ?_) (g n i)
  intro j
  apply monotone
  intro k hk
  unfold weight dilate
  rw [mag_mul,show magnitude (σ^k)=σ^k by unfold magnitude; rw [if_pos (power_nonneg h k)]]
  have t := OrderedRing.mul_le_mul_of_nonneg_left (power_le_one h le k) (mag_nonneg (A i j k))
  rw [mul_one] at t
  exact OrderedRing.mul_le_mul_of_nonneg_right t (power_nonneg hr k)

def Unit.dilation {r : {x : K // 0≤x}} (σ : K) (h : 0≤σ) (le : σ≤1) (x : Unit K d r) : Unit K d r where
  f := dilate σ x.f
  g := dilate σ x.g
  left := by rw [←dilate_mul,x.left,dilate_I]
  right := by rw [←dilate_mul,x.right,dilate_I]
  bounded := by
    obtain ⟨b,hb,hf,hg⟩ := x.bounded
    exact ⟨b,hb,dilate_norm h le r.property hf,dilate_norm h le r.property hg⟩

theorem power_lipschitz {σ τ : K} (hs : 0≤σ) (ht : 0≤τ) (s1 : σ≤1) (t1 : τ≤1) (n : Nat) :
    magnitude (σ^n-τ^n)≤(n:K)*magnitude (σ-τ) := by
  induction n with
  | zero =>
    rw [pow_zero,pow_zero]
    have e : (1:K)-1=0 := by grind
    rw [e,show magnitude (0:K)=0 by simp [magnitude,IsPreorder.le_refl]]
    grind
  | succ n ih =>
    rw [pow_succ,pow_succ,
      show σ^n*σ-τ^n*τ = σ^n*(σ-τ)+(σ^n-τ^n)*τ by grind]
    apply IsPreorder.le_trans _ _ _ (mag_add _ _) ?_
    rw [mag_mul,mag_mul,
      show magnitude (σ^n)=σ^n by unfold magnitude; rw [if_pos (power_nonneg hs n)],
      show magnitude τ=τ by unfold magnitude; rw [if_pos ht]]
    have p := OrderedRing.mul_le_mul_of_nonneg_right (power_le_one hs s1 n) (mag_nonneg (σ-τ))
    rw [one_mul] at p
    have q := OrderedRing.mul_le_mul_of_nonneg_right ih ht
    have l := OrderedRing.mul_le_mul_of_nonneg_left t1 (mag_nonneg (σ^n-τ^n))
    rw [mul_one] at l
    rw [Semiring.natCast_succ,right_distrib,one_mul]
    grind

omit [DecidableLE K] in
theorem cast_nonneg (n : Nat) : 0≤(n:K) := by
  induction n with
  | zero => grind
  | succ n ih => rw [Semiring.natCast_succ]; have := OrderedRing.zero_le_one (R:=K); grind

omit [DecidableLE K] in
theorem cast_mono {n m : Nat} (h : n≤m) : (n:K)≤(m:K) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction k with
  | zero => exact IsPreorder.le_refl _
  | succ k ih =>
    rw [Nat.add_succ,Semiring.natCast_succ]
    have := OrderedRing.zero_le_one (R:=K)
    grind

/-- Finite polynomial substitution has an explicit modulus, linear in
the maximum degree plus one. -/
theorem finite_dilate_diff {σ τ : K} (hs : 0≤σ) (ht : 0≤τ) (s1 : σ≤1) (t1 : τ≤1)
    (hr : 0≤r) (A : M K d) (hb : NormBound r b A) (N : Nat) :
    NormBound r ((N:K)*magnitude (σ-τ)*b)
      (sub (dilate σ (cut A N)) (dilate τ (cut A N))) := by
  intro n i
  have Cn : 0≤(N:K)*magnitude (σ-τ) := OrderedRing.mul_nonneg (cast_nonneg N) (mag_nonneg _)
  have f (j : Fin d) : mass r (sub (dilate σ (cut A N)) (dilate τ (cut A N)) i j) n ≤
      ((N:K)*magnitude (σ-τ))*mass r (A i j) n := by
    unfold mass
    rw [←show total n (fun k => ((N:K)*magnitude (σ-τ))*weight r (A i j) k) =
        ((N:K)*magnitude (σ-τ))*total n (weight r (A i j)) by unfold total; exact sum_scalar_mul n _ _]
    apply monotone
    intro k hk
    unfold weight sub add neg dilate cut
    by_cases h : k<N
    · simp only [if_pos h]
      rw [show A i j k*σ^k + -(A i j k*τ^k) = A i j k*(σ^k-τ^k) by grind,mag_mul]
      have p := OrderedRing.mul_le_mul_of_nonneg_right (cast_mono (K:=K) (Nat.le_of_lt h)) (mag_nonneg (σ-τ))
      have l := IsPreorder.le_trans _ _ _ (power_lipschitz hs ht s1 t1 k) p
      have q := OrderedRing.mul_le_mul_of_nonneg_left l (mag_nonneg (A i j k))
      have u := OrderedRing.mul_le_mul_of_nonneg_right q (power_nonneg hr k)
      grind
    · simp only [if_neg h,zero_mul]
      rw [show (0:K)+ -0=0 by grind,show magnitude (0:K)=0 by simp [magnitude,IsPreorder.le_refl],zero_mul]
      exact OrderedRing.mul_nonneg Cn (OrderedRing.mul_nonneg (mag_nonneg _) (power_nonneg hr _))
  have p := sum_mono f
  rw [sum_scalar_mul] at p
  exact IsPreorder.le_trans _ _ _ p (OrderedRing.mul_le_mul_of_nonneg_left (hb n i) Cn)

/-- Dilation is uniformly continuous on the whole closed unit interval
for each bounded-mass matrix, including at the endpoints. -/
theorem dilate_uniform (arch : Arch K) (hr : 0≤r) (A : M K d) (hb : 0≤b) (hA : NormBound r b A)
    (ε : K) (he : 0<ε) :
    ∃ η : K, 0<η ∧ ∀ σ τ : K, 0≤σ → σ≤1 → 0≤τ → τ≤1 → magnitude (σ-τ)≤η →
      NormBound r ε (sub (dilate σ A) (dilate τ A)) := by
  obtain ⟨a,ha,ae⟩ := arch.small ε he 3 (by have := OrderedRing.zero_le_one (R:=K); grind)
  have := OrderedRing.zero_le_one (R:=K)
  obtain ⟨N,hN⟩ := cut_approaches arch hr A hA a ha 1 OrderedRing.zero_le_one
  obtain ⟨u,hu,cutB,ua⟩ := hN N (by omega)
  rw [one_mul] at ua
  have t : NormBound r a (sub (cut A N) A) := norm_mono cutB ua
  have t' : NormBound r a (sub A (cut A N)) := by
    have e : sub A (cut A N)=neg (sub (cut A N) A) := by funext i j n; unfold sub add neg; grind
    rw [e]; exact norm_neg t
  obtain ⟨η,hη,ηa⟩ := arch.small a ha ((N:K)*b) (OrderedRing.mul_nonneg (cast_nonneg N) hb)
  refine ⟨η,hη,fun σ τ hs s1 ht t1 st => ?_⟩
  have f := dilate_norm hs s1 hr t'
  have g := dilate_norm ht t1 hr t
  rw [dilate_sub] at f g
  have middle := finite_dilate_diff hs ht s1 t1 hr A hA N
  have lev := OrderedRing.mul_le_mul_of_nonneg_left st (OrderedRing.mul_nonneg (cast_nonneg (K:=K) N) hb)
  have bound : (N:K)*magnitude (σ-τ)*b≤a := by
    rw [show (N:K)*magnitude (σ-τ)*b=(N:K)*b*magnitude (σ-τ) by grind]
    exact IsPreorder.le_trans _ _ _ lev ηa
  have eq : sub (dilate σ A) (dilate τ A) =
      add (add (sub (dilate σ A) (dilate σ (cut A N)))
        (sub (dilate σ (cut A N)) (dilate τ (cut A N))))
        (sub (dilate τ (cut A N)) (dilate τ A)) := by
    funext i j k; unfold sub add neg; grind
  rw [eq]
  exact norm_mono (norm_add hr (norm_add hr f (norm_mono middle bound)) g) (by grind)

end Mass
end SFTDimension.AnalyticMatrix

namespace SFTDimension.AnalyticMatrix

/-- No abstract analytic assumption is needed over the rational field. -/
theorem rationalArch : Arch Rat := by
  constructor
  · intro e he b
    let a := b/e
    let k : Nat := a.floor.natAbs+1
    have le : a.floor < (k:Int) := by
      unfold k
      have := Int.natAbs_eq a.floor
      omega
    have lt := Rat.floor_lt_iff.mp le
    refine ⟨k,?_⟩
    have lt' : b/e < (k:Rat) := by exact lt
    exact (Rat.div_lt_iff he).mp lt'
  · intro e he C hC
    have hp : (0:Rat)<C+1 := by grind
    refine ⟨e/(C+1),Rat.mul_pos he (Rat.inv_pos.mpr hp),?_⟩
    have t := Rat.mul_le_mul_of_nonneg_right (by grind : C≤C+1)
      (Rat.le_of_lt (Rat.mul_pos he (Rat.inv_pos.mpr hp)))
    have eq : (C+1)*(e/(C+1))=e := by rw [Rat.mul_comm,Rat.div_mul_cancel (Rat.ne_of_gt hp)]
    change C*(e/(C+1))≤(C+1)*(e/(C+1)) at t
    rw [eq] at t
    exact t

end SFTDimension.AnalyticMatrix

namespace SFTDimension.AnalyticMatrix
open Lean.Grind Semiring Std SeriesInverse SeriesDeterminant
open IntegralRounding (magnitude)
attribute [local instance] Semiring.natCast Ring.intCast
variable {K : Type} [CommRing K] [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K]
  [OrderedRing K] [DecidableLE K] {d : Nat} {r : {x : K // 0≤x}}
  {δ : K}

/-- The radius-one adjacency condition for a common contraction mesh
follows from the ordinary weighted matrix bounds. Inverse matrices
need boundedness, not a separate continuity hypothesis. -/
theorem relative_dilation_uniform (arch : Arch K) (hδ : 0<δ) (x : Unit K d r) :
    ∃ η : K, 0<η ∧ ∀ (σ τ : K) (hs : 0≤σ) (s1 : σ≤1) (ht : 0≤τ) (t1 : τ≤1),
      magnitude (σ-τ)≤η →
      LoopTracking.Near (control δ hδ) 1 (x.dilation σ hs s1) (x.dilation τ ht t1) := by
  obtain ⟨b,hb,hf,hg⟩ := x.bounded
  obtain ⟨a,ha,ab⟩ := arch.small δ hδ b hb
  obtain ⟨η,hη,close⟩ := dilate_uniform arch r.property x.f hb hf a ha
  refine ⟨η,hη,fun σ τ hs s1 ht t1 st => ?_⟩
  let y := x.dilation σ hs s1
  let z := x.dilation τ ht t1
  change SymBall δ 1 (y⁻¹*z)
  change NormBound r.val (rad δ 1) (sub (compose y.g z.f) I) ∧
    NormBound r.val (rad δ 1) (sub (compose z.g y.f) I)
  rw [show rad δ 1=δ by unfold rad; rw [pow_succ,pow_zero,one_mul]; grind]
  have F : NormBound r.val a (sub y.f z.f) := close σ τ hs s1 ht t1 st
  have G : NormBound r.val a (sub z.f y.f) := by
    rw [show sub z.f y.f=neg (sub y.f z.f) by funext i j n; unfold sub add neg; grind]
    exact norm_neg F
  have gy : NormBound r.val b y.g := dilate_norm hs s1 r.property hg
  have gz : NormBound r.val b z.g := dilate_norm ht t1 r.property hg
  have e : sub (compose y.g z.f) I=compose y.g (sub z.f y.f) := by rw [mul_sub_right,y.left]
  have e' : sub (compose z.g y.f) I=compose z.g (sub y.f z.f) := by rw [mul_sub_right,z.left]
  rw [e,e']
  exact ⟨norm_mono (norm_mul r.property (by grind) gy G) ab,norm_mono (norm_mul r.property (by grind) gz F) ab⟩

end SFTDimension.AnalyticMatrix

namespace SFTDimension.AnalyticMatrix

open Lean.Grind Semiring Std
open IntegralRounding (magnitude)

/-- A total uniform rational mesh, with the harmless convention that
out-of-range indices are clamped. -/
def meshTime (m i : Nat) : Rat := (min i m : Nat)/(max 1 m : Nat)

theorem meshTime_nonneg (m i : Nat) : 0≤meshTime m i := by
  unfold meshTime
  have hn : (0:Rat)≤(min i m:Nat) := by grind
  have hd : (0:Rat)<(max 1 m:Nat) := Rat.natCast_pos.mpr (by omega)
  exact Rat.mul_nonneg hn (Rat.le_of_lt (Rat.inv_pos.mpr hd))

theorem meshTime_le (m i : Nat) : meshTime m i≤1 := by
  unfold meshTime
  have hd : (0:Rat)<(max 1 m:Nat) := Rat.natCast_pos.mpr (by omega)
  apply Rat.le_of_mul_le_mul_right _ hd
  rw [Rat.div_mul_cancel (Rat.ne_of_gt hd),Rat.one_mul]
  have h : min i m≤max 1 m := by omega
  exact_mod_cast h

def meshAct {d : Nat} {r : {x : Rat // 0≤x}} (m i : Nat) (x : Unit Rat d r) : Unit Rat d r :=
  x.dilation (meshTime m i) (meshTime_nonneg m i) (meshTime_le m i)

theorem meshTime_step {m i : Nat} (hi : i<m) :
    magnitude (meshTime m (i+1)-meshTime m i)=1/(m:Rat) := by
  unfold meshTime
  rw [Nat.min_eq_left (by omega : i+1≤m),Nat.min_eq_left (by omega : i≤m),
    Nat.max_eq_right (by omega : 1≤m)]
  have eq : ((i+1:Nat):Rat)/(m:Rat)-(i:Rat)/(m:Rat)=1/(m:Rat) := by
    rw [Rat.div_def,Rat.div_def,Rat.div_def]
    grind
  rw [eq]
  unfold magnitude
  have hp : (0:Rat)<(m:Rat) := Rat.natCast_pos.mpr (by omega)
  have h : (0:Rat)≤1/(m:Rat) := Rat.le_of_lt (Rat.mul_pos (by decide : (0:Rat)<1) (Rat.inv_pos.mpr hp))
  rw [if_pos h]

/-- Concrete form of RoundedMesh.Shrink.slow. The cutoff depends on
the fixed exact unit but not on the mesh index. -/
theorem mesh_slow {d : Nat} {r : {x : Rat // 0≤x}} (x : Unit Rat d r) (δ : Rat) (hδ : 0<δ) :
    LoopTracking.Late (fun m => ∀ i, i<m →
      LoopTracking.Near (control δ hδ) 1 (meshAct m (i+1) x) (meshAct m i x)) := by
  obtain ⟨η,hη,close⟩ := relative_dilation_uniform rationalArch hδ x
  obtain ⟨k,hk⟩ := rationalArch.unbounded η hη 1
  refine ⟨k,fun m hm i hi => ?_⟩
  apply close
  rw [meshTime_step hi]
  have hp : (0:Rat)<(m:Rat) := Rat.natCast_pos.mpr (by omega)
  apply Rat.le_of_mul_le_mul_right _ hp
  rw [Rat.div_mul_cancel (Rat.ne_of_gt hp)]
  have hkm : (k:Rat)≤(m:Rat) := Rat.natCast_le_natCast.mpr hm
  have E := Rat.mul_le_mul_of_nonneg_right hkm (Rat.le_of_lt hη)
  grind

end SFTDimension.AnalyticMatrix
