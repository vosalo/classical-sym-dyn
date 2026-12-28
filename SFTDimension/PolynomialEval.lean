import SFTDimension.StableFactorInverse

/-! Finite-series evaluation and Horner lists. All multiplicative equations
are exact polynomial identities. No analytic evaluation of infinite series
is asserted. -/
namespace SFTDimension.PolynomialEval
open Lean.Grind Semiring Std SeriesInverse SeriesDeterminant
open PerronDivision (coeff eval)
variable {K : Type} [CommRing K] {ρ : K}

def padd : List K → List K → List K
  | [],Q => Q
  | P,[] => P
  | a::P,b::Q => (a+b)::padd P Q

def pscale (P : List K) (c : K) : List K := P.map (fun x => x*c)

def pmul : List K → List K → List K
  | [],_ => []
  | a::P,Q => padd (pscale Q a) (0::pmul P Q)

theorem coeff_add (P Q : List K) : coeff (padd P Q) = fun n => coeff P n+coeff Q n := by
  funext n
  induction P generalizing Q n with
  | nil => simp [padd,coeff,AddCommMonoid.zero_add]
  | cons a P ih =>
    cases Q with
    | nil => simp [padd,coeff,add_zero]
    | cons b Q => cases n with
      | zero => rfl
      | succ n => exact ih Q n

theorem coeff_scale (P : List K) (c : K) : coeff (pscale P c) = fun n => coeff P n*c := by
  funext n
  induction P generalizing n with
  | nil => simp [pscale,coeff,zero_mul]
  | cons a P ih =>
    cases n with
    | zero => rfl
    | succ n => exact ih n

theorem coeff_mul (P Q : List K) : coeff (pmul P Q) = mul (coeff P) (coeff Q) := by
  induction P with
  | nil => rw [pmul,show coeff ([] : List K)=fun _ => 0 from rfl,zero_left]
  | cons a P ih =>
    rw [pmul,coeff_add,coeff_scale,SeriesInverse.comm (coeff (a::P)) (coeff Q)]
    funext n
    cases n with
    | zero => rw [at_zero]; change coeff Q 0*a+0=coeff Q 0*a; grind
    | succ n =>
      rw [at_next]
      change coeff Q (n+1)*a+coeff (pmul P Q) n=coeff Q (n+1)*a+mul (coeff Q) (coeff P) n
      rw [ih,SeriesInverse.comm]

theorem eval_add (ρ : K) (P Q : List K) : eval ρ (padd P Q)=eval ρ P+eval ρ Q := by
  induction P generalizing Q with
  | nil => simp [padd,eval,AddCommMonoid.zero_add]
  | cons a P ih =>
    cases Q with
    | nil => simp [padd,eval,add_zero]
    | cons b Q => simp only [padd,eval,ih]; grind

theorem eval_scale (ρ : K) (P : List K) (c : K) : eval ρ (pscale P c)=eval ρ P*c := by
  induction P with
  | nil => simp [pscale,eval,zero_mul]
  | cons a P ih =>
    have e : pscale (a::P) c = (a*c)::pscale P c := rfl
    rw [e,eval,eval,ih]
    grind

theorem eval_mul (ρ : K) (P Q : List K) : eval ρ (pmul P Q)=eval ρ P*eval ρ Q := by
  induction P with
  | nil => simp [pmul,eval,zero_mul]
  | cons a P ih => rw [pmul,eval_add,eval_scale,eval,ih,eval]; grind

theorem eval_zero (ρ : K) (P : List K) (h : coeff P=fun _ => 0) : eval ρ P=0 := by
  induction P with
  | nil => rfl
  | cons a P ih =>
    have e : a=0 := congrFun h 0
    have g : coeff P=fun _ => 0 := funext (fun n => congrFun h (n+1))
    rw [eval,e,ih g]; grind

theorem eval_coeff_eq (ρ : K) {P Q : List K} (h : coeff P=coeff Q) : eval ρ P=eval ρ Q := by
  have z : coeff (padd P (pscale Q (-1)))=fun _ => 0 := by
    rw [coeff_add,coeff_scale,h]
    funext n; grind
  have e := eval_zero ρ _ z
  rw [eval_add,eval_scale] at e
  grind

/-- x is a finite polynomial series with value v at ρ. -/
def Eval (ρ : K) (x : Nat → K) (v : K) : Prop := ∃ P : List K, coeff P=x ∧ eval ρ P=v

theorem Eval.unique {x : Nat → K} {v w : K} (h : Eval ρ x v) (g : Eval ρ x w) : v=w := by
  obtain ⟨P,e,ep⟩ := h
  obtain ⟨Q,f,eq⟩ := g
  rw [←ep,←eq,eval_coeff_eq ρ (e.trans f.symm)]

theorem Eval.zero : Eval ρ (fun _ => (0:K)) 0 := ⟨[],rfl,rfl⟩

theorem Eval.one : Eval ρ (unit K) 1 := by
  refine ⟨[1],?_,?_⟩
  · funext n; cases n <;> simp [coeff,unit]
  · simp [eval,mul_zero,add_zero]

theorem Eval.add {x y : Nat → K} {v w : K} (h : Eval ρ x v) (g : Eval ρ y w) :
    Eval ρ (fun i => x i+y i) (v+w) := by
  obtain ⟨P,e,ep⟩ := h
  obtain ⟨Q,f,eq⟩ := g
  exact ⟨padd P Q, by rw [coeff_add,e,f],by rw [eval_add,ep,eq]⟩

theorem Eval.scale {x : Nat → K} {v : K} (h : Eval ρ x v) (c : K) :
    Eval ρ (fun i => x i*c) (v*c) := by
  obtain ⟨P,e,ep⟩ := h
  exact ⟨pscale P c,by rw [coeff_scale,e],by rw [eval_scale,ep]⟩

theorem Eval.neg {x : Nat → K} {v : K} (h : Eval ρ x v) : Eval ρ (fun i => -(x i)) (-v) := by
  have e := h.scale (-1)
  rw [show (fun i => x i*(-1))=fun i => -(x i) by funext i; grind,
      show v*(-1)=-v by grind] at e
  exact e

theorem Eval.sub {x y : Nat → K} {v w : K} (h : Eval ρ x v) (g : Eval ρ y w) :
    Eval ρ (fun i => x i-y i) (v-w) := by
  have e := h.add g.neg
  rw [show (fun i => x i + -(y i))=fun i => x i-y i by funext i; grind,
      show v+(-w)=v-w by grind] at e
  exact e

theorem Eval.mul {x y : Nat → K} {v w : K} (h : Eval ρ x v) (g : Eval ρ y w) :
    Eval ρ (mul x y) (v*w) := by
  obtain ⟨P,e,ep⟩ := h
  obtain ⟨Q,f,eq⟩ := g
  exact ⟨pmul P Q,by rw [coeff_mul,e,f],by rw [eval_mul,ep,eq]⟩

theorem Eval.sum {d : Nat} (x : Fin d → Nat → K) (v : Fin d → K)
    (h : ∀ i,Eval ρ (x i) (v i)) :
    Eval ρ (fun n => IntegralRounding.sum d (fun i => x i n)) (IntegralRounding.sum d v) := by
  induction d with
  | zero => exact Eval.zero
  | succ d ih =>
    simp only [IntegralRounding.sum]
    exact (ih (fun i => x i.castSucc) (fun i => v i.castSucc) (fun i => h i.castSucc)).add (h (Fin.last d))

/-- Entrywise evaluation of a matrix of finite polynomial series. -/
def MatrixEval {d : Nat} (ρ : K) (X : Mat K d) (V : Fin d → Fin d → K) : Prop :=
    ∀ i j, Eval ρ (X i j) (V i j)

def matMul {d : Nat} (V W : Fin d → Fin d → K) : Fin d → Fin d → K :=
    fun i j => IntegralRounding.sum d (fun k => V i k*W k j)

theorem MatrixEval.mul {d : Nat} {X Y : Mat K d} {V W : Fin d → Fin d → K}
    (h : MatrixEval ρ X V) (g : MatrixEval ρ Y W) :
    MatrixEval ρ (compose X Y) (matMul V W) := by
  intro i j
  exact Eval.sum (fun k => SeriesInverse.mul (X i k) (Y k j)) (fun k => V i k*W k j) (fun k => (h i k).mul (g k j))

theorem MatrixEval.add {d : Nat} {X Y : Mat K d} {V W : Fin d → Fin d → K}
    (h : MatrixEval ρ X V) (g : MatrixEval ρ Y W) :
    MatrixEval ρ (AnalyticMatrix.add X Y) (fun i j => V i j+W i j) := by
  intro i j; exact (h i j).add (g i j)

theorem MatrixEval.sub {d : Nat} {X Y : Mat K d} {V W : Fin d → Fin d → K}
    (h : MatrixEval ρ X V) (g : MatrixEval ρ Y W) :
    MatrixEval ρ (AnalyticMatrix.sub X Y) (fun i j => V i j-W i j) := by
  intro i j
  have e : AnalyticMatrix.sub X Y i j=fun n => X i j n-Y i j n := by
    funext n; unfold AnalyticMatrix.sub AnalyticMatrix.add AnalyticMatrix.neg; grind
  rw [e]; exact (h i j).sub (g i j)

theorem MatrixEval.unique {d : Nat} {X : Mat K d} {V W : Fin d → Fin d → K}
    (h : MatrixEval ρ X V) (g : MatrixEval ρ X W) : V=W := funext (fun i => funext (fun j => (h i j).unique (g i j)))

theorem MatrixEval.ident (d : Nat) : MatrixEval ρ (SeriesDeterminant.identity K d) (fun i j => if i=j then 1 else 0) := by
  intro i j
  unfold SeriesDeterminant.identity
  by_cases e : i=j
  · simpa only [e,if_true] using (Eval.one (K:=K) (ρ:=ρ))
  · simpa only [e,if_false] using (Eval.zero (K:=K) (ρ:=ρ))

theorem Eval.signed (i : Nat) {x : Nat → K} {v : K} (h : Eval ρ x v) :
    Eval ρ (fun n => SeriesDeterminant.signed i (x n)) (SeriesDeterminant.signed i v) := by
  by_cases e : i%2=0
  · simpa only [SeriesDeterminant.signed,e,if_true] using h
  · simpa only [SeriesDeterminant.signed,e,if_false] using h.neg

/-- Scalar determinant with the same first-column recursion as the
series determinant. -/
def valueDet : {d : Nat} → (Fin d → Fin d → K) → K
  | 0,_ => 1
  | d+1,V => IntegralRounding.sum (d+1) (fun i =>
      SeriesDeterminant.signed i.val (V i 0*valueDet (fun j k => V (skip i j) k.succ)))

theorem MatrixEval.det {d : Nat} {X : Mat K d} {V : Fin d → Fin d → K}
    (h : MatrixEval ρ X V) : Eval ρ (SeriesDeterminant.det X) (valueDet V) := by
  induction d with
  | zero => exact Eval.one
  | succ d ih =>
    simp only [SeriesDeterminant.det,valueDet]
    apply Eval.sum
    intro i
    apply Eval.signed
    exact (h i 0).mul (ih (fun j k => h (skip i j) k.succ))

section Finite
variable {F : Type} [Field F] [LE F] [LT F] [IsLinearOrder F]
    [LawfulOrderLT F] [OrderedRing F] [DecidableLE F]

omit [LE F] [LT F] [IsLinearOrder F] [LawfulOrderLT F] [OrderedRing F] [DecidableLE F] in
theorem Eval.exists_of_finite (ρ : F) (x : Nat → F) (h : AnalyticSpareBounds.FiniteLabel x) :
    ∃ v,Eval ρ x v := by
  obtain ⟨L,fin⟩ := h
  exact ⟨_,StableFactorInverse.polyList x L,StableFactorInverse.coeff_polyList_exact x L fin,rfl⟩

/-- Any finite polynomial evaluation at zero admits a representative
which also preserves the supplied mass bound, uniformly in its length. -/
theorem Eval.list_mass {ρ r : F} {x : Nat → F} {v B : F} (h : Eval ρ x v)
    (bound : ∀ n,mass r x n≤B) : ∃ P : List F,coeff P=x ∧ eval ρ P=v ∧ PerronDivision.norm r P≤B := by
  obtain ⟨P,e,ep⟩ := h
  refine ⟨P,e,ep,?_⟩
  rw [←StableFactorInverse.norm_mass_len,e]
  exact bound _

/-- Collect all finite polynomial entry lists and preserve their exact
series evaluation and individual bounds simultaneously. -/
theorem MatrixEval.lists {d : Nat} {ρ r : F} {X : Mat F d} {V : Fin d → Fin d → F}
    {B : F} (h : MatrixEval ρ X V) (bound : ∀ i j n,mass r (X i j) n≤B) :
    ∃ P : Fin d → Fin d → List F, (∀ i j,coeff (P i j)=X i j) ∧
      (∀ i j,eval ρ (P i j)=V i j) ∧ ∀ i j,PerronDivision.norm r (P i j)≤B := by
  have t i j := (h i j).list_mass (bound i j)
  exact ⟨fun i j => Classical.choose (t i j),fun i j => (Classical.choose_spec (t i j)).1,
    fun i j => (Classical.choose_spec (t i j)).2.1,fun i j => (Classical.choose_spec (t i j)).2.2⟩

open StableFactorInverse


omit [LE F] [LT F] [IsLinearOrder F] [LawfulOrderLT F] [OrderedRing F] [DecidableLE F] in
theorem Eval.poly2 (ρ a b : F) : Eval ρ (StableFactorInverse.poly2 a b) (1+ρ*(a+ρ*b)) := by
  refine ⟨[1,a,b],?_,?_⟩
  · funext n
    unfold StableFactorInverse.poly2
    cases n with
    | zero => simp [coeff,SeriesInverse.unit,powerTerm,zero_mul,add_zero]
    | succ n =>
      cases n with
      | zero => simp [coeff,SeriesInverse.unit,powerTerm,zero_mul,one_mul,AddCommMonoid.zero_add,add_zero]
      | succ n =>
        cases n with
        | zero => simp [coeff,SeriesInverse.unit,powerTerm,zero_mul,one_mul,AddCommMonoid.zero_add,add_zero]
        | succ n => simp [coeff,SeriesInverse.unit,powerTerm,zero_mul,add_zero]
  · simp [eval,mul_zero,add_zero]

omit [IsLinearOrder F] [LawfulOrderLT F] [OrderedRing F] in
theorem factor_constant {r : F} {f : Nat → F} (h : StableFactorization r f) : f 0=1 := by
  induction h with
  | one => rfl
  | linear _ _ => simp [poly2,SeriesInverse.unit,powerTerm,zero_mul,add_zero]
  | conjugate _ _ _ _ _ _ _ => simp [poly2,SeriesInverse.unit,powerTerm,zero_mul,add_zero]
  | prod _ _ ih ih' => rw [at_zero,ih,ih',one_mul]
  | certified _ _ _ c _ _=>exact c

omit [IsLinearOrder F] [LawfulOrderLT F] [OrderedRing F] in
theorem factor_finite_eval {r : F} {f : Nat → F} (h : StableFactorization r f) (ρ : F) :
    ∃ v,Eval ρ f v := by
  induction h with
  | one => exact ⟨1,Eval.one⟩
  | linear a _ => exact ⟨_,Eval.poly2 ρ (-a) 0⟩
  | conjugate a b s _ _ _ _ => exact ⟨_,Eval.poly2 ρ (-(a+a)) (a*a+b*b)⟩
  | prod _ _ ih ih' =>
    obtain ⟨v,hv⟩ := ih
    obtain ⟨w,hw⟩ := ih'
    exact ⟨_,hv.mul hw⟩
  | certified t P rt c inv pos=>exact ⟨PerronDivision.eval ρ P, P,rfl,rfl⟩

theorem normalized_constant {r ρ : F} {f : Nat → F} (h : StableFactorization r f) (hp : 0<ρ) :
    normalized ρ f 0=1 := by
  unfold normalized PerronDivision.linear
  rw [if_pos rfl,factor_constant h]
  have t := Field.mul_inv_cancel (show ρ≠0 by grind)
  grind

theorem normalized_root {r ρ : F} {f : Nat → F} (h : StableFactorization r f) (hp : 0<ρ) :
    Eval ρ (normalized ρ f) 0 := by
  rw [normalized_eq (show ρ≠0 by grind)]
  obtain ⟨v,e⟩ := factor_finite_eval h ρ
  have t := Field.mul_inv_cancel (show ρ≠0 by grind)
  have root : 1+ρ*(-ρ⁻¹+ρ*0)=0 := by grind
  have c := (Eval.poly2 ρ (-ρ⁻¹) 0).mul e
  rw [root,zero_mul] at c
  exact c

end Finite

end SFTDimension.PolynomialEval
