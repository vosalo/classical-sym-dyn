import SFTDimension.AnalyticSpareBounds
import SFTDimension.PerronDivision

/-!
Bounded scalar formal-series inverses from a stable factorization into
real linear factors and real conjugate-quadratic factors. This proves
the analytic inverse estimate; existence of a factorization for an
arbitrary polynomial over a specified scalar field is a separate
algebraic hypothesis.
-/
namespace SFTDimension.StableFactorInverse
open Lean.Grind Semiring Std SeriesInverse SeriesDeterminant AnalyticMatrix AnalyticSpareBounds
open IntegralRounding (sum sum_zero sum_pick magnitude power_nonneg)
attribute [local instance] Semiring.natCast Ring.intCast

variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
    {r : K}

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] in
theorem monomial_mul (k : Nat) (x : Nat → K) :
    mul x (powerTerm K k)=fun n => if k≤n then x (n-k) else 0 := by
  funext n
  by_cases hn : k≤n
  · rw [if_pos hn]
    let i : Fin (n+1) := ⟨k,by omega⟩
    unfold mul total
    rw [←sum_pick i (x (n-k))]
    apply congrArg (sum (n+1))
    funext j
    change x (n-j.val)*powerTerm K k j.val = if j=i then x (n-k) else 0
    by_cases hj : j=i
    · subst j
      rw [if_pos rfl,powerTerm,if_pos (show i.val=k from rfl),mul_one]
    · rw [if_neg hj,powerTerm,if_neg (show j.val≠k from fun h => hj (Fin.ext h)),mul_zero]
  · rw [if_neg hn]
    apply sum_zero
    intro i
    dsimp only
    rw [powerTerm,if_neg (by omega : i.val≠k),mul_zero]

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] in
def poly2 (a b : K) : Nat → K :=
  fun n => unit K n + powerTerm K 1 n*a + powerTerm K 2 n*b

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] in
theorem poly2_mul (a b : K) (x : Nat → K) (n : Nat) :
    mul (poly2 a b) x n = x n +
      (if 1≤n then x (n-1) else 0)*a +
      (if 2≤n then x (n-2) else 0)*b := by
  rw [SeriesInverse.comm]
  unfold poly2
  rw [right_add,right_add,mul_unit,right_scale,right_scale,monomial_mul,monomial_mul]

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] in
theorem poly2_inv (a b : K) (x : Nat → K)
    (x0 : x 0=1) (x1 : x 1+x 0*a=0)
    (rec : ∀ n, x (n+2)+x (n+1)*a+x n*b=0) :
    mul (poly2 a b) x=unit K := by
  funext n
  rw [poly2_mul]
  cases n with
  | zero => simp [unit,x0,zero_mul,add_zero]
  | succ n =>
    cases n with
    | zero => simpa [unit,zero_mul,add_zero] using x1
    | succ n =>
      have e := rec n
      simp only [unit,Nat.succ_ne_zero,if_false]
      rw [if_pos (by omega),if_pos (by omega),
        show n+1+1-1=n+1 by omega,show n+1+1-2=n by omega]
      exact e

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] in
theorem geom_sum (q : K) (n : Nat) :
    (1-q)*total n (fun k => q^k)=1-q^n := by
  induction n with
  | zero => rw [initial,pow_zero]; grind
  | succ n ih =>
    rw [last,left_distrib,ih,pow_succ]
    grind

/-- Domination by a geometric sequence gives a common bound for
all partial masses, with no convergence or completeness hypothesis. -/
theorem mass_of_decay (arch : Arch K) (rp : 0≤r) {s C : K} (sp : 0≤s) (cp : 0≤C)
    (lt : s*r<1) (x : Nat → K) (h : ∀ n, magnitude (x n)≤C*s^n) :
    ∃ B,0≤B ∧ ∀ n, mass r x n≤B := by
  let q := s*r
  have qp : 0≤q := OrderedRing.mul_nonneg sp rp
  have qlt : q<1 := lt
  have den : 0<1-q := by grind
  obtain ⟨B,hB⟩ := arch.unbounded (1-q) den C
  have bp : (0:K)≤(B:K) := OrderedRing.natCast_nonneg
  refine ⟨B,bp,fun n => ?_⟩
  have cmp : mass r x n ≤ total n (fun k => q^k*C) := by
    unfold mass
    apply monotone
    intro k _
    unfold weight
    have le := OrderedRing.mul_le_mul_of_nonneg_right (h k) (power_nonneg rp k)
    rw [show q^k*C=(C*s^k)*r^k by unfold q; rw [CommSemiring.mul_pow]; grind]
    exact le
  rw [total_mul] at cmp
  have u := OrderedRing.mul_le_mul_of_nonneg_left cmp (show 0≤1-q by grind)
  rw [←mul_assoc,geom_sum] at u
  have nonneg := power_nonneg qp n
  have v := OrderedRing.mul_le_mul_of_nonneg_right (show 1-q^n≤1 by grind) cp
  rw [one_mul] at v
  apply Classical.byContradiction
  intro bad
  have contradiction := OrderedRing.mul_lt_mul_of_pos_left
    (show (B:K)<mass r x n by grind) den
  grind

/-- The non-Perron inverse is an actual formal series with bounded mass. -/
def StableInv (r : K) (p : Nat → K) : Prop :=
  ∃ g : Nat → K, mul p g=unit K ∧ ∃ B,0≤B ∧ ∀ n, mass r g n≤B

theorem StableInv.one : StableInv r (unit K) :=
  ⟨unit K,unit_mul _,1,OrderedRing.zero_le_one,AnalyticMatrix.mass_unit r⟩

theorem StableInv.prod (rp : 0≤r) {p q : Nat → K}
    (h : StableInv r p) (g : StableInv r q) : StableInv r (mul p q) := by
  obtain ⟨u,eu,B,bp,bu⟩ := h
  obtain ⟨v,ev,C,cp,cv⟩ := g
  refine ⟨mul u v,?_,B*C,OrderedRing.mul_nonneg bp cp,fun n => ?_⟩
  · rw [SeriesDeterminant.assoc,←SeriesDeterminant.assoc q,SeriesInverse.comm q u,
      SeriesDeterminant.assoc,←SeriesDeterminant.assoc p,eu,unit_mul,ev]
  · exact IsPreorder.le_trans _ _ _ (scalar_product rp u v n)
      (IsPreorder.le_trans _ _ _
        (OrderedRing.mul_le_mul_of_nonneg_right (bu n) (mass_nonneg rp v n))
        (OrderedRing.mul_le_mul_of_nonneg_left (cv n) bp))

theorem mag_power (a : K) (n : Nat) : magnitude (a^n)=(magnitude a)^n := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; unfold magnitude; rw [if_pos (OrderedRing.zero_le_one (R:=K))]
  | succ n ih => rw [pow_succ,pow_succ,mag_mul,ih]

/-- Linear factor 1-a t is invertible with finite mass whenever |a| r<1. -/
theorem linear_inv (arch : Arch K) (rp : 0≤r) (a : K)
    (lt : magnitude a*r<1) : StableInv r (poly2 (-a) 0) := by
  let x := fun n : Nat => a^n
  have e := poly2_inv (-a) 0 x (by unfold x; rw [pow_zero])
    (by unfold x; rw [pow_succ,pow_zero]; grind)
    (fun n => by unfold x; rw [show n+2=n+1+1 by omega,pow_succ]; grind)
  obtain ⟨B,bp,bd⟩ := mass_of_decay arch rp (mag_nonneg a) (show (0:K)≤1 from OrderedRing.zero_le_one)
    lt x (fun n => by unfold x; rw [mag_power,one_mul]; exact IsPreorder.le_refl _)
  exact ⟨x,e,B,bp,bd⟩

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] in
def cpow (a b : K) : Nat → K × K
  | 0 => (1,0)
  | n+1 => let (x,y) := cpow a b n; (a*x-b*y,b*x+a*y)

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] in
def re (a b : K) (n : Nat) := (cpow a b n).1

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] in
def im (a b : K) (n : Nat) := (cpow a b n).2

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] in
theorem re_next (a b : K) (n : Nat) : re a b (n+1)=a*re a b n-b*im a b n := by
  unfold re im
  simp [cpow]

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] in
theorem im_next (a b : K) (n : Nat) : im a b (n+1)=b*re a b n+a*im a b n := by
  unfold re im
  simp [cpow]

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] in
theorem cpow_sq (a b : K) (n : Nat) :
    re a b n*re a b n+im a b n*im a b n=(a*a+b*b)^n := by
  induction n with
  | zero => simp [re,im,cpow,pow_zero,one_mul,zero_mul,add_zero]
  | succ n ih =>
    rw [re_next,im_next,pow_succ]
    rw [show (a*re a b n-b*im a b n)*(a*re a b n-b*im a b n)+
      (b*re a b n+a*im a b n)*(b*re a b n+a*im a b n)=
      (re a b n*re a b n+im a b n*im a b n)*(a*a+b*b) by grind,ih]

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] in
theorem im_rec (a b : K) (n : Nat) :
    im a b (n+2)=(a+a)*im a b (n+1)-(a*a+b*b)*im a b n := by
  rw [show n+2=n+1+1 by omega,im_next,re_next,im_next]
  grind

omit [DecidableLE K] in
theorem pow_monotone_nonneg {c d : K} (cp : 0≤c) (le : c≤d) (n : Nat) : c^n≤d^n := by
  have dp : 0≤d := IsPreorder.le_trans _ _ _ cp le
  induction n with
  | zero => rw [pow_zero,pow_zero]; exact IsPreorder.le_refl _
  | succ n ih =>
    rw [pow_succ,pow_succ]
    exact IsPreorder.le_trans _ _ _ (OrderedRing.mul_le_mul_of_nonneg_right ih cp)
      (OrderedRing.mul_le_mul_of_nonneg_left le (power_nonneg dp n))

omit [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem mag_square (z : K) : magnitude z*magnitude z=z*z := by
  unfold magnitude
  split <;> grind

theorem im_bound {a b s : K} (sp : 0≤s) (sq : a*a+b*b≤s*s) (n : Nat) :
    magnitude (im a b n)≤s^n := by
  have nz (x : K) : 0≤x*x := by
    rw [←mag_square]
    exact OrderedRing.mul_nonneg (mag_nonneg _) (mag_nonneg _)
  have t := pow_monotone_nonneg (show 0≤a*a+b*b by have := nz a; have := nz b; grind) sq n
  rw [←cpow_sq,CommSemiring.mul_pow] at t
  have m := nz (re a b n)
  have z : magnitude (im a b n)*magnitude (im a b n)≤s^n*s^n := by
    rw [mag_square]
    grind
  have mp := mag_nonneg (im a b n)
  have p := power_nonneg sp n
  apply Classical.byContradiction
  intro bad
  have bad' : s^n<magnitude (im a b n) := by grind
  have pos : 0<magnitude (im a b n) := by grind
  have zz := OrderedRing.mul_lt_mul_of_pos_right bad' pos
  have zzz := OrderedRing.mul_le_mul_of_nonneg_left (show s^n≤magnitude (im a b n) by grind) p
  grind

/-- Conjugate quadratic inverse using the imaginary-component recurrence of
(a+i b)^(n+1) / b. The hypotheses do not require square roots in K. -/
theorem quadratic_inv (arch : Arch K) (rp : 0≤r) (a b s : K)
    (bn : b≠0) (sp : 0≤s) (sq : a*a+b*b≤s*s) (lt : s*r<1) :
    StableInv r (poly2 (-(a+a)) (a*a+b*b)) := by
  let x := fun n : Nat => im a b (n+1)*b⁻¹
  have i0 : im a b 0=0 := rfl
  have i1 : im a b 1=b := by rw [show 1=0+1 by omega,im_next,i0]; simp [re,cpow,mul_zero,add_zero,mul_one]
  have i2 : im a b 2=(a+a)*b := by
    rw [show 2=0+2 by omega,im_rec,i1,i0]
    grind
  have inv : b*b⁻¹=1 := Field.mul_inv_cancel bn
  have x0 : x 0=1 := by unfold x; rw [i1,inv]
  have e := poly2_inv (-(a+a)) (a*a+b*b) x x0
    (by rw [x0]; unfold x; rw [i2]; grind)
    (fun n => by unfold x; rw [show n+2+1=(n+1)+2 by omega,im_rec]; grind)
  have bound : ∀ n, magnitude (x n)≤(s*magnitude b⁻¹)*s^n := by
    intro n
    unfold x
    rw [mag_mul]
    have h := OrderedRing.mul_le_mul_of_nonneg_right (im_bound sp sq (n+1)) (mag_nonneg b⁻¹)
    rw [pow_succ] at h
    rw [show s^n*s*magnitude b⁻¹=s*magnitude b⁻¹*s^n by grind] at h
    exact h
  obtain ⟨B,bp,bd⟩ := mass_of_decay arch rp sp
      (OrderedRing.mul_nonneg sp (mag_nonneg b⁻¹)) lt x bound
  exact ⟨x,e,B,bp,bd⟩

/-- Explicit stable spectral factorization, over an arbitrary ordered field.
Real repeated factors are represented by repeated linear factors. -/
inductive StableFactorization (r : K) : (Nat → K) → Prop where
  | one : StableFactorization r (unit K)
  | linear (a : K) : magnitude a*r<1 → StableFactorization r (poly2 (-a) 0)
  | conjugate (a b s : K) : b≠0 → 0≤s → a*a+b*b≤s*s → s*r<1 →
        StableFactorization r (poly2 (-(a+a)) (a*a+b*b))
  | prod {p q : Nat → K} : StableFactorization r p → StableFactorization r q →
        StableFactorization r (mul p q)
  /-- A finite polynomial with a bounded formal inverse and positive
  evaluations at an explicitly strictly larger radius. -/
  | certified (t : K) (P : List K) : r<t → PerronDivision.coeff P 0=1 →
        StableInv t (PerronDivision.coeff P) →
        (∀ x,0<x→x≤t→0<PerronDivision.eval x P) →
        StableFactorization r (PerronDivision.coeff P)

theorem StableFactorization.hasInverse (arch : Arch K) (rp : 0≤r)
    {p : Nat → K} (h : StableFactorization r p) : StableInv r p := by
  induction h with
  | one => exact StableInv.one
  | linear a lt => exact linear_inv arch rp a lt
  | conjugate a b s bn sp sq lt => exact quadratic_inv arch rp a b s bn sp sq lt
  | prod _ _ ih ih' => exact StableInv.prod rp ih ih'
  | certified t P rt _ inv _ =>
    obtain ⟨g,e,B,bp,bd⟩:=inv
    have tp : 0≤t := by grind
    have mono (j : Nat) : r^j≤t^j := by
      induction j with
      | zero=>rw [pow_zero,pow_zero]; exact IsPreorder.le_refl _
      | succ j ih=>
        rw [pow_succ,pow_succ]
        exact IsPreorder.le_trans _ _ _
          (OrderedRing.mul_le_mul_of_nonneg_right ih rp)
          (OrderedRing.mul_le_mul_of_nonneg_left (show r≤t by grind) (power_nonneg tp j))
    refine ⟨g,e,B,bp,fun n=>?_⟩
    apply IsPreorder.le_trans _ _ _ ?_ (bd n)
    unfold mass total weight
    apply sum_mono
    intro j
    exact OrderedRing.mul_le_mul_of_nonneg_left (mono j.val) (mag_nonneg _)

/-- Exact stable quotient after cancelling the Perron factor t−ρ. -/
theorem stable_quotient {ρ : K} (arch : Arch K) (hp : 0<ρ) (hr : ρ≤r)
    {f : Nat → K} (factor : StableFactorization r f)
    (P : List K) (root : PerronDivision.eval ρ P=0) {n : Nat} (hn : 0<n)
    (late : ∀ i<n,PerronDivision.coeff P i=0) :
    ∃ B,0≤B ∧ ∃ z : Nat → K,
      mul (PerronDivision.linear ρ f) z=PerronDivision.coeff P ∧ Delay n z ∧
      ∀ k,(r-ρ)*mass r z k≤PerronDivision.norm r P*B := by
  obtain ⟨g,e,B,bp,bd⟩ := factor.hasInverse arch (show 0≤r by grind)
  obtain ⟨z,eq,dl,zn⟩ := PerronDivision.quotient_series ρ r hp hr P root n hn late g B bd
  refine ⟨B,bp,z,?_,dl,zn⟩
  rw [←PerronDivision.linear_mul,SeriesInverse.comm f z,PerronDivision.linear_mul,
    eq,SeriesDeterminant.assoc,SeriesInverse.comm g f,e,mul_unit]

/-- The non-Perron inverse bound is shared by all entrywise corrections;
it is independent of the numerator and its delay. -/
theorem stable_quotient_uniform {ρ : K} (arch : Arch K) (hp : 0<ρ) (hr : ρ≤r)
    {f : Nat → K} (factor : StableFactorization r f) :
    ∃ B,0≤B ∧ ∀ (P : List K), PerronDivision.eval ρ P=0 → ∀ {n : Nat}, 0<n →
      (∀ i<n,PerronDivision.coeff P i=0) →
      ∃ z : Nat → K, mul (PerronDivision.linear ρ f) z=PerronDivision.coeff P ∧
        Delay n z ∧ ∀ k,(r-ρ)*mass r z k≤PerronDivision.norm r P*B := by
  obtain ⟨g,e,B,bp,bd⟩ := factor.hasInverse arch (show 0≤r by grind)
  refine ⟨B,bp,fun P root n hn late => ?_⟩
  obtain ⟨z,eq,dl,zn⟩ := PerronDivision.quotient_series ρ r hp hr P root n hn late g B bd
  refine ⟨z,?_,dl,zn⟩
  rw [←PerronDivision.linear_mul,SeriesInverse.comm f z,PerronDivision.linear_mul,
    eq,SeriesDeterminant.assoc,SeriesInverse.comm g f,e,mul_unit]

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] in
def normalized (ρ : K) (f : Nat → K) : Nat → K := fun n => PerronDivision.linear ρ f n * (-ρ⁻¹)

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] in
/-- Normalized factor is precisely (1−T/ρ) times f. -/
theorem normalized_eq {ρ : K} (hn : ρ≠0) (f : Nat → K) :
    normalized ρ f=mul (poly2 (-ρ⁻¹) 0) f := by
  funext n
  rw [poly2_mul]
  unfold normalized PerronDivision.linear
  have t := Field.mul_inv_cancel hn
  cases n with
  | zero => simp; grind
  | succ n => simp only [Nat.succ_ne_zero,if_false,Nat.succ_sub_one]; grind

theorem mass_scale (x : Nat → K) (c : K) (n : Nat) :
    mass r (fun i => x i*c) n=mass r x n*magnitude c := by
  unfold mass
  rw [←total_mul]
  apply congrArg (total n)
  funext i
  unfold weight
  rw [mag_mul]
  grind

/-- Uniform stable quotient with the proper constant coefficient 1 in
the Perron factor. The scalar bound incorporates the normalization ρ. -/
theorem normalized_quotient_uniform {ρ : K} (arch : Arch K) (hp : 0<ρ) (hr : ρ≤r)
    {f : Nat → K} (factor : StableFactorization r f) :
    ∃ B,0≤B ∧ ∀ (P : List K), PerronDivision.eval ρ P=0 → ∀ {n : Nat}, 0<n →
      (∀ i<n,PerronDivision.coeff P i=0) →
      ∃ z : Nat → K, mul (normalized ρ f) z=PerronDivision.coeff P ∧
        Delay n z ∧ ∀ k,(r-ρ)*mass r z k≤PerronDivision.norm r P*B := by
  obtain ⟨B,bp,applyB⟩ := stable_quotient_uniform arch hp hr factor
  refine ⟨B*ρ,OrderedRing.mul_nonneg bp (by grind),fun P root n hn late => ?_⟩
  obtain ⟨z,e,dl,bd⟩ := applyB P root hn late
  let w := fun i => z i*(-ρ)
  refine ⟨w,?_,fun i hi => by unfold w; rw [dl i hi,zero_mul],fun k => ?_⟩
  · unfold w normalized
    rw [right_scale,SeriesInverse.comm _ z,right_scale,
      SeriesInverse.comm z (PerronDivision.linear ρ f),e]
    funext j
    have t := Field.mul_inv_cancel (show ρ≠0 by grind)
    grind
  · unfold w
    rw [mass_scale,mag_neg,show magnitude ρ=ρ by unfold magnitude; rw [if_pos (by grind : 0≤ρ)]]
    have h := OrderedRing.mul_le_mul_of_nonneg_right (bd k) (show 0≤ρ by grind)
    grind

/-- Horner coefficient norm is exactly the partial mass at the
coefficient-list length, not merely an upper bound. -/
theorem norm_mass_len (P : List K) :
    mass r (PerronDivision.coeff P) P.length=PerronDivision.norm r P := by
  induction P with
  | nil => simp [mass,initial,PerronDivision.norm]
  | cons a P ih =>
    have h : total P.length (fun i => weight r (PerronDivision.coeff (a::P)) (i+1)) =
        r*mass r (PerronDivision.coeff P) P.length := by
      unfold mass total
      rw [←PerronDivision.sum_scale]
      apply congrArg (sum P.length)
      funext i
      simp only [weight,PerronDivision.coeff,pow_succ]
      grind
    change total (P.length+1) (weight r (PerronDivision.coeff (a::P)))=_
    rw [first,h,ih,weight,PerronDivision.coeff,pow_zero,mul_one,PerronDivision.norm]

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] in
def polyList (x : Nat → K) (L : Nat) : List K := List.ofFn (fun i : Fin L => x i.val)

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] in
theorem coeff_polyList (x : Nat → K) (L n : Nat) :
    PerronDivision.coeff (polyList x L) n = if n<L then x n else 0 := by
  induction L generalizing x n with
  | zero => simp [polyList,List.ofFn_zero,PerronDivision.coeff]
  | succ L ih =>
    unfold polyList
    rw [List.ofFn_succ]
    cases n with
    | zero => simp [PerronDivision.coeff]
    | succ n =>
      change PerronDivision.coeff (polyList (fun i => x (i+1)) L) n=if n+1<L+1 then x (n+1) else 0
      rw [ih]
      by_cases h : n<L
      · rw [if_pos h,if_pos (by omega)]
      · rw [if_neg h,if_neg (by omega)]

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] in
theorem coeff_polyList_exact (x : Nat → K) (L : Nat) (finite : ∀ i,L≤i→x i=0) :
    PerronDivision.coeff (polyList x L)=x := by
  funext n
  rw [coeff_polyList]
  by_cases h : n<L
  · rw [if_pos h]
  · rw [if_neg h,finite n (by omega)]

theorem norm_polyList_exact (x : Nat → K) (L : Nat) (finite : ∀ i,L≤i→x i=0) :
    PerronDivision.norm r (polyList x L)=mass r x L := by
  rw [←norm_mass_len,coeff_polyList_exact x L finite]
  simp [polyList]

/-- Finite arrays satisfying a uniform partial-mass bound admit exact
Horner coefficient-list representatives with the same bound. -/
theorem represent_poly_mass {x : Nat → K} {B : K} (finite : FiniteLabel x)
    (bound : ∀ n,mass r x n≤B) : ∃ P : List K,
      PerronDivision.coeff P=x ∧ PerronDivision.norm r P≤B := by
  obtain ⟨L,fin⟩ := finite
  refine ⟨polyList x L,coeff_polyList_exact x L fin,?_⟩
  rw [norm_polyList_exact x L fin]
  exact bound L

end SFTDimension.StableFactorInverse
