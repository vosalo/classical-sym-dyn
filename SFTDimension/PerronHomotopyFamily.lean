import SFTDimension.PerronHomotopyScalar

/-! Uniform finite-degree coefficient families; conversion of scalar
Lipschitz estimates to the analytic matrix norm. -/
namespace SFTDimension.PerronHomotopyFamily
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open PerronPathLift PerronHomotopyScalar PolynomialEval StableFactorInverse
open IntegralRounding (magnitude sum sum_zero sum_pick)
attribute [local instance] Semiring.natCast Ring.intCast
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {d N : Nat} {r : {x : K // 0≤x}}

theorem Lip_common (f : Fin d → K → K) (h : ∀ i,Lip (f i)) :
    ∃ B C, 0≤B ∧ 0≤C ∧
       (∀ i s, OnInterval s → magnitude (f i s)≤B) ∧
       ∀ i s t, OnInterval s → OnInterval t →
          magnitude (f i t-f i s)≤C*magnitude (t-s) := by
  induction d with
  | zero =>
    exact ⟨0,0,by grind,by grind,fun i=>Fin.elim0 i,fun i=>Fin.elim0 i⟩
  | succ d ih =>
    obtain ⟨B,C,b,c,fb,fc⟩ := ih (fun i=>f i.castSucc) (fun i=>h i.castSucc)
    obtain ⟨D,E,dp,ep,gb,gc⟩ := h (Fin.last d)
    refine ⟨B+D,C+E,by grind,by grind,?_ ,?_⟩
    · intro i s hs
      cases i using Fin.lastCases with
      | last => have := gb s hs; grind
      | cast i => have := fb i s hs; grind
    · intro i s t hs ht
      cases i using Fin.lastCases with
      | last =>
        exact IsPreorder.le_trans _ _ _ (gc s t hs ht)
          (OrderedRing.mul_le_mul_of_nonneg_right (by grind) (mag_nonneg _))
      | cast i =>
        exact IsPreorder.le_trans _ _ _ (fc i s t hs ht)
          (OrderedRing.mul_le_mul_of_nonneg_right (by grind) (mag_nonneg _))

/-- The uniform degree cutoff may be completely arbitrary; it is not
part of the tolerance in the tracking theorem. -/
def Family (A : K → M K d) : Prop :=
  (∃ N, ∀ s i j n, N≤n → A s i j n=0) ∧
    ∀ i j n, Lip (fun s=>A s i j n)

theorem Family.constant (A : M K d) (p : Polynomial A) : Family (fun _=>A) := by
  obtain ⟨N,h⟩ := p
  exact ⟨⟨N,fun _ i j n hn=>h i j n hn⟩,fun i j n=>Lip.const _⟩

theorem Family.dilation (A : M K d) (p : Polynomial A) :
    Family (fun s=>dilate s A) := by
  obtain ⟨N,h⟩ := p
  refine ⟨⟨N,fun s i j n hn=>by change A i j n*s^n=0; rw [h i j n hn,zero_mul]⟩,?_⟩
  intro i j n
  exact (Lip.const (A i j n)).mul (Lip.parameter.pow n)

theorem Family.add {A B : K → M K d} (a : Family A) (b : Family B) :
    Family (fun s=>AnalyticMatrix.add (A s) (B s)) := by
  obtain ⟨⟨N,h⟩,ha⟩ := a
  obtain ⟨⟨M,k⟩,hb⟩ := b
  refine ⟨⟨max N M,fun s i j n hn=>?_⟩,fun i j n=>(ha i j n).add (hb i j n)⟩
  change A s i j n+B s i j n=0
  rw [h _ _ _ _ (by omega),k _ _ _ _ (by omega),add_zero]

theorem Family.neg {A : K → M K d} (a : Family A) :
    Family (fun s=>AnalyticMatrix.neg (A s)) := by
  obtain ⟨⟨N,h⟩,ha⟩ := a
  exact ⟨⟨N,fun s i j n hn=>by change -A s i j n=0; rw [h _ _ _ _ hn]; grind⟩,
    fun i j n=>(ha i j n).neg⟩

theorem Family.mul {A B : K → M K d} (a : Family A) (b : Family B) :
    Family (fun s=>compose (A s) (B s)) := by
  obtain ⟨⟨N,h⟩,ha⟩ := a
  obtain ⟨⟨M,k⟩,hb⟩ := b
  refine ⟨⟨N+M,fun s i j n hn=>?_⟩,?_⟩
  · apply sum_zero
    intro l
    apply sum_zero
    intro q
    dsimp only
    by_cases hq : M≤q.val
    · rw [k _ _ _ _ hq,mul_zero]
    · rw [h _ _ _ _ (by omega),zero_mul]
  · intro i j n
    apply Lip.sum
    intro l
    apply Lip.sum
    intro q
    exact (ha i l (n-q.val)).mul (hb l j q.val)

omit [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem Family.polynomial {A : K → M K d} (a : Family A) (s : K) :
    Polynomial (A s) := by
  obtain ⟨⟨N,h⟩,_⟩ := a
  exact ⟨N, h s⟩

/-- Common uniform coefficient bounds over the finite nonzero support. -/
theorem Family.coefficients {A : K → M K d} (a : Family A) :
    ∃ N B C, 0≤B ∧ 0≤C ∧
      (∀ s i j n, N≤n → A s i j n=0) ∧
      (∀ s, OnInterval s → ∀ i j n, magnitude (A s i j n)≤B) ∧
      ∀ s t, OnInterval s → OnInterval t → ∀ i j n,
        magnitude (A t i j n-A s i j n)≤C*magnitude (t-s) := by
  classical
  obtain ⟨⟨N,h⟩,ha⟩ := a
  have v i j := Lip_common (d:=N) (fun k : Fin N => fun s=>A s i j k.val) (fun k=>ha i j k.val)
  -- A single bound can be taken as the sum of the individual row and
  -- column bounds (all constants are nonnegative).
  let B i j := Classical.choose (v i j)
  let C i j := Classical.choose (Classical.choose_spec (v i j))
  have BC i j := Classical.choose_spec (Classical.choose_spec (v i j))
  let b := sum d (fun i=>sum d (B i))
  let c := sum d (fun i=>sum d (C i))
  have sum_non {m : Nat} (f : Fin m → K) (non : ∀ i,0≤f i) : 0≤sum m f := by
    have q := sum_mono (f:=fun _ : Fin m => (0:K)) (g:=f) non
    rwa [sum_zero _ (fun _=>rfl)] at q
  have entry_le {m : Nat} (f : Fin m → K) (non : ∀ i,0≤f i) (j : Fin m) : f j≤sum m f := by
    have q := sum_mono (f:=fun i=>if i=j then f j else 0) (g:=f)
      (fun i=>by
        change (if i=j then f j else 0)≤f i
        by_cases e : i=j
        · subst i; rw [if_pos rfl]; exact IsPreorder.le_refl _
        · rw [if_neg e]; exact non i)
    rwa [sum_pick] at q
  have bnn : 0≤b := sum_non _ (fun i=>sum_non _ (fun j=>(BC i j).1))
  have cnn : 0≤c := sum_non _ (fun i=>sum_non _ (fun j=>(BC i j).2.1))
  have bl i j : B i j≤b :=
    IsPreorder.le_trans _ _ _ (entry_le _ (fun k=>(BC i k).1) j)
      (entry_le _ (fun k=>sum_non _ (fun l=>(BC k l).1)) i)
  have cl i j : C i j≤c :=
    IsPreorder.le_trans _ _ _ (entry_le _ (fun k=>(BC i k).2.1) j)
      (entry_le _ (fun k=>sum_non _ (fun l=>(BC k l).2.1)) i)
  refine ⟨N,b,c,bnn,cnn,h,fun s hs i j n=>?_,fun s t hs ht i j n=>?_⟩
  · by_cases hn : n<N
    · exact IsPreorder.le_trans _ _ _ ((BC i j).2.2.1 ⟨n,hn⟩ s hs) (bl i j)
    · rw [h s i j n (by omega),mag_zero']; exact bnn
  · by_cases hn : n<N
    · exact IsPreorder.le_trans _ _ _ ((BC i j).2.2.2 ⟨n,hn⟩ s t hs ht)
        (OrderedRing.mul_le_mul_of_nonneg_right (cl i j) (mag_nonneg _))
    · rw [h s i j n (by omega),h t i j n (by omega),show (0:K)-0=0 by grind,mag_zero']
      exact OrderedRing.mul_nonneg cnn (mag_nonneg _)

theorem finite_mass_bound {x : Nat → K} {B : K}
    (rl : r.val≤1) (_bp : 0≤B) (fin : ∀ n,N≤n→x n=0)
    (bound : ∀ n,magnitude (x n)≤B) : ∀ n, mass r.val x n≤(N:K)*B := by
  intro n
  have coeff := coeff_polyList_exact x N fin
  have q := PerronDivision.mass_coeff r.val r.property (polyList x N) n
  rw [norm_polyList_exact x N fin,coeff] at q
  apply IsPreorder.le_trans _ _ _ q
  apply (show total N (weight r.val x)≤(N:K)*B from ?_)
  unfold total
  rw [←sum_const N B]
  apply sum_mono
  intro i
  unfold weight
  have t := OrderedRing.mul_le_mul_of_nonneg_left (power_le_one r.property rl i.val) (mag_nonneg (x i.val))
  rw [mul_one] at t
  exact IsPreorder.le_trans _ _ _ t (bound _)

theorem Family.mass {A : K → M K d} (a : Family A) (rl : r.val≤1) :
    ∃ B C, 0≤B ∧ 0≤C ∧
      (∀ s,OnInterval s → NormBound r.val B (A s)) ∧
      ∀ s t, OnInterval s → OnInterval t →
        NormBound r.val (C*magnitude (t-s)) (sub (A t) (A s)) := by
  obtain ⟨N,B,C,b,c,h,hB,hC⟩ := a.coefficients
  let k := (d:K)*(N:K)
  have kn : 0≤k := OrderedRing.mul_nonneg (cast_nonneg _) (cast_nonneg _)
  refine ⟨k*B,k*C,OrderedRing.mul_nonneg kn b,OrderedRing.mul_nonneg kn c,?_ ,?_⟩
  · intro s hs
    have q := entry_to_row (r:=r.val) (A:=A s) (b:=(N:K)*B)
        (fun n i j=>finite_mass_bound rl b (h s i j) (hB s hs i j) n)
    exact (show (d:K)*((N:K)*B)=k*B by unfold k; grind) ▸ q
  · intro s t hs ht
    have q := entry_to_row (r:=r.val) (A:=sub (A t) (A s)) (b:=(N:K)*(C*magnitude (t-s)))
      (fun n i j=>finite_mass_bound rl (OrderedRing.mul_nonneg c (mag_nonneg _))
       (fun n hn=>by change A t i j n+ -A s i j n=0; rw [h _ _ _ _ hn,h _ _ _ _ hn]; grind)
       (fun n=>by have z := hC s t hs ht i j n; change magnitude (A t i j n+ -A s i j n)≤_; simpa only [show A t i j n+ -A s i j n=A t i j n-A s i j n by grind] using z) n)
    exact (show (d:K)*((N:K)*(C*magnitude (t-s)))=k*C*magnitude (t-s) by unfold k; grind) ▸ q

theorem Family.uniformAbs {L : K → Unit K d r} (arch : Arch K) (rl : r.val≤1)
    (f : Family (fun s=>(L s).f)) (g : Family (fun s=>(L s).g)) : UniformAbs L := by
  obtain ⟨B,C,b,c,bf,df⟩ := f.mass (r:=r) rl
  obtain ⟨D,E,dp,ep,bg,dg⟩ := g.mass (r:=r) rl
  refine ⟨⟨B+D,by grind,fun s hs=>⟨norm_mono (bf s hs) (by grind),norm_mono (bg s hs) (by grind)⟩⟩,?_⟩
  intro ε hp
  obtain ⟨η,ηp,q⟩ := arch.small ε hp (C+E) (by grind)
  refine ⟨η,ηp,fun s t hs ht st=>?_⟩
  have u := OrderedRing.mul_le_mul_of_nonneg_left st (show 0≤C+E by grind)
  have v := OrderedRing.mul_le_mul_of_nonneg_right (show C≤C+E by grind) (mag_nonneg (t-s))
  have w := OrderedRing.mul_le_mul_of_nonneg_right (show E≤C+E by grind) (mag_nonneg (t-s))
  exact ⟨norm_mono (df s t hs ht) (by grind),norm_mono (dg s t hs ht) (by grind)⟩

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] in
/-- Exact evaluation formula for polynomial lists. -/
theorem eval_polyList (ρ : K) (x : Nat → K) (N : Nat) :
    PerronDivision.eval ρ (polyList x N)=total N (fun n=>x n*ρ^n) := by
  induction N generalizing x with
  | zero => rfl
  | succ N ih =>
    unfold polyList
    rw [List.ofFn_succ]
    change x 0+ρ*PerronDivision.eval ρ (polyList (fun i=>x (i+1)) N)=_
    rw [ih,first,show x 0*ρ^0=x 0 by rw [pow_zero,mul_one]]
    congr 1
    rw [CommSemiring.mul_comm,←total_mul]
    apply total_congr
    intro j hj
    rw [pow_succ]
    grind

def evalAt (ρ : K) (N : Nat) (A : M K d) : Fin d → Fin d → K :=
  fun i j=>total N (fun n=>A i j n*ρ^n)

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] in
theorem evalAt_spec (ρ : K) (N : Nat) (A : M K d)
    (finite : ∀ i j n,N≤n→A i j n=0) : MatrixEval ρ A (evalAt ρ N A) := by
  intro i j
  exact ⟨polyList (A i j) N,coeff_polyList_exact _ _ (finite i j),eval_polyList _ _ _⟩

theorem evalAt_lip {A : K → M K d} (f : Family A) (ρ : K) (N : Nat) (i j : Fin d) :
    Lip (fun s=>evalAt ρ N (A s) i j) := by
  apply Lip.sum
  intro k
  exact (f.2 i j k.val).mul (Lip.const (ρ^k.val))

end SFTDimension.PerronHomotopyFamily
