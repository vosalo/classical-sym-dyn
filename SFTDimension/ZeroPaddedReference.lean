import SFTDimension.PaidReferenceBounds
import SFTDimension.UniformReferenceData
import SFTDimension.PaidRadiusTransfer
import SFTDimension.PaidPrincipalDiagonal
import SFTDimension.PerronHomotopyFamily
import SFTDimension.PaidTraceEmbedding

/-! Uniform analytic estimates under zero extension of adjacency
matrices. The identity extension of the presentation is treated
separately, so no fictitious mass per spare coordinate enters the
deleted-matrix estimates. -/
namespace SFTDimension.ZeroPaddedReference
open Rectangle MarkedBorder Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open IntegralRounding (sum sum_zero sum_add sum_pick magnitude power_nonneg)
open RankFreeColumnBounds RankFreeCapNorm WeightFilteredAlgebra RankFreeDiscountNorm AsymmetricGridRounding
open ReturnPathMass hiding Path
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
 {d D : Nat} {r b : K}

def zeroPad (A : M K d) (D : Nat) : M K D := fun i j=>
  if h:i.val<d ∧ j.val<d then A ⟨i.val,h.1⟩ ⟨j.val,h.2⟩ else fun _=>0

theorem inside (le : d≤D) (A : M K d) (i j : Fin d) :
    zeroPad A D (inc le i) (inc le j)=A i j := by simp [zeroPad,inc,i.isLt,j.isLt]

theorem outside (A : M K d) (i j : Fin D) (q : d≤i.val∨d≤j.val) :
    zeroPad A D i j=fun _=>0 := by unfold zeroPad; rw [dif_neg (by omega)]

theorem sum_pad (le : d≤D) (f : Fin D→K) (g : Fin d→K)
    (eq : ∀j,f (inc le j)=g j) (zero : ∀j,d≤j.val→f j=0) : sum D f=sum d g := by
  have t : d+(D-d)=D := by omega
  have sum_eq {a b : Nat} (q : a=b) (f : Fin a→K) : sum a f=sum b (fun j=>f (Fin.cast q.symm j)) := by subst b; rfl
  rw [sum_eq t.symm,SeriesBlockComparison.sum_blocks]
  have z (j : Fin d) : f (Fin.cast t (Fin.castAdd (D-d) j))=g j := eq j
  simp only [z]
  rw [sum_zero _ (fun j=>zero _ (by change d≤d+j.val;omega)),add_zero]

theorem colMass_eq (A : M K d) (le : d≤D) (n : Nat) (j : Fin d) :
    colMass r n (zeroPad A D) (inc le j)=colMass r n A j := by
  unfold colMass
  apply sum_pad le
  · intro i; rw [inside]
  · intro i hi; rw [outside _ _ _ (.inl hi),SeriesDeterminant.mass_zero]

theorem total_eq (A : M K d) (le : d≤D) (n : Nat) :
    totalMass r n (zeroPad A D)=totalMass r n A := by
  unfold totalMass
  apply sum_pad le
  · exact colMass_eq A le n
  · intro j hj; unfold colMass
    exact sum_zero _ (fun i=>by rw [outside _ _ _ (.inr hj),SeriesDeterminant.mass_zero])

theorem norm (A : M K d) (le : d≤D) (bp : 0≤b) (nb : NormBound r b A) :
    NormBound r b (zeroPad A D) := by
  intro n i
  by_cases hi:i.val<d
  · let i' : Fin d:=⟨i.val,hi⟩
    change sum D (fun j=>mass r (zeroPad A D (inc le i') j) n)≤_
    rw [sum_pad le _ (fun j=>mass r (A i' j) n) (fun j=>by rw [inside])
      (fun j hj=>by rw [outside _ _ _ (.inr hj),SeriesDeterminant.mass_zero])]
    exact nb n i'
  · rw [sum_zero _ (fun j=>by rw [outside _ _ _ (.inl (by omega)),SeriesDeterminant.mass_zero])]
    exact bp

theorem right_weight (A : M K d) (le : d≤D) (rp : 0≤r) (bp : 0≤b)
    (w : Fin d→Nat) (W : Fin D→Nat) (old : ∀j,W (inc le j)=w j)
    (bd : RightWeightBound r b (fun j=>r^w j) A) :
    RightWeightBound r b (fun j=>r^W j) (zeroPad A D) := by
  intro n j
  by_cases hj:j.val<d
  · let j' : Fin d:=⟨j.val,hj⟩
    change sum D (fun i=>r^W i*mass r (zeroPad A D i (inc le j')) n)≤b*r^W (inc le j')
    rw [sum_pad le _ (fun i=>r^w i*mass r (A i j') n) (fun i=>by rw [inside,old])
      (fun i hi=>by rw [outside _ _ _ (.inl hi),SeriesDeterminant.mass_zero,mul_zero]),old]
    exact bd n j'
  · rw [sum_zero _ (fun i=>by rw [outside _ _ _ (.inr (by omega)),SeriesDeterminant.mass_zero,mul_zero])]
    exact OrderedRing.mul_nonneg bp (power_nonneg rp _)

theorem total (A : M K d) (le : d≤D) (bd : TotalBound r b A) : TotalBound r b (zeroPad A D) := by
  intro n; rw [total_eq A le]; exact bd n

theorem adjacency_zeroPad (A : Counts d) (le : d≤D) :
    (fun i j=>fullAdj (K:=K) (RankTiling.pad A D) j i)=zeroPad (fun i j=>fullAdj (K:=K) A j i) D := by
  funext i j k
  cases k with
  | zero => unfold zeroPad; split <;> rfl
  | succ k =>
    unfold zeroPad fullAdj selectedAdj
    by_cases q:i.val<d ∧ j.val<d
    · rw [dif_pos q]
      have e : (⟨j,i,k⟩ : Edge D)=RankTiling.incEdge le ⟨⟨j.val,q.2⟩,⟨i.val,q.1⟩,k⟩ := rfl
      change (RankTiling.pad A D ⟨j,i,k⟩ : K) = (A ⟨⟨j.val,q.2⟩,⟨i.val,q.1⟩,k⟩ : K)
      rw [e,RankTiling.pad_old]
    · rw [dif_neg q]
      change (RankTiling.pad A D ⟨j,i,k⟩ : K) = 0
      have e : RankTiling.pad A D ⟨j,i,k⟩=0 := by
        unfold RankTiling.pad
        exact dif_neg (show ¬(j.val<d ∧ i.val<d) by omega)
      rw [e]; simp [Ring.intCast_zero]

theorem hubDelete_pad (A : M K d) (le : d≤D) (o : Fin d) :
    hubDelete (zeroPad A D) (inc le o)=zeroPad (hubDelete A o) D := by
  funext i j k
  by_cases hi:i.val<d
  · by_cases hj:j.val<d
    · let i':Fin d:=⟨i.val,hi⟩
      let j':Fin d:=⟨j.val,hj⟩
      change hubDelete (zeroPad A D) (inc le o) (inc le i') (inc le j') k=zeroPad (hubDelete A o) D (inc le i') (inc le j') k
      rw [inside,hubDelete,hubDelete]
      by_cases q : i'≠o ∧ j'≠o
      · rw [if_pos q,if_pos ⟨fun z=>q.1 (RankTiling.inc_inj le z),fun z=>q.2 (RankTiling.inc_inj le z)⟩,inside]
      · rw [if_neg q,if_neg (fun z=>q ⟨fun e=>z.1 (congrArg _ e),fun e=>z.2 (congrArg _ e)⟩)]
    · rw [outside _ _ _ (.inr (by omega))]; unfold hubDelete; split
      · rw [outside _ _ _ (.inr (by omega))]
      · rfl
  · rw [outside _ _ _ (.inl (by omega))]; unfold hubDelete; split
    · rw [outside _ _ _ (.inl (by omega))]
    · rfl

theorem zeroPad_sub (A B : M K d) (D : Nat) :
    sub (zeroPad A D) (zeroPad B D)=zeroPad (sub A B) D := by
  funext i j k
  unfold sub add neg zeroPad
  by_cases q:i.val<d ∧ j.val<d
  · simp only [dif_pos q]
  · simp only [dif_neg q]; grind

theorem total_neg (A : M K d) (n : Nat) :
    totalMass r n (neg A)=totalMass r n A := by
  unfold totalMass colMass neg
  simp only [RankFreeEntryDet.mass_neg]

theorem total_add_bound (rp : 0≤r) (A B : M K d) (n : Nat) :
    totalMass r n (add A B)≤totalMass r n A+totalMass r n B := by
  unfold totalMass
  rw [←sum_add]
  apply sum_mono
  intro j
  unfold colMass
  rw [←sum_add]
  apply sum_mono
  intro i
  exact mass_add rp _ _ n

theorem delayed (A : Counts d) :
    AnalyticMatrix.Delayed 1 (fun i j=>fullAdj (K:=K) A j i) := by
  intro i j k h
  have z:k=0 := by omega
  subst k
  rfl

theorem polynomial (A : Counts d) (f : IsolateShort.FiniteTable A) :
    Polynomial (logicalPresentation (K:=K) A) := by
  obtain ⟨n,h⟩:=f
  refine ⟨n+2,?_⟩
  intro i j k hk
  cases k with
  | zero=>omega
  | succ k=>
    have a:=h ⟨j,i,k⟩ (by change n<k;omega)
    unfold logicalPresentation sub add neg I identity
    change (if i=j then SeriesInverse.unit K else fun _=>0) (k+1)+ -(A ⟨j,i,k⟩:K)=0
    rw [a,Ring.intCast_zero]
    split <;> simp [SeriesInverse.unit] <;> grind

theorem finite_pad (A : Counts d) (f : IsolateShort.FiniteTable A) :
    IsolateShort.FiniteTable (RankTiling.pad A D) := by
  obtain ⟨n,h⟩:=f
  refine ⟨n,?_⟩
  intro e he
  unfold RankTiling.pad
  split
  · exact h _ he
  · rfl

/-- A diagonal monomial inventory on the original indices, with no
principal term in the unmarked coordinates. -/
def principal (mask : Fin d→Prop) [DecidablePred mask] (D₀ : Fin d→Nat) : M K d :=
  fun i j k=>if mask j ∧ i=j ∧ k=D₀ j then 1 else 0

def principalValues (mask : Fin d→Prop) [DecidablePred mask] (D₀ : Fin d→Nat) (ρ : K) :
    Fin d→K := fun j=>if mask j then ρ^D₀ j else 0

theorem principal_mass (mask : Fin d→Prop) [DecidablePred mask] (D₀ : Fin d→Nat)
    (rp : 0≤r) (inv : sum d (fun j=>r^D₀ j)≤b) :
    TotalBound r b (principal mask D₀) := by
  intro n
  apply IsPreorder.le_trans _ _ _ _ inv
  unfold totalMass
  apply sum_mono
  intro j
  unfold colMass principal
  have e : (fun i=>mass r (fun k=>if mask j ∧ i=j ∧ k=D₀ j then (1:K) else 0) n)=
    fun i=>if i=j then mass r (fun k=>if mask j ∧ k=D₀ j then (1:K) else 0) n else 0 := by
    funext i
    by_cases q:i=j
    · simp [q]
    · simp [q,SeriesDeterminant.mass_zero]
  rw [e,sum_pick]
  by_cases q:mask j
  · simpa only [q,true_and] using ReturnPathMass.mass_one_monomial rp (D₀ j) n
  · simp [q,SeriesDeterminant.mass_zero,power_nonneg rp]

theorem values_le (mask : Fin d→Prop) [DecidablePred mask] (D₀ : Fin d→Nat)
    {ρ r : K} (hp : 0≤ρ) (hr : ρ≤r) (ρ1 : ρ≤1) (dp : ∀j,mask j→0<D₀ j)
    (inv : sum d (fun j=>r^D₀ j)≤b) :
    (∀j,0≤principalValues mask D₀ ρ j ∧ principalValues mask D₀ ρ j≤ρ) ∧
      sum d (principalValues mask D₀ ρ)≤b := by
  constructor
  · intro j; unfold principalValues; split
    · next q=>
      have t:=StableTrackingNorm.power_antitone ρ hp ρ1 (show 1≤D₀ j by have := dp j q;omega)
      rw [pow_one] at t
      exact ⟨power_nonneg hp _,t⟩
    · exact ⟨IsPreorder.le_refl _,hp⟩
  · apply IsPreorder.le_trans _ _ _ _ inv
    apply sum_mono
    intro j; unfold principalValues; split
    · exact pow_mono_nonneg hp hr _
    · exact power_nonneg (IsPreorder.le_trans _ _ _ hp hr) _

open PolynomialEval PerronHomotopyFamily StableFactorInverse
theorem eval_monomial (ρ : K) (k : Nat) :
    Eval ρ (fun n=>if n=k then (1:K) else 0) (ρ^k) := by
  let x : Nat→K := fun n=>if n=k then 1 else 0
  refine ⟨polyList x (k+1),coeff_polyList_exact x _ (fun n h=>by unfold x;rw [if_neg (by omega)]),?_⟩
  rw [eval_polyList]
  unfold SeriesInverse.total
  let j : Fin (k+1) := ⟨k,by omega⟩
  have e : (fun i : Fin (k+1)=>x i.val*ρ^i.val)=fun i=>if i=j then ρ^k else 0 := by
    funext i
    by_cases q:i=j
    · subst i; simp [x,j,one_mul]
    · have h:i.val≠k:=fun z=>q (Fin.ext z)
      simp [x,h,q,zero_mul]
  rw [e,sum_pick]

theorem principal_off (mask : Fin d→Prop) [DecidablePred mask] (D₀ : Fin d→Nat)
    (i j : Fin d) (ne : i≠j) : principal (K:=K) mask D₀ i j=fun _=>0 := by
  funext k; simp [principal,ne]

theorem principal_eval (mask : Fin d→Prop) [DecidablePred mask] (D₀ : Fin d→Nat)
    (ρ : K) (j : Fin d) :
    Eval ρ (principal mask D₀ j j) (principalValues mask D₀ ρ j) := by
  unfold principal principalValues
  by_cases q:mask j
  · simpa only [q,true_and,and_true] using eval_monomial ρ (D₀ j)
  · simpa only [q,false_and,if_false] using (Eval.zero (K:=K) (ρ:=ρ))

def padValues (z : Fin d→K) (D : Nat) : Fin D→K := fun i=>
  if h:i.val<d then z ⟨i.val,h⟩ else 0

theorem padValues_sum (le : d≤D) (z : Fin d→K) :
    sum D (padValues z D)=sum d z := by
  apply sum_pad le
  · intro j; simp [padValues,inc,j.isLt]
  · intro j h; simp [padValues,Nat.not_lt_of_ge h]

theorem padValues_bounds (z : Fin d→K) {ρ : K} (hp : 0≤ρ)
    (v : ∀j,0≤z j ∧ z j≤ρ) :
    ∀j,0≤padValues z D j ∧ padValues z D j≤ρ := by
  intro j; unfold padValues; split
  · exact v _
  · exact ⟨IsPreorder.le_refl _,hp⟩

theorem padPrincipal_off (le : d≤D) (mask : Fin d→Prop) [DecidablePred mask] (D₀ : Fin d→Nat)
    (i j : Fin D) (ne : i≠j) : zeroPad (principal (K:=K) mask D₀) D i j=fun _=>0 := by
  by_cases q:d≤i.val∨d≤j.val
  · exact outside _ _ _ q
  · let i':Fin d:=⟨i.val,by omega⟩
    let j':Fin d:=⟨j.val,by omega⟩
    change zeroPad (principal (K:=K) mask D₀) D (inc le i') (inc le j')=_
    rw [inside]
    exact principal_off _ _ _ _ (fun h=>ne (congrArg (inc le) h))

theorem padPrincipal_eval (le : d≤D) (mask : Fin d→Prop) [DecidablePred mask] (D₀ : Fin d→Nat)
    (ρ : K) (j : Fin D) :
    Eval ρ (zeroPad (principal mask D₀) D j j) (padValues (principalValues mask D₀ ρ) D j) := by
  by_cases q:j.val<d
  · let j':Fin d:=⟨j.val,q⟩
    change Eval ρ (zeroPad (principal mask D₀) D (inc le j') (inc le j')) _
    rw [inside]
    unfold padValues
    rw [dif_pos q]
    exact principal_eval _ _ _ _
  · rw [outside _ _ _ (.inr (by omega))]
    unfold padValues
    rw [dif_neg q]
    exact Eval.zero

theorem total_neg_sub (A B : M K d) (n : Nat) :
    totalMass r n (sub (neg A) (neg B))=totalMass r n (sub A B) := by
  have e:sub (neg A) (neg B)=neg (sub A B) := by funext i j k; unfold sub add neg; grind
  rw [e,total_neg]

theorem total_near (rp : 0≤r) (A P : M K d) (n : Nat) :
    totalMass r n A≤totalMass r n (sub A P)+totalMass r n P := by
  have eq:add (sub A P) P=A := by funext i j k; unfold sub add neg; grind
  have b:=total_add_bound (r:=r) rp (sub A P) P n; rwa [eq] at b

#print axioms principal_mass
#print axioms adjacency_zeroPad
#print axioms hubDelete_pad
end SFTDimension.ZeroPaddedReference
