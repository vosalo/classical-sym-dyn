import SFTDimension.WeightedEndpointRay
import SFTDimension.UniformCofactorLower

/-! A normalized null row on a capped, nonnegative weighted presentation
with strict deletion contraction is nonnegative. It induces a dimension
trace directly; positive comparison needs no independently supplied PF
eigenvector. -/
namespace SFTDimension.PerronTraceContraction
open Whitehead PresentationModel Lean.Grind Semiring Std AnalyticMatrix
open Stream FreePolynomialMatrix SeriesInverse SeriesDeterminant PolynomialEval
open Rectangle MergeRouteAction WeightedPresentation WeightedTableDet
open IntegralRounding (sum sum_zero sum_add sum_pick magnitude power_nonneg)
open AddCommMonoid AddCommGroup
noncomputable section
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
attribute [local instance] Semiring.natCast Ring.intCast
variable {d n : Nat} {ρ : K}

def negativePart (x : K) : K := if 0≤x then 0 else -x

theorem np_nonneg (x : K) : 0≤negativePart x := by unfold negativePart; split <;> grind
theorem np_lower (x : K) : -x≤negativePart x := by unfold negativePart; split <;> grind
theorem np_vanish {x : K} (h : negativePart x=0) : 0≤x := by
  unfold negativePart at h
  split at h <;> grind

/-- Only the deleted rows of the physical transposed adjacency are
contractive. Negative mass of a normalized null row cannot persist.
No bound on hub excursions is needed. -/
private theorem sum_neg_local (f : Fin d→K) : -(sum d f)=sum d (fun i=>-f i) := by
  induction d with
  | zero=>simp [IntegralRounding.sum,AddCommGroup.neg_zero]
  | succ d ih=>simp only [IntegralRounding.sum,neg_add,ih]

theorem nonnegative (o : Fin d) (A : Fin d→Fin d→K) (w : Fin d→K) (b : K)
    (an : ∀ i j,0≤A i j) (wn : w o=1)
    (row : ∀ j,w j=sum d (fun i=>w i*A i j))
    (cap : ∀i,i≠o→sum d (fun j=>if j=o then 0 else A i j)≤b)
    (bl : b<1) : ∀j,0≤w j := by
  let v := fun i=>negativePart (w i)
  have vn (i : Fin d) : 0≤v i:=np_nonneg _
  have vo : v o=0 := by unfold v negativePart; rw [wn,if_pos OrderedRing.zero_le_one]
  have bound (j : Fin d) : v j≤sum d (fun i=>v i*(if j=o then 0 else A i j)) := by
    by_cases q:j=o
    · subst j;rw [vo];exact RankFreeColumnBounds.sum_nonneg (fun i=>by rw [if_pos rfl,mul_zero];exact IsPreorder.le_refl _)
    simp only [if_neg q]
    change negativePart (w j)≤_
    by_cases h:0≤w j
    · rw [negativePart,if_pos h];exact RankFreeColumnBounds.sum_nonneg (fun i=>OrderedRing.mul_nonneg (vn i) (an i j))
    rw [negativePart,if_neg h,row j]
    rw [sum_neg_local]
    apply sum_mono
    intro i
    rw [←Ring.neg_mul]
    exact OrderedRing.mul_le_mul_of_nonneg_right (np_lower (w i)) (an i j)
  let S:=sum d v
  have Sn : 0≤S:=RankFreeColumnBounds.sum_nonneg vn
  have eq := sum_mono bound
  rw [swap_sum] at eq
  have step : S≤b*S := by
    apply IsPreorder.le_trans _ _ _ eq
    rw [←sum_scalar_mul]
    apply sum_mono
    intro i
    rw [sum_scalar_mul]
    by_cases q:i=o
    · subst i; rw [vo,mul_zero,zero_mul];exact IsPreorder.le_refl _
    rw [CommSemiring.mul_comm b]
    exact OrderedRing.mul_le_mul_of_nonneg_left (cap i q) (vn i)
  have Sz : S=0 := by
    apply Classical.byContradiction
    intro no
    have p := OrderedRing.mul_lt_mul_of_pos_right bl (show 0<S by grind)
    rw [one_mul] at p
    grind
  intro j
  have le : v j≤S := by
    unfold S
    rw [←sum_pick j (v j)]
    apply sum_mono
    intro i
    by_cases q:i=j
    · subst i;rw [if_pos rfl];exact IsPreorder.le_refl _
    · rw [if_neg q];exact vn i
  exact np_vanish (show v j=0 by have := vn j;grind)

/-- Quotient descent for the actual polynomial presentation. -/
def factor {V X Y : Space} (P : Presentation V X) (H : Hom V Y)
    (kills : ∀ z,H (P.F z)=0) : Hom X Y := by
  let f := fun z:X=>H (Classical.choose (P.onto z))
  have eq : ∀ z,f (P.π z)=H z := by
    intro z
    let x := Classical.choose (P.onto (P.π z))
    have bx : P.π x=P.π z:=Classical.choose_spec (P.onto _)
    have bz : P.π (x-z)=0 := by rw [P.π.sub,bx,AddCommGroup.sub_self]
    obtain ⟨y,hy⟩:=(P.exactAt _).mp bz
    have h:=kills y
    rw [hy,H.sub] at h
    change H x=H z
    rw [AddCommGroup.sub_eq_add_neg] at h
    have r:=congrArg (fun q:Y=>q+H z) h
    change H x + -H z + H z=0+H z at r
    rw [AddCommMonoid.add_assoc,neg_add_cancel,AddCommMonoid.add_zero,AddCommMonoid.zero_add] at r
    exact r
  refine ⟨f,?_,?_⟩
  · intro x y
    obtain ⟨u,rfl⟩:=P.onto x
    obtain ⟨v,rfl⟩:=P.onto y
    rw [←P.π.add,eq,eq,eq,H.add]
  · intro x
    obtain ⟨u,rfl⟩:=P.onto x
    rw [←P.π.time,eq,eq,H.time]

theorem factor_commute {V X Y : Space} (P : Presentation V X) (H : Hom V Y)
    (kills : ∀ z,H (P.F z)=0) (z : V) :
    factor P H kills (P.π z)=H z := by
  change H (Classical.choose (P.onto (P.π z)))=H z
  let x := Classical.choose (P.onto (P.π z))
  have bx : P.π x=P.π z:=Classical.choose_spec (P.onto _)
  have bz : P.π (x-z)=0 := by rw [P.π.sub,bx,AddCommGroup.sub_self]
  obtain ⟨y,hy⟩:=(P.exactAt _).mp bz
  have h:=kills y
  rw [hy,H.sub] at h
  rw [AddCommGroup.sub_eq_add_neg] at h
  have r:=congrArg (fun q:Y=>q+H z) h
  change H x + -H z + H z=0+H z at r
  rw [AddCommMonoid.add_assoc,neg_add_cancel,AddCommMonoid.add_zero,AddCommMonoid.zero_add] at r
  exact r

open PerronTraceEval
theorem kills_of_null {X : Space} (P : Presentation (M d) X)
    (w : Fin d→K) (Y : Fin d→Fin d→K)
    (ev : MatrixEval ρ (readK (K:=K) P.F) Y)
    (null : PerronDivision.rowMul w Y=fun _=>0) :
    ∀ x,coefficientHom ρ w (P.F x)=0 := by
  have eq : (coefficientHom ρ w).comp P.F= (coefficientHom ρ w).plus (coefficientHom ρ w).minus := by
    apply (PresentationModel.basis (Z d)).unique
    intro j
    change coefficientHom ρ w (P.F (gen j))=coefficientHom ρ w (gen j)+ -coefficientHom ρ w (gen j)
    rw [add_neg_cancel]
    have b := hom_eval (coefficientHom ρ w) P.F ev j
    simp only [coefficientHom_gen,null] at b
    exact b.symm
  intro x
  have q:=congrArg (fun (h:Hom (M d) (scalar ρ))=>h x) eq
  change coefficientHom ρ w (P.F x)=coefficientHom ρ w x+ -coefficientHom ρ w x at q
  exact q.trans (add_neg_cancel _)


theorem scalar_power (p : Nat) (x : K) :
    (scalar ρ).power p x=ρ^p*x := by
  induction p with
  | zero=>change x=ρ^0*x;rw [pow_zero,one_mul]
  | succ p ih=>
    rw [Whitehead.Space.power_succ,ih,pow_succ]
    change ρ*(ρ^p*x)=ρ^p*ρ*x
    grind

theorem hom_stage0 {n : Nat} {A : SFTDimension.Mat n n}
    (τ : Hom (limit A) (scalar ρ)) (x : Vec n) :
    τ (Dim.stage A 0 x)=rowDot (fun i=>τ (Dim.stage A 0 (unitVec i))) x := by
  apply vec_ind (P:=fun x=>τ (Dim.stage A 0 x)=rowDot (fun i=>τ (Dim.stage A 0 (unitVec i))) x)
  · rw [Dim.stage_zero,τ.zero,dot_zero]
  · intro j;rw [dot_unit]
  · intro u v hu hv;rw [Dim.stage_add,τ.add,dot_add,hu,hv]
  · intro u hu
    have q := dot_add (fun i=>τ (Dim.stage A 0 (unitVec i))) u (fun i=>-u i)
    simp only [Int.add_right_neg,dot_zero] at q
    rw [Dim.stage_neg,τ.neg,hu]
    change -(rowDot (fun i=>τ (Dim.stage A 0 (unitVec i))) u)=_
    grind

theorem hom_stage {n : Nat} {A : SFTDimension.Mat n n}
    (τ : Hom (limit A) (scalar ρ)) (p : Nat) (x : Vec n) :
    τ (Dim.stage A p x)=ρ^p*rowDot (fun i=>τ (Dim.stage A 0 (unitVec i))) x := by
  have eq : (limit A).power p (Dim.stage A 0 x)=Dim.stage A p x := by
    induction p with
    | zero=>rfl
    | succ p ih=>rw [Whitehead.Space.power_succ,ih];exact Dim.delay_stage _ _
  rw [←eq,τ.power,scalar_power,hom_stage0]

theorem hom_eigen {n : Nat} {A : SFTDimension.Mat n n}
    (τ : Hom (limit A) (scalar ρ)) (x : Vec n) :
    ρ*rowDot (fun i=>τ (Dim.stage A 0 (unitVec i))) (A x)=
      rowDot (fun i=>τ (Dim.stage A 0 (unitVec i))) x := by
  have eq : Dim.stage A 1 (A x)=Dim.stage A 0 x:=Dim.stage_move 0 1 x
  have e : τ (Dim.stage A 1 (A x))=τ (Dim.stage A 0 x):=congrArg (fun z=>τ z) eq
  rw [hom_stage,hom_stage0,pow_one] at e
  exact e

theorem hom_nonnegative {n : Nat} {A : SFTDimension.Mat n n}
    (τ : Hom (limit A) (scalar ρ)) (rp : 0≤ρ)
    (basis_pos : ∀ i,0≤(show K from τ (Dim.stage A 0 (unitVec i))))
    (z : Dim A) (zp : Dim.positive z) : 0≤(show K from τ z) := by
  obtain ⟨p,hp⟩:=Dim.pos_surj z zp
  obtain ⟨x,xp,rfl⟩:=hp p (Nat.le_refl p)
  rw [hom_stage]
  have dot : 0≤rowDot (fun i=>τ (Dim.stage A 0 (unitVec i))) x :=
    RankFreeColumnBounds.sum_nonneg (fun i=>OrderedRing.mul_nonneg (basis_pos i) (OrderedRing.nonneg_intCast_of_nonneg _ (xp i)))
  exact OrderedRing.mul_nonneg (power_nonneg rp p) dot

/-- A nonzero nonnegative dimension trace on a primitive matrix has
strictly positive basis values. This uses just finite positive powers. -/
theorem primitive_eigen {n : Nat} {A : SFTDimension.Mat n n}
    (τ : Hom (limit A) (scalar ρ)) (rp : 0<ρ)
    (prim : Primitive A)
    (basis_nn : ∀ i,0≤(show K from τ (Dim.stage A 0 (unitVec i))))
    (nonzero : ∃ z,τ z≠0) :
    ∃ w : Fin n→K, (∀i,0<w i) ∧ (∀x,ρ*rowDot w (A x)=rowDot w x) := by
  let w := fun i=>τ (Dim.stage A 0 (unitVec i))
  have wp : ∃ i,0<w i := by
    apply Classical.byContradiction
    intro no
    have zero (i : Fin n) : w i=0 := by
      have a:=basis_nn i
      by_cases q:w i=0
      · exact q
      · exact False.elim (no ⟨i,by change (0:K)≤w i at a;grind⟩)
    obtain ⟨z,zn⟩:=nonzero
    obtain ⟨p,x,rfl⟩:=Dim.stage_surj z
    apply zn
    rw [hom_stage]
    change ρ^p*rowDot w x=0
    unfold rowDot
    rw [sum_zero _ (fun i=>by rw [zero,zero_mul]),mul_zero]
  obtain ⟨j,jp⟩:=wp
  obtain ⟨p,pp,pa⟩:=prim.2
  refine ⟨w,?_,hom_eigen τ⟩
  intro i
  have q:=dot_pow (hom_eigen τ) p (unitVec i)
  change ρ^p*rowDot w (A.pow p (unitVec i))=rowDot w (unitVec i) at q
  rw [dot_unit] at q
  have all (k : Fin n) : 0<(A.pow p (unitVec i) k:K) := by
    have z := pa i k
    have u:=OrderedRing.nonneg_intCast_of_nonneg (R:=K) (A.pow p (unitVec i) k-1) (by omega)
    rw [Ring.intCast_sub,Ring.intCast_one] at u
    have := OrderedRing.zero_lt_one (R:=K)
    grind
  have t := OrderedRing.mul_pos jp (all j)
  have bd : w j*(A.pow p (unitVec i) j:K)≤rowDot w (A.pow p (unitVec i)) := by
    unfold rowDot
    rw [←sum_pick j (w j*(A.pow p (unitVec i) j:K))]
    apply sum_mono
    intro k
    by_cases q:k=j
    · subst k;rw [if_pos rfl];exact IsPreorder.le_refl _
    · rw [if_neg q];exact OrderedRing.mul_nonneg (basis_nn k) (by have := all k;grind)
  have powpos (q:Nat) : 0<ρ^q := by
    induction q with
    | zero=>rw [pow_zero];exact OrderedRing.zero_lt_one
    | succ q ih=>rw [pow_succ];exact OrderedRing.mul_pos ih rp
  have ppos:=powpos p
  rw [←q]
  exact OrderedRing.mul_pos ppos (by grind)


open UnitPhase
variable {C : Counts d}
/-- Recover the dimension trace of the private unit subdivision from its
finite weighted null row. All interior generator values have the
correct time exponents, including the final interior vertex. -/
theorem weighted_trace (D : Data (lab C)) (good : Good C)
    (w : Fin d→K) (wn : ∀j,0≤w j) (rp : 0≤ρ)
    (Z : Fin d→Fin d→K)
    (ev : MatrixEval ρ (MarkedBorder.logicalPresentation (K:=K) C) Z)
    (null : PerronDivision.rowMul w Z=fun _=>0) :
    ∃ τ : Hom (limit D.graph) (scalar ρ),
      (∀ j,τ ((weighted D).π (gen j))=w j) ∧
      (∀ z,Dim.positive z→0≤(show K from τ z)) := by
  rw [←read_weighted D good] at ev
  let H := coefficientHom ρ w
  let h := kills_of_null (weighted D) w Z ev null
  let τ := factor (weighted D) H h
  have gen_eq (j : Fin d) : τ ((weighted D).π (gen j))=w j := by
    rw [show τ ((weighted D).π (gen j))=H (gen j) from factor_commute (weighted D) H h _,coefficientHom_gen]
  refine ⟨τ,gen_eq,?_⟩
  apply hom_nonnegative τ rp
  intro i
  rw [←D.V.left i]
  cases q:D.V.read i with
  | orig j=>
    change 0≤(show K from τ (D.gen 0 j))
    rw [←quotient_origin D j]
    change 0≤(show K from τ ((weighted D).π (gen j)))
    rw [gen_eq j]
    exact wn j
  | interior p hp=>
    have e : quotientMap D (compress D (u D (.interior p hp)))=
      Dim.stage D.graph 0 (unitVec (D.V.name (.interior p hp))) :=
      congrArg (fun (h:Hom (free D.graph) (limit D.graph))=>h (u D (.interior p hp))) (quotient_commute D)
    change 0≤(show K from τ (Dim.stage D.graph 0 (unitVec (D.V.name (.interior p hp)))))
    rw [←e,compress_gen]
    change 0≤(show K from τ ((weighted D).π ((M d).power _ (gen _))))
    rw [show τ ((weighted D).π ((M d).power ((lab C p.letter).extra+1-p.offset) (gen (lab C p.letter).dst)))=
      H ((M d).power ((lab C p.letter).extra+1-p.offset) (gen (lab C p.letter).dst)) from factor_commute (weighted D) H h _]
    rw [H.power,scalar_power,coefficientHom_gen]
    exact OrderedRing.mul_nonneg (power_nonneg rp _) (wn _)

/-- The normalized capped row can replace a supplied positive
eigenvector on any primitive matrix with the same ordered dimension
module. In particular no first conjugacy is used. -/
theorem primitive_eigen_of_weighted (D : Data (lab C)) (good : Good C)
    {A : SFTDimension.Mat n n} (I : SFTDimension.Iso A D.graph)
    (prim : Primitive A) (rp : 0<ρ)
    (w : Fin d→K) (o : Fin d) (wn : w o=1) (wp : ∀j,0≤w j)
    (Z : Fin d→Fin d→K)
    (ev : MatrixEval ρ (MarkedBorder.logicalPresentation (K:=K) C) Z)
    (null : PerronDivision.rowMul w Z=fun _=>0) :
    ∃ z : Fin n→K, (∀i,0<z i) ∧ (∀x,ρ*rowDot z (A x)=rowDot z x) := by
  obtain ⟨τ,ge,nn⟩:=weighted_trace D good w wp (by grind) Z ev null
  let T:=τ.comp (dimHom I.act I.forward)
  apply primitive_eigen T rp prim
  · intro j
    apply nn
    exact I.forward.pos _ (Dim.stage_pos _ (fun j=>by unfold unitVec;split <;> omega))
  · let z := (weighted D).π (gen o)
    refine ⟨I.inv z,?_⟩
    change τ (I.act (I.inv z))≠0
    rw [I.right,ge o,wn]
    have := OrderedRing.zero_lt_one (R:=K)
    grind

#print axioms nonnegative
#print axioms primitive_eigen_of_weighted

open StableFactorInverse
theorem eval_nonnegative {x : Nat→K} {v : K}
    (ev : Eval ρ x v) (rp : 0≤ρ) (xp : ∀k,0≤x k) : 0≤v := by
  obtain ⟨P,e,h⟩:=ev
  rw [←h]
  have p : ∀n,0≤PerronDivision.coeff P n := by rw [e];exact xp
  clear xp h e x v
  induction P with
  | nil=>simp [PerronDivision.eval];exact IsPreorder.le_refl _
  | cons a P ih=>
    have h0:=p 0
    have tail (n:Nat): 0≤PerronDivision.coeff P n:=p (n+1)
    have t:=OrderedRing.mul_nonneg rp (ih tail)
    change 0≤a at h0
    change 0≤a+ρ*PerronDivision.eval ρ P
    grind

theorem finite_eval_mass {x : Nat→K} {v r : K} {N : Nat}
    (rp : 0≤ρ) (rr : ρ≤r) (ev : Eval ρ x v)
    (fin : ∀k,N≤k→x k=0) : magnitude v≤mass r x N := by
  let L:=polyList x N
  have E : Eval ρ x (PerronDivision.eval ρ L) :=
    ⟨L,coeff_polyList_exact x N fin,rfl⟩
  rw [ev.unique E,←norm_polyList_exact x N fin]
  exact PerronDivision.abs_eval_le ρ r rp rr L

theorem row_fixed {Z : Fin d→Fin d→K} {w : Fin d→K}
    (null : PerronDivision.rowMul w Z=fun _=>0) :
    ∀j,w j=sum d (fun i=>w i*((if i=j then 1 else 0)-Z i j)) := by
  intro j
  have eq (i : Fin d) : w i*((if i=j then 1 else 0)-Z i j)
    = (if i=j then w j else 0)+ -(w i*Z i j) := by
    by_cases q:i=j
    · subst i;rw [if_pos rfl];grind
    · rw [if_neg q];grind
  simp only [eq,sum_add,sum_pick,←sum_neg_local]
  have t := congrFun null j
  change sum d (fun i=>w i*Z i j)=0 at t
  rw [t]
  grind

/-- This is the actual full adjacency of the finite weighted table,
evaluated at ρ, not a row-space or positivity approximation. The
deletion row norm at any radius r≥ρ is enough. -/
theorem weighted_null_nonnegative (D : Data (lab C)) (good : Good C)
    (w : Fin d→K) (o : Fin d) (wn : w o=1)
    (rp : 0≤ρ) {r b : K} (rr : ρ≤r) (bl : b<1)
    (Z : Fin d→Fin d→K)
    (ev : MatrixEval ρ (MarkedBorder.logicalPresentation (K:=K) C) Z)
    (null : PerronDivision.rowMul w Z=fun _=>0)
    (bound : NormBound r b (RankFreeCapNorm.hubDelete (fun i j=>MarkedBorder.fullAdj (K:=K) C j i) o)) :
    ∀j,0≤w j := by
  let A := fun i j=>MarkedBorder.fullAdj (K:=K) C j i
  let W : Fin d→Fin d→K := fun i j=>(if i=j then 1 else 0)-Z i j
  have adj : MatrixEval ρ A W := by
    have e:= (MatrixEval.ident (K:=K) (ρ:=ρ) d).sub ev
    change MatrixEval ρ (sub I (sub I A)) W at e
    have eq : sub I (sub I A)=A := by funext i j k;unfold sub add neg;grind
    rwa [eq] at e
  have adj_nn (i j : Fin d) (k : Nat) : 0≤A i j k := by
    cases k with
    | zero=>exact IsPreorder.le_refl _
    | succ k=>
      change 0≤(if True then (C ⟨j,i,k⟩:K) else 0)
      rw [if_pos trivial]
      exact OrderedRing.nonneg_intCast_of_nonneg _ (good _)
  have Wn (i j : Fin d) : 0≤W i j := eval_nonnegative (adj i j) rp (adj_nn i j)
  have pf : Polynomial (MarkedBorder.logicalPresentation (K:=K) C) := by
    rw [←read_weighted D good]
    exact readK_poly _
  obtain ⟨N,fin⟩:=pf
  have afin (i j : Fin d) (k : Nat) (nk : N+1≤k) : A i j k=0 := by
    have z := fin i j k (by omega)
    change sub I A i j k=0 at z
    unfold sub add neg I identity at z
    by_cases q:i=j
    · rw [if_pos q,SeriesInverse.unit,if_neg (by omega)] at z;grind
    · rw [if_neg q] at z;grind
  apply nonnegative o W w b Wn wn (row_fixed null) _ bl
  intro i ni
  have bnd := bound (N+1) i
  unfold NormBound at bound
  apply IsPreorder.le_trans _ _ _ (sum_mono (f:=fun j=>if j=o then 0 else W i j)
    (g:=fun j=>mass r (RankFreeCapNorm.hubDelete A o i j) (N+1)) (fun j=>?_)) bnd
  change (if j=o then 0 else W i j)≤mass r (RankFreeCapNorm.hubDelete A o i j) (N+1)
  by_cases q:j=o
  · rw [if_pos q];exact mass_nonneg (by grind) _ _
  · rw [if_neg q]
    unfold RankFreeCapNorm.hubDelete
    rw [if_pos ⟨ni,q⟩]
    have t := finite_eval_mass rp rr (adj i j) (afin i j)
    rwa [magnitude,if_pos (Wn i j)] at t

/-- This removes the independent positive-eigenvector hypothesis from
the paid compiler whenever its actual weighted reference is
contractive off the hub and its normalized evaluation row is known. -/
theorem primitive_eigen_from_contraction (D : Data (lab C)) (good : Good C)
    {A : SFTDimension.Mat n n} (I : SFTDimension.Iso A D.graph)
    (prim : Primitive A) (rp : 0<ρ)
    (w : Fin d→K) (o : Fin d) (wn : w o=1)
    {r b : K} (rr : ρ≤r) (bl : b<1)
    (Z : Fin d→Fin d→K)
    (ev : MatrixEval ρ (MarkedBorder.logicalPresentation (K:=K) C) Z)
    (null : PerronDivision.rowMul w Z=fun _=>0)
    (bound : NormBound r b (RankFreeCapNorm.hubDelete (fun i j=>MarkedBorder.fullAdj (K:=K) C j i) o)) :
    ∃ z : Fin n→K, (∀i,0<z i) ∧ (∀x,ρ*rowDot z (A x)=rowDot z x) :=
  primitive_eigen_of_weighted D good I prim rp w o wn
    (weighted_null_nonnegative D good w o wn (by grind) rr bl Z ev null bound) Z ev null

#print axioms primitive_eigen_from_contraction


/-- The nonzero cofactor and determinant root already required by
the compiler are enough to produce the positive eigenvector on the
original matrix. No new spectral input is used here. -/
theorem primitive_eigen_from_cofactor (D : Data (lab C)) (good : Good C)
    {A : SFTDimension.Mat n n} (I0 : SFTDimension.Iso A D.graph)
    (prim : Primitive A) (rp : 0<ρ) (o : Fin d)
    {r b B a : K} (rr : ρ≤r) (bl : b<1) (B1 : 1≤B) (ap : 0<a)
    (norm : NormBound r B (MarkedBorder.logicalPresentation (K:=K) C))
    (Z H : Fin d→Fin d→K)
    (ev : MatrixEval ρ (MarkedBorder.logicalPresentation (K:=K) C) Z)
    (ae : MatrixEval ρ (SeriesAdjugate.adjugate (MarkedBorder.logicalPresentation (K:=K) C)) H)
    (cof : a≤magnitude (H o o))
    (root : Eval ρ (det (MarkedBorder.logicalPresentation (K:=K) C)) 0)
    (bound : NormBound r b (RankFreeCapNorm.hubDelete (fun i j=>MarkedBorder.fullAdj (K:=K) C j i) o)) :
    ∃ z : Fin n→K, (∀i,0<z i) ∧ (∀x,ρ*rowDot z (A x)=rowDot z x) := by
  have pf : Polynomial (MarkedBorder.logicalPresentation (K:=K) C) := by
    rw [←read_weighted D good]
    exact readK_poly _
  have deep : DeepMatrix 1 (MarkedBorder.logicalPresentation (K:=K) C) := by
    rw [←read_weighted D good]
    exact readK_deep (weighted D).normalized
  obtain ⟨_,v,vd,_⟩:=PerronMinorStable.minor_data_of_cofactor o (show 0≤ρ by grind)
    rr norm B1 pf deep root ev ae ap cof
  exact primitive_eigen_from_contraction D good I0 prim rp v o vd.normal rr bl Z ev vd.null bound

#print axioms primitive_eigen_from_cofactor

end
end SFTDimension.PerronTraceContraction
