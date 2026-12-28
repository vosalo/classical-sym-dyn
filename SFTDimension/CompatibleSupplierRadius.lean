import SFTDimension.PreparedSpectralSupply
import SFTDimension.PerronTraceContraction
import SFTDimension.ArchFloor

/-! A supplier rate can be chosen arbitrarily close above the reciprocal
Perron root, in the same Archimedean ordered scalar field as a supplied
Perron factorization. The earlier finite row-gap argument supplies a
larger first-return mass radius, not an arbitrary spectral cutoff. -/
namespace SFTDimension.CompatibleSupplierRadius
open Lean.Grind Semiring Std Bipartite RestrictedPowerGap AnalyticMatrix
open IntegralRounding (sum sum_pick sum_zero sum_add power_nonneg)
open PerronTraceEval ReturnRenewal ReturnPathMass SeriesInverse
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 800000
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]

theorem pow_mul (x y : K) (n : Nat) : (x*y)^n=x^n*y^n := by
  induction n with
  | zero=>simp only [pow_zero,mul_one]
  | succ n ih=> rw [pow_succ,pow_succ,pow_succ,ih]; grind

private theorem list_append_nat (a b : List Nat) : (a++b).sum=a.sum+b.sum := by
  induction a with
  | nil=>simp
  | cons i l ih=>simp only [List.cons_append,List.sum_cons,ih];omega

theorem nsum_cast (f : Fin d→Nat) : (RestrictedPowerGap.nsum f:K)=sum d (fun i=>(f i:K)) := by
  induction d with
  | zero=>change ((0:Nat):K)=0; rw [Semiring.natCast_zero]
  | succ d ih=>
    unfold RestrictedPowerGap.nsum RestrictedPowerGap.fsum
    rw [List.finRange_succ_last,List.map_append,List.map_map,list_append_nat]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,Semiring.natCast_add,sum]
    change ((RestrictedPowerGap.nsum (fun i:Fin d=> f i.castSucc):Nat):K)+(f (Fin.last d):K)=_
    rw [ih]

theorem posNat {v : Nat} (h : 0<v) : (0:K)<(v:K) := OrderedRing.pos_natCast_of_pos _ h

theorem div_pos {a b : K} (ap : 0<a) (bp : 0<b) : 0<a/b := by
  rw [Field.div_eq_mul_inv]
  exact OrderedRing.mul_pos ap (Field.IsOrdered.inv_pos_iff.mpr bp)

theorem rational_between (arch : Arch K) (F : IntegralRounding.Floor K)
    {x y : K} (xp : 0<x) (xy : x<y) (y1 : y≤1) :
    ∃ U V : Nat,0<V ∧ V<U ∧ x<(V:K)/(U:K) ∧ (V:K)/(U:K)<y := by
  obtain ⟨U,hU⟩:=arch.unbounded (y-x) (by grind) 2
  have Up : 0<U := by
    by_cases q:U=0
    · simp [q] at hU; grind
    · omega
  have UpK : (0:K)<U := posNat Up
  let z := F.floor ((U:K)*x)
  have zl : (z:K)≤(U:K)*x := (F.le _ _).mp (Int.le_refl _)
  have zh : (U:K)*x<((z+1:Int):K) := (F.lt _ _).mp (by omega)
  have zp : 0≤z := (F.le _ _).mpr (by have q:=OrderedRing.mul_pos UpK xp; grind)
  let V := (z+1).toNat
  have Vp : 0<V := by unfold V; omega
  have Vz : (V:Int)=z+1 := by unfold V; omega
  have cast : (V:K)=(z:K)+1 := by rw [←Ring.intCast_natCast,Vz,Ring.intCast_add,Ring.intCast_one]
  have g : (U:K)*x<(V:K) := by rw [cast]; rw [Ring.intCast_add,Ring.intCast_one] at zh; exact zh
  have k : (V:K)<(U:K)*y := by rw [cast]; grind
  have eq : ((V:K)/(U:K))*(U:K)=(V:K) := Field.div_mul_cancel (by grind)
  have le : (V:K)/(U:K)<y := by
    apply Classical.byContradiction
    intro no
    have t:=OrderedRing.mul_le_mul_of_nonneg_right (show y≤(V:K)/(U:K) by grind) (show (0:K)≤U by grind)
    rw [eq] at t; grind
  have lt : x<(V:K)/(U:K) := by
    apply Classical.byContradiction
    intro no
    have t:=OrderedRing.mul_le_mul_of_nonneg_right (show (V:K)/(U:K)≤x by grind) (show (0:K)≤U by grind)
    rw [eq] at t; grind
  have rate : V<U := by
    by_cases no:V<U
    · exact no
    · have h:=OrderedRing.natCast_le_natCast_of_le (R:=K) U V (by omega)
      have t:=OrderedRing.mul_le_mul_of_nonneg_left y1 (show (0:K)≤U by grind)
      grind
  exact ⟨U,V,Vp,rate,lt,le⟩

variable {d : Nat} {A : Mat d d} {ρ : K}

theorem int_mult_cast (A : Mat d d) (i j : Fin d) : (A (unitVec i) j:K)=(mult A i j:K) := by
  rw [←mult_cast,Ring.intCast_natCast]

theorem eigen_count (w : Fin d→K) (eig : ∀ x,ρ*rowDot w (A x)=rowDot w x) (n : Nat) (i : Fin d) :
    ρ^n*sum d (fun j=> (mult (A.pow n) i j:K)*w j)=w i := by
  have q:=dot_pow eig n (unitVec i)
  rw [dot_unit] at q
  unfold rowDot at q
  have eq : (fun j=>w j*(A.pow n (unitVec i) j:K))=(fun j=> (mult (A.pow n) i j:K)*w j) := by
    funext j; rw [int_mult_cast (A.pow n)]; grind
  rw [eq] at q
  exact q

theorem finite_min (w : Fin d→K) (o : Fin d) : ∃ i,∀ j,w i≤w j := by
  induction d with
  | zero=>exact Fin.elim0 o
  | succ d ih=>
    by_cases hd:d=0
    · subst d; exact ⟨o,fun j=>by have : j=o:=Fin.ext (by have:=j.isLt;have:=o.isLt;omega);rw [this];exact IsPreorder.le_refl _⟩
    · obtain ⟨i,hi⟩:=ih (fun j=>w j.castSucc) ⟨0,by omega⟩
      by_cases q:w i.castSucc≤w (Fin.last d)
      · refine ⟨i.castSucc,fun j=>?_⟩
        cases j using Fin.lastCases with
        | last=>exact q
        | cast j=>exact hi j
      · refine ⟨Fin.last d,fun j=>?_⟩
        cases j using Fin.lastCases with
        | last=>exact IsPreorder.le_refl _
        | cast j=>exact IsPreorder.le_trans _ _ _ (by grind) (hi j)

theorem finite_max (w : Fin d→K) (o : Fin d) : ∃ i,∀ j,w j≤w i := by
  obtain ⟨i,hi⟩:=finite_min (fun j=>-w j) o
  exact ⟨i,fun j=>by have t:=hi j;grind⟩

/-- The lower row-growth bound cannot exceed the Perron growth. -/
theorem row_lower (w : Fin d→K) (wp : ∀i,0<w i)
    (rp : 0<ρ) (eig : ∀ x,ρ*rowDot w (A x)=rowDot w x)
    (o : Fin d) (N m : Nat) (lo : ∀i,m≤rowSum (A.pow N) i) :
    ρ^N*(m:K)≤1 := by
  obtain ⟨i,hi⟩:=finite_min w o
  have e:=eigen_count w eig N i
  have atLeast := sum_mono (f:=fun j=>(mult (A.pow N) i j:K)*w i)
    (g:=fun j=>(mult (A.pow N) i j:K)*w j)
    (fun j=>OrderedRing.mul_le_mul_of_nonneg_left (hi j) OrderedRing.natCast_nonneg)
  rw [sum_mul_scalar,←nsum_cast] at atLeast
  have a:=OrderedRing.mul_le_mul_of_nonneg_right (OrderedRing.natCast_le_natCast_of_le (R:=K) m
    (rowSum (A.pow N) i) (lo i)) (show 0≤w i by grind)
  have b:=OrderedRing.mul_le_mul_of_nonneg_left (IsPreorder.le_trans _ _ _ a atLeast) (power_nonneg (show 0≤ρ by grind) N)
  rw [e] at b
  apply Classical.byContradiction
  intro no
  have c:=OrderedRing.mul_lt_mul_of_pos_right (show 1<ρ^N*(m:K) by grind) (wp i)
  grind

/-- Any rational radius strictly above rho is eventually rich at the
specified retained vertex. No asymptotic spectral formula is used. -/
theorem rich_of_eigen (arch : Arch K) (w : Fin d→K) (wp : ∀i,0<w i)
    (rp : 0<ρ) (eig : ∀ x,ρ*rowDot w (A x)=rowDot w x)
    (o : Fin d) (prim : Primitive A) {U V : Nat} (vp : 0<V) (rate : V<U)
    (less : ρ<(V:K)/(U:K)) :
    ∃n,U^n<mult (A.pow n) o o*V^n := by
  obtain ⟨j,hj⟩:=finite_max w o
  obtain ⟨p,pp,positive⟩:=BridgeGrowth.powers_positive prim
  let r:K := (V:K)/(U:K)
  have rpos : 0<r := div_pos (posNat vp) (posNat (by omega))
  let q:K := ρ/r
  have qp : 0<q := div_pos rp rpos
  have qr : ρ=q*r := (Field.div_mul_cancel (by grind)).symm
  have q1 : q<1 := by
    apply Classical.byContradiction
    intro no
    have h := OrderedRing.mul_le_mul_of_nonneg_right (show 1≤q by grind) (show 0≤r by grind)
    grind
  have ep : 0< w o*r^p/(2*w j) := div_pos (OrderedRing.mul_pos (wp o) (OrderedScale.geometric_positive rpos p)) (OrderedRing.mul_pos (by grind) (wp j))
  obtain ⟨k,_,tiny⟩ := OrderedScale.geometric_small arch qp q1 ep 0
  let n:=k+p
  have top := sum_mono (f:=fun i=>(mult (A.pow k) o i:K)*w i) (g:=fun i=>(mult (A.pow k) o i:K)*w j)
    (fun i=>OrderedRing.mul_le_mul_of_nonneg_left (hj i) OrderedRing.natCast_nonneg)
  rw [sum_mul_scalar,←nsum_cast] at top
  have t:=OrderedRing.mul_le_mul_of_nonneg_left top (power_nonneg (show 0≤ρ by grind) k)
  rw [eigen_count w eig k o] at t
  have lc : rowSum (A.pow k) o≤mult (A.pow n) o o := by
    unfold n; rw [power_entry]
    exact nsum_mono _ _ (fun j=>Nat.le_mul_of_pos_right _ (positive p (Nat.le_refl _) j o))
  have le := OrderedRing.mul_le_mul_of_nonneg_right (OrderedRing.natCast_le_natCast_of_le (R:=K) _ _ lc) (show 0≤w j by grind)
  have wbound:= IsPreorder.le_trans _ _ _ t (OrderedRing.mul_le_mul_of_nonneg_left le (power_nonneg (show 0≤ρ by grind) k))
  rw [qr,pow_mul] at wbound
  have e := OrderedRing.mul_le_mul_of_nonneg_right tiny (show 0≤2*w j by have := wp j;grind)
  rw [Field.div_mul_cancel (by have:=wp j;grind)] at e
  have clt : q^k*w j<w o*r^p := by
    have p0 := OrderedRing.mul_pos (wp o) (OrderedScale.geometric_positive rpos p)
    grind
  have clt' := OrderedRing.mul_lt_mul_of_pos_right clt (OrderedScale.geometric_positive rpos k)
  have nonneg : 0≤q^k := power_nonneg (by grind) k
  have ncast : 0≤(mult (A.pow n) o o:K) := OrderedRing.natCast_nonneg
  have wn : 0<r^n*(mult (A.pow n) o o:K) := by
    apply OrderedRing.mul_pos (OrderedScale.geometric_positive rpos n)
    by_cases z:mult (A.pow n) o o=0
    · simp [z] at wbound; have := wp o; grind
    · exact posNat (by omega : 0<mult (A.pow n) o o)
  have out : 1<r^n*(mult (A.pow n) o o:K) := by
    apply Classical.byContradiction
    intro no
    have a:=OrderedRing.mul_le_mul_of_nonneg_right (show r^n*(mult (A.pow n) o o:K)≤1 by grind) (show 0≤q^k*w j by exact OrderedRing.mul_nonneg nonneg (by grind))
    have b:=OrderedRing.mul_le_mul_of_nonneg_right wbound (power_nonneg (show 0≤r by grind) p)
    have eq : r^n=r^k*r^p := by unfold n; rw [pow_add]
    rw [eq] at a
    grind
  have upK : (0:K)<(U:K) := posNat (by omega)
  have rU : r*(U:K)=(V:K) := Field.div_mul_cancel (by grind)
  have rUn : r^n*(U:K)^n=(V:K)^n := by rw [←pow_mul,rU]
  have l:=OrderedRing.mul_lt_mul_of_pos_right out (OrderedScale.geometric_positive upK n)
  have eq : r^n*(mult (A.pow n) o o:K)*(U:K)^n=(mult (A.pow n) o o:K)*(V:K)^n := by
    rw [←rUn]; grind
  rw [eq,one_mul,←Semiring.natCast_pow,←Semiring.natCast_pow,←Semiring.natCast_mul] at l
  by_cases no:U^n<mult (A.pow n) o o*V^n
  · exact ⟨n,no⟩
  · have t := OrderedRing.natCast_le_natCast_of_le (R:=K) _ _ (show mult (A.pow n) o o*V^n≤U^n by omega)
    grind

#print axioms rational_between
#print axioms row_lower
#print axioms rich_of_eigen
end SFTDimension.CompatibleSupplierRadius

namespace SFTDimension.CompatibleSupplierRadius
open Lean.Grind Semiring Std Bipartite RestrictedPowerGap AnalyticMatrix
open IntegralRounding (sum sum_pick sum_zero sum_add power_nonneg)
open PerronTraceEval ReturnRenewal ReturnPathMass SeriesInverse
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]

/-- The rational rate lemma is used only through cleared integer
inequalities, so the first-return mass proof works over K. -/
theorem integer_rates {N L m : Nat} (Np : 0<N) (Lp : 0<L) (gap : L<m) :
    ∃ U V W : Nat,0<V ∧ V<W ∧ W<U ∧ L*V^N<W^N ∧ U^N<m*V^N := by
  obtain ⟨U,V,W,vp,vw,wu,lo,hi⟩:=RationalPowerGap.rates Np Lp gap
  have v: (0:Rat)<(V:Rat):=Rat.natCast_lt_natCast.mpr vp
  have vN:=Rat.pow_pos v (n:=N)
  have wV : ((W:Rat)/(V:Rat))^N*(V:Rat)^N=(W:Rat)^N := by
    rw [←RationalPowerGap.pow_mul,Rat.div_mul_cancel (Rat.ne_of_gt v)]
  have uV : ((U:Rat)/(V:Rat))^N*(V:Rat)^N=(U:Rat)^N := by
    rw [←RationalPowerGap.pow_mul,Rat.div_mul_cancel (Rat.ne_of_gt v)]
  have l:=Rat.mul_lt_mul_of_pos_right lo vN
  rw [wV,←Rat.natCast_pow,←Rat.natCast_pow,←Rat.natCast_mul] at l
  have h:=Rat.mul_lt_mul_of_pos_right hi vN
  rw [uV,←Rat.natCast_pow,←Rat.natCast_pow,←Rat.natCast_mul] at h
  exact ⟨U,V,W,vp,vw,wu,Rat.natCast_lt_natCast.mp l,Rat.natCast_lt_natCast.mp h⟩

variable {G : Graph} {d : Nat} (C : ReturnRenewal.UnitChart G d)

theorem deletionRow_cast (s : K) (i j : Fin d) :
    C.deletionRow s i j=(mult (RestrictedPowerGap.remove C.matrix C.hub) i j:K)*s := by
  unfold ReturnRenewal.UnitChart.deletionRow
  rw [HubReturnObstruction.deletion_mult,C.matrix_mult]
  split <;> simp only [Semiring.natCast_zero,zero_mul]

theorem iterRow_eq (s : K) (n : Nat) (i : Fin d) :
    C.iterRow s n i=s^n*(rowSum ((RestrictedPowerGap.remove C.matrix C.hub).pow n) i:K) := by
  induction n generalizing i with
  | zero=>simp only [ReturnRenewal.UnitChart.iterRow,Mat.pow,rowSum_id,Semiring.natCast_one,pow_zero,one_mul]
  | succ n ih =>
    change C.applyRow s (C.iterRow s n) i=_
    rw [show n+1=1+n by omega,power_row,pow_one_eq,CompatibleSupplierRadius.nsum_cast]
    simp only [Semiring.natCast_mul,pow_add,pow_one]
    rw [←sum_scalar_mul]
    unfold ReturnRenewal.UnitChart.applyRow
    congr 1
    funext j
    rw [deletionRow_cast C,ih]
    grind

/-- A first-return mass radius strictly above rho is available in K.
This only assumes the positive eigenrow supplied by Perron theory;
the row-gap lemma prevents compatibility from depending on a guess. -/
theorem mass_above_eigen (w : Fin d→K) (wp : ∀i,0<w i) {ρ : K}
    (rp : 0<ρ) (eig : ∀ x,ρ*rowDot w (C.matrix x)=rowDot w x)
    (prim : Primitive C.matrix) (branch : BridgeGrowth.Branching C.matrix) :
    ∃ s M : K, ρ<s ∧ s<1 ∧ 0≤M ∧ FullFirstMassBound C.table C.hub s M := by
  obtain ⟨N,L,m,Np,Lp,lt,hi,lo⟩:=row_gap C.matrix C.hub prim branch
  obtain ⟨U,V,W,vp,vw,wu,loR,hiR⟩:=integer_rates Np Lp lt
  let r : K := (V:K)/(U:K)
  let s : K := (V:K)/(W:K)
  have v : (0:K)<(V:K) := posNat vp
  have u : (0:K)<(U:K) := posNat (by omega)
  have w0 : (0:K)<(W:K) := posNat (by omega)
  have rpos : 0<r := div_pos v u
  have spos : 0<s := div_pos v w0
  have rU : r*(U:K)=(V:K) := Field.div_mul_cancel (by grind)
  have sW : s*(W:K)=(V:K) := Field.div_mul_cancel (by grind)
  have rlt : r<s := by
    have h := OrderedRing.mul_lt_mul_of_pos_left (OrderedRing.natCast_lt_natCast_of_lt (R:=K) W U wu) rpos
    rw [rU] at h
    apply Classical.byContradiction
    intro no
    have z:=OrderedRing.mul_le_mul_of_nonneg_right (show s≤r by grind) (show (0:K)≤W by grind)
    rw [sW] at z
    grind
  have s1 : s<1 := by
    apply Classical.byContradiction
    intro no
    have q:=OrderedRing.mul_le_mul_of_nonneg_right (show 1≤s by grind) (show (0:K)≤W by grind)
    rw [one_mul,sW] at q
    have t:=OrderedRing.natCast_lt_natCast_of_lt (R:=K) V W vw
    grind
  have hrho : ρ<r := by
    apply Classical.byContradiction
    intro no
    have q:=OrderedRing.mul_le_mul_of_nonneg_right (show r≤ρ by grind) (show (0:K)≤U by grind)
    rw [rU] at q
    have c := StableFactorInverse.pow_monotone_nonneg (by exact Preorder.le_of_lt v) q N
    rw [pow_mul] at c
    have row := row_lower w wp rp eig C.hub N m lo
    have e:=OrderedRing.natCast_lt_natCast_of_lt (R:=K) _ _ hiR
    rw [Semiring.natCast_mul,Semiring.natCast_pow,Semiring.natCast_pow] at e
    have ee:=OrderedRing.mul_lt_mul_of_pos_left e (OrderedScale.geometric_positive rp N)
    have tt:=OrderedRing.mul_le_mul_of_nonneg_right row (power_nonneg (show (0:K)≤V by grind) N)
    grind
  have small : s^N*(L:K)<1 := by
    have t:=OrderedRing.natCast_lt_natCast_of_lt (R:=K) _ _ loR
    rw [Semiring.natCast_mul,Semiring.natCast_pow,Semiring.natCast_pow] at t
    have eq : s^N*(W:K)^N=(V:K)^N := by rw [←pow_mul,sW]
    have p:=OrderedRing.mul_lt_mul_of_pos_left t (OrderedScale.geometric_positive spos N)
    rw [eq] at p
    have other := OrderedScale.geometric_positive v N
    apply Classical.byContradiction
    intro no
    have z:=OrderedRing.mul_le_mul_of_nonneg_right (show 1≤s^N*(L:K) by grind) (power_nonneg (show (0:K)≤V by grind) N)
    grind
  let δ := 1-s^N*(L:K)
  have dp : 0<δ := by unfold δ; grind
  have contract (i : Fin d) : C.iterRow s N i≤1-δ := by
    rw [iterRow_eq C]
    have q := OrderedRing.mul_le_mul_of_nonneg_left (OrderedRing.natCast_le_natCast_of_le (R:=K) _ _ (hi i)) (power_nonneg (show 0≤s by grind) N)
    unfold δ
    grind
  obtain ⟨M,mp,mb⟩:=C.firstMass_of_contraction s N δ (by grind) dp contract
  exact ⟨s,M,by grind,s1,mp,mb⟩

/-- Radius restriction does not change the normalized stable factor
polynomial; it only weakens its factor-by-factor bounds. -/
theorem factor_shrink {a b : K} (_ap : 0≤a) (ab : a≤b) {f : Nat→K}
    (h : StableFactorInverse.StableFactorization b f) : StableFactorInverse.StableFactorization a f := by
  induction h with
  | one=>exact .one
  | linear x z=>
    apply StableFactorInverse.StableFactorization.linear
    have h := OrderedRing.mul_le_mul_of_nonneg_left ab (SeriesInverse.mag_nonneg x)
    grind
  | conjugate x y s nz sp sq z=>
    apply StableFactorInverse.StableFactorization.conjugate x y s nz sp sq
    have h := OrderedRing.mul_le_mul_of_nonneg_left ab sp
    grind
  | prod p q ih₁ ih₂=>exact .prod ih₁ ih₂
  | certified t P bt c inv positive=>exact .certified t P (by grind) c inv positive

/-- Choose one rational supplier radius r strictly between rho and
both the given stable factor cutoff and the larger mass radius.
Then choose the outer preparation radius R0 between r and s. -/
theorem compatible (arch : Arch K) (F : IntegralRounding.Floor K)
    (w : Fin d→K) (wp : ∀i,0<w i) {ρ t : K} {f : Nat→K}
    (ρp : 0<ρ) (ρt : ρ<t) (eig : ∀ x,ρ*rowDot w (C.matrix x)=rowDot w x)
    (prim : Primitive C.matrix) (branch : BridgeGrowth.Branching C.matrix)
    (factor : StableFactorInverse.StableFactorization t f) :
    ∃ (U V : Nat) (s M R0 q : K),0<V ∧ V<U ∧
      (∃ n,U^n<mult (C.matrix.pow n) C.hub C.hub*V^n) ∧
      0<s ∧ s<1 ∧ 0≤M ∧ FullFirstMassBound C.table C.hub s M ∧
      0<R0 ∧ R0<s ∧ 0<q ∧ q<1 ∧ ρ<q*R0 ∧ q*R0=(V:K)/(U:K) ∧
      StableFactorInverse.StableFactorization (q*R0) f := by
  obtain ⟨s,M,ρs,s1,mp,mass⟩:=mass_above_eigen C w wp ρp eig prim branch
  let y := if s≤t then s else t
  have ρy : ρ<y := by unfold y;split <;> grind
  have ys : y≤s := by unfold y;split <;> grind
  have yt : y≤t := by unfold y;split <;> grind
  obtain ⟨U,V,vp,rate,less,rlt⟩ := rational_between arch F ρp ρy (by grind)
  let r:K := (V:K)/(U:K)
  have rp : 0<r := by grind
  have rs : r<s := by grind
  let R0 := (r+s)/2
  have mid : r<R0 ∧ R0<s := by unfold R0;grind
  have Rp : 0<R0 := by grind
  let q := r/R0
  have qp : 0<q := div_pos rp Rp
  have eq : q*R0=r := Field.div_mul_cancel (by grind)
  have q1 : q<1 := by
    apply Classical.byContradiction
    intro no
    have a:=OrderedRing.mul_le_mul_of_nonneg_right (show 1≤q by grind) (show 0≤R0 by grind)
    rw [one_mul,eq] at a;grind
  have ff : StableFactorInverse.StableFactorization (q*R0) f := factor_shrink (by rw [eq];grind) (by rw [eq];grind) factor
  exact ⟨U,V,s,M,R0,q,vp,rate,rich_of_eigen arch w wp ρp eig C.hub prim vp rate less,
    by grind,s1,mp,mass,Rp,mid.2,qp,q1,by rw [eq];exact less,eq,ff⟩

#print axioms mass_above_eigen
#print axioms compatible
end SFTDimension.CompatibleSupplierRadius
