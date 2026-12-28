import SFTDimension.RestrictedPowerGap
import SFTDimension.RationalPowerGap
import SFTDimension.UnitDeletionContraction

/-! The integer row-gap gives simultaneous strict based-path growth
and a finite named-return mass at a strictly larger rational radius.
The actual chart deletion (with its zero hub row and column) is used. -/
namespace SFTDimension.RestrictedPowerGap
open Lean.Grind Semiring Std Bipartite
open IntegralRounding (sum sum_pick power_nonneg)
open AnalyticMatrix
attribute [local instance] Semiring.natCast Ring.intCast

variable {d : Nat}

theorem list_cast_sum (l : List α) (f : α→Nat) :
    (fsum l f:Rat)=((l.map (fun x=>(f x:Rat))).sum) := by
  induction l with
  | nil=>simp [fsum]
  | cons i l ih =>
    simp only [fsum,List.map_cons,List.sum_cons,Rat.natCast_add] at *
    rw [ih]

private theorem list_append_sum (l k : List Rat) : (l++k).sum=l.sum+k.sum := by
  induction l with
  | nil=>simp;grind
  | cons a l ih=>simp only [List.cons_append,List.sum_cons,ih];grind

theorem list_sum_fin_cast {f : Fin d→Rat} :
    ((List.finRange d).map f).sum = sum d f := by
  induction d with
  | zero=>rfl
  | succ d ih =>
    rw [List.finRange_succ_last,List.map_append,list_append_sum,List.map_map, sum]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    rw [ih]
    rfl

theorem nsum_cast (f : Fin d→Nat) :
    (nsum f:Rat)=sum d (fun i=>(f i:Rat)) := by
  unfold nsum
  rw [list_cast_sum,list_sum_fin_cast]

theorem rowSum_id (i : Fin d) : rowSum (Mat.id d) i=1 := by
  have e (j : Fin d) : mult (Mat.id d) i j=if j=i then 1 else 0 := by
    unfold mult Mat.id unitVec
    by_cases h : j=i
    · simp [h]
    · have h' : i≠j := fun e=>h e.symm
      simp [h,h']
  apply Rat.natCast_inj.mp
  rw [show (rowSum (Mat.id d) i:Rat)=sum d (fun j=>(mult (Mat.id d) i j:Rat)) from nsum_cast _]
  have e' : (fun j:Fin d=>(mult (Mat.id d) i j:Rat))=(fun j=>if j=i then 1 else 0) := by
    funext j
    rw [e]
    split <;> simp
  rw [e',sum_pick]
  rfl

theorem lower_powers (A : Mat d d) (N m : Nat)
    (lo : ∀ i,m≤rowSum (A.pow N) i) :
    ∀ k i,m^k≤rowSum (A.pow (N*k)) i := by
  intro k
  induction k with
  | zero=>intro i; simp [Mat.pow,rowSum_id]
  | succ k ih=>
    intro i
    rw [Nat.mul_succ,Nat.add_comm (N*k) N,power_row]
    have h := nsum_mono (fun j=>m^k*mult (A.pow N) i j)
        (fun j=>mult (A.pow N) i j*rowSum (A.pow (N*k)) j) (fun j=>by
          dsimp only
          rw [Nat.mul_comm (m^k)]
          exact Nat.mul_le_mul_left _ (ih _))
    rw [nsum_mul] at h
    exact Nat.le_trans (Nat.mul_le_mul_left (m^k) (lo i)) h

theorem based_lower (A : Mat d d) (N m p : Nat)
    (lo : ∀i,m≤rowSum (A.pow N) i) (positive : ∀ i j,0<mult (A.pow p) i j)
    (o : Fin d) (k : Nat) :
    m^k≤mult (A.pow (N*k+p)) o o := by
  rw [power_entry]
  exact Nat.le_trans (lower_powers A N m lo k o)
    (nsum_mono _ _ (fun j=>Nat.le_mul_of_pos_right _ (positive j o)))

private theorem natRatio_pos {U V : Nat} (up : 0<U) (vp : 0<V) :
    0<(U:Rat)/(V:Rat) := by
  have u' : (0:Rat)<(U:Rat):=Rat.natCast_lt_natCast.mpr up
  have v' : (0:Rat)<(V:Rat):=Rat.natCast_lt_natCast.mpr vp
  rw [Field.div_eq_mul_inv]
  exact Rat.mul_pos u' (Rat.inv_pos.mpr v')

theorem based_rich (A : Mat d d) (o : Fin d) (prim : Primitive A)
    {N U V m : Nat} (vp : 0<V) (rate : V<U) 
    (bound : ((U:Rat)/(V:Rat))^N<(m:Rat))
    (lo : ∀i,m≤rowSum (A.pow N) i) :
    ∃n,U^n<mult (A.pow n) o o*V^n := by
  let q:Rat := (U:Rat)/(V:Rat)
  have qp : 0<q := natRatio_pos (by omega) vp
  have qN : 0<q^N := Rat.pow_pos qp
  have mp : (0:Rat)<(m:Rat) := by change q^N<(m:Rat) at bound; grind
  have mne := Rat.ne_of_gt mp
  let r:Rat:=q^N/(m:Rat)
  have rp : 0<r := by unfold r;rw [Field.div_eq_mul_inv];exact Rat.mul_pos qN (Rat.inv_pos.mpr mp)
  have rl : r<1 := (Rat.div_lt_iff mp).mpr (by rw [one_mul];exact bound)
  obtain ⟨p,pp,positive⟩:=BridgeGrowth.powers_positive prim
  let ε:Rat := 1/(2*q^p)
  have qpp : 0<q^p := Rat.pow_pos qp
  have dp : 0<2*q^p := by grind
  have ep : 0<ε := by
    unfold ε
    rw [Field.div_eq_mul_inv,one_mul]
    exact Rat.inv_pos.mpr dp
  obtain ⟨k,_,small⟩:=geometric_small rp rl ep 1
  let n:=N*k+p
  have rm : r*(m:Rat)=q^N := Rat.div_mul_cancel mne
  have lt1 : r^k*q^p<1 := by
    have t:=Rat.mul_le_mul_of_nonneg_right small (Rat.le_of_lt dp)
    have eps : ε*(2*q^p)=1 := Rat.div_mul_cancel (Rat.ne_of_gt dp)
    rw [eps] at t
    grind
  have qmp : q^n<(m:Rat)^k := by
    unfold n
    rw [pow_add,RationalPowerGap.pow_len_mul,←rm,RationalPowerGap.pow_mul]
    have t:=Rat.mul_lt_mul_of_pos_right lt1 (Rat.pow_pos mp (n:=k))
    rw [one_mul] at t
    grind
  have based:=based_lower A N m p lo (positive p (by omega)) o k
  have bc : (m:Rat)^k≤(mult (A.pow n) o o:Rat) := by
    rw [←Rat.natCast_pow]
    exact Rat.natCast_le_natCast.mpr based
  have lc : q^n<(mult (A.pow n) o o:Rat) := by grind
  have v' : (0:Rat)<(V:Rat) := Rat.natCast_lt_natCast.mpr vp
  have le:=Rat.mul_lt_mul_of_pos_right lc (Rat.pow_pos v' (n:=n))
  have eq : q^n*(V:Rat)^n=(U:Rat)^n := by
    rw [←RationalPowerGap.pow_mul,show q*(V:Rat)=(U:Rat) from Rat.div_mul_cancel (Rat.ne_of_gt v')]
  rw [eq,←Rat.natCast_pow,←Rat.natCast_pow,←Rat.natCast_mul] at le
  exact ⟨n,Rat.natCast_lt_natCast.mp le⟩

#print axioms based_rich
end SFTDimension.RestrictedPowerGap

namespace SFTDimension.ReturnRenewal.UnitChart
open Lean.Grind Semiring Std Bipartite RestrictedPowerGap
open Rectangle ReturnPathMass AnalyticMatrix
open IntegralRounding (sum sum_pick)
attribute [local instance] Semiring.natCast Ring.intCast

variable {G : Graph} {d : Nat} (C : UnitChart G d)

theorem deletionRow_cast (s : Rat) (i j : Fin d) :
    C.deletionRow s i j=(mult (RestrictedPowerGap.remove C.matrix C.hub) i j:Rat)*s := by
  unfold deletionRow
  rw [HubReturnObstruction.deletion_mult,C.matrix_mult]
  split <;> simp

/-- Literal coefficient/weight relation, including the zero row and column
at the hub. This is the exact masked adjacency matrix used in the gap. -/
theorem iterRow_eq (s : Rat) (n : Nat) (i : Fin d) :
    C.iterRow s n i=s^n*(rowSum ((RestrictedPowerGap.remove C.matrix C.hub).pow n) i:Rat) := by
  induction n generalizing i with
  | zero=>simp [iterRow,Mat.pow,rowSum_id]
  | succ n ih =>
    change C.applyRow s (C.iterRow s n) i=_
    rw [show n+1=1+n by omega,power_row,pow_one_eq,nsum_cast]
    simp only [Rat.natCast_mul,pow_add,pow_one]
    rw [←sum_scalar_mul]
    unfold applyRow
    congr 1
    funext j
    rw [C.deletionRow_cast,ih]
    grind

theorem spectral_inputs (prim : Primitive C.matrix) (branch : BridgeGrowth.Branching C.matrix) :
    ∃ (U V : Nat) (s M : Rat),0<V ∧ V<U ∧
      (∃ n,U^n<mult (C.matrix.pow n) C.hub C.hub*V^n) ∧
      0<s ∧ s≤1 ∧ (V:Rat)/(U:Rat)<s ∧ 0≤M ∧
      FullFirstMassBound C.table C.hub s M := by
  obtain ⟨N,L,m,Np,Lp,lt,hi,lo⟩:=row_gap C.matrix C.hub prim branch
  obtain ⟨U,V,W,Vp,VW,WU,q0,q1⟩:=RationalPowerGap.rates Np Lp lt
  have Vpc : (0:Rat)<(V:Rat) := Rat.natCast_lt_natCast.mpr Vp
  have Wpc : (0:Rat)<(W:Rat) := Rat.natCast_lt_natCast.mpr (show 0<W by omega)
  have Upc : (0:Rat)<(U:Rat) := Rat.natCast_lt_natCast.mpr (show 0<U by omega)
  let s:Rat := (V:Rat)/(W:Rat)
  let r:Rat := (V:Rat)/(U:Rat)
  let q:Rat := (W:Rat)/(V:Rat)
  have sp : 0<s := by unfold s; rw [Field.div_eq_mul_inv];exact Rat.mul_pos Vpc (Rat.inv_pos.mpr Wpc)
  have rp : 0<r := by unfold r; rw [Field.div_eq_mul_inv];exact Rat.mul_pos Vpc (Rat.inv_pos.mpr Upc)
  have sr : s≤1 := Rat.le_of_lt ((Rat.div_lt_iff Wpc).mpr (by rw [one_mul];exact Rat.natCast_lt_natCast.mpr VW))
  have less : r<s := by
    have h:=Rat.mul_lt_mul_of_pos_right (Rat.natCast_lt_natCast.mpr WU) rp
    rw [Rat.mul_comm (U:Rat),show r*(U:Rat)=(V:Rat) from Rat.div_mul_cancel (Rat.ne_of_gt Upc)] at h
    exact (Rat.lt_div_iff Wpc).mpr (by simpa only [Rat.mul_comm] using h)
  have inv : s*q=1 := by
    unfold s q
    rw [Field.div_eq_mul_inv,Field.div_eq_mul_inv]
    have a:=Rat.mul_inv_cancel _ (Rat.ne_of_gt Vpc)
    have b:=Rat.mul_inv_cancel _ (Rat.ne_of_gt Wpc)
    grind
  have invN : s^N*q^N=1 := by rw [←RationalPowerGap.pow_mul,inv,one_pow]
  have contract : s^N*(L:Rat)<1 := by
    have t:=Rat.mul_lt_mul_of_pos_left q0 (Rat.pow_pos sp (n:=N))
    change s^N*(L:Rat)<s^N*q^N at t
    rwa [invN] at t
  let δ:Rat:=1-s^N*(L:Rat)
  have δp : 0<δ := by unfold δ;grind
  have row (i : Fin d) : C.iterRow s N i≤1-δ := by
    rw [C.iterRow_eq]
    have h:=Rat.natCast_le_natCast.mpr (hi i)
    have t:=Rat.mul_le_mul_of_nonneg_left h (Rat.pow_nonneg (Rat.le_of_lt sp) (n:=N))
    unfold δ
    grind
  obtain ⟨M,mp,Mbound⟩:=C.firstMass_of_contraction s N δ (Rat.le_of_lt sp) δp row
  exact ⟨U,V,s,M,Vp,by omega,based_rich C.matrix C.hub prim Vp (by omega) q1 lo,sp,sr,less,mp,Mbound⟩

#print axioms iterRow_eq
#print axioms spectral_inputs
end SFTDimension.ReturnRenewal.UnitChart
