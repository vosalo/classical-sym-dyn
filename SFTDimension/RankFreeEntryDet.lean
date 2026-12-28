import SFTDimension.AsymmetricGridCorrection
import SFTDimension.SeriesElimination

/-! A determinant-deviation bound controlled by the sum of columnwise
*entry caps*, not by ambient-rank-dependent column masses. Schur
complements give an elementary proof over any ordered commutative
ring, avoiding scalar division. -/
namespace SFTDimension.RankFreeEntryDet
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open IntegralRounding (sum sum_zero sum_add sum_pick magnitude power_nonneg)
attribute [local instance] Semiring.natCast Ring.intCast
variable {K : Type} [CommRing K] {d : Nat}

def batch (F : M K (d+1)) (f : Fin (d+1) → Nat → K)
    (L : List (Fin (d+1))) : M K (d+1) :=
  fun i j n=>if i ∈ L then F i j n+mul (f i) (F 0 j) n else F i j n

theorem batch_det (F : M K (d+1)) (f : Fin (d+1) → Nat → K)
    (L : List (Fin (d+1))) (nd : L.Nodup) (nz : 0∉L) : det (batch F f L)=det F := by
  induction L with
  | nil =>
    have e : batch F f []=F := by funext i j n; rfl
    rw [e]
  | cons i L ih =>
    have h := List.nodup_cons.mp nd
    have no : i≠0 := by intro e; subst i; exact nz (by simp)
    have no' : 0∉L := fun e => nz (by simp [e])
    have eq : batch F f (i::L)=addRow (batch F f L) i 0 (f i) := by
      funext a b n
      by_cases e : a=i
      · subst a
        have eq0 : batch F f L 0=F 0 := by funext j n; unfold batch; rw [if_neg no']
        rw [addRow,if_pos rfl,eq0]
        simp [batch,h.1]
      · simp [batch,addRow,e]
    rw [eq,det_addRow _ _ _ _ no,ih h.2 no']

def schur (E : M K (d+1)) : M K d :=
  fun i j n=> E i.succ j.succ n+mul (pivot (E i.succ 0) (plus (E 0 0))) (E 0 j.succ) n

theorem schur_det (E : M K (d+1)) (h : E 0 0 0=0) :
    det (near E)=mul (plus (E 0 0)) (det (near (schur E))) := by
  classical
  let F := near E
  let f : Fin (d+1) → Nat → K := fun i=>pivot (E i 0) (plus (E 0 0))
  let L : List (Fin (d+1)) := (List.finRange (d+1)).filter (· ≠ 0)
  have no : 0∉L := by simp [L]
  have rn : (List.finRange (d+1)).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_iff_getElem]
    simp
    intros
    omega
  have nd : L.Nodup := rn.filter _
  have mem (i : Fin (d+1)) (hi : i≠0) : i∈L := by simp [L,hi]
  let G := batch F f L
  have dt : det G=det F := batch_det F f L nd no
  have top : G 0 0 = plus (E 0 0) := by
    funext n; unfold G batch F near plus; simp [no]
  have col (i : Fin (d+1)) (hi : i≠0) : G i 0=fun _=>0 := by
    unfold G batch F f
    simp only [mem i hi,if_true]
    have he : near E 0 0=plus (E 0 0) := by funext n; simp [near,plus]
    have he' : near E i 0=E i 0 := by funext n; simp [near,hi,AddCommMonoid.zero_add]
    rw [he,he']
    apply pivot_cancel
    simp [plus,unit,h,add_zero]
  have mi : minor G 0=near (schur E) := by
    funext i j n
    rw [minor,skip_zero]
    unfold G batch
    rw [if_pos (mem i.succ i.succ_ne_zero)]
    unfold F f schur near
    have eq : (fun n=> (if (0 : Fin (d+1))=j.succ then unit K n else 0)+E 0 j.succ n)=E 0 j.succ := by
      funext n; rw [if_neg (Ne.symm j.succ_ne_zero),AddCommMonoid.zero_add]
    rw [eq]
    simp only [Fin.succ_inj]
    grind
  rw [←dt]
  change lap (fun i=>G i 0) (fun i=>det (minor G i)) = _
  funext n
  unfold lap
  rw [←sum_pick (0 : Fin (d+1)) (mul (plus (E 0 0)) (det (near (schur E))) n)]
  apply congrArg (sum (d+1))
  funext i
  dsimp only
  by_cases eq : i=0
  · subst i; rw [top,mi,if_pos rfl]; rfl
  · rw [col i eq,zero_left,if_neg eq,signed]
    split <;> grind


variable [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
  {r : K} {n : Nat}
set_option linter.unusedSectionVars false

theorem sum_first (c : Fin (d+1)→K) : sum (d+1) c=c 0+sum d (fun j=>c j.succ) := by
  induction d with
  | zero => rw [sum,sum,sum]; grind
  | succ d ih =>
    rw [sum,ih,sum]
    have z : (fun j : Fin d=>c j.succ.castSucc)=(fun j : Fin d=>c j.castSucc.succ) := by
      funext j; congr 1
    rw [z,show (0 : Fin (d+1)).castSucc=(0 : Fin (d+2)) from rfl]
    grind

theorem sum_nonneg (c : Fin d→K) (h : ∀j,0≤c j) : 0≤sum d c := by
  have t := sum_mono (f:=fun _ : Fin d=>(0:K)) (g:=c) h
  rwa [sum_zero _ (fun _=>rfl)] at t

theorem mass_neg (r : K) (x : Nat→K) (n : Nat) :
    mass r (fun k=>-x k) n=mass r x n := by
  unfold mass
  apply congrArg (total n)
  funext k
  unfold weight
  rw [mag_neg]

theorem mass_plus_le (hr : 0≤r) (x : Nat→K) :
    mass r (plus x) n≤1+mass r x n := by
  have t := mass_add hr (unit K) x n
  have z := SeriesDeterminant.mass_unit r n
  unfold plus
  grind

theorem schur_zero (E : M K (d+1)) (h : ∀i j,E i j 0=0) :
    ∀i j,schur E i j 0=0 := by
  intro i j
  unfold schur
  rw [h i.succ j.succ,at_zero,h 0 j.succ,mul_zero]
  grind

/-- Deviation estimate after clearing the first column and taking
its trailing Schur complement. -/
theorem schur_dev_bound (hr : 0≤r) (E : M K (d+1)) (h : E 0 0 0=0) :
    mass r (deviation E) n ≤ mass r (E 0 0) n+
      (1+mass r (E 0 0) n)*mass r (deviation (schur E)) n := by
  have eq : deviation E=fun k=>E 0 0 k+mul (plus (E 0 0)) (deviation (schur E)) k := by
    funext k
    unfold deviation
    rw [schur_det E h,←decomposition (schur E),show mul (plus (E 0 0)) (plus (deviation (schur E))) =
      (fun l=>plus (E 0 0) l+mul (plus (E 0 0)) (deviation (schur E)) l) by
        unfold plus
        rw [right_add,mul_unit]]
    unfold plus deviation
    grind
  rw [eq]
  apply IsPreorder.le_trans _ _ _ (mass_add hr _ _ _)
  have t := IsPreorder.le_trans _ _ _ (scalar_product hr (plus (E 0 0)) (deviation (schur E)) n)
    (OrderedRing.mul_le_mul_of_nonneg_right (mass_plus_le hr (E 0 0)) (mass_nonneg hr _ n))
  grind

theorem schur_cap (hr : 0≤r) (E : M K (d+1)) (c : Fin (d+1)→K)
    (cn : ∀j,0≤c j) (cap : ∀i j,mass r (E i j) n≤c j) :
    ∀i j, mass r (schur E i j) n≤
      (1+c 0*(1+mass r (err (E 0 0)) n))*c j.succ := by
  intro i j
  let q := 1+mass r (err (E 0 0)) n
  have qn : 0≤q := by unfold q; have := mass_nonneg hr (err (E 0 0)) n; grind
  have pe : pivot (E i.succ 0) (plus (E 0 0)) =
      mul (fun l=>-E i.succ 0 l) (plus (err (E 0 0))) := by
    unfold pivot
    have e : (fun n=>plus (E 0 0) n-unit K n)=E 0 0 := by funext l; unfold plus; grind
    rw [e]
  have pc' : mass r (pivot (E i.succ 0) (plus (E 0 0))) n≤c 0*q := by
    rw [pe]
    have t := scalar_product hr (fun l=>-E i.succ 0 l) (plus (err (E 0 0))) n
    rw [mass_neg] at t
    apply IsPreorder.le_trans _ _ _ t
    have t1 := OrderedRing.mul_le_mul_of_nonneg_left (mass_plus_le (n:=n) hr (err (E 0 0))) (mass_nonneg hr (E i.succ 0) n)
    exact IsPreorder.le_trans _ _ _ t1 (OrderedRing.mul_le_mul_of_nonneg_right (cap i.succ 0) qn)
  have t := scalar_product hr (pivot (E i.succ 0) (plus (E 0 0))) (E 0 j.succ) n
  have t1 := OrderedRing.mul_le_mul_of_nonneg_right pc' (mass_nonneg hr (E 0 j.succ) n)
  have t2 := OrderedRing.mul_le_mul_of_nonneg_left (cap 0 j.succ) (OrderedRing.mul_nonneg (cn 0) qn)
  unfold schur
  have t3 := mass_add hr (E i.succ j.succ) (mul (pivot (E i.succ 0) (plus (E 0 0))) (E 0 j.succ)) n
  have t4 : mass r (mul (pivot (E i.succ 0) (plus (E 0 0))) (E 0 j.succ)) n≤c 0*q*c j.succ :=
    IsPreorder.le_trans _ _ _ t (IsPreorder.le_trans _ _ _ t1 t2)
  have t5 := OrderedAdd.add_le_add (cap i.succ j.succ) t4
  have eq : c j.succ + c 0*q*c j.succ=(1+c 0*q)*c j.succ := by grind
  rw [eq] at t5
  exact IsPreorder.le_trans _ _ _ t3 t5

/-- The determinant perturbation is bounded by the geometric series
S/(1-S), provided the sum S of entry caps is strictly below one.
The statement avoids division and only uses finite partial masses. -/
theorem entry_det_bound (hr : 0≤r) (E : M K d) (c : Fin d→K)
    (cn : ∀j,0≤c j) (cap : ∀i j,mass r (E i j) n≤c j)
    (h : ∀ i j,E i j 0=0) (small : sum d c<1) :
    (1-sum d c)*mass r (deviation E) n≤sum d c := by
  induction d with
  | zero =>
    rw [deviation_zero,SeriesDeterminant.mass_zero,sum,mul_zero]
    exact IsPreorder.le_refl _
  | succ d ih =>
    let b := c 0
    let T := sum d (fun j=>c j.succ)
    let S := sum (d+1) c
    let z := mass r (err (E 0 0)) n
    let q := 1+z
    let p := 1+b*q
    let c' : Fin d→K := fun j=>p*c j.succ
    let Sp := sum d c'
    let Dp := mass r (deviation (schur E)) n
    let D := mass r (deviation E) n
    have bn : 0≤b := cn 0
    have tn : 0≤T := sum_nonneg _ (fun j=>cn j.succ)
    have sn : 0≤S := sum_nonneg _ cn
    have eq : S=b+T := sum_first c
    have one : S<1 := small
    have bl : b<1 := by grind
    have zn : 0≤z := mass_nonneg hr _ n
    have qn : 0≤q := by unfold q; grind
    have bp := OrderedRing.mul_nonneg bn qn
    have pn : 0≤p := by unfold p; grind
    have cp : ∀j,0≤c' j := fun j=>OrderedRing.mul_nonneg pn (cn j.succ)
    have e := SeriesInverse.estimate hr (E 0 0) n
    have en := OrderedRing.mul_le_mul_of_nonneg_right (cap 0 0) zn
    have zcap : (1-b)*z≤b := by
      change (1-mass r (E 0 0) n)*z≤mass r (E 0 0) n at e
      change mass r (E 0 0) n*z≤b*z at en
      have ec : mass r (E 0 0) n≤b := cap 0 0
      grind
    have qcap : (1-b)*q≤1 := by unfold q; grind
    have pc := OrderedRing.mul_le_mul_of_nonneg_left qcap bn
    have pcap : (1-b)*p≤1 := by unfold p; grind
    have spEq : Sp=p*T := by unfold Sp c' T; rw [sum_scalar_mul]
    have spBound : (1-b)*Sp≤T := by
      rw [spEq,←mul_assoc]
      exact IsPreorder.le_trans _ _ _ (OrderedRing.mul_le_mul_of_nonneg_right pcap tn) (by rw [one_mul]; exact IsPreorder.le_refl _)
    have spSmall : Sp<1 := by
      apply Classical.byContradiction
      intro con
      have le : 1≤Sp := by grind
      have t := OrderedRing.mul_le_mul_of_nonneg_left le (show 0≤1-b by grind)
      grind
    have dcap := ih (schur E) c' cp (schur_cap hr E c cn cap) (schur_zero E h) spSmall
    change (1-Sp)*Dp≤Sp at dcap
    have Dpn : 0≤Dp := mass_nonneg hr _ n
    have sBound : 1-S≤(1-b)*(1-Sp) := by grind
    have t1 := OrderedRing.mul_le_mul_of_nonneg_right sBound Dpn
    have t2 := OrderedRing.mul_le_mul_of_nonneg_left dcap (show 0≤1-b by grind)
    have t3 : (1-S)*Dp≤T := by
      rw [←mul_assoc] at t2
      grind
    have d := schur_dev_bound (n:=n) hr E (h 0 0)
    change D≤mass r (E 0 0) n+(1+mass r (E 0 0) n)*Dp at d
    have dx := OrderedRing.mul_le_mul_of_nonneg_right
      (show 1+mass r (E 0 0) n≤1+b by have := cap 0 0; grind) Dpn
    have db : D≤b+(1+b)*Dp := by have := cap 0 0; grind
    have db' := OrderedRing.mul_le_mul_of_nonneg_left db (show 0≤1-S by grind)
    have tb := OrderedRing.mul_le_mul_of_nonneg_left t3 (show 0≤1+b by grind)
    have sq := OrderedRing.mul_nonneg bn bn
    change (1-S)*D≤S
    apply IsPreorder.le_trans _ _ _ db'
    have he : (1-S)*(b+(1+b)*Dp)=b*(1-S)+(1+b)*((1-S)*Dp) := by grind
    rw [he]
    apply IsPreorder.le_trans _ _ _ (OrderedAdd.add_le_add (IsPreorder.le_refl (b*(1-S))) tb)
    rw [eq]
    grind

/-- Uniform smallness in a column cap sum B ≤ 1/2 implies at most
2B determinant error. The inequality is independent of rank. -/
theorem entry_det_twice (hr : 0≤r) (E : M K d) (c : Fin d→K)
    (cn : ∀j,0≤c j) (cap : ∀i j,mass r (E i j) n≤c j)
    (h : ∀ i j,E i j 0=0) (small : sum d c+sum d c<1) :
    mass r (deviation E) n≤sum d c+sum d c := by
  have sn := sum_nonneg c cn
  have t := entry_det_bound hr E c cn cap h (by grind : sum d c<1)
  have z := OrderedRing.mul_le_mul_of_nonneg_right
    (show sum d c+sum d c≤1 by grind) (mass_nonneg hr (deviation E) n)
  grind

#print axioms schur_det
#print axioms schur_dev_bound
#print axioms schur_cap
#print axioms entry_det_bound
#print axioms entry_det_twice
end SFTDimension.RankFreeEntryDet
