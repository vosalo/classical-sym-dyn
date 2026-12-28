import SFTDimension.RankFreeEntryDet
import SFTDimension.PerronMinorStable
import SFTDimension.RankFreeAdjugateMass

/-! Perturbative determinant and adjugate bounds that use the row norm
of the inverse of a reference, rather than total activity of the
reference. Perturbing entries may have a one-sided summable cap. -/
namespace SFTDimension.RankFreeReferenceAdjugate
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant SeriesAdjugate PerronLift
open IntegralRounding (sum sum_zero sum_add sum_pick magnitude power_nonneg)
open RankFreeEntryDet (entry_det_twice mass_plus_le)
set_option linter.unusedSectionVars false
variable {K : Type} [CommRing K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {d n : Nat} {r b : K}

/-- Multiplication of a matrix by a scalar series does not lose a
factor of the rank in the weighted mass of a row. -/
theorem smul_bound (hr : 0≤r) (p : Nat→K) (A : Mat K d) {a b : K}
    (pn : ∀ n,mass r p n≤a) (ab : NormBound r b A) :
    NormBound r (b*a) (smul p A) := by
  intro n i
  have t := sum_mono (f:=fun j=>mass r (smul p A i j) n)
    (g:=fun j=>mass r (A i j) n*mass r p n) (fun j=>scalar_product hr _ _ _)
  rw [sum_mul_scalar] at t
  exact IsPreorder.le_trans _ _ _ t (IsPreorder.le_trans _ _ _
    (OrderedRing.mul_le_mul_of_nonneg_right (ab n i) (mass_nonneg hr p n))
    (by have z := OrderedRing.mul_le_mul_of_nonneg_left (pn n) (show 0≤b by
          exact IsPreorder.le_trans _ _ _ (RankFreeEntryDet.sum_nonneg _ (fun j=>mass_nonneg hr (A i j) n)) (ab n i))
        exact z))

theorem near_eq_sub_neg (E : Mat K d) : near E=sub I (neg E) := by
  funext i j l; unfold near sub add neg I identity
  by_cases q : i=j <;> simp [q] <;> grind

theorem delayed_neg (E : Mat K d) (late : AnalyticMatrix.Delayed 1 E) :
    AnalyticMatrix.Delayed 1 (neg E) := by
  intro i j l h
  unfold neg; rw [late i j l h]; grind

theorem adjugate_of_inverse (F H : Mat K d) (left : compose H F=I) :
    adjugate F=smul (det F) H := by
  have t := congrArg (compose H) (adjugate_left F)
  rw [←mul_assocM,left,left_id,smul_comp_right,right_id] at t
  exact t

/-- If the sum of small columnwise entry caps is strictly below 1/2,
the adjugate has norm at most 4, independent of rank. -/
theorem small_entry_adjugate (hr : 0≤r) (E : Mat K d) (c : Fin d→K)
    (cn : ∀j,0≤c j) (cap : ∀ n i j,mass r (E i j) n≤c j)
    (late : AnalyticMatrix.Delayed 1 E) (small : sum d c+sum d c<1) :
    NormBound r ((1+1)*(1+1)) (adjugate (near E)) := by
  let S := sum d c
  have sn : 0≤S := RankFreeEntryDet.sum_nonneg c cn
  have bd : NormBound r S E := fun n i=>sum_mono (cap n i)
  have bdN := norm_neg bd
  have H := sum_norm hr sn (show S+S≤1 by have : S+S<1 := small; grind)
    bdN (delayed_neg E late)
  have left := seriesSum_right (delayed_neg E late)
  rw [←near_eq_sub_neg] at left
  have a : ∀ n,mass r (det (near E)) n≤1+1 := by
    intro n
    have e := entry_det_twice (n:=n) hr E c cn (cap n) (fun i j=>late i j 0 (by omega)) small
    have p := mass_plus_le (n:=n) hr (deviation E)
    rw [decomposition] at p
    have s : S+S<1 := small
    grind
  rw [adjugate_of_inverse _ _ left]
  exact smul_bound hr _ _ a (norm_mono H (by grind))

/-- Left multiplication propagates a one-sided entry cap with factor
the row norm of the left matrix, not its dimension. -/
theorem left_entry_cap (hr : 0≤r) (A E : Mat K d) {M : K} (ab : NormBound r M A)
    (c : Fin d→K) (cn : ∀j,0≤c j) (cap : ∀n i j,mass r (E i j) n≤c j) :
    ∀n i j,mass r (compose A E i j) n≤M*c j := by
  intro n i j
  have t := mass_sum_exact hr d n (fun k=>mul (A i k) (E k j))
  change mass r (compose A E i j) n≤_ at t
  apply IsPreorder.le_trans _ _ _ t
  have u := sum_mono (f:=fun k=>mass r (mul (A i k) (E k j)) n)
    (g:=fun k=>mass r (A i k) n*c j) (fun k=>
      IsPreorder.le_trans _ _ _ (scalar_product hr _ _ _) 
        (OrderedRing.mul_le_mul_of_nonneg_left (cap n k j) (mass_nonneg hr (A i k) n)))
  rw [sum_mul_scalar] at u
  exact IsPreorder.le_trans _ _ _ u (OrderedRing.mul_le_mul_of_nonneg_right (ab n i) (cn j))

theorem near_eq_add (E : Mat K d) : near E=add I E := by
  funext i j l
  unfold near add I identity
  by_cases q : i=j <;> simp [q]

/-- A perturbation of a formally invertible reference with known
bounded inverse. No assumption on the total mass of the reference
is required. A one-sided entry envelope is sufficient. -/
theorem reference_perturbation (hr : 0≤r) (G H Δ : Mat K d)
    (gd : DeepMatrix 1 G) (late : AnalyticMatrix.Delayed 1 Δ)
    (left : compose H G=I) (right : compose G H=I)
    {M D : K} (Mp : 0≤M) (Dp : 0≤D) (hb : NormBound r M H)
    (db : ∀ n,mass r (det G) n≤D)
    (c : Fin d→K) (cn : ∀j,0≤c j) (cap : ∀ n i j,mass r (Δ i j) n≤c j)
    (small : M*sum d c+M*sum d c<1) :
    let U := add G Δ
    let B := M*sum d c
    ∃ J : Mat K d, compose J U=I ∧ compose U J=I ∧
      NormBound r ((1+1)*M) J ∧
      NormBound r ((B+B)*M) (sub J H) ∧
      (∀ n,mass r (det U) n≤D*(1+1)) ∧
      (∀ n,mass r (fun l=>det U l-det G l) n≤D*(B+B)) ∧
      NormBound r (((1+1)*M)*(D*(1+1))) (adjugate U) := by
  dsimp only
  let E := compose H Δ
  let q : Fin d→K := fun j=>M*c j
  let B := M*sum d c
  have Bp : 0≤B := OrderedRing.mul_nonneg Mp (RankFreeEntryDet.sum_nonneg c cn)
  have eq : sum d q=B := sum_scalar_mul d c M
  have qn (j : Fin d) : 0≤q j := OrderedRing.mul_nonneg Mp (cn j)
  have ec : ∀ n i j,mass r (E i j) n≤q j := left_entry_cap hr H Δ hb c cn cap
  have ed : AnalyticMatrix.Delayed 1 E :=
    delayed_product (N:=0) (fun _ _ _ l=>by omega) late
  have bd : NormBound r B E := by
    intro n i; rw [←eq]; exact sum_mono (ec n i)
  have bs : B+B≤1 := by have z : B+B<1 := small; grind
  let N := seriesSum (neg E)
  have nb : NormBound r (1+1) N :=
    norm_mono (sum_norm hr Bp bs (norm_neg bd) (delayed_neg E ed)) (by grind)
  have nd : NormBound r (B+B) (sub N I) :=
    inverse_deviation hr Bp bs (norm_neg bd) (delayed_neg E ed)
  have nl : compose N (near E)=I := by rw [near_eq_sub_neg]; exact seriesSum_right (delayed_neg E ed)
  have nr : compose (near E) N=I := by rw [near_eq_sub_neg]; exact seriesSum_left (delayed_neg E ed)
  have f : compose G (near E)=add G Δ := by
    rw [near_eq_add,mul_add_right,right_id,show E=compose H Δ from rfl,←mul_assocM,right,left_id]
  refine ⟨compose N H,?_,?_,norm_mul hr Mp nb hb,?_,?_,?_,?_⟩
  · rw [←f,mul_assocM,←mul_assocM H G,left,left_id,nl]
  · rw [←f,mul_assocM,←mul_assocM (near E) N,nr,left_id,right]
  · have e : sub (compose N H) H=compose (sub N I) H := by rw [mul_sub_left,left_id]
    rw [e]; exact norm_mul hr Mp nd hb
  · intro n
    have e := entry_det_twice (n:=n) hr E q qn (ec n) (fun i j=>ed i j 0 (by omega))
      (show sum d q+sum d q<1 by rw [eq]; exact small)
    rw [eq] at e
    have a := mass_plus_le (n:=n) hr (deviation E)
    rw [decomposition] at a
    have bt : mass r (det (near E)) n≤1+1 := by grind
    rw [←f,deep_mul gd (by omega)]
    exact IsPreorder.le_trans _ _ _ (scalar_product hr _ _ n)
      (IsPreorder.le_trans _ _ _
        (OrderedRing.mul_le_mul_of_nonneg_right (db n) (mass_nonneg hr _ n))
        (OrderedRing.mul_le_mul_of_nonneg_left bt Dp))
  · intro n
    have e := entry_det_twice (n:=n) hr E q qn (ec n) (fun i j=>ed i j 0 (by omega))
      (show sum d q+sum d q<1 by rw [eq]; exact small)
    rw [eq] at e
    have en : ∀ l,det (add G Δ) l-det G l=mul (det G) (deviation E) l := by
      intro l; rw [←f,deep_mul gd (by omega),←decomposition E,show mul (det G) (plus (deviation E)) =
        (fun k=>mul (det G) (unit K) k+mul (det G) (deviation E) k) from right_add _ _ _,mul_unit]; grind
    have ez := funext en
    rw [ez]
    exact IsPreorder.le_trans _ _ _ (scalar_product hr _ _ _)
      (IsPreorder.le_trans _ _ _
        (OrderedRing.mul_le_mul_of_nonneg_right (db n) (mass_nonneg hr _ n))
        (OrderedRing.mul_le_mul_of_nonneg_left e Dp))
  · have ji : compose (compose N H) (add G Δ)=I := by
      rw [←f,mul_assocM,←mul_assocM H G,left,left_id,nl]
    rw [adjugate_of_inverse _ _ ji]
    apply smul_bound hr
    · intro n
      have e := entry_det_twice (n:=n) hr E q qn (ec n) (fun i j=>ed i j 0 (by omega))
        (show sum d q+sum d q<1 by rw [eq]; exact small)
      rw [eq] at e
      have a := mass_plus_le (n:=n) hr (deviation E)
      rw [decomposition] at a
      have bt : mass r (det (near E)) n≤1+1 := by grind
      rw [←f,deep_mul gd (by omega)]
      exact IsPreorder.le_trans _ _ _ (scalar_product hr _ _ n)
        (IsPreorder.le_trans _ _ _
          (OrderedRing.mul_le_mul_of_nonneg_right (db n) (mass_nonneg hr _ n))
          (OrderedRing.mul_le_mul_of_nonneg_left bt Dp))
    · exact norm_mul hr Mp nb hb

/-- The diagonal cofactor is the determinant of the row-replaced
matrix, whose perturbation retains its one-sided entry envelope. -/
theorem cofactor_perturbation (hr : 0≤r) (F X H : Mat K d) (o : Fin d)
    (fd : DeepMatrix 1 F) (xd : DeepMatrix 1 X)
    (left : compose H (replaceRow F o (basis o))=I)
    (right : compose (replaceRow F o (basis o)) H=I)
    {M D : K} (Mp : 0≤M) (Dp : 0≤D) (hb : NormBound r M H)
    (db : ∀ n,mass r (adjugate F o o) n≤D)
    (c : Fin d→K) (cn : ∀j,0≤c j) (cap : ∀ n i j,mass r (sub X F i j) n≤c j)
    (small : M*sum d c+M*sum d c<1) :
    let G := replaceRow X o (basis o)
    let B := M*sum d c
    ∃ J : Mat K d, compose J G=I ∧ compose G J=I ∧
      NormBound r ((1+1)*M) J ∧
      NormBound r ((B+B)*M) (sub J H) ∧
      (∀ n,mass r (adjugate X o o) n≤D*(1+1)) ∧
      (∀ n,mass r (fun l=>adjugate X o o l-adjugate F o o l) n≤D*(B+B)) ∧
      NormBound r (((1+1)*M)*(D*(1+1))) (adjugate G) := by
  dsimp only
  let G := replaceRow F o (basis o)
  let Y := replaceRow X o (basis o)
  have gd : DeepMatrix 1 G := by
    intro i j l h
    by_cases q : i=o
    · subst i
      unfold G replaceRow basis
      rw [if_pos rfl]
      by_cases e : o=j <;> simp [e]
    · unfold G replaceRow
      rw [if_neg q,fd i j l h]
  let Δ := sub Y G
  have late : AnalyticMatrix.Delayed 1 Δ := by
    intro i j l h
    by_cases q : i=o
    · unfold Δ Y G sub add neg; simp [replaceRow,q]; grind
    · unfold Δ Y G sub add neg; simp [replaceRow,q,fd i j l h,xd i j l h]; grind
  have dc : ∀ n i j,mass r (Δ i j) n≤c j := by
    intro n i j
    by_cases q : i=o
    · have e : Δ i j=fun _=>0 := by
        funext l; unfold Δ sub add neg Y G; simp [replaceRow,q]; grind
      rw [e,SeriesDeterminant.mass_zero]; exact cn j
    · unfold Δ Y G sub add neg; simp only [replaceRow,if_neg q]
      exact cap n i j
  obtain ⟨J,jl,jr,jb,jd,dbd,dd,aj⟩ := reference_perturbation hr G H Δ gd late left right Mp Dp hb db c cn dc small
  have f : add G Δ=Y := add_sub G Y
  rw [f] at jl jr dbd dd aj
  exact ⟨J,jl,jr,jb,jd,dbd,dd,aj⟩

theorem row_supported_total (_hr : 0≤r) (P : Mat K d) (o : Fin d)
    (s : ∀i,i≠o→P i=fun _ _=>0) (bound : NormBound r b P) :
    RankFreeColumnBounds.TotalBound r b P := by
  intro n
  unfold RankFreeColumnBounds.totalMass RankFreeColumnBounds.colMass
  rw [swap_sum]
  have e : (fun i=>sum d (fun j=>mass r (P i j) n)) =
      (fun i=>if i=o then sum d (fun j=>mass r (P o j) n) else 0) := by
    funext i
    by_cases q : i=o
    · subst i; simp
    · rw [if_neg q,s i q]
      simp only [SeriesDeterminant.mass_zero]
      exact sum_zero _ (fun j=>rfl)
  rw [e,sum_pick]
  exact bound n o

theorem compose_zero_row (A B : Mat K d) (i : Fin d) (h : A i=fun _ _=>0) :
    compose A B i=fun _ _=>0 := by
  funext j l
  unfold compose
  apply sum_zero
  intro k
  rw [h,zero_left]

/-- Multiplication by a deep reference with a proper formal inverse
allows transfer of the adjugate without using an inverse at the
Perron root. -/
theorem adjugate_factor (Q G H : Mat K d) (qd : DeepMatrix 1 Q) (gd : DeepMatrix 1 G)
    (right : compose G H=I) :
    adjugate (compose Q G)=smul (det G) (compose H (adjugate Q)) := by
  apply cancel_formal (deep_comp qd gd)
  rw [adjugate_left,smul_comp_right,deep_mul qd (by omega)]
  have eq : smul (mul (det Q) (det G)) (I : Mat K d)=smul (det G) (smul (det Q) I) := by
    funext i j; unfold smul; rw [SeriesDeterminant.assoc]
  rw [eq]
  rw [mul_assocM,←mul_assocM G H,right,left_id,adjugate_left]

section Field
variable {U : Type} [Field U] [LE U] [LT U] [IsLinearOrder U]
  [LawfulOrderLT U] [OrderedRing U] [DecidableLE U]

/-- Restoring one row of a boundedly invertible reference has a
uniform adjugate estimate even at a singular Perron evaluation.
Neither the total activity nor the row norm of the reference enters. -/
theorem rank_one_adjugate_uniform (arch : Arch U) (M D R : U)
    (Mp : 0≤M) (_Dp : 0≤D) (Rp : 0≤R) :
    ∃ C : U, 1≤C ∧ ∀ (d : Nat) (r : U) (_hr : 0≤r) (o : Fin d) (G H P : Mat U d),
      DeepMatrix 1 G → AnalyticMatrix.Delayed 1 P →
      compose H G=I → compose G H=I →
      NormBound r M H → (∀ n,mass r (det G) n≤D) →
      NormBound r R P → (∀ i,i≠o→P i=fun _ _=>0) →
      NormBound r ((M*C)*D) (adjugate (add G P)) := by
  obtain ⟨C,C1,hC⟩ := RankFreeColumnBounds.uniform_near_pair arch (R*M) (OrderedRing.mul_nonneg Rp Mp)
  refine ⟨C,C1,?_⟩
  intro d r hr o G H P gd pd left right Hb Db Pb supp
  let E := compose P H
  have ed : AnalyticMatrix.Delayed 1 E :=
    show AnalyticMatrix.Delayed (1+0) E from delayed_product pd (fun _ _ _ l=>by omega)
  have ebd := norm_mul hr Mp Pb Hb
  have es (i : Fin d) (hi : i≠o) : E i=fun _ _=>0 := compose_zero_row P H i (supp i hi)
  have eb := row_supported_total hr E o es ebd
  let Q := near E
  have qd : DeepMatrix 1 Q := by
    intro i j l h; unfold Q near; rw [ed i j l h,add_zero]
  have eq : compose Q G=add G P := by
    rw [show Q=add I E from near_eq_add E,mul_add_left,left_id,show E=compose P H from rfl,mul_assocM,left,right_id]
  have aq : NormBound r C (adjugate Q) := by
    intro n i
    let Z : Mat U d := fun _ _ _=>0
    have z := hC d n r hr E Z (by unfold Z; rw [RankFreeColumnBounds.totalMass_zero,add_zero]; exact eb n)
    exact z.2.2.1 i
  rw [←eq,adjugate_factor Q G H qd gd right]
  exact smul_bound hr _ _ Db (norm_mul hr (by have := OrderedRing.zero_le_one (R:=U); grind) Hb aq)

end Field

#print axioms cofactor_perturbation
#print axioms adjugate_factor
#print axioms rank_one_adjugate_uniform
#print axioms reference_perturbation
#print axioms smul_bound
#print axioms small_entry_adjugate
#print axioms left_entry_cap
end SFTDimension.RankFreeReferenceAdjugate
