import SFTDimension.RankFreeSweepIteration
import SFTDimension.AnalyticRoots

/-! A rank-independent control of the diagonal phase, with individual discounted label caps, using one
zero-weight coordinate. Every group of four actual row operations
moves one diagonal entry into the hub. Completed groups are charged
by the SUM of the original diagonal errors; unfinished groups have a
fixed four-step inflation. -/
namespace SFTDimension.RankFreeScaledRoute
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open AsymmetricGridRounding RankFreeEntryDet RankFreeSweepIteration
open IntegralRounding (sum sum_zero sum_add sum_pick magnitude power_nonneg)
attribute [local instance] Semiring.natCast Ring.intCast
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
  {d a : Nat} {r b η : K} {w : Fin d→Nat}
set_option linter.unusedSectionVars false

/-- All labels have a common small mass bound and all vertices have
a common row mass bound, independently of the size of the graph. -/
inductive Route (r b η : K) (w : Fin d→Nat) (a : Nat) : M K d→M K d→Prop where
  | stay (M) : NormBound r b (sub M I) → Route r b η w a M M
  | step (M) (i j : Fin d) (x : Nat→K) : i≠j → Cheap (a+w j) r (η*r^(w j)) x →
      NormBound r b (sub M I) → NormBound r b (sub (addRow M i j x) I) →
      Route r b η w a M (addRow M i j x)
  | trans {M N D} : Route r b η w a M N → Route r b η w a N D → Route r b η w a M D

theorem Route.det_eq {M D : AnalyticMatrix.M K d} (h : Route r b η w a M D) : det D=det M := by
  induction h with
  | stay => rfl
  | step M i j x ne _ _ _ => exact det_addRow _ _ _ _ ne
  | trans _ _ i j => exact j.trans i

theorem Route.weaken {M D : AnalyticMatrix.M K d} {b' η' : K} (h : Route r b η w a M D)
    (hr : 0≤r) (le : b≤b') (le' : η≤η') : Route r b' η' w a M D := by
  induction h with
  | stay M z => exact .stay M (norm_mono z le)
  | step M i j x ne h p q =>
    exact .step M i j x ne ⟨h.1,h.2.1,fun n=>IsPreorder.le_trans _ _ _ (h.2.2 n) (OrderedRing.mul_le_mul_of_nonneg_right le' (power_nonneg hr _))⟩
      (norm_mono p le) (norm_mono q le)
  | trans _ _ i j => exact i.trans j

theorem point_cap_row {c : Fin d→K} {M : M K d}
    (h : ∀n i j,mass r (M i j) n≤c j) : NormBound r (sum d c) M :=
  fun n i=>sum_mono (h n i)

theorem bound_row {c : Fin d→K} {M : M K d} (h : bounded r c M) :
    NormBound r (sum d c+sum d c) (sub M I) := by
  have t := point_cap_row (r:=r) (c:=fun j=>c j+c j) h
  rw [sum_add] at t
  exact t

theorem sweep_route {c : Fin d→K} {M D : AnalyticMatrix.M K d}
    (_cn : ∀j,0≤c j) (ce : ∀j,c j≤η*r^(w j))
    (h : RankFreeSweepIteration.Route r c w a M D) :
    Route r (sum d c+sum d c) (η+η) w a M D := by
  induction h with
  | stay M z => exact .stay M (bound_row z)
  | step M i j x ne dl ig ma p q =>
    exact .step M i j x ne ⟨dl,ig,fun n=>IsPreorder.le_trans _ _ _ (ma n) (by have := ce j; grind)⟩
      (bound_row p) (bound_row q)
  | trans _ _ i j => exact i.trans j

def inflate (η b : K) (n : Nat) : K := (1+η)^n*(1+b)-1

theorem inflate_zero (η b : K) : inflate η b 0=b := by unfold inflate; rw [pow_zero,one_mul]; grind

theorem inflate_succ (η b : K) (n : Nat) : inflate η b (n+1)=η+inflate η b n+η*inflate η b n := by
  unfold inflate
  rw [pow_succ]
  grind

theorem inflate_nonneg (ep : 0≤η) (bp : 0≤b) (n : Nat) : 0≤inflate η b n := by
  induction n with
  | zero => rw [inflate_zero]; exact bp
  | succ n ih =>
    rw [inflate_succ]
    have := OrderedRing.mul_nonneg ep ih
    grind

theorem inflate_mono (ep : 0≤η) (bp : 0≤b) {m n : Nat} (h : m≤n) :
    inflate η b m≤inflate η b n := by
  induction n with
  | zero =>
    have e : m=0 := by omega
    rw [e]; exact IsPreorder.le_refl _
  | succ n ih =>
    by_cases q : m=n+1
    · subst m; exact IsPreorder.le_refl _
    have t := ih (by omega)
    rw [inflate_succ]
    have := OrderedRing.mul_nonneg ep (inflate_nonneg ep bp n)
    grind

theorem norm_addRow (hr : 0≤r) (ep : 0≤η) (bp : 0≤b) {M : M K d}
    (i j : Fin d) (ne : i≠j) (x : Nat→K) (hm : NormBound r b (sub M I))
    (hx : ∀n,mass r x n≤η) :
    NormBound r (η+b+η*b) (sub (addRow M i j x) I) := by
  have e : addRow M i j x=compose (shear i j x) M := by
    rw [←elementary_eq ⟨i,j,ne,x⟩,elementary,compose_addRow,identity_left]
  rw [e]
  apply norm_product_diff hr bp _ hm
  rw [shear_deviation]
  exact sparse_norm i j x ep hx

/-- The diagonal pairing with the hub j has four *named* operations. -/
private def axpy (x a b : Nat→K) : Nat→K := fun n=>a n+mul x b n

private theorem four_action {a x y z u : Nat→K}
    (hd : plus (mul x y)=a) (hz : mul z a=fun n=>-x n)
    (hu : u=fun n=>-mul y a n) (l v : Nat→K) :
    let A := axpy x (mul a l) v
    let B := axpy y v A
    let C := axpy z A B
    C=l ∧ axpy u B C=mul a v := by
  have ha (u : Nat→K) : mul a u=fun t=>u t+mul x (mul y u) t := by
    rw [←hd]; unfold plus; rw [left_add,unit_mul,assoc]
  have hb : axpy y v (axpy x (mul a l) v)=fun t=>mul a v t+mul (mul y a) l t := by
    unfold axpy
    rw [right_add,←assoc y x,comm y x,assoc x y,assoc y a,ha v]
    funext t; grind
  have hc : axpy z (axpy x (mul a l) v) (axpy y v (axpy x (mul a l) v))=l := by
    rw [hb,comm y a,assoc a y]
    unfold axpy
    rw [right_add,←assoc z a,←assoc z a,hz,left_neg,left_neg,ha l]
    funext t; grind
  refine ⟨hc,?_⟩
  dsimp only
  rw [hc,hb,hu]
  unfold axpy
  rw [left_neg]
  funext t; grind

private theorem read_hit (M : M K d) (i j b : Fin d) (x : Nat→K) :
    addRow M i j x i b=axpy x (M i b) (M j b) := by funext n; exact if_pos rfl

private theorem read_miss (M : M K d) {i k : Fin d} (j b : Fin d) (x : Nat→K) (h : k≠i) :
    addRow M i j x k b=M k b := by funext n; exact if_neg h

theorem pair_step {M : M K d} {i j : Fin d} (hr : 0≤r) (rl : r<1) (ep : 0≤η) (bp : 0≤b)
    (mb : NormBound r b (sub M I)) (ne : i≠j) (diag : ∀ k l,k≠l→M k l=fun _=>0)
    {x y z u : Nat→K} (hd : plus (mul x y)=M i i)
    (px : Cheap (a+w j) r (η*r^(w j)) x) (py : Cheap (a+w i) r (η*r^(w i)) y)
    (pz : Cheap (a+w j) r (η*r^(w j)) z) (pu : Cheap (a+w i) r (η*r^(w i)) u)
    (hz : mul z (M i i)=fun t=>-x t) (hu : u=fun t=>-mul y (M i i) t) :
    ∃ D, Route r (inflate η b 4) η w a M D ∧ (∀ k l,k≠l→D k l=fun _=>0) ∧
      D i i=unit K ∧ (∀ k,k≠i→k≠j→D k k=M k k) ∧ D j j=mul (M i i) (M j j) := by
  have unif (k : Fin d) {f : Nat→K} (p : Cheap (a+w k) r (η*r^(w k)) f) : ∀ n,mass r f n≤η := by
    intro n
    have le := OrderedRing.mul_le_mul_of_nonneg_left (SeriesDeterminant.rate_pow hr rl (w k)) ep
    rw [mul_one] at le
    exact IsPreorder.le_trans _ _ _ (p.2.2 n) le
  let A := addRow M i j x
  let B := addRow A j i y
  let C := addRow B i j z
  let D := addRow C j i u
  have b0 : NormBound r (inflate η b 0) (sub M I) := by rwa [inflate_zero]
  have b1 : NormBound r (inflate η b 1) (sub A I) := by
    rw [show (1:Nat)=0+1 by omega,inflate_succ]
    exact norm_addRow hr ep (inflate_nonneg ep bp _) i j ne _ b0 (unif j px)
  have b2 : NormBound r (inflate η b 2) (sub B I) := by
    rw [show (2:Nat)=1+1 by omega,inflate_succ]
    exact norm_addRow hr ep (inflate_nonneg ep bp _) j i (Ne.symm ne) _ b1 (unif i py)
  have b3 : NormBound r (inflate η b 3) (sub C I) := by
    rw [show (3:Nat)=2+1 by omega,inflate_succ]
    exact norm_addRow hr ep (inflate_nonneg ep bp _) i j ne _ b2 (unif j pz)
  have b4 : NormBound r (inflate η b 4) (sub D I) := by
    rw [show (4:Nat)=3+1 by omega,inflate_succ]
    exact norm_addRow hr ep (inflate_nonneg ep bp _) j i (Ne.symm ne) _ b3 (unif i pu)
  have b0' := norm_mono b0 (inflate_mono ep bp (by omega : 0≤4))
  have b1' := norm_mono b1 (inflate_mono ep bp (by omega : 1≤4))
  have b2' := norm_mono b2 (inflate_mono ep bp (by omega : 2≤4))
  have b3' := norm_mono b3 (inflate_mono ep bp (by omega : 3≤4))
  have pair (l : Fin d) :
      D i l=(if i=l then unit K else fun _=>0) ∧ D j l=mul (M i i) (M j l) := by
    have old : mul (M i i) (if i=l then unit K else fun _=>0)=M i l := by
      by_cases e : i=l
      · subst l; rw [if_pos rfl,mul_unit]
      rw [if_neg e,comm,zero_left,diag i l e]
    have h := four_action hd hz hu (if i=l then unit K else fun _=>0) (M j l)
    rw [old] at h
    unfold D C B A
    simp only [read_hit,read_miss _ _ _ _ ne,read_miss _ _ _ _ (Ne.symm ne)]
    exact h
  have other (k l : Fin d) (p : k≠i) (q : k≠j) : D k l=M k l := by
    unfold D C B A
    rw [read_miss _ _ _ _ q,read_miss _ _ _ _ p,read_miss _ _ _ _ q,read_miss _ _ _ _ p]
  have path : Route r (inflate η b 4) η w a M D :=
    (((Route.step M i j x ne px b0' b1').trans (.step A j i y (Ne.symm ne) py b1' b2')).trans
      (.step B i j z ne pz b2' b3')).trans (.step C j i u (Ne.symm ne) pu b3' b4)
  refine ⟨D,path,?_,(pair i).1.trans (if_pos rfl),fun k p q=>other k k p q,(pair j).2⟩
  intro k l hl
  by_cases p : k=i
  · subst k; exact (pair l).1.trans (if_neg hl)
  by_cases q : k=j
  · subst k; rw [(pair l).2,diag j l hl,comm,zero_left]
  rw [other k l p q,diag k l hl]

/-- Weighted factor labels: the shift monomial is used in the
zero-weight source (hub), while the divided series keeps all the
destination weight. -/
theorem weighted_pair_labels (ha : 0<a) (hr : 0<r) (ep : 0≤η)
    {x : Nat→K} {v : Nat} {C : K}
    (rc : r^a≤η) (bc : C≤r^a*(η*r^v)) (tiny : C+C≤1)
    (late : Delay (a+a+v) x) (ix : Integral x) (mx : ∀ n,mass r x n≤C) :
    ∃ p q z u, plus (mul p q)=plus x ∧ Cheap a r (η+η) p ∧ Cheap (a+v) r ((η+η)*r^v) q ∧
      Cheap a r (η+η) z ∧ Cheap (a+v) r ((η+η)*r^v) u ∧
      mul z (plus x)=(fun k=>-p k) ∧ u=(fun k=>-mul q (plus x) k) := by
  have hr' : 0≤r := by grind
  have less : Delay a x := fun k h=>late k (by omega)
  let p := powerTerm K a
  let q := dropTerm a x
  have hp : Cheap a r η p := ⟨powerTerm_delay K a,powerTerm_integral K a,
    fun n=>IsPreorder.le_trans _ _ _ (powerTerm_mass hr' a n) rc⟩
  have hq : Cheap (a+v) r (η*r^v) q := ⟨fun n h=>late (a+n) (by omega),
    fun n=>ix (a+n),dropTerm_bound less hr bc mx⟩
  have qn := OrderedRing.mul_nonneg ep (power_nonneg hr' v)
  have widen {h : Nat} {f : Nat→K} (p : Cheap h r η f) : Cheap h r (η+η) f :=
    ⟨p.1,p.2.1,fun n=>IsPreorder.le_trans _ _ _ (p.2.2 n) (by grind)⟩
  have widenq : Cheap (a+v) r ((η+η)*r^v) q :=
    ⟨hq.1,hq.2.1,fun n=>IsPreorder.le_trans _ _ _ (hq.2.2 n) (by grind)⟩
  have bp := cheap_pivot ha hr' hp ix tiny mx
  have cp : 0≤C := IsPreorder.le_trans _ _ _ (mass_nonneg hr' x 0) (mx 0)
  have bu := cheap_neg (cheap_mul_plus (by omega : 0<a+v) hr' hq ix (fun n=>IsPreorder.le_trans _ _ _ (mx n) (by grind)))
  refine ⟨p,q,_,_,congrArg plus (powerTerm_drop less),widen hp,widenq,bp,(by rw [right_distrib]; exact bu),?_,rfl⟩
  funext k
  have e := congrFun (pivot_cancel p (plus x) (by unfold plus; rw [less 0 ha,add_zero]; rfl)) k
  grind

def scalarDev (x : Nat→K) : Nat→K := fun n=>x n-unit K n

theorem scalarDev_plus (x : Nat→K) : scalarDev (plus x)=x := by
  funext n; unfold scalarDev plus; grind

theorem plus_scalarDev (x : Nat→K) : plus (scalarDev x)=x := by
  funext n; unfold scalarDev plus; grind

theorem scalarDev_unit : scalarDev (unit K)=fun _=>0 := by
  funext n; unfold scalarDev; grind

theorem hub_product_cap {x y : Nat→K} {P C : K} (hr : 0≤r) (_pp : 0≤P) (cp : 0≤C)
    (small : P+C≤1) (mx : ∀ n,mass r x n≤C) (my : ∀n,(1-P)*mass r (scalarDev y) n≤P) :
    ∀n,(1-(P+C))*mass r (scalarDev (mul (plus x) y)) n≤P+C := by
  intro n
  let z := scalarDev y
  let v := mass r z n
  have eq : scalarDev (mul (plus x) y)=fun n=>x n+mul (plus x) z n := by
    funext k
    change mul (plus x) y k-unit K k=x k+mul (plus x) z k
    have e : y=(fun n=>unit K n+z n) := (plus_scalarDev y).symm
    rw [e,right_add,mul_unit]
    unfold plus
    grind
  have e1 := mass_add hr x (mul (plus x) z) n
  have e2 := scalar_product hr (plus x) z n
  have e3 := OrderedRing.mul_le_mul_of_nonneg_right (mass_plus_le (n:=n) hr x) (mass_nonneg hr z n)
  have e4 := OrderedRing.mul_le_mul_of_nonneg_right (show 1+mass r x n≤1+C by have := mx n; grind) (mass_nonneg hr z n)
  have ub : mass r (scalarDev (mul (plus x) y)) n≤C+(1+C)*v := by rw [eq]; have := mx n; grind
  have a1 := OrderedRing.mul_le_mul_of_nonneg_left ub (show 0≤1-(P+C) by grind)
  have a2 := OrderedRing.mul_le_mul_of_nonneg_right (show 1-(P+C)≤1-P by grind) (mass_nonneg hr z n)
  have a3 : (1-(P+C))*v≤P := by have := my n; grind
  have a4 := OrderedRing.mul_le_mul_of_nonneg_left a3 (show 0≤1+C by grind)
  apply IsPreorder.le_trans _ _ _ a1
  rw [show (1-(P+C))*(C+(1+C)*v)=C*(1-(P+C))+(1+C)*((1-(P+C))*v) by grind]
  apply IsPreorder.le_trans _ _ _ (OrderedAdd.add_le_add (IsPreorder.le_refl (C*(1-(P+C)))) a4)
  have := OrderedRing.mul_nonneg cp cp
  grind

theorem diagonal_row_norm {M : M K d} (diag : ∀ i j,i≠j→M i j=fun _=>0)
    (h : ∀ n i,mass r (scalarDev (M i i)) n≤b) : NormBound r b (sub M I) := by
  intro n i
  have eq (j : Fin d) : mass r (sub M I i j) n=
      if j=i then mass r (scalarDev (M i i)) n else 0 := by
    by_cases q : j=i
    · subst j
      rw [if_pos rfl]
      have e : sub M I i i=scalarDev (M i i) := by
        funext k; unfold sub add neg I identity scalarDev; rw [if_pos rfl]; grind
      rw [e]
    · rw [if_neg q]
      have e : sub M I i j=fun _=>0 := by
        funext k; unfold sub add neg I identity; rw [if_neg (Ne.symm q),diag i j (Ne.symm q)]; grind
      rw [e,SeriesDeterminant.mass_zero]
  have e : (fun j=>mass r (sub M I i j) n)=_ := funext eq
  change sum d (fun j=>mass r (sub M I i j) n)≤b
  rw [e,sum_pick]
  exact h n i

theorem cap_le_total {c : Fin d→K} (cn : ∀j,0≤c j) (i : Fin d) : c i≤sum d c := by
  rw [←sum_pick i (c i)]
  exact sum_mono (fun k=>by by_cases e : k=i <;> simp [e,cn k,IsPreorder.le_refl])

theorem prefix_nonneg (c : Fin d→K) (cn : ∀ j,0≤c j) (m : Nat) :
    0≤prefixMass c m := RankFreeEntryDet.sum_nonneg _ (fun j=>by split <;> grind [cn j])

theorem stage_norm {c : Fin (d+1)→K} (cn : ∀j,0≤c j) (small : sum (d+1) c+sum (d+1) c≤1)
    (hr : 0≤r) {X : M K (d+1)} (diag : ∀ i j,i≠j→X i j=fun _=>0)
    (m : Nat) (other : ∀ n i,i≠0→mass r (scalarDev (X i i)) n≤c i)
    (hub : ∀ n,slack c m*mass r (scalarDev (X 0 0)) n≤prefixMass c m) :
    NormBound r (sum (d+1) c+sum (d+1) c) (sub X I) := by
  apply diagonal_row_norm diag
  intro n i
  by_cases e : i=0
  · subst i
    have t := OrderedRing.mul_le_mul_of_nonneg_right (slack_twice cn small m) (mass_nonneg hr (scalarDev (X 0 0)) n)
    have z := hub n
    have p := prefix_le_total c cn m
    grind
  · have t := other n i e
    have v := cap_le_total cn i
    have s := RankFreeEntryDet.sum_nonneg c cn
    grind

theorem rowProduct_unit_all (m : Nat) : rowProduct (fun _ : Fin m=>unit K)=unit K := by
  induction m with
  | zero => rfl
  | succ m ih => rw [rowProduct,ih,unit_mul]

/-- All diagonal groups are short uniformly in rank. Only the sum of
original caps and the size of one half-depth root are charged. -/
theorem finish_diagonal {w : Fin (d+1)→Nat} (w0 : w 0=0) {E : M K (d+1)}
    (hr : 0<r) (rl : r<1) (ep : 0≤η) (ha : 0<a)
    (diag : ∀ i j,i≠j→E i j=fun _=>0) (ew : WM (fun _=>0) w (a+a) E)
    (ei : AllIntegral E) (sl : det (near E)=unit K)
    (c : Fin (d+1)→K) (cn : ∀j,0≤c j)
    (small : sum (d+1) c+sum (d+1) c≤1)
    (cap : ∀ n i,mass r (E i i) n≤c i)
    (rc : r^a≤η) (bc : ∀ i,c i≤r^a*(η*r^(w i))) :
    Route r (inflate (η+η) (sum (d+1) c+sum (d+1) c) 4) (η+η) w a (near E) I := by
  let S := sum (d+1) c
  let H := S+S
  let β := inflate (η+η) H 4
  have ep' : 0≤η+η := by grind
  have sn : 0≤S := RankFreeEntryDet.sum_nonneg c cn
  have hn : 0≤H := by unfold H; grind
  have hr' : 0≤r := by grind
  have dl : ∀ i j,i≠j→near E i j=fun _=>0 := by
    intro i j ne
    funext n; unfold near; rw [if_neg ne,diag i j ne]; grind
  have fold (m : Nat) (hm : m≤d) :
      ∃ D, Route r β (η+η) w a (near E) D ∧ (∀ i j,i≠j→D i j=fun _=>0) ∧
        (∀ i,i≠0→D i i=if i.val<m+1 then unit K else plus (E i i)) ∧
        (∀ n,slack c (m+1)*mass r (scalarDev (D 0 0)) n≤prefixMass c (m+1)) := by
    induction m with
    | zero =>
      have pe := prefix_next c (0 : Fin (d+1))
      change prefixMass c 1=prefixMass c 0+c 0 at pe
      rw [prefix_zero,AddCommMonoid.zero_add] at pe
      have hub : ∀ n,slack c 1*mass r (scalarDev (near E 0 0)) n≤prefixMass c 1 := by
        intro n
        have e : near E 0 0=plus (E 0 0) := by funext n; simp [near,plus]
        rw [e,scalarDev_plus,slack,pe]
        have t := OrderedRing.mul_le_mul_of_nonneg_right
          (show 1-c 0≤1 by have := cn 0; grind) (mass_nonneg hr' (E 0 0) n)
        have := cap n 0
        grind
      have other : ∀ n i,i≠0→mass r (scalarDev (near E i i)) n≤c i := by
        intro n i _
        have e : near E i i=plus (E i i) := by funext n; simp [near,plus]
        rw [e,scalarDev_plus]; exact cap n i
      have mb := stage_norm cn small hr' dl 1 other hub
      have gb : NormBound r β (sub (near E) I) :=
        norm_mono mb (by
          have t := inflate_mono (m:=0) (n:=4) ep' hn (by omega)
          rw [inflate_zero] at t
          exact t)
      refine ⟨near E,.stay _ gb,dl,?_,hub⟩
      intro i ne
      have z : ¬i.val<0+1 := by have := (show i.val≠0 from fun e=>ne (Fin.ext e)); omega
      rw [if_neg z]
      funext n; simp [near,plus]
    | succ m ih =>
      obtain ⟨D,path,dd,di,hub⟩ := ih (by omega)
      let i : Fin (d+1) := ⟨m+1,by omega⟩
      have i0 : i≠0 := by intro q; have t := congrArg Fin.val q; dsimp [i] at t; omega
      have current : D i i=plus (E i i) := (di i i0).trans (if_neg (by dsimp [i]; omega))
      have other : ∀n k,k≠0→mass r (scalarDev (D k k)) n≤c k := by
        intro n k ne
        rw [di k ne]
        split
        · rw [scalarDev_unit,SeriesDeterminant.mass_zero]; exact cn k
        · rw [scalarDev_plus]; exact cap n k
      have mb := stage_norm cn small hr' dd (m+1) other hub
      have cb := cap_le_total cn i
      have tiny : c i+c i≤1 := by unfold S at sn; grind
      have late : Delay (a+a+w i) (E i i) := fun n hn=>ew i i n (by dsimp only; omega)
      obtain ⟨p,q,z,u,hpq,pp,pq,pz,pu,hz,hu⟩ :=
        weighted_pair_labels ha hr ep rc (bc i) tiny late (ei i i) (fun n=>cap n i)
      rw [←current] at hpq hz hu
      have hpp : Cheap (a+w 0) r ((η+η)*r^(w 0)) p := by simpa only [w0,Nat.add_zero,pow_zero,mul_one] using pp
      have hpz : Cheap (a+w 0) r ((η+η)*r^(w 0)) z := by simpa only [w0,Nat.add_zero,pow_zero,mul_one] using pz
      obtain ⟨F,pth,fd,fu,fo,fh⟩ := pair_step hr' rl ep' hn mb i0 dd hpq hpp pq hpz pu hz hu
      refine ⟨F,path.trans pth,fd,?_,?_⟩
      · intro k ne
        by_cases q : k=i
        · subst k
          rw [fu,if_pos (by dsimp [i]; omega)]
        · rw [fo k q ne,di k ne]
          have e : k.val≠m+1 := fun e=>q (Fin.ext e)
          have pe : (k.val<m+1+1) ↔ (k.val<m+1) := by omega
          simp only [pe]
      · intro n
        rw [fh,current]
        have pe := prefix_next c i
        change prefixMass c (m+1+1)=prefixMass c (m+1)+c i at pe
        unfold slack
        rw [pe]
        apply hub_product_cap hr' (prefix_nonneg c cn (m+1)) (cn i) _ (fun n=>cap n i) hub
        have le := prefix_le_total c cn (m+1+1)
        rw [pe] at le
        grind
  obtain ⟨D,path,dd,de,hub⟩ := fold d (Nat.le_refl d)
  have all (i : Fin (d+1)) (ne : i≠0) : D i i=unit K := by
    rw [de i ne,if_pos i.isLt]
  have dh : D 0 0=unit K := by
    have eq := path.det_eq
    rw [sl,det_diagonal_eq_product D dd,←rowProduct_skip (fun i=>D i i) (0 : Fin (d+1))] at eq
    have e : (fun k : Fin d=>D (skip 0 k) (skip 0 k))=fun _=>unit K :=
      funext (fun k=>all _ (skip_ne 0 k))
    rw [e] at eq
    have u : rowProduct (fun _ : Fin d=>unit K)=unit K := rowProduct_unit_all d
    rw [u,mul_unit] at eq
    exact eq
  have eq : D=I := by
    funext i j n
    unfold I identity
    by_cases e : i=j
    · subst j; rw [if_pos rfl]
      by_cases q : i=0
      · subst i; rw [dh]
      · rw [all i q]
    · rw [if_neg e,dd i j e]
  rw [eq] at path
  exact path

#print axioms sweep_route
#print axioms pair_step
#print axioms weighted_pair_labels
#print axioms hub_product_cap
#print axioms finish_diagonal
end SFTDimension.RankFreeScaledRoute
