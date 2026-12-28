import SFTDimension.RankFreeScaledSmallRoute
import SFTDimension.RankFreeDiscountNorm

/-! The weighted small formal-series route has the discounted entry bound
at every prefix, not merely a uniform row bound. Pairing diagonal units
with a zero-weight hub charges the accumulated hub error to the sum of
caps; all other columns retain their own discounted caps. -/
namespace SFTDimension.RankFreePrefixCapRoute
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open AsymmetricGridRounding RankFreeEntryDet RankFreeSweepIteration
open RankFreeScaledRoute RankFreeDiscountNorm RankFreeCapNorm
open IntegralRounding (sum sum_zero sum_add sum_pick magnitude power_nonneg)
attribute [local instance] Semiring.natCast Ring.intCast
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
  {d a : Nat} {r b η : K} {w : Fin d→Nat}
set_option linter.unusedSectionVars false

/-- Prefix-sensitive weighted formal-series routes. Here the vertex
bound b is the coefficient of the individual-column discount. -/
inductive CapRoute (r b η : K) (w : Fin d→Nat) (a : Nat) : M K d→M K d→Prop where
  | stay (M) : Discount r b w (sub M I) → CapRoute r b η w a M M
  | step (M) (i j : Fin d) (x : Nat→K) : i≠j → Cheap (a+w j) r (η*r^(w j)) x →
      Discount r b w (sub M I) → Discount r b w (sub (addRow M i j x) I) →
      CapRoute r b η w a M (addRow M i j x)
  | trans {M N D} : CapRoute r b η w a M N → CapRoute r b η w a N D →
      CapRoute r b η w a M D

theorem CapRoute.det_eq {M D : AnalyticMatrix.M K d} (h : CapRoute r b η w a M D) :
    det D=det M := by
  induction h with
  | stay => rfl
  | step M i j x ne _ _ _ => exact det_addRow _ _ _ _ ne
  | trans _ _ i j => exact j.trans i

theorem CapRoute.weaken {M D : AnalyticMatrix.M K d} {b' η' : K} (h : CapRoute r b η w a M D)
    (hr : 0≤r) (le : b≤b') (le' : η≤η') : CapRoute r b' η' w a M D := by
  induction h with
  | stay M z => exact .stay M (z.mono hr le)
  | step M i j x ne h p q =>
    exact .step M i j x ne ⟨h.1,h.2.1,fun n=>IsPreorder.le_trans _ _ _ (h.2.2 n)
       (OrderedRing.mul_le_mul_of_nonneg_right le' (power_nonneg hr _))⟩
      (p.mono hr le) (q.mono hr le)
  | trans _ _ i j => exact i.trans j

theorem CapRoute.depth_weaken {M D : AnalyticMatrix.M K d} {a' : Nat}
    (h : CapRoute r b η w a M D) (le : a'≤a) : CapRoute r b η w a' M D := by
  induction h with
  | stay M h => exact .stay M h
  | step M i j x ne h p q =>
    exact .step M i j x ne ⟨fun n hn=>h.1 n (by omega),h.2.1,h.2.2⟩ p q
  | trans _ _ i j => exact i.trans j

theorem sweep_cap {c : Fin d→K} {M D : AnalyticMatrix.M K d}
    (ce : ∀j,c j≤η*r^(w j)) (h : RankFreeSweepIteration.Route r c w a M D) :
    CapRoute r (η+η) (η+η) w a M D := by
  have dcap {P : AnalyticMatrix.M K d} (h : bounded r c P) : Discount r (η+η) w (sub P I) := by
    intro n i j
    have := h n i j
    have := ce j
    grind
  induction h with
  | stay M z => exact .stay M (dcap z)
  | step M i j x ne dl ig ma p q =>
    exact .step M i j x ne ⟨dl,ig,fun n=>IsPreorder.le_trans _ _ _ (ma n)
      (by have := ce j; grind)⟩ (dcap p) (dcap q)
  | trans _ _ i j => exact i.trans j

theorem discount_addRow (hr : 0≤r) (rl : r<1) (ep : 0≤η) (bp : 0≤b) {M : M K d}
    (i j : Fin d) (ne : i≠j) (x : Nat→K) (hm : Discount r b w (sub M I))
    (hx : ∀n,mass r x n≤η*r^(w j)) :
    Discount r (η+b+η*b) w (sub (addRow M i j x) I) := by
  have e : addRow M i j x=compose (shear i j x) M := by
    rw [←elementary_eq ⟨i,j,ne,x⟩,elementary,compose_addRow,identity_left]
  rw [e]
  apply product_discount hr bp _ hm
  · rw [shear_deviation]
    apply sparse_norm i j x ep
    intro n
    have t := OrderedRing.mul_le_mul_of_nonneg_left (SeriesDeterminant.rate_pow hr rl (w j)) ep
    rw [mul_one] at t
    exact IsPreorder.le_trans _ _ _ (hx n) t
  · rw [shear_deviation]
    intro n k l
    unfold sparse
    split
    · rename_i h
      obtain ⟨rfl,rfl⟩ := h
      exact hx n
    · rw [SeriesDeterminant.mass_zero]
      exact OrderedRing.mul_nonneg ep (power_nonneg hr _)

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

theorem pair_cap_step {M : M K d} {i j : Fin d} (hr : 0≤r) (rl : r<1) (ep : 0≤η) (bp : 0≤b)
    (mb : Discount r b w (sub M I)) (ne : i≠j) (diag : ∀ k l,k≠l→M k l=fun _=>0)
    {x y z u : Nat→K} (hd : plus (mul x y)=M i i)
    (px : Cheap (a+w j) r (η*r^(w j)) x) (py : Cheap (a+w i) r (η*r^(w i)) y)
    (pz : Cheap (a+w j) r (η*r^(w j)) z) (pu : Cheap (a+w i) r (η*r^(w i)) u)
    (hz : mul z (M i i)=fun t=>-x t) (hu : u=fun t=>-mul y (M i i) t) :
    ∃ D, CapRoute r (inflate η b 4) η w a M D ∧ (∀ k l,k≠l→D k l=fun _=>0) ∧
      D i i=unit K ∧ (∀ k,k≠i→k≠j→D k k=M k k) ∧ D j j=mul (M i i) (M j j) := by
  let A := addRow M i j x
  let B := addRow A j i y
  let C := addRow B i j z
  let D := addRow C j i u
  have b0 : Discount r (inflate η b 0) w (sub M I) := by rwa [inflate_zero]
  have b1 : Discount r (inflate η b 1) w (sub A I) := by
    rw [show (1:Nat)=0+1 by omega,inflate_succ]
    exact discount_addRow hr rl ep (inflate_nonneg ep bp _) i j ne _ b0 px.2.2
  have b2 : Discount r (inflate η b 2) w (sub B I) := by
    rw [show (2:Nat)=1+1 by omega,inflate_succ]
    exact discount_addRow hr rl ep (inflate_nonneg ep bp _) j i (Ne.symm ne) _ b1 py.2.2
  have b3 : Discount r (inflate η b 3) w (sub C I) := by
    rw [show (3:Nat)=2+1 by omega,inflate_succ]
    exact discount_addRow hr rl ep (inflate_nonneg ep bp _) i j ne _ b2 pz.2.2
  have b4 : Discount r (inflate η b 4) w (sub D I) := by
    rw [show (4:Nat)=3+1 by omega,inflate_succ]
    exact discount_addRow hr rl ep (inflate_nonneg ep bp _) j i (Ne.symm ne) _ b3 pu.2.2
  have b0' := b0.mono hr (inflate_mono ep bp (by omega : 0≤4))
  have b1' := b1.mono hr (inflate_mono ep bp (by omega : 1≤4))
  have b2' := b2.mono hr (inflate_mono ep bp (by omega : 2≤4))
  have b3' := b3.mono hr (inflate_mono ep bp (by omega : 3≤4))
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
  have path : CapRoute r (inflate η b 4) η w a M D :=
    (((CapRoute.step M i j x ne px b0' b1').trans (.step A j i y (Ne.symm ne) py b1' b2')).trans
      (.step B i j z ne pz b2' b3')).trans (.step C j i u (Ne.symm ne) pu b3' b4)
  refine ⟨D,path,?_,(pair i).1.trans (if_pos rfl),fun k p q=>other k k p q,(pair j).2⟩
  intro k l hl
  by_cases p : k=i
  · subst k; exact (pair l).1.trans (if_neg hl)
  by_cases q : k=j
  · subst k; rw [(pair l).2,diag j l hl,comm,zero_left]
  rw [other k l p q,diag k l hl]


theorem stage_discount {w : Fin (d+1)→Nat} (w0 : w 0=0) {c : Fin (d+1)→K} {γ : K}
    (gp : 0≤γ) (cn : ∀j,0≤c j) (cg : ∀j,c j≤γ*r^(w j))
    (small : sum (d+1) c+sum (d+1) c≤1)
    (hr : 0≤r) {X : AnalyticMatrix.M K (d+1)} (diag : ∀ i j,i≠j→X i j=fun _=>0)
    (m : Nat) (other : ∀ n i,i≠0→mass r (scalarDev (X i i)) n≤c i)
    (hub : ∀ n,slack c m*mass r (scalarDev (X 0 0)) n≤prefixMass c m) :
    Discount r (sum (d+1) c+sum (d+1) c+γ) w (sub X I) := by
  intro n i j
  have sp := RankFreeEntryDet.sum_nonneg c cn
  by_cases q : i=j
  · subst i
    have e : sub X I j j=scalarDev (X j j) := by
      funext k; unfold sub add neg I identity scalarDev; rw [if_pos rfl]; grind
    rw [e]
    by_cases q : j=0
    · subst j
      rw [w0,pow_zero,mul_one]
      have t := OrderedRing.mul_le_mul_of_nonneg_right (slack_twice cn small m)
        (mass_nonneg hr (scalarDev (X 0 0)) n)
      have z := hub n
      have p := prefix_le_total c cn m
      grind
    · have h := other n j q
      have k := cg j
      have t := OrderedRing.mul_le_mul_of_nonneg_right (show γ≤sum (d+1) c+sum (d+1) c+γ by grind)
        (power_nonneg hr (w j))
      grind
  · have e : sub X I i j=fun _=>0 := by
      funext k; unfold sub add neg I identity; rw [if_neg q,diag i j q]; grind
    rw [e,SeriesDeterminant.mass_zero]
    exact OrderedRing.mul_nonneg (by grind) (power_nonneg hr _)

theorem finish_diagonal_cap {w : Fin (d+1)→Nat} (w0 : w 0=0) {E : AnalyticMatrix.M K (d+1)}
    (hr : 0<r) (rl : r<1) (ep : 0≤η) (ha : 0<a)
    (diag : ∀ i j,i≠j→E i j=fun _=>0) (ew : WM (fun _=>0) w (a+a) E)
    (ei : AllIntegral E) (sl : det (near E)=unit K)
    (c : Fin (d+1)→K) (cn : ∀j,0≤c j) (γ : K) (gp : 0≤γ) (cg : ∀j,c j≤γ*r^(w j))
    (small : sum (d+1) c+sum (d+1) c≤1)
    (cap : ∀ n i,mass r (E i i) n≤c i)
    (rc : r^a≤η) (bc : ∀ i,c i≤r^a*(η*r^(w i))) :
    CapRoute r (inflate (η+η) (sum (d+1) c+sum (d+1) c+γ) 4) (η+η) w a (near E) I := by
  let S := sum (d+1) c
  let H := S+S+γ
  let β := inflate (η+η) H 4
  have ep' : 0≤η+η := by grind
  have sn : 0≤S := RankFreeEntryDet.sum_nonneg c cn
  have hn : 0≤H := by unfold H; grind
  have hr' : 0≤r := by grind
  have dl : ∀ i j,i≠j→near E i j=fun _=>0 := by
    intro i j ne
    funext n; unfold near; rw [if_neg ne,diag i j ne]; grind
  have fold (m : Nat) (hm : m≤d) :
      ∃ D, CapRoute r β (η+η) w a (near E) D ∧ (∀ i j,i≠j→D i j=fun _=>0) ∧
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
      have mb := stage_discount w0 gp cn cg small hr' dl 1 other hub
      have gb : Discount r β w (sub (near E) I) :=
        mb.mono hr' (by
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
      have mb := stage_discount w0 gp cn cg small hr' dd (m+1) other hub
      have cb := cap_le_total cn i
      have tiny : c i+c i≤1 := by unfold S at sn; grind
      have late : Delay (a+a+w i) (E i i) := fun n hn=>ew i i n (by dsimp only; omega)
      obtain ⟨p,q,z,u,hpq,pp,pq,pz,pu,hz,hu⟩ :=
        weighted_pair_labels ha hr ep rc (bc i) tiny late (ei i i) (fun n=>cap n i)
      rw [←current] at hpq hz hu
      have hpp : Cheap (a+w 0) r ((η+η)*r^(w 0)) p := by simpa only [w0,Nat.add_zero,pow_zero,mul_one] using pp
      have hpz : Cheap (a+w 0) r ((η+η)*r^(w 0)) z := by simpa only [w0,Nat.add_zero,pow_zero,mul_one] using pz
      obtain ⟨F,pth,fd,fu,fo,fh⟩  := pair_cap_step hr' rl ep' hn mb i0 dd hpq hpp pq hpz pu hz hu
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


/-- A common cap budget B, arbitrary finite dimension, independent
destination delays, one weight-zero hub. The entire signed route to
identity stays within (1+2η)^4(1+4B)−1 in row norm. -/
theorem small_weighted_cap_route {w : Fin (d+1)→Nat} (w0 : w 0=0) {E : AnalyticMatrix.M K (d+1)}
    (hr : 0<r) (rl : r<1) (ep : 0≤η) (ha : 0<a)
    (ew : WM (fun _=>0) w (a+a) E) (ei : AllIntegral E)
    (sl : det (near E)=unit K) (c : Fin (d+1)→K) (hc : EntryCaps r c E)
    (ct : sum (d+1) c≤b) (γ : K) (cg : ∀j,c j≤γ*r^(w j))
    (small : b+b+b+b≤1) (rc : r^a≤η) (bc : γ+γ≤r^a*η) (be : γ≤η) :
    CapRoute r (inflate (η+η) (b+b+b+b+(γ+γ)) 4) (η+η) w a (near E) I := by
  let S := sum (d+1) c
  have sn : 0≤S := RankFreeEntryDet.sum_nonneg c hc.1
  have bn : 0≤b := IsPreorder.le_trans _ _ _ sn ct
  have hr' : 0≤r := by grind
  have sc : S+S≤1 := by grind
  obtain ⟨D,s,dw,di,db,dd⟩ := RankFreeSweepIteration.diagonalize hr' hc.1 sc ew (by omega) ei hc.2
  have ds : det (near D)=unit K := s.det_eq.trans sl
  let c' := fun j=>c j+c j
  have c'n : ∀j,0≤c' j := fun j=>by unfold c'; have := hc.1 j; grind
  have sc' : sum (d+1) c' = S+S := by unfold c' S; rw [sum_add]
  have ti' : sum (d+1) c'+sum (d+1) c'≤1 := by rw [sc']; grind
  have bc' (i : Fin (d+1)) : c' i≤r^a*(η*r^(w i)) := by
    have le := cg i
    have p := OrderedRing.mul_le_mul_of_nonneg_right bc (power_nonneg hr' (w i))
    unfold c'
    grind
  have cg0 := cg 0
  rw [w0,pow_zero,mul_one] at cg0
  have gp : 0≤γ := IsPreorder.le_trans _ _ _ (hc.1 0) cg0
  have cγ (i : Fin (d+1)) : c' i≤(γ+γ)*r^(w i) := by
    unfold c'
    have := cg i
    grind
  have tail := finish_diagonal_cap w0 hr rl ep ha dd dw di ds c' c'n (γ+γ) (by grind) cγ ti'
    (fun n i=>db n i i) rc bc'
  rw [sc'] at tail
  have sw := (sweep_cap cg s).depth_weaken (by omega : a≤a+a)
  have ep' : 0≤η+η := by grind
  have b1 : inflate (η+η) (S+S+(S+S)+(γ+γ)) 4≤inflate (η+η) (b+b+b+b+(γ+γ)) 4 := by
    unfold inflate
    have t := OrderedRing.mul_le_mul_of_nonneg_left
      (show 1+(S+S+(S+S)+(γ+γ))≤1+(b+b+b+b+(γ+γ)) by grind)
      (power_nonneg (show 0≤1+(η+η) by grind) 4)
    grind
  have b2 : γ+γ≤inflate (η+η) (b+b+b+b+(γ+γ)) 4 := by
    have t := inflate_mono (m:=0) (n:=4) ep' (show 0≤b+b+b+b+(γ+γ) by grind) (by omega)
    rw [inflate_zero] at t
    grind
  exact (sw.weaken hr' b2 (by grind)).trans (tail.weaken hr' b1 (IsPreorder.le_refl _))

#print axioms CapRoute.det_eq
#print axioms small_weighted_cap_route
end SFTDimension.RankFreePrefixCapRoute
