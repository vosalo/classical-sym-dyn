import SFTDimension.FlexibleHubCoordinates
import SFTDimension.SeedScaledFrameBounds
import SFTDimension.ProtectedSeedReference

/-! Concrete rank-free analytic bounds for the common chart factors.
The only supplied mass bound concerns the finite scalar menu; every
other cost counts a fixed number of positions or is a single letter.
-/
namespace SFTDimension.HubChart.SharedPreparation
open Rectangle Rectangle.Positive SFTDimension.Supply
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open IntegralRounding (sum sum_zero sum_add sum_pick magnitude power_nonneg)
open ReturnPathMass hiding Path
open RankFreeCapNorm
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {d : Nat} {r : K} (rp : 0≤r) (r1 : r≤1)

private theorem cast_unit_eq : (fun n=>((SeriesInverse.unit Int n : Int):K))=SeriesInverse.unit K := by
  funext n; unfold SeriesInverse.unit; by_cases q : n=0 <;> simp [q,Ring.intCast_zero,Ring.intCast_one]

private theorem cast_one_monomial (k : Nat) : (fun n=>((if n=k then (1:Int) else 0):K))=fun n=>if n=k then 1 else 0 := by
  funext n; by_cases q : n=k <;> simp [q,Ring.intCast_one]

theorem copy_bound (L : CopyLayout d) : NormBound (K:=K) r 1 (sc L.C) := by
  intro n i
  by_cases old : L.old i=false
  · have eq (j : Fin d) : sc (K:=K) L.C i j=if j=L.project i then SeriesInverse.unit K else fun _=>0 := by
      funext a
      change ((L.C j i a : Int):K) = _
      unfold CopyLayout.C
      by_cases q : j=L.project i
      · simp only [old,q,and_self,if_true]
        exact congrFun cast_unit_eq a
      · simp [old,q,Ring.intCast_zero]
    have s (j : Fin d) : mass r (sc (K:=K) L.C i j) n = if j=L.project i then mass r (SeriesInverse.unit K) n else 0 := by
      rw [eq]; split <;> simp [SeriesDeterminant.mass_zero]
    simp only [s,sum_pick]
    exact SeriesDeterminant.mass_unit _ _
  · have eq (j : Fin d) : sc (K:=K) L.C i j=fun _=>0 := by
      funext a; change ((L.C j i a : Int):K)=0; simp [CopyLayout.C,old,Ring.intCast_zero]
    simp only [eq,SeriesDeterminant.mass_zero]
    rw [sum_zero _ (fun _=>rfl)]
    exact OrderedRing.zero_le_one

theorem twin_U_bound {L : CopyLayout d} (T : Twins L) : NormBound (K:=K) r 1 (sc T.U) := by
  intro n i
  have eq (j : Fin d) : sc (K:=K) T.U i j=if j=T.a ∧ T.slots i=true then SeriesInverse.unit K else fun _=>0 := by
    funext a
    change ((T.U j i a : Int):K)=_
    unfold Twins.U
    by_cases q : j=T.a∧T.slots i=true
    · rw [if_pos q,if_pos q]; exact congrFun cast_unit_eq a
    · rw [if_neg q,if_neg q,Ring.intCast_zero]
  by_cases e : T.slots i=true
  · have s (j : Fin d) : mass r (sc (K:=K) T.U i j) n=if j=T.a then mass r (SeriesInverse.unit K) n else 0 := by
      rw [eq]; simp only [e,and_true]; split <;> simp [SeriesDeterminant.mass_zero]
    simp only [s,sum_pick]; exact SeriesDeterminant.mass_unit _ _
  · have s (j : Fin d) : mass r (sc (K:=K) T.U i j) n=0 := by rw [eq]; simp [e,SeriesDeterminant.mass_zero]
    simp only [s,sum_zero _ (fun _=>rfl)]; exact OrderedRing.zero_le_one

theorem twin_V_bound {L : CopyLayout d} (T : Twins L) (b : K) (bp : 0≤b)
    (slots : sum d (fun j=>if T.slots j=true then (1:K) else 0)≤b) : NormBound (K:=K) r b (sc T.V) := by
  intro n i
  have eq (j : Fin d) : sc (K:=K) T.V i j=if T.slots j=true ∧ i=T.b then SeriesInverse.unit K else fun _=>0 := by
    funext a
    change ((T.V j i a : Int):K)=_
    unfold Twins.V
    by_cases q : T.slots j=true∧i=T.b
    · rw [if_pos q,if_pos q]; exact congrFun cast_unit_eq a
    · rw [if_neg q,if_neg q,Ring.intCast_zero]
  by_cases e : i=T.b
  · apply IsPreorder.le_trans _ _ _ (sum_mono (g:=fun j=>if T.slots j=true then (1:K) else 0) (fun j=>?_)) slots
    rw [eq]; simp only [e,and_true]; split
    · exact SeriesDeterminant.mass_unit _ _
    · rw [SeriesDeterminant.mass_zero]; exact IsPreorder.le_refl _
  · have s (j : Fin d) : mass r (sc (K:=K) T.V i j) n=0 := by rw [eq]; simp [e,SeriesDeterminant.mass_zero]
    simp only [s,sum_zero _ (fun _=>rfl)]; exact bp

include rp r1 in
theorem bridge_bound (a : Edge d) : NormBound (K:=K) r 1 (sc (bridgeMatrix a)) := by
  intro n i
  by_cases e : i=a.dst
  · have eq (j : Fin d) : sc (K:=K) (bridgeMatrix a) i j=if j=a.src then (fun k=>if k=a.extra+1 then 1 else 0) else fun _=>0 := by
      funext k
      change ((bridgeMatrix a j i k : Int):K)=_
      unfold bridgeMatrix sparse
      by_cases q : j=a.src
      · rw [if_pos ⟨q,e⟩,if_pos q]; by_cases t : k=a.extra+1 <;> simp [t,Ring.intCast_one,Ring.intCast_zero]
      · rw [if_neg (fun h=>q h.1),if_neg q,Ring.intCast_zero]
    have s (j : Fin d) : mass r (sc (K:=K) (bridgeMatrix a) i j) n=if j=a.src then mass r (fun k=>if k=a.extra+1 then (1:K) else 0) n else 0 := by
      rw [eq]; split <;> simp [SeriesDeterminant.mass_zero]
    simp only [s,sum_pick]
    exact IsPreorder.le_trans _ _ _ (mass_one_monomial rp _ _) (power_le_one rp r1 _)
  · have eq (j : Fin d) : sc (K:=K) (bridgeMatrix a) i j=fun _=>0 := by
      funext k; change ((bridgeMatrix a j i k : Int):K)=0
      unfold bridgeMatrix sparse
      rw [if_neg (fun h=>e h.2),Ring.intCast_zero]
    simp only [eq,SeriesDeterminant.mass_zero,sum_zero _ (fun _=>rfl)]
    exact OrderedRing.zero_le_one

/-- Actual supplier menu stream; its cost is determined before rank. -/
def supplierSeries (P : Plan d) : Nat→K := fun n=>match n with
  | 0 => 0
  | k+1 => (P.supplierAmount k : K)

include rp r1 in
/-- The transposed D matrix has bounded row mass: one distributor
entry for ordinary targets, and only the finite menu plus fixed
support payments for the hub. The retained hub row is not counted. -/
theorem moved_bound (P : Plan d) (A : Counts d) (b c : K)
    (bp : 0≤b) (cp : 0≤c) (menu : ∀n,mass r (supplierSeries (K:=K) P) n≤b)
    (twins : sum d (fun j=>if P.L.old j=false ∧ j≠P.s ∧ j≠P.r then (1:K) else 0)≤c) :
    NormBound (K:=K) r (b+1+c) (sc (P.L.D (adjacency (P.assign A)))) := by
  let M : AnalyticMatrix.M K d := sc (P.L.D (adjacency (P.assign A)))
  have old_zero (i j : Fin d) (g : P.L.old j=true) : M i j=fun _=>0 := by
    funext a
    change ((P.L.D (adjacency (P.assign A)) j i a : Int):K)=0
    simp [CopyLayout.D,g,Ring.intCast_zero]
  have new_entry (i j : Fin d) (g : P.L.old j=false) : M i j=fun a=>match a with
      | 0=>0
      | k+1=>(P.moved ⟨j,i,k⟩ : K) := by
    funext a
    change ((P.L.D (adjacency (P.assign A)) j i a : Int):K)=_
    cases a with
    | zero=>simp [CopyLayout.D,g,adjacency,Ring.intCast_zero]
    | succ k=>simp [CopyLayout.D,g,adjacency,Plan.assign]
  have monomial_of_extra (l : Nat) : (fun a : Nat=>match a with | 0=>0 | k+1=>(if k=l then (1:K) else 0))=fun a=>if a=l+1 then (1:K) else 0 := by
    funext a; cases a <;> simp
  intro n i
  change sum d (fun j=>mass r (M i j) n)≤_
  by_cases io : i=P.hub
  · subst i
    have bound (j : Fin d) : mass r (M P.hub j) n≤
        (if j=P.s then b else 0)+(if j=P.r then (1:K) else 0)+
          (if P.L.old j=false ∧ j≠P.s ∧ j≠P.r then (1:K) else 0) := by
      by_cases hs : j=P.s
      · subst j
        have eq : M P.hub P.s=supplierSeries P := by
          rw [new_entry _ _ P.s_new]
          funext a; cases a with
          | zero=>rfl
          | succ k=>change (P.moved ⟨P.s,P.hub,k⟩ :K)=_
                    rw [P.moved_supplier,if_pos rfl]; rfl
        rw [eq]; simpa [P.distinct,add_zero,AddCommMonoid.zero_add] using menu n
      · by_cases hr : j=P.r
        · subst j
          have eq : M P.hub P.r=fun a=>if a=P.distributorSeed+1 then 1 else 0 := by
            rw [new_entry _ _ P.r_new,←monomial_of_extra]
            funext a; cases a with
            | zero=>rfl
            | succ k=>
              change (P.moved ⟨P.r,P.hub,k⟩ :K)=_
              rw [P.moved_distributor _ _ P.hub_old,if_pos rfl]
              by_cases t : k=P.distributorSeed <;> simp [t,Ring.intCast_one,Ring.intCast_zero]
          rw [eq]
          simpa [hs,add_zero,AddCommMonoid.zero_add] using IsPreorder.le_trans _ _ _ (mass_one_monomial rp (P.distributorSeed+1) n) (power_le_one rp r1 _)
        · cases g : P.L.old j
          · have eq : M P.hub j=fun a=>if a=P.twinSeed+1 then 1 else 0 := by
              rw [new_entry _ _ g,←monomial_of_extra]
              funext a; cases a with
              | zero=>rfl
              | succ k=>
                change (P.moved ⟨j,P.hub,k⟩ :K)=_
                rw [P.moved_twin _ _ _ g hs hr]
                by_cases t : k=P.twinSeed <;> simp [t,Ring.intCast_one,Ring.intCast_zero]
            rw [eq]
            simpa [g,hs,hr,add_zero,AddCommMonoid.zero_add] using IsPreorder.le_trans _ _ _ (mass_one_monomial rp (P.twinSeed+1) n) (power_le_one rp r1 _)
          · rw [old_zero _ _ g,SeriesDeterminant.mass_zero]; simp [hs,hr,add_zero]; exact IsPreorder.le_refl _
    refine IsPreorder.le_trans _ _ _ (sum_mono bound) ?_
    rw [sum_add,sum_add,sum_pick,sum_pick]
    exact OrderedAdd.add_le_add (IsPreorder.le_refl _) twins
  · by_cases iold : P.L.old i=true
    · have bound (j : Fin d) : mass r (M i j) n≤if j=P.r then (1:K) else 0 := by
        by_cases hr : j=P.r
        · subst j
          have eq : M i P.r=fun a=>if a=P.entrance i+1 then 1 else 0 := by
            rw [new_entry _ _ P.r_new,←monomial_of_extra]
            funext a; cases a with
            | zero=>rfl
            | succ k=>
              change (P.moved ⟨P.r,i,k⟩ :K)=_
              rw [P.moved_distributor _ _ iold,if_neg io]
              by_cases t : k=P.entrance i <;> simp [t,Ring.intCast_one,Ring.intCast_zero]
          rw [eq,if_pos rfl]
          exact IsPreorder.le_trans _ _ _ (mass_one_monomial rp _ _) (power_le_one rp r1 _)
        · have eq : M i j=fun _=>0 := by
            cases g : P.L.old j
            · rw [new_entry _ _ g]
              funext a; cases a with
              | zero=>rfl
              | succ k=>
                change (P.moved ⟨j,i,k⟩ :K)=0
                by_cases hs : j=P.s
                · subst j; rw [P.moved_supplier,if_neg io,Ring.intCast_zero]
                · rw [P.moved_twin _ _ _ g hs hr,if_neg (fun h=>io h.1),Ring.intCast_zero]
            · exact old_zero _ _ g
          rw [eq,SeriesDeterminant.mass_zero,if_neg hr]; exact IsPreorder.le_refl _
      apply IsPreorder.le_trans _ _ _ (sum_mono bound)
      rw [sum_pick]; grind
    · have e : P.L.old i=false := by cases g:P.L.old i <;> simp_all
      have eq (j : Fin d) : M i j=fun _=>0 := by
        cases g : P.L.old j
        · rw [new_entry _ _ g]
          funext a; cases a with
          | zero=>rfl
          | succ k=>change (P.moved ⟨j,i,k⟩ :K)=0
                    rw [P.moved_newTarget e,Ring.intCast_zero]
        · exact old_zero _ _ g
      simp only [eq,SeriesDeterminant.mass_zero,sum_zero _ (fun _=>rfl)]
      have := OrderedRing.zero_le_one (R:=K)
      grind

private theorem indicator_cast (d : Nat) (Q : Fin d→Prop) [DecidablePred Q] :
    sum d (fun j=>if Q j then (1:K) else 0)=((sum d (fun j=>if Q j then (1:Int) else 0):Int):K) := by
  rw [cast_sum_int]
  apply congrArg (sum d);funext j
  by_cases q:Q j <;> simp [q,Ring.intCast_one,Ring.intCast_zero]

namespace Flexible
variable {n : Nat} (o : Fin n) (k : Nat)

private theorem scalar_sum_tail (d a : Nat) :
    sum d (fun i=>if a≤i.val then (1:K) else 0)=((d-a:Nat):K) := by
  induction d with
  | zero=>simp [IntegralRounding.sum,Semiring.natCast_zero]
  | succ d ih=>
    rw [IntegralRounding.sum]
    change sum d (fun i=>if a≤i.val then (1:K) else 0)+(if a≤d then 1 else 0)=((d+1-a:Nat):K)
    rw [ih]
    by_cases q:a≤d
    · rw [if_pos q,show d+1-a=d-a+1 by omega,Semiring.natCast_add,Semiring.natCast_one]
    · rw [if_neg q,show d-a=0 by omega,show d+1-a=0 by omega]; simp [add_zero]

theorem slot_count : sum (rank (n:=n) k) (fun j=>if (T o k).slots j=true then (1:K) else 0)=(k:K) := by
  have t (j : Fin (rank (n:=n) k)) : (T o k).slots j=true ↔ n+4≤j.val := by simp [T]
  simp only [t,scalar_sum_tail]
  change ((n+4+k-(n+4):Nat):K)=_
  rw [show n+4+k-(n+4)=k by omega]

theorem twin_count (M : Fin 4→Fin n) (inj : Function.Injective M) (ne : ∀j,M j≠o)
    (F : Family) (link ds ts hs : Nat) (entrance seed : Fin n→Nat) :
    let P:=plan o k M inj ne F link ds ts hs entrance seed
    sum (rank (n:=n) k) (fun j=>if P.L.old j=false ∧ j≠P.s ∧ j≠P.r then (1:K) else 0)=((k+2:Nat):K) := by
  intro P
  change sum (rank (n:=n) k) (fun i=>if decide (i.val<n)=false ∧ i≠Canonical.supplier n k ∧ i≠Canonical.distributor n k then (1:K) else 0)=_
  have t (i : Fin (rank (n:=n) k)) : (decide (i.val<n)=false ∧ i≠Canonical.supplier n k ∧ i≠Canonical.distributor n k)↔n+2≤i.val := by
    constructor
    · intro ⟨h,hs,hr⟩
      have x : ¬ i.val<n := by simpa using h
      have y : i.val≠n := fun z=>hs (Fin.ext z)
      have z : i.val≠n+1 := fun z=>hr (Fin.ext z)
      omega
    · intro h
      refine ⟨by simp; omega,?_,?_⟩
      · intro e; have q := congrArg Fin.val e; change i.val=n at q; omega
      · intro e; have q := congrArg Fin.val e; change i.val=n+1 at q; omega
  simp only [t,scalar_sum_tail]
  change ((n+4+k-(n+2):Nat):K)=_
  rw [show n+4+k-(n+2)=k+2 by omega]

include rp r1 in
/-- All four real chart factors and their inverses have a common bound
selected from the menu mass and the fixed spare count, before rank. -/
theorem ordinaryChart_bounds (M : Fin 4→Fin n) (inj : Function.Injective M) (ne : ∀j,M j≠o)
    (F : Family) (link ds ts hs : Nat) (entrance seed : Fin n→Nat) (A : Counts (rank (n:=n) k))
    (b : K) (bp : 0≤b) (menu : ∀q,mass r (supplierSeries (K:=K) (plan o k M inj ne F link ds ts hs entrance seed)) q≤b)
    (budget : (plan o k M inj ne F link ds ts hs entrance seed).Budget A) :
    let P := plan o k M inj ne F link ds ts hs entrance seed
    let H := P.chart budget
    let z := b+1+((k+2:Nat):K)
    let C := ((1+z)*(1+z))*((1+z)*(1+z))
    NormBound r C (sc H.Pleft) ∧ NormBound r C (sc H.PleftInv) ∧
      NormBound r C (sc H.Pright) ∧ NormBound r C (sc H.PrightInv) := by
  intro P H z C
  have p : (0:K)≤(k:K) := OrderedRing.natCast_nonneg
  have p' : (0:K)≤((k+2:Nat):K) := OrderedRing.natCast_nonneg
  have z1 : (1:K)≤z := by dsimp [z]; grind
  have zk : (k:K)≤z := by
    dsimp [z]; rw [Semiring.natCast_add]
    have t : (0:K)≤((2:Nat):K) := OrderedRing.natCast_nonneg
    have e : (0:K)≤1 := OrderedRing.zero_le_one
    grind
  have slots := slot_count (K:=K) o k
  change sum (rank (n:=n) k) (fun j=>if P.T.slots j=true then (1:K) else 0)=(k:K) at slots
  have twins := twin_count (K:=K) o k M inj ne F link ds ts hs entrance seed
  change sum (rank (n:=n) k) (fun j=>if P.L.old j=false ∧ j≠P.s ∧ j≠P.r then (1:K) else 0)=((k+2:Nat):K) at twins
  have c := copy_bound (K:=K) (r:=r) P.L
  have u := twin_U_bound (K:=K) (r:=r) P.T
  have v := twin_V_bound (K:=K) (r:=r) P.T (k:K) p (by rw [slots]; exact IsPreorder.le_refl _)
  have d := moved_bound rp r1 P A b ((k+2:Nat):K) bp p' menu (by rw [twins]; exact IsPreorder.le_refl _)
  have bm := bridge_bound rp r1 H.bridge
  exact H.ordinaryChart_of_factors rp (IsPreorder.le_trans _ _ _ OrderedRing.zero_le_one z1)
    (norm_mono c z1) d (norm_mono u z1) (norm_mono v zk) (norm_mono bm z1)

#print axioms ordinaryChart_bounds
end Flexible
#print axioms moved_bound
#print axioms copy_bound
#print axioms twin_U_bound
#print axioms twin_V_bound
#print axioms bridge_bound
end SFTDimension.HubChart.SharedPreparation
