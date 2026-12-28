import SFTDimension.WeightedLoopCorrection
import SFTDimension.PaidPortTransport

/-! A fan of polynomial roots can be traversed with the maximum entry
cap rather than the sum of its root caps. Distinct slots are essential. -/
namespace SFTDimension.PortFanWalk
open Lean.Grind Semiring Std AnalyticMatrix AnalyticSpare AnalyticRoots
open SeriesInverse SeriesDeterminant AnalyticSpareBounds WeightFilteredAlgebra
open RankFreeDiscountNorm RankFreeEntryDet RankFreeCapNorm WeightedNormalEndpoint
open WeightedSmallControl WeightedLoopCorrection RankFreePrefixCapRoute
open LayerSymbol LayerSymbol.Laws LoopTracking LoopShortening
open IntegralRounding (sum sum_zero sum_pick magnitude power_nonneg)
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
 {d a : Nat} {r : {x : K // 0≤x}} {w : Fin d→Nat} {γ : K}

def RootRegion (i j : Fin d) (ne : i≠j) (γ : K) (w : Fin d→Nat)
    (u : AnalyticMatrix.Unit K d r) : Prop :=
  ∃ (x : Nat→K), ∃ (b : RootBound r x), u=rootUnit i j ne x b ∧
     ∀ n,mass r.val x n≤γ*r.val^(w j)

theorem atom_shape_walk (gp : 0≤γ) (i j : Fin d) (ne : i≠j)
    {x y : Nat→K} (q : Cheap (a+w j) r.val (γ*r.val^(w j)) x) {N : Nat}
    (p : AtomPath x (a+w j) N y) :
    ∀ c : RootBound r y, Walk (WeightedAtom a w) (RootRegion i j ne γ w) 1 (rootUnit i j ne y c) := by
  induction p with
  | start =>
    intro c
    rw [root_zero]
    exact .stay ⟨_,c,(root_zero i j ne c).symm,fun n=>by
      rw [SeriesDeterminant.mass_zero]; exact OrderedRing.mul_nonneg gp (power_nonneg r.property _)⟩
  | @step y py k lo hi sg dom ih =>
    intro c
    let byy : RootBound r y := ⟨γ*r.val^(w j),OrderedRing.mul_nonneg gp (power_nonneg r.property _),
      AtomPath.mass_bound py q⟩
    let u : AnalyticMatrix.Unit K d r := rootUnit i j ne y byy
    have path : Walk (WeightedAtom a w) (RootRegion i j ne γ w) 1 u := ih byy
    have eq : u * atomUnit i j ne k sg =
        rootUnit i j ne (fun n=>y n+SeriesDeterminant.atom k sg n) c :=
      root_sum i j ne y _ byy (atom_bound k sg) c
    rw [←eq]
    refine path.trans (.move path.end_ok ⟨i,j,ne,k,lo,sg,rfl⟩ ?_)
    exact ⟨_,c,eq,fun n=>
      IsPreorder.le_trans _ _ _ (mass_dominated r.property dom n) (q.2.2 n)⟩

theorem root_shape_walk (gp : 0≤γ) (i j : Fin d) (ne : i≠j)
    (x : Nat→K) (q : Cheap (a+w j) r.val (γ*r.val^(w j)) x)
    (fx : FiniteLabel x) (b : RootBound r x) :
    Walk (WeightedAtom a w) (RootRegion i j ne γ w) 1 (rootUnit i j ne x b) := by
  obtain ⟨N,hN⟩ := fx
  exact atom_shape_walk gp i j ne q (atomize (N:=N) q.1 q.2.1 hN) b

theorem col_shape_discount (gp : 0≤γ) {s : Fin d} (x : Fin d→Nat→K)
    {u : AnalyticMatrix.Unit K d r} (eq : u.f=add I (columnDelta s x))
    (xs : x s=fun _=>0) (cap : ∀ i n,mass r.val (x i) n≤γ*r.val^(w s)) :
    SymDiscount γ w u := by
  have inv : u.g=add I (columnDelta s (fun i n=> -x i n)) := by
    have h : compose u.f (add I (columnDelta s (fun i n=> -x i n)))=AnalyticMatrix.I := by
      rw [eq,col_sum s _ _ (by funext n; rw [xs]; grind)]
      funext i j n
      simp only [add,columnDelta]
      split <;> grind
    calc
      u.g = compose u.g I := (right_id _).symm
      _ = compose u.g (compose u.f (add I (columnDelta s (fun i n=> -x i n)))) := by rw [h]
      _ = add I (columnDelta s (fun i n=> -x i n)) := by rw [←mul_assocM,u.left,left_id]
  have helper (z : Fin d→Nat→K) (cz : ∀ i n,mass r.val (z i) n≤γ*r.val^(w s)) :
      Discount r.val γ w (sub (add I (columnDelta s z)) I) := by
    rw [show sub (add I (columnDelta s z)) I=columnDelta s z by
      funext i j n; simp only [sub,add,neg];grind]
    intro n i j
    by_cases h : j=s
    · subst j; rw [show columnDelta s z i s=z i by funext l; simp [columnDelta]]; exact cz i n
    · rw [show columnDelta s z i j=(fun _=>0) by funext l; simp [columnDelta,h],
        SeriesDeterminant.mass_zero]
      exact OrderedRing.mul_nonneg gp (power_nonneg r.property _)
  rw [SymDiscount,eq,inv]
  exact ⟨helper x cap,helper _ (fun i n=>by rw [RankFreeEntryDet.mass_neg]; exact cap i n)⟩

theorem row_shape_discount (gp : 0≤γ) {s : Fin d} (x : Fin d→Nat→K)
    {u : AnalyticMatrix.Unit K d r} (eq : u.f=add I (rowDelta s x))
    (xs : x s=fun _=>0) (cap : ∀ i n,mass r.val (x i) n≤γ*r.val^(w i)) :
    SymDiscount γ w u := by
  have inv : u.g=add I (rowDelta s (fun i n=> -x i n)) := by
    have h : compose u.f (add I (rowDelta s (fun i n=> -x i n)))=AnalyticMatrix.I := by
      rw [eq,row_sum s _ _ xs]
      funext i j n
      simp only [add,rowDelta]
      split <;> grind
    calc
      u.g = compose u.g I := (right_id _).symm
      _ = compose u.g (compose u.f (add I (rowDelta s (fun i n=> -x i n)))) := by rw [h]
      _ = add I (rowDelta s (fun i n=> -x i n)) := by rw [←mul_assocM,u.left,left_id]
  have helper (z : Fin d→Nat→K) (cz : ∀ i n,mass r.val (z i) n≤γ*r.val^(w i)) :
      Discount r.val γ w (sub (add I (rowDelta s z)) I) := by
    rw [show sub (add I (rowDelta s z)) I=rowDelta s z by
      funext i j n; simp only [sub,add,neg];grind]
    intro n i j
    by_cases h : i=s
    · subst i; rw [show rowDelta s z s j=z j by funext l; simp [rowDelta]]; exact cz j n
    · rw [show rowDelta s z i j=(fun _=>0) by funext l; simp [rowDelta,h],
        SeriesDeterminant.mass_zero]
      exact OrderedRing.mul_nonneg gp (power_nonneg r.property _)
  rw [SymDiscount,eq,inv]
  exact ⟨helper x cap,helper _ (fun i n=>by rw [RankFreeEntryDet.mass_neg]; exact cap i n)⟩
 

/-- A whole row fan uses a single uniform cap, even with arbitrarily
many coordinates and arbitrary finite integral labels. -/
theorem row_fan_walk (gp : 0≤γ) (s : Fin d)
    (x : Fin d→Nat→K) (b : ∀ i,RootBound r (x i)) (hx : x s=fun _=>0)
    (q : ∀ i,Cheap (a+w i) r.val (γ*r.val^(w i)) (x i))
    (fx : ∀ i,FiniteLabel (x i)) (l : List (Fin d)) (nd : l.Nodup) :
    Walk (WeightedAtom a w) (SymDiscount γ w) 1 (rowList s x b l) := by
  induction l with
  | nil => exact .stay (sym_one γ gp w)
  | cons i l ih =>
    obtain ⟨ni,nd'⟩ := List.nodup_cons.mp nd
    let V := rowList s x b l
    have v := ih nd'
    change Walk _ _ 1 (rowTerm s i x b * V)
    by_cases ne : i=s
    · rw [rowTerm,dif_pos ne,Laws.one_mul]
      exact v
    · rw [rowTerm,dif_neg ne]
      have path := root_shape_walk gp s i (Ne.symm ne) (x i) (q i) (fx i) (b i)
      have t := path.translate (Q:=SymDiscount γ w) V (fun u hu=>by
        obtain ⟨y,c,e,cy⟩ := hu
        let z := fun k => if k=i then y else x k
        have zs : z s=fun _=>0 := by unfold z; rw [if_neg (Ne.symm ne),hx]
        have eV : V.f=add I (rowDelta s (selected l z)) := by
          unfold V
          rw [rowList_matrix s x b hx l nd']
          congr 2
          funext k n
          by_cases h : k=i
          · subst k; simp [selected,ni]
          · simp [selected,z,h]
        have eU : u.f=add I (rowDelta s (selected [i] z)) := by
          rw [e]
          let bz : ∀ k,RootBound r (z k) := fun k=>by
            by_cases h : k=i
            · simpa [z,h] using c
            · simpa [z,h] using b k
          have eq : rootUnit s i (Ne.symm ne) y c=rowTerm s i z bz := by
            rw [rowTerm,dif_neg ne]
            apply AnalyticMatrix.Unit.ext
            simp only [z,if_pos rfl]
          rw [eq,rowTerm_matrix s i z bz zs]
        have comm : V*u=u*V := by
          apply AnalyticMatrix.Unit.ext
          change compose V.f u.f=compose u.f V.f
          rw [eV,eU,row_sum s _ _ (selected_zero s l z zs),
            row_sum s _ _ (selected_zero s [i] z zs)]
          congr 2; funext k n; grind
        rw [comm]
        apply row_shape_discount gp (selected (i::l) z)
        · change compose u.f V.f=_
          rw [eU,eV,row_sum s _ _ (selected_zero s [i] z zs),selected_cons ni]
        · exact selected_zero s _ z zs
        · intro k n
          by_cases h : k∈i::l
          · rw [show selected (i::l) z k=z k by funext l; simp [selected,h]]
            by_cases eq : k=i
            · subst k; simpa [z] using cy n
            · simpa [z,eq] using (q k).2.2 n
          · rw [show selected (i::l) z k=(fun _=>0) by funext n; simp [selected,h],
              SeriesDeterminant.mass_zero]
            exact OrderedRing.mul_nonneg gp (power_nonneg r.property _))
      rw [Laws.mul_one] at t
      have comm : V*rootUnit s i (Ne.symm ne) (x i) (b i)=rootUnit s i (Ne.symm ne) (x i) (b i)*V := by
        apply AnalyticMatrix.Unit.ext
        have e : (rootUnit s i (Ne.symm ne) (x i) (b i)).f=add I (rowDelta s (selected [i] x)) := by
          rw [←rowTerm_matrix s i x b hx,rowTerm,dif_neg ne]
        change compose V.f (rootUnit s i (Ne.symm ne) (x i) (b i)).f =
          compose (rootUnit s i (Ne.symm ne) (x i) (b i)).f V.f
        rw [e,show V.f=_ from rowList_matrix s x b hx l nd',
          row_sum s _ _ (selected_zero s l x hx),
          row_sum s _ _ (selected_zero s [i] x hx)]
        congr 2; funext k n; grind
      rw [comm] at t
      exact v.trans t
/-- A whole column fan uses a single uniform cap, even with arbitrarily
many coordinates and arbitrary finite integral labels. -/
theorem col_fan_walk (gp : 0≤γ) (s : Fin d)
    (x : Fin d→Nat→K) (b : ∀ i,RootBound r (x i)) (hx : x s=fun _=>0)
    (q : ∀ i,Cheap (a+w s) r.val (γ*r.val^(w s)) (x i))
    (fx : ∀ i,FiniteLabel (x i)) (l : List (Fin d)) (nd : l.Nodup) :
    Walk (WeightedAtom a w) (SymDiscount γ w) 1 (colList s x b l) := by
  induction l with
  | nil => exact .stay (sym_one γ gp w)
  | cons i l ih =>
    obtain ⟨ni,nd'⟩ := List.nodup_cons.mp nd
    let V := colList s x b l
    have v := ih nd'
    change Walk _ _ 1 (colTerm s i x b * V)
    by_cases ne : i=s
    · rw [colTerm,dif_pos ne,Laws.one_mul]
      exact v
    · rw [colTerm,dif_neg ne]
      have path := root_shape_walk gp i s ne (x i) (q i) (fx i) (b i)
      have t := path.translate (Q:=SymDiscount γ w) V (fun u hu=>by
        obtain ⟨y,c,e,cy⟩ := hu
        let z := fun k => if k=i then y else x k
        have zs : z s=fun _=>0 := by unfold z; rw [if_neg (Ne.symm ne),hx]
        have eV : V.f=add I (columnDelta s (selected l z)) := by
          unfold V
          rw [colList_matrix s x b hx l nd']
          congr 2
          funext k n
          by_cases h : k=i
          · subst k; simp [selected,ni]
          · simp [selected,z,h]
        have eU : u.f=add I (columnDelta s (selected [i] z)) := by
          rw [e]
          let bz : ∀ k,RootBound r (z k) := fun k=>by
            by_cases h : k=i
            · simpa [z,h] using c
            · simpa [z,h] using b k
          have eq : rootUnit i s ne y c=colTerm s i z bz := by
            rw [colTerm,dif_neg ne]
            apply AnalyticMatrix.Unit.ext
            simp only [z,if_pos rfl]
          rw [eq,colTerm_matrix s i z bz zs]
        have comm : V*u=u*V := by
          apply AnalyticMatrix.Unit.ext
          change compose V.f u.f=compose u.f V.f
          rw [eV,eU,col_sum s _ _ (selected_zero s [i] z zs),
            col_sum s _ _ (selected_zero s l z zs)]
          congr 2; funext k n; grind
        rw [comm]
        apply col_shape_discount gp (selected (i::l) z)
        · change compose u.f V.f=_
          rw [eU,eV,col_sum s _ _ (selected_zero s l z zs),selected_cons ni]
        · exact selected_zero s _ z zs
        · intro k n
          by_cases h : k∈i::l
          · rw [show selected (i::l) z k=z k by funext l; simp [selected,h]]
            by_cases eq : k=i
            · subst k; simpa [z] using cy n
            · simpa [z,eq] using (q k).2.2 n
          · rw [show selected (i::l) z k=(fun _=>0) by funext n; simp [selected,h],
              SeriesDeterminant.mass_zero]
            exact OrderedRing.mul_nonneg gp (power_nonneg r.property _))
      rw [Laws.mul_one] at t
      have comm : V*rootUnit i s ne (x i) (b i)=rootUnit i s ne (x i) (b i)*V := by
        apply AnalyticMatrix.Unit.ext
        have e : (rootUnit i s ne (x i) (b i)).f=add I (columnDelta s (selected [i] x)) := by
          rw [←colTerm_matrix s i x b hx,colTerm,dif_neg ne]
        change compose V.f (rootUnit i s ne (x i) (b i)).f =
          compose (rootUnit i s ne (x i) (b i)).f V.f
        rw [e,show V.f=_ from colList_matrix s x b hx l nd',
          col_sum s _ _ (selected_zero s [i] x hx),
          col_sum s _ _ (selected_zero s l x hx)]
        congr 2; funext k n; grind
      rw [comm] at t
      exact v.trans t

#print axioms row_fan_walk
#print axioms col_fan_walk
end SFTDimension.PortFanWalk
