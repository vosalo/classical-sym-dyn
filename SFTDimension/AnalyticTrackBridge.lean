import SFTDimension.AnalyticSpareBounds
import SFTDimension.LoopCommutator
import SFTDimension.AnalyticRounding

/-!
# Concrete first-spare aligned root expansions

A root conjugate is factored through one reserved coordinate. Its scalar
factors are projections of actual matrix units. Hence the projection
continuity needed by LoopCommutator is an estimate on matrix entries,
not a continuity assumption about a selected elimination word.
-/
namespace SFTDimension.AnalyticTrackBridge
open Lean.Grind Semiring Std SeriesInverse SeriesDeterminant AnalyticMatrix AnalyticRoots AnalyticSpare
open AnalyticSpareBounds
open LoopTracking LoopTracking.Commutator LoopShortening LayerSymbol LayerSymbol.Laws
attribute [local instance] Semiring.natCast Ring.intCast
variable {K : Type} [CommRing K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {d : Nat} {r : {x : K // 0≤x}}

abbrev U := AnalyticMatrix.Unit K d r

theorem entry_bound (x : U (d:=d) (r:=r)) (i j : Fin d) : RootBound r (x.f i j) := by
  obtain ⟨b,hb,hf,_⟩ := x.bounded
  exact ⟨b,hb,fun n => norm_entry hf n i j⟩

/-- Scalar roots from the off-diagonal entries of a matrix unit. -/
def projectRoot (i j : Fin d) (ne : i≠j) (x : U (d:=d) (r:=r)) : U (d:=d) (r:=r) :=
  rootUnit i j ne (x.f i j) (entry_bound x i j)

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] in
theorem sparse_sub (i j : Fin d) (x y : Nat → K) :
    sub (shear i j x) (shear i j y) = sparse i j (fun n => x n + -y n) := by
  funext u v n
  unfold sub shear add neg sparse
  split <;> grind

/-- Off-diagonal projection is continuous, including control of the
inverse projection, which has the negative scalar label. -/
theorem projectRoot_lim (i j : Fin d) (ne : i≠j) {f : Nat → U (d:=d) (r:=r)} {x : U (d:=d) (r:=r)}
    (lim : UnitApproaches f x) : UnitApproaches (fun n => projectRoot i j ne (f n)) (projectRoot i j ne x) := by
  constructor
  · intro ε hp C hc
    apply (lim.1 ε hp C hc).imp
    rintro n ⟨a,ha,hn,le⟩
    refine ⟨a,ha,?_,le⟩
    change NormBound r.val a (sub (shear i j ((f n).f i j)) (shear i j (x.f i j)))
    rw [sparse_sub]
    exact sparse_norm i j _ ha (fun k => norm_entry hn k i j)
  · intro ε hp C hc
    apply (lim.1 ε hp C hc).imp
    rintro n ⟨a,ha,hn,le⟩
    refine ⟨a,ha,?_,le⟩
    change NormBound r.val a (sub (shear i j (fun k => -(f n).f i j k))
      (shear i j (fun k => -x.f i j k)))
    rw [sparse_sub]
    have eq : (fun k => -(f n).f i j k + - -x.f i j k) =
        (fun k => -(sub (f n).f x.f i j k)) := by
      funext k; unfold sub add neg; grind
    rw [eq]
    exact sparse_norm i j _ ha (fun k => by
      have e : weight r.val (fun q => -(sub (f n).f x.f i j q)) =
          weight r.val (sub (f n).f x.f i j) := by
        funext q; unfold weight; rw [mag_neg]
      unfold mass; rw [e]; exact norm_entry hn k i j)

section Group
variable {G : Type} [Mul G] [One G] [Inv G] [Laws G]
  {C : Control G} {poly root : G → Prop}

omit [Laws G] in
/-- Matching each fixed factor in a finite list gives the aligned pair
of whole products. -/
theorem aligned_products {I : Type} (f g : I → Nat → G) (l : List I)
    (h : ∀ i ∈ l, Match C poly root (f i,g i)) :
    Aligned C poly root (prod f l) (prod g l) := by
  refine ⟨l.map (fun i => (f i,g i)),?_,?_⟩
  · intro z hz
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
    exact h i hi
  · refine ⟨0,fun N _ => ?_⟩
    change prod Prod.fst (l.map (fun i => (f i,g i))) N = prod f l N ∧ _
    rw [prod_map,prod_map]
    exact ⟨rfl,rfl⟩

omit [Laws G] in
theorem aligned_congr {f g x y : Nat → G} (h : Aligned C poly root f g)
    (e : Late (fun N => f N=x N ∧ g N=y N)) :
    Aligned C poly root x y := by
  obtain ⟨l,m,t⟩ := h
  exact ⟨l,m,(t.both e).imp (fun _ z => ⟨z.1.1.trans z.2.1,z.1.2.trans z.2.2⟩)⟩

end Group

def colProject (s i : Fin d) (x : U (d:=d) (r:=r)) : U (d:=d) (r:=r) :=
  if ne : i=s then 1 else projectRoot i s ne x

def rowProject (s i : Fin d) (x : U (d:=d) (r:=r)) : U (d:=d) (r:=r) :=
  if ne : i=s then 1 else projectRoot s i (Ne.symm ne) x

theorem colProject_lim (s i : Fin d) {f : Nat → U (d:=d) (r:=r)} {x : U (d:=d) (r:=r)}
    (lim : UnitApproaches f x) : UnitApproaches (fun n => colProject s i (f n)) (colProject s i x) := by
  by_cases e : i=s
  · simp only [colProject,dif_pos e]
    exact ⟨Approaches.constant r.val _,Approaches.constant r.val _⟩
  · simp only [colProject,dif_neg e]
    exact projectRoot_lim i s e lim

theorem rowProject_lim (s i : Fin d) {f : Nat → U (d:=d) (r:=r)} {x : U (d:=d) (r:=r)}
    (lim : UnitApproaches f x) : UnitApproaches (fun n => rowProject s i (f n)) (rowProject s i x) := by
  by_cases e : i=s
  · simp only [rowProject,dif_pos e]
    exact ⟨Approaches.constant r.val _,Approaches.constant r.val _⟩
  · simp only [rowProject,dif_neg e]
    exact projectRoot_lim s i (Ne.symm e) lim

theorem colProject_term (s i : Fin d) (x : U (d:=d) (r:=r)) (v : Fin d → Nat → K)
    (b : ∀ i, RootBound r (v i)) (hx : x.f=add AnalyticMatrix.I (columnDelta s v)) :
    colProject s i x=colTerm s i v b := by
  by_cases e : i=s
  · simp only [colProject,colTerm,dif_pos e]
  · simp only [colProject,colTerm,dif_neg e]
    have eq : x.f i s=v i := by
      rw [hx]; funext k
      simp [add,columnDelta,AnalyticMatrix.I,identity,e,AddCommMonoid.zero_add]
    apply AnalyticMatrix.Unit.ext
    change shear i s (x.f i s)=shear i s (v i)
    rw [eq]

theorem rowProject_term (s i : Fin d) (x : U (d:=d) (r:=r)) (v : Fin d → Nat → K)
    (b : ∀ i, RootBound r (v i)) (hx : x.f=add AnalyticMatrix.I (rowDelta s v)) :
    rowProject s i x=rowTerm s i v b := by
  by_cases e : i=s
  · simp only [rowProject,rowTerm,dif_pos e]
  · simp only [rowProject,rowTerm,dif_neg e]
    have eq : x.f s i=v i := by
      rw [hx]; funext k
      simp [add,rowDelta,AnalyticMatrix.I,identity,Ne.symm e,AddCommMonoid.zero_add]
    apply AnalyticMatrix.Unit.ext
    change shear s i (x.f s i)=shear s i (v i)
    rw [eq]

theorem fin_nd (d : Nat) : (List.finRange d).Nodup := by
  unfold List.Nodup
  rw [List.pairwise_iff_getElem]
  simp
  intros
  omega

/-- Every series root shear in a whole column is read from the matrix
itself. There is no choice of varying support involved. -/
theorem colProject_product (s : Fin d) (f : Nat → U (d:=d) (r:=r)) (N : Nat)
    (v : Fin d → Nat → K) (b : ∀ i, RootBound r (v i))
    (hv : v s=fun _=>0) (hx : (f N).f=add I (columnDelta s v)) :
    prod (fun i n => colProject s i (f n)) (List.finRange d) N=f N := by
  have t (l : List (Fin d)) : prod (fun i n => colProject s i (f n)) l N=colList s v b l := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      change colProject s i (f N) * prod (fun i n => colProject s i (f n)) l N =
        colTerm s i v b * colList s v b l
      rw [colProject_term s i (f N) v b hx,ih]
  rw [t]
  apply AnalyticMatrix.Unit.ext
  rw [colList_matrix s v b hv (List.finRange d) (fin_nd d),hx]
  have e : selected (List.finRange d) v=v := by
    funext i k; simp [selected]
  rw [e]

theorem rowProject_product (s : Fin d) (f : Nat → U (d:=d) (r:=r)) (N : Nat)
    (v : Fin d → Nat → K) (b : ∀ i, RootBound r (v i))
    (hv : v s=fun _=>0) (hx : (f N).f=add I (rowDelta s v)) :
    prod (fun i n => rowProject s i (f n)) (List.finRange d) N=f N := by
  have t (l : List (Fin d)) : prod (fun i n => rowProject s i (f n)) l N=rowList s v b l := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      change rowProject s i (f N) * prod (fun i n => rowProject s i (f n)) l N =
        rowTerm s i v b * rowList s v b l
      rw [rowProject_term s i (f N) v b hx,ih]
  rw [t]
  apply AnalyticMatrix.Unit.ext
  rw [rowList_matrix s v b hv (List.finRange d) (fin_nd d),hx]
  have e : selected (List.finRange d) v=v := by
    funext i k; simp [selected]
  rw [e]


theorem entry_finite {x : U (d:=d) (r:=r)} (h : PolyUnit x) (i j : Fin d) :
    FiniteLabel (x.f i j) := by
  obtain ⟨L,hL⟩ := h.1
  exact ⟨L,hL i j⟩

theorem projectRoot_poly {x : U (d:=d) (r:=r)} (h : PolyUnit x)
    {i j t : Fin d} (ne : i≠j) (it : i≠t) (jt : j≠t) :
    PolyFixed t (projectRoot i j ne x) :=
  root_polyFixed i j ne it jt _ _ (h.2.2.1 i j) (entry_finite h i j)

theorem projectRoot_ratio {x y : U (d:=d) (r:=r)} (hx : PolyUnit x) (hy : PolyUnit y)
    {i j t : Fin d} (ne : i≠j) (it : i≠t) (jt : j≠t) :
    PolynomialRoot t (projectRoot i j ne x * (projectRoot i j ne y)⁻¹) := by
  have bn : RootBound r (fun n => -y.f i j n) := by
    obtain ⟨b,bp,byy⟩ := entry_bound y i j
    exact ⟨b,bp,fun n => by rw [negative_mass]; exact byy n⟩
  have bd : RootBound r (fun n => x.f i j n + -y.f i j n) := by
    obtain ⟨a,ap,ha⟩ := entry_bound x i j
    obtain ⟨b,bp,hb⟩ := bn
    exact ⟨a+b,by grind,fun n => IsPreorder.le_trans _ _ _
      (mass_add r.property _ _ n) (OrderedAdd.add_le_add (ha n) (hb n))⟩
  refine ⟨i,j,ne,it,jt,_,bd,?_,?_,?_⟩
  · intro n
    obtain ⟨a,ha⟩ := hx.2.2.1 i j n
    obtain ⟨b,hb⟩ := hy.2.2.1 i j n
    exact ⟨a-b,by dsimp only; rw [ha,hb,Ring.intCast_sub]; grind⟩
  · have eq : (fun n => x.f i j n + -y.f i j n) = (fun n => x.f i j n-y.f i j n) := by
      funext n; grind
    rw [eq]
    exact finite_sub (entry_finite hx i j) (entry_finite hy i j)
  · unfold projectRoot
    rw [root_inverse i j ne _ _ bn,root_sum i j ne _ _ _ _ bd]

theorem polynomialRoot_one {i j t : Fin d} (ne : i≠j) (it : i≠t) (jt : j≠t) :
    PolynomialRoot t (1 : U (d:=d) (r:=r)) := by
  have b : RootBound r (fun _ => 0) := ⟨0,IsPreorder.le_refl _,fun n => by rw [AnalyticMatrix.mass_zero]; exact IsPreorder.le_refl _⟩
  exact ⟨i,j,ne,it,jt,_,b,fun _=>⟨0,by grind⟩,finite_zero,(root_zero i j ne b).symm⟩

theorem projectRoot_zero {x : U (d:=d) (r:=r)} {i j : Fin d} (ne : i≠j)
    (h : x.f i j=fun _=>0) : projectRoot i j ne x=1 := by
  apply AnalyticMatrix.Unit.ext
  change shear i j (x.f i j)=_
  rw [h]
  exact congrArg AnalyticMatrix.Unit.f (root_zero i j ne
    (r:=r) ⟨0,IsPreorder.le_refl _,fun n=>by rw [AnalyticMatrix.mass_zero]; exact IsPreorder.le_refl _⟩)

theorem colProject_one_fixed {x : U (d:=d) (r:=r)} {s t : Fin d} (st : s≠t)
    (h : FixSlot x t) : colProject s t x=1 := by
  rw [colProject,dif_neg (Ne.symm st)]
  apply projectRoot_zero
  rw [(h s).2.1]
  funext k; simp [AnalyticMatrix.I,identity,Ne.symm st]

theorem rowProject_one_fixed {x : U (d:=d) (r:=r)} {s t : Fin d} (st : s≠t)
    (h : FixSlot x t) : rowProject s t x=1 := by
  rw [rowProject,dif_neg (Ne.symm st)]
  apply projectRoot_zero
  rw [(h s).1]
  funext k; simp [AnalyticMatrix.I,identity,st]

variable {δ : K} {s t : Fin d}
abbrev ctr (dp : 0<δ) := control (d:=d) (r:=r) δ dp

/-- Each column slot gives one matching scalar root. The unused spare
slot may give identity, which is an ordinary zero root in the active
coordinates. -/
theorem colProject_match (dp : 0<δ) (st : s≠t)
    (idRoot : PolynomialRoot t (1:U (d:=d) (r:=r)))
    (i : Fin d) {f g : Nat → U (d:=d) (r:=r)} {x : U (d:=d) (r:=r)}
    (limf : UnitApproaches f x) (limg : UnitApproaches g x)
    (pf : Late (fun n => PolyFixed t (f n))) (pg : Late (fun n => PolyFixed t (g n))) :
    Match (ctr dp) (PolyFixed t) (PolynomialRoot t)
      ((fun n => colProject s i (f n)),(fun n => colProject s i (g n))) := by
  refine ⟨⟨_,colProject_lim s i limf,colProject_lim s i limg⟩,?_,?_⟩
  · apply pf.imp
    intro N h
    change PolyFixed t (colProject s i (f N))
    by_cases eq : i=s
    · rw [colProject,dif_pos eq]; exact PolyFixed.one t
    · by_cases eqt : i=t
      · subst i; rw [colProject_one_fixed st h.2]; exact PolyFixed.one t
      · rw [colProject,dif_neg eq]; exact projectRoot_poly h.1 eq eqt st
  · apply (pf.both pg).imp
    intro N h
    change PolynomialRoot t (colProject s i (f N) * (colProject s i (g N))⁻¹)
    by_cases eq : i=s
    · rw [colProject,dif_pos eq,colProject,dif_pos eq,right_inv]
      exact idRoot
    · by_cases eqt : i=t
      · subst i; rw [colProject_one_fixed st h.1.2,colProject_one_fixed st h.2.2,right_inv]
        exact idRoot
      · rw [colProject,dif_neg eq,colProject,dif_neg eq]
        exact projectRoot_ratio h.1.1 h.2.1 eq eqt st

theorem rowProject_match (dp : 0<δ) (st : s≠t)
    (idRoot : PolynomialRoot t (1:U (d:=d) (r:=r)))
    (i : Fin d) {f g : Nat → U (d:=d) (r:=r)} {x : U (d:=d) (r:=r)}
    (limf : UnitApproaches f x) (limg : UnitApproaches g x)
    (pf : Late (fun n => PolyFixed t (f n))) (pg : Late (fun n => PolyFixed t (g n))) :
    Match (ctr dp) (PolyFixed t) (PolynomialRoot t)
      ((fun n => rowProject s i (f n)),(fun n => rowProject s i (g n))) := by
  refine ⟨⟨_,rowProject_lim s i limf,rowProject_lim s i limg⟩,?_,?_⟩
  · apply pf.imp
    intro N h
    change PolyFixed t (rowProject s i (f N))
    by_cases eq : i=s
    · rw [rowProject,dif_pos eq]; exact PolyFixed.one t
    · by_cases eqt : i=t
      · subst i; rw [rowProject_one_fixed st h.2]; exact PolyFixed.one t
      · rw [rowProject,dif_neg eq]; exact projectRoot_poly h.1 (Ne.symm eq) st eqt
  · apply (pf.both pg).imp
    intro N h
    change PolynomialRoot t (rowProject s i (f N) * (rowProject s i (g N))⁻¹)
    by_cases eq : i=s
    · rw [rowProject,dif_pos eq,rowProject,dif_pos eq,right_inv]
      exact idRoot
    · by_cases eqt : i=t
      · subst i; rw [rowProject_one_fixed st h.1.2,rowProject_one_fixed st h.2.2,right_inv]
        exact idRoot
      · rw [rowProject,dif_neg eq,rowProject,dif_neg eq]
        exact projectRoot_ratio h.1.1 h.2.1 (Ne.symm eq) st eqt


def ColShape (s : Fin d) (x : U (d:=d) (r:=r)) : Prop :=
  ∃ v : Fin d → Nat → K, (∀ i, RootBound r (v i)) ∧ v s=(fun _=>0) ∧
    x.f=add AnalyticMatrix.I (columnDelta s v)

def RowShape (s : Fin d) (x : U (d:=d) (r:=r)) : Prop :=
  ∃ v : Fin d → Nat → K, (∀ i, RootBound r (v i)) ∧ v s=(fun _=>0) ∧
    x.f=add AnalyticMatrix.I (rowDelta s v)

theorem col_aligned (dp : 0<δ) (st : s≠t)
    (idRoot : PolynomialRoot t (1:U (d:=d) (r:=r)))
    {f g : Nat → U (d:=d) (r:=r)} {x : U (d:=d) (r:=r)}
    (limf : UnitApproaches f x) (limg : UnitApproaches g x)
    (pf : Late (fun n => PolyFixed t (f n))) (pg : Late (fun n => PolyFixed t (g n)))
    (sf : Late (fun n => ColShape s (f n))) (sg : Late (fun n => ColShape s (g n))) :
    Aligned (ctr dp) (PolyFixed t) (PolynomialRoot t) f g := by
  apply aligned_congr (aligned_products (fun i n => colProject s i (f n))
    (fun i n => colProject s i (g n)) (List.finRange d)
    (fun i _ => colProject_match dp st idRoot i limf limg pf pg))
  apply (sf.both sg).imp
  rintro N ⟨⟨v,b,hv,hf⟩,⟨w,c,hw,hg⟩⟩
  exact ⟨colProject_product s f N v b hv hf,colProject_product s g N w c hw hg⟩

theorem row_aligned (dp : 0<δ) (st : s≠t)
    (idRoot : PolynomialRoot t (1:U (d:=d) (r:=r)))
    {f g : Nat → U (d:=d) (r:=r)} {x : U (d:=d) (r:=r)}
    (limf : UnitApproaches f x) (limg : UnitApproaches g x)
    (pf : Late (fun n => PolyFixed t (f n))) (pg : Late (fun n => PolyFixed t (g n)))
    (sf : Late (fun n => RowShape s (f n))) (sg : Late (fun n => RowShape s (g n))) :
    Aligned (ctr dp) (PolyFixed t) (PolynomialRoot t) f g := by
  apply aligned_congr (aligned_products (fun i n => rowProject s i (f n))
    (fun i n => rowProject s i (g n)) (List.finRange d)
    (fun i _ => rowProject_match dp st idRoot i limf limg pf pg))
  apply (sf.both sg).imp
  rintro N ⟨⟨v,b,hv,hf⟩,⟨w,c,hw,hg⟩⟩
  exact ⟨rowProject_product s f N v b hv hf,rowProject_product s g N w c hw hg⟩

theorem conj_colShape (P : U (d:=d) (r:=r)) (fix : FixSlot P s)
    {i : Fin d} (ne : i≠s) (x : Nat → K) (b : RootBound r x) :
    ColShape s (P * rootUnit i s ne x b * P⁻¹) := by
  refine ⟨fun u => mul (P.f u i) x,fun u => root_product_bound (entry_bound P u i) b,?_,?_⟩
  · exact upper_spare_zero P ne fix x
  · exact conjugate_column P ne x b fix

theorem conj_rowShape (P : U (d:=d) (r:=r)) (fix : FixSlot P s)
    {j : Fin d} (ne : s≠j) (x : Nat → K) (b : RootBound r x) :
    RowShape s (P * rootUnit s j ne x b * P⁻¹) := by
  refine ⟨fun v => mul x (P.g j v),fun v => root_product_bound b (entry_bound P⁻¹ j v),?_,?_⟩
  · exact lower_spare_zero P ne fix x
  · exact conjugate_row P ne x b fix

theorem root_colShape {i : Fin d} (ne : i≠s) (x : Nat → K) (b : RootBound r x) :
    ColShape s (rootUnit i s ne x b) := by
  have h := conj_colShape (1:U (d:=d) (r:=r)) (fixSlot_one s) ne x b
  rw [Laws.one_mul,←inv_unique (Laws.one_mul (1:U (d:=d) (r:=r))),Laws.mul_one] at h
  exact h

theorem root_rowShape {j : Fin d} (ne : s≠j) (x : Nat → K) (b : RootBound r x) :
    RowShape s (rootUnit s j ne x b) := by
  have h := conj_rowShape (1:U (d:=d) (r:=r)) (fixSlot_one s) ne x b
  rw [Laws.one_mul,←inv_unique (Laws.one_mul (1:U (d:=d) (r:=r))),Laws.mul_one] at h
  exact h

theorem conj_lim_one (dp : 0<δ) {P f : Nat → U (d:=d) (r:=r)} {x : U (d:=d) (r:=r)}
    (plim : UnitApproaches P 1) (flim : UnitApproaches f x) : UnitApproaches (conj P f) x := by
  let C := ctr (d:=d) (r:=r) dp
  change C.lim P 1 at plim
  change C.lim f x at flim
  have e := C.times (C.times plim flim) (C.inverse plim)
  rw [Laws.one_mul,←inv_unique (Laws.one_mul (1:U (d:=d) (r:=r))),Laws.mul_one] at e
  exact e

theorem conj_polyLate {P f : Nat → U (d:=d) (r:=r)} (hp : Late (fun n=>PolyFixed t (P n)))
    (hf : Late (fun n=>PolyFixed t (f n))) : Late (fun n=>PolyFixed t (conj P f n)) :=
  (hp.both hf).imp (fun _ z => (z.1.mul z.2).mul z.1.inv)

/-- One ordinary column root and its conjugate by a sequence approaching
identity have exact matched factors of fixed finite cardinality. -/
theorem col_conj_aligned (dp : 0<δ) (st : s≠t) {i : Fin d} (ne : i≠s) (it : i≠t)
    (x : Nat → Nat → K) (b : ∀ n, RootBound r (x n))
    {P : Nat → U (d:=d) (r:=r)} {limit : U (d:=d) (r:=r)}
    (fLim : UnitApproaches (fun n=>rootUnit i s ne (x n) (b n)) limit)
    (pLim : UnitApproaches P 1)
    (int : Late (fun n=>Integral (x n) ∧ FiniteLabel (x n)))
    (fix : Late (fun n=>FixSlot (P n) s)) (poly : Late (fun n=>PolyFixed t (P n))) :
    Aligned (ctr dp) (PolyFixed t) (PolynomialRoot t)
      (fun n=>rootUnit i s ne (x n) (b n)) (conj P (fun n=>rootUnit i s ne (x n) (b n))) := by
  have p := int.imp (fun n z => root_polyFixed i s ne it st (x n) (b n) z.1 z.2)
  exact col_aligned dp st (polynomialRoot_one ne it st) fLim (conj_lim_one dp pLim fLim)
    p (conj_polyLate poly p) ⟨0,fun n _=>root_colShape ne (x n) (b n)⟩
    (fix.imp (fun n h=>conj_colShape (P n) h ne (x n) (b n)))

theorem row_conj_aligned (dp : 0<δ) (st : s≠t) {j : Fin d} (ne : s≠j) (jt : j≠t)
    (x : Nat → Nat → K) (b : ∀ n, RootBound r (x n))
    {P : Nat → U (d:=d) (r:=r)} {limit : U (d:=d) (r:=r)}
    (fLim : UnitApproaches (fun n=>rootUnit s j ne (x n) (b n)) limit)
    (pLim : UnitApproaches P 1)
    (int : Late (fun n=>Integral (x n) ∧ FiniteLabel (x n)))
    (fix : Late (fun n=>FixSlot (P n) s)) (poly : Late (fun n=>PolyFixed t (P n))) :
    Aligned (ctr dp) (PolyFixed t) (PolynomialRoot t)
      (fun n=>rootUnit s j ne (x n) (b n)) (conj P (fun n=>rootUnit s j ne (x n) (b n))) := by
  have p := int.imp (fun n z => root_polyFixed s j ne st jt (x n) (b n) z.1 z.2)
  exact row_aligned dp st (polynomialRoot_one ne st jt) fLim (conj_lim_one dp pLim fLim)
    p (conj_polyLate poly p) ⟨0,fun n _=>root_rowShape ne (x n) (b n)⟩
    (fix.imp (fun n h=>conj_rowShape (P n) h ne (x n) (b n)))


theorem bracket_aligned (dp : 0<δ) {P f g : Nat → U (d:=d) (r:=r)}
    (af : Aligned (ctr dp) (PolyFixed t) (PolynomialRoot t) f (conj P f))
    (ag : Aligned (ctr dp) (PolyFixed t) (PolynomialRoot t) g (conj P g))
    (bf : Aligned (ctr dp) (PolyFixed t) (PolynomialRoot t)
      (fun n=> (f n)⁻¹) (conj P (fun n=>(f n)⁻¹)))
    (bg : Aligned (ctr dp) (PolyFixed t) (PolynomialRoot t)
      (fun n=> (g n)⁻¹) (conj P (fun n=>(g n)⁻¹))) :
    Aligned (ctr dp) (PolyFixed t) (PolynomialRoot t)
      (fun n=>LayerSymbol.bracket (f n) (g n)) (conj P (fun n=>LayerSymbol.bracket (f n) (g n))) := by
  apply aligned_congr (((af.mul ag).mul bf).mul bg)
  refine ⟨0,fun N _=>⟨rfl,?_⟩⟩
  have a := conj_mul P f g N
  have b := conj_mul P (fun n=> f n*g n) (fun n=>(f n)⁻¹) N
  have c := conj_mul P (fun n=>f n*g n*(f n)⁻¹) (fun n=>(g n)⁻¹) N
  rw [b,a] at c
  exact c.symm

theorem bound_neg {x : Nat → K} (b : RootBound r x) : RootBound r (fun n=> -x n) := by
  obtain ⟨a,ha,b⟩ := b
  exact ⟨a,ha,fun n=>by rw [negative_mass]; exact b n⟩

theorem unit_bound (r : {x : K // 0≤x}) : RootBound r (SeriesInverse.unit K) :=
  ⟨1,OrderedRing.zero_le_one,AnalyticMatrix.mass_unit r.val⟩

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] in
theorem unit_integral' : Integral (SeriesInverse.unit K) := by
  intro n
  cases n
  · exact ⟨1,by grind [SeriesInverse.unit]⟩
  · exact ⟨0,by grind [SeriesInverse.unit]⟩

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] in
theorem unit_finite' : FiniteLabel (SeriesInverse.unit K) := ⟨1,fun k h=>if_neg (by omega)⟩

theorem steinberg_unit (i j : Fin d) (ij : i≠j) (is : i≠s) (sj : s≠j)
    (x : Nat → K) (b : RootBound r x) :
    LayerSymbol.bracket (rootUnit i s is x b) (rootUnit s j sj (SeriesInverse.unit K) (unit_bound r)) =
      rootUnit i j ij x b := by
  rw [root_steinberg i j s ij is sj x (SeriesInverse.unit K) b (unit_bound r)]
  apply AnalyticMatrix.Unit.ext
  change shear i j (mul x (SeriesInverse.unit K)) = shear i j x
  rw [mul_unit]

/-- First-spare alignment of any family of integral polynomial roots.
Only the prefix conjugator must approach identity; the given ordinary
root may converge to a large root. -/
theorem ordinary_aligned (dp : 0<δ) {i j : Fin d}
    (ij : i≠j) (is : i≠s) (sj : s≠j) (it : i≠t) (jt : j≠t) (st : s≠t)
    (x : Nat → Nat → K) (b : ∀ n, RootBound r (x n))
    {P : Nat → U (d:=d) (r:=r)} {limit : U (d:=d) (r:=r)}
    (fLim : UnitApproaches (fun n=>rootUnit i s is (x n) (b n)) limit)
    (pLim : UnitApproaches P 1)
    (int : Late (fun n=>Integral (x n) ∧ FiniteLabel (x n)))
    (fix : Late (fun n=>FixSlot (P n) s)) (poly : Late (fun n=>PolyFixed t (P n))) :
    Aligned (ctr dp) (PolyFixed t) (PolynomialRoot t)
      (fun n=>rootUnit i j ij (x n) (b n)) (conj P (fun n=>rootUnit i j ij (x n) (b n))) := by
  let f := fun n=>rootUnit i s is (x n) (b n)
  let g := fun (_:Nat)=>rootUnit s j sj (SeriesInverse.unit K) (unit_bound r)
  have af := col_conj_aligned dp st is it x b fLim pLim int fix poly
  have gl : UnitApproaches g (g 0) := ⟨Approaches.constant r.val _,Approaches.constant r.val _⟩
  have gu : Late (fun (_:Nat)=>Integral (SeriesInverse.unit K) ∧ FiniteLabel (SeriesInverse.unit K)) :=
    ⟨0,fun _ _=>⟨unit_integral',unit_finite'⟩⟩
  have ag := row_conj_aligned dp st sj jt (fun _=>SeriesInverse.unit K) (fun _=>unit_bound r) gl pLim gu fix poly
  have bn (n : Nat) := bound_neg (b n)
  have fn : (fun n=>(f n)⁻¹) = (fun n=>rootUnit i s is (fun k=> -x n k) (bn n)) := by
    funext n
    exact root_inverse i s is _ _ _
  have fLn := (ctr dp).inverse (f:=f) fLim
  rw [fn] at fLn
  have intn : Late (fun n=>Integral (fun k=> -x n k) ∧ FiniteLabel (fun k=> -x n k)) := int.imp (fun _ h=>⟨negative_integral h.1,finite_neg h.2⟩)
  have bf := col_conj_aligned dp st is it (fun n k=> -x n k) bn fLn pLim intn fix poly
  rw [←fn] at bf
  have gn : (fun n=> (g n)⁻¹) = (fun _=>rootUnit s j sj (fun k=> -SeriesInverse.unit K k) (bound_neg (unit_bound r))) := by
    funext n
    exact root_inverse s j sj _ _ _
  have gLn := (ctr dp).inverse (f:=g) gl
  rw [gn] at gLn
  have gun : Late (fun (_:Nat)=>Integral (fun k=> -SeriesInverse.unit K k) ∧ FiniteLabel (fun k=> -SeriesInverse.unit K k)) := gu.imp (fun _ h=>⟨negative_integral h.1,finite_neg h.2⟩)
  have bg := row_conj_aligned dp st sj jt (fun _ k=> -SeriesInverse.unit K k)
    (fun _=>bound_neg (unit_bound r)) gLn pLim gun fix poly
  rw [←gn] at bg
  have al := bracket_aligned dp (t:=t) af ag bf bg
  have e : (fun n=>LayerSymbol.bracket (f n) (g n))=(fun n=>rootUnit i j ij (x n) (b n)) := by
    funext n
    exact steinberg_unit i j ij is sj _ _
  rwa [e] at al


variable {a : Nat}

theorem cutRoot_polyFixed (u : Alphabet K d a r δ) (N : Nat) (i : u.factor.target≠s) (j : u.factor.source≠s) :
    PolyFixed s (cutRoot N u) := by
  let c := cutLabel N u.factor.label
  have v := finite_cut_cheap u.cheap N
  have h : FiniteLabel c := ⟨N,fun k e=>if_neg (by omega)⟩
  exact root_polyFixed u.factor.target u.factor.source u.factor.ne i j _
    (cheap_bound v) v.2.1 h

theorem cutRoot_letter_fixed (u : Alphabet K d a r δ × Bool) (N : Nat)
    (i : u.1.factor.target≠s) (j : u.1.factor.source≠s) :
    PolyFixed s (letter (cutRoot N) u) := by
  obtain ⟨x,b⟩ := u
  cases b
  · exact cutRoot_polyFixed x N i j
  · exact (cutRoot_polyFixed x N i j).inv

/-- First-spare matching for both signs of a truncated series letter. -/
theorem letter_aligned (arch : Arch K) (dp : 0<δ) (st : s≠t) (u : Alphabet K d a r δ × Bool)
    (is : u.1.factor.target≠s) (js : u.1.factor.source≠s)
    (it : u.1.factor.target≠t) (jt : u.1.factor.source≠t)
    {P : Nat → U (d:=d) (r:=r)}
    (pLim : UnitApproaches P 1)
    (fix : Late (fun n=>FixSlot (P n) s)) (poly : Late (fun n=>PolyFixed t (P n))) :
    Aligned (ctr dp) (PolyFixed t) (PolynomialRoot t)
      (fun N=>letter (cutRoot N) u) (conj P (fun N=>letter (cutRoot N) u)) := by
  obtain ⟨u,b⟩ := u
  let i := u.factor.target
  let j := u.factor.source
  let x := fun N=>cutLabel N u.factor.label
  let bound := fun N=>cheap_bound (finite_cut_cheap u.cheap N)
  have fLim : UnitApproaches (fun n=>rootUnit i s is (x n) (bound n))
      (rootUnit i s is u.factor.label (cheap_bound u.cheap)) :=
    root_cut_approaches arch i s is u.factor.label (cheap_bound u.cheap)
  have int : Late (fun n=>Integral (x n) ∧ FiniteLabel (x n)) :=
    ⟨0,fun N _=>⟨(finite_cut_cheap u.cheap N).2.1,⟨N,fun k h=>if_neg (by omega)⟩⟩⟩
  cases b
  · exact ordinary_aligned dp u.factor.ne is (Ne.symm js) it jt st x bound fLim pLim int fix poly
  · let bn := fun n => bound_neg (bound n)
    have e : (fun n=>(rootUnit i s is (x n) (bound n))⁻¹) =
        (fun n=>rootUnit i s is (fun k=> -x n k) (bn n)) := by
      funext n; exact root_inverse i s is (x n) (bound n) (bn n)
    have fl := (ctr dp).inverse fLim
    rw [e] at fl
    have intn : Late (fun n=>Integral (fun k=> -x n k) ∧ FiniteLabel (fun k=> -x n k)) :=
      int.imp (fun _ z=>⟨negative_integral z.1,finite_neg z.2⟩)
    have h := ordinary_aligned dp u.factor.ne is (Ne.symm js) it jt st (fun n k=> -x n k) bn fl pLim intn fix poly
    have f : (fun n=>letter (cutRoot n) (u,true)) =
        (fun n=>rootUnit i j u.factor.ne (fun k=> -x n k) (bn n)) := by
      funext n; exact root_inverse i j u.factor.ne (x n) (bound n) (bn n)
    rw [←f] at h
    exact h

variable {S : Type} (φ : S → Alphabet K d a r δ)

/-- Both spares are excluded from the input letters, not from the
actual monomial walk alphabet. -/
def Supported (s : Fin d) : Prop :=
  ∀ u : S, (φ u).factor.target≠s ∧ (φ u).factor.source≠s

theorem supported_cuts (h : Supported φ s) (w : Word S) (N : Nat) :
    PolyFixed s (cuts (fun N=>cutRoot N ∘ φ) w N) := by
  induction w with
  | nil => exact PolyFixed.one s
  | cons u w ih =>
    have l := cutRoot_letter_fixed (φ u.1,u.2) N (h u.1).1 (h u.1).2
    exact l.mul ih

/-- The first-spare part of exact tracking supplies the complete
abstract Expand input. The polynomial conjugator fixes both reserved
coordinates, and tends to identity because its exact series word is
identity. -/
theorem expand_cuts (arch : Arch K) (dp : 0<δ) (st : s≠t) (hs : Supported φ s) (ht : Supported φ t)
    (w : Word S) (eq : read (fullRoot ∘ φ) w=1) :
    Expand (ctr dp) (PolyFixed t) (PolynomialRoot t) (fun N=>cutRoot N ∘ φ)
      (cuts (fun N=>cutRoot N ∘ φ) w) := by
  have e := approx (ctr dp) (fun u:S => cutRoot_limit arch (φ u)) w
  change UnitApproaches (cuts (fun N=>cutRoot N ∘ φ) w) (read (fullRoot ∘ φ) w) at e
  rw [eq] at e
  intro u
  exact letter_aligned arch dp st (φ u.1,u.2) (hs u.1).1 (hs u.1).2 (ht u.1).1 (ht u.1).2 e
    ⟨0,fun n _=>(supported_cuts φ hs w n).2⟩
    ⟨0,fun n _=>supported_cuts φ ht w n⟩

/-- Reduction of every prefix commutator to the single shrinking-root
bound in the second unused spare slot. In particular no shortness
assumption is needed on the identity word at this step. -/
theorem comm_twoSpare (arch : Arch K) (dp : 0<δ) (st : s≠t) (hs : Supported φ s) (ht : Supported φ t)
    (rp : 0<r.val) (lt : r.val<1) (l w : Word S) (eq : read (fullRoot ∘ φ) w=1) :
    Late (fun N=>Walk (SignedAtom a) (SymBall δ 2) 1
      (LayerSymbol.bracket (cuts (fun N=>cutRoot N ∘ φ) l N) (cuts (fun N=>cutRoot N ∘ φ) w N))) := by
  exact (expand_cuts φ arch dp st hs ht w eq).comm (PolyFixed.one t) (fun _ _ h g=>h.mul g)
    (polynomial_root_bound_one_generic arch t a dp rp lt) l

/-- All analytic hypotheses of the Local object are now checked for an
arbitrary original root alphabet supported away from two reserved
coordinates. There is no assumption on short commutators. -/
theorem local_twoSpare (arch : Arch K) (dp : 0<δ) (st : s≠t) (hs : Supported φ s) (ht : Supported φ t)
    (rp : 0<r.val) (lt : r.val<1) (B : Nat) :
    Local (ctr dp) (SignedAtom a) (fullRoot ∘ φ) (fun N=>cutRoot N ∘ φ) B 1
      (max (4*B*1) 2) :=
  local_on_subalphabet φ arch dp B 2
    (fun p w _ eq=>comm_twoSpare φ arch dp st hs ht rp lt p w eq)

end SFTDimension.AnalyticTrackBridge
