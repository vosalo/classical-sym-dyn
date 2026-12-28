import SFTDimension.CoreExtract
import SFTDimension.HubChartSplit
import SFTDimension.AnalyticNeumann

/-!
Split off the genuinely nontrivial principal-loop spectator diagonal
after fixed-core extraction. The error mass is estimated with two
different endpoint budgets: ordinary paths have bounded connector
length independent of the extraction cutoff h; marked nonprincipal
edges can be postponed to the separate sparsity precision n.
-/
namespace SFTDimension.CoreExtract
open Rectangle CoreSchedule ReturnPathMass
variable {c h n E t : Nat} {X : State c} {o : Fin c} {D : Fin X.rank → Nat}

def Principal (D : Fin X.rank → Nat) (a : Letter X.table) : Prop :=
  c≤a.edge.src.val ∧ a.edge.src=a.edge.dst ∧ a.edge.extra+1=D a.edge.src

theorem Mark.ordinary_edge (_g : Mark X o D h n E t) (clr : Cleared o X h)
    (a : Letter X.table) (src : a.edge.src≠X.hub o) (dst : a.edge.dst≠X.hub o)
    (os : a.edge.src.val<c) (od : a.edge.dst.val<c) : h+1≤a.edge.extra+1 := by
  let e : Edge c := ⟨⟨a.edge.src.val,os⟩,⟨a.edge.dst.val,od⟩,a.edge.extra⟩
  have eq : RankTiling.incEdge X.core e=a.edge := Edge.ext (Fin.ext rfl) (Fin.ext rfl) rfl
  by_cases late : h≤a.edge.extra
  · omega
  · have z := clr e ⟨fun b=>src (Fin.ext (congrArg (fun z : Fin c => z.val) b)),
      fun b=>dst (Fin.ext (congrArg (fun z : Fin c => z.val) b))⟩ (by dsimp [e]; omega)
    change X.table (RankTiling.incEdge X.core e)=0 at z
    rw [eq] at z
    have := a.ok
    omega

theorem Mark.nonprincipal_edge (g : Mark X o D h n E t) (a : Letter X.table)
    (src : a.edge.src≠X.hub o) (dst : a.edge.dst≠X.hub o)
    (mark : c≤a.edge.src.val ∨ c≤a.edge.dst.val) (notprincipal : ¬Principal D a) :
    n+1≤a.edge.extra+1 := by
  by_cases late : n≤a.edge.extra
  · omega
  · by_cases eq : a.edge.src=a.edge.dst
    · have ms : c≤a.edge.src.val := by rw [←eq] at mark; omega
      have z := g.loops a.edge ms eq (by omega)
      have ne : a.edge.extra+1≠D a.edge.src := fun b=>notprincipal ⟨ms,eq,b⟩
      rw [if_neg ne] at z
      have := a.ok
      omega
    · have z := g.sparse a.edge (by omega) src dst eq mark
      have := a.ok
      omega

theorem Mark.principal_unique (g : Mark X o D h n E t) (hn : h≤n)
    {a b : Letter X.table} (pa : Principal D a) (pb : Principal D b)
    (same : a.edge.src=b.edge.src) : a=b := by
  obtain ⟨ma,la,da⟩ := pa
  obtain ⟨mb,lb,db⟩ := pb
  have ae : a.edge=b.edge := Edge.ext same (la.symm.trans (same.trans lb))
    (by rw [same] at da; omega)
  have short : a.edge.extra<n := by have q := (g.marked a.edge.src ma).2; rw [←da] at q; omega
  have cnt := g.loops a.edge ma la short
  rw [if_pos da] at cnt
  have aok := a.ok
  have bok := b.ok
  rw [←ae] at bok
  exact Letter.ext ae (by omega)

theorem Mark.connector_ordinary (g : Mark X o D h n E t)
    (p : ReturnPathMass.Path X.table (X.hub o)) (ordinary : p.dst.val.val<c) :
    connectorLen g.reserved p=2*(E+1) := by
  change E+1+(E+D p.dst.val+1)=_
  rw [g.ordinary _ ordinary]
  omega

end SFTDimension.CoreExtract

namespace SFTDimension.AnalyticMatrix
open Lean.Grind Semiring Std SeriesInverse SeriesDeterminant
open IntegralRounding (sum sum_zero)
variable {K : Type} [CommRing K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] {d : Nat} {r b C : K} {A : M K d}

/-- A geometric-series bound for any b<1, with division cleared by
supplying C≥1+b*C. No dependence on matrix dimension. -/
theorem sums_bound_any (hr : 0≤r) (_hb : 0≤b) (hc : 0≤C)
    (small : 1+b*C≤C) (h : NormBound r b A) (N : Nat) :
    NormBound r C (msums A N) := by
  induction N with
  | zero =>
    rw [msums_zero]
    exact norm_mono (norm_zero r) hc
  | succ N ih =>
    rw [msums_first,←msums_shift]
    exact norm_mono (norm_add hr (norm_I r) (norm_mul hr hc h ih)) small

theorem sum_norm_any (hr : 0≤r) (hb : 0≤b) (hc : 0≤C)
    (small : 1+b*C≤C) (h : NormBound r b A) (late : Delayed 1 A) :
    NormBound r C (seriesSum A) := by
  intro n i
  have e (j : Fin d) : mass r (seriesSum A i j) n=mass r (msums A n i j) n := by
    unfold mass weight
    apply total_congr
    intro l hl
    rw [seriesSum_prefix late i j l hl]
  simp only [e]
  exact sums_bound_any hr hb hc small h n n i

end SFTDimension.AnalyticMatrix

namespace SFTDimension.ReturnPathMass
open Rectangle
variable {d : Nat} {A : Counts d} {o : Fin d}

def singlePath (e : Letter A) (hs : e.edge.src≠o) (ht : e.edge.dst≠o) : Path A o :=
  ⟨⟨e.edge.src,hs⟩,⟨e.edge.dst,ht⟩,[e],⟨rfl,rfl⟩,by
    intro a ha; have eq : a=e := by simpa using ha
    rw [eq]; exact ⟨hs,ht⟩⟩

def edgePaths (Q : Edge d→Prop) [DecidablePred Q]
    (safe : ∀ e, Q e→e.src≠o ∧ e.dst≠o) (e : Edge d) : List (Path A o) :=
  if h : Q e then
    (List.finRange (A e).toNat).map fun idx =>
      singlePath ⟨e,idx.val,by have := idx.isLt; omega⟩ (safe e h).1 (safe e h).2
  else []

def rowPaths (Q : Edge d→Prop) [DecidablePred Q]
    (safe : ∀ e, Q e→e.src≠o ∧ e.dst≠o) (i : Fin d) (N : Nat) : List (Path A o) :=
  (List.finRange d).flatMap fun j =>
    (List.finRange N).flatMap fun k => edgePaths (A:=A) Q safe ⟨i,j,k.val⟩

def colPaths (Q : Edge d→Prop) [DecidablePred Q]
    (safe : ∀ e, Q e→e.src≠o ∧ e.dst≠o) (i : Fin d) (N : Nat) : List (Path A o) :=
  (List.finRange d).flatMap fun j =>
    (List.finRange N).flatMap fun k => edgePaths (A:=A) Q safe ⟨j,i,k.val⟩

theorem mem_edgePaths {Q : Edge d→Prop} [DecidablePred Q]
    {safe : ∀ e, Q e→e.src≠o ∧ e.dst≠o} {e : Edge d} {p : Path A o}
    (m : p∈edgePaths Q safe e) :
    Q e ∧ ∃ a : Letter A, a.edge=e ∧ p.word=[a] := by
  unfold edgePaths at m
  split at m
  next q =>
    obtain ⟨idx,_,rfl⟩ := List.mem_map.mp m
    exact ⟨q,_,rfl,rfl⟩
  next _ => simp at m

theorem mem_rowPaths {Q : Edge d→Prop} [DecidablePred Q]
    {safe : ∀ e, Q e→e.src≠o ∧ e.dst≠o} {i : Fin d} {N : Nat} {p : Path A o}
    (m : p∈rowPaths Q safe i N) :
    ∃ a : Letter A, Q a.edge ∧ a.edge.src=i ∧ a.edge.extra<N ∧ p.word=[a] := by
  obtain ⟨j,_,mj⟩ := List.mem_flatMap.mp m
  obtain ⟨k,_,mk⟩ := List.mem_flatMap.mp mj
  obtain ⟨q,a,e,w⟩ := mem_edgePaths mk
  exact ⟨a,e.symm ▸ q,congrArg Edge.src e,by rw [e]; exact k.isLt,w⟩

theorem mem_colPaths {Q : Edge d→Prop} [DecidablePred Q]
    {safe : ∀ e, Q e→e.src≠o ∧ e.dst≠o} {i : Fin d} {N : Nat} {p : Path A o}
    (m : p∈colPaths Q safe i N) :
    ∃ a : Letter A, Q a.edge ∧ a.edge.dst=i ∧ a.edge.extra<N ∧ p.word=[a] := by
  obtain ⟨j,_,mj⟩ := List.mem_flatMap.mp m
  obtain ⟨k,_,mk⟩ := List.mem_flatMap.mp mj
  obtain ⟨q,a,e,w⟩ := mem_edgePaths mk
  exact ⟨a,e.symm ▸ q,congrArg Edge.dst e,by rw [e]; exact k.isLt,w⟩

private theorem nd_range (m : Nat) : (List.finRange m).Nodup := by
  refine List.pairwise_iff_getElem.mpr ?_
  intro x y _ _ h e
  have := congrArg Fin.val e
  simp only [List.getElem_finRange, Fin.val_cast] at this
  omega

theorem edgePaths_nodup (Q : Edge d→Prop) [DecidablePred Q]
    (safe : ∀ e, Q e→e.src≠o ∧ e.dst≠o) (e : Edge d) :
    (edgePaths (A:=A) Q safe e).Nodup := by
  unfold edgePaths
  split
  next h =>
    refine List.pairwise_map.mpr (List.Pairwise.imp ?_ (nd_range _))
    intro i j ne eq
    have e' := congrArg Path.word eq
    simp only [singlePath,List.cons.injEq] at e'
    exact ne (Fin.ext (congrArg Letter.idx e'.1))
  next _ => simp

theorem rowPaths_nodup (Q : Edge d→Prop) [DecidablePred Q]
    (safe : ∀ e, Q e→e.src≠o ∧ e.dst≠o) (i : Fin d) (N : Nat) :
    (rowPaths (A:=A) Q safe i N).Nodup := by
  unfold rowPaths
  apply List.pairwise_flatMap.mpr
  constructor
  · intro j _
    apply List.pairwise_flatMap.mpr
    constructor
    · intro k _
      exact edgePaths_nodup Q safe _
    · apply (nd_range N).imp
      intro k l ne x hx y hy eq
      subst y
      obtain ⟨_,a,ae,aw⟩ := mem_edgePaths hx
      obtain ⟨_,b,be,bw⟩ := mem_edgePaths hy
      rw [aw] at bw
      have ab := List.cons.inj bw |>.1
      have z := congrArg Edge.extra (ae.symm.trans ((congrArg Letter.edge ab).trans be))
      exact ne (Fin.ext z)
  · apply (nd_range d).imp
    intro j j' ne x hx y hy eq
    subst y
    obtain ⟨k,_,hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨l,_,hy⟩ := List.mem_flatMap.mp hy
    obtain ⟨_,a,ae,aw⟩ := mem_edgePaths hx
    obtain ⟨_,b,be,bw⟩ := mem_edgePaths hy
    rw [aw] at bw
    have ab := List.cons.inj bw |>.1
    exact ne (congrArg Edge.dst (ae.symm.trans ((congrArg Letter.edge ab).trans be)))

theorem colPaths_nodup (Q : Edge d→Prop) [DecidablePred Q]
    (safe : ∀ e, Q e→e.src≠o ∧ e.dst≠o) (i : Fin d) (N : Nat) :
    (colPaths (A:=A) Q safe i N).Nodup := by
  unfold colPaths
  apply List.pairwise_flatMap.mpr
  constructor
  · intro j _
    apply List.pairwise_flatMap.mpr
    constructor
    · intro k _
      exact edgePaths_nodup Q safe _
    · apply (nd_range N).imp
      intro k l ne x hx y hy eq
      subst y
      obtain ⟨_,a,ae,aw⟩ := mem_edgePaths hx
      obtain ⟨_,b,be,bw⟩ := mem_edgePaths hy
      rw [aw] at bw
      have ab := List.cons.inj bw |>.1
      have z := congrArg Edge.extra (ae.symm.trans ((congrArg Letter.edge ab).trans be))
      exact ne (Fin.ext z)
  · apply (nd_range d).imp
    intro j j' ne x hx y hy eq
    subst y
    obtain ⟨k,_,hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨l,_,hy⟩ := List.mem_flatMap.mp hy
    obtain ⟨_,a,ae,aw⟩ := mem_edgePaths hx
    obtain ⟨_,b,be,bw⟩ := mem_edgePaths hy
    rw [aw] at bw
    have ab := List.cons.inj bw |>.1
    exact ne (congrArg Edge.src (ae.symm.trans ((congrArg Letter.edge ab).trans be)))

end SFTDimension.ReturnPathMass

namespace SFTDimension.ReturnPathMass
open Rectangle Lean.Grind Semiring Std SeriesInverse AnalyticMatrix AddCommMonoid AddCommGroup
set_option linter.unusedSectionVars false
open IntegralRounding (sum sum_zero sum_add magnitude power_nonneg)
attribute [local instance] Semiring.natCast Ring.intCast
variable {d : Nat} {A : Counts d} {o : Fin d}
variable {K : Type} [CommRing K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]

/-- Row/column zeroing and edge-type selection, at the actual weighted degree. -/
def selectedAdj (A : Counts d) (Q : Edge d→Prop) [DecidablePred Q] : M K d :=
  fun i j n=>match n with
    | 0 => 0
    | k+1 => if Q ⟨i,j,k⟩ then (A ⟨i,j,k⟩:K) else 0

private theorem list_append_sum (l k : List K) : (l++k).sum=l.sum+k.sum := by
  induction l with
  | nil => simp; grind
  | cons a l ih => simp only [List.cons_append,List.sum_cons,ih]; grind

private theorem list_flatMap_sum {α β : Type} (l : List α) (f : α→List β) (g : β→K) :
    ((l.flatMap f).map g).sum=(l.map fun a=>(f a).map g |>.sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons,List.map_append,list_append_sum,ih]
    simp

private theorem sum_fins (f : Fin d→K) : sum d f=((List.finRange d).map f).sum := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [IntegralRounding.sum,ih,List.finRange_succ_last,List.map_append,List.map_map,list_append_sum]
    rw [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Semiring.add_zero]
    rfl

private theorem sum_constant {α : Type} (l : List α) (x : K) :
    (l.map fun _=>x).sum=(l.length:K)*x := by
  induction l with
  | nil => simp; grind
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,ih,Semiring.natCast_succ,right_distrib,one_mul]
    grind

theorem edgePaths_mass (good : Good A) (Q : Edge d→Prop) [DecidablePred Q]
    (safe : ∀ e, Q e→e.src≠o ∧ e.dst≠o) (e : Edge d) (r : K) :
    ((edgePaths (A:=A) Q safe e).map fun p=>r^length p.word).sum =
      if Q e then ((A e:K)*r^(e.extra+1)) else 0 := by
  unfold edgePaths
  split
  next q =>
    rw [List.map_map]
    change ((List.finRange (A e).toNat).map fun _ => r^(e.extra+1)).sum = _
    rw [sum_constant,List.length_finRange,←Ring.intCast_natCast,Int.toNat_of_nonneg (good e)]
  next _ => rfl

theorem rowPaths_mass (good : Good A) (Q : Edge d→Prop) [DecidablePred Q]
    (safe : ∀ e, Q e→e.src≠o ∧ e.dst≠o) (i : Fin d) (N : Nat) (r : K) :
    ((rowPaths (A:=A) Q safe i N).map fun p=>r^length p.word).sum =
      sum d (fun j=>mass r (selectedAdj A Q i j) (N+1)) := by
  unfold rowPaths
  rw [list_flatMap_sum,sum_fins]
  apply congrArg List.sum
  apply List.map_congr_left
  intro j hj
  rw [list_flatMap_sum]
  unfold mass
  rw [SeriesInverse.first]
  have z : weight r (selectedAdj A Q i j) 0=0 := by
    unfold weight selectedAdj; simp [magnitude]; grind
  rw [z,zero_add,total,sum_fins]
  apply congrArg List.sum
  apply List.map_congr_left
  intro k hk
  rw [edgePaths_mass good]
  change (if Q ⟨i,j,k.val⟩ then (A ⟨i,j,k.val⟩:K)*r^(k.val+1) else 0) =
    magnitude (if Q ⟨i,j,k.val⟩ then (A ⟨i,j,k.val⟩:K) else 0)*r^(k.val+1)
  split
  next q =>
    have p : 0≤(A ⟨i,j,k.val⟩:K) := OrderedRing.nonneg_intCast_of_nonneg _ (good _)
    rw [magnitude,if_pos p]
  next _ => simp [magnitude]; grind

theorem colPaths_mass (good : Good A) (Q : Edge d→Prop) [DecidablePred Q]
    (safe : ∀ e, Q e→e.src≠o ∧ e.dst≠o) (i : Fin d) (N : Nat) (r : K) :
    ((colPaths (A:=A) Q safe i N).map fun p=>r^length p.word).sum =
      sum d (fun j=>mass r (selectedAdj A Q j i) (N+1)) := by
  unfold colPaths
  rw [list_flatMap_sum,sum_fins]
  apply congrArg List.sum
  apply List.map_congr_left
  intro j hj
  rw [list_flatMap_sum]
  unfold mass
  rw [SeriesInverse.first]
  have z : weight r (selectedAdj A Q j i) 0=0 := by
    unfold weight selectedAdj; simp [magnitude]; grind
  rw [z,zero_add,total,sum_fins]
  apply congrArg List.sum
  apply List.map_congr_left
  intro k hk
  rw [edgePaths_mass good]
  change (if Q ⟨j,i,k.val⟩ then (A ⟨j,i,k.val⟩:K)*r^(k.val+1) else 0) =
    magnitude (if Q ⟨j,i,k.val⟩ then (A ⟨j,i,k.val⟩:K) else 0)*r^(k.val+1)
  split
  next q =>
    have p : 0≤(A ⟨j,i,k.val⟩:K) := OrderedRing.nonneg_intCast_of_nonneg _ (good _)
    rw [magnitude,if_pos p]
  next _ => simp [magnitude]; grind

end SFTDimension.ReturnPathMass

namespace SFTDimension.ReturnPathMass
open Rectangle Lean.Grind Semiring Std SeriesInverse AnalyticMatrix
open IntegralRounding (sum sum_zero sum_add magnitude power_nonneg)
attribute [local instance] Semiring.natCast Ring.intCast
variable {d : Nat} {A : Counts d} {o : Fin d}
variable {K : Type} [CommRing K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]

/-- Every distinct finite list of actual first returns through nonhub
vertices has bounded weighted mass. A bound on the full first-return
generating series implies this hypothesis; direct hub selfloops need
not be included in this smaller family. -/
def FirstMassBound (A : Counts d) (o : Fin d) (s M : K) : Prop :=
  ∀ R : List (List (Letter A)), R.Nodup → (∀ w∈R, First o w) →
    (R.map fun w=>s^length w).sum ≤ M

omit [LawfulOrderLT K] [DecidableLE K] in
private theorem power_pos (s : K) (sp : 0<s) (n : Nat) : 0<s^n := by
  induction n with
  | zero => rw [pow_zero]; exact OrderedRing.zero_lt_one
  | succ n ih => rw [pow_succ]; exact OrderedRing.mul_pos ih sp

theorem selected_norm (good : Good A) (Q : Edge d→Prop) [DecidablePred Q]
    (safe : ∀ e, Q e→e.src≠o ∧ e.dst≠o) (C : Connectors A o)
    (s u M ε : K) (sp : 0<s) (hs : s≤1) (up : 0≤u) (hu : u≤1) (en : 0≤ε)
    (B L : Nat) (budget : u^L*M≤s^B*ε) (ret : FirstMassBound A o s M)
    (conn : ∀ (i : Fin d) N p, p∈rowPaths Q safe i N → connectorLen C p≤B)
    (late : ∀ a : Letter A, Q a.edge→L≤a.edge.extra+1) :
    NormBound (s*u) ε (selectedAdj A Q) := by
  intro N i
  cases N with
  | zero =>
    have z (j : Fin d) : mass (s*u) (selectedAdj A Q i j) 0=0 := rfl
    rw [sum_zero _ z]; exact en
  | succ N =>
    rw [←rowPaths_mass good Q safe i N (s*u)]
    let P := rowPaths (A:=A) Q safe i N
    let R := P.map (wrap C)
    have nd := rowPaths_nodup (A:=A) Q safe i N
    have rNd : R.Nodup := List.pairwise_map.mpr (nd.imp (fun ne eq => ne (wrap_injective C eq)))
    have rFirst : ∀ w∈R, First o w := by
      intro w hw
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hw
      exact wrap_first C p
    have tail : ∀ p∈P, L≤length p.word := by
      intro p hp
      obtain ⟨a,q,src,k,w⟩ := mem_rowPaths hp
      rw [w]
      simpa [length] using late a q
    have z := uniform_tail C s u (show 0≤s by grind) hs up hu B L P R nd
      (conn i N) tail (fun p hp=>List.mem_map.mpr ⟨p,hp,rfl⟩)
    have y := OrderedRing.mul_le_mul_of_nonneg_left (ret R rNd rFirst) (power_nonneg up L)
    have e := IsPreorder.le_trans _ _ _ (IsPreorder.le_trans _ _ _ z y) budget
    apply Classical.byContradiction
    intro bad
    have lt := show ε < (P.map fun p=> (s*u)^length p.word).sum by grind
    have q := OrderedRing.mul_lt_mul_of_pos_left lt (power_pos s sp B)
    grind

theorem selected_col_norm (good : Good A) (Q : Edge d→Prop) [DecidablePred Q]
    (safe : ∀ e, Q e→e.src≠o ∧ e.dst≠o) (C : Connectors A o)
    (s u M ε : K) (sp : 0<s) (hs : s≤1) (up : 0≤u) (hu : u≤1) (en : 0≤ε)
    (B L : Nat) (budget : u^L*M≤s^B*ε) (ret : FirstMassBound A o s M)
    (conn : ∀ (i : Fin d) N p, p∈colPaths Q safe i N → connectorLen C p≤B)
    (late : ∀ a : Letter A, Q a.edge→L≤a.edge.extra+1) :
    NormBound (s*u) ε (fun i j=>selectedAdj A Q j i) := by
  intro N i
  cases N with
  | zero =>
    have z (j : Fin d) : mass (s*u) (selectedAdj A Q j i) 0=0 := rfl
    rw [sum_zero _ z]; exact en
  | succ N =>
    rw [←colPaths_mass good Q safe i N (s*u)]
    let P := colPaths (A:=A) Q safe i N
    let R := P.map (wrap C)
    have nd := colPaths_nodup (A:=A) Q safe i N
    have rNd : R.Nodup := List.pairwise_map.mpr (nd.imp (fun ne eq => ne (wrap_injective C eq)))
    have rFirst : ∀ w∈R, First o w := by
      intro w hw
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hw
      exact wrap_first C p
    have tail : ∀ p∈P, L≤length p.word := by
      intro p hp
      obtain ⟨a,q,src,k,w⟩ := mem_colPaths hp
      rw [w]
      simpa [length] using late a q
    have z := uniform_tail C s u (show 0≤s by grind) hs up hu B L P R nd
      (conn i N) tail (fun p hp=>List.mem_map.mpr ⟨p,hp,rfl⟩)
    have y := OrderedRing.mul_le_mul_of_nonneg_left (ret R rNd rFirst) (power_nonneg up L)
    have e := IsPreorder.le_trans _ _ _ (IsPreorder.le_trans _ _ _ z y) budget
    apply Classical.byContradiction
    intro bad
    have lt := show ε < (P.map fun p=> (s*u)^length p.word).sum by grind
    have q := OrderedRing.mul_lt_mul_of_pos_left lt (power_pos s sp B)
    grind

end SFTDimension.ReturnPathMass

namespace SFTDimension.CoreExtract
open Rectangle CoreSchedule Lean.Grind Semiring Std SeriesInverse AnalyticMatrix
open IntegralRounding (sum sum_zero sum_add magnitude power_nonneg)
open ReturnPathMass hiding Path
attribute [local instance] Semiring.natCast Ring.intCast
variable {c h n E t : Nat} {X : State c} {o : Fin c} {D : Fin X.rank → Nat}
variable {K : Type} [CommRing K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]

def Nonhub (X : State c) (o : Fin c) (e : Edge X.rank) : Prop :=
  e.src≠X.hub o ∧ e.dst≠X.hub o

def PrincipalEdge (X : State c) (D : Fin X.rank→Nat) (e : Edge X.rank) : Prop :=
  c≤e.src.val ∧ e.src=e.dst ∧ e.extra+1=D e.src

def OldEdge (X : State c) (o : Fin c) (e : Edge X.rank) : Prop :=
  Nonhub X o e ∧ e.src.val<c ∧ e.dst.val<c

def PrincipalNonhub (X : State c) (o : Fin c) (D : Fin X.rank→Nat) (e : Edge X.rank) : Prop :=
  Nonhub X o e ∧ PrincipalEdge X D e

def MarkTail (X : State c) (o : Fin c) (D : Fin X.rank→Nat) (e : Edge X.rank) : Prop :=
  Nonhub X o e ∧ (c≤e.src.val ∨ c≤e.dst.val) ∧ ¬PrincipalEdge X D e

instance : DecidablePred (Nonhub X o) := fun e=>by unfold Nonhub; infer_instance
instance : DecidablePred (PrincipalEdge X D) := fun e=>by unfold PrincipalEdge; infer_instance
instance : DecidablePred (OldEdge X o) := fun e=>by unfold OldEdge; infer_instance
instance : DecidablePred (PrincipalNonhub X o D) := fun e=>by unfold PrincipalNonhub; infer_instance
instance : DecidablePred (MarkTail X o D) := fun e=>by unfold MarkTail; infer_instance

/-- Zero row and column at the hub; the remaining block is the true
hub-deleted adjacency. The zero row is only padding for convenient indexing. -/
def deletion (X : State c) (o : Fin c) : M K X.rank := selectedAdj X.table (Nonhub X o)

def oldAdj (X : State c) (o : Fin c) : M K X.rank := selectedAdj X.table (OldEdge X o)

def principalAdj (X : State c) (o : Fin c) (D : Fin X.rank→Nat) : M K X.rank :=
  selectedAdj X.table (PrincipalNonhub X o D)

def markTailAdj (X : State c) (o : Fin c) (D : Fin X.rank→Nat) : M K X.rank :=
  selectedAdj X.table (MarkTail X o D)

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] in
theorem deletion_split : deletion (K:=K) X o =
    add (principalAdj X o D) (add (oldAdj X o) (markTailAdj X o D)) := by
  funext i j k
  cases k with
  | zero => change (0:K)=0+(0+0); grind
  | succ k =>
    unfold deletion principalAdj oldAdj markTailAdj add
    change (if Nonhub X o ⟨i,j,k⟩ then (X.table ⟨i,j,k⟩:K) else 0)=
      (if PrincipalNonhub X o D ⟨i,j,k⟩ then (X.table ⟨i,j,k⟩:K) else 0)+
      ((if OldEdge X o ⟨i,j,k⟩ then (X.table ⟨i,j,k⟩:K) else 0)+
       (if MarkTail X o D ⟨i,j,k⟩ then (X.table ⟨i,j,k⟩:K) else 0))
    by_cases nonhub : Nonhub X o ⟨i,j,k⟩
    · by_cases old : i.val<c ∧ j.val<c
      · have np : ¬PrincipalEdge X D ⟨i,j,k⟩ := fun p=>by have := p.1; simp only at this; omega
        have nm : ¬(c≤i.val ∨ c≤j.val) := by omega
        simp [PrincipalNonhub,OldEdge,MarkTail,nonhub,old,np,nm]
        grind
      · have m : c≤i.val ∨ c≤j.val := by omega
        by_cases p : PrincipalEdge X D ⟨i,j,k⟩
        · simp [PrincipalNonhub,OldEdge,MarkTail,nonhub,old,p,m]; grind
        · simp [PrincipalNonhub,OldEdge,MarkTail,nonhub,old,p,m]; grind
    · simp [PrincipalNonhub,OldEdge,MarkTail,nonhub]; grind

theorem Mark.old_adj_bound (g : Mark X o D h n E t) (clr : Cleared o X h)
    (s u M ε : K) (sp : 0<s) (hs : s≤1) (up : 0≤u) (hu : u≤1) (en : 0≤ε)
    (budget : u^(h+1)*M≤s^(2*(E+1))*ε) (ret : FirstMassBound X.table (X.hub o) s M) :
    NormBound (s*u) ε (oldAdj X o) := by
  apply selected_norm X.good (OldEdge X o) (fun _ q=>q.1) g.reserved s u M ε sp hs up hu en
    (2*(E+1)) (h+1) budget ret
  · intro i N p hp
    obtain ⟨a,q,src,k,w⟩ := mem_rowPaths hp
    have d : p.dst.val=a.edge.dst := by
      have e := p.path
      rw [w] at e
      exact e.2.symm
    rw [g.connector_ordinary p (by rw [d]; exact q.2.2)]
    omega
  · intro a q
    exact g.ordinary_edge clr a q.1.1 q.1.2 q.2.1 q.2.2

theorem Mark.mark_tail_bound (g : Mark X o D h n E t)
    (s u M ε : K) (sp : 0<s) (hs : s≤1) (up : 0≤u) (hu : u≤1) (en : 0≤ε)
    (budget : u^(n+1)*M≤s^(2*(E+1)+h)*ε) (ret : FirstMassBound X.table (X.hub o) s M) :
    NormBound (s*u) ε (markTailAdj X o D) := by
  apply selected_norm X.good (MarkTail X o D) (fun _ q=>q.1) g.reserved s u M ε sp hs up hu en
    (2*(E+1)+h) (n+1) budget ret
  · intro i N p hp; exact g.reserved_bound p
  · intro a q
    exact g.nonprincipal_edge a q.1.1 q.1.2 q.2.1 q.2.2

theorem Mark.principal_adj_bound (g : Mark X o D h n E t) (hn : h≤n)
    (r : K) (rp : 0≤r) (r1 : r≤1) : NormBound r r (principalAdj X o D) := by
  intro N i
  cases N with
  | zero =>
    have z (j : Fin X.rank) : mass r (principalAdj X o D i j) 0=0 := rfl
    rw [sum_zero _ z]; exact rp
  | succ N =>
    rw [principalAdj,←rowPaths_mass X.good (PrincipalNonhub X o D) (fun _ q=>q.1) i N]
    let P := rowPaths (A:=X.table) (PrincipalNonhub X o D) (fun _ q=>q.1) i N
    have all_eq : ∀ p∈P,∀ q∈P,p=q := by
      intro p hp q hq
      obtain ⟨a,qa,ai,k,aw⟩ := mem_rowPaths hp
      obtain ⟨b,qb,bi,l,bw⟩ := mem_rowPaths hq
      have ab := g.principal_unique hn qa.2 qb.2 (ai.trans bi.symm)
      subst b
      have psrc : p.src.val=a.edge.src := by
        have z := p.path; rw [aw] at z; exact z.1.symm
      have qsrc : q.src.val=a.edge.src := by
        have z := q.path; rw [bw] at z; exact z.1.symm
      have pdst : p.dst.val=a.edge.dst := by
        have z := p.path; rw [aw] at z; exact z.2.symm
      have qdst : q.dst.val=a.edge.dst := by
        have z := q.path; rw [bw] at z; exact z.2.symm
      have es : p.src=q.src := Subtype.ext (psrc.trans qsrc.symm)
      have et : p.dst=q.dst := Subtype.ext (pdst.trans qdst.symm)
      have ew := aw.trans bw.symm
      cases p; cases q; simp_all
    have nd : P.Nodup := rowPaths_nodup _ _ _ _
    have le : ∀ p∈P,r^length p.word≤r := by
      intro p hp
      obtain ⟨a,q,ai,k,w⟩ := mem_rowPaths hp
      have pos : 1≤length p.word := by rw [w]; simp [length]
      have z := StableTrackingNorm.power_antitone r rp r1 pos
      rw [pow_one] at z
      exact z
    change (P.map fun p=>r^length p.word).sum≤r
    cases pp : P with
    | nil => simp; exact rp
    | cons a l =>
      have emp : l=[] := by
        cases e : l with
        | nil => rfl
        | cons b l' =>
          have ha : a∈P := by rw [pp]; simp
          have hb : b∈P := by rw [pp,e]; simp
          have eq := all_eq a ha b hb
          rw [pp,e] at nd
          exact False.elim ((List.nodup_cons.mp nd).1 (by simp [eq]))
      rw [emp]
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Semiring.add_zero]
      exact le a (by rw [pp]; simp)

/-- The marked spectator rank is unrestricted. Independent precisions
h and n control the two tails, while each principal loop costs at
most r in the row norm. This is the actual deleted adjacency, not
identity padding or a determinant estimate. -/
theorem Mark.deletion_bound (g : Mark X o D h n E t) (clr : Cleared o X h) (hn : h≤n)
    (s u M a b : K) (sp : 0<s) (hs : s≤1) (up : 0≤u) (hu : u≤1)
    (ap : 0≤a) (bp : 0≤b) (bud₁ : u^(h+1)*M≤s^(2*(E+1))*a)
    (bud₂ : u^(n+1)*M≤s^(2*(E+1)+h)*b)
    (ret : FirstMassBound X.table (X.hub o) s M) :
    NormBound (s*u) ((s*u)+(a+b)) (deletion X o) := by
  have rp : 0≤s*u := OrderedRing.mul_nonneg (by grind) up
  have r1 : s*u≤1 := by
    have z := OrderedRing.mul_le_mul_of_nonneg_left hu (show 0≤s by grind)
    rw [mul_one] at z
    exact IsPreorder.le_trans _ _ _ z hs
  rw [deletion_split (D:=D)]
  exact norm_add rp (g.principal_adj_bound hn _ rp r1)
    (norm_add rp (g.old_adj_bound clr s u M a sp hs up hu ap bud₁ ret)
      (g.mark_tail_bound s u M b sp hs up hu bp bud₂ ret))

theorem Mark.deletion_inverse_bound (g : Mark X o D h n E t) (clr : Cleared o X h) (hn : h≤n)
    (s u M a b C : K) (sp : 0<s) (hs : s≤1) (up : 0≤u) (hu : u≤1)
    (ap : 0≤a) (bp : 0≤b) (cp : 0≤C)
    (bud₁ : u^(h+1)*M≤s^(2*(E+1))*a) (bud₂ : u^(n+1)*M≤s^(2*(E+1)+h)*b)
    (ret : FirstMassBound X.table (X.hub o) s M) (small : 1+((s*u)+(a+b))*C≤C) :
    NormBound (s*u) C (seriesSum (deletion X o)) := by
  have rp : 0≤s*u := OrderedRing.mul_nonneg (by grind) up
  have bb : 0≤s*u+(a+b) := by grind
  apply sum_norm_any rp bb cp small (g.deletion_bound clr hn s u M a b sp hs up hu ap bp bud₁ bud₂ ret)
  intro i j k late
  have eq : k=0 := by omega
  subst k
  rfl

theorem Mark.old_adj_col_bound (g : Mark X o D h n E t) (clr : Cleared o X h)
    (s u M ε : K) (sp : 0<s) (hs : s≤1) (up : 0≤u) (hu : u≤1) (en : 0≤ε)
    (budget : u^(h+1)*M≤s^(2*(E+1))*ε) (ret : FirstMassBound X.table (X.hub o) s M) :
    NormBound (s*u) ε (fun i j=>oldAdj X o j i) := by
  apply selected_col_norm X.good (OldEdge X o) (fun _ q=>q.1) g.reserved s u M ε sp hs up hu en
    (2*(E+1)) (h+1) budget ret
  · intro i N p hp
    obtain ⟨a,q,src,k,w⟩ := mem_colPaths hp
    have d : p.dst.val=a.edge.dst := by
      have e := p.path
      rw [w] at e
      exact e.2.symm
    rw [g.connector_ordinary p (by rw [d]; exact q.2.2)]
    omega
  · intro a q
    exact g.ordinary_edge clr a q.1.1 q.1.2 q.2.1 q.2.2

theorem Mark.mark_tail_col_bound (g : Mark X o D h n E t)
    (s u M ε : K) (sp : 0<s) (hs : s≤1) (up : 0≤u) (hu : u≤1) (en : 0≤ε)
    (budget : u^(n+1)*M≤s^(2*(E+1)+h)*ε) (ret : FirstMassBound X.table (X.hub o) s M) :
    NormBound (s*u) ε (fun i j=>markTailAdj X o D j i) := by
  apply selected_col_norm X.good (MarkTail X o D) (fun _ q=>q.1) g.reserved s u M ε sp hs up hu en
    (2*(E+1)+h) (n+1) budget ret
  · intro i N p hp; exact g.reserved_bound p
  · intro a q
    exact g.nonprincipal_edge a q.1.1 q.1.2 q.2.1 q.2.2

theorem Mark.principal_adj_col_bound (g : Mark X o D h n E t) (hn : h≤n)
    (r : K) (rp : 0≤r) (r1 : r≤1) : NormBound r r (fun i j=>principalAdj X o D j i) := by
  intro N i
  cases N with
  | zero =>
    have z (j : Fin X.rank) : mass r (principalAdj X o D j i) 0=0 := rfl
    rw [sum_zero _ z]; exact rp
  | succ N =>
    rw [principalAdj,←colPaths_mass X.good (PrincipalNonhub X o D) (fun _ q=>q.1) i N]
    let P := colPaths (A:=X.table) (PrincipalNonhub X o D) (fun _ q=>q.1) i N
    have all_eq : ∀ p∈P,∀ q∈P,p=q := by
      intro p hp q hq
      obtain ⟨a,qa,ai,k,aw⟩ := mem_colPaths hp
      obtain ⟨b,qb,bi,l,bw⟩ := mem_colPaths hq
      have ab := g.principal_unique hn qa.2 qb.2 (qa.2.2.1.trans ((ai.trans bi.symm).trans qb.2.2.1.symm))
      subst b
      have psrc : p.src.val=a.edge.src := by
        have z := p.path; rw [aw] at z; exact z.1.symm
      have qsrc : q.src.val=a.edge.src := by
        have z := q.path; rw [bw] at z; exact z.1.symm
      have pdst : p.dst.val=a.edge.dst := by
        have z := p.path; rw [aw] at z; exact z.2.symm
      have qdst : q.dst.val=a.edge.dst := by
        have z := q.path; rw [bw] at z; exact z.2.symm
      have es : p.src=q.src := Subtype.ext (psrc.trans qsrc.symm)
      have et : p.dst=q.dst := Subtype.ext (pdst.trans qdst.symm)
      have ew := aw.trans bw.symm
      cases p; cases q; simp_all
    have nd : P.Nodup := colPaths_nodup _ _ _ _
    have le : ∀ p∈P,r^length p.word≤r := by
      intro p hp
      obtain ⟨a,q,ai,k,w⟩ := mem_colPaths hp
      have pos : 1≤length p.word := by rw [w]; simp [length]
      have z := StableTrackingNorm.power_antitone r rp r1 pos
      rw [pow_one] at z
      exact z
    change (P.map fun p=>r^length p.word).sum≤r
    cases pp : P with
    | nil => simp; exact rp
    | cons a l =>
      have emp : l=[] := by
        cases e : l with
        | nil => rfl
        | cons b l' =>
          have ha : a∈P := by rw [pp]; simp
          have hb : b∈P := by rw [pp,e]; simp
          have eq := all_eq a ha b hb
          rw [pp,e] at nd
          exact False.elim ((List.nodup_cons.mp nd).1 (by simp [eq]))
      rw [emp]
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Semiring.add_zero]
      exact le a (by rw [pp]; simp)

theorem Mark.deletion_col_bound (g : Mark X o D h n E t) (clr : Cleared o X h) (hn : h≤n)
    (s u M a b : K) (sp : 0<s) (hs : s≤1) (up : 0≤u) (hu : u≤1)
    (ap : 0≤a) (bp : 0≤b) (bud₁ : u^(h+1)*M≤s^(2*(E+1))*a)
    (bud₂ : u^(n+1)*M≤s^(2*(E+1)+h)*b)
    (ret : FirstMassBound X.table (X.hub o) s M) :
    NormBound (s*u) ((s*u)+(a+b)) (fun i j=>deletion X o j i) := by
  have rp : 0≤s*u := OrderedRing.mul_nonneg (by grind) up
  have r1 : s*u≤1 := by
    have z := OrderedRing.mul_le_mul_of_nonneg_left hu (show 0≤s by grind)
    rw [mul_one] at z
    exact IsPreorder.le_trans _ _ _ z hs
  rw [deletion_split (D:=D)]
  exact norm_add rp (g.principal_adj_col_bound hn _ rp r1)
    (norm_add rp (g.old_adj_col_bound clr s u M a sp hs up hu ap bud₁ ret)
      (g.mark_tail_col_bound s u M b sp hs up hu bp bud₂ ret))

theorem Mark.deletion_inverse_col_bound (g : Mark X o D h n E t) (clr : Cleared o X h) (hn : h≤n)
    (s u M a b C : K) (sp : 0<s) (hs : s≤1) (up : 0≤u) (hu : u≤1)
    (ap : 0≤a) (bp : 0≤b) (cp : 0≤C)
    (bud₁ : u^(h+1)*M≤s^(2*(E+1))*a) (bud₂ : u^(n+1)*M≤s^(2*(E+1)+h)*b)
    (ret : FirstMassBound X.table (X.hub o) s M) (small : 1+((s*u)+(a+b))*C≤C) :
    NormBound (s*u) C (seriesSum (fun i j=>deletion X o j i)) := by
  have rp : 0≤s*u := OrderedRing.mul_nonneg (by grind) up
  have bb : 0≤s*u+(a+b) := by grind
  apply sum_norm_any rp bb cp small (g.deletion_col_bound clr hn s u M a b sp hs up hu ap bp bud₁ bud₂ ret)
  intro i j k late
  have eq : k=0 := by omega
  subst k
  rfl

#print axioms Mark.deletion_col_bound
#print axioms Mark.deletion_inverse_col_bound
#print axioms Mark.deletion_bound
#print axioms Mark.deletion_inverse_bound
end SFTDimension.CoreExtract
