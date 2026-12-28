import SFTDimension.MarkedDeletionMass
import SFTDimension.RestrictedDrain

/-! A one-sided variable-depth hub sweep. Old nonhub rows are retained
exactly, so their exit norm can be controlled by the original short
entrance connectors. New entrances are controlled by appending the
unchanged exits, using depth chosen separately for every destination. -/
namespace SFTDimension.MarkedBorder
open Rectangle
variable {d : Nat} {A B : Counts d} {o : Fin d}

def Entry (o : Fin d) (L : Fin d→Nat) (i : Edge d) : Prop :=
  i.src=o ∧ i.dst≠o ∧ i.extra<L i.dst

instance : DecidablePred (Entry o L) := fun i=>by unfold Entry; infer_instance

def reserve (A : Counts d) (o : Fin d) (L : Fin d→Nat) : Counts d :=
  fun i=>if Entry o L i then 0 else A i

/-- Only selected hub departures are drained. All high edges survive,
and the entire nonhub table, including exits to hub, is unchanged. -/
theorem variable_drain (good : Good A) (fin : IsolateShort.FiniteTable A)
    (L : Fin d→Nat) (H : Nat) (bound : ∀ i,L i≤H) :
    ∃ B, RestrictedDrain.Route (Entry o L) A B ∧ Retiming.Passage o A B ∧
      IsolateShort.FiniteTable B ∧
      (∀ i, Entry o L i→B i=0) ∧
      (∀ i, ¬Entry o L i→A i≤B i) ∧
      (∀ i : Edge d, i.src≠o→B i=A i) := by
  have gp : Good (reserve A o L) := by
    intro i; unfold reserve; split
    · omega
    · exact good i
  have lo : ∀ i, reserve A o L i≤A i := by
    intro i; unfold reserve; split
    · exact good i
    · omega
  obtain ⟨B,rt,loB,ze⟩ := RestrictedDrain.prepare_upto
    (ok:=Entry o L) (P:=reserve A o L) gp lo H
    (fun i a eq=>a.2.1 (eq.symm.trans a.1))
  refine ⟨B,rt,rt.passage fin o (fun _ a=>a.2.1),rt.finite fin,?_,?_,?_⟩
  · intro i a
    have q := bound i.dst
    rw [ze i (by have := a.2.2; omega) a,reserve,if_pos a]
  · intro i a; have q := loB i; rwa [reserve,if_neg a] at q
  · intro i a; exact rt.stays_row i (fun j b eq=>a (eq.symm.trans b.1))

end SFTDimension.MarkedBorder

namespace SFTDimension.ReturnPathMass
open Rectangle Lean.Grind Semiring Std AnalyticMatrix SeriesInverse AddCommMonoid AddCommGroup
open IntegralRounding (sum sum_zero sum_add magnitude power_nonneg)
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
variable {d : Nat} {A : Counts d} {o : Fin d}
variable {K : Type} [CommRing K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]

def edgeLetters (Q : Edge d→Prop) [DecidablePred Q] (e : Edge d) : List (Letter A) :=
  if Q e then
    (List.finRange (A e).toNat).map fun idx =>
      ⟨e,idx.val,by have := idx.isLt; omega⟩
  else []

def colLetters (Q : Edge d→Prop) [DecidablePred Q] (j : Fin d) (N : Nat) : List (Letter A) :=
  (List.finRange d).flatMap fun i =>
    (List.finRange N).flatMap fun k => edgeLetters (A:=A) Q ⟨i,j,k.val⟩

theorem mem_edgeLetters {Q : Edge d→Prop} [DecidablePred Q]
    {e : Edge d} {a : Letter A} (m : a∈edgeLetters Q e) : Q e ∧ a.edge=e := by
  unfold edgeLetters at m
  split at m
  next q =>
    obtain ⟨idx,_,rfl⟩ := List.mem_map.mp m
    exact ⟨q,rfl⟩
  next _ => simp at m

theorem mem_colLetters {Q : Edge d→Prop} [DecidablePred Q]
    {j : Fin d} {N : Nat} {a : Letter A} (m : a∈colLetters Q j N) :
    Q a.edge ∧ a.edge.dst=j ∧ a.edge.extra<N := by
  obtain ⟨i,_,mi⟩ := List.mem_flatMap.mp m
  obtain ⟨k,_,mk⟩ := List.mem_flatMap.mp mi
  obtain ⟨q,e⟩ := mem_edgeLetters mk
  exact ⟨e.symm ▸ q,congrArg Edge.dst e,by rw [e]; exact k.isLt⟩

private theorem nd_range (m : Nat) : (List.finRange m).Nodup := by
  refine List.pairwise_iff_getElem.mpr ?_
  intro x y _ _ h e
  have := congrArg Fin.val e
  simp only [List.getElem_finRange, Fin.val_cast] at this
  omega

theorem edgeLetters_nodup (Q : Edge d→Prop) [DecidablePred Q] (e : Edge d) :
    (edgeLetters (A:=A) Q e).Nodup := by
  unfold edgeLetters
  split
  next h =>
    refine List.pairwise_map.mpr (List.Pairwise.imp ?_ (nd_range _))
    intro i j ne eq
    exact ne (Fin.ext (congrArg Letter.idx eq))
  next _ => simp

theorem colLetters_nodup (Q : Edge d→Prop) [DecidablePred Q] (j : Fin d) (N : Nat) :
    (colLetters (A:=A) Q j N).Nodup := by
  unfold colLetters
  apply List.pairwise_flatMap.mpr
  constructor
  · intro i _
    apply List.pairwise_flatMap.mpr
    constructor
    · intro k _
      exact edgeLetters_nodup Q _
    · apply (nd_range N).imp
      intro k l ne x hx y hy eq
      subst y
      obtain ⟨_,ae⟩ := mem_edgeLetters hx
      obtain ⟨_,be⟩ := mem_edgeLetters hy
      exact ne (Fin.ext (congrArg Edge.extra (ae.symm.trans be)))
  · apply (nd_range d).imp
    intro i i' ne x hx y hy eq
    subst y
    obtain ⟨k,_,hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨l,_,hy⟩ := List.mem_flatMap.mp hy
    obtain ⟨_,ae⟩ := mem_edgeLetters hx
    obtain ⟨_,be⟩ := mem_edgeLetters hy
    exact ne (congrArg Edge.src (ae.symm.trans be))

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

theorem edgeLetters_mass (good : Good A) (Q : Edge d→Prop) [DecidablePred Q]
    (e : Edge d) (r : K) :
    ((edgeLetters (A:=A) Q e).map fun p=>r^(p.edge.extra+1)).sum =
      if Q e then ((A e:K)*r^(e.extra+1)) else 0 := by
  unfold edgeLetters
  split
  next q =>
    rw [List.map_map]
    change ((List.finRange (A e).toNat).map fun _ => r^(e.extra+1)).sum = _
    rw [sum_constant,List.length_finRange,←Ring.intCast_natCast,Int.toNat_of_nonneg (good e)]
  next _ => rfl

theorem colLetters_mass (good : Good A) (Q : Edge d→Prop) [DecidablePred Q]
    (i : Fin d) (N : Nat) (r : K) :
    ((colLetters (A:=A) Q i N).map fun p=>r^(p.edge.extra+1)).sum =
      sum d (fun j=>mass r (selectedAdj A Q j i) (N+1)) := by
  unfold colLetters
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
  rw [edgeLetters_mass good]
  change (if Q ⟨j,i,k.val⟩ then (A ⟨j,i,k.val⟩:K)*r^(k.val+1) else 0) =
    magnitude (if Q ⟨j,i,k.val⟩ then (A ⟨j,i,k.val⟩:K) else 0)*r^(k.val+1)
  split
  next q =>
    have p : 0≤(A ⟨j,i,k.val⟩:K) := OrderedRing.nonneg_intCast_of_nonneg _ (good _)
    rw [magnitude,if_pos p]
  next _ => simp [magnitude]; grind

end SFTDimension.ReturnPathMass

namespace SFTDimension.ReturnPathMass
open Rectangle Lean.Grind Semiring Std AnalyticMatrix SeriesInverse AddCommMonoid AddCommGroup
open IntegralRounding (sum sum_zero sum_add magnitude power_nonneg)
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
variable {d : Nat} {A : Counts d} {o : Fin d}
variable {K : Type} [CommRing K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]

/-- First return words including a direct hub-to-hub letter. -/
def FirstOrLoop (o : Fin d) (w : List (Letter A)) : Prop :=
  First o w ∨ ∃ a : Letter A, w=[a] ∧ a.edge.src=o ∧ a.edge.dst=o

def FullFirstMassBound (A : Counts d) (o : Fin d) (s M : K) : Prop :=
  ∀ R : List (List (Letter A)), R.Nodup → (∀ w∈R, FirstOrLoop o w) →
    (R.map fun w=>s^length w).sum ≤ M

theorem FullFirstMassBound.first {s M : K} (b : FullFirstMassBound A o s M) : FirstMassBound A o s M :=
  fun R nd h => b R nd (fun w hw=>Or.inl (h w hw))

private theorem power_pos (s : K) (sp : 0<s) (n : Nat) : 0<s^n := by
  induction n with
  | zero => rw [pow_zero]; exact OrderedRing.zero_lt_one
  | succ n ih => rw [pow_succ]; exact OrderedRing.mul_pos ih sp

private theorem pow_mul (s u : K) (n : Nat) : (s*u)^n=s^n*u^n := by
  induction n with
  | zero => simp [pow_zero]; grind
  | succ n ih => simp only [pow_succ,ih]; grind

/-- A rank-free bound for actual letter families injected into hub first
returns with overhead at most B and constituent degree at least L. -/
theorem letter_mass_tail
    (startEnd : Letter A→List (Letter A)) (inj : Function.Injective startEnd)
    (s u M ε : K) (sp : 0<s) (hs : s≤1) (up : 0≤u) (hu : u≤1)
    (B L : Nat) (budget : u^L*M≤s^B*ε) (ret : FullFirstMassBound A o s M)
    (P : List (Letter A)) (nd : P.Nodup)
    (first : ∀ a∈P,FirstOrLoop o (startEnd a))
    (connect : ∀ a∈P, length (startEnd a)≤B+(a.edge.extra+1))
    (late : ∀ a∈P,L≤a.edge.extra+1) :
    (P.map fun a=>(s*u)^(a.edge.extra+1)).sum≤ε := by
  have main (a : Letter A) (ha : a∈P) :
      s^B * (s*u)^(a.edge.extra+1) ≤ u^L * s^length (startEnd a) := by
    have e := StableTrackingNorm.power_antitone s (show 0≤s by grind) hs (connect a ha)
    rw [pow_add] at e
    have f := StableTrackingNorm.power_antitone u up hu (late a ha)
    have g := OrderedRing.mul_le_mul_of_nonneg_right e (power_nonneg up (a.edge.extra+1))
    have h := OrderedRing.mul_le_mul_of_nonneg_left f (power_nonneg (show 0≤s by grind) (length (startEnd a)))
    rw [pow_mul]
    grind
  have fold : ∀ ps : List (Letter A), ps⊆P →
      s^B*(ps.map fun a=>(s*u)^(a.edge.extra+1)).sum≤
        u^L*(ps.map fun a=>s^length (startEnd a)).sum := by
    intro ps sub
    induction ps with
    | nil => simp [Semiring.mul_zero]; grind
    | cons a ps ih =>
      simp only [List.map_cons,List.sum_cons,left_distrib]
      exact OrderedAdd.add_le_add (main a (sub (by simp))) (ih (fun _ hx=>sub (by simp [hx])))
  have rNd : (P.map startEnd).Nodup := List.pairwise_map.mpr (nd.imp (fun ne eq=>ne (inj eq)))
  have rFirst : ∀ w∈P.map startEnd, FirstOrLoop o w := by
    intro w hw; obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hw; exact first a ha
  have r := OrderedRing.mul_le_mul_of_nonneg_left (ret _ rNd rFirst) (power_nonneg up L)
  rw [List.map_map] at r
  have e := IsPreorder.le_trans _ _ _ (IsPreorder.le_trans _ _ _ (fold P (fun _ h=>h)) r) budget
  apply Classical.byContradiction
  intro bad
  have lt := show ε<(P.map fun a=>(s*u)^(a.edge.extra+1)).sum by grind
  have q := OrderedRing.mul_lt_mul_of_pos_left lt (power_pos s sp B)
  grind

/-- Append a chosen exit, retaining the actual entrance letter name. -/
def appendExit (C : Other o→Letter A) (a : Letter A) : List (Letter A) :=
  if h : a.edge.dst≠o then [a,C ⟨a.edge.dst,h⟩] else [a]

/-- Prepend a chosen entrance, retaining the actual exit letter name. -/
def prependEntry (C : Other o→Letter A) (a : Letter A) : List (Letter A) :=
  if h : a.edge.src≠o then [C ⟨a.edge.src,h⟩,a] else [a]

theorem appendExit_injective (C : Other o→Letter A) : Function.Injective (appendExit C) := by
  intro a b eq
  unfold appendExit at eq
  split at eq <;> split at eq <;> simp_all

theorem prependEntry_injective (C : Other o→Letter A) : Function.Injective (prependEntry C) := by
  intro a b eq
  unfold prependEntry at eq
  split at eq <;> split at eq <;> simp_all

theorem appendExit_first (C : Other o→Letter A)
    (atC : ∀ v, (C v).edge.src=v.val ∧ (C v).edge.dst=o)
    (a : Letter A) (src : a.edge.src=o) (dst : a.edge.dst≠o) :
    First o (appendExit C a) := by
  unfold appendExit; rw [dif_pos dst]
  let b := C ⟨a.edge.dst,dst⟩
  have bb := atC ⟨a.edge.dst,dst⟩
  refine ⟨by simp,?_,a,b,[],rfl,by simp,dst,?_⟩
  · exact ⟨src,bb⟩
  · exact bb.1 ▸ dst

theorem prependEntry_first (C : Other o→Letter A)
    (atC : ∀ v, (C v).edge.src=o ∧ (C v).edge.dst=v.val)
    (a : Letter A) (src : a.edge.src≠o) (dst : a.edge.dst=o) :
    First o (prependEntry C a) := by
  unfold prependEntry; rw [dif_pos src]
  let b := C ⟨a.edge.src,src⟩
  have bb := atC ⟨a.edge.src,src⟩
  refine ⟨by simp,?_,b,a,[],rfl,by simp,?_,src⟩
  · exact ⟨bb.1,bb.2.symm,dst⟩
  · exact bb.2 ▸ src

end SFTDimension.ReturnPathMass

namespace SFTDimension.ReturnPathMass
open Rectangle Lean.Grind Semiring Std AnalyticMatrix SeriesInverse AddCommMonoid AddCommGroup
open IntegralRounding (sum sum_zero sum_add magnitude power_nonneg)
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
variable {d : Nat} {A : Counts d} {o : Fin d}
variable {K : Type} [CommRing K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]

theorem selected_letter_col_norm
    (good : Good A) (Q : Edge d→Prop) [DecidablePred Q]
    (startEnd : Letter A→List (Letter A)) (inj : Function.Injective startEnd)
    (s u M ε : K) (sp : 0<s) (hs : s≤1) (up : 0≤u) (hu : u≤1) (en : 0≤ε)
    (B L : Fin d→Nat) (budget : ∀ j,u^(L j)*M≤s^(B j)*ε)
    (ret : FullFirstMassBound A o s M)
    (first : ∀ a : Letter A,Q a.edge→FirstOrLoop o (startEnd a))
    (connect : ∀ a : Letter A,Q a.edge→length (startEnd a)≤B a.edge.dst+(a.edge.extra+1))
    (late : ∀ a : Letter A,Q a.edge→L a.edge.dst≤a.edge.extra+1) :
    NormBound (s*u) ε (fun i j=>selectedAdj A Q j i) := by
  intro N i
  cases N with
  | zero =>
    have z (j : Fin d) : mass (s*u) (selectedAdj A Q j i) 0=0 := rfl
    rw [sum_zero _ z]; exact en
  | succ N =>
    rw [←colLetters_mass good Q i N (s*u)]
    let P := colLetters (A:=A) Q i N
    apply letter_mass_tail startEnd inj s u M ε sp hs up hu (B i) (L i)
      (budget i) ret P (colLetters_nodup Q i N)
    · intro a ha; exact first a (mem_colLetters ha).1
    · intro a ha; have m := mem_colLetters ha
      simpa only [m.2.1] using connect a m.1
    · intro a ha; have m := mem_colLetters ha
      simpa only [m.2.1] using late a m.1

def Exits (o : Fin d) (e : Edge d) : Prop := e.src≠o ∧ e.dst=o
def Entries (o : Fin d) (e : Edge d) : Prop := e.src=o ∧ e.dst≠o
def HubLoops (o : Fin d) (e : Edge d) : Prop := e.src=o ∧ e.dst=o

instance : DecidablePred (Exits o) := fun e=>by unfold Exits; infer_instance
instance : DecidablePred (Entries o) := fun e=>by unfold Entries; infer_instance
instance : DecidablePred (HubLoops o) := fun e=>by unfold HubLoops; infer_instance

/-- All exits enter one hub column; a short original entrance
injects each named exit into a distinct first return. -/
theorem exit_col_bound
    (good : Good A) (C : Other o→Letter A)
    (atC : ∀ v, (C v).edge.src=o ∧ (C v).edge.dst=v.val)
    (short : ∀ v,(C v).edge.extra+1≤b)
    (s u M ε : K) (sp : 0<s) (hs : s≤1) (up : 0≤u) (hu : u≤1) (en : 0≤ε)
    (budget : M≤s^b*ε) (ret : FullFirstMassBound A o s M) :
    NormBound (s*u) ε (fun i j=>selectedAdj A (Exits o) j i) := by
  refine selected_letter_col_norm good (Exits o) (prependEntry C)
    (prependEntry_injective C) s u M ε sp hs up hu en (fun _=>b) (fun _=>0)
    ?_ ret ?_ ?_ ?_
  · intro j; simpa only [pow_zero,one_mul] using budget
  · intro a q; exact Or.inl (prependEntry_first C atC a q.1 q.2)
  · intro a q
    unfold prependEntry; rw [dif_pos q.1]
    have z := short ⟨a.edge.src,q.1⟩
    simp [length]; omega
  · intro a q; change 0≤a.edge.extra+1; omega

/-- Each entrance is charged only to its destination column, whose
fixed exit may be long. Its own delay can be chosen compensating that
length. This permits variable-depth preparation rather than choosing
the number of marks before knowing a rank-dependent estimate. -/
theorem entry_col_bound
    (good : Good A) (C : Other o→Letter A)
    (atC : ∀ v, (C v).edge.src=v.val ∧ (C v).edge.dst=o)
    (B L : Fin d→Nat) (short : ∀ v,(C v).edge.extra+1≤B v.val)
    (deep : ∀ i : Edge d, Entries o i→i.extra<L i.dst→A i=0)
    (s u M ε : K) (sp : 0<s) (hs : s≤1) (up : 0≤u) (hu : u≤1) (en : 0≤ε)
    (budget : ∀ j,u^(L j+1)*M≤s^(B j)*ε)
    (ret : FullFirstMassBound A o s M) :
    NormBound (s*u) ε (fun i j=>selectedAdj A (Entries o) j i) := by
  apply selected_letter_col_norm good (Entries o) (appendExit C)
    (appendExit_injective C) s u M ε sp hs up hu en B (fun v=>L v+1) budget ret
  · intro a q; exact Or.inl (appendExit_first C atC a q.1 q.2)
  · intro a q
    unfold appendExit; rw [dif_pos q.2]
    have z := short ⟨a.edge.dst,q.2⟩
    change (C ⟨a.edge.dst,q.2⟩).edge.extra+1≤B a.edge.dst at z
    simp [length]; omega
  · intro a q
    have pos := a.ok
    by_cases h : a.edge.extra<L a.edge.dst
    · have e := deep a.edge q h; omega
    · omega

theorem hub_loop_col_bound
    (good : Good A) (s u M : K) (sp : 0<s) (hs : s≤1) (up : 0≤u) (hu : u≤1)
    (mp : 0≤M) (ret : FullFirstMassBound A o s M) :
    NormBound (s*u) M (fun i j=>selectedAdj A (HubLoops o) j i) := by
  refine selected_letter_col_norm good (HubLoops o) (fun a=>[a])
    (by intro a b eq; exact (List.cons.inj eq).1) s u M M sp hs up hu mp
    (fun _=>0) (fun _=>0) ?_ ret ?_ ?_ ?_
  · intro j; simp only [pow_zero,one_mul,IsPreorder.le_refl]
  · intro a q; exact Or.inr ⟨a,rfl,q.1,q.2⟩
  · intro a q; simp [length]
  · intro a q; change 0≤a.edge.extra+1; omega

end SFTDimension.ReturnPathMass

namespace SFTDimension.MarkedBorder
open Rectangle CoreSchedule Lean.Grind Semiring Std AnalyticMatrix SeriesInverse AddCommMonoid
open IntegralRounding (sum sum_zero sum_add magnitude power_nonneg)
open ReturnPathMass hiding Path
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
variable {d : Nat} {A B : Counts d} {o : Fin d}
variable {K : Type} [CommRing K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]

def Nonhub (o : Fin d) (e : Edge d) : Prop := e.src≠o ∧ e.dst≠o
instance : DecidablePred (Nonhub o) := fun e=>by unfold Nonhub; infer_instance

def fullAdj (A : Counts d) : M K d := selectedAdj A (fun _=>True)

/-- Four disjoint actual adjacency blocks, with no counting factors
from embedding subsets into the full rank. -/
theorem full_split :
    fullAdj (K:=K) A = add (selectedAdj A (Nonhub o))
      (add (selectedAdj A (Exits o)) (add (selectedAdj A (Entries o)) (selectedAdj A (HubLoops o)))) := by
  funext i j k
  cases k with
  | zero => change (0:K)=0+(0+(0+0)); grind
  | succ k =>
    unfold fullAdj selectedAdj add Nonhub Exits Entries HubLoops
    by_cases h : i=o <;> by_cases q : j=o <;> simp [h,q] <;> grind

/-- Row preservation implies exact preservation of selected series blocks. -/
theorem selected_row_preservation (Q : Edge d→Prop) [DecidablePred Q]
    (only : ∀ i,Q i→i.src≠o) (same : ∀ i : Edge d,i.src≠o→B i=A i) :
    selectedAdj (K:=K) B Q=selectedAdj A Q := by
  funext i j k
  cases k with
  | zero => rfl
  | succ k =>
    change (if Q ⟨i,j,k⟩ then (B ⟨i,j,k⟩:K) else 0) =
      (if Q ⟨i,j,k⟩ then (A ⟨i,j,k⟩:K) else 0)
    split
    next h => rw [same _ (only _ h)]
    next _ => rfl

theorem full_col_bound_from_blocks
    (r a b e m : K) (rp : 0≤r)
    (nonhub : NormBound r a (fun i j=>selectedAdj A (Nonhub o) j i))
    (exit : NormBound r b (fun i j=>selectedAdj A (Exits o) j i))
    (entry : NormBound r e (fun i j=>selectedAdj A (Entries o) j i))
    (loop : NormBound r m (fun i j=>selectedAdj A (HubLoops o) j i)) :
    NormBound r (a+(b+(e+m))) (fun i j=>fullAdj A j i) := by
  rw [full_split (o:=o)]
  exact norm_add rp nonhub (norm_add rp exit (norm_add rp entry loop))

/-- The actual full chart admits a dimension-independent column-sum
bound. This bound is conditional on the common full first-return mass
premise after the chosen hub-preserving route; the route itself and
preservation of all nonhub rows are supplied without any conjugacy
assumption between the two systems. -/
theorem variable_drain_col_bound
    {c h n E t : Nat} {X : State c} {v : Fin c} {D : Fin X.rank→Nat}
    (g : CoreExtract.Mark X v D h n E t) (clr : Cleared v X h) (hn : h≤n)
    (L : Fin X.rank→Nat) (H : Nat) (bound : ∀ i,L i≤H)
    (s u M a b e x : K) (sp : 0<s) (hs : s≤1) (up : 0≤u) (hu : u≤1)
    (ap : 0≤a) (bp : 0≤b) (ep : 0≤e) (xp : 0≤x) (mp : 0≤M)
    (bud₁ : u^(h+1)*M≤s^(2*(E+1))*a)
    (bud₂ : u^(n+1)*M≤s^(2*(E+1)+h)*b)
    (budExit : M≤s^(E+1)*x)
    (budEntry : ∀ j,u^(L j+1)*M≤s^(E+D j+1)*e)
    (ret : FullFirstMassBound X.table (X.hub v) s M) :
    ∃ B, RestrictedDrain.Route (Entry (X.hub v) L) X.table B ∧
      Retiming.Passage (X.hub v) X.table B ∧ IsolateShort.FiniteTable B ∧
      (∀ i, Entry (X.hub v) L i→B i=0) ∧
      (∀ i, ¬Entry (X.hub v) L i→X.table i≤B i) ∧
      (∀ i : Edge X.rank, i.src≠X.hub v→B i=X.table i) ∧
      (FullFirstMassBound B (X.hub v) s M→
        NormBound (s*u) (s*u+(a+b)+(x+(e+M))) (fun i j=>fullAdj B j i)) := by
  obtain ⟨B,rt,pass,fin,zero,lower,same⟩ := variable_drain (o:=X.hub v) X.good X.finite L H bound
  refine ⟨B,rt,pass,fin,zero,lower,same,?_⟩
  intro newret
  have good := rt.good
  have nbound := g.deletion_col_bound clr hn s u M a b sp hs up hu ap bp bud₁ bud₂ ret.first
  have xbound := exit_col_bound X.good g.reserved.start g.reserved.start_at
    (b:=E+1) (fun _=>Nat.le_refl _) s u M x sp hs up hu xp budExit ret
  let exit (w : Other (X.hub v)) : Letter B :=
    ⟨⟨w.val,X.hub v,E+D w.val⟩,0,by
      rw [same _ w.property]
      exact (g.connectors w.val w.property 0 (Nat.zero_le _)).2⟩
  have ebound := entry_col_bound good exit (fun _=>⟨rfl,rfl⟩)
    (fun j=>E+D j+1) L (fun _=>Nat.le_refl _)
    (fun i q late=>zero i ⟨q.1,q.2,late⟩)
    s u M e sp hs up hu ep budEntry newret
  have mbound := hub_loop_col_bound good s u M sp hs up hu mp newret
  have nb : selectedAdj (K:=K) B (Nonhub (X.hub v))=CoreExtract.deletion X v :=
    selected_row_preservation _ (fun _ q=>q.1) same
  have xb : selectedAdj (K:=K) B (Exits (X.hub v))=selectedAdj X.table (Exits (X.hub v)) :=
    selected_row_preservation _ (fun _ q=>q.1) same
  apply full_col_bound_from_blocks (o:=X.hub v) (s*u) (s*u+(a+b)) x e M
    (OrderedRing.mul_nonneg (by grind) up)
  · rw [nb]; exact nbound
  · rw [xb]; exact xbound
  · exact ebound
  · exact mbound

#print axioms variable_drain
#print axioms ReturnPathMass.letter_mass_tail
#print axioms ReturnPathMass.exit_col_bound
#print axioms ReturnPathMass.entry_col_bound
#print axioms variable_drain_col_bound
end SFTDimension.MarkedBorder
