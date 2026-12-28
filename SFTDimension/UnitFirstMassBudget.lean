import SFTDimension.CommonFirstMass

/-! A matrix super-solution on a literal unit chart gives the
first-return budget needed by the paid supplier. All parallel
edge names are explicitly counted once by the finite letter list. -/
namespace SFTDimension.ReturnRenewal.UnitChart
open Rectangle ReturnPathMass Lean.Grind Semiring Std AnalyticMatrix
open IntegralRounding (sum power_nonneg)
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
variable {G : Graph} {d : Nat} (C : UnitChart G d)
variable {K : Type} [CommRing K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]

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

private theorem sum_fins {q : Nat} (f : Fin q→K) :
    IntegralRounding.sum q f=((List.finRange q).map f).sum := by
  induction q with
  | zero => rfl
  | succ q ih =>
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

def edgeList (i j : Fin d) : List (Letter C.table) :=
  (List.finRange (C.count i j)).map fun a=>⟨⟨i,j,0⟩,a.val,by
    simp [UnitChart.table]⟩

def rowList (i : Fin d) : List (Letter C.table) :=
  (List.finRange d).flatMap (C.edgeList i)

def fullList : List (Letter C.table) :=
  (List.finRange d).flatMap C.rowList

theorem mem_fullList (a : Letter C.table) : a∈C.fullList := by
  have ha := C.letter_unit a
  obtain ⟨⟨i,j,k⟩,v,h⟩ := a
  change k=0 at ha
  subst k
  refine List.mem_flatMap.mpr ⟨i,List.mem_finRange _,List.mem_flatMap.mpr ⟨j,List.mem_finRange _,?_⟩⟩
  apply List.mem_map.mpr
  have hv : v<C.count i j := by simpa [UnitChart.table] using h
  exact ⟨⟨v,hv⟩,List.mem_finRange _,rfl⟩

theorem departing_eq (i : Fin d) : departing C.fullList i=C.rowList i := by
  have q (j : Fin d) : (C.rowList j).filter (fun a=>a.edge.src==i)=if j=i then C.rowList j else [] := by
    unfold rowList
    rw [List.filter_flatMap]
    by_cases h : j=i
    · subst j
      rw [if_pos rfl]
      have z (k : Fin d) : (C.edgeList i k).filter (fun a=>a.edge.src==i)=C.edgeList i k := by unfold edgeList; simp
      simp only [z]
    · rw [if_neg h]
      have z (k : Fin d) : (C.edgeList j k).filter (fun a=>a.edge.src==i)=[] := by
        unfold edgeList
        simp [h]
      simp only [z]
      simp
  unfold departing fullList
  rw [List.filter_flatMap]
  simp only [q]
  have x (l : List (Fin d)) (nd : l.Nodup) :
      l.flatMap (fun j=>if j=i then C.rowList j else [])=if i∈l then C.rowList i else [] := by
    induction l with
    | nil => simp
    | cons j l ih =>
      rw [List.flatMap_cons,ih (List.nodup_cons.mp nd).2]
      by_cases ji : j=i
      · subst j
        have no := (List.nodup_cons.mp nd).1
        simp [no]
      · simp [ji,Ne.symm ji]
  rw [x _ (ReturnRenewal.Card.nd _),if_pos (List.mem_finRange _)]

theorem cap_matrix (s : K) (W : Fin d→K) (i : Fin d) :
    cap C.fullList s W i =
      IntegralRounding.sum d (fun j=>(C.count i j:K)*s*W j) := by
  unfold cap
  rw [C.departing_eq]
  unfold rowList
  rw [list_flatMap_sum,sum_fins]
  apply congrArg List.sum
  apply List.map_congr_left
  intro j _
  unfold edgeList
  rw [List.map_map]
  change ((List.finRange (C.count i j)).map fun _=>s^1*W j).sum=_
  rw [sum_constant,List.length_finRange,pow_one,mul_assoc]

/-- Every nonhub row must be a super-solution; no contraction at the
hub itself is required. This is the intended local condition when s
is strictly above the reciprocal full growth rate. -/
theorem firstMass_of_matrix (s : K) (W : Fin d→K)
    (sp : 0≤s) (wn : ∀j,0≤W j) (wh : W C.hub=1)
    (budget : ∀i,i≠C.hub→IntegralRounding.sum d (fun j=>(C.count i j:K)*s*W j)≤W i) :
    FullFirstMassBound C.table C.hub s
      (IntegralRounding.sum d (fun j=>(C.count C.hub j:K)*s*W j)) := by
  rw [←C.cap_matrix]
  apply ReturnPathMass.firstMass_of_budget C.fullList C.mem_fullList s W sp wn wh
  intro i ne
  rw [C.cap_matrix]
  exact budget i ne

#print axioms firstMass_of_matrix
end SFTDimension.ReturnRenewal.UnitChart
