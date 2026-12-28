import SFTDimension.FirstMassTransport

/-! Initial mass source from a positive weighted nonhub super-solution.
The bound is on finite families of distinct named returns, not a series
assuming numerical convergence of the full graph. -/
namespace SFTDimension.ReturnPathMass
open Rectangle Lean.Grind Semiring Std AnalyticMatrix
open IntegralRounding (power_nonneg)
variable {d : Nat} {A : Counts d} {o : Fin d}
set_option linter.unusedSectionVars false
variable {K : Type} [CommRing K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]

def departing (E : List (Letter A)) (u : Fin d) : List (Letter A) :=
  E.filter fun a => a.edge.src == u

def untilWords (E : List (Letter A)) (o : Fin d) : Nat → Fin d → List (List (Letter A))
  | 0,u => if u=o then [[]] else []
  | n+1,u => if u=o then [[]] else
      (departing E u).flatMap fun a => (untilWords E o n a.edge.dst).map fun w => a::w

theorem untilWords_complete {E : List (Letter A)} (all : ∀ a : Letter A,a∈E)
    {w : List (Letter A)} {u : Fin d} (h : Until o u w) {n : Nat}
    (size : w.length≤n) : w∈untilWords E o n u := by
  induction n generalizing u w with
  | zero =>
    have e : w=[] := List.length_eq_zero_iff.mp (by omega)
    subst w
    change u=o at h
    simp [untilWords,h]
  | succ n ih =>
    cases w with
    | nil =>
      change u=o at h
      simp [untilWords,h]
    | cons a w =>
      change u≠o ∧ a.edge.src=u ∧ Until o a.edge.dst w at h
      rw [untilWords,if_neg h.1]
      apply List.mem_flatMap.mpr
      refine ⟨a,?_,List.mem_map.mpr ⟨w,ih h.2.2 (by simp at size;omega),rfl⟩⟩
      simp [departing,all a,h.2.1]

def cap (E : List (Letter A)) (s : K) (W : Fin d→K) (u : Fin d) : K :=
  ((departing E u).map fun a=>s^(a.edge.extra+1)*W a.edge.dst).sum

private theorem list_mono {α : Type} (l : List α) (f g : α→K)
    (h : ∀ a∈l,f a≤g a) : (l.map f).sum≤(l.map g).sum := by
  induction l with
  | nil => simp; grind
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons]
    exact OrderedAdd.add_le_add (h a (by simp)) (ih (fun b hb=>h b (by simp [hb])))

private theorem list_add (l m : List K) : (l++m).sum=l.sum+m.sum := by
  induction l with
  | nil => simp; grind
  | cons a l ih => simp only [List.cons_append,List.sum_cons,ih]; grind

private theorem list_scale {α : Type} (l : List α) (f : α→K) (b : K) :
    (l.map fun a=>b*f a).sum=b*(l.map f).sum := by
  induction l with
  | nil => simp [mul_zero]
  | cons a l ih => simp [ih,left_distrib]

private theorem prefix_mass (a : Letter A) (L : List (List (Letter A))) (s : K) :
    ((L.map (fun w=>a::w)).map fun w=>s^length w).sum =
      s^(a.edge.extra+1)*(L.map fun w=>s^length w).sum := by
  rw [List.map_map,←list_scale]
  apply congrArg List.sum
  apply List.map_congr_left
  intro w _
  change s^((a.edge.extra+1)+length w)=_
  rw [pow_add]

private theorem flat_mass (L : List (Letter A)) (T : Fin d→List (List (Letter A))) (s : K) :
    ((L.flatMap fun a=>(T a.edge.dst).map fun w=>a::w).map fun w=>s^length w).sum =
      (L.map fun a=>s^(a.edge.extra+1)*((T a.edge.dst).map fun w=>s^length w).sum).sum := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [List.flatMap_cons,List.map_append,list_add,prefix_mass,ih]
    simp

theorem untilWords_mass (E : List (Letter A)) (s : K) (W : Fin d→K)
    (hs : 0≤s) (wn : ∀ u,0≤W u) (wh : W o=1)
    (budget : ∀ u,u≠o→cap E s W u≤W u) (n : Nat) (u : Fin d) :
    ((untilWords E o n u).map fun w=>s^length w).sum≤W u := by
  induction n generalizing u with
  | zero =>
    by_cases h : u=o
    · subst u; simp [untilWords,length,wh,pow_zero]; grind
    · simpa [untilWords,h] using wn u
  | succ n ih =>
    by_cases h : u=o
    · subst u; simp [untilWords,length,wh,pow_zero]; grind
    · rw [untilWords,if_neg h,flat_mass]
      apply IsPreorder.le_trans _ _ _ _ (budget u h)
      apply list_mono
      intro a _
      exact OrderedRing.mul_le_mul_of_nonneg_left (ih a.edge.dst) (power_nonneg hs _)

private theorem wordLength_bound (R : List (List (Letter A))) (w : List (Letter A)) (hw : w∈R) :
    w.length≤(R.map List.length).sum := by
  induction R with
  | nil => simp at hw
  | cons q R ih =>
    simp only [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp hw with rfl|hw
    · omega
    · have e := ih hw; omega

/-- Finite budget for all named first returns from a local nonhub
super-solution (hub boundary value 1). -/
theorem firstMass_of_budget (E : List (Letter A)) (all : ∀ a : Letter A,a∈E)
    (s : K) (W : Fin d→K) (hs : 0≤s) (wn : ∀ u,0≤W u) (wh : W o=1)
    (budget : ∀ u,u≠o→cap E s W u≤W u) :
    FullFirstMassBound A o s (cap E s W o) := by
  intro R nd h
  let n := (R.map List.length).sum
  let L := (departing E o).flatMap fun a=>(untilWords E o n a.edge.dst).map fun w=>a::w
  have sub : R⊆L := by
    intro w hw
    have H := first_iff_return.mp (h w hw)
    have bd : w.length≤n := wordLength_bound R w hw
    cases w with
    | nil => exact False.elim H
    | cons a w =>
      apply List.mem_flatMap.mpr
      exact ⟨a,by simp [departing,all a,H.1],List.mem_map.mpr
        ⟨w,untilWords_complete all H.2 (by simp at bd;omega),rfl⟩⟩
  apply IsPreorder.le_trans _ _ _ (mass_subset _ (fun w=>power_nonneg hs _) nd sub)
  dsimp only [L]
  rw [flat_mass]
  apply list_mono
  intro a _
  exact OrderedRing.mul_le_mul_of_nonneg_left
    (untilWords_mass E s W hs wn wh budget n a.edge.dst) (power_nonneg hs _)

#print axioms firstMass_of_budget
end SFTDimension.ReturnPathMass
