import SFTDimension.SeriesBlockComparison
import SFTDimension.PerronMinorStable

/-! The diagonal adjugate entry is determined by the based resolvent and
the determinant, independently of the size and names of the graph.
This gives a common nonzero cofactor, before the choice of a finer
preparation, if the full based return series has been retained. -/
namespace SFTDimension.HubCofactor
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open SeriesAdjugate PerronLift PolynomialEval SeriesBlockComparison
open IntegralRounding (sum sum_zero sum_pick magnitude)
variable {K : Type} [CommRing K] {d e N : Nat}

def resolvent (F : M K d) : M K d := seriesSum (sub I F)

theorem resolvent_inverse {F : M K d} (f : DeepMatrix 1 F) :
    compose F (resolvent F)=I := by
  have delayed : AnalyticMatrix.Delayed 1 (sub I F) := by
    intro i j k hk
    unfold sub add neg I identity
    rw [f i j k hk]
    split <;> grind
  have eq : sub I (sub I F)=F := by
    funext i j n; unfold sub add neg; grind
  unfold resolvent
  have E := seriesSum_left delayed
  rwa [eq] at E

theorem adjugate_resolvent {F : M K d} (f : DeepMatrix 1 F) :
    adjugate F = smul (det F) (resolvent F) := by
  apply cancel_formal f
  rw [adjugate_left,smul_comp_right,resolvent_inverse f]

/-- Equality through a finite cutoff of both scalar invariants suffices,
even if the two presentation ranks are different. -/
theorem hub_cofactor_prefix {F : M K d} {G : M K e} (o : Fin d) (p : Fin e)
    (f : DeepMatrix 1 F) (g : DeepMatrix 1 G)
    (dets : ∀ n, n<N → det F n=det G n)
    (based : ∀ n, n<N → resolvent F o o n=resolvent G p p n) :
    ∀ n, n<N → adjugate F o o n=adjugate G p p n := by
  intro n hn
  rw [adjugate_resolvent f,adjugate_resolvent g]
  exact mul_prefix based dets n hn

theorem hub_cofactor_exact {F : M K d} {G : M K e} (o : Fin d) (p : Fin e)
    (f : DeepMatrix 1 F) (g : DeepMatrix 1 G)
    (dets : det F=det G) (based : resolvent F o o=resolvent G p p) :
    adjugate F o o=adjugate G p p := by
  rw [adjugate_resolvent f,adjugate_resolvent g]
  change mul (resolvent F o o) (det F)=mul (resolvent G p p) (det G)
  rw [dets,based]

theorem hub_cofactor_value {F : M K d} {G : M K e} (o : Fin d) (p : Fin e)
    (f : DeepMatrix 1 F) (g : DeepMatrix 1 G)
    (dets : det F=det G) (based : resolvent F o o=resolvent G p p)
    {ρ x y : K} (a : Eval ρ (adjugate F o o) x) (b : Eval ρ (adjugate G p p) y) :
    x=y := by
  rw [hub_cofactor_exact o p f g dets based] at a
  exact a.unique b

#print axioms hub_cofactor_prefix
#print axioms hub_cofactor_value
end SFTDimension.HubCofactor

namespace SFTDimension.HubCofactor
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open SeriesAdjugate PerronLift PolynomialEval SeriesBlockComparison
open IntegralRounding (sum sum_zero sum_pick magnitude)
variable {K : Type} [CommRing K] {d a n : Nat}

/-- Each elimination inside the deleted matrix can be performed on the
full matrix without changing the distinguished basis row. -/
theorem lift_deleted_sweep (o : Fin (d+1)) {D E : M K d}
    (s : Sweep a n D E) (F : M K (d+1))
    (p : principalDelete F o=D) (row : F o=basis o) :
    ∃ G : M K (d+1), principalDelete G o=E ∧ G o=basis o ∧ det G=det F := by
  induction s generalizing F with
  | stay | idle => exact ⟨F,p,row,rfl⟩
  | @root D i j ne _ =>
    let x := pivot (D i j) (D j j)
    let G := addRow F (skip o i) (skip o j) x
    refine ⟨G,?_,?_,det_addRow _ _ _ _ (fun h=>ne (skip_injective o h))⟩
    · funext u v k
      unfold G principalDelete addRow
      have ij : skip o u=skip o i ↔ u=i := ⟨skip_injective o,congrArg (skip o)⟩
      rw [show F (skip o u) (skip o v)=D u v from congrFun (congrFun p u) v,
        show F (skip o j) (skip o v)=D j v from congrFun (congrFun p j) v]
      by_cases q : u=i
      · rw [if_pos q,if_pos (ij.mpr q)]
      · rw [if_neg q,if_neg (fun eq=>q (ij.mp eq))]
    · funext v k; unfold G addRow; rw [if_neg (Ne.symm (skip_ne o i)),row]
  | trans _ _ ih ih' =>
    obtain ⟨G,g,gr,gd⟩ := ih F p row
    obtain ⟨H,h,hr,hd⟩ := ih' G g gr
    exact ⟨H,h,hr,hd.trans gd⟩

/-- Clear one off-hub entry of the distinguished column. This has no
effect on the deleted matrix and on the basis row. -/
def clearOne (o i : Fin (d+1)) (F : M K (d+1)) : M K (d+1) :=
  if i=o then F else addRow F i o (fun n=>-F i o n)

theorem clearOne_facts (o i : Fin (d+1)) (F : M K (d+1)) (row : F o=basis o) :
    (clearOne o i F) o=basis o ∧ principalDelete (clearOne o i F) o=principalDelete F o ∧
    det (clearOne o i F)=det F ∧
    (∀ j, j≠o → j=i ∨ F j o=(fun _=>0) → (clearOne o i F) j o=(fun _=>0)) := by
  unfold clearOne
  split
  next e =>
    exact ⟨row,rfl,rfl,fun j ne h=>h.elim (fun h=>False.elim (ne (h.trans e))) id⟩
  next ne =>
    refine ⟨?_,?_,det_addRow _ _ _ _ ne,?_⟩
    · funext j k; rw [addRow,if_neg (Ne.symm ne),row]
    · funext u v k; unfold principalDelete addRow
      rw [row,basis,if_neg (Ne.symm (skip_ne o v))]
      rw [SeriesInverse.comm,zero_left]; split <;> grind
    · intro j jo hj; funext k
      rw [addRow]
      split
      next eq =>
        rw [row,basis,if_pos rfl,mul_unit,eq]
        grind
      next eq =>
        exact congrFun (hj.resolve_left eq) k

def clearHub (o : Fin (d+1)) (L : List (Fin (d+1))) (F : M K (d+1)) : M K (d+1) :=
  L.foldl (fun F i=>clearOne o i F) F

theorem clearHub_facts (o : Fin (d+1)) (L : List (Fin (d+1))) (F : M K (d+1))
    (row : F o=basis o) :
    (clearHub o L F) o=basis o ∧ principalDelete (clearHub o L F) o=principalDelete F o ∧
    det (clearHub o L F)=det F ∧
    (∀ j, j≠o → j∈L ∨ F j o=(fun _=>0) → (clearHub o L F) j o=(fun _=>0)) := by
  induction L generalizing F with
  | nil => exact ⟨row,rfl,rfl,fun j _ h=>h.resolve_left (List.not_mem_nil)⟩
  | cons i L ih =>
    obtain ⟨r,p,dt,z⟩ := clearOne_facts o i F row
    obtain ⟨r',p',dt',z'⟩ := ih (clearOne o i F) r
    refine ⟨r',p'.trans p,dt'.trans dt,?_⟩
    intro j ne h
    apply z' j ne
    rcases h with h|h
    · rcases List.mem_cons.mp h with e|e
      · exact Or.inr (z j ne (.inl e))
      · exact Or.inl e
    · exact Or.inr (z j ne (.inr h))

/-- The diagonal adjugate coefficient really is the determinant of
the principal deletion, for arbitrary location of the hub. -/
theorem cofactor_deleted {F : M K (d+1)} (f : DeepMatrix 1 F) (o : Fin (d+1)) :
    adjugate F o o=det (principalDelete F o) := by
  let H := replaceRow F o (basis o)
  have row : H o=basis o := by unfold H replaceRow; simp
  have p : principalDelete H o=principalDelete F o := by
    funext i j; unfold H replaceRow principalDelete; simp only [if_neg (skip_ne o i)]
  have deep := principalDelete_deep o f
  obtain ⟨D,s,diag⟩ := eliminate deep (show 0<1 by omega)
  obtain ⟨G,g,gr,gd⟩ := lift_deleted_sweep o s H p row
  let Z := clearHub o (List.finRange (d+1)) G
  obtain ⟨zr,zp,zd,zc⟩ := clearHub_facts o (List.finRange (d+1)) G gr
  have zdiag : ∀ i j, i≠j → Z i j=fun _=>0 := by
    intro i j ne
    by_cases io : i=o
    · subst i; change (clearHub o (List.finRange (d+1)) G) o j=_
      rw [zr,basis,if_neg ne]
    by_cases jo : j=o
    · subst j; exact zc i io (.inl (by simp))
    obtain ⟨u,eu⟩ := skip_preimage o i io
    obtain ⟨v,ev⟩ := skip_preimage o j jo
    have e : u≠v := fun eq=>ne (eu.symm.trans (eq ▸ ev))
    have z := congrFun (congrFun (zp.trans g) u) v
    unfold principalDelete at z
    rw [eu,ev,diag u v e] at z
    exact z
  change det H=_
  rw [←gd,←zd,det_diagonal_eq_product _ zdiag,←(s.invariant D).1,det_diagonal_eq_product _ diag]
  have z1 : Z o o=unit K := by change (clearHub o _ G) o o=_; rw [zr,basis,if_pos rfl]
  rw [←rowProduct_skip (fun i=>Z i i) o,z1,unit_mul]
  congr 1; funext i
  exact congrFun (congrFun (zp.trans g) i) i

#print axioms cofactor_deleted
end SFTDimension.HubCofactor
