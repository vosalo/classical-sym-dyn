import SFTDimension.UnitFirstMassBudget
import SFTDimension.RankFreeColumnBounds

/-! A finite block contraction of the nonhub matrix at radius s
yields an explicit full first-return mass. The full graph need not
be contractive. No eigenvector theorem is used. -/
namespace SFTDimension.ReturnRenewal.UnitChart
open Rectangle ReturnPathMass Lean.Grind Semiring Std AnalyticMatrix
open SeriesInverse RankFreeColumnBounds
open IntegralRounding (sum sum_add sum_pick sum_zero power_nonneg)
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
variable {G : Graph} {d : Nat} (C : UnitChart G d)
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]

def deletionRow (s : K) (i j : Fin d) : K :=
  if i=C.hub ∨ j=C.hub then 0 else (C.count i j:K)*s

def applyRow (s : K) (v : Fin d→K) (i : Fin d) : K :=
  IntegralRounding.sum d (fun j=>C.deletionRow s i j*v j)

def iterRow (s : K) : Nat→Fin d→K
  | 0 => fun _=>1
  | n+1 => C.applyRow s (iterRow s n)

def stock (s : K) : Nat→Fin d→K
  | 0 => fun _=>0
  | n+1 => fun i=>stock s n i+C.iterRow s n i

theorem deletionRow_nonneg {s : K} (sp : 0≤s) (i j : Fin d) :
    0≤C.deletionRow s i j := by
  unfold deletionRow
  split
  · exact IsPreorder.le_refl _
  · exact OrderedRing.mul_nonneg OrderedRing.natCast_nonneg sp

theorem applyRow_add (s : K) (v w : Fin d→K) (i : Fin d) :
    C.applyRow s (fun j=>v j+w j) i = C.applyRow s v i+C.applyRow s w i := by
  unfold applyRow
  have eq : (fun j=>C.deletionRow s i j*(v j+w j))=
      (fun j=>C.deletionRow s i j*v j+C.deletionRow s i j*w j) := by
    funext j; rw [left_distrib]
  rw [eq,sum_add]

theorem applyRow_zero (s : K) (i : Fin d) : C.applyRow s (fun _=>0) i=0 := by
  unfold applyRow
  exact sum_zero _ (fun j=>mul_zero _)

theorem iterRow_nonneg {s : K} (sp : 0≤s) (n : Nat) (i : Fin d) :
    0≤C.iterRow s n i := by
  induction n generalizing i with
  | zero=>exact OrderedRing.zero_le_one
  | succ n ih=>
    change 0≤C.applyRow s (C.iterRow s n) i
    unfold applyRow
    exact sum_nonneg (fun j=>OrderedRing.mul_nonneg (C.deletionRow_nonneg sp i j) (ih j))

theorem stock_nonneg {s : K} (sp : 0≤s) (n : Nat) (i : Fin d) :
    0≤C.stock s n i := by
  induction n with
  | zero=>exact IsPreorder.le_refl _
  | succ n ih=>
    change 0≤C.stock s n i+C.iterRow s n i
    have q:=C.iterRow_nonneg sp n i
    grind

theorem stock_shift (s : K) (n : Nat) (i : Fin d) :
    C.stock s n i+C.iterRow s n i = 1+C.applyRow s (C.stock s n) i := by
  induction n with
  | zero=>change 0+1=1+C.applyRow s (fun _=>0) i; rw [C.applyRow_zero]; grind
  | succ n ih=>
    change (C.stock s n i+C.iterRow s n i)+C.applyRow s (C.iterRow s n) i =
      1+C.applyRow s (fun j=>C.stock s n j+C.iterRow s n j) i
    rw [C.applyRow_add,ih]
    grind

theorem stock_margin (s : K) (n : Nat) {δ : K}
    (contract : ∀i,C.iterRow s n i≤1-δ) (i : Fin d) :
    C.applyRow s (C.stock s n) i+δ≤C.stock s n i := by
  have q:=C.stock_shift s n i
  have p:=contract i
  grind

/-- Fill the hub boundary value separately. The nonhub margin pays
the one-step exit term. -/
def solution (s z : K) (n : Nat) (i : Fin d) : K :=
  if i=C.hub then 1 else z*C.stock s n i

theorem solution_budget (s z : K) (n : Nat) {δ : K}
    (_sp : 0≤s) (zp : 0≤z)
    (contract : ∀i,C.iterRow s n i≤1-δ)
    (pay : ∀i,i≠C.hub→(C.count i C.hub:K)*s≤z*δ)
    (i : Fin d) (ne : i≠C.hub) :
    IntegralRounding.sum d (fun j=>(C.count i j:K)*s*C.solution s z n j)≤C.solution s z n i := by
  have eq (j : Fin d) : (C.count i j:K)*s*C.solution s z n j=
      (if j=C.hub then (C.count i C.hub:K)*s else 0)+z*(C.deletionRow s i j*C.stock s n j) := by
    by_cases q:j=C.hub
    · subst j; simp [solution,deletionRow,ne]; grind
    · simp [solution,deletionRow,ne,q]; grind
  simp only [eq,sum_add,sum_pick,sum_scalar_mul]
  change (C.count i C.hub:K)*s+z*C.applyRow s (C.stock s n) i≤_
  have h:=OrderedRing.mul_le_mul_of_nonneg_left (C.stock_margin s n contract i) zp
  rw [left_distrib] at h
  rw [solution,if_neg ne]
  have p:=pay i ne
  grind

theorem firstMass_of_contraction (s : K) (n : Nat) (δ : K)
    (sp : 0≤s) (dp : 0<δ)
    (contract : ∀i,C.iterRow s n i≤1-δ) :
    ∃ M : K,0≤M ∧ FullFirstMassBound C.table C.hub s M := by
  let T:=IntegralRounding.sum d (fun i=>(C.count i C.hub:K)*s)
  have Tp : 0≤T := sum_nonneg (fun i=>OrderedRing.mul_nonneg OrderedRing.natCast_nonneg sp)
  let z:=(1+T)/δ
  have zp : 0≤z := by
    unfold z
    rw [Field.div_eq_mul_inv]
    exact OrderedRing.mul_nonneg (by have q:=OrderedRing.zero_le_one (R:=K);grind)
      (Field.IsOrdered.inv_nonneg_iff.mpr (by grind))
  have zδ : z*δ=1+T := by unfold z; rw [Field.div_mul_cancel (show δ≠0 by grind)]
  have pay (i : Fin d) (_ : i≠C.hub) : (C.count i C.hub:K)*s≤z*δ := by
    rw [zδ]
    have p : (C.count i C.hub:K)*s≤T := by
      rw [←sum_pick i ((C.count i C.hub:K)*s)]
      apply sum_mono
      intro j
      split
      · next e=>subst j; exact IsPreorder.le_refl _
      · exact OrderedRing.mul_nonneg OrderedRing.natCast_nonneg sp
    have one := OrderedRing.zero_le_one (R:=K)
    grind
  let W:=C.solution s z n
  have wn (i : Fin d) : 0≤W i := by
    unfold W solution
    split
    · exact OrderedRing.zero_le_one
    · exact OrderedRing.mul_nonneg zp (C.stock_nonneg sp n i)
  have wh : W C.hub=1 := by unfold W solution; rw [if_pos rfl]
  let M:=IntegralRounding.sum d (fun j=>(C.count C.hub j:K)*s*W j)
  exact ⟨M,sum_nonneg (fun j=>OrderedRing.mul_nonneg (OrderedRing.mul_nonneg OrderedRing.natCast_nonneg sp) (wn j)),
    C.firstMass_of_matrix s W sp wn wh (C.solution_budget s z n sp zp contract pay)⟩

#print axioms stock_margin
#print axioms firstMass_of_contraction
end SFTDimension.ReturnRenewal.UnitChart
