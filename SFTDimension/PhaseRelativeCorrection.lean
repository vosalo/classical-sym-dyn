import SFTDimension.PhaseBaseline
import SFTDimension.RankHubNeutral
import SFTDimension.PeriodicComparisonTransport

/-! The phase correction is selected from a baseline and the target
commuting periodic system, before the actual candidate of that phase
is supplied. Every subsequent candidate with its literal matching
law has the target signed cost through the common protected depth.
No map between the ambient shifts is an input. -/
namespace SFTDimension.PhaseSupply
open Rectangle Retiming IsolatedInventory Bipartite PeriodBound
open Periodic PeriodicAction
open PreparedActualExistence CommonHubMatching
open Lean.Grind Semiring Std AnalyticMatrix
open HubRenewal HubRenewal.RankNeutral
noncomputable section
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {m n : Nat} {A : Mat m m} {B : Mat n n}
variable {P : PreparedPair A B} (T : Skeleton P K)
variable (base target : System (OrbitCount.count A))
variable (hb : ∀j,Commutes (base j)) (ht : ∀j,Commutes (target j))

def relativePhase : T.PhaseChoice :=
  phaseChoice T (inverseReduced (T:=T) (afterInverse base target))
    (inverseReduced_commutes _ (afterInverse_commutes _ _ hb ht))

def indexMap (eq : OrbitCount.count A=OrbitCount.count B)
    (s : System (OrbitCount.count A)) (j : Nat) (x : Index A j) : Index B j :=
  reindex (congrFun eq j) ((s j).act x)

theorem indexMap_inj (eq : OrbitCount.count A=OrbitCount.count B)
    (s : System (OrbitCount.count A)) (j : Nat) : Function.Injective (indexMap eq s j) := by
  intro x y he
  unfold indexMap at he
  have t := congrArg (reindex (congrFun eq j).symm) he
  rw [reindex_back,reindex_back] at t
  have e := congrArg (s j).undo t
  rwa [(s j).left,(s j).left] at e

theorem indexMap_relative (eq : OrbitCount.count A=OrbitCount.count B)
    (s u : System (OrbitCount.count A)) (j : Nat) (x : Index A j) :
    indexMap eq s j ((afterInverse s u j).act x)=indexMap eq u j x := by
  unfold indexMap
  rw [afterInverse_apply]

variable {T}
variable (f : RankTiling.Iso (Rectangle.unit A (Nat.le_refl m)) (lab T.Q.Y.table))
variable (g : RankTiling.Iso (Rectangle.unit B (Nat.le_refl n)) (lab T.Q.right))
variable (eq : OrbitCount.count A=OrbitCount.count B)

/-- A finite family of literal matches at the old capped tables.
The arbitrary high-period part of the supplied periodic system is
irrelevant to this property. -/
def LiteralLaw {v : T.PhaseChoice} (J : T.Candidate v)
    (s : System (OrbitCount.count A)) (L : Nat) : Prop :=
  ∀ j,j≤L→∀ x : Index A j,
    Same (J.leftCap.act (Inventory.code f (OrbitCount.decode A j x).val))
      (J.rightCap.act (J.recut.act (Inventory.code g (OrbitCount.decode B j
        (indexMap eq s j x)).val)))

theorem residual_zero_cost {r : Nat→Nat} (p q : System r)
    (hp : ∀ j,Commutes (p j)) (hq : ∀ j,Commutes (q j))
    {n : Nat} (hn : 0<n) (zero : sg (residual p q) n=0) :
    sg q n=sg p n := by
  have e : (fun j=>composePerm (q j) (residual p q j))=p := by
    funext j
    apply perm_ext_act
    intro x
    change (p j).act ((q j).undo ((q j).act x))=(p j).act x
    rw [(q j).left]
  rw [←e,sg_comp _ _ hq (residual_commutes _ _ hp hq) n hn,zero,Nat.add_zero,
    Nat.mod_eq_of_lt (by unfold sg;exact Nat.mod_lt _ hn)] 

variable {L : Nat}
variable (S : Signed.Supply (OrbitCount.count A) (Basis.count T.Q.durations) T.h)
variable (lh : L≤T.h)
variable (J₀ : T.Candidate T.zeroPhase)
variable (J : T.Candidate (relativePhase T base target hb ht))
variable (actual : System (OrbitCount.count A))
variable (ha : ∀j,Commutes (actual j))
variable (e₀ : ∀ j : Edge T.Q.Y.rank,j.extra<L→J₀.L.P.old j=J₀.R.P.old j)
variable (e₁ : ∀ j : Edge T.Q.Y.rank,j.extra<L→J.L.P.old j=J.R.P.old j)
variable (l₀ : LiteralLaw f g eq J₀ base L)
variable (l₁ : LiteralLaw f g eq J actual L)

include S lh e₀ e₁ l₀ l₁ ha in
/-- The selected phase yields exactly the desired SG of the periodic
bijection between the original shifts, through L. The proof compares
relative action after the inverse baseline, so no orientation or
time-offset assumption is hidden. -/
theorem phase_relative_cost {k : Nat} (kp : 0<k) (kh : k≤L) :
    sg actual k=sg target k := by
  let t := afterInverse base target
  let a := afterInverse base actual
  have tc : ∀j,Commutes (t j) := afterInverse_commutes _ _ hb ht
  have ac : ∀j,Commutes (a j) := afterInverse_commutes _ _ hb ha
  let p := inverseReduced (T:=T) t
  have pc := inverseReduced_commutes (T:=T) t tc
  let q := Inventory.principalSystem f (leftNormal T T.hn) (fun j=>reverse (p j))
  have qc := Inventory.principalSystem_commutes f (leftNormal T T.hn) _
    (fun j=>reverse_commutes _ (pc j))
  have cost : sg q k=sg t k :=
    inverseReduced_cost T.hn f S t tc k kp (by omega)
  have z : sg (residual t a) k=0 := by
    apply finite_relative_zero f (leftCode J) (rightCode J)
      (leftCode_keep J) (rightCode_keep J) (leftCode_local J) (rightCode_local J) e₁
      (shortCorrespondence J₀ e₀) T.Q.Y.good T.Q.Y.finite t q a tc qc ac kp kh cost
    · intro j jp jh x away
      have bb := baseline_basis T.hn J₀ f g (indexMap eq base j) (l₀ j (by omega))
      apply agree_away_at T.hn J f g (indexMap eq base) (indexMap_inj eq base) a
        (leftDiag J) (rightDiag J) j (by omega) bb _ x
      · intro i hit
        exact away ⟨i,hit⟩
      · intro w
        rw [show indexMap eq base j ((a j).act w)=indexMap eq actual j w by
          exact indexMap_relative eq base actual j w]
        exact l₁ j (by omega) w
    · intro j jp jh x hit
      exact principal_hub T.hn f (p:=p) j (by omega) x hit
    · intro j jp jh x hit
      let Y := Inventory.code g (OrbitCount.decode B j (indexMap eq actual j x)).val
      have ty : Tiled (lab T.Q.right) Y := g.good (tiled _ _)
      refine ⟨Y,ty,?_,?_⟩
      · rw [leftCode_act,rightCode_act]
        exact l₁ j (by omega) x
      · apply literal_short_corresponds J₀ e₀ (f.good (tiled _ _)) ty
        change Same (J₀.leftCap.act (Inventory.code f (OrbitCount.decode A j ((a j).act x)).val))
          (J₀.rightCap.act (J₀.recut.act Y))
        have v := l₀ j (by omega) ((a j).act x)
        rw [show indexMap eq base j ((a j).act x)=indexMap eq actual j x by
          exact indexMap_relative eq base actual j x] at v
        exact v
  exact afterInverse_sg_eq base actual target hb ha ht kp
    (residual_zero_cost t a tc ac kp z)

#print axioms phase_relative_cost
end
end SFTDimension.PhaseSupply
