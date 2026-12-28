import SFTDimension.PhaseRecutAvoid
import SFTDimension.PreparedActualCorollaries
import SFTDimension.ReturnCorrespondence

/-! A zero-phase candidate is a physical baseline for periodic
matching only, not a purported conjugacy between the input shifts.
The following consequences hold for an arbitrary supplied exact
literal matching on the old capped tables. -/
namespace SFTDimension.PhaseSupply
open Rectangle Retiming IsolatedInventory Bipartite PeriodBound
open Periodic PeriodicAction
open PreparedActualExistence CommonHubMatching
open Lean.Grind Semiring Std AnalyticMatrix
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {m n : Nat} {A : Mat m m} {B : Mat n n}
variable {P : PreparedPair A B} {T : Skeleton P K}
variable {v : T.PhaseChoice} (J : T.Candidate v)

theorem leftDiag : DiagPreserving J.leftCap := by
  obtain ⟨f,eq,keep,_⟩:=J.leftCapStrong
  rw [eq]
  exact keep.diag

theorem rightDiag : DiagPreserving J.rightCap := by
  obtain ⟨f,eq,keep,_⟩:=J.rightCapStrong
  rw [eq]
  exact keep.diag

noncomputable section
/-- Actual single-rank cap on the left. -/
def leftCode : Conj T.Q.Y.table J.L.P.old := J.leftCapStrong.choose
def rightCapCode : Conj J.Z J.R.P.old := J.rightCapStrong.choose
/-- Recut THEN right cap, in the same integer clock. -/
def rightCode : Conj T.Q.right J.R.P.old := J.recut.thenIso (rightCapCode J)

theorem leftCode_act (X : Words T.Q.Y.table) :
    (leftCode J).act X=J.leftCap.act X := by
  rw [J.leftCapStrong.choose_spec.1]
  rfl

theorem rightCode_act (X : Words T.Q.right) :
    (rightCode J).act X=J.rightCap.act (J.recut.act X) := by
  rw [J.rightCapStrong.choose_spec.1]
  rfl

theorem leftCode_keep : ClockPreserving (T.Q.Y.hub T.o) (leftCode J) :=
  J.leftCapStrong.choose_spec.2.1.visit

theorem leftCode_local : IntervalLocal (T.Q.Y.hub T.o) (leftCode J) :=
  J.leftCapStrong.choose_spec.2.2

theorem rightCode_keep : ClockPreserving (T.Q.Y.hub T.o) (rightCode J) :=
  ClockPreserving.thenIso J.keep J.rightCapStrong.choose_spec.2.1.visit

theorem rightCode_local : IntervalLocal (T.Q.Y.hub T.o) (rightCode J) :=
  J.localRecut.clock_thenIso J.keep J.rightCapStrong.choose_spec.2.2

open HubRenewal
variable {k : Nat}
variable (eq : ∀j : Edge T.Q.Y.rank,j.extra<k→J.L.P.old j=J.R.P.old j)

/-- Any literal matching of a candidate induces one common
lengthwise return-word correspondence on the pre-cap charts.
It is defined by the composed actual codes and the short equality
of table multiplicities, not selected point-by-point. -/
def shortCorrespondence : ShortBijections T.Q.Y.table T.Q.right (T.Q.Y.hub T.o) k :=
  ((codeCorrespondence (leftCode J) (leftCode_keep J) k).comp
    (commonCorrespondence eq)).comp
      (codeCorrespondence (rightCode J) (rightCode_keep J) k).flip

theorem literal_short_corresponds {X : Words T.Q.Y.table} {Y : Words T.Q.right}
    (tx : Tiled (lab T.Q.Y.table) X) (ty : Tiled (lab T.Q.right) Y)
    (same : Retiming.Same (J.leftCap.act X) (J.rightCap.act (J.recut.act Y))) :
    Corresponds (shortCorrespondence J eq) X Y := by
  have e : Retiming.Same ((leftCode J).act X) ((rightCode J).act Y) := by
    rw [leftCode_act,rightCode_act]
    exact same
  have l := code_corresponds (leftCode J) (leftCode_keep J) (K:=k) (leftCode_local J) tx
  have r := code_corresponds (rightCode J) (rightCode_keep J) (K:=k) (rightCode_local J) ty
  exact (l.comp (literal_corresponds eq e)).comp (r.flip ty)

end

variable (hn : T.h≤T.n)
variable (J₀ : T.Candidate T.zeroPhase)

theorem baseline_principal_same {k : Nat}
    (x : Points (Basis.count T.Q.durations k) k) :
    Retiming.Same
      (J₀.leftCap.act (Inventory.principal (leftNormal T hn) k x))
      (J₀.rightCap.act (J₀.recut.act (Inventory.principal (rightNormal T hn) k x))) := by
  let z := Inventory.name (rightNormal T hn) k x.1
  obtain ⟨y,ys,yt,ye,yi,act⟩ := J₀.rotation z rfl x.2.val
  change y.edge.src=z.edge.src at ys
  change y.edge.dst=z.edge.dst at yt
  change J₀.recut.act (orbit z x.2.val)=orbit y (x.2.val+(0:Nat)) at act
  simp only [Int.natCast_zero,Int.add_zero] at act
  have diag : y.edge.src=y.edge.dst := ys.trans yt.symm
  have hl := leftDiag J₀
    (orbit_tiled (x:=Inventory.name (leftNormal T hn) k x.1) rfl x.2.val)
    (orbit_diag (x:=Inventory.name (leftNormal T hn) k x.1) rfl x.2.val)
  have hr := rightDiag J₀ (orbit_tiled diag x.2.val) (orbit_diag diag x.2.val)
  have he : y.edge=(Inventory.name (leftNormal T hn) k x.1).edge :=
    Edge.ext ys yt ye
  have names : Retiming.Same (Inventory.principal (leftNormal T hn) k x)
      (orbit y x.2.val) := Supply.orbit_same he yi _
  change Retiming.Same (J₀.leftCap.act (Inventory.principal (leftNormal T hn) k x))
    (J₀.rightCap.act (J₀.recut.act (orbit z x.2.val)))
  rw [act]
  exact Retiming.Same.trans ⟨hl.2,hl.1⟩ (Retiming.Same.trans names hr)

/-- Baseline identification is forced on principal coordinates by the
literal matching law for the zero-phase candidate; the matching may
be selected by any procedure, and need not extend to an ambient
conjugacy. -/
theorem baseline_basis
    (f : RankTiling.Iso (Rectangle.unit A (Nat.le_refl m)) (lab T.Q.Y.table))
    (g : RankTiling.Iso (Rectangle.unit B (Nat.le_refl n)) (lab T.Q.right))
    {k : Nat} (base : Index A k→Index B k)
    (matchLaw : ∀ x : Index A k,Retiming.Same
        (J₀.leftCap.act (Inventory.code f (OrbitCount.decode A k x).val))
        (J₀.rightCap.act (J₀.recut.act (Inventory.code g (OrbitCount.decode B k
          (base x)).val)))) :
    ∀ x,base (Inventory.embedding f (leftNormal T hn) k x)=
        Inventory.embedding g (rightNormal T hn) k x := by
  intro x
  have e := matchLaw (Inventory.embedding f (leftNormal T hn) k x)
  rw [Inventory.embedding_spec] at e
  have know := baseline_principal_same hn J₀ x
  have same := Retiming.Same.trans ⟨e.2,e.1⟩ know
  have eq := same_eq same
  have tx : Tiled (lab T.Q.right)
      (Inventory.code g (OrbitCount.decode B k (base (Inventory.embedding f (leftNormal T hn) k x))).val) :=
    g.good (tiled _ _)
  have ty : Tiled (lab T.Q.right) (Inventory.principal (rightNormal T hn) k x) := orbit_tiled rfl _
  have u := congrArg J₀.rightCap.inv eq
  rw [J₀.rightCap.left (J₀.recut.good tx),J₀.rightCap.left (J₀.recut.good ty)] at u
  have w := congrArg J₀.recut.inv u
  rw [J₀.recut.left tx,J₀.recut.left ty] at w
  apply OrbitCount.decode_injective B k
  apply Subtype.ext
  apply Inventory.code_inj g
  rw [Inventory.embedding_spec]
  exact w

#print axioms baseline_basis
#print axioms literal_short_corresponds
end SFTDimension.PhaseSupply
