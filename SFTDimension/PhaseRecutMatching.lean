import SFTDimension.PhasePrincipalSG

/-! Literal matching of the capped charts identifies each principal
orbit with the inverse of the one common chosen recut permutation.
The caps preserve numbered diagonal streams at their original clock;
this physical condition is essential. -/
namespace SFTDimension.PhaseSupply
open Rectangle Retiming IsolatedInventory Bipartite PeriodBound
open Periodic
open PreparedActualExistence CommonHubMatching
open Lean.Grind Semiring Std AnalyticMatrix
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {m n : Nat} {A : Mat m m} {B : Mat n n}
variable {P : PreparedPair A B}
variable (T : Skeleton P K)
variable (p : System (Basis.count T.Q.durations))
    (comm : ∀j,Commutes (p j))
def leftNormal (hn : T.h≤T.n) :
    Normal T.Q.Y.table (T.Q.Y.hub T.o) T.Q.durations T.h :=
  RichExtract.normal T.Q.left_mark hn T.Q.left_clear

theorem principal_same {k : Nat} (hn : T.h≤T.n)
    (x : Points (Basis.count T.Q.durations k) k) :
    Retiming.Same (Inventory.principal (leftNormal T hn) k x)
      (Inventory.principal (rightNormal T hn) k x) :=
  Supply.orbit_same
    (x:=Inventory.name (leftNormal T hn) k x.1)
    (y:=Inventory.name (rightNormal T hn) k x.1) rfl rfl x.2.val

def DiagPreserving {d : Nat} {A B : Counts d}
    (f : RankTiling.Iso (lab A) (lab B)) : Prop :=
  ∀ {X : Words A},Tiled (lab A) X→Diagonal X→Retiming.Same X (f.act X)

theorem same_eq {d : Nat} {A : Counts d} {X Y : Words A} (h : Retiming.Same X Y) : X=Y := by
  funext i z
  apply propext
  constructor
  · intro hx
    obtain ⟨y,hy,he,hn⟩:=h.1 i z hx
    rwa [Letter.ext he hn] at hy
  · intro hy
    obtain ⟨x,hx,he,hn⟩:=h.2 i z hy
    rwa [Letter.ext he hn] at hx

variable {T p comm}
variable (hn : T.h≤T.n) (J : T.Candidate (phaseChoice T p comm))
variable (leftDiag : DiagPreserving J.leftCap) (rightDiag : DiagPreserving J.rightCap)

include leftDiag rightDiag in
/-- Forward recut on the right, with both caps, implements the same
named periodic action. Neither cap introduces field-dependent phase. -/
theorem candidate_principal {k : Nat} (x : Points (Basis.count T.Q.durations k) k) :
    Retiming.Same
      (J.leftCap.act (Inventory.principal (leftNormal T hn) k ((p k).act x)))
      (J.rightCap.act (J.recut.act (Inventory.principal (rightNormal T hn) k x))) := by
  obtain ⟨y,he,hi,ha⟩ := recut_action hn J x
  have act : J.recut.act (Inventory.principal (rightNormal T hn) k x)=
      orbit y ((p k).act x).2.val := ha
  have diag : y.edge.src=y.edge.dst := by rw [he]; rfl
  have hl := leftDiag
    (orbit_tiled (x:=Inventory.name (leftNormal T hn) k ((p k).act x).1) rfl ((p k).act x).2.val)
    (orbit_diag (x:=Inventory.name (leftNormal T hn) k ((p k).act x).1) rfl ((p k).act x).2.val)
  have hr := rightDiag (orbit_tiled diag ((p k).act x).2.val)
    (orbit_diag diag ((p k).act x).2.val)
  have edge : y.edge=(Inventory.name (leftNormal T hn) k ((p k).act x).1).edge := by
    change y.edge=arc _ _ (T.Q.durations (Basis.label T.Q.durations k ((p k).act x).1))
    rw [Basis.duration ((p k).act x).1,he]
  have names : Retiming.Same (Inventory.principal (leftNormal T hn) k ((p k).act x))
      (orbit y ((p k).act x).2.val) := Supply.orbit_same edge hi _
  rw [act]
  exact Retiming.Same.trans ⟨hl.2,hl.1⟩ (Retiming.Same.trans names hr)

include leftDiag rightDiag in
/-- Pulling literal matching back through the right recut reverses
its chosen action on principal points. The proof uses injectivity of
the actual caps and recut, not uniqueness of lengths alone. -/
theorem candidate_pullback {k : Nat} (x : Points (Basis.count T.Q.durations k) k)
    (Y : Words T.Q.right) (ty : Tiled (lab T.Q.right) Y)
    (same : Retiming.Same
      (J.leftCap.act (Inventory.principal (leftNormal T hn) k x))
      (J.rightCap.act (J.recut.act Y))) :
    Y=Inventory.principal (rightNormal T hn) k ((p k).undo x) := by
  let z := (p k).undo x
  have know := candidate_principal hn J leftDiag rightDiag z
  have e : (p k).act z=x := (p k).right x
  rw [e] at know
  have a : Retiming.Same (J.rightCap.act (J.recut.act Y))
      (J.rightCap.act (J.recut.act (Inventory.principal (rightNormal T hn) k z))) :=
    Retiming.Same.trans ⟨same.2,same.1⟩ know
  have eq := same_eq a
  have pr : Tiled (lab T.Q.right) (Inventory.principal (rightNormal T hn) k z) :=
    orbit_tiled rfl _
  have u := congrArg J.rightCap.inv eq
  rw [J.rightCap.left (J.recut.good ty),J.rightCap.left (J.recut.good pr)] at u
  have w := congrArg J.recut.inv u
  rw [J.recut.left ty,J.recut.left pr] at w
  exact w

#print axioms candidate_principal
#print axioms candidate_pullback
end SFTDimension.PhaseSupply
