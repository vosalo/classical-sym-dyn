import SFTDimension.PhaseSupplyInventory
import SFTDimension.EmbeddedPeriodicSG

/-! Principal periodic actions are realized by the genuine simultaneous
recut in PreparedActualExistence, not by an abstract weighted graph
permutation. The selected instruction uses a single vertex permutation
and integral displacement function at every period. -/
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

def phaseChoice : T.PhaseChoice where
  phase := (Basis.choice p comm).turn
  perm := (Basis.choice p comm).σ
  ordinary := by
    intro j hj
    exact congrArg Prod.snd (Basis.image_zero p (T.Q.left_mark.ordinary _ hj))
  bounded := by
    intro j
    by_cases hj : 0<T.Q.durations j
    · change (Basis.image p j).2≤T.Q.durations j
      unfold Basis.image Basis.atVertex
      rw [dif_pos hj]
      exact Nat.le_of_lt ((p (T.Q.durations j)).act (atZero hj _)).2.isLt
    · have eq : T.Q.durations j=0 := by omega
      change (Basis.image p j).2≤T.Q.durations j
      rw [Basis.image_zero p eq,eq]
      omega
  fixed := by
    intro j hj
    exact (Basis.choice p comm).fix j (T.Q.left_mark.ordinary j hj)
  dur := by
    intro j
    let C := Basis.choice p comm
    change T.Q.durations (C.σ.undo j)=T.Q.durations j
    have eq := C.dur (C.σ.undo j)
    rw [C.σ.right] at eq
    exact eq.symm

def rightNormal (hn : T.h≤T.n) :
    Normal T.Q.right (T.Q.Y.hub T.o) T.Q.durations T.h :=
  RichExtract.normal T.Q.right_mark hn T.Q.right_clear

variable {T p comm}
def onPrincipal (hn : T.h≤T.n) {k : Nat}
    (x : Points (Basis.count T.Q.durations k) k) : Words T.Q.right :=
  orbit (Inventory.name (rightNormal T hn) k x.1) x.2.val

/-- On each protected principal orbit, the exact simultaneous recut
acts by its prescribed phase and label. This is a timed statement, not
just an orbit-set permutation. -/
theorem recut_action (hn : T.h≤T.n) (J : T.Candidate (phaseChoice T p comm))
    {k : Nat} (x : Points (Basis.count T.Q.durations k) k) :
    ∃ y : Letter J.Z,
      y.edge=arc (Basis.label T.Q.durations k ((p k).act x).1)
        (Basis.label T.Q.durations k ((p k).act x).1) k ∧
      y.idx=0 ∧ J.recut.act (onPrincipal (T:=T) hn x)=orbit y ((p k).act x).2.val := by
  let D := T.Q.durations
  let g := rightNormal T hn
  let v := Basis.label D k x.1
  have dk : D v=k := Basis.duration x.1
  have kp := Basis.positive x.1
  let z := Inventory.name g k x.1
  have zv : z.edge=arc v v (D v) := rfl
  have zi : z.idx=0 := rfl
  have ze : z.edge.src=z.edge.dst := rfl
  obtain ⟨y,ys,yt,ye,yi,act⟩:=J.rotation z ze x.2.val
  have b := Basis.image_label p x.1 kp
  have co := coordinates (p k) (comm k) kp x
  have c1 : ((p k).act x).1=((p k).act (atZero kp x.1)).1 := by rw [co]
  have c2 : ((p k).act x).2.val=(x.2.val+((p k).act (atZero kp x.1)).2.val)%k :=
    congrArg (fun y=>y.2.val) co
  have v1 : (phaseChoice T p comm).perm.act z.edge.src=Basis.label D k ((p k).act x).1 := by
    change (Basis.image p v).1=_
    rw [b,←c1]
  have v2 : (phaseChoice T p comm).phase z.edge.src=((p k).act (atZero kp x.1)).2.val := by
    change (Basis.image p v).2=_
    rw [b]
  have hd : y.edge=arc (Basis.label D k ((p k).act x).1) (Basis.label D k ((p k).act x).1) k := by
    apply Edge.ext
    · exact ys.trans v1
    · rw [←ze] at yt
      exact yt.trans v1
    · rw [ye,zv,dk]
      rfl
  have hl : y.edge.len=k := by rw [hd,arc_len kp]
  refine ⟨y,hd,yi.trans zi,act.trans ?_⟩
  rw [orbit_phase,hl,v2,c2]
  simp [Int.natCast_emod,Int.natCast_add]

#print axioms phaseChoice
#print axioms recut_action
end SFTDimension.PhaseSupply
