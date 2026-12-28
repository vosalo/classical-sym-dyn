import SFTDimension.MergeRouteAction
import SFTDimension.Retiming

/-! A legal change of cuts preserves the entire past plaque, transporting
it at the exact integer displacement of the cut's vertex. This is a
statement about the actual unit-time block code, not just the polynomial
relation map. -/
namespace SFTDimension.Rectangle.Retiming.Cut
open MergeBoundary MergeRouteAction MergeAction UnitPhase PrivateUnit PlaqueTransport PlaqueCounts PlaqueAction
open Bipartite Dim PeriodicAction
noncomputable section

variable {d : Nat} {A : Counts d} {X Y : Words A} {k : Int} {a : Letter A}

/-- The past up to a weighted cut determines the existence and vertex of
the cut, but need not determine the letter following that cut. -/
theorem boundary_before {α : Type} {E : α → Edge d} {X Y : Starts α} {k : Int} {a : α}
    (tx : Tiled E X) (ty : Tiled E Y) (start : X k a) (past : AgreeBefore X Y k) :
    ∃ b, Y k b ∧ (E b).src = (E a).src := by
  obtain ⟨j,c,hc,lo,hi⟩ := tx.cover (k-1)
  have earlier : j<k := by omega
  have en := Merge.before tx hc start earlier
  have eq : j+(E c).len=k := by omega
  obtain ⟨b,hb,srcb⟩ := ty.next ((past j earlier c).mp hc)
  exact ⟨b,eq ▸ hb,srcb.symm.trans (tx.join hc start eq)⟩

variable (p : Cut d) (legal : p.Legal A)

include legal
/-- A start belongs strictly to the past of another start precisely when
its retimed copy does. Positivity of every retimed length is essential. -/
theorem earlier_iff (tx : Tiled (lab A) X) {i j : Int} {a b : Letter A}
    (ha : X i a) (hb : X j b) :
    i<j ↔ i+p.u a.edge.src<j+p.u b.edge.src := by
  constructor
  · intro lt
    have g := ((p.timing legal).ordered tx ha hb lt).1
    have len := (p.timed A a).pos
    change i+p.u a.edge.src+(p.timed A a).len ≤ j+p.u b.edge.src at g
    omega
  · intro lt
    rcases (show i<j ∨ j=i ∨ j<i by omega) with it|eq|jt
    · exact it
    · subst j
      have eq := Merge.unique tx ha hb
      subst b
      omega
    · have g := ((p.timing legal).ordered tx hb ha jt).1
      have len := (p.timed A b).pos
      change j+p.u b.edge.src+(p.timed A b).len ≤ i+p.u a.edge.src at g
      omega

/-- At every actual old cut, equality of physical pasts before that cut
is equivalent to equality of the new physical pasts at the displaced
cut. This allows arbitrary signed offsets, not just uniform retiming. -/
theorem before_iff (tx : Tiled (lab A) X) (ty : Tiled (lab A) Y) (start : X k a) :
    AgreeBefore ((p.code legal).act X) ((p.code legal).act Y) (k+p.u a.edge.src) ↔
    AgreeBefore X Y k := by
  have newStart : (p.code legal).act X (k+p.u a.edge.src) (p.send legal a) := by
    rw [p.start]
    simpa using start
  constructor
  · intro past
    obtain ⟨b,hb,hs⟩ := boundary_before ((p.code legal).good tx) ((p.code legal).good ty) newStart past
    have sb : (p.un b).edge.src=a.edge.src := by
      change b.edge.src=(p.send legal a).edge.src at hs
      rw [←p.right legal b] at hs
      change p.σ.act (p.un b).edge.src=p.σ.act a.edge.src at hs
      exact (congrArg p.σ.undo hs) |> fun e => by simpa only [p.σ.left] using e
    rw [←p.right legal b,p.start,sb,Int.add_sub_cancel] at hb
    intro j lt c
    constructor
    · intro hc
      have eq := (p.earlier_iff legal tx hc start).mp lt
      have e := (past _ eq (p.send legal c)).mp (by rw [p.start,Int.add_sub_cancel]; exact hc)
      rw [p.start,Int.add_sub_cancel] at e
      exact e
    · intro hc
      have eq := (p.earlier_iff legal ty hc hb).mp lt
      rw [sb] at eq
      have e := (past _ eq (p.send legal c)).mpr (by rw [p.start,Int.add_sub_cancel]; exact hc)
      rw [p.start,Int.add_sub_cancel] at e
      exact e
  · intro past
    obtain ⟨b,hb,hs⟩ := boundary_before tx ty start past
    intro j lt c
    rw [←p.right legal c,p.start,p.start]
    let t := j-p.u (p.un c).edge.src
    have te : t+p.u (p.un c).edge.src=j := by unfold t; omega
    constructor
    · intro h
      have g : X t (p.un c) := h
      have l := (p.earlier_iff legal tx g start).mpr (by rwa [te])
      exact (past t l _).mp g
    · intro h
      have g : Y t (p.un c) := h
      have l := (p.earlier_iff legal ty g hb).mpr (by rwa [te,hs])
      exact (past t l _).mpr g

end
end SFTDimension.Rectangle.Retiming.Cut

namespace SFTDimension.MergeRouteAction
open Rectangle Retiming MergeBoundary MergeAction UnitPhase PrivateUnit PlaqueTransport PlaqueCounts PlaqueAction
open Bipartite Dim PeriodicAction
noncomputable section

variable {d : Nat} {A : Counts d}
variable (p : Cut d) (legal : p.Legal A)
variable (D : Data (lab A)) (J : Data (lab (p.table A)))

/-- The actual new plaque at a retimed cut is a singleton. No extra
branch or multiplicity term appears, including the reflected movement
of a principal cut backwards in time. -/
theorem Data.retime_past (x y : Point D.graph) {k : Int} {a : Letter A}
    (start : starts (toSeq D.V D.N x) k a) :
    Past ((D.block J (p.code legal)).act x) (k+p.u a.edge.src) ((D.block J (p.code legal)).act y) ↔
    Past x k y := by
  rw [←private_before_iff J.V J.N,←private_before_iff D.V D.N]
  change AgreeBefore (starts (toSeq J.V J.N ((privateIso D.V D.N J.V J.N (p.code legal) D.bound J.bound D.extra J.extra).act x)))
    (starts (toSeq J.V J.N ((privateIso D.V D.N J.V J.N (p.code legal) D.bound J.bound D.extra J.extra).act y))) _ ↔ _
  rw [privateIso_starts,privateIso_starts]
  exact p.before_iff legal (starts_tiled _) (starts_tiled _) start

theorem Data.retime_start (x : Point D.graph) {k : Int} {a : Letter A}
    (start : starts (toSeq D.V D.N x) k a) :
    starts (toSeq J.V J.N ((D.block J (p.code legal)).act x)) (k+p.u a.edge.src) (p.send legal a) := by
  change starts (toSeq J.V J.N ((privateIso D.V D.N J.V J.N (p.code legal) D.bound J.bound D.extra J.extra).act x)) _ _
  rw [privateIso_starts,p.start,Int.add_sub_cancel]
  exact start

/-- The full time-one dimension action, with the displaced time read in
the actual physical subdivision. Both stages are naturals here; the
physical displacement itself may be any integer. -/
theorem Data.retime_at_cut (k t : Nat) (x : Point D.graph) {a : Letter A}
    (start : starts (toSeq D.V D.N x) k a)
    (time : (t:Int)=(k:Int)+p.u a.edge.src) :
    D.act J (p.code legal) (D.gen k a.edge.src) = J.gen t (p.σ.act a.edge.src) := by
  let F := D.block J (p.code legal)
  have he (y : Point J.graph) : PlaqueCounts.Union [cut (F.act x) t] y ↔ Past x k (F.inv y) := by
    simp only [PlaqueCounts.Union,List.mem_singleton,cut_eq]
    have e := D.retime_past p legal J x (F.inv y) start
    rw [←time] at e
    change Past (F.act x) t (F.act (F.inv y)) ↔ _ at e
    rw [F.right] at e
    exact ⟨fun h=>e.mp h.symm,fun h=>(e.mpr h).symm⟩
  have h := count_image F k x (m:=[cut (F.act x) t]) (by simp) he
  have en := D.retime_start p legal J x start
  rw [←time] at en
  rw [weight_single,vertex_cut,starts_vertex D.V D.N x start,starts_vertex J.V J.N _ en] at h
  exact h

/-- The weighted self-loops are only used to witness actual cut plaques.
Their lengths, multiplicities and the offsets need not be uniform. -/
theorem Data.retime_at (supply : SelfSupply A) (i : Fin d) (k t : Nat)
    (time : (t:Int)=(k:Int)+p.u i) :
    D.act J (p.code legal) (D.gen k i) = J.gen t (p.σ.act i) := by
  obtain ⟨a,hs,hd⟩ := supply i
  let x := weightedLoopPoint D.V D.N a (hs.trans hd.symm) k
  have h := D.retime_at_cut p legal J k t x (weightedLoop_start D.V D.N a _ _) (by rwa [hs])
  simpa only [hs] using h

/-- The weaker condition of an actual cut at the specified vertex and time
suffices; no protected loop or global cover is needed. -/
theorem Data.retime_at_witness (i : Fin d) (k t : Nat)
    (witness : ∃ (x : Point D.graph) (a : Letter A), starts (toSeq D.V D.N x) k a ∧ a.edge.src=i)
    (time : (t:Int)=(k:Int)+p.u i) :
    D.act J (p.code legal) (D.gen k i) = J.gen t (p.σ.act i) := by
  obtain ⟨x,a,hs,eq⟩ := witness
  exact eq ▸ D.retime_at_cut p legal J k t x hs (by rwa [eq])

/-- The inverse physical identification of quotients at a backward
retimed cut uses positive delay exactly r. -/
theorem Data.retime_inverse_at (i : Fin d) (r : Nat)
    (witness : ∃ (x : Point D.graph) (a : Letter A), starts (toSeq D.V D.N x) r a ∧ a.edge.src=i)
    (time : p.u i=-(r:Int)) :
    J.act D (p.code legal).flip (J.gen 0 (p.σ.act i)) = D.gen r i := by
  rw [←D.retime_at_witness p legal J i r 0 witness (by rw [time]; omega),D.act_left]

#print axioms Data.retime_inverse_at
#print axioms Data.retime_at_cut
#print axioms Data.retime_at
end
end SFTDimension.MergeRouteAction
