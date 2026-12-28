import SFTDimension.PreparedLoopCharts
import SFTDimension.StreamPhysical

/-! A finite family of physically prepared principal loops suffices
for the whole abstract low-layer cancellation recursion. A simple
uniform extra buffer pays for all previous retimings. The number of
needed principal loops is independent of the later precision. -/
namespace SFTDimension.WeightedPresentation
open Whitehead PresentationModel Stream Rectangle MergeRouteAction UnitPhase PrivateUnit Bipartite Dim Retiming
open Stream.SeriesSlot DirectCut Recut Precision Shear Interpolate
noncomputable section

variable {d n k l : Nat} {A : Counts (d+2)} {O : Order d}

theorem Sparse.weaken {h k : Nat} (s : Sparse A O l h) (le : k≤h) :
    Sparse A O l k where
  outLong i m hm := s.outLong i m (by omega)
  inLong i m hm := s.inLong i m (by omega)
  principal := s.principal
  selfOther := s.selfOther
  dummyOut := s.dummyOut
  dummyIn := s.dummyIn

variable {p : Cut (d+2)} {a : Fin (d+2) → Nat}
  (id : ∀ i, p.σ.act i=i) (off : ∀ i, p.u i=-(a i:Int))

include id off in
/-- Initial buffers longer by s protect every prepared loop through
any backward retiming with offsets between -s and zero, independent
of the order or the previous short-cut choices. -/
theorem Sparse.retime {s : Nat} (bound : ∀ i, a i≤s)
    (sparse : Sparse A O l (k+s)) : Sparse (p.table A) O l k where
  outLong i m hm := by
    rw [retime_table a id off]
    split <;> rename_i h
    · have hp : 0≤(m:Int)+(a (index O (.old i)):Int)-(a (index O .a):Int) := by omega
      exact sparse.outLong i _ (by have := bound (index O (.old i)); omega)
    · rfl
  inLong i m hm := by
    rw [retime_table a id off]
    split <;> rename_i h
    · have hp : 0≤(m:Int)+(a (index O .a):Int)-(a (index O (.old i)):Int) := by omega
      exact sparse.inLong i _ (by have := bound (index O .a); omega)
    · rfl
  principal := by
    rw [retime_table a id off]
    simp only [Int.add_sub_cancel,Int.toNat_natCast,if_pos (show (0:Int)<(l-1:Nat)+1 by omega)]
    exact sparse.principal
  selfOther m hm ne := by
    rw [retime_table a id off]
    have eq : (m:Int)+1+(a (index O .a):Int)-(a (index O .a):Int) = (m:Int)+1 := by omega
    rw [eq,if_pos (by omega)]
    simp only [Int.add_sub_cancel,Int.toNat_natCast]
    exact sparse.selfOther m hm ne
  dummyOut i m := by
    rw [retime_table a id off]
    split
    · exact sparse.dummyOut i _
    · rfl
  dummyIn i m := by
    rw [retime_table a id off]
    split
    · exact sparse.dummyIn i _
    · rfl

def LiveDead (G : Data (lab A)) : Prop :=
  ∀ (i : Fin (d+2)) (s : Nat),
    (∃ (x : Point G.graph) (b : Letter A), starts (toSeq G.V G.N x)
        s b ∧ b.edge.src=i) ∨ (∀ j n, A ⟨i,j,n⟩=0)

variable (G : Data (lab A)) (J : Data (lab (p.table A))) (legal : p.Legal A)

include id off legal in
theorem LiveDead.retime (H : LiveDead G) : LiveDead J := by
  intro i s
  rcases H i (s+a i) with h|h
  · obtain ⟨x,b,start,hs⟩ := h
    left
    refine ⟨(G.block J (p.code legal)).act x,p.send legal b,?_,?_⟩
    have e := G.retime_start p legal J x start
    rw [hs,off] at e
    rw [show (↑(s+a i):Int)+ -(a i:Int)=s by omega] at e
    exact e
    change p.σ.act b.edge.src=i
    rw [id,hs]
  · right
    exact retime_dead a id off i h

structure Panel (d : Nat) (W : Space) where
  table : Counts (d+2)
  data : Data (lab table)
  identify : Identification (limit data.graph) W

namespace Panel
variable {W : Space} (P : Panel d W)

def pres : Pres d W := boardPresentation P.data P.identify

def retime (p : Cut (d+2)) (legal : p.Legal P.table) : Panel d W where
  table := p.table P.table
  data := retimedData P.data legal
  identify := P.identify.comp (backwardIdentification P.data (retimedData P.data legal) legal)

inductive Path (Initial : Panel d W) : Panel d W → Prop where
  | start : Path Initial Initial
  | step {P : Panel d W} (p : Cut (d+2)) (legal : p.Legal P.table)
      (prev : Path Initial P) : Path Initial (P.retime p legal)

variable {Initial P : Panel d W}

theorem Path.tiling (H : Path Initial P) : Nonempty (TilingIso (lab Initial.table) (lab P.table)) := by
  induction H with
  | start => exact ⟨TilingIso.rename (fun x=>x) (fun x=>x) (fun _=>rfl) (fun _=>rfl) (fun _=>rfl)⟩
  | step p legal prev ih =>
    obtain ⟨f⟩ := ih
    exact ⟨f.thenIso (p.code legal)⟩

theorem Path.blockIso (H : Path Initial P) : Nonempty (BlockIso Initial.data.graph P.data.graph) := by
  obtain ⟨f⟩ := H.tiling
  exact ⟨Initial.data.block P.data f⟩

def Result (Initial : Panel d W) (Q : Pres d W) : Prop :=
  ∃ P : Panel d W, P.pres=Q ∧ Path Initial P ∧ Good P.table ∧ LiveDead P.data

variable {m : Nat}

/-- All cut choices can now be supplied by actual weighted shifts.
The initial extra buffer fuel*(m+1) is intentionally nonsharp;
it is independent of the subsequent analytic precision. -/
theorem charts_aux (family : Fin m → Order d) (fuel n : Nat) (eq : n+fuel=m)
    (good : Good P.table) (cover : LiveDead P.data) (path : Path Initial P)
    (pre : ∀ i : Fin m, n≤i.val → Sparse P.table (family i) (i.val+2) (k+fuel*(m+1))) :
    ChartsThrough k m (Result Initial) n P.pres := by
  induction fuel generalizing n P with
  | zero =>
    have e:n=m := by omega
    subst n
    exact .finish ⟨P,rfl,path,good,cover⟩
  | succ fuel ih =>
    let i : Fin m := ⟨n,by omega⟩
    have sp : Sparse P.table (family i) (n+2) (k+(fuel+1)*(m+1)) := pre i (Nat.le_refl _)
    obtain ⟨L,ent,charts⟩ := prepared_charts P.data P.identify (family i) good
      (sp.weaken (show k≤k+(fuel+1)*(m+1) by omega)) cover
    refine .more (show n<m by omega) L charts ?_
    intro r hr
    let l := cutFor_legal L hr ent
    let Q := P.retime (cutFor L r) l
    have eqB : cutFamily P.data P.identify L ent r=Q.pres := by
      unfold cutFamily
      rw [dif_pos hr]
      rfl
    rw [eqB]
    apply ih (P:=Q) (n+1) (by omega) (Cut.good _ good)
      (LiveDead.retime (cutFor_identity L r) (cutFor_off L r) P.data Q.data l cover)
      (.step (cutFor L r) l path)
    intro j hj
    change Sparse ((cutFor L r).table P.table) (family j) (j.val+2) (k+fuel*(m+1))
    have s := pre j (by omega)
    have b : ∀ i, delayAt L r i≤m+1 := by
      intro i; unfold delayAt
      split <;> omega
    exact Sparse.retime (cutFor_identity L r) (cutFor_off L r) b
      (s.weaken (by rw [Nat.add_mul]; omega))

/-- Every period 2,...,m+1 has a principal loop satisfying Sparse at
the stated common depth. Their possible retiming charts need no
separate hypothesis and are all realized by time-one block codes. -/
theorem charts {P : Panel d W} (family : Fin m → Order d)
    (good : Good P.table) (cover : LiveDead P.data)
    (pre : ∀ i : Fin m, Sparse P.table (family i) (i.val+2) (k+m*(m+1))) :
    ChartsThrough k m (Result P) 0 P.pres :=
  charts_aux family m 0 (Nat.zero_add _) good cover .start (fun i _=>pre i)

/-- The selected final presentation is physically conjugate to the
initial one and the relative class correction preserves exactly its
identified dimension quotient. No first conjugacy to Q is presumed. -/
theorem cancel_low {P : Panel d W} {Q : Pres d W} (j : Fin d)
    (family : Fin m → Order d) (hk : m+1≤k)
    (good : Good P.table) (cover : LiveDead P.data)
    (pre : ∀ i : Fin m, Sparse P.table (family i) (i.val+2) (k+m*(m+1)))
    (u v : Word d) (du : Delayed k (run u).f) (dv : Delayed k (run v).f)
    (link : ∀ x, (run u).f (P.pres.F x)=Q.F ((run v).f x))
    (act : ∀ x, Q.π ((run u).f x)=P.pres.π x) :
    ∃ B : Panel d W, Path P B ∧ Good B.table ∧ LiveDead B.data ∧
      ∃ U V, ModelPair m k B.pres Q U V := by
  obtain ⟨B,hB,U,V,h⟩ := chooseCuts j hk (charts family good cover pre) u v du dv link act
  obtain ⟨E,e,path,good',cover'⟩ := hB
  exact ⟨E,path,good',cover',U,V,e ▸ h⟩

#print axioms charts
#print axioms cancel_low
end Panel
end
end SFTDimension.WeightedPresentation
