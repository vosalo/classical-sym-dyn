import SFTDimension.RotorBoardSG
import SFTDimension.RotorBoardRanks

/-! Simultaneous physical rotor calibration on the explicitly enlarged
countdown board. Each rotor is exactly one elementary bipartite loop,
with the same tracked stage action and periodic SG charge. Dummy bases
are genuinely zero in the direct limit. -/
namespace SFTDimension.RotorBoardPhysical
open Bipartite Signed Signed.Countdown PhysicalCountdown RotorBoard RotorBoardFactor
open Signed.RelationStrip Periodic PeriodicAction
open Signed.Countdown.RotationStage Signed.Countdown.RotationStage.Family LayerSymbol LayerSymbol.Laws LayerSymbol.Poly RelativeRankDescent RelativeFiniteCover
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
variable {d H : Nat} (pos : 0<H) (D : Fin d→Nat)

def diagTable : Table d := fun i j h=>if i=j ∧ h+1=D i then 1 else 0

theorem table_eq (bound : ∀ i,D i≤H) : table (RotorBoard.r (H:=H) D)=diagTable D := by
  funext i j h
  unfold table diagTable
  by_cases q:h<H
  · rw [dif_pos q]
    unfold RotorBoard.r
    split <;> rfl
  · rw [dif_neg q,if_neg]
    intro h'
    have := bound i
    omega

theorem clock_eq (bound : ∀ i,D i≤H) : integral (G pos D)=clock pos (diagTable D) := by
  rw [signed_clock,table_eq D bound]

/-- A live base returns after exactly its marked duration. -/
theorem base_cycle (i : Fin d) (ip : 0<D i) (ih : D i≤H) :
    (G pos D).pow (D i) (baseVec pos i)=baseVec pos i := by
  let h : Fin H:=⟨D i-1,by omega⟩
  have t:=base_row pos (RotorBoard.r D) (diagonal D) i h (departure (H:=H) D i ip ih)
  have k:=ticks_pow pos (RotorBoard.r D) i h h.val (Nat.le_refl _)
  have endeq : (coord i (⟨h.val-h.val,by omega⟩:Fin H))=base pos i := by
    congr 1;apply Fin.ext;exact Nat.sub_self _
  rw [endeq] at k
  rw [show D i=1+h.val by dsimp [h];omega,Mat.pow_add]
  change (G pos D).pow h.val (G pos D (unitVec (base pos i)))=_
  rw [t,k]
  rfl

/-- A duration-zero base has no outgoing arrow. Upper tick levels
in its chain do not change this exact vanishing of the base. -/
theorem dummy_row (i : Fin d) (zero : D i=0) : G pos D (baseVec pos i)=fun _=>0 := by
  funext j
  change (G pos D (unitVec (base pos i))) j=0
  rw [←mult_cast,mult_graph,entries,level_base,if_pos rfl,chain_base]
  unfold RotorBoard.r
  rw [if_neg]
  · rfl
  · intro h
    rw [h.1] at h
    omega

private def walk0 (a : Fin d) : Walk (integral (G pos D)) (integral (G pos D))
    (integral (R pos (RotorBoard.r D) a)) 0 :=
  .edge (integral (R pos (RotorBoard.r D) a)) (integral (S pos (RotorBoard.r D) a)) (congrArg integral (rs pos (RotorBoard.r D) (diagonal D) a))
    (congrArg integral (sr pos (RotorBoard.r D) (diagonal D) a))

private theorem walk0_cost (inj : ∀i j,0<D i→D i=D j→i=j) (a : Fin d)
    (ap : 1<D a) (ah : D a≤H) (n : Nat) (np : 0<n) :
    (walk0 pos D a).value n=if n=D a then 1 else 0 := by
  change cost (integral (R pos (RotorBoard.r D) a)) (integral (S pos (RotorBoard.r D) a)) n=_
  rw [slide_cost (factorStep pos (RotorBoard.r D) (diagonal D) a) np]
  exact rotor_sg pos D inj a ap ah n np

/-- Construct the actual physical RotorWalk for layer k. The signed
walk is a single forward edge at lag zero with exact dimension action. -/
def rotorWalk (bound : ∀ i,D i≤H) (inj : ∀i j,0<D i→D i=D j→i=j)
    (Ts : Nat→Triple (Fin d)) (k : Nat) (length : D (Ts k).a=k+2) :
    RotorWalk (clock pos (diagTable D)) (baseVec pos) Ts k := by
  let a := (Ts k).a
  let w := castEnds (clock_eq pos D bound) (clock_eq pos D bound) (walk0 pos D a)
  refine ⟨_,0,w,?_,?_⟩
  · intro i
    change StageEq (clock pos (diagTable D)) 0 (R pos (RotorBoard.r D) a (baseVec pos i)) _ _
    rw [←clock_eq pos D bound]
    apply stageEq_of_dim
    by_cases q:i=a
    · subst i
      have hp : 0<D a := by dsimp [a];omega
      have g:=selected_base_action pos (RotorBoard.r D) (diagonal D) a
        (⟨D a-1,by have := bound a;omega⟩ : Fin H) (departure (H:=H) D a hp (bound a))
      rw [dimAction,Dim.map_stage] at g
      change Dim.stage (G pos D) 0 _=Dim.stage (G pos D) ((orbitImage (Ts k) (k+2) a).eval _ _).1 ((orbitImage (Ts k) (k+2) a).eval _ _).2
      change D a=k+2 at length
      simpa [orbitImage,a,Expr.eval,stDelay,Nat.zero_add,baseVec,length] using g
    · have h:=other_base_action pos (RotorBoard.r D) (diagonal D) a i q 0
      rw [dimAction,Dim.map_stage] at h
      change Dim.stage (G pos D) 0 _=Dim.stage (G pos D) ((orbitImage (Ts k) (k+2) i).eval _ _).1 ((orbitImage (Ts k) (k+2) i).eval _ _).2
      simpa [orbitImage,show i≠(Ts k).a from q,Expr.eval,baseVec] using h
  · intro n hn
    unfold w
    rw [cast_value,walk0_cost pos D inj a (by dsimp [a];omega) (bound a) n hn,length]

/-- Generic existence of the entire physical ClockRotors calibration,
with all actual rotation costs computed, all clock actions literal
at time one, and no stable-order assumption. -/
def clockRotors (bound : ∀ i,D i≤H) (inj : ∀i j,0<D i→D i=D j→i=j)
    (Ts : Nat→Triple (Fin d)) (N : Nat)
    (live : ∀ k,k<N→D (Ts k).a=k+2) (dummy : ∀ k,k<N→D (Ts k).b=0) :
    ClockRotors pos (diagTable D) Ts N where
  rotor k hk := rotorWalk pos D bound inj Ts k (live k hk)
  periodic k hk := by
    unfold same
    rw [←clock_eq pos D bound]
    apply stageEq_of_dim
    have g:=Dim.stage_move (A:=G pos D) 0 (D (Ts k).a) (baseVec pos (Ts k).a)
    rw [base_cycle pos D _ (by have := live k hk;omega) (bound _),Nat.zero_add,live k hk] at g
    exact g.symm
  dummy k hk := by
    unfold same
    rw [←clock_eq pos D bound]
    apply stageEq_of_dim
    have g:=Dim.stage_move (A:=G pos D) 0 1 (baseVec pos (Ts k).b)
    rw [Mat.pow_succ,Mat.pow_zero,dummy_row pos D _ (dummy k hk),Dim.stage_zero] at g
    exact g.symm

/-- Instantiate the enlarged rank construction, so stable full order
is unconditional on all finite triples and all layers. -/
theorem physical (d N H : Nat) (pos : 0<H) (bound : N+1<H) :
    Nonempty (ClockRotors pos (rotorTable (periods d N)) (marks d N) N) := by
  have eq : rotorTable (periods d N)=diagTable (length d N) := by
    funext i j h
    exact marked_table _ _ _ _ _
  rw [eq]
  exact ⟨clockRotors pos (length d N) (fun i=>Nat.le_trans (length_bound d N i) (by omega))
    (length_inj d N) (marks d N) N (length_a d N) (fun k _=>length_b d N k)⟩

theorem stableFullOrder {d n : Nat} (T : Triple (Fin d)) : StableFullOrder T n :=
  stable_from_physical physical T

#print axioms clockRotors
#print axioms stableFullOrder
end
end SFTDimension.RotorBoardPhysical
