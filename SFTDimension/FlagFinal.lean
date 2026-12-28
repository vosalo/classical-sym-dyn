import SFTDimension.FlagComplete
import SFTDimension.FedFinal
import SFTDimension.FlagProfiles
import SFTDimension.FlagTriangleCycle
import SFTDimension.FlagTriangleEntries

/-! Terminating time-one decision for two primitive diagonal blocks and any
nonnegative connectors. If either connector vanishes the nonwandering test
also handles block exchange. -/
namespace SFTDimension.FlagTriangle
open Bridge BridgeGrowth Signed Bipartite Components MultiBridgeImage
open BridgeDecompose RawMatrixDecision
variable {d e r f : Nat}
  {P : Mat d d} {X : Mat d e} {H : Mat e e}
  {Q : Mat r r} {Y : Mat r f} {G : Mat f f}

theorem disconnected (p : Primitive P) (h : Primitive H) (x : ¬ PositiveEntry X) :
    Antichain (upper P X H) := by
  have nul : X=zero d e := by
    apply AllSFT.by_mult
    exact fun i j=>Nat.eq_zero_of_not_pos (fun w=>x ⟨i,j,w⟩)
  have no (i : Nat) : bridgePower P X H i = zero d e := by
    induction i with
    | zero => rfl
    | succ i ih => rw [bridgePower,ih,nul,times_zero,zero_times,zero_right]
  have rev {i j : Fin (d+e)} (u : Reach (upper P X H) i j) :
      Reach (upper P X H) j i := by
    obtain ⟨m,_,b⟩ := u.pow
    rw [power_upper,no] at b
    cases i using Fin.addCases <;> cases j using Fin.addCases
    · obtain ⟨k,l,all⟩ := p.2
      apply positive_power_reach l
      rw [power_upper,tl]
      rw [←Int.ofNat_lt,mult_cast]; exact all _ _
    · rw [BridgeDecompose.tr] at b; exact False.elim (Nat.lt_irrefl 0 b)
    · rw [bl] at b; exact False.elim (Nat.lt_irrefl 0 b)
    · obtain ⟨k,l,all⟩ := h.2
      apply positive_power_reach l
      rw [power_upper,br]
      rw [←Int.ofNat_lt,mult_cast]; exact all _ _
  exact fun _ _ t=>t.antisymm (fun a ha b hb=>rev (t b hb a ha))

def solve (P : Mat d d) (X : Mat d e) (H : Mat e e)
    (Q : Mat r r) (Y : Mat r f) (G : Mat f f)
    (p : Primitive P) (h : Primitive H) (q : Primitive Q) (g : Primitive G) :=
  if (∃ i j, 0 < mult X i j) ∧ (∃ i j, 0 < mult Y i j) then
    decideFlag P X H Q Y G p h q g
  else Combine.reduce ClockTrace.fast (upper P X H) (upper Q Y G)

theorem solve_iff (p : Primitive P) (h : Primitive H) (q : Primitive Q) (g : Primitive G) :
    solve P X H Q Y G p h q g = true ↔ Topology.Conjugate (upper P X H) (upper Q Y G) := by
  unfold solve
  split
  next v => exact (decideFlag_iff _ _ _ _ _ _ p h q g v.1 v.2).trans AllSFT.conjugate_iff.symm
  next v =>
    apply ClockTrace.nonwandering
    by_cases b : PositiveEntry X
    · exact .inr (disconnected q g (fun c=>v ⟨b,c⟩))
    · exact .inl (disconnected p h b)

def raw (P : Rect d d) (X : Rect d e) (H : Rect e e)
    (Q : Rect r r) (Y : Rect r f) (G : Rect f f) : Option Bool :=
  if a : isPrimitive (matrix P) ∧ isPrimitive (matrix H) ∧
      isPrimitive (matrix Q) ∧ isPrimitive (matrix G) then
    some (solve (matrix P) (matrix X) (matrix H) (matrix Q) (matrix Y) (matrix G)
      (isPrimitive_iff.mp a.1) (isPrimitive_iff.mp a.2.1)
      (isPrimitive_iff.mp a.2.2.1) (isPrimitive_iff.mp a.2.2.2))
  else none

theorem raw_spec (P : Rect d d) (X : Rect d e) (H : Rect e e)
    (Q : Rect r r) (Y : Rect r f) (G : Rect f f) :
    match raw P X H Q Y G with
    | none => ¬ (Prim P ∧ Prim H ∧ Prim Q ∧ Prim G)
    | some b => Prim P ∧ Prim H ∧ Prim Q ∧ Prim G ∧
      (b = true ↔ Topology.Conjugate (upper (matrix P) (matrix X) (matrix H))
        (upper (matrix Q) (matrix Y) (matrix G))) ∧
      (b = true ↔ SSE (CycleFire.join P X H) (CycleFire.join Q Y G)) := by
  unfold raw
  by_cases a : isPrimitive (matrix P) ∧ isPrimitive (matrix H) ∧ isPrimitive (matrix Q) ∧ isPrimitive (matrix G)
  · rw [dif_pos a]
    simp only [isPrimitive_iff] at a
    simp only [prim_iff]
    refine ⟨a.1,a.2.1,a.2.2.1,a.2.2.2,solve_iff ..,?_⟩
    rw [sse_iff,CycleFire.join,CycleFire.join,write_mult,write_mult,←AllSFT.conjugate_iff]
    exact solve_iff ..
  · rw [dif_neg a]; simpa only [isPrimitive_iff,←prim_iff] using a

#print axioms solve
#print axioms solve_iff
#print axioms raw
#print axioms raw_spec
end SFTDimension.FlagTriangle
