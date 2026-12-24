import SFTDimension.NilFlag
import SFTDimension.CostBasis
import SFTDimension.UnipotentEdge

/-!
For commuting integral factors, the sign–gyration cost of a unipotent
forward factor vanishes at every period. No nonsingularity of the
clock and no positivity of either factor is assumed.
-/
namespace SFTDimension.Signed
variable {d n t : Nat} {N G : ZMat d d}

private theorem kill_later {u v : Nat} (x : Vec d) (h : N.iter u x = fun _ => 0)
    (le : u ≤ v) : N.iter v x = fun _ => 0 := by
  rw [← Nat.add_sub_of_le le,Transport.iter_add,h,ZMat.zero]

theorem cost_unipotent (nil : ∀ x, N.iter t x = fun _ => 0)
    (c : ∀ x, G (plusId N x) = plusId N (G x)) (hn : 0 < n) :
    cost (plusId N) G n = 0 := by
  obtain ⟨J⟩ := NilFlag.nonempty t nil
  have comm (x) : G (N x) = N (G x) := by
    funext j
    have eq := congrFun (c x) j
    change G (fun i => x i + N x i) j = G x j + N (G x) j at eq
    rw [G.add] at eq
    omega
  have p (s : Nat) (x) : N.iter s (G x) = G (N.iter s x) := by
    induction s with
    | zero => rfl
    | succ s ih =>
      change N (N.iter s (G x)) = G (N (N.iter s x))
      rw [ih,comm]
  rw [← cost_basis J.B J.C J.bc J.cb c hn]
  apply cost_triangular (fun i => t - J.grade i) _ _ hn
  · intro i j le
    dsimp only at le
    have hi := J.lt i
    have hj := J.lt j
    have z := J.vanish (N (J.B (unitVec i))) j (kill_later (u:=J.grade i) _
      ((N.turn _ _).trans (J.killed i)) (by omega))
    change J.C (fun k => J.B (unitVec i) k + N (J.B (unitVec i)) k) j = _
    rw [J.C.add,J.cb,z,Int.add_zero]
  · intro i j lt
    dsimp only at lt
    have hi := J.lt i
    have hj := J.lt j
    apply J.vanish (G (J.B (unitVec i))) j
    rw [p,kill_later _ (J.killed i) (show J.grade i+1 ≤ J.grade j by omega),G.zero]

/-- Every commuting nilpotent perturbation of identity is realized
by one signed elementary edge of zero cost. -/
theorem zero_edge {A : ZMat d d} (nil : ∀ x, N.iter t x = fun _ => 0)
    (comm : ∀ x, N (A x) = A (N x)) :
    ∃ w : Walk A A (plusId N) 0, ∀ n, 0 < n → w.value n = 0 := by
  obtain ⟨G,p,q⟩ := unipotent_edge N A nil comm
  have c (x) : G (plusId N x) = plusId N (G x) :=
    congrArg (fun M : ZMat d d => M x) (p.trans q.symm)
  exact ⟨Walk.edge _ _ p q,fun _ hn => cost_unipotent nil c hn⟩

end SFTDimension.Signed
