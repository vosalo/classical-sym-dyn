import SFTDimension.ArithMixLength

/-!
Arbitrary endpoints can have unused edges. Searching for a common live
target gives a test with an additive gap of at most twice the smaller
presentation dimension. Rejection excludes every chain of the requested
length or less. Acceptance proves actual conjugacy with an explicit
bound on both code radii. For exact length with a live endpoint use
ArithMixLength.test directly.
-/
namespace SFTDimension.ArithMixLength
open ArithMixDescent ArithMixReduce ArithMixMod Bipartite

variable {d e k : Nat} {A : Mat d d} {B : Mat e e}

/-- The finite list of all possible endpoints of the directed test
at fixed final dimension. -/
def targets (e : Nat) : Nat → {d : Nat} → Mat d d → List (Mat e e)
  | 0,d,A => if h : d = e then [(h ▸ A : Mat e e)] else []
  | k+1,d,A =>
    (widths A e k).flatMap fun r =>
      (candidates (cap A+1) d r).flatMap fun R =>
        (candidates (cap A+1) r d).flatMap fun S =>
          if ∀ i j, mult (R.thenM S) i j = mult A i j then targets e k (S.thenM R)
          else []

theorem targets_iff : B ∈ targets e k A ↔ directed k A B = true := by
  induction k generalizing d with
  | zero =>
    rw [targets,directed]
    unfold equal
    split
    next h =>
      subst e
      rw [List.mem_singleton,decide_eq_true_eq,matrix_eq,eq_comm]
    next => simp
  | succ k ih =>
    rw [targets,directed]
    simp only [List.mem_flatMap,List.any_eq_true,scan,Bool.and_eq_true,decide_eq_true_eq]
    constructor
    · rintro ⟨r,hr,R,u,S,v,h⟩
      split at h
      next p => exact ⟨r,hr,R,u,S,v,p,ih.mp h⟩
      next => contradiction
    · rintro ⟨r,hr,R,u,S,v,p,h⟩
      exact ⟨r,hr,R,u,S,v,by rw [if_pos p]; exact ih.mpr h⟩

/-- Search through the possible results of deleting unused edges at B.
Only the existence of a live candidate is needed in the proof. -/
def join (k : Nat) (A : Mat d d) (B : Mat e e) : Bool :=
  (targets e e B).any (fun T => directed (k+e) A T)

theorem join_sound (h : join k A B = true) : Steps A B (k+2*e) := by
  obtain ⟨_,m,p⟩ := List.any_eq_true.mp h
  rw [show k+2*e = k+e+e by omega]
  exact (sound p).trans (sound (targets_iff.mp m)).symm

theorem join_complete (s : Steps A B k) : join k A B = true := by
  obtain ⟨T,_,live,h,le⟩ := AllSFT.trim B
  have t := pad h le
  exact List.any_eq_true.mpr ⟨T,targets_iff.mpr ((directed_iff live).mpr t),
    (directed_iff live).mpr (s.trans t)⟩

def anyTest (k : Nat) (A : Mat d d) (B : Mat e e) : Bool :=
  if d ≤ e then join k B A else join k A B

theorem any_sound (h : anyTest k A B = true) : Steps A B (k+2*min d e) := by
  unfold anyTest at h
  split at h
  next le => rw [Nat.min_eq_left le]; exact (join_sound h).symm
  next gt => rw [Nat.min_eq_right (by omega)]; exact join_sound h

theorem any_complete (s : Steps A B k) : anyTest k A B = true := by
  unfold anyTest
  split
  · exact join_complete s.symm
  · exact join_complete s

theorem any_reject (h : anyTest k A B = false) {n : Nat} (le : n ≤ k) :
    ¬ Steps A B n := by
  intro s
  exact Bool.noConfusion (h.symm.trans (any_complete (pad s le)))

theorem any_accept (h : anyTest k A B = true) :
    Topology.Conjugate A B ∧ ∃ F : BlockIso A B, F.m = k+2*min d e ∧ F.n = k+2*min d e :=
  ⟨AllSFT.conjugate_iff.mpr (any_sound h).strong,(any_sound h).block⟩

theorem any_conjugate :
    Topology.Conjugate A B ↔ ∃ k, anyTest k A B = true := by
  constructor
  · intro c
    obtain ⟨F⟩ := Topology.block_iff.mpr c
    obtain ⟨_,s,_⟩ := AllSFT.quantitative F
    exact ⟨_,any_complete s⟩
  · rintro ⟨_,yes⟩
    exact (any_accept yes).1

end SFTDimension.ArithMixLength
