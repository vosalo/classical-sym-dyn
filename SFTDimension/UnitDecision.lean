import SFTDimension.PrefixTwo

/-!
For nonnegative two-by-two matrices with unit determinant, a shift equivalence
in any lag is a power followed by one elementary equivalence on its forward
factor. This realizes even the specified morphism on the direct limits.
-/
namespace SFTDimension.UnitDecision
open TraceZero ArithMix PrefixTwo
variable {A B R S : Two} {k : Nat}

theorem split (ha : UnitDet A) (eq : R.thenM S = A.pow k) (time : A.thenM R = R.thenM B) :
    ∃ (n : Nat) (U V : Two), n ≤ k ∧ U.thenM V = A ∧ V.thenM U = B ∧
      R = (A.pow n).thenM U := by
  induction k generalizing R with
  | zero =>
    have h : R.thenM (S.thenM A) = A :=
      congrArg (fun M => Mat.thenM M A) eq
    have hu := unit_left ha h
    refine ⟨0,R,S.thenM A,Nat.le_refl _,h,?_,rfl⟩
    apply cancel (nz hu)
    exact (congrArg (fun M => Mat.thenM M R) h).trans time
  | succ k ih =>
    have q : R.thenM S = A.thenM (A.pow k) := by
      rw [eq]
      apply Mat.ext
      funext x
      exact (A.pow_turn k x).symm
    have hr := unit_left (unit_pow ha _) eq
    have hn : det (R.thenM S) ≠ 0 := by rw [eq]; exact nz (unit_pow ha _)
    rcases comparable hr ha q hn with d | d
    · obtain ⟨V,h⟩ := d
      refine ⟨0,R,V,Nat.zero_le _,h,?_,rfl⟩
      apply cancel (nz hr)
      exact (congrArg (fun M => Mat.thenM M R) h).trans time
    · obtain ⟨U,h⟩ := d
      subst R
      have u : U.thenM S = A.pow k := cancel (nz ha) q
      have f : A.thenM U = U.thenM B := cancel (nz ha) time
      obtain ⟨n,C,D,le,cd,dc,rfl⟩ := ih u f
      refine ⟨n+1,C,D,by omega,cd,dc,?_⟩
      apply Mat.ext
      funext x
      exact congrArg C.act (A.pow_turn n x)


theorem factor (ha : UnitDet A) (h : SE A B R S k) : Product A B R := by
  obtain ⟨_,U,V,_,rs,sr,rfl⟩ :=
    split ha (S:=S) (k:=k) (Mat.ext (funext h.rs)) (Mat.ext (funext h.forward))
  exact (Product.power _ _).append (.edge (elementary_of_factors U V rs sr))

theorem prescribed (ha : UnitDet A) (U : Iso A B) : Path A B U.act := by
  obtain ⟨_,_,_,_,rep,_,h⟩ := U.shift_equivalence
  exact (factor ha h).realizes rep

theorem range (ha : UnitDet A) (U : Iso A A) : InImage U := prescribed ha U

theorem elementary_iff (ha : UnitDet A) :
    Topology.Conjugate A B ↔ ∃ U V : Two, U.thenM V = A ∧ V.thenM U = B := by
  constructor
  · intro c
    obtain ⟨R,S,k,h⟩ := se_of_conjugate c
    obtain ⟨_,U,V,_,rs,sr,_⟩ :=
      split ha (S:=S) (k:=k) (Mat.ext (funext h.rs)) (Mat.ext (funext h.forward))
    exact ⟨U,V,rs,sr⟩
  · rintro ⟨R,S,rs,sr⟩
    exact Topology.of_strong (.step R S rs sr)

def decideTwo (A B : Two) := test A B (bound A)

theorem correct (ha : UnitDet A) : decideTwo A B = true ↔ Topology.Conjugate A B :=
  (test_bound ha).trans (elementary_iff ha).symm


theorem radius_one (ha : UnitDet A) (h : Topology.Conjugate A B) :
    ∃ F : BlockIso A B, F.m = 1 ∧ F.n = 1 := by
  obtain ⟨_,_,p,q⟩ := (elementary_iff ha).mp h
  exact ⟨Bipartite.elementary p q,rfl,rfl⟩

end SFTDimension.UnitDecision
