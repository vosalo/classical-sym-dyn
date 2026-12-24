import SFTDimension.UnipotentCharacter

/-!
A reduction of the arithmetic hypothesis to replacement up to a
unipotent discrepancy on the target dimension group. The replacement
hypothesis and positive realization remain separate assumptions.
-/
namespace SFTDimension.SignedBox
open Signed Signed.Effective Signed.Transport ArithMixReduce Topology
variable {d e D H : Nat} {X : Mat d d} {Y : Mat e e}
  {x : Primitive X} {y : Primitive Y}

/-- Each ordered isomorphism admits a bounded signed chain whose
normalized action agrees up to a unipotent automorphism of Y. -/
def Replaces (X : Mat d d) (Y : Mat e e) (D H : Nat) (x : Primitive X) (y : Primitive Y) : Prop :=
  ∀ U : Iso X Y, ∃ u : Transport (integral X) (integral Y),
    Chain X Y D H (integral Y) u ∧ Unipotent (U.flip.thenIso (u.ordinary x y).iso)

/-- A single normalized chain recovers the full sequence of characters. -/
theorem Replaces.all (f : Replaces X Y D H x y) (one : 1 ≤ H) (U : Iso X Y) :
    ∃ v : Transport (integral X) (integral Y),
      Chain X Y D H (integral Y) v ∧ v.Positive ∧ ∀ i, 0 < i → v.val i = chi U i := by
  obtain ⟨u,c,h⟩ := f U
  refine ⟨_,c.normalize one x y,(u.normalize x y).property.1,fun i hi => ?_⟩
  have e : chi (u.ordinary x y).iso i = (u.normalize x y).val.val i :=
    positiveData_val _ _ hi
  exact e.symm.trans (chi_same_target h hi).symm

theorem Replaces.covers (f : Replaces X Y D H x y) (one : 1 ≤ H) : Covers X Y D H := by
  intro U
  obtain ⟨v,c,p,g⟩ := f.all one U
  exact ⟨v,c,p,fun i hi => g i (by have := hi.1; omega)⟩

/-- Only the actual input height is queried in the arithmetic hypothesis. -/
def ReplacesAll : Prop :=
  ∀ {i j : Nat} (A : Mat i i) (B : Mat j j) (a : Primitive A) (b : Primitive B),
    Replaces A B (i+j) (proposed i j (max (cap A) (cap B))) a b

private theorem allowance_mono {a b : Nat} (h : a ≤ b) (n : Nat) :
    UniformSignedLag.allowance a n ≤ UniformSignedLag.allowance b n := by
  induction n with
  | zero => exact h
  | succ n ih => exact Nat.pow_le_pow_left ih 64

theorem proposed_mono (i j : Nat) {a b : Nat} (h : a ≤ b) :
    proposed i j a ≤ proposed i j b := by
  have hl : (max 1 a).log2 ≤ (max 1 b).log2 := by
    apply (Nat.le_log2 (by omega : max 1 b ≠ 0)).mpr
    exact Nat.le_trans (Nat.log2_self_le (by omega : max 1 a ≠ 0)) (by omega)
  unfold proposed UniformSignedLag.height
  exact Nat.pow_le_pow_right (by decide : 0 < (2:Nat))
    (allowance_mono (Nat.add_le_add (Nat.le_refl _) hl) 100)

theorem proposed_one (i j a : Nat) : 1 ≤ proposed i j a :=
  Nat.pow_pos (by decide : 0 < (2:Nat))

theorem ReplacesAll.cover (f : ReplacesAll) (x : Primitive X) (y : Primitive Y) :
    Covers X Y (d+e) (proposed d e (max (cap X) (cap Y))) :=
  (f X Y x y).covers (proposed_one _ _ _)

/-- The height rule uses the same fixed formula at every entry cap.
No search for a sufficient height is invoked. -/
def ReplacesAll.rule (f : ReplacesAll) : HeightRule := proposedRule (by
  intro i j c A B x y cx cy h
  obtain ⟨U,p⟩ := strong_iff_path.mp (AllSFT.conjugate_iff.mp h)
  have incl : max (cap A) (cap B) ≤ c := Nat.max_le.mpr ⟨cx,cy⟩
  exact ((f.cover x y).hit ⟨U,path_compatible (U:=U) p⟩).raise (proposed_mono i j incl))

theorem ReplacesAll.periodic_iff (f : ReplacesAll) (x : Primitive X) (y : Primitive Y) :
    f.rule.solve X Y x y = true ↔ ∃ U : Iso X Y, Compatible U :=
  scalar_iff x y (Nat.le_add_right d e) (Nat.le_add_left e d)
    (Nat.le_max_left _ (cap Y)) (Nat.le_max_right (cap X) _) (f.cover x y)

/-- Under the replacement hypothesis, correctness is equivalent to the
first conjugacy implication on primitive inputs. -/
theorem ReplacesAll.correct_iff (f : ReplacesAll) :
    Combine.Correct f.rule.solve ↔ ConjugacyFront.FirstOnPrimitive := by
  refine ⟨?_,f.rule.correct⟩
  intro c i j A B x y h
  exact (c A B x y).mp ((f.periodic_iff x y).mpr h)

/-- The two remaining hypotheses, arithmetic and dynamical. -/
def Resolution : Prop := ReplacesAll ∧ ConjugacyFront.FirstOnPrimitive

theorem Resolution.correct (h : Resolution) : Combine.Correct (ReplacesAll.rule h.1).solve :=
  (ReplacesAll.correct_iff h.1).mpr h.2

end SFTDimension.SignedBox
