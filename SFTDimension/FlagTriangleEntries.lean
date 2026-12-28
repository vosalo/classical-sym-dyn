import SFTDimension.FlagTriangleBlocks

/-! The exact linear zero equations for the two-block flag, in row order. -/
namespace SFTDimension.FlagTriangle
open Bridge Signed Signed.Effective
variable {d e r f : Nat} {R : ZMat (d+e) (r+f)}

theorem up_unit (i : Fin d) : up d e (unitVec i) = unitVec (i.castAdd e) := by
  funext j
  cases j using Fin.addCases with
  | left j => simp [up,cat,unitVec,Fin.ext_iff]
  | right j =>
    have ne : i.castAdd e ≠ j.natAdd d := by
      intro h
      have := congrArg Fin.val h
      simp only [Fin.val_castAdd,Fin.val_natAdd] at this
      omega
    simp [up,cat,unitVec,ne]

theorem dn_unit (i : Fin e) : dn d e (unitVec i) = unitVec (i.natAdd d) := by
  funext j
  cases j using Fin.addCases with
  | left j =>
    have ne : i.natAdd d ≠ j.castAdd e := by
      intro h
      have := congrArg Fin.val h
      simp only [Fin.val_castAdd,Fin.val_natAdd] at this
      omega
    simp [dn,cat,unitVec,ne]
  | right j => simp [dn,cat,unitVec,Fin.ext_iff]

theorem src_entry (R : ZMat (d+e) (r+f)) (i : Fin d) (j : Fin r) :
    (src R).entry i j = R.entry (i.castAdd e) (j.castAdd f) := by
  change R (up d e (unitVec i)) _ = _
  rw [up_unit]; rfl

theorem dst_entry (R : ZMat (d+e) (r+f)) (i : Fin e) (j : Fin f) :
    (dst R).entry i j = R.entry (i.natAdd d) (j.natAdd r) := by
  change R (dn d e (unitVec i)) _ = _
  rw [dn_unit]; rfl

theorem off_entry (R : ZMat (d+e) (r+f)) (i : Fin d) (j : Fin f) :
    (off R).entry i j = R.entry (i.castAdd e) (j.natAdd r) := by
  change R (up d e (unitVec i)) _ = _
  rw [up_unit]; rfl

theorem low_entry (R : ZMat (d+e) (r+f)) (i : Fin e) (j : Fin r) :
    (low R).entry i j = R.entry (i.natAdd d) (j.castAdd f) := by
  change R (dn d e (unitVec i)) _ = _
  rw [dn_unit]; rfl

theorem tri_iff : Tri R ↔ ∀ i : Fin e, ∀ j : Fin r, R.entry (i.natAdd d) (j.castAdd f) = 0 := by
  constructor
  · intro h i j
    rw [←low_entry,h]
    rfl
  · intro h
    have eq : (low R).entry = (integral (zero e r)).entry := by
      funext i j
      rw [low_entry,h]; rfl
    exact (low R).expand.symm.trans ((congrArg ZMat.ofRows eq).trans (integral (zero e r)).expand)

#print axioms tri_iff
end SFTDimension.FlagTriangle
