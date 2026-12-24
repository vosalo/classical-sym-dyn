import SFTDimension.TowerCost
import SFTDimension.UnipotentRep
import SFTDimension.BoxCoverage

/-!
Sign–gyration characters are insensitive to unipotent corrections.

This is an assertion about ordered dimension triples and their signed
characters. Realization by actual conjugacies is a separate assertion.
Neither primitivity nor injectivity of the time maps is needed here.
-/
namespace SFTDimension.Signed
variable {d e n : Nat} {X : Mat d d} {Y : Mat e e}

/-- If a power of U−I vanishes on the direct limit, all of its signed
character values vanish, simultaneously. -/
theorem chi_unipotent {U : Iso X X} (h : Unipotent U) (hn : 0 < n) :
    chi U n = 0 := by
  obtain ⟨R,k,t,N,p,⟨w⟩,comm,nil,rep⟩ := unipotent_walk U h
  rw [chi_read U w p hn]
  exact w.unipotent comm nil rep hn

/-- This conclusion is periodic compatibility alone. -/
theorem Unipotent.compatible {U : Iso X X} (h : Unipotent U) : Compatible U := by
  obtain ⟨p,hp,f⟩ := path_compatible (U:=Iso.ident X) (.nil X)
  refine ⟨p,hp,fun i hi z => ?_⟩
  rw [chi_unipotent h (by omega),← chi_identity X (n:=i) (by omega)]
  exact f i hi z

/-- Change an isomorphism by a unipotent automorphism at the target. -/
theorem chi_same_target {U V : Iso X Y} (h : Unipotent (U.flip.thenIso V))
    (hn : 0 < n) : chi U n = chi V n := by
  have act : (U.thenIso (U.flip.thenIso V)).act = V.act :=
    funext fun x => congrArg V.act (U.left x)
  have e := chi_ext _ _ act hn
  rw [chi_comp _ _ hn,chi_unipotent h hn,Nat.add_zero,Nat.mod_eq_of_lt (chi_bound U hn)] at e
  exact e

theorem chi_same_source {U V : Iso X Y} (h : Unipotent (V.thenIso U.flip))
    (hn : 0 < n) : chi U n = chi V n := by
  have act : ((V.thenIso U.flip).thenIso U).act = V.act :=
    funext fun x => U.right (V.act x)
  have e := chi_ext _ _ act hn
  rw [chi_comp _ _ hn,chi_unipotent h hn,Nat.zero_add,Nat.mod_eq_of_lt (chi_bound U hn)] at e
  exact e

theorem compatible_same_target {U V : Iso X Y} (h : Unipotent (U.flip.thenIso V)) :
    Compatible U ↔ Compatible V := by
  constructor
  · rintro ⟨p,hp,f⟩
    exact ⟨p,hp,fun i hi z => (chi_same_target h (by omega : 0 < i)).symm.trans (f i hi z)⟩
  · rintro ⟨p,hp,f⟩
    exact ⟨p,hp,fun i hi z => (chi_same_target h (by omega : 0 < i)).trans (f i hi z)⟩

end SFTDimension.Signed
