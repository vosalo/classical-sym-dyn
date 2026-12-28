import SFTDimension.ShearPrimitive

/-! Marked realization on a connected two-component shift. -/
namespace SFTDimension.Shear
open Bridge Signed Signed.Effective FlagTriangle BridgeGrowth Bipartite
open PreparedActualExistence PeriodicAction PlaqueAction
variable {d e r f k l : Nat} {P : Mat d d} {X : Mat d e} {H : Mat e e}
  {Q : Mat r r} {Y : Mat r f} {G : Mat f f}

theorem eligible (p : Primitive P) (q : Primitive Q)
    (u : Transport (integral P) (integral Q)) : Eligible u ↔ Attains P Q u.R := by
  constructor
  · intro h
    obtain ⟨k,w⟩ := h.eventual p q
    obtain ⟨D,s,t⟩ := w k (Nat.le_refl _)
    rw [ZMat.iter_integral] at t
    exact ⟨u.se.forward,k,D,s,fun x => congrArg (fun M => M x) t⟩
  · intro h
    obtain ⟨k,w⟩ := h.late
    obtain ⟨D,s,t⟩ := w k (Nat.le_refl _)
    have pos : u.Positive := by
      apply u.positive_of_ahead p q
      refine ⟨k,?_⟩
      rw [ZMat.iter_integral,t]
      intro i j; simp
    obtain ⟨v,a⟩ := pos.data
    have path : Path P Q v.iso.act := by
      have rep : Represents v.iso.act v.P v.k := map_rep v.P v.h.forward v.k
      rw [path_iff_product rep]
      obtain ⟨b,c,_,eq⟩ := a
      obtain ⟨R,pr,wR⟩ := w (b+k) (by omega)
      have same : v.P.thenM (Q.pow (c+k)) = R := by
        apply Mat.ext; funext x
        have g := eq x
        rw [ZMat.iter_integral,ZMat.iter_integral] at g
        change Q.pow b (u.R x) = Q.pow c (v.P x) at g
        change Q.pow (c+k) (v.P x) = _
        rw [Q.pow_add,←g,←Q.pow_add]
        exact congrArg (fun M => M x) wR
      exact ⟨c+k,same.symm ▸ pr⟩
    obtain ⟨bits,ok,z⟩ := path_compatible (U:=v.iso) path
    refine ⟨pos,bits,ok,fun i hi t => ?_⟩
    rw [a.val_eq (by omega),Transport.ofData_val v (by omega),z i hi t]

local notation "A" => upper P X H
local notation "B" => upper Q Y G

theorem signed_accept (p : Primitive P) (h : Primitive H) (q : Primitive Q) (g : Primitive G)
    (x : PositiveEntry X) (y : PositiveEntry Y)
    {u : Transport (integral A) (integral B)} (hu : Preserves u) :
    accept p h q g hu = true ↔ Attains A B u.R := by
  rw [accept_iff,eligible p q,eligible h g,signed_iff p h q g x y hu.1 u.se.forward]
  rfl

variable {R : Mat (d+e) (r+f)} {S : Mat (r+f) (d+e)}
theorem auto_flag (p : Primitive P) (h : Primitive H) (q : Primitive Q) (g : Primitive G)
    (y : PositiveEntry Y) (a : SE A B R S (k+l)) :
    Preserves (Transport.ofData (X:=A) (Y:=B) ⟨R,S,k,l,a⟩) := by
  obtain ⟨D,T,E,F,V,J,rfl,rfl⟩ := automatic p h q g y a
  exact ⟨tri_upper _ _ _,tri_upper _ _ _⟩

theorem marked (p : Primitive P) (h : Primitive H) (q : Primitive Q) (g : Primitive G)
    (x : PositiveEntry X) (y : PositiveEntry Y) (a : SE A B R S (k+l)) :
    accept p h q g (auto_flag p h q g y a) = true ↔
      ∃ F : BlockIso A B, canonical F = a.iso.act := by
  rw [signed_accept p h q g x y,realizes_iff_path]
  exact attain_path (map_rep R a.forward k) a.forward

theorem paired (p : Primitive P) (h : Primitive H) (q : Primitive Q) (g : Primitive G)
    (x : PositiveEntry X) (y : PositiveEntry Y) (a : SE A B R S (k+l)) :
    accept p h q g (auto_flag p h q g y a) = true ↔
      ∃ N, ∀ i j, N ≤ i → N ≤ j →
        PairedProduct A B (R.thenM ((B).pow i)) (S.thenM ((A).pow j)) (k+l+i+j) := by
  rw [marked p h q g x y,realizes_iff_path,PairedProduct.eventual a]

#print axioms eligible
#print axioms signed_accept
#print axioms marked
#print axioms paired
end SFTDimension.Shear
