import SFTDimension.TotalFlags
import SFTDimension.TotalPeriod
import SFTDimension.TotalScale
import SFTDimension.TotalSigned
namespace SFTDimension.Shear.Full
open Signed Signed.Effective
variable {d e n : Nat} {A : Mat d d} {B : Mat e e}
def Fit (n : Nat) (L : List (ZMat d d × ZMat e e)) (u : Arrow A B) := Aligned n u ∧ OK L u
structure Probe (n : Nat) (A : Mat d d) (B : Mat e e) where
  flags : List (ZMat d d × ZMat e e)
  good : GoodList (integral (A.pow n)) (integral (B.pow n)) flags
  K : Type
  states : List K
  key : ∀ u : Arrow A B, Fit n flags u → K
  test : ∀ u : Arrow A B, Fit n flags u → Bool
  mem : ∀ u h, key u h ∈ states
  respects : ∀ u v h g, key u h = key v g → test u h = test v g
  same : ∀ u v h g, (u.comp v.flip).NilError → key u h = key v g
  pre : ∀ a b u v : Arrow A B, ∀ (_ha : Fit n flags a) (_hb : Fit n flags b) hu hv hw hz,
    key u hu = key v hv → key ((a.comp b.flip).comp u) hw = key ((a.comp b.flip).comp v) hz
  correct : ∀ u h, Attains (A.pow n) (B.pow n) u.R → (test u h = true ↔ Attains A B u.R)

def Covers (l : List (Probe n A B)) :=
  ∀ v : Data A B, n ∣ v.k+v.l → ∃ s ∈ l, OK s.flags (Transport.ofData v)

theorem pre_eq (s : Probe n A B)
    (a b u v w z : Arrow A B) (ha : Fit n s.flags a) (hb : Fit n s.flags b) (hu hv hw hz)
    (e : w = (a.comp b.flip).comp u) (k : z = (a.comp b.flip).comp v)
    (same : s.key u hu = s.key v hv) :
    s.key w hw = s.key z hz := by
  subst w z
  exact s.pre a b u v ha hb hu hv hw hz same
end SFTDimension.Shear.Full
