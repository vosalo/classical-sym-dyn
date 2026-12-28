import SFTDimension.ShearRaw
namespace SFTDimension.Shear
open Signed Signed.Effective
structure Panel (A : Mat d d) (B : Mat e e) where
  flags : List (ZMat d d × ZMat e e)
  good : GoodList (integral A) (integral B) flags
  K : Type
  states : List K
  key : ∀ u : Arrow A B, OK flags u → K
  test : ∀ u : Arrow A B, OK flags u → Bool
  mem : ∀ u h, key u h ∈ states
  respects : ∀ u v h g, key u h = key v g → test u h = test v g
  same : ∀ u v h g, (u.comp v.flip).NilError → key u h = key v g
  pre : ∀ a b u v : Arrow A B, ∀ (_ha : OK flags a) (_hb : OK flags b) hu hv hw hz,
    key u hu = key v hv → key ((a.comp b.flip).comp u) hw = key ((a.comp b.flip).comp v) hz
  correct : ∀ u h, test u h = true ↔ Attains A B u.R

end SFTDimension.Shear
