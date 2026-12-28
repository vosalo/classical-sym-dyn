import SFTDimension.ShearAcross
import SFTDimension.ShearMarked

namespace SFTDimension.Shear
open Signed Signed.Effective
variable {d e : Nat} {A : Mat d d} {B : Mat e e}
  {L : List (ZMat d d × ZMat e e)}

abbrev Arrow (A : Mat d d) (B : Mat e e) := Transport (integral A) (integral B)
def OK (L : List (ZMat d d × ZMat e e)) (u : Arrow A B) :=
  Across L u.R ∧ Back L u.S
instance (L : List (ZMat d d × ZMat e e)) (u : Arrow A B) : Decidable (OK L u) := by
  unfold OK; infer_instance

private theorem join_map {a b c : Nat} {J : ZMat a a} {K : ZMat b b} {I : ZMat c c}
    {R : ZMat a b} {S : ZMat b c}
    (h : (J.mul R).mul K = J.mul R) (g : (K.mul S).mul I = K.mul S) :
    (J.mul (R.mul S)).mul I = J.mul (R.mul S) := by
  change ((J.mul R).mul S).mul I = (J.mul R).mul S
  rw [← h]
  exact congrArg (fun M => (J.mul R).mul M) g

theorem OK.splice {a b u : Arrow A B} (ha : OK L a) (hb : OK L b) (hu : OK L u) :
    OK L ((a.comp b.flip).comp u) :=
  ⟨fun i j => join_map (join_map (ha.1 i j) (hb.2 i j)) (hu.1 i j),
   fun i j => join_map (hu.2 i j) (join_map (hb.1 i j) (ha.2 i j))⟩

structure Scheme (A : Mat d d) (B : Mat e e) where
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
  forced : ∀ t : Data A B, OK flags (Transport.ofData t)
  correct : ∀ u h, test u h = true ↔ Attains A B u.R

theorem Scheme.spec (s : Scheme A B) : Strong A B ↔ ∃ u h, s.test u h = true := by
  constructor
  · intro h
    obtain ⟨D,p⟩ := h.product
    obtain ⟨E,k,a⟩ := BridgeProducts.shift_equivalence p
    let t : Data A B := ⟨D,E,0,k,by simpa using a⟩
    exact ⟨_,s.forced t,(s.correct _ _).mpr (Attains.of_product p)⟩
  · rintro ⟨u,h,k⟩
    obtain ⟨_,_,p,_⟩ := ((s.correct _ h).mp k).2
    exact p.strong

end SFTDimension.Shear
