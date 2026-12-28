import SFTDimension.LatticeResidues

/-!
Comparison of actual localized subgroups from finite generator
lists. Given denominator stages for each image generator, inclusion
uses a single stable-image residue per generator, with no bound on
the denominator needed for correctness. Two opposite inclusions
compute equality for supplied inverse intertwiners.
-/
namespace SFTDimension.LocalizedSpanTest
open Lean.Grind BetweenLattices LatticeResidues AddCommMonoid AddCommGroup

variable {V W Q : Type} [IntModule V] [IntModule W] [IntModule Q]
variable {T : V → V} (D : LocalizedSandwich.Data W Q)
variable {f : V → W} {l : List V}

omit [IntModule V] in
theorem image_stage (comm : ∀ x, f (T x) = D.T (f x)) (k : Nat) (x : V) :
    f (iter T k x) = iter D.T k (f x) :=
  NilpotentTopIso.commute_iter comm k x

/-- Inclusion after localization reduces to finitely many image
generator membership checks in any valid target subgroup. -/
theorem included_iff {H : Q → Prop} (h : D.Valid H)
    (flin : Additive f) (comm : ∀ x, f (T x) = D.T (f x)) :
    Included (image f (localized T (Span l))) (D.lift H) ↔
      ∀ x ∈ l, D.lift H (f x) := by
  let m := D.lift_sandwich h
  constructor
  · intro inc x hx
    exact inc ⟨x,⟨0,.gen hx⟩,rfl⟩
  · intro hg _ hi
    obtain ⟨x,⟨k,hk⟩,rfl⟩ := hi
    apply (D.sandwich_time m (f x) k).1
    rw [←image_stage D comm]
    have aux (z : V) (hz : Span l z) : D.lift H (f z) := by
      induction hz with
      | zero => rw [flin.zero]; exact m.group.zero
      | gen hg' => exact hg _ hg'
      | add _ _ h1 h2 => rw [flin]; exact m.group.add h1 h2
      | neg _ h1 => rw [flin.neg]; exact m.group.neg h1
    exact aux _ hk

variable [BEq Q] [LawfulBEq Q]

/-- Boolean inclusion test. The supplied stage need only clear the
individual generator in the ordinary target lattice. There is no
common uniform denominator bound assumed. -/
def test (f : V → W) (l : List V) (s : List Q) (stage : V → Nat) : Bool :=
  l.all (fun x => s.contains (D.code (f x) (stage x)))

theorem test_correct (s : List Q) (stage : V → Nat)
    (h : D.Valid (fun q => q ∈ s))
    (flin : Additive f) (comm : ∀ x, f (T x) = D.T (f x))
    (clear : ∀ x ∈ l, D.D (iter D.T (stage x) (f x))) :
    test D f l s stage = true ↔ Included (image f (localized T (Span l))) (D.lift (fun q => q ∈ s)) := by
  rw [included_iff D h flin comm]
  unfold test
  simp only [List.all_eq_true,List.contains_iff_mem]
  exact ⟨fun a x hx => (D.lift_stage h (clear x hx)).2 (a x hx),
    fun a x hx => (D.lift_stage h (clear x hx)).1 (a x hx)⟩

/-- Applying the test to generated ordinary intersections of two
based lattices. It tests *all* elements of the localized source,
not just a finite-radius truncation. -/
theorem based_test {d e m n : Nat} [NeZero m] [NeZero n]
    (B : Based V d) (C : Based W e) (u : List (Residues d m)) (v : List (Residues e n))
    (hu : (B.quotientData (m:=m)).Valid (fun q => q ∈ u))
    (hv : (C.quotientData (m:=n)).Valid (fun q => q ∈ v))
    (stage : V → Nat) (flin : Additive f) (comm : ∀ x, f (B.T x) = C.T (f x))
    (clear : ∀ x ∈ B.ordinaryGens u, C.D (iter C.T (stage x) (f x))) :
    test C.quotientData f (B.ordinaryGens u) v stage = true ↔
      Included (image f ((B.quotientData (m:=m)).lift (fun q => q ∈ u)))
        ((C.quotientData (m:=n)).lift (fun q => q ∈ v)) := by
  rw [←B.localized_span u hu]
  exact test_correct (T:=B.T) C.quotientData v stage hv flin comm clear

/-- Two opposite inclusions are exact image equality, given inverse
maps. This does not require decidable equality on the ambient group. -/
theorem image_eq_iff {X Y : Type} {P : X → Prop} {Q : Y → Prop}
    {a : X → Y} {b : Y → X} (left : ∀ x, b (a x) = x)
    (right : ∀ y, a (b y) = y) :
    image a P = Q ↔ Included (image a P) Q ∧ Included (image b Q) P := by
  constructor
  · intro h
    refine ⟨by rw [h]; exact fun _ hx => hx,?_⟩
    rintro _ ⟨y,hy,rfl⟩
    obtain ⟨x,hx,e⟩ := (show image a P y by rw [h]; exact hy)
    rw [←e,left]; exact hx
  · rintro ⟨h,g⟩
    funext y; apply propext
    exact ⟨fun hx => h hx,fun hy => ⟨b y,g ⟨y,hy,rfl⟩,right y⟩⟩

/-- Exact image comparison from forward and backward generator
tests. The result is a Boolean once the two finite clearing-stage
lists are supplied. -/
theorem based_equality_test {d e m n : Nat} [NeZero m] [NeZero n]
    (B : Based V d) (C : Based W e) (u : List (Residues d m)) (v : List (Residues e n))
    (hu : (B.quotientData (m:=m)).Valid (fun q => q ∈ u))
    (hv : (C.quotientData (m:=n)).Valid (fun q => q ∈ v))
    {g : W → V} (left : ∀ x, g (f x) = x) (right : ∀ x, f (g x) = x)
    (s1 : V → Nat) (s2 : W → Nat) (flin : Additive f) (glin : Additive g)
    (fc : ∀ x, f (B.T x) = C.T (f x)) (gc : ∀ x, g (C.T x) = B.T (g x))
    (c1 : ∀ x ∈ B.ordinaryGens u, C.D (iter C.T (s1 x) (f x)))
    (c2 : ∀ x ∈ C.ordinaryGens v, B.D (iter B.T (s2 x) (g x))) :
    (test C.quotientData f (B.ordinaryGens u) v s1 &&
     test B.quotientData g (C.ordinaryGens v) u s2) = true ↔
      image f ((B.quotientData (m:=m)).lift (fun q => q ∈ u)) =
        ((C.quotientData (m:=n)).lift (fun q => q ∈ v)) := by
  rw [Bool.and_eq_true,based_test B C u v hu hv s1 flin fc c1,
    based_test C B v u hv hu s2 glin gc c2,image_eq_iff left right]

end SFTDimension.LocalizedSpanTest
