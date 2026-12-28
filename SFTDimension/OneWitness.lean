import SFTDimension.TopComparison

/-!
For the existential comparison at a fixed height one may choose the
compatible isomorphism to be the one induced by the accepted word.
This changes the quantifier over isomorphisms. It gives no comparison
with a separately prescribed isomorphism.

An arbitrary numerical height evaluated only at actual input caps
can be made into a height rule by a finite monotone envelope. Its
sufficiency on conjugate pairs remains an explicit premise.
-/
namespace SFTDimension.Signed.TopLayers
open Dim
variable {d e : Nat} {X : Mat d d} {Y : Mat e e}

/-- Every ordered isomorphism compares with itself for zero operators. -/
theorem SameTops.self_zero (U : Iso X Y) :
    SameTops (fun _ => 0) (fun _ => 0) 1 U U := by
  have negzero : -(0 : Dim Y) = 0 := by
    rw [← stage_zero (A:=Y) 0,← stage_neg]
    simp
  refine ⟨⟨rfl,fun _ _ => (sum_zero Y).symm⟩,fun _ => negzero.symm,
    fun _ => rfl,fun _ => U.forward.zero,fun _ => U.forward.zero,?_⟩
  intro s hs ht x _
  have one : s = 1 := by omega
  subst s
  refine ⟨1,0,0,Nat.zero_lt_one,rfl,rfl,?_⟩
  have cancel (z : Dim Y) : z + -z = 0 := by
    obtain ⟨k,v,rfl⟩ := stage_surj z
    rw [← stage_neg,← stage_add,← stage_zero (A:=Y) k]
    congr 1
    funext i
    change v i + -(v i) = (0 : Int)
    omega
  rw [cancel,copies,copies]

end SFTDimension.Signed.TopLayers

namespace SFTDimension.SignedBox
open Signed Signed.TopLayers ArithMixReduce Topology
variable {d e D H : Nat} {X : Mat d d} {Y : Mat e e}

/-- Any chain whose own ordered action is compatible gives a hit. -/
theorem hit_iff_one_chain (x : Primitive X) (y : Primitive Y) (one : 1 ≤ H) :
    Hit X Y D H ↔
      ∃ u : Transport (integral X) (integral Y),
        Chain X Y D H (integral Y) u ∧ Compatible (u.ordinary x y).iso := by
  constructor
  · intro h
    obtain ⟨w,hw,eq,ok⟩ := (scan_iff x y).mp ((scan_hit x y one).mpr h)
    exact ⟨_,Chain.finish one hw eq,ok⟩
  · rintro ⟨u,c,ok⟩
    exact ⟨_,_,ok,c.normalize one x y,(u.normalize x y).property.1,
      fun i hi => (Transport.positiveData_val _ _ (by have := hi.1; omega : 0 < i)).symm⟩

/-- At the proposed height the rational-top formulation and the
finite gap witness have exactly the same existential force. -/
theorem oneComparison_iff_hit (x : Primitive X) (y : Primitive Y) :
    OneComparison X Y x y ↔
      Hit X Y (d+e) (proposed d e (max (cap X) (cap Y))) := by
  rw [hit_iff_one_chain x y (proposed_one ..)]
  constructor
  · rintro ⟨U,u,L,M,t,ok,c,h⟩
    exact ⟨u,c,h.compatible.mp ok⟩
  · rintro ⟨u,c,ok⟩
    exact ⟨_,u,_,_,1,ok,c,SameTops.self_zero _⟩

theorem oneComparison_iff_scan (x : Primitive X) (y : Primitive Y) :
    OneComparison X Y x y ↔
      scan X Y (d+e) (proposed d e (max (cap X) (cap Y))) x y = true :=
  (oneComparison_iff_hit x y).trans (scan_hit x y (proposed_one ..)).symm

/-- A height suffices if each conjugate pair admits one bounded signed
chain whose own normalized ordered isomorphism is compatible. This
hypothesis is evaluated at the actual entry cap of each pair. -/
def OneWitness (h : Nat → Nat → Nat → Nat) : Prop :=
  ∀ {i j : Nat} (A : Mat i i) (B : Mat j j) (x : Primitive A) (y : Primitive B),
    Conjugate A B →
    ∃ u : Transport (integral A) (integral B),
      Chain A B (i+j) (h i j (max (cap A) (cap B))) (integral B) u ∧
        Compatible (u.ordinary x y).iso

namespace OneWitness
variable {h : Nat → Nat → Nat → Nat}

/-- Finite envelope, so no regularity or monotonicity of h is required. -/
def envelope (h : Nat → Nat → Nat → Nat) (i j : Nat) : Nat → Nat
  | 0 => max 1 (h i j 0)
  | c+1 => max (envelope h i j c) (h i j (c+1))

theorem envelope_bound (h : Nat → Nat → Nat → Nat) (i j : Nat)
    {k c : Nat} (le : k ≤ c) :
    1 ≤ envelope h i j c ∧ h i j k ≤ envelope h i j c := by
  induction c generalizing k with
  | zero =>
    have : k = 0 := by omega
    subst k
    exact ⟨Nat.le_max_left ..,Nat.le_max_right ..⟩
  | succ c ih =>
    rw [envelope]
    have prev := (ih (Nat.zero_le _))
    constructor
    · exact Nat.le_trans prev.1 (Nat.le_max_left ..)
    · by_cases eq : k = c+1
      · subst k; exact Nat.le_max_right ..
      · exact Nat.le_trans (ih (by omega)).2 (Nat.le_max_left ..)

def rule (p : OneWitness h) : HeightRule where
  height := envelope h
  valid A B x y cx cy c := by
    obtain ⟨u,path,ok⟩ := p A B x y c
    obtain ⟨one,le⟩ := envelope_bound h _ _ (Nat.max_le.mpr ⟨cx,cy⟩)
    exact (hit_iff_one_chain x y one).mpr ⟨u,path.raise (Nat.le_refl _) le,ok⟩

theorem correct (p : OneWitness h) (first : ConjugacyFront.FirstOnPrimitive) :
    Combine.Correct p.rule.solve := p.rule.correct first

theorem proposed_iff :
    OneWitness proposed ↔
      ∀ {i j : Nat} (A : Mat i i) (B : Mat j j) (x : Primitive A) (y : Primitive B),
        Conjugate A B → OneComparison A B x y := by
  constructor
  · intro p i j A B x y c
    exact (oneComparison_iff_hit x y).mpr
      ((hit_iff_one_chain x y (proposed_one ..)).mpr (p A B x y c))
  · intro p i j A B x y c
    exact (hit_iff_one_chain x y (proposed_one ..)).mp
      ((oneComparison_iff_hit x y).mp (p A B x y c))

end OneWitness
end SFTDimension.SignedBox

namespace SFTDimension.SignedBox
open Signed ArithMixReduce Topology
variable {d e : Nat} {X : Mat d d} {Y : Mat e e}

/-- Bounds are allowed to depend on the individual entries of both
matrices. There is no prescribed formula for either order or height. -/
structure PairBox where
  size : ∀ {i j : Nat}, Mat i i → Mat j j → Nat × Nat
  valid : ∀ {i j : Nat} (A : Mat i i) (B : Mat j j) (x : Primitive A) (y : Primitive B),
    Conjugate A B →
      ∃ u : Transport (integral A) (integral B),
        Chain A B (size A B).1 (size A B).2 (integral B) u ∧
          Compatible (u.ordinary x y).iso

namespace PairBox

/-- An accepted signed word carries its own compatible isomorphism.
The height is raised to at least one for normalization. -/
def upper (p : PairBox) : LagModulus.Upper where
  check A B x y := scan A B (p.size A B).1 (max 1 (p.size A B).2) x y
  necessary A B x y h := by
    obtain ⟨u,c,ok⟩ := p.valid A B x y h
    apply (scan_hit x y (Nat.le_max_left ..)).mpr
    exact (hit_iff_one_chain x y (Nat.le_max_left ..)).mpr
      ⟨u,c.raise (Nat.le_refl _) (Nat.le_max_right ..),ok⟩
  supported A B x y h := by
    obtain ⟨U,_,ok,_⟩ := (scan_hit x y (Nat.le_max_left ..)).mp h
    exact ⟨U,ok⟩

/-- A pair-dependent finite box can be converted into a uniform lag
bound independently of the first-conjugacy implication. -/
def limit (p : PairBox) : LagModulus.Limit := p.upper.limit

/-- Conversely a uniform lag bound supplies a pair-dependent box. -/
def ofLimit (l : LagModulus.Limit) : PairBox where
  size {i j} A B := (i+j,(fromLimit l).height i j (max (cap A) (cap B)))
  valid {i j} A B x y h := by
    have one : 1 ≤ (fromLimit l).height i j (max (cap A) (cap B)) := by
      exact Nat.succ_pos _
    exact (hit_iff_one_chain x y one).mp
      ((fromLimit l).valid A B x y (Nat.le_max_left ..) (Nat.le_max_right ..) h)

theorem correct (p : PairBox) (first : ConjugacyFront.FirstOnPrimitive) :
    Combine.Correct p.upper.check :=
  fun A B x y => ⟨fun ok => first A B x y (p.upper.supported A B x y ok),
    p.upper.necessary A B x y⟩

end PairBox
end SFTDimension.SignedBox
