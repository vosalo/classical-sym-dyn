import SFTDimension.Williams
import SFTDimension.Endpoints
import SFTDimension.StageCost
import SFTDimension.Little

/-!
The unmarked decision reduction. Orbit counts, the tail bound, the
two finite scans, and the conversion between a time-one conjugacy
and a chain of elementary nonnegative factorizations are proved.
Three mathematical inputs remain separate below. In particular the
construction of the finite list of cosets is not part of this reduction.
-/
namespace SFTDimension.Unmarked
open Decision Relative FiniteImage Bipartite
variable {d e : Nat} {A : Mat d d} {B : Mat e e}

/-- Special treatment of the one-point shift. -/
def tiny (A : Mat d d) : Bool := decide (d = 1 ∧ ∀ i j, mult A i j = 1)

theorem tiny_one {A : Mat 1 1} : tiny A = true ↔ A = Little.full 1 := by
  simp only [tiny,decide_eq_true_eq,true_and]
  constructor
  · intro h
    apply Mat.ext
    apply funext
    apply Mat.by_rows
    intro i
    funext j
    rw [← mult_cast,h]
    have : i = j := by omega
    simp [Little.full,unitVec,this]
  · rintro rfl i j
    have : i = j := by omega
    simp [Little.full,mult,unitVec,this]

theorem tiny_dim (h : tiny A = true) : d = 1 :=
  ((decide_eq_true_eq.mp h) : d = 1 ∧ ∀ i j, mult A i j = 1).1

theorem tiny_of_strong (ha : Primitive A) (s : Strong A B) (h : tiny B = true) :
    tiny A = true := by
  have he := tiny_dim h
  subst e
  have eq := tiny_one.mp h
  subst B
  obtain ⟨U,_⟩ := strong_iff_path.mp s
  obtain ⟨k,l,R,S,_,_,se⟩ := U.shift_equivalence
  obtain ⟨t,ht,hp⟩ := Little.late_diagonal ha (k+l)
  have size := Little.size_bound se t ht hp
  rw [Nat.one_pow] at size
  have hd : d = 1 := by have := ha.1; omega
  subst d
  exact tiny_one.mpr (Little.one_vertex_eq se (by decide))

theorem single (hb : Primitive B) (ta : tiny A = true) :
    tiny B = true ↔ Strong A B := by
  constructor
  · intro tb
    have ha := tiny_dim ta
    have he := tiny_dim tb
    subst d; subst e
    rw [tiny_one.mp ta,tiny_one.mp tb]
    exact .refl _
  · intro s
    exact tiny_of_strong hb s.symm ta

theorem tail (ha : Primitive A) (large : tiny A ≠ true) (cs : List Coset) :
    (FiniteImage.table (OrbitCount.counts A) cs).Tail (OrbitCount.count A) := by
  by_cases hd : 1 < d
  · exact OrbitCount.tail ha hd _
  have dim : d = 1 := by have := ha.1; omega
  subst d
  have pos : 0 < mult A 0 0 := by
    obtain ⟨k,hk⟩ := PeriodBound.mixing ha
    obtain ⟨p⟩ := hk (k+1) (by omega) 0 0
    have h := Nat.zero_lt_of_lt (p.edge 0).copy.isLt
    have hu : (p.edge 0).dst = 0 := by omega
    rw [p.start,hu] at h
    exact h
  have two : 1 < mult A 0 0 := by
    apply Nat.lt_of_not_ge
    intro h
    apply large
    simp only [tiny,decide_eq_true_eq,true_and]
    intro i j
    rw [show i = 0 by omega,show j = 0 by omega]
    omega
  exact fun n hn _ => OrbitCount.one_supply ha two n (by omega)

/-- The first comparison only needs to build some graph recoding.
The order k and the padded dimension can depend on the input map. -/
structure Comparison (A : Mat d d) (B : Mat e e) (a c : Nat → Nat) where
  T : Tower
  m : Nat
  k : Nat
  gap : 2*m+2 < k
  delta : T.B k
  isolated : Plan a m → T.B k
  signed : T.Reads m delta c
  auxiliary : ∀ p, T.Reads m (isolated p) (Periodic.sg p.action)
  graph : ∀ p, T.down m k (by have := gap; omega) delta =
      T.down m k (by have := gap; omega) (isolated p) →
      ∃ D, d ≤ D ∧ e ≤ D ∧ Rectangle.Chain (Rectangle.pad A D) (Rectangle.pad B D)


theorem Comparison.conjugate {a c : Nat → Nat} (C : Comparison A B a c) (feas : Feasible a c) :
    Topology.Conjugate A B := by
  obtain ⟨r,h⟩ := C.T.onto C.k C.delta
  let p := selected a c C.m C.m
  have pass : check a c C.m = true := (feasible_iff_all_checks _ _).mp feas _
  have eq : C.T.down C.m C.k (by have := C.gap; omega) C.delta =
      C.T.down C.m C.k (by have := C.gap; omega) (C.isolated p) := by
    apply C.T.compare _ C.signed (C.auxiliary p)
    intro i hi hu
    have hc : c i < i := by
      rw [C.signed r h i hi hu]
      exact r.lt _ (by omega)
    symm
    apply Eq.trans (b := Periodic.sg (Periodic.build a c (signs a c C.m)) i)
    · apply sg_congr (by omega)
      intro j hj hj'
      unfold Plan.action
      rw [if_pos ⟨hj,by omega⟩]
      rfl
    · exact Periodic.build_sg _ _ _ (signs_allowed _ _ _) hi hc
        ((check_spec _ _ _).mp pass i hi hu)
  obtain ⟨D,u,v,chain⟩ := C.graph p eq
  exact Topology.block_iff.mp (Rectangle.Chain.block u v chain)

def test (A : Mat d d) (B : Mat e e) (cs : List Coset) : Bool :=
  if tiny A then tiny B else StageCost.run (OrbitCount.counts A) cs

variable {χ : Iso A B → Nat → Nat} {cs : List Coset}

/-- One word and one isomorphism must work simultaneously at all gaps. -/
structure Arithmetic (χ : Iso A B → Nat → Nat) (cs : List Coset) : Prop where
  real : ∀ C ∈ cs, ∀ w, w ⊆ C.alphabet →
    ∃ U, Agrees (OrbitCount.counts A) (OrbitCount.count A) C w (χ U)
  all : ∀ U, ∃ C ∈ cs, ∃ w, w ⊆ C.alphabet ∧
    Agrees (OrbitCount.counts A) (OrbitCount.count A) C w (χ U)

theorem arithmetic_iff (ha : Primitive A) (large : tiny A ≠ true) (h : Arithmetic χ cs) :
    test A B cs = true ↔ ∃ U, Feasible (OrbitCount.count A) (χ U) := by
  rw [test,if_neg large]
  exact StageCost.feasibility (OrbitCount.stored _) (tail ha large cs) h.real h.all


theorem necessary (ha : Primitive A) (hb : Primitive B)
    (arith : Arithmetic χ cs) (nec : Necessity (OrbitCount.count A) χ)
    (conj : Topology.Conjugate A B) : test A B cs = true := by
  have s := (Williams.conjugate_iff ha hb).mp conj
  by_cases sm : tiny A = true
  · rw [test,if_pos sm]
    exact (single hb sm).mpr s
  obtain ⟨U,p⟩ := strong_iff_path.mp s
  exact (arithmetic_iff ha sm arith).mpr ⟨U,feasible_of_match (nec U p)⟩

/-- Acceptance uses no factorization theorem. -/
theorem sufficient (ha : Primitive A) (hb : Primitive B)
    (arith : Arithmetic χ cs)
    (build : ∀ U, Feasible (OrbitCount.count A) (χ U) →
      Nonempty (Comparison A B (OrbitCount.count A) (χ U)))
    (yes : test A B cs = true) : Topology.Conjugate A B := by
  by_cases sm : tiny A = true
  · rw [test,if_pos sm] at yes
    exact Topology.of_strong ((single hb sm).mp yes)
  obtain ⟨U,feas⟩ := (arithmetic_iff ha sm arith).mp yes
  obtain ⟨C⟩ := build U feas
  exact C.conjugate feas

/-- Conditional reduction from primitive conjugacy, with a special
branch that consumes no arithmetic data for the one-point shift. -/
theorem correct (ha : Primitive A) (hb : Primitive B)
    (arith : Arithmetic χ cs) (nec : Necessity (OrbitCount.count A) χ)
    (build : ∀ U, Feasible (OrbitCount.count A) (χ U) →
      Nonempty (Comparison A B (OrbitCount.count A) (χ U))) :
    test A B cs = true ↔ Topology.Conjugate A B :=
  ⟨sufficient ha hb arith build,necessary ha hb arith nec⟩

end SFTDimension.Unmarked

