import SFTDimension.TerminalReadout
import SFTDimension.GraphFibreOperations
import SFTDimension.RadicalSGReduction
import SFTDimension.MarkedScalarRange

/-! The terminal comparison test sees one simultaneous sign, on the full
quotient map. The source ring and the proof of nilpotence are used only
in propositions. Multiplication in the observed matrix ring is ordinary
composition. Multiplication on the original right action is reversed. -/
namespace SFTDimension.TerminalReadout
open Lean.Grind Semiring AddCommGroup FilteredRadical Signed Signed.Effective
open RadicalSGReduction JointSigned
variable {R : Type} [Ring R]

def Aff (a b : R) := a = b ∨ a = -b

theorem Aff.trans {a b c : R} (h : Aff a b) (k : Aff b c) : Aff a c := by
  rcases h with rfl|rfl
  · exact k
  rcases k with rfl|rfl
  · exact .inr rfl
  · exact .inl (neg_neg _)

theorem Aff.symm {a b : R} (h : Aff a b) : Aff b a := by
  rcases h with rfl|rfl
  · exact .inl rfl
  · exact .inr (neg_neg _).symm

theorem Aff.product {a b c d : R} (h : Aff a b) (k : Aff c d) : Aff (a*c) (b*d) := by
  rcases h with rfl|rfl <;> rcases k with rfl|rfl
  · exact .inl rfl
  · exact .inr (Ring.mul_neg ..)
  · exact .inr (Ring.neg_mul ..)
  · exact .inl (by rw [Ring.neg_mul,Ring.mul_neg,neg_neg])

theorem Aff.inv {a b : U R} (h : Aff a.val b.val) : Aff a.back b.back := by
  have eq : a.back = a.back * b.val * b.back := by rw [mul_assoc,b.r,mul_one]
  rw [eq]
  rcases h.symm with e|e
  · exact .inl (by rw [e,a.l,one_mul])
  · exact .inr (by rw [e,Ring.mul_neg,a.l,Ring.neg_mul,one_mul])

variable {d e : Nat} {A : Mat d d} {B : Mat e e}
variable {D : Type} [Ring D]

/-- These fields are all proof data for a given terminal coordinate map.
The source endomorphisms need only be related to the observed ratios. -/
structure Kernel (act : Action D A) (proj : D → R) (F : Data A B → U R) : Prop where
  one : proj 1 = 1
  sub : ∀ a b, proj (a-b) = proj a - proj b
  nil : ∀ a, proj a = 0 → ∃ n : Nat, a^n = 0
  ratio : ∀ u v, ∃ a, act.act a = (v.iso.thenIso u.iso.flip).act ∧
    proj a = (F u).back * (F v).val

namespace Kernel
variable {act : Action D A} {proj : D → R} {F : Data A B → U R} (K : Kernel act proj F)
include K

theorem unip {u v : Data A B} (h : Aff (F u).val (F v).val) :
    Unipotent (v.iso.thenIso u.iso.flip) := by
  obtain ⟨a,exacta,e⟩ := K.ratio u v
  rcases h.symm with same|opp
  · rw [same,(F u).l] at e
    obtain ⟨n,hn⟩ := K.nil (a-1) (by rw [K.sub,e,K.one,sub_self])
    exact unipotent_of_oriented_nil act a _ (.inl exacta) n hn
  · rw [opp,Ring.mul_neg,(F u).l] at e
    have zero : proj 0 = 0 := by
      have z := K.sub 1 1
      rwa [sub_self,sub_self] at z
    have neg : proj (0-a) = 1 := by rw [K.sub,zero,e]; grind
    obtain ⟨n,hn⟩ := K.nil ((0-a)-1) (by rw [K.sub,neg,K.one,sub_self])
    refine unipotent_of_oriented_nil act (0-a) _ (.inr ?_) n hn
    funext x
    rw [act.sub,act.zero,exacta]
    obtain ⟨i,z,hz⟩ := Dim.stage_surj ((v.iso.thenIso u.iso.flip).act x)
    change 0 + -((v.iso.thenIso u.iso.flip).act x) = -((v.iso.thenIso u.iso.flip).act x)
    rw [←hz,←Dim.stage_zero (A:=A) i,←Dim.stage_neg,←Dim.stage_add]
    simp

theorem equal_all {u v : Data A B} (h : Aff (F u).val (F v).val) :
    ∀ i, 0 < i → chi u.iso i = chi v.iso i :=
  fun _ hi => chi_same_source (K.unip h) hi

end Kernel

variable {E Q G : Type} [Ring E] {M : LoopGraph E Q G} {q : Q}

/-- Matrix representation of the terminal fibre with source action by
precomposition. No choice of coordinates at intermediate nodes. -/
structure Coordinates (M : LoopGraph E Q G) (q : Q) (R : Type) [Ring R] where
  label : M.T q → U R
  change : U E → U R
  act : ∀ x g, (label (M.act x g)).val = (label x).val * (change g).val

namespace Coordinates
variable (C : Coordinates M q R)

theorem splice_label (x : M.T q) (y g : U E) :
    (C.label (M.act x y)).val * (C.label x).back * (C.label (M.act x g)).val =
      (C.label (M.act x (y*g))).val := by
  rw [←M.mul,C.act (M.act x y),C.act x g,mul_assoc,←mul_assoc (C.label x).back,
    (C.label x).l,one_mul]

variable [DecidableEq R]
def reader (F : Data A B → U R)
    (mul : ∀ s t w, (F (comp (delta s t) w)).val = (F w).val * (F t).back * (F s).val)
    {act : Action D A} {proj : D → R} (K : Kernel act proj F)
    (lift : ∀ x, (∃ n, M.Walk M.start x n) → ∃ t, Aff (F t).val (C.label x).val)
    (routes : ∀ t, ∃ x, (∃ n, M.Walk M.start x n) ∧ Aff (F t).val (C.label x).val) :
    Reader M q A B where
  test x t := decide ((F t).val = (C.label x).val ∨ (F t).val = -(C.label x).val)
  liftable := by simpa only [decide_eq_true_eq] using lift
  complete := by simpa only [decide_eq_true_eq] using routes
  splice := by
    intro x g y t s w ht hs hw
    simp only [decide_eq_true_eq] at ht hs hw ⊢
    rw [mul,←C.splice_label]
    exact Aff.product (Aff.product hw (Aff.inv (a:=F t) (b:=C.label x) ht)) hs
  same := by
    intro x u v hu hv i hi
    have pi := hi.1
    simp only [decide_eq_true_eq] at hu hv
    exact K.equal_all (u:=u) (v:=v) (Aff.trans hu (Aff.symm hv)) i (by omega)

end Coordinates

open OrderGraph FibreOperations
def graphCoordinates {n r : Nat} {H : Encoding R n} {p : Node n r}
    (model : Source.UnitModel H p E) (c : U R) (hc : c.val=H.time p)
    (central : ∀ i, H.time p*H.mark p i=H.mark p i*H.time p)
    (b : Nat) (target : Node n r) :
    Coordinates ((Source.fibres model c hc central).graph b) target R where
  label x := (show Arrow H p target from x).unit
  change g := (model.read g).unit
  act _ _ := rfl

open Std AnalyticMatrix PerronRawFactors PreparedActualExistence
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]

theorem Reader.conjugacy [DecidableEq Q] (r : Reader M q A B)
    (arch : Arch K) (compact : ConeAttainment K) (factor : FiniteFactorization K)
    (x : Primitive A) (y : Primitive B) :
    Effective.bounded A B (CosetLag.budget r.packet) = true ↔ Topology.Conjugate A B := by
  rw [r.exact_lag x y]
  constructor
  · rintro ⟨U,h⟩
    exact AllSFT.conjugate_iff.mpr (strong_iff_path.mpr
      ⟨U,(marked_classical arch compact factor x y U).mpr h⟩)
  · intro h
    obtain ⟨U,p⟩ := strong_iff_path.mp (AllSFT.conjugate_iff.mp h)
    exact ⟨U,path_compatible (U:=U) p⟩

end SFTDimension.TerminalReadout
