import SFTDimension.ClockConsequences

/-! Effective transversals for arbitrary primitive pairs. For equal
endpoints the returned list has one entry per coset of the image of
the dimension representation. -/
namespace SFTDimension.DimensionCosets
open Signed Signed.Effective DenseImage JointReturns ClockTrace
open CosetLag JointSigned OrbitCount
variable {d e : Nat} {A : Mat d d} {B : Mat e e}

theorem related_iff (U V : Iso A B) :
    Related U V ↔ ∃ F : BlockIso A A, PlaqueAction.canonical F = V.inv ∘ U.act :=
  (PreparedActualExistence.realizes_iff_path (U.thenIso V.flip)).symm

theorem agree_related (x : Primitive A) {U V : Iso A B} (h : Agree U V) :
    Related U V := by
  let W := U.thenIso V.flip
  change Path A A W.act
  by_cases sm : Unmarked.tiny A = true
  · have eq := Unmarked.tiny_dim sm
    subst d
    have hh := Unmarked.tiny_one.mp sm
    subst A
    exact FullRange.transfer (by decide : 0 < 1) (.refl _) (.refl _) W
  apply (ExactRange.marked x x W).mpr
  obtain ⟨b,hb,q⟩ := path_compatible (U:=Iso.ident A) (Path.nil A)
  refine ⟨b,hb,fun i hi z=>?_⟩
  have lt : i < (counts A).length :=
    Nat.lt_of_not_ge (fun a => (Nat.ne_of_gt (Unmarked.tail x sm [] i hi a)) z)
  rw [show W = U.thenIso V.flip from rfl,chi_diff U V (by omega), h i ⟨hi,lt,z⟩,
    Nat.add_sub_cancel_left,Nat.mod_self,←chi_identity A (n:=i) (by omega)]
  exact q i hi z

def same (s t : Data A B) : Bool := pass (TerminalReadout.delta s t)

theorem same_iff (x : Primitive A) (s t : Data A B) :
    same s t = true ↔ Related s.iso t.iso := by
  rw [same,pass_iff x x,←ExactRange.marked x x,TerminalReadout.delta,comp_act]
  rfl

def prune : List (Data A B) → List (Data A B)
  | [] => []
  | s::l =>
    let r := prune l
    if r.any (same s) then r else s::r

theorem distinct (x : Primitive A) (l : List (Data A B)) :
    (prune l).Pairwise (fun s t => ¬Related s.iso t.iso) := by
  induction l with
  | nil => exact .nil
  | cons s l ih =>
    rw [prune]
    split
    · exact ih
    next no =>
      exact .cons (fun t m q => no (List.any_eq_true.mpr ⟨t,m,(same_iff x s t).mpr q⟩)) ih

theorem retained (x : Primitive A) (l : List (Data A B)) (s : Data A B) (m : s ∈ l) :
    ∃ t ∈ prune l, Related s.iso t.iso := by
  induction l with
  | nil => contradiction
  | cons u l ih =>
    rw [prune]
    rcases List.mem_cons.mp m with rfl|m
    · split
      next h =>
        obtain ⟨t,w,z⟩ := List.any_eq_true.mp h
        exact ⟨t,w,(same_iff x _ _).mp z⟩
      · exact ⟨_,List.mem_cons_self ..,(equivalence A B).refl _⟩
    · obtain ⟨t,w,z⟩ := ih m
      split
      · exact ⟨t,w,z⟩
      · exact ⟨t,List.mem_cons_of_mem _ w,z⟩

def raw : FilteredDecision.Packet A B → List (Data A B)
  | none => []
  | some (s,g) => representatives s g

def transversal (A : Mat d d) (B : Mat e e) (x : Primitive A) (y : Primitive B) :=
  prune (raw ((rows universal).make A B x y))

theorem exact_classes (x : Primitive A) (y : Primitive B) :
    (transversal A B x y).Pairwise (fun s t => ¬ Related s.iso t.iso) ∧
    ∀ U : Iso A B, ∃ t ∈ transversal A B x y, Related U t.iso := by
  refine ⟨distinct x _,?_⟩
  intro U
  have cv := (rows universal).exactRows A B x y
  unfold transversal
  cases h : (rows universal).make A B x y <;> rw [h] at cv
  · exact (show ¬Nonempty (Iso A B) from cv).elim ⟨U⟩
  next v =>
    obtain ⟨s,g⟩ := v
    obtain ⟨a,m,ha⟩ := representative s g cv U
    obtain ⟨t,w,p⟩ := retained x _ a m
    exact ⟨t,w,(equivalence A B).trans (agree_related x ha) p⟩

def index (A : Mat d d) (x : Primitive A) := (transversal A A x x).length

theorem finite_index (x : Primitive A) : FiniteIndex A := by
  refine ⟨(transversal A A x x).map Data.iso,fun U=>?_⟩
  obtain ⟨t,w,r⟩ := (exact_classes x x).2 U
  exact ⟨_,List.mem_map.mpr ⟨t,w,rfl⟩,r⟩

theorem abelian (x : Primitive A) (U V : Iso A A) :
    Related (U.thenIso V) (V.thenIso U) := by
  apply agree_related x
  intro i g
  have p : 0<i := by have :=g.1;omega
  rw [chi_comp U V p,chi_comp V U p,Nat.add_comm]

theorem mul_related (x : Primitive A) {U V W Z : Iso A A}
    (h : Related U V) (k : Related W Z) : Related (U.thenIso W) (V.thenIso Z) :=
  (equivalence A A).trans (translate h W)
    ((equivalence A A).trans (abelian x V W)
      ((equivalence A A).trans (translate k V) (abelian x Z V)))

/-- The selected class has a finite presentation. -/
def locate (x : Primitive A) (y : Primitive B) (s : Data A B) :
    {t : Data A B // t ∈ transversal A B x y ∧ Related s.iso t.iso} := by
  let l := transversal A B x y
  have p : (l.find? (same s)).isSome = true := by
    obtain ⟨t,m,h⟩ := (exact_classes x y).2 s.iso
    exact List.find?_isSome.mpr ⟨t,m,(same_iff x s t).mpr h⟩
  have w := Option.some_get p
  exact ⟨_,List.mem_of_find?_eq_some w.symm,(same_iff x s _).mp (List.find?_some w.symm)⟩

def multiply (x : Primitive A) (s t : Data A A) := (locate x x (comp s t)).val

theorem multiply_spec (x : Primitive A) (s t : Data A A) :
    multiply x s t ∈ transversal A A x x ∧ Related (s.iso.thenIso t.iso) (multiply x s t).iso := by
  obtain ⟨m,h⟩ := (locate x x (comp s t)).property
  refine ⟨m,?_⟩
  unfold Related
  rw [← comp_act]
  exact h

#print axioms exact_classes
#print axioms finite_index
#print axioms abelian
#print axioms mul_related
#print axioms locate
#print axioms multiply_spec
end SFTDimension.DimensionCosets

namespace SFTDimension.JointSigned
open OrbitCount Signed PlaqueAction
/-- One common word in the allowed tuple changes, with actual
time-one block isomorphisms on the primitive pairs. -/
theorem simultaneous_word {n : Nat} {D : Inputs n} (l : List (Change D)) :
    (run l).isSome = true ↔ ∃ x, ImplicitOrbit.Generated l x ∧
      ∀ i, ∃ F : BlockIso (D.A i) (D.B i), canonical F = (candidate x i).iso.act := by
  rw [word_iff]
  apply exists_congr
  intro x
  apply and_congr_right
  intro _
  apply forall_congr'
  intro i
  rw [ExactRange.canonical_range (D.a i) (D.b i)]
  exact periodicMatch_iff _ _ (fun j (h : 2 ≤ j) => chi_bound _ (by omega))

#print axioms simultaneous_word
end SFTDimension.JointSigned
