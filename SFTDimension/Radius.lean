import SFTDimension.LocalDecision
import SFTDimension.PointSamples

/-!
For any two finite graphs this procedure returns an actual pair of local
rules or proves that no such pair exists at these radii. Increasing the
radii yields a positive semidecision procedure.
-/
namespace SFTDimension.LocalDecision
open Bipartite PointSamples
variable {d e r s : Nat} {A : Mat d d} {B : Mat e e}

def oneWay (f : Rule A B r) (g : Rule B A s) : Bool :=
  (samples A (r+s+1)).all (fun x => okAt f g x 0)

theorem oneWay_iff (f : Rule A B r) (g : Rule B A s) :
    oneWay f g = true ↔ Good f g := by
  rw [oneWay, List.all_eq_true]
  constructor
  · intro h x i
    obtain ⟨y, hy, eq⟩ := covers (r+s+1) x i
    have e := transfer f g (x := y) (y := x) (i := 0) (j := i)
      (fun k a b => by rw [Int.zero_add]; exact eq k a b)
    exact e ▸ h y hy
  · exact fun h x _ => h x 0

def check (f : Rule A B r) (g : Rule B A s) := oneWay f g && oneWay g f

theorem check_iff (f : Rule A B r) (g : Rule B A s) :
    check f g = true ↔ Good f g ∧ Good g f := by
  rw [check, Bool.and_eq_true, oneWay_iff, oneWay_iff]

def test (A : Mat d d) (B : Mat e e) (r s : Nat) : Bool :=
  (rules A B r).any fun f => (rules B A s).any fun g => check f g

theorem correct (A : Mat d d) (B : Mat e e) (r s : Nat) :
    test A B r s = true ↔ Bounded A B r s := by
  simp only [test, List.any_eq_true, mem_rules, true_and, check_iff, criterion]

structure Solution (A : Mat d d) (B : Mat e e) (r s : Nat) where
  forward : Rule A B r
  backward : Rule B A s
  passed : check forward backward = true

def Solution.iso (p : Solution A B r s) : BlockIso A B :=
  let h := (check_iff _ _).mp p.passed
  h.1.iso h.2


private def pairs (A : Mat d d) (B : Mat e e) (r s : Nat) :=
  (rules A B r).flatMap fun f => (rules B A s).map fun g => (f, g)

def solve (A : Mat d d) (B : Mat e e) (r s : Nat) : Option (Solution A B r s) :=
  match h : (pairs A B r s).find? (fun p : Rule A B r × Rule B A s => check p.1 p.2) with
  | none => none
  | some p => some ⟨p.1, p.2, by have t := List.find?_some h; exact t⟩

theorem solve_iff (A : Mat d d) (B : Mat e e) (r s : Nat) :
    (solve A B r s).isSome = true ↔ Bounded A B r s := by
  unfold solve
  split
  next h =>
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff, criterion]
    rintro ⟨f,g,hf,hg⟩
    have mem : (f,g) ∈ pairs A B r s :=
      List.mem_flatMap.mpr ⟨f,mem_rules _, List.mem_map.mpr ⟨g,mem_rules _,rfl⟩⟩
    have bad := List.find?_eq_none.mp h _ mem
    exact bad ((check_iff _ _).mpr ⟨hf,hg⟩)
  next p h =>
    exact ⟨fun _ => criterion.mpr ⟨p.1,p.2,(check_iff _ _).mp (by have t := List.find?_some h; exact t)⟩,
      fun _ => rfl⟩

theorem conjugate_iff : Topology.Conjugate A B ↔ ∃ n, test A B n n = true := by
  rw [← Topology.block_iff]
  constructor
  · rintro ⟨F⟩
    exact ⟨max F.m F.n, (correct _ _ _ _).mpr ⟨F, Nat.le_max_left _ _, Nat.le_max_right _ _⟩⟩
  · rintro ⟨n,h⟩
    obtain ⟨F,_,_⟩ := (correct _ _ _ _).mp h
    exact ⟨F⟩

theorem sse_iff : Strong A B ↔ ∃ n, test A B n n = true :=
  AllSFT.conjugate_iff.symm.trans conjugate_iff

theorem of_steps {n : Nat} (h : Steps A B n) : test A B n n = true := by
  obtain ⟨F, m, k⟩ := h.block
  exact (correct _ _ _ _).mpr ⟨F,by omega,by omega⟩

theorem to_steps (h : test A B r s = true) :
    ∃ k, Steps A B k ∧ k ≤ 4*(r+s)+2*min r s+3+11*(d+e) := by
  obtain ⟨F, a, b⟩ := (correct _ _ _ _).mp h
  obtain ⟨k, t, l⟩ := AllSFT.quantitative F
  exact ⟨k, t, by omega⟩

end SFTDimension.LocalDecision
