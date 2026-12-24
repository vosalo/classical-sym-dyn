import SFTDimension.TransportNormalized
/-!
Guard-free extraction and the exact periodic problem on a finite network.
Normalization covers either orientation. All statements apply to actual
integral transports. The network coverage and the passage to conjugacy
are isolated as separate remaining obligations.
-/
namespace SFTDimension.Signed
open Effective FiniteImage OrbitCount
variable {d e : Nat} {X : Mat d d} {Y : Mat e e} {Q G : Type}

namespace Transport

/-- The order on this presented map can be decided without a bound
on the primitivity exponent or the lag needed to reach positivity. -/
def isOrdered (u : Transport (integral X) (integral Y)) (x : Primitive X) (y : Primitive Y) :
    Bool := decide ((u.normalize x y).val.R = u.R)

theorem isOrdered_iff (u : Transport (integral X) (integral Y))
    (x : Primitive X) (y : Primitive Y) :
    u.isOrdered x y = true ↔ u.Positive := by
  rw [isOrdered,decide_eq_true_iff]
  have p := (u.normalize x y).property.1
  constructor
  · intro eq
    obtain ⟨i,t⟩ := pos_ahead p
    rw [eq] at t
    exact u.positive_of_ahead x y ⟨i,t⟩
  · intro a
    have eq := (u.normalize x y).property.2.resolve_right (fun h => u.opposite_false x a (h ▸ p))
    rw [eq]

theorem signed_iff (x : Primitive X) (y : Primitive Y) :
    Nonempty (Transport (integral X) (integral Y)) ↔ Nonempty (Iso X Y) := by
  constructor
  · rintro ⟨u⟩
    exact ⟨(u.ordinary x y).iso⟩
  · rintro ⟨U⟩
    obtain ⟨v,_⟩ := Data.covers U
    exact ⟨ofData v⟩

end Transport

namespace Network

def readLetter (t : Data X Y) (gs : List (Data X X))
    (a : Coset.Letter) (ha : a ∈ (t.coset gs).alphabet) :
    {z : Data X X // ∀ i, 2 ≤ i → i < (counts X).length →
      signed i a.2 (Decision.Table.digit ((t.coset gs).vector a) i) % i = chi z.iso i} :=
  have hi : a.1 < gs.length := by simpa [Data.coset] using ((t.coset gs).mem_alphabet a).mp ha
  let z := gs[a.1]
  ⟨if a.2 then invert z else z,by
    intro i p q
    have h : (t.coset gs).vector a = z.row := by simp [Data.coset,Coset.vector,hi,z]
    rw [h,z.read p q,signed]
    split
    · rw [Nat.mod_eq_of_lt (chi_bound z.iso (n:=i) (by omega)),invert_val z i p]
    · exact Nat.mod_eq_of_lt (chi_bound z.iso (by omega))⟩

def play (t : Data X Y) (gs : List (Data X X)) :
    (w : List Coset.Letter) → w ⊆ (t.coset gs).alphabet →
      {s : Data X Y // Agrees (counts X) (count X) (t.coset gs) w (chi s.iso)}
  | [],_ => ⟨t,by
      intro i hi lo _
      change Decision.Table.digit t.row i % i = _
      rw [t.read hi lo,Nat.mod_eq_of_lt (chi_bound _ (by omega))]⟩
  | a::w,hw =>
    let u := play t gs w (List.cons_subset.mp hw).2
    let v := readLetter t gs a (List.cons_subset.mp hw).1
    ⟨before v.val u.val,by
      intro i hi lo z
      rw [Coset.total,before_val _ _ (by omega),Nat.add_mod,u.property i hi lo z,
        v.property i hi lo,Nat.add_comm]⟩

variable [DecidableEq Q] (M : Network X Y Q G)
    (x : Primitive X) (y : Primitive Y)

theorem hits (large : Unmarked.tiny X ≠ true) (yes : M.solve x y = true) :
    M.sys.Reach M.goal := by
  rw [solve,Unmarked.test,if_neg large,StageCost.run_eq,Decision.Table.accept_iff] at yes
  obtain ⟨r,hr,_⟩ := yes
  obtain ⟨C,hC,_⟩ := (mem_rows _).mp hr
  unfold orientedCandidates at hC
  split at hC
  next h => exact (M.visited_iff _).mp h
  next => contradiction

def solution (large : Unmarked.tiny X ≠ true) (yes : M.solve x y = true) :
    {s : Data X Y // Feasible (count X) (chi s.iso)} :=
  let h := M.hits x y large yes
  let z := M.origin x y h
  let C := z.coset (M.gens x)
  let ms := moduli (counts X)
  let t := FiniteImage.table (counts X) [C]
  let ok := fun p : Row × List Coset.Letter => t.test p.1
  match found : (C.lifts ms).find? ok with
  | none => False.elim (by
      have hy := yes
      rw [solve,Unmarked.test,if_neg large,StageCost.run_eq,orientedCandidates,
        dif_pos ((M.visited_iff _).mpr h), Decision.Table.accept_iff] at hy
      obtain ⟨r,hr,ht⟩ := hy
      have hr' : r ∈ keys (C.lifts ms) := by
        simpa [FiniteImage.table,C,z,ms] using hr
      obtain ⟨w,hw⟩ := mem_keys.mp hr'
      exact List.find?_eq_none.mp (show (C.lifts ms).find? ok = none from found) _ hw ht)
  | some (r,w) =>
    have mem : (r,w) ∈ C.lifts ms := List.mem_of_find?_eq_some found
    have hw := (C.system ms).witness (n:=volume ms - 1) mem
    let u := play z (M.gens x) w hw.1
    ⟨u.val,by
      have test : ok (r,w) = true := List.find?_some found
      have pre : t.Prefix (count X) := stored _
      have m := (matches_iff pre C w (chi u.val.iso)).mpr u.property
      rw [hw.2.1] at m
      exact Decision.Table.feasible_of_test pre (Unmarked.tail x large [C]) m test⟩

/-- Every affirmative answer on a nontrivial source gives actual
nonnegative shift equivalence data passing the all-period test. -/
theorem solution_checked (large : Unmarked.tiny X ≠ true) (yes : M.solve x y = true) :
    let t := (M.solution x y large yes).val
    screen X Y t.P t.Q t.k t.l = some true := by
  let t := M.solution x y large yes
  exact (accepts x y).mpr ⟨t.val.h,
    (periodicMatch_iff _ _ (fun n (q : 2 ≤ n) => chi_bound _ (by omega))).mpr t.property⟩

include x y in
theorem may_order : M.goal ∈ M.visited → Nonempty (Iso X Y) := by
  intro h
  exact ⟨(M.origin x y ((M.visited_iff _).mp h)).iso⟩

theorem ordered_complete (cov : M.SignCoverage x y) :
    M.goal ∈ M.visited ↔ Nonempty (Iso X Y) := by
  refine ⟨M.may_order x y,?_⟩
  rintro ⟨U⟩
  obtain ⟨w,hw,eq,_⟩ := cov U
  exact (M.visited_iff _).mpr ⟨w,hw,eq⟩

theorem solves_periodic (cov : M.SignCoverage x y) (large : Unmarked.tiny X ≠ true) :
    M.solve x y = true ↔ ∃ U : Iso X Y, PeriodicMatch (count X) (chi U) := by
  constructor
  · intro yes
    let t := M.solution x y large yes
    exact ⟨t.val.iso,
      (periodicMatch_iff _ _ (fun n (q : 2 ≤ n) => chi_bound _ (by omega))).mpr t.property⟩
  · rintro ⟨U,p⟩
    obtain ⟨r,rfl⟩ := representative_exists U
    exact (finite_iff x large (image_iff_arithmetic.mpr (M.normalized_arithmetic x y cov))).mpr
      ⟨r,r.test_iff.mpr (Decision.feasible_of_match p)⟩

end Network
end SFTDimension.Signed

