import SFTDimension.SignedScreen
import SFTDimension.ArithMixReduce

/-!
# Exact bounded-lag sign–gyration screening

Both factors have automatic entry bounds at their actual lag. We return a
passing presentation when one exists in the specified lag range. The size
of the range needed for unrestricted conjugacy is a separate question.
-/
namespace SFTDimension.Signed.Effective
open Bipartite ArithMixMod ArithMixReduce LocalDecision

variable {d e n k l L : Nat} {A : Mat d d} {B : Mat e e}
  {P : Mat d e} {Q : Mat e d}

private theorem first_factor {R : Mat d e} {S : Mat e d}
    (eq : R.thenM S = A) (i : Fin d) (j : Fin d) (p : 0 < mult A i j) :
    ∃ t, 0 < mult R i t := by
  let a : Arrow A := ⟨i,j,⟨0,p⟩⟩
  let b := (unpack eq a).left
  have src : b.src = i := (fields eq a).1
  exact ⟨b.dst,by rw [← src]; exact Nat.zero_lt_of_lt b.copy.isLt⟩

private theorem live_power (x : Primitive A) (n : Nat) (i : Fin d) :
    ∃ j, 0 < mult (A.pow n) i j := by
  obtain ⟨_,r,hr,u⟩ := x
  cases r with
  | zero => omega
  | succ r =>
    have live (t : Fin d) : ∃ j, 0 < mult A t j := by
      have eq : A.thenM (A.pow r) = A.pow (r+1) :=
        Mat.ext (funext fun z => A.pow_turn r z)
      exact first_factor eq t t (by unfold mult; have := u t t; omega)
    induction n with
    | zero => exact ⟨i,by simp [mult,unitVec]⟩
    | succ n ih =>
      obtain ⟨t,a⟩ := ih
      obtain ⟨j,b⟩ := live t
      exact ⟨j,Nat.lt_of_lt_of_le (Nat.mul_pos a b) (term_le (A.pow n) A i t j)⟩

/-- Only the opposite matrix needs primitivity for the forward bound. -/
theorem factor_bound (y : Primitive B) (h : SE A B P Q n) (i : Fin d) (j : Fin e) :
    mult P i j ≤ cap (A.pow n) := by
  have pq : P.thenM Q = A.pow n := Mat.ext (funext h.rs)
  have qp : Q.thenM P = B.pow n := Mat.ext (funext h.sr)
  obtain ⟨z,p⟩ := live_power y n j
  obtain ⟨t,q⟩ := first_factor qp j z p
  have a := Nat.le_trans (Nat.le_mul_of_pos_right _ q) (term_le P Q i j t)
  rw [pq] at a
  exact Nat.le_trans a (le_cap _ _ _)

private theorem listed {m : Nat} (h : ∀ i j, mult P i j ≤ m) :
    P ∈ candidates (m+1) d e := by
  let w : Fin d → Fin e → Fin (m+1) := fun i j => ⟨_,Nat.lt_succ_of_le (h i j)⟩
  have eq : matrix (fun i j => (w i j).val) = P :=
    mat_ext fun i j => (mult_matrix _ i j)
  exact List.mem_map.mpr ⟨w,mem_vectors (mem_vectors List.mem_finRange) _,eq⟩

/-- The outer loop visits total lags in ascending order. Only the two
lists of factors for that lag are materialized, not their product. -/
def findBridge (A : Mat d d) (B : Mat e e) (L : Nat) :
    Option (Mat d e × Mat e d × Nat × Nat) :=
  (List.range (L+1)).findSome? fun n =>
    let xs := candidates (cap (A.pow n)+1) d e
    let ys := candidates (cap (B.pow n)+1) e d
    xs.findSome? fun P =>
      ys.findSome? fun Q =>
        ((List.range (n+1)).find? fun k =>
          decide (screen A B P Q k (n-k) = some true)).map (fun k => (P,Q,k,n-k))

def bounded (A : Mat d d) (B : Mat e e) (L : Nat) : Bool := (findBridge A B L).isSome

theorem bounded_iff (x : Primitive A) (y : Primitive B) (L : Nat) :
    bounded A B L = true ↔ ∃ (P : Mat d e) (Q : Mat e d) (k l : Nat),
      k+l ≤ L ∧ screen A B P Q k l = some true := by
  simp only [bounded,findBridge,List.findSome?_isSome_iff,Option.isSome_map,
    List.find?_isSome,decide_eq_true_eq,List.mem_range]
  constructor
  · rintro ⟨n,hn,P,_,Q,_,k,hk,p⟩
    exact ⟨P,Q,k,n-k,by omega,p⟩
  · rintro ⟨P,Q,k,l,lag,p⟩
    obtain ⟨h,_⟩ := (accepts x y).mp p
    refine ⟨k+l,by omega,P,listed (factor_bound y h),Q,listed (factor_bound x h.flip),
      k,by omega,?_⟩
    rwa [Nat.add_sub_cancel_left]

private theorem find_mem {α β : Type} {xs : List α} {f : α → Option β} {v : β}
    (h : xs.findSome? f = some v) : ∃ a ∈ xs, f a = some v := by
  obtain ⟨l,a,r,e,p,_⟩ := List.findSome?_eq_some_iff.mp h
  exact ⟨a,by rw [e]; simp,p⟩

theorem findBridge_sound (h : findBridge A B L = some (P,Q,k,l)) :
    k+l ≤ L ∧ screen A B P Q k l = some true := by
  obtain ⟨n,hn,p⟩ := find_mem h
  obtain ⟨R,_,q⟩ := find_mem p
  obtain ⟨S,_,r⟩ := find_mem q
  obtain ⟨a,ok,e⟩ := Option.map_eq_some_iff.mp r
  obtain ⟨rfl,rfl,rfl,rfl⟩ := (show R = P ∧ S = Q ∧ a = k ∧ n-a = l from by
    simpa only [Prod.mk.injEq] using e)
  have := List.mem_range.mp hn
  have := List.mem_range.mp (List.mem_of_find?_eq_some ok)
  have pass := List.find?_some ok
  exact ⟨by omega,of_decide_eq_true pass⟩

theorem findBridge_stable {N : Nat} {w : Mat d e × Mat e d × Nat × Nat}
    (h : findBridge A B N = some w) (le : N ≤ L) : findBridge A B L = some w := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le le
  clear le
  induction m with
  | zero => exact h
  | succ m ih =>
    rw [Nat.add_succ]
    unfold findBridge at ih ⊢
    rw [List.range_succ,List.findSome?_append,ih]
    rfl

/-- A returned lag is minimal over *all* accepted presentations,
including any not in the searched interval. -/
theorem findBridge_minimal (x : Primitive A) (y : Primitive B)
    (h : findBridge A B L = some (P,Q,k,l)) {R : Mat d e} {S : Mat e d} {u v : Nat}
    (a : screen A B R S u v = some true) : k+l ≤ u+v := by
  by_cases le : L ≤ u+v
  · exact Nat.le_trans (findBridge_sound h).1 le
  have found := (bounded_iff x y (u+v)).mpr ⟨R,S,u,v,Nat.le_refl _,a⟩
  obtain ⟨w,hw⟩ := Option.isSome_iff_exists.mp found
  have eq := Option.some.inj ((findBridge_stable hw (show u+v ≤ L by omega)).symm.trans h)
  rw [eq] at hw
  exact (findBridge_sound hw).1

/-- This identifies the unbounded union independently of any
hypothesis that periodic matches extend to conjugacies. -/
theorem exists_bounded_iff (x : Primitive A) (y : Primitive B) :
    (∃ L, bounded A B L = true) ↔ ∃ U : Iso A B, PeriodicMatch (OrbitCount.count A) (chi U) := by
  constructor
  · rintro ⟨L,p⟩
    obtain ⟨_,_,_,_,_,q⟩ := (bounded_iff x y L).mp p
    obtain ⟨h,a⟩ := (accepts x y).mp q
    exact ⟨h.iso,a⟩
  · rintro ⟨U,p⟩
    obtain ⟨R,S,u,v,_,_,a⟩ := (accepted_maps x y U).mp p
    exact ⟨u+v,(bounded_iff x y _).mpr ⟨R,S,u,v,Nat.le_refl _,a⟩⟩

end SFTDimension.Signed.Effective
