import SFTDimension.TransportRangeExtract

/-!
Numerically guarded extraction of feasible ordinary shift equivalences.
The graph already provides signed matrices and proofs of the defining
identities. After that, the only inputs needed for extraction are a
primitivity exponent and a common orientation exponent.
-/

namespace SFTDimension.Signed.Network
open Effective OrbitCount
variable {d e : Nat} {X : Mat d d} {Y : Mat e e} {Q G : Type}

private theorem later {n : Nat} {A : Mat n n} (R : ZMat d n)
    (a t : Nat) (atime : a ≤ t) (h : ∀ i j, 0 ≤ (R.mul ((integral A).iter a)).entry i j) :
    ∀ i j, 0 ≤ (R.mul ((integral A).iter t)).entry i j := by
  intro i j
  change 0 ≤ (integral A).iter t (R (unitVec i)) j
  rw [← Nat.add_sub_of_le atime,Transport.iter_add,ZMat.iter_integral A (t-a)]
  exact (A.pow (t-a)).pos _ (h i) j

private theorem eventual {u : Transport (integral X) (integral Y)} (h : u.Positive) :
    ∃ n, ∀ t ≥ n, u.NonnegAt t t := by
  obtain ⟨n,hp,hq⟩ := u.simultaneous h
  exact ⟨n,fun t ht => ⟨later u.R n t ht hp,later u.S n t ht hq⟩⟩

private theorem uniform (xs : List (Transport (integral X) (integral X)))
    (p : ∀ u ∈ xs, u.Positive) : ∃ n, ∀ t ≥ n, ∀ u ∈ xs, u.NonnegAt t t := by
  induction xs with
  | nil => exact ⟨0,by simp⟩
  | cons u us ih =>
    obtain ⟨a,ha⟩ := eventual (p u (List.mem_cons_self ..))
    obtain ⟨b,hb⟩ := ih (fun v hv => p v (List.mem_cons_of_mem _ hv))
    refine ⟨a+b,fun t ht v hv => ?_⟩
    rcases List.mem_cons.mp hv with rfl|hs
    · exact ha _ (by omega)
    · exact hb _ (by omega) _ hs

variable [DecidableEq Q] (M : Network X Y Q G)

theorem oriented_iff : M.Oriented ↔ ∃ n, ∀ m ≥ n, M.check m m = true := by
  constructor
  · intro o
    by_cases h : M.goal ∈ M.visited
    · obtain ⟨p,q⟩ := o ((M.visited_iff _).mp h)
      obtain ⟨a,ha⟩ := eventual p
      obtain ⟨b,hb⟩ := uniform M.loops q
      refine ⟨a+b,fun m hm => ?_⟩
      rw [check,dif_pos h,Bool.and_eq_true,List.all_eq_true]
      exact ⟨decide_eq_true (ha m (by omega)),fun u hu => decide_eq_true (hb m (by omega) u hu)⟩
    · exact ⟨0,fun _ _ => by rw [check,dif_neg h]⟩
  · rintro ⟨n,h⟩
    exact M.oriented_of_check (h n (Nat.le_refl n))

def Valid (X : Mat d d) (n : Nat) : Prop :=
  0 < d ∧ 0 < n ∧ (∀ i j, 0 < X.pow n (unitVec i) j) ∧ Unmarked.tiny X ≠ true

instance (n : Nat) : Decidable (Valid X n) := by
  unfold Valid
  infer_instance

/-- A returned datum contains actual nonnegative factors. Failure is
inconclusive when a guard fails. -/
def output (n m : Nat) : Option (Data X Y) :=
  if v : Valid X n then
    if c : M.check m m = true then
      if y : M.run = true then
        some (M.extract ⟨v.1,n,v.2.1,v.2.2.1⟩ v.2.2.2 (M.oriented_of_check c) y).val
      else none
    else none
  else none

theorem output_passes {n m : Nat} {a : Data X Y} (ok : M.output n m = some a) :
    PeriodicMatch (count X) (chi a.iso) := by
  unfold output at ok
  split at ok
  next v =>
    split at ok
    next c =>
      split at ok
      next y =>
        obtain rfl := Option.some.inj ok
        exact M.extract_passes _ _ _ _
      next => contradiction
    next => contradiction
  next => contradiction

theorem output_iff (n m : Nat) :
    (M.output n m).isSome = true ↔ Valid X n ∧ M.check m m = true ∧ M.run = true := by
  unfold output
  split <;> simp_all
  split <;> simp_all

theorem output_eventually (x : Primitive X) (y : Primitive Y) (large : Unmarked.tiny X ≠ true)
    (o : M.Oriented) (cov : M.Covers) (c : Topology.Conjugate X Y) :
    ∃ n m, ∀ k ≥ m, (M.output n k).isSome = true := by
  have yes := Unmarked.necessary x y (M.arithmetic o cov) (necessity X Y) c
  obtain ⟨m,hm⟩ := M.oriented_iff.mp o
  obtain ⟨dpos,n,npos,p⟩ := x
  exact ⟨n,m,fun k hk => (M.output_iff n k).mpr
    ⟨⟨dpos,npos,p,large⟩,hm k hk,yes⟩⟩

end SFTDimension.Signed.Network
