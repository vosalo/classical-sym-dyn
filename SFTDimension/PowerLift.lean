import SFTDimension.PeriodicAction

/-!
# Prescribed action on every sufficiently large power

For an ordered dimension isomorphism with representatives R at delay k
and S at delay l, every n ≥ k+l permits a two-edge traversal between
the nth powers. The first edge uses R. The second runs the factorization
of B^n by B^k and B^(n-k) backwards to correct the delay exactly.
The resulting codes have radius at most two in the powered edge shifts.
-/

namespace SFTDimension.PowerLift
open Dim PeriodicAction

variable {d e n k l : Nat} {A : Mat d d} {B : Mat e e}

/-! ### Cofinal identification of ordered dimension groups -/

theorem power_mul (A : Mat d d) (n j : Nat) (v : Vec d) :
    (A.pow n).pow j v = A.pow (j*n) v := by
  induction j with
  | zero => rw [Nat.zero_mul]; rfl
  | succ j ih => rw [Mat.pow_succ, ih, Nat.succ_mul, Mat.pow_add]

private theorem advance {i j : Nat} (h : i ≤ j) (v : Vec d) :
    stage A (j*n) ((A.pow n).pow (j-i) v) = stage A (i*n) v := by
  rw [power_mul, Nat.sub_mul]
  have move := stage_move (A := A) (i*n) (j*n-i*n) v
  rwa [Nat.add_sub_of_le (Nat.mul_le_mul_right n h)] at move

private theorem scale_stage {i j : Nat} {v w : Vec d}
    (h : stage (A.pow n) i v = stage (A.pow n) j w) :
    stage A (i*n) v = stage A (j*n) w := by
  obtain ⟨t, ht⟩ := eq_stage.mp h
  let r := t+i+j
  rw [← advance (j := r) (by unfold r; omega) v,
      ← advance (j := r) (by unfold r; omega) w, ht r (by unfold r; omega)]

/-- The jth stage for A^n is the (j*n)th stage for A.
Choosing a representative has no effect by the next lemma. -/
noncomputable def cofinal (A : Mat d d) (n : Nat) (x : Dim (A.pow n)) : Dim A :=
  stage A ((stage_surj x).choose * n) (stage_surj x).choose_spec.choose

@[simp] theorem cofinal_stage (A : Mat d d) (n j : Nat) (v : Vec d) :
    cofinal A n (stage (A.pow n) j v) = stage A (j*n) v :=
  scale_stage (stage_surj (stage (A.pow n) j v)).choose_spec.choose_spec

theorem cofinal_injective (A : Mat d d) (hn : 0 < n) :
    Function.Injective (cofinal A n) := by
  intro x y he
  obtain ⟨i, v, rfl⟩ := stage_surj x
  obtain ⟨j, w, rfl⟩ := stage_surj y
  rw [cofinal_stage, cofinal_stage] at he
  obtain ⟨t, ht⟩ := eq_stage.mp he
  apply eq_stage.mpr
  refine ⟨t, fun r hr => ?_⟩
  rw [power_mul, power_mul, Nat.sub_mul, Nat.sub_mul]
  exact ht (r*n) (Nat.le_trans hr (Nat.le_mul_of_pos_right r hn))

theorem cofinal_surjective (A : Mat d d) (hn : 0 < n) :
    Function.Surjective (cofinal A n) := by
  intro x
  obtain ⟨j, v, rfl⟩ := stage_surj x
  refine ⟨stage (A.pow n) j (A.pow (j*n-j) v), ?_⟩
  rw [cofinal_stage]
  have move := stage_move (A := A) j (j*n-j) v
  rwa [Nat.add_sub_of_le (Nat.le_mul_of_pos_right j hn)] at move

theorem cofinal_add (x y : Dim (A.pow n)) :
    cofinal A n (x+y) = cofinal A n x + cofinal A n y := by
  obtain ⟨j, v, w, rfl, rfl⟩ := same_stage x y
  rw [← stage_add, cofinal_stage, cofinal_stage, cofinal_stage, stage_add]

theorem cofinal_neg (x : Dim (A.pow n)) : cofinal A n (-x) = -cofinal A n x := by
  obtain ⟨j, v, rfl⟩ := stage_surj x
  rw [← stage_neg, cofinal_stage, cofinal_stage, stage_neg]

theorem cofinal_zero (A : Mat d d) (n : Nat) : cofinal A n 0 = 0 := by
  rw [← stage_zero (A := A.pow n) 0, cofinal_stage, stage_zero]

theorem cofinal_positive (hn : 0 < n) (x : Dim (A.pow n)) :
    positive (cofinal A n x) ↔ positive x := by
  constructor
  · intro hx
    obtain ⟨j, hj⟩ := pos_surj _ hx
    obtain ⟨v, hv, he⟩ := hj (j*n) (Nat.le_mul_of_pos_right j hn)
    have h : stage (A.pow n) j v = x := by
      apply cofinal_injective A hn
      rw [cofinal_stage, he]
    rw [← h]
    exact stage_pos _ hv
  · intro hx
    obtain ⟨j, hj⟩ := pos_surj _ hx
    obtain ⟨v, hv, rfl⟩ := hj j (Nat.le_refl j)
    rw [cofinal_stage]
    exact stage_pos _ hv

/-- One step of powered time corresponds to n original steps. -/
theorem cofinal_time (x : Dim (A.pow n)) :
    cofinal A n (time (A.pow n) x) =
      Dim.map (A.pow n) (A.pow_turn n) (cofinal A n x) := by
  obtain ⟨j, v, rfl⟩ := stage_surj x
  rw [time_stage, cofinal_stage, cofinal_stage, map_stage]

theorem cofinal_delay (x : Dim (A.pow n)) :
    cofinal A n (delay x) = late n (cofinal A n x) := by
  obtain ⟨j, v, rfl⟩ := stage_surj x
  rw [delay_stage, cofinal_stage, cofinal_stage, late_stage, Nat.add_one_mul]

/-! ### Two elementary traversals on the powered shifts -/

/-- Extend the reverse factor only, keeping the specified R. -/
theorem power_edge {R : Mat d e} {S : Mat e d} {t : Nat}
    (h : SE A B R S t) (hn : t ≤ n) :
    SE (A.pow n) (B.pow n) R (S.thenM (A.pow (n-t))) 1 := by
  apply elementary_of_factors
  · apply Mat.ext
    funext x
    change A.pow (n-t) (S (R x)) = A.pow n x
    rw [h.rs, ← Mat.pow_add, Nat.add_sub_of_le hn]
  · apply Mat.ext
    funext y
    change R (A.pow (n-t) (S y)) = B.pow n y
    rw [commute_pow R h.forward, h.sr, ← Mat.pow_add, Nat.add_sub_of_le hn]

/-- The backwards traversal of this loop contributes k original delays. -/
theorem correction (B : Mat e e) (hk : k ≤ n) :
    SE (B.pow n) (B.pow n) (B.pow k) (B.pow (n-k)) 1 := by
  apply elementary_of_factors
  · apply Mat.ext
    funext y
    change B.pow (n-k) (B.pow k y) = B.pow n y
    rw [← Mat.pow_add, Nat.add_sub_of_le hk]
  · apply Mat.ext
    funext y
    change B.pow k (B.pow (n-k) y) = B.pow n y
    rw [← Mat.pow_add, Nat.sub_add_cancel hk]

theorem correction_exact (hk : k ≤ n) (x : Dim (B.pow n)) :
    cofinal B n (delay (Dim.map (B.pow (n-k)) (correction B hk).backward x)) =
      late k (cofinal B n x) := by
  obtain ⟨j, v, rfl⟩ := stage_surj x
  rw [map_stage, delay_stage, cofinal_stage, cofinal_stage, late_stage, Nat.add_one_mul]
  have move := stage_move (A := B) (j*n+k) (n-k) v
  rwa [Nat.add_assoc, Nat.add_sub_of_le hk] at move

/-- Both directions of the same block isomorphism recover the specified
dimension actions. The radius bounds refer to the powered alphabets. -/
theorem realize_at (U : Iso A B) {R : Mat d e} {S : Mat e d}
    (rep : Represents U.act R k) (h : SE A B R S (k+l)) (hn : k+l ≤ n) :
    ∃ (F : BlockIso (A.pow n) (B.pow n)) (V : Iso (A.pow n) (B.pow n)),
      Traversal (A.pow n) (B.pow n) V.act F ∧
      Traversal (B.pow n) (A.pow n) V.inv F.flip ∧
      F.m = 2 ∧ F.n = 2 ∧
      (∀ x, cofinal B n (V.act x) = U.act (cofinal A n x)) ∧
      (∀ y, cofinal A n (V.inv y) = U.inv (cofinal B n y)) := by
  have p := power_edge h hn
  have hk : k ≤ n := by omega
  have q := correction B hk
  let F := (slide p).thenIso (slide q).flip
  let V := (SE.iso (k := 0) (l := 1) p).thenIso (SE.iso (k := 0) (l := 1) q).flip
  have act (x : Dim (A.pow n)) : cofinal B n (V.act x) = U.act (cofinal A n x) := by
    change cofinal B n (delay (Dim.map (B.pow (n-k)) q.backward (Dim.map R p.forward x))) = _
    rw [correction_exact hk]
    obtain ⟨j, v, rfl⟩ := stage_surj x
    rw [map_stage, cofinal_stage, cofinal_stage, late_stage, rep]
  refine ⟨F, V, (Traversal.edge p).append (.back q),
    (Traversal.edge q).append (.back p), rfl, rfl, act, ?_⟩
  intro y
  have he := act (V.inv y)
  rw [V.right] at he
  rw [he, U.left]

/-- All sufficiently large powers realize the prescribed action exactly
under the cofinal identifications, without a residual time correction. -/
theorem prescribed (U : Iso A B) :
    ∃ N : Nat, 0 < N ∧ ∀ n ≥ N,
      ∃ (F : BlockIso (A.pow n) (B.pow n)) (u : Dim (A.pow n) → Dim (B.pow n)),
        Traversal (A.pow n) (B.pow n) u F ∧
        ∀ x, cofinal B n (u x) = U.act (cofinal A n x) := by
  obtain ⟨k, l, R, S, rep, _, h⟩ := U.shift_equivalence
  refine ⟨max 1 (k+l), by omega, fun n hn => ?_⟩
  obtain ⟨F, V, t, _, _, _, act, _⟩ := realize_at U rep h (n := n) (by omega)
  exact ⟨F, V.act, t, act⟩

end SFTDimension.PowerLift
