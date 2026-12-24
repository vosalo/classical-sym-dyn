import SFTDimension.Basic

/-!
# Eliminating the simultaneous sign variables

At a length with at least two orbits one can set the outgoing parity freely.
Look ahead along the doubling chain for the first missing length before the
next free sign. Request its parity, defaulting to false if no request is made.
Then propagate the choices from the odd roots and check all missing lengths.
The check also catches inconsistent requests, odd-root constraints and residues
outside the allowed set. No enumeration of sign assignments is needed.
-/
namespace SFTDimension

/-- An incoming parity requested by the first visible equation, if any.
Requests need only distinguish zero from nonzero. The final check uses
equality of natural numbers, so even invalid residues cannot slip through. -/
def request (a c : Nat → Nat) (N n : Nat) : Option Bool :=
  if n = 0 ∨ N < n then none
  else if 2 ≤ n ∧ a n = 0 then some (decide (c n ≠ 0))
  else if 2 ≤ a n then none
  else request a c N (2 * n)
termination_by N + 1 - n
decreasing_by omega

/-- Parity entering the equation at n, with free choices made by lookahead. -/
def predicted (a c : Nat → Nat) (N n : Nat) : Bool :=
  if n = 0 then false
  else if n % 2 = 0 then
    if 2 ≤ a (n / 2) then (request a c N n).getD false
    else predicted a c N (n / 2)
  else false
termination_by n
decreasing_by omega

/-- A single simultaneous choice of signs for all the equations. -/
def signs (a c : Nat → Nat) (N l : Nat) : Bool :=
  if 2 ≤ a l then predicted a c N l ^^ (request a c N (2 * l)).getD false
  else false

/-- The executable test. N is an upper bound on the missing lengths. -/
def check (a c : Nat → Nat) (N : Nat) : Bool :=
  (List.range (N + 1)).all fun n =>
    decide (2 ≤ n → a n = 0 → c n = offset n (predicted a c N n))

theorem signs_allowed (a c : Nat → Nat) (N l : Nat) :
    signs a c N l = true → 2 ≤ a l := by
  unfold signs
  split
  · intro; assumption
  · simp

private theorem cancel (x y : Bool) : (x ^^ (x ^^ y)) = y := by
  cases x <;> cases y <;> rfl

theorem carry_signs (a c : Nat → Nat) (N n : Nat) :
    carry (signs a c N) n = predicted a c N n := by
  rw [carry, predicted]
  by_cases hz : n = 0
  · simp only [if_pos hz]
  rw [if_neg hz, if_neg hz]
  by_cases he : n % 2 = 0
  · rw [if_pos he, if_pos he, carry_signs a c N (n / 2), signs]
    by_cases hm : 2 ≤ a (n / 2)
    · rw [if_pos hm, if_pos hm, show 2 * (n / 2) = n by omega, cancel]
    · simp [hm]
  · rw [if_neg he, if_neg he]
termination_by n
decreasing_by omega

private theorem no_sign (a : Nat → Nat) (ε : Nat → Bool)
    (hadm : ∀ l, ε l = true → 2 ≤ a l) (l : Nat) (hlt : ¬2 ≤ a l) :
    ε l = false := by
  cases h : ε l
  · rfl
  · exact (hlt (hadm l h)).elim

/-- Every solution must meet every request. Descend from the upper cutoff. -/
private theorem request_eq (a c : Nat → Nat) (N : Nat) (ε : Nat → Bool)
    (hadm : ∀ l, ε l = true → 2 ≤ a l)
    (hval : ∀ n, 2 ≤ n → n ≤ N → a n = 0 → c n = offset n (carry ε n))
    (n : Nat) (b : Bool) (h : request a c N n = some b) :
    carry ε n = b := by
  rw [request] at h
  split at h
  · contradiction
  next hN =>
    split at h
    next hc =>
      have eq := hval n hc.1 (by omega) hc.2
      rw [← Option.some.inj h, eq]
      cases carry ε n <;> simp [offset] <;> omega
    next =>
      split at h
      · contradiction
      next hlt =>
        have ih := request_eq a c N ε hadm hval (2 * n) b h
        rw [carry, if_neg (by omega), if_pos (by omega), show 2 * n / 2 = n by omega,
          no_sign a ε hadm n hlt] at ih
        simpa using ih
termination_by N + 1 - n
decreasing_by omega

/-- A request at a child forces some request at a parent with no free sign.
The parent could have a request of its own. -/
private theorem parent_request (a c : Nat → Nat) (N n : Nat) (b : Bool)
    (h : request a c N (2 * n) = some b) (hlt : ¬2 ≤ a n) :
    ∃ d, request a c N n = some d := by
  have hh := h
  rw [request] at hh
  split at hh
  · contradiction
  next =>
    rw [request, if_neg (by omega)]
    split
    · exact ⟨_, rfl⟩
    · exact ⟨_, h⟩

/-- On every requested length, predictions agree with any solution.
Ascend from the odd roots. -/
private theorem predicted_eq (a c : Nat → Nat) (N : Nat) (ε : Nat → Bool)
    (hadm : ∀ l, ε l = true → 2 ≤ a l)
    (hval : ∀ n, 2 ≤ n → n ≤ N → a n = 0 → c n = offset n (carry ε n))
    (n : Nat) (b : Bool) (h : request a c N n = some b) :
    predicted a c N n = carry ε n := by
  rw [predicted, carry]
  by_cases hz : n = 0
  · simp only [if_pos hz]
  rw [if_neg hz, if_neg hz]
  by_cases he : n % 2 = 0
  · rw [if_pos he, if_pos he]
    by_cases hm : 2 ≤ a (n / 2)
    · rw [if_pos hm, h]
      have hc := request_eq a c N ε hadm hval n b h
      rw [carry, if_neg hz, if_pos he] at hc
      exact hc.symm
    · rw [if_neg hm, no_sign a ε hadm (n / 2) hm]
      obtain ⟨d, hd⟩ := parent_request a c N (n / 2) b
        (by rwa [show 2 * (n / 2) = n by omega]) hm
      simpa using predicted_eq a c N ε hadm hval (n / 2) d hd
  · rw [if_neg he, if_neg he]
termination_by n
decreasing_by omega

theorem check_spec (a c : Nat → Nat) (N : Nat) :
    check a c N = true ↔
      ∀ n, 2 ≤ n → n ≤ N → a n = 0 → c n = offset n (carry (signs a c N) n) := by
  simp only [check, List.all_eq_true, List.mem_range, decide_eq_true_eq, carry_signs]
  constructor
  · intro h n hn hN
    exact h n (by omega) hn
  · intro h n hN hn
    exact h n hn (by omega)

/-- Correctness on an arbitrary finite prefix, even without an eventual
orbit-supply hypothesis. -/
theorem check_prefix_iff (a c : Nat → Nat) (N : Nat) :
    check a c N = true ↔
      ∃ ε : Nat → Bool, (∀ l, ε l = true → 2 ≤ a l) ∧
        ∀ n, 2 ≤ n → n ≤ N → a n = 0 → c n = offset n (carry ε n) := by
  rw [check_spec]
  constructor
  · exact fun h => ⟨signs a c N, signs_allowed a c N, h⟩
  · rintro ⟨ε, hadm, hval⟩ n hn hN hmiss
    have hr : request a c N n = some (decide (c n ≠ 0)) := by
      rw [request, if_neg (by omega), if_pos ⟨hn, hmiss⟩]
    rw [carry_signs, predicted_eq a c N ε hadm hval n _ hr]
    exact hval n hn hN hmiss

/-- Under the supplied cutoff, the finite test decides the full system. -/
theorem check_iff (a c : Nat → Nat) (N : Nat) (h : ∀ n, N < n → 0 < a n) :
    check a c N = true ↔ Feasible a c := by
  rw [check_prefix_iff]
  constructor
  · rintro ⟨ε, hadm, hval⟩
    refine ⟨ε, hadm, fun n hn hmiss => hval n hn ?_ hmiss⟩
    apply Nat.le_of_not_gt
    intro he
    have := h n (by omega)
    omega
  · rintro ⟨ε, hadm, hval⟩
    exact ⟨ε, hadm, fun n hn _ => hval n hn⟩

/-! ## Beyond a fixed cutoff

The witnesses from successive finite checks stabilize pointwise even
without mixing or an eventual supply of orbits. This gives a direct
compactness theorem for the bit equations. -/

private theorem request_persists (a c : Nat → Nat) (K N : Nat) (hKN : K ≤ N)
    (n : Nat) (b : Bool) (h : request a c K n = some b) :
    request a c N n = some b := by
  rw [request] at h
  split at h
  · contradiction
  next =>
    rw [request, if_neg (by omega)]
    by_cases hq : 2 ≤ n ∧ a n = 0
    · simpa only [if_pos hq] using h
    rw [if_neg hq] at h ⊢
    by_cases hf : 2 ≤ a n
    · rw [if_pos hf] at h
      contradiction
    rw [if_neg hf] at h ⊢
    exact request_persists a c K N hKN (2*n) b h
termination_by K + 1 - n
decreasing_by omega

private theorem request_limit (a c : Nat → Nat) (n : Nat) :
    ∃ v, ∃ K : Nat, ∀ N, K ≤ N → request a c N n = v := by
  by_cases hs : ∃ K b, request a c K n = some b
  · obtain ⟨K,b,hb⟩ := hs
    exact ⟨some b, K, fun N h => request_persists a c K N h n b hb⟩
  · refine ⟨none, 0, fun N _ => ?_⟩
    cases hv : request a c N n with
    | none => rfl
    | some b => exact (hs ⟨N,b,hv⟩).elim

private theorem predicted_limit (a c : Nat → Nat) (n : Nat) :
    ∃ v, ∃ K : Nat, ∀ N, K ≤ N → predicted a c N n = v := by
  by_cases hz : n = 0
  · exact ⟨false, 0, fun N _ => by rw [predicted, if_pos hz]⟩
  by_cases he : n % 2 = 0
  · by_cases hf : 2 ≤ a (n / 2)
    · obtain ⟨v,K,hv⟩ := request_limit a c n
      refine ⟨v.getD false, K, fun N h => ?_⟩
      rw [predicted, if_neg hz, if_pos he, if_pos hf, hv N h]
    · obtain ⟨v,K,hv⟩ := predicted_limit a c (n / 2)
      refine ⟨v, K, fun N h => ?_⟩
      rw [predicted, if_neg hz, if_pos he, if_neg hf, hv N h]
  · exact ⟨false, 0, fun N _ => by rw [predicted, if_neg hz, if_neg he]⟩
termination_by n
decreasing_by omega

/-- All finite witnesses, even those for rejected systems, converge pointwise. -/
theorem signs_stabilize (a c : Nat → Nat) :
    ∃ ε : Nat → Bool, ∀ n, ∃ K : Nat, ∀ N, K ≤ N → signs a c N n = ε n := by
  apply Classical.axiomOfChoice (β := fun _ : Nat => Bool)
    (r := fun n v => ∃ K : Nat, ∀ N, K ≤ N → signs a c N n = v)
  intro n
  obtain ⟨v,K,hv⟩ := predicted_limit a c n
  obtain ⟨w,L,hw⟩ := request_limit a c (2 * n)
  refine ⟨if 2 ≤ a n then v ^^ w.getD false else false, max K L, fun N h => ?_⟩
  rw [signs, hv N (by omega), hw N (by omega)]

private theorem carry_limit (a c : Nat → Nat) (ε : Nat → Bool)
    (hε : ∀ n, ∃ K : Nat, ∀ N, K ≤ N → signs a c N n = ε n) (n : Nat) :
    ∃ K : Nat, ∀ N, K ≤ N → carry (signs a c N) n = carry ε n := by
  by_cases hz : n = 0
  · exact ⟨0, fun N _ => by simp [hz, carry]⟩
  obtain ⟨K,hK⟩ := carry_limit a c ε hε (n / 2)
  obtain ⟨L,hL⟩ := hε (n / 2)
  refine ⟨max K L, fun N h => ?_⟩
  conv => lhs; rw [carry]
  conv => rhs; rw [carry]
  rw [hK N (by omega), hL N (by omega)]
termination_by n
decreasing_by omega

/-- A single sign assignment exists iff each finite prefix has one.
No eventual presence hypothesis or bound on the number of gaps is needed. -/
theorem feasible_iff_all_checks (a c : Nat → Nat) :
    Feasible a c ↔ ∀ N, check a c N = true := by
  constructor
  · rintro ⟨ε, hadm, hval⟩ N
    exact (check_prefix_iff a c N).mpr ⟨ε, hadm, fun n hn _ => hval n hn⟩
  · intro h
    obtain ⟨ε,hε⟩ := signs_stabilize a c
    refine ⟨ε, ?_, ?_⟩
    · intro l hl
      obtain ⟨K,hK⟩ := hε l
      exact signs_allowed a c K l ((hK K (Nat.le_refl _)).trans hl)
    · intro n hn hmiss
      obtain ⟨K,hK⟩ := carry_limit a c ε hε n
      rw [← hK (max n K) (by omega)]
      exact (check_spec a c _).mp (h _) n hn (by omega) hmiss

/-- Strict dyadic ancestors, ordered from n/2 toward the odd root. -/
def ancestors (n : Nat) : List Nat :=
  if n = 0 then []
  else if n % 2 = 0 then n / 2 :: ancestors (n / 2)
  else []
termination_by n
decreasing_by omega

theorem carry_eq_xor (ε : Nat → Bool) (n : Nat) :
    carry ε n = ((ancestors n).map ε).foldr (· ^^ ·) false := by
  rw [carry, ancestors]
  by_cases hz : n = 0
  · rw [if_pos hz, if_pos hz]; rfl
  rw [if_neg hz, if_neg hz]
  by_cases he : n % 2 = 0
  · rw [if_pos he, if_pos he, List.map_cons, List.foldr_cons, ← carry_eq_xor ε (n / 2)]
    cases carry ε (n / 2) <;> cases ε (n / 2) <;> rfl
  · rw [if_neg he, if_neg he]; rfl
termination_by n
decreasing_by omega

/-- For n positive these are exactly the lengths n/2^j with j positive
and 2^j dividing n, expressed without truncated division. -/
theorem mem_ancestors_iff (n m : Nat) (hn : 0 < n) :
    m ∈ ancestors n ↔ ∃ k : Nat, n = 2 ^ (k + 1) * m := by
  rw [ancestors, if_neg (by omega)]
  constructor
  · intro hm
    by_cases he : n % 2 = 0
    · rw [if_pos he, List.mem_cons] at hm
      rcases hm with heq | hm
      · exact ⟨0, by rw [Nat.pow_one]; omega⟩
      · obtain ⟨k,hk⟩ := (mem_ancestors_iff (n / 2) m (by omega)).mp hm
        exact ⟨k+1, by rw [Nat.pow_succ', Nat.mul_assoc, ← hk]; omega⟩
    · simp [he] at hm
  · rintro ⟨k,hk⟩
    rw [Nat.pow_succ', Nat.mul_assoc] at hk
    have he : n % 2 = 0 := by omega
    rw [if_pos he, List.mem_cons]
    cases k with
    | zero =>
      rw [Nat.pow_zero, Nat.one_mul] at hk
      exact Or.inl (by omega)
    | succ k =>
      apply Or.inr
      exact (mem_ancestors_iff (n / 2) m (by omega)).mpr ⟨k, by omega⟩
termination_by n
decreasing_by all_goals omega

private theorem ancestor_lt (n m : Nat) (hm : m ∈ ancestors n) : m < n := by
  rw [ancestors] at hm
  split at hm
  · contradiction
  next =>
    split at hm
    next =>
      rw [List.mem_cons] at hm
      rcases hm with h | h
      · omega
      · have := ancestor_lt (n / 2) m h
        omega
    · contradiction
termination_by n
decreasing_by omega

theorem ancestors_nodup (n : Nat) : (ancestors n).Nodup := by
  rw [ancestors]
  split
  · simp
  next =>
    split
    · rw [List.nodup_cons]
      exact ⟨fun h => (Nat.lt_irrefl _) (ancestor_lt _ _ h), ancestors_nodup (n / 2)⟩
    · simp
termination_by n
decreasing_by omega

end SFTDimension
