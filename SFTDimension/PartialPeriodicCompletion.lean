import SFTDimension.PhaseRelativeExistence

/-! Exact finite periodic prescription and the remaining
sign variables. This concerns equivariant periodic systems, not yet
extension to the ambient SFT. -/
namespace SFTDimension.Periodic

def PartialFeasible (a c : Nat → Nat) (M : Nat) (p : System a) : Prop :=
  (∀ n, 2 ≤ n → n ≤ M → sg p n = c n) ∧
  ∃ ε : Nat → Bool,
    (∀ n, ε n = true → 2 ≤ a n) ∧
    (∀ n, 0 < n → n ≤ M → ε n = sign (p n)) ∧
    ∀ n, 2 ≤ n → a n = 0 → c n = offset n (carry ε n)

def partialBuild (a c : Nat → Nat) (M : Nat) (p : System a)
    (ε : Nat → Bool) : System a :=
  fun n => if n ≤ M then p n else build a c ε n

theorem partialBuild_sign {a c : Nat → Nat} {M : Nat} {p : System a}
    {ε : Nat → Bool} (allow : ∀ n, ε n = true → 2 ≤ a n)
    (fixed : ∀ n, 0 < n → n ≤ M → ε n = sign (p n))
    {n : Nat} (np : 0 < n) : sign (partialBuild a c M p ε n) = ε n := by
  unfold partialBuild
  split
  next h => exact (fixed n np h).symm
  next => exact realize_sign np _ _ (allow n)

theorem partialCompletion_iff {a c : Nat → Nat} {M : Nat} {p : System a}
    (hp : ∀ n, Commutes (p n)) (hc : ∀ n, 2 ≤ n → c n < n) :
    PartialFeasible a c M p ↔
      ∃ q : System a, (∀ n, Commutes (q n)) ∧
        (∀ n, 0 < n → n ≤ M → q n = p n) ∧
        ∀ n, 2 ≤ n → sg q n = c n := by
  constructor
  · rintro ⟨low,ε,allow,fixed,missing⟩
    let q := partialBuild a c M p ε
    have qs : ∀ n, 0 < n → sign (q n) = ε n :=
      fun n hn => partialBuild_sign allow fixed hn
    have bs : ∀ n, 0 < n → sign (build a c ε n) = ε n :=
      fun n hn => realize_sign hn _ _ (allow n)
    refine ⟨q,?_,?_,?_⟩
    · intro n
      by_cases h : n ≤ M
      · simpa [q,partialBuild,h] using hp n
      · simpa [q,partialBuild,h,build] using realize_commutes (a n) n (ε n) (correction c ε n)
    · intro n _ h
      simp [q,partialBuild,h]
    · intro n hn
      by_cases h : n ≤ M
      · have row : q n = p n := by simp [q,partialBuild,h]
        have sc : carry (fun i => sign (q i)) n = carry (fun i => sign (p i)) n := by
          apply Relative.carry_below
          intro i ip il
          rw [qs i ip,fixed i ip (by omega)]
        unfold sg
        rw [row,sc]
        exact low n hn h
      · have row : q n = build a c ε n := by simp [q,partialBuild,h]
        have sc : carry (fun i => sign (q i)) n = carry (fun i => sign (build a c ε i)) n :=
          carry_congr_positive _ _ (fun i ip => (qs i ip).trans (bs i ip).symm) n
        unfold sg
        rw [row,sc]
        exact build_sg a c ε allow hn (hc n hn) (missing n hn)
  · rintro ⟨q,_,fixed,cost⟩
    refine ⟨?_,fun n => sign (q n),fun n => sign_allowed (q n),?_,?_⟩
    · intro n hn h
      have sc : carry (fun i => sign (q i)) n = carry (fun i => sign (p i)) n := by
        apply Relative.carry_below
        intro i ip il
        rw [fixed i ip (by omega)]
      have eq := cost n hn
      unfold sg at eq ⊢
      rw [fixed n (by omega) h,sc] at eq
      exact eq
    · intro n np h
      exact congrArg sign (fixed n np h)
    · intro n hn hm
      rw [←cost n hn,sg_missing q (by omega) hm]

#print axioms partialCompletion_iff
end SFTDimension.Periodic
