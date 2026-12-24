import SFTDimension.PeriodBound

/-!
Geometric absence of gaps for primitive two-vertex shifts and
nonsingleton one-vertex shifts. The positive comparison is kept as an
explicit hypothesis for lifting a prescribed isomorphism.
-/
namespace SFTDimension.TwoVertex
open Bipartite PeriodBound

private theorem crossing {A : Mat 2 2} (h : Primitive A)
    (i j : Fin 2) (ne : i ≠ j) : ∃ e : Arrow A, e.src = i ∧ e.dst = j := by
  obtain ⟨k,hk⟩ := mixing h
  obtain ⟨p⟩ := hk k (by omega) i j
  apply Classical.byContradiction
  intro no
  have stay (t : Nat) (ht : t ≤ k) : (p.edge t).src = i := by
    induction t with
    | zero => exact p.start
    | succ t ih =>
      rw [← p.next t ht]
      have hne : (p.edge t).dst ≠ j := fun eq => no ⟨_,ih (by omega),eq⟩
      omega
  exact ne ((stay k (by omega)).symm.trans p.stop)

theorem two_cycle {A : Mat 2 2} (h : Primitive A) : ∃ x : Point A, Least x 2 := by
  obtain ⟨e,he,he'⟩ := crossing h 0 1 (by decide)
  obtain ⟨f,hf,hf'⟩ := crossing h 1 0 (by decide)
  let p : Walk A 0 0 2 := {
    edge := fun i => if i = 1 then f else e
    start := he
    stop := he
    next := by
      intro i hi
      have : i = 0 ∨ i = 1 := by omega
      rcases this with rfl|rfl
      · exact he'.trans hf.symm
      · exact hf'.trans he.symm }
  refine ⟨p.repeatPoint (by decide),by decide,p.shift_repeat _,?_⟩
  intro k hk hk' shift
  have eq : f = e := p.translated (by decide) shift 0 1 (by decide) (by decide) (by omega)
  rw [eq,he] at hf
  contradiction

theorem two {A : Mat 2 2} (h : Primitive A) (n : Nat) (hn : 2 ≤ n) :
    ∃ x : Point A, Least x n := by
  by_cases eq : n = 2
  · subst n; exact two_cycle h
  · exact beyond h (by decide) (by omega)

theorem one {A : Mat 1 1} (h : Primitive A) (mult2 : 1 < mult A 0 0)
    (n : Nat) (hn : 0 < n) : ∃ x : Point A, Least x n := by
  let e : Arrow A := ⟨0,0,⟨0,by omega⟩⟩
  let f : Arrow A := ⟨0,0,⟨1,mult2⟩⟩
  let C : Walk A 0 0 1 := ⟨fun _ => e,rfl,rfl,fun _ _ => rfl⟩
  by_cases eq : n = 1
  · subst n
    exact ⟨C.repeatPoint (by decide),by decide,C.shift_repeat _,fun _ _ _ => by omega⟩
  have hc : Shortest C := ⟨by decide,fun _ hk _ => hk⟩
  exact beyond_cycle h hc (e:=f) rfl
    (fun eq => absurd (congrArg (fun a => a.copy.val) eq) (by decide : (1:Nat) ≠ 0))
    (by omega)

variable {d r : Nat} {A : Mat d d} {B : Mat r r} {a : Nat → Nat}
    {χ : Iso A B → Nat → Nat}

def FullSupply (A : Mat d d) : Prop := ∀ n, 2 ≤ n → ∃ x : Point A, Least x n

theorem supply (full : FullSupply A) (rep : Covers A a) : ∀ i, 2 ≤ i → 0 < a i := by
  intro i hi
  obtain ⟨x,hx⟩ := full i hi
  exact rep.pos x hx

theorem feasible (full : FullSupply A) (rep : Covers A a) (c : Nat → Nat) :
    Feasible a c :=
  ⟨fun _ => false, by simp, fun i hi e => ((Nat.ne_of_gt (supply full rep i hi)) e).elim⟩

/-- Here the positive comparison alone is enough. There is no necessity,
enumeration, or independent eventual-positivity hypothesis. -/
theorem prescribed (full : FullSupply A) (rep : Covers A a)
    (pos : Decision.Positive a χ) (U : Iso A B) : Relative.IntegralLift U :=
  Decision.lift_of_feasible pos (feasible full rep _)

theorem range {χ : Iso A A → Nat → Nat} (full : FullSupply A) (rep : Covers A a)
    (pos : Decision.Positive a χ) (U : Iso A A) : InImage U :=
  (prescribed full rep pos U).path

theorem criterion (full : FullSupply A) (rep : Covers A a)
    (pos : Decision.Positive a χ) : Strong A B ↔ Nonempty (Iso A B) :=
  Decision.no_gaps (supply full rep) pos

end SFTDimension.TwoVertex

namespace SFTDimension.Baker
open TwoVertex PeriodBound

/-- Two-by-two nonnegative matrices, acting on row vectors. -/
def square (a b c d : Nat) : Mat 2 2 where
  act x i := if i = 0 then x 0 * a + x 1 * c else x 0 * b + x 1 * d
  add x y i := by split <;> grind
  pos x hx i := by
    dsimp only
    split <;> exact Int.add_nonneg (Int.mul_nonneg (hx _) (Int.natCast_nonneg _))
      (Int.mul_nonneg (hx _) (Int.natCast_nonneg _))

def A (k : Nat) := square 1 (k+1) k 1
def B (k : Nat) := square 1 (k*(k+1)) 1 1
def T (k : Nat) := square 1 (k+1) 1 k

private theorem cases2 (i : Fin 2) : i = 0 ∨ i = 1 := by omega

private theorem prim (p q : Nat) (hp : 0 < p) (hq : 0 < q) :
    Primitive (square 1 p q 1) := by
  refine ⟨by decide, 1, by decide, fun i j => ?_⟩
  rcases cases2 i with rfl|rfl <;> rcases cases2 j with rfl|rfl <;>
    simp [Mat.pow_succ,square,unitVec] <;> omega

theorem primitive_A (k : Nat) (hk : 2 ≤ k) : Primitive (A k) :=
  prim _ _ (by omega) (by omega)

theorem primitive_B (k : Nat) (hk : 2 ≤ k) : Primitive (B k) :=
  prim _ _ (Nat.mul_pos (by omega) (by omega)) (by decide)

theorem forward (k : Nat) (x : Vec 2) : T k (A k x) = B k (T k x) := by
  funext i
  rcases cases2 i with rfl|rfl <;> simp [T,A,B,square] <;> grind

/-- For either matrix write the diagonal of the power as x + k v.
The two off-diagonal entries are the original ones times v. -/
private def Shape (k n x v : Nat) : Prop :=
  ∀ p q : Nat, p*q = k*(k+1) →
    (square 1 p q 1).pow n = square (x+k*v) (p*v) (q*v) (x+k*v)

private theorem initial (k : Nat) (hk : 2 ≤ k) :
    ∃ x, x ≤ k*k+1 ∧ Shape k 2 x 2 := by
  have large := Nat.mul_le_mul_right k (by omega : 1 ≤ k)
  obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le (by omega : k ≤ k*k+1)
  refine ⟨x, by omega, ?_⟩
  intro p q eq
  have h : p*q+1=x+k*2 := by grind
  have he := congrArg Int.ofNat h
  simp at he
  apply Mat.ext
  funext y i
  rcases cases2 i with rfl|rfl <;> simp [Mat.pow_succ,square] <;> grind

/-- Squaring changes the slope bound x/v by at least a factor of two
until it is at most one. These identities use only natural numbers. -/
private theorem double {k n x v : Nat} (h : Shape k n x v) :
    Shape k (n+n) (x*x+k*v*v) (2*v*(x+k*v)) := by
  intro p q eq
  have he := congrArg Int.ofNat eq
  simp at he
  apply Mat.ext
  funext y i
  rw [Mat.pow_add,h p q eq]
  rcases cases2 i with rfl|rfl <;> simp [square] <;> grind

private theorem halve {k x v b : Nat} (hb : 0 < b) (h : x ≤ (2*b)*v) :
    x*x+k*v*v ≤ b*(2*v*(x+k*v)) := by
  have t := Nat.mul_le_mul_right x h
  have s := Nat.mul_le_mul_right (k*v*v) (by omega : 1 ≤ 2*b)
  calc
    _ ≤ (2*b)*v*x + 2*b*(k*v*v) := Nat.add_le_add t (by simpa using s)
    _ = _ := by grind

private theorem iterate {k n x v : Nat} (h : Shape k n x v) (r : Nat)
    (bound : x ≤ 2^r*v) : ∃ X V, X ≤ V ∧ Shape k (n*2^r) X V := by
  induction r generalizing n x v with
  | zero => exact ⟨x,v,by simpa using bound,by simpa using h⟩
  | succ r ih =>
    rw [Nat.pow_succ, Nat.mul_comm (2^r) 2] at bound
    rw [Nat.pow_succ, show n*(2^r*2) = (n+n)*2^r by grind]
    exact ih (double h) (halve (Nat.pow_pos (by decide)) bound)

def lag (k : Nat) := 2 * 2^((k*k).log2 + 1)

theorem lag_bound (k : Nat) (hk : 2 ≤ k) : lag k ≤ 4*(k*k) := by
  have h := Nat.log2_self_le (Nat.ne_of_gt (Nat.mul_pos (by omega : 0 < k) (by omega : 0 < k)))
  rw [lag,Nat.pow_succ]
  omega

private theorem ready (k : Nat) (hk : 2 ≤ k) :
    ∃ x v, x ≤ v ∧ Shape k (lag k) x v := by
  obtain ⟨x,hx,h⟩ := initial k hk
  apply iterate h
  have := Nat.lt_log2_self (n:=k*k)
  omega

/-- S is the time-padded inverse of the prescribed forward factor T. -/
theorem shift_equivalence (k : Nat) (hk : 2 ≤ k) :
    ∃ S, SE (A k) (B k) (T k) S (lag k) := by
  obtain ⟨x,v,hx,h⟩ := ready k hk
  obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le hx
  let S := square (k*y) ((k+1)*x) x y
  refine ⟨S, forward k, ?_, ?_, ?_⟩
  · intro z
    funext i
    rcases cases2 i with rfl|rfl <;> simp [S,A,B,square] <;> grind
  · intro z
    rw [A,h (k+1) k (Nat.mul_comm _ _)]
    funext i
    rcases cases2 i with rfl|rfl <;> simp [S,T,square] <;> grind
  · intro z
    rw [B,h (k*(k+1)) 1 (Nat.mul_one _)]
    funext i
    rcases cases2 i with rfl|rfl <;> simp [S,T,square] <;> grind

theorem ordered (k : Nat) (hk : 2 ≤ k) :
    ∃ U : Iso (A k) (B k), Represents U.act (T k) 0 := by
  obtain ⟨S,h⟩ := shift_equivalence k hk
  have q : SE (A k) (B k) (T k) S (0+lag k) := by simpa using h
  exact ⟨SE.iso (k:=0) (l:=lag k) q, map_rep _ q.forward 0⟩

theorem periods (k : Nat) (hk : 2 ≤ k) : FullSupply (A k) :=
  two (primitive_A k hk)

/-- This last step still requires the positive comparison. The shift
equivalence above alone does not produce an SSE or a conjugacy. -/
theorem conditional_lift (k : Nat) (hk : 2 ≤ k) {a : Nat → Nat}
    {χ : Iso (A k) (B k) → Nat → Nat} (rep : Covers (A k) a)
    (pos : Decision.Positive a χ) :
    ∃ U : Iso (A k) (B k), Represents U.act (T k) 0 ∧ Relative.IntegralLift U := by
  obtain ⟨U,hu⟩ := ordered k hk
  exact ⟨U, hu, prescribed (periods k hk) rep pos U⟩

end SFTDimension.Baker
