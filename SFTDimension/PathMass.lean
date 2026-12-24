import SFTDimension.PhysicalTrajectory
import SFTDimension.AutomaticBound

/-!
A bound on the signed monomials suffices for the whole operator path.
The denominator t is arbitrary and positive. Giving a monomial of degree
r a charge p means t (b/a)^r ≤ p. Each appearance, of either sign,
is charged. No estimates on intermediate tables are required.
-/
namespace SFTDimension.PathMass
open Rectangle
variable {d a b t C n m p h : Nat} {A B D : Counts d} {L P N : List (Edge d)}

def Envelope (a b C : Nat) (A : Counts d) : Prop :=
  ∀ j, b^(j.extra+1) * (A j).natAbs ≤ C*a^(j.extra+1)

def Dist (a b t C n : Nat) (A B : Counts d) : Prop :=
  ∀ j, t*(b^(j.extra+1) * (A j - B j).natAbs) ≤ n*(C*a^(j.extra+1))

theorem Dist.zero (A : Counts d) : Dist a b t C 0 A A := by
  intro j; simp

theorem Dist.trans (x : Dist a b t C n A B) (y : Dist a b t C m B D) :
    Dist a b t C (n+m) A D := by
  intro j
  have v := Int.natAbs_add_le (A j - B j) (B j - D j)
  rw [show A j - B j + (B j - D j) = A j - D j by omega] at v
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ v))
  rw [Nat.mul_add,Nat.mul_add,Nat.add_mul]
  exact Nat.add_le_add (x j) (y j)

theorem Dist.half (x : Dist a b t (2*C) n A B) (ht : 0 < t) (hn : 2*n ≤ t)
    (j : Edge d) : b^(j.extra+1) * (A j - B j).natAbs ≤ C*a^(j.extra+1) := by
  apply Nat.le_of_mul_le_mul_left _ ht
  apply Nat.le_trans (x j)
  exact Nat.le_trans (Nat.le_of_eq (show n*(2*C*a^(j.extra+1)) =
    2*n*(C*a^(j.extra+1)) by ac_rfl)) (Nat.mul_le_mul_right _ hn)

theorem Dist.envelope (x : Dist a b t (2*C) n A B) (ht : 0 < t)
    (hn : 2*n ≤ t) (e : Envelope a b C A) : Envelope a b (2*C) B := by
  intro j
  have v := Int.natAbs_sub_le (A j) (A j - B j)
  rw [show A j - (A j - B j) = B j by omega] at v
  apply Nat.le_trans (Nat.mul_le_mul_left _ v)
  rw [Nat.mul_add,Nat.mul_assoc,Nat.two_mul]
  exact Nat.add_le_add (e j) (x.half ht hn j)

def Price (a b t p : Nat) (i : Edge d) := t*b^(i.extra+1) ≤ p*a^(i.extra+1)

theorem item (u : Envelope a b C A) (c : 0 < C) {i : Edge d}
    (w : Price a b t p i) (j : Edge d) :
    t*(b^(j.extra+1)*(change A i j).natAbs) ≤ p*(C*a^(j.extra+1)) := by
  unfold Price at w
  by_cases eq : i = j
  · subst j
    simp only [change,produce,Nat.lt_irrefl,and_false,if_false,if_true,
      Int.zero_sub,Int.natAbs_neg,Int.natAbs_one,Nat.mul_one]
    exact Nat.le_trans w (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ c))
  rw [change,if_neg eq,Int.sub_zero,produce]
  split
  next ok =>
    let k : Edge d := ⟨i.dst,j.dst,j.extra-i.extra-1⟩
    have z : j.extra+1 = i.extra+1+(k.extra+1) := by
      dsimp [k]; omega
    rw [z,Nat.pow_add b,Nat.pow_add a]
    change t*(b^(i.extra+1)*b^(k.extra+1)*(A k).natAbs) ≤ _
    calc
      _ = t*b^(i.extra+1)*(b^(k.extra+1)*(A k).natAbs) := by ac_rfl
      _ ≤ p*a^(i.extra+1)*(C*a^(k.extra+1)) := Nat.mul_le_mul w (u k)
      _ = _ := by ac_rfl
  · simp

inductive Charge (a b t : Nat) : List (Edge d) → Nat → Prop where
  | nil : Charge a b t [] 0
  | cons {p n : Nat} {i : Edge d} {l : List (Edge d)}
      (f : Price a b t p i) (q : Charge a b t l n) : Charge a b t (i::l) (p+n)

theorem Charge.uniform (w : ∀ i ∈ L, Price a b t 1 i) : Charge a b t L L.length := by
  induction L with
  | nil => exact .nil
  | cons i l ih =>
    rw [List.length_cons,Nat.add_comm]
    exact .cons (w i (by simp)) (ih (fun j hj => w j (List.mem_cons_of_mem _ hj)))

theorem Charge.sum_le (z : Charge a b t L n) (u : Envelope a b C A)
    (c : 0 < C) (j : Edge d) :
    t*(b^(j.extra+1)*(sum A L j).natAbs) ≤ n*(C*a^(j.extra+1)) := by
  induction z with
  | nil => simp [sum]
  | cons f _ ih =>
    rw [sum]
    apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Int.natAbs_add_le ..)))
    rw [Nat.mul_add,Nat.mul_add,Nat.add_mul]
    exact Nat.add_le_add (item u c f j) ih

def Cost (a b t n : Nat) (A B : Counts d) : Prop :=
  ∀ {K}, 0 < K → Envelope a b K A → Dist a b t K n A B

theorem row (eq : ∀ j, B j = A j + sum A P j - sum A N j)
    (v : Charge a b t P n) (w : Charge a b t N m) : Cost a b t (n+m) A B := by
  intro K c u j
  have z : A j - B j = -(sum A P j) + sum A N j := by rw [eq]; omega
  rw [z]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Int.natAbs_add_le ..)))
  rw [Int.natAbs_neg,Nat.mul_add,Nat.mul_add,Nat.add_mul]
  exact Nat.add_le_add (v.sum_le u c j) (w.sum_le u c j)

theorem Cost.transpose (w : Cost a b t n (Rectangle.transpose A) (Rectangle.transpose B)) :
    Cost a b t n A B := by
  intro K c u j
  exact w c (fun i => u i.rev) j.rev

/-- The budget is additive across arbitrarily many steps. -/
inductive Spent (a b t : Nat) :
    Counts d → Counts d → List (Counts d) → Nat → Prop where
  | nil {A : Counts d} : Spent a b t A A [] 0
  | cons {A B D : Counts d} {n m : Nat} {l : List (Counts d)}
      (f : Cost a b t n A B) (q : Spent a b t B D l m) :
      Spent a b t A D (A::l) (n+m)

variable {l : List (Counts d)}

theorem Spent.control (z : Spent a b t B D l n) (ht : 0 < t) (c : 0 < C)
    (u : Envelope a b C A) (x : Dist a b t (2*C) m A B) (hn : 2*(m+n) ≤ t) :
    Dist a b t (2*C) (m+n) A D ∧
    ∀ X ∈ l, ∀ j, b^(j.extra+1)*(A j-X j).natAbs ≤ C*a^(j.extra+1) := by
  induction z generalizing m with
  | nil => exact ⟨x,by simp⟩
  | @cons B Y D p q l f _ ih =>
    obtain ⟨r,k⟩ := ih (x.trans (f (by omega) (x.envelope ht (by omega) u))) (by omega)
    rw [Nat.add_assoc] at r
    refine ⟨r,?_⟩
    intro X v
    rcases List.mem_cons.mp v with rfl|g
    · exact x.half ht (by omega)
    · exact k _ g

theorem Spent.from_start (z : Spent a b t A B l n) (ht : 0 < t) (c : 0 < C)
    (u : Envelope a b C A) (hn : 2*n ≤ t) :
    ∀ X ∈ l, ∀ j, b^(j.extra+1)*(A j-X j).natAbs ≤ C*a^(j.extra+1) :=
  (z.control ht c u (.zero A) (by omega)).2

open Stream.Physical AutomaticBound

/-- All analytic estimates are at the starting table and the operators.
The duration bound is imposed only at affected positions. -/
theorem join {e : Nat} {H : Positive.Layout (e+2)} {R T : Counts (e+2)}
    {xs : List (Counts (e+2))}
    (r : H.Reserves R) (s : H.Reserves T)
    (eq : ∀ i : Edge (e+2), i.src = H.s ∨ i.src = H.r → R i = T i)
    (gap : a*H.F.v < H.F.u*b) (hb : 0 < b) (ht : 0 < t) (c : 0 < C)
    (u : Envelope a b C (H.table R))
    (p : Trajectory h H.s (H.table R) (H.table T) xs)
    (z : Spent a b t (H.table R) (H.table T) xs n)
    (hn : 2*n ≤ t) (hh : 0 < h) (late : burn C (a*H.F.v) (H.F.u*b) ≤ h)
    (reserve : ∀ X ∈ xs, ∀ i, X i < H.table R i → H.bound 1 i < h) :
    Positive.Join (H.old R) (H.old T) := by
  apply p.join hh r s eq
  intro X hx
  left
  intro i hi lo
  have v := reserve X hx i lo
  have m := rate hb gap (Nat.le_trans late hi) (z.from_start ht c u hn X hx i)
  have f := Int.ofNat_le.mpr m
  rw [Int.natCast_mul,Int.natAbs_of_nonneg (by omega)] at f
  exact ⟨1,by omega,by simpa only [Nat.one_mul] using f⟩

end SFTDimension.PathMass

