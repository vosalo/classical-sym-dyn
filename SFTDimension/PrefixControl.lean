import SFTDimension.MassConjugacy

/-!
# Peak control modulo stabilizers

A multiplier is a pair of finite signed polynomial increments, acting on
the left and on the transposed right. Composition is computed on their
signed monomial lists before acting on the presentation. At a checkpoint
one may take out an arbitrary pair carrying the original presentation to
the reference presentation. Only the residual multiplier costs anything.
The budget between two checkpoints is local to that interval.
-/
namespace SFTDimension.PrefixControl
open Rectangle Rectangle.Positive PathMass Supply
variable {d a b t n m h C : Nat} {A B D : Counts d}

structure Inc (d : Nat) where
  p : List (Edge d)
  n : List (Edge d)

namespace Inc
def row (x : Inc d) (A : Counts d) : Counts d :=
  fun i => A i + sum A x.p i - sum A x.n i

def col (x : Inc d) (A : Counts d) : Counts d := transpose (x.row (transpose A))

def zero (d : Nat) : Inc d := ⟨[],[]⟩
@[simp] theorem zero_row (A : Counts d) : (zero d).row A = A := by
  funext i; simp [zero,row,sum]

/-- Matrix product, retaining both signs until after multiplication. -/
def mul (x y : Inc d) : Inc d :=
  ⟨y.p ++ x.p ++ times x.p y.p ++ times x.n y.n,
   y.n ++ x.n ++ times x.p y.n ++ times x.n y.p⟩

private theorem perturb (A B D : Counts d) (l : List (Edge d)) (j : Edge d) :
    sum (fun i => A i + B i - D i) l j = sum A l j + mult B l j - mult D l j := by
  induction l with
  | nil => simp [sum,mult]
  | cons i l ih =>
    have e : change (fun k => A k + B k - D k) i j =
        change A i j + produce B i j - produce D i j := by
      unfold change produce
      split <;> simp <;> omega
    rw [sum,e,ih,sum,mult,mult]; omega

private theorem linear (A : Counts d) (P L : List (Edge d)) (j : Edge d) :
    mult (sum A L) P j = sum A (times P L) j := by
  induction P with
  | nil => rfl
  | cons i p ih =>
    rw [mult, one_sum, ih, show times (i::p) L = timesOne i L ++ times p L from rfl, sum_append]

theorem mul_row (x y : Inc d) (A : Counts d) : (x.mul y).row A = x.row (y.row A) := by
  funext i
  unfold mul row
  simp only [sum_append,perturb,linear]
  omega

private theorem across (A : Counts d) (x : Inc d) (L : List (Edge d)) (j : Edge d) :
    sum (transpose (x.row A)) L j =
      sum (transpose A) L j + mult (transpose (sum (transpose A) L)) x.p j.rev -
        mult (transpose (sum (transpose A) L)) x.n j.rev := by
  have aux (P : List (Edge d)) :
      mult (transpose (sum A P)) L j = mult (transpose (sum (transpose A) L)) P j.rev := by
    have q := perturb (transpose A) (transpose (sum A P)) (fun _ => 0) L j
    rw [mult_zero,Int.sub_zero] at q
    simp only [Int.sub_zero] at q
    have r := trans_sum A L P j
    exact Int.add_left_cancel (q.symm.trans r)
  change sum (fun i => transpose A i + transpose (sum A x.p) i - transpose (sum A x.n) i)
    L j = _
  rw [perturb,aux,aux]

/-- Left and column multiplications commute with *both* signs and
arbitrary overlap, on arbitrary signed tables. -/
theorem interchange (x y : Inc d) (A : Counts d) : x.row (y.col A) = y.col (x.row A) := by
  funext i
  have f (L : List (Edge d)) : sum (y.col A) L i =
      sum A L i + mult (transpose (sum (transpose A) y.p)) L i -
        mult (transpose (sum (transpose A) y.n)) L i :=
    perturb _ _ _ _ _
  change y.col A i + sum (y.col A) x.p i - sum (y.col A) x.n i =
    x.row A i + sum (transpose (x.row A)) y.p i.rev - sum (transpose (x.row A)) y.n i.rev
  rw [f,f,across,across]
  change A i + sum (transpose A) y.p i.rev - sum (transpose A) y.n i.rev + _ - _ =
    A i + sum A x.p i - sum A x.n i + _ - _
  simp only [show i.rev.rev = i by rfl]
  omega

def Priced (a b t n : Nat) (x : Inc d) :=
  ∃ k l, Charge a b t x.p k ∧ Charge a b t x.n l ∧ k+l = n

theorem cost {x : Inc d} (p : Priced a b t n x) (A : Counts d) :
    Cost a b t n A (x.row A) := by
  obtain ⟨k,l,v,w,rfl⟩ := p
  exact PathMass.row (fun _ => rfl) v w

end Inc

/-- Equality as signed coefficient lists. It is allowed to cancel
arbitrarily many terms before pricing the small residual. -/
def Inc.Same (x y : Inc d) := (x.p ++ y.n).Perm (y.p ++ x.n)

theorem Inc.Same.eq {x y : Inc d} (e : x.Same y) (A : Counts d) :
    x.row A = y.row A := by
  funext i
  have v := perm_sum A e i
  rw [sum_append,sum_append] at v
  unfold row
  omega

structure Frame (d : Nat) where
  l : Inc d
  r : Inc d

namespace Frame
def one (d : Nat) : Frame d := ⟨.zero d,.zero d⟩
def mul (x y : Frame d) : Frame d := ⟨x.l.mul y.l,x.r.mul y.r⟩
def act (x : Frame d) (A : Counts d) := x.l.row (x.r.col A)
@[simp] theorem one_act (A : Counts d) : (one d).act A = A := by
  simp only [one,act,Inc.col,Inc.zero_row]
  rfl

theorem mul_act (x y : Frame d) (A : Counts d) :
    (x.mul y).act A = x.act (y.act A) := by
  change (x.l.mul y.l).row (transpose ((x.r.mul y.r).row (transpose A))) = _
  rw [Inc.mul_row,Inc.mul_row]
  change x.l.row (y.l.row (x.r.col (y.r.col A))) = _
  rw [Inc.interchange]
  rfl

def Same (x y : Frame d) := x.l.Same y.l ∧ x.r.Same y.r
theorem Same.eq {x y : Frame d} (g : x.Same y) (A : Counts d) : x.act A = y.act A := by
  rw [act,act,g.1.eq,Inc.col,Inc.col,g.2.eq]

def Priced (a b t n : Nat) (x : Frame d) :=
  ∃ k l, Inc.Priced a b t k x.l ∧ Inc.Priced a b t l x.r ∧ k+l = n

/-- Two-sided errors are paid in the order right, then left. They need
not themselves be elementary matrices or supported on rectangles. -/
theorem Priced.spent {x : Frame d} (z : x.Priced a b t n) (A : Counts d) :
    Spent a b t A (x.act A) [A,x.r.col A] n := by
  obtain ⟨k,l,u,v,rfl⟩ := z
  rw [Nat.add_comm]
  exact .cons (Cost.transpose (Inc.cost v (transpose A))) (.cons (Inc.cost u _) .nil)

/-- A checkpoint is measured against a reference pair S that carries A to D.
In particular S may be a stabilizer of A with arbitrarily large entries. -/
def Tracks (a b t n : Nat) (A D : Counts d) (x : Frame d) :=
  ∃ S E : Frame d, S.act A = D ∧ x.Same (E.mul S) ∧ E.Priced a b t n

theorem Tracks.close {x : Frame d} (z : x.Tracks a b t n A D)
    (ht : 0 < t) (hc : 0 < C) (u : Envelope a b C D) (lt : 2*n ≤ t) :
    Dist a b t (2*C) n D (x.act A) := by
  obtain ⟨S,E,r,g,q⟩ := z
  rw [g.eq,mul_act,r]
  have k := ((q.spent D).control (m:=0) ht hc u (.zero D) (by omega)).1
  rwa [Nat.zero_add] at k

end Frame

variable {x : Frame d} {w : List (Frame d)} {ws : List (List (Frame d))}

/-- Chronological list of physical changes, carrying forward the full
cumulative multiplier pair rather than the current presentation. -/
def run (x : Frame d) : List (Frame d) → Frame d
  | [] => x
  | f :: l => run (f.mul x) l

def visits (A : Counts d) (x : Frame d) : List (Frame d) → List (Counts d)
  | [] => []
  | f :: l => x.act A :: visits A (f.mul x) l

theorem visits_append (A : Counts d) (w v : List (Frame d)) (x : Frame d) :
    visits A x (w++v) = visits A x w ++ visits A (run x w) v := by
  induction w generalizing x with
  | nil => rfl
  | cons f w ih => simp only [List.cons_append,visits,run,ih]

/-- Every physical step is one-sided. The local interval may use both
sides, in arbitrary order. -/
inductive Local (a b t : Nat) : List (Frame d) → Nat → Prop where
  | nil : Local a b t ([] : List (Frame d)) 0
  | left {f : Inc d} {l : List (Frame d)} {p q : Nat}
      (w : f.Priced a b t p) (u : Local a b t l q) :
      Local a b t (⟨f,.zero d⟩ :: l) (p+q)
  | right {f : Inc d} {l : List (Frame d)} {p q : Nat}
      (w : f.Priced a b t p) (u : Local a b t l q) :
      Local a b t (⟨.zero d,f⟩ :: l) (p+q)

theorem Local.spent (z : Local a b t w n) (A : Counts d) (x : Frame d) :
    Spent a b t (x.act A) ((run x w).act A) (visits A x w) n := by
  induction z generalizing x with
  | nil => exact .nil
  | @left f l p q price _ ih =>
    refine .cons ?_ (ih ((Frame.mk f (.zero d)).mul x))
    rw [Frame.mul_act]
    simp only [Frame.act,Inc.col,Inc.zero_row]
    exact Inc.cost price _
  | @right f l p q price _ ih =>
    refine .cons ?_ (ih ((Frame.mk (.zero d) f).mul x))
    rw [Frame.mul_act]
    simp only [Frame.act,Inc.zero_row]
    exact Cost.transpose (Inc.cost price (transpose (x.act A)))

/-- The normalization may change independently at each block. There is
no budget on the total path and none on the normalizing pairs. -/
inductive Peak (a b : Nat) (A D : Counts d) :
    Frame d → List (List (Frame d)) → Prop where
  | nil {x : Frame d} : Peak a b A D x []
  | checkpoint {x : Frame d} {w : List (Frame d)} {ws : List (List (Frame d))}
      {n m t : Nat} (ht : 0 < t)
      (z : x.Tracks a b t m A D) (cost : Local a b t w n) (small : 2*(m+n) ≤ t)
      (tail : Peak a b A D (run x w) ws) :
      Peak a b A D x (w::ws)

theorem Peak.control (p : Peak a b A D x ws) (c : 0 < C) (u : Envelope a b C D) :
    ∀ X ∈ visits A x ws.flatten, ∀ j,
      b^(j.extra+1)*(D j-X j).natAbs ≤ C*a^(j.extra+1) := by
  induction p with
  | nil => simp [visits]
  | checkpoint ht z cost small _ ih =>
    rw [List.flatten_cons,visits_append]
    intro X v
    rcases List.mem_append.mp v with r|r
    · exact ((cost.spent A _).control ht c u (z.close ht c u (by omega)) small).2 X r
    · exact ih X r

open Stream.Physical AutomaticBound

variable {e : Nat} {s : Fin (e+2)} {R T U V : Counts (e+2)}
  {xs : List (Counts (e+2))} {H : Positive.Layout (e+2)}

theorem compileFrom (p : Trajectory h s U V xs) (hh : 0 < h)
    (R : Counts (e+2)) (x : Frame (e+2)) (f : x.act R = U) :
    ∃ w, visits R x w = xs ∧ (run x w).act R = V ∧
      ∀ g ∈ w, g.l = Inc.zero _ ∨ g.r = Inc.zero _ := by
  induction p generalizing x with
  | nil => exact ⟨[],rfl,f,by simp⟩
  | @cons A B C ys a _ ih =>
    have step : ∃ g : Frame (e+2), g.act A = B ∧ (g.l = Inc.zero _ ∨ g.r = Inc.zero _) := by
      cases a.convert hh with
      | left P N _ _ alg =>
        refine ⟨⟨⟨P,N⟩,.zero _⟩,?_,.inr rfl⟩
        simp only [Frame.act,Inc.col,Inc.zero_row]
        exact funext fun i => (alg i).symm
      | right P N _ _ alg =>
        refine ⟨⟨.zero _,⟨P,N⟩⟩,?_,.inl rfl⟩
        simp only [Frame.act,Inc.zero_row]
        exact funext fun i => (alg i.rev).symm
    obtain ⟨g,v,o⟩ := step
    obtain ⟨w,z,eq,one⟩ := ih (g.mul x) (by rw [Frame.mul_act,f,v])
    exact ⟨g::w,by rw [visits,z,f],eq,by simpa using And.intro o one⟩

/-- All operator trajectories admit exact replays on the multiplier
coefficients alone. A replay does not yet assert smallness. -/
theorem compile (p : Trajectory h s U V xs) (hh : 0 < h) :
    ∃ w, visits U (.one _) w = xs ∧ (run (.one _) w).act U = V ∧
      ∀ g ∈ w, g.l = Inc.zero _ ∨ g.r = Inc.zero _ :=
  compileFrom p hh U (.one _) (Frame.one_act _)

/-- The reference D need not be either endpoint. A bounded peak modulo
the stabilizer at the checkpoints suffices for signed-to-positive descent. -/
theorem admissible {blocks : List (List (Frame (e+2)))} {D : Counts (e+2)}
    (p : Trajectory h H.s (H.table R) (H.table T) xs)
    (replay : visits (H.table R) (.one _) blocks.flatten = xs)
    (peak : Peak a b (H.table R) D (.one _) blocks)
    (good : Good D) (u : Envelope a b C D) (c : 0 < C) (hb : 0 < b)
    (gap : a*H.F.v < H.F.u*b)
    (r : H.Reserves R) (s' : H.Reserves T) (hh : 0 < h)
    (late : burn C (a*H.F.v) (H.F.u*b) ≤ h)
    (seeds : ∀ i, i ≠ H.s → H.seed i + 1 < h)
    (supply : ∀ i, H.bound 1 i < h) :
    Chain (H.table R) (H.table T) := by
  subst xs
  apply p.chain_negative hh r s' seeds
  intro X hx i neg
  have nonneg := r.legal i
  have hi : h ≤ i.extra+1 := by
    apply Nat.le_of_not_gt; intro g
    have e' := (p.both hx i (by omega)).1
    omega
  have v := supply i
  have ge := good i
  have z := rate hb gap (Nat.le_trans late hi) (peak.control c u X hx i)
  have f := Int.ofNat_le.mpr z
  rw [Int.natCast_mul,Int.natAbs_of_nonneg (by omega)] at f
  refine ⟨1,by omega,?_⟩
  rw [Nat.one_mul]
  exact Int.le_trans (Int.mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg _)) f

end SFTDimension.PrefixControl
