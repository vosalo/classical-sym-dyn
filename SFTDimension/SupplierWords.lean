import SFTDimension.DelaySort
import SFTDimension.PositiveHub

/-!
Physical elementary polynomial words and positive preparations.

The exact stream action from LayerWords is used directly. A signed
rectangular word of positive delay acts on the columns of I-M by
exactly the table update in PositiveSupply. Negative edges and repeated
letters are allowed. The right-hand version uses transposed columns.
-/
namespace SFTDimension.SupplierWords
open LayerSymbol.Poly DelaySort Rectangle
variable {d : Nat} {w u : W (Fin d)} {X Y : Counts d} {s : Fin d}

/-- Column b of the logical presentation I-M, including its constant. -/
def column (X : Counts d) (b : Fin d) : V (Fin d) := fun a k =>
  match k with
  | 0 => if a=b then 1 else 0
  | n+1 => -X ⟨a,b,n⟩

/-- Collect occurrences, separately for either sign. Delay one will
exclude constant letters in uses of this definition. -/
def letters (t : Bool) : W (Fin d) → List (Edge d)
  | .one => []
  | .e i j p b => if b=t then [⟨i,j,p-1⟩] else []
  | .mul x y => letters t x ++ letters t y

def support (w : W (Fin d)) := letters false w ++ letters true w

theorem mem_mul {i : Edge d} : i ∈ support (w*u) ↔ i ∈ support w ∨ i ∈ support u := by
  change i ∈ support (.mul w u) ↔ _
  simp only [support,letters,List.mem_append]; grind

theorem untouched_row (w : W (Fin d)) (v : V (Fin d)) (a : Fin d)
    (miss : ∀ i ∈ support w, i.src ≠ a) (n : Nat) : w.act v a n=v a n := by
  induction w generalizing v with
  | one => rfl
  | e i j p b =>
    have ne := miss ⟨i,j,p-1⟩ (by cases b <;> simp [support,letters])
    change i ≠ a at ne
    simp [W.act,ne.symm]
  | mul x y l r =>
    change (x*y).act v a n = _
    rw [act_mul,l _ (fun i hi => miss i (mem_mul.mpr (.inl hi))),
      r _ (fun i hi => miss i (mem_mul.mpr (.inr hi)))]

theorem sum_append (X : Counts d) (P Q : List (Edge d)) (i : Edge d) :
    sum X (P++Q) i = sum X P i + sum X Q i := by
  induction P with
  | nil => simp [sum]
  | cons _ _ ih => simp only [List.cons_append,sum,ih]; omega

/-- On a column of I-M the increment of a positive root has the
opposite sign to the corresponding edge-count increment. -/
theorem one_term (X : Counts d) (i j a b : Fin d) (p n : Nat) :
    (if a=i ∧ p+1 ≤ n+1 then column X b j (n+1-(p+1)) else 0) =
      -change X ⟨i,j,p⟩ ⟨a,b,n⟩ := by
  simp only [change,produce,Edge.mk.injEq]
  by_cases ai : a=i
  · subst a
    by_cases pn : p=n
    · subst n; simp [column]
    by_cases lt : p<n
    · rw [show n+1-(p+1)=n-p-1+1 by omega]
      simp [column,lt,show p ≤ n by omega,pn]
    simp [show ¬ p ≤ n by omega,lt,pn]
  simp [ai,Ne.symm ai]

/-- A stronger induction hypothesis allows an arbitrary operand
provided that the rows used by the word agree with the base column. -/
theorem act_terms (h : Delayed 1 w) (r : Rect (support w)) (X : Counts d) (b : Fin d)
    (v : V (Fin d)) (agree : ∀ i ∈ support w, ∀ k, v i.dst k = column X b i.dst k)
    (a : Fin d) (n : Nat) :
    w.act v a (n+1) = v a (n+1) - sum X (letters false w) ⟨a,b,n⟩ +
      sum X (letters true w) ⟨a,b,n⟩ := by
  induction h generalizing v with
  | one => change v a _ = _ - 0 + 0; omega
  | e i j p t hp =>
    cases p with
    | zero => omega
    | succ p =>
      have m : (⟨i,j,p⟩ : Edge d) ∈ support (.e i j (p+1) t) := by
        cases t <;> simp [support,letters]
      have ne : i ≠ j := r _ m _ m
      have g : ∀ k, v j k=column X b j k := agree _ m
      have z := one_term X i j a b p n
      cases t
      · change (E i j (p+1)).act _ _ _ = _
        rw [epos ne,g,z]
        simp [letters,sum]; omega
      · change (E i j (p+1))⁻¹.act _ _ _ = _
        rw [eneg ne,g,z]
        simp [letters,sum]
  | @mul x y _ _ l k =>
    have mx : support x ⊆ support (x*y) := fun _ h => mem_mul.mpr (.inl h)
    have my : support y ⊆ support (x*y) := fun _ h => mem_mul.mpr (.inr h)
    have rx : Rect (support x) := fun i hi j hj => r i (mx hi) j (mx hj)
    have ry : Rect (support y) := fun i hi j hj => r i (my hi) j (my hj)
    have ax (i : Edge d) (hi : i ∈ support x) (p : Nat) :
        y.act v i.dst p=column X b i.dst p :=
      (untouched_row y v i.dst (fun j hj => r j (my hj) i (mx hi)) p).trans (agree i (mx hi) p)
    change x.act (y.act v) _ _ = _
    rw [l rx _ ax,k ry _ (fun i hi => agree i (my hi))]
    change _ = _ - sum X (letters false x ++ letters false y) _ +
      sum X (letters true x ++ letters true y) _
    rw [sum_append,sum_append]; omega

theorem row_formula (h : Delayed 1 w) (r : Rect (support w)) :
    (∀ b, w.act (column X b) = column Y b) ↔
      ∀ j, Y j = X j + sum X (letters false w) j - sum X (letters true w) j := by
  have term := fun b => act_terms h r X b (column X b) (fun _ _ _ => rfl)
  constructor
  · intro e j
    rcases j with ⟨a,b,n⟩
    have z := term b a n
    rw [e] at z
    simp only [column] at z
    omega
  intro e b; funext a n
  cases n with
  | zero => exact h.low _ _ _ (by omega)
  | succ n => rw [term]; simp only [column]; have := e ⟨a,b,n⟩; omega

/-- The signed intermediate table is recovered from stream coefficients.
No count update or positivity witness is supplied. -/
def leftTable (w : W (Fin d)) (X : Counts d) : Counts d :=
  fun i => -(w.act (column X i.dst) i.src (i.extra+1))

theorem left_exact (h : Delayed 1 w) (X : Counts d) (b : Fin d) :
    w.act (column X b) = column (leftTable w X) b := by
  funext a k
  cases k with
  | zero => exact h.low _ _ _ (by omega)
  | succ k => simp [column,leftTable]

theorem column_inj (h : ∀ b, column X b = column Y b) : X=Y := by
  funext j
  have g := congrArg (fun v => v j.src (j.extra+1)) (h j.dst)
  change -X j = -Y j at g
  omega

/-- A right multiplier is supplied as its transpose. Thus both
branches act on column vectors, with arbitrary monomial signs. -/
inductive Instruction (d : Nat) where
  | left (w : W (Fin d))
  | right (w : W (Fin d))

namespace Instruction

def apply : Instruction d → Counts d → Counts d
  | .left z, A => leftTable z A
  | .right z, A => transpose (leftTable z (transpose A))

def safe (s : Fin d) (X : Counts d) : Instruction d → Prop
  | .left z => Delayed 1 z ∧ Rect (support z) ∧ ∀ i ∈ support z, i.src ≠ s
  | .right z => Delayed 1 z ∧ Rect (support z) ∧
      z.act (column (transpose X) s) = column (transpose X) s

theorem step {a : Instruction d} (h : a.safe s X) : Positive.Step s X (a.apply X) := by
  cases a with
  | left z =>
    obtain ⟨late,r,k⟩ := h
    exact .left _ _ r k ((row_formula late r).mp (left_exact late X))
  | right z =>
    obtain ⟨late,r,k⟩ := h
    refine .right _ _ r ?_ ((row_formula late r).mp (left_exact late (transpose X)))
    rintro ⟨i,j,n⟩ e
    change i=s at e; subst i
    have g := congrArg (fun v => v j (n+1)) k
    change X ⟨s,j,n⟩ = -z.act (column (transpose X) s) j (n+1)
    change z.act (column (transpose X) s) j (n+1) = -X ⟨s,j,n⟩ at g
    omega

end Instruction

/-- A one-sided bound on the positive coefficients of the error in I-M.
Uniform absolute bounds imply this, and harmless surpluses are allowed. -/
def small (H : Positive.Layout d) (R X : Counts d) : Prop :=
  ∀ i : Edge d,
    let δ := column X i.dst i.src (i.extra+1) -
      column (H.table R) i.dst i.src (i.extra+1)
    0 < δ → H.bound 1 i ≤ i.extra ∧
      (H.F.v^(i.extra+1) : Nat) * δ ≤ ((H.F.u^(i.extra+1) : Nat) : Int)

variable {H : Positive.Layout d} {R T : Counts d}

theorem close (h : small H R X) : H.Close R X := by
  intro i hi
  have g := h i
  change 0 < (-X i - -H.table R i) → H.bound 1 i ≤ i.extra ∧
      (H.F.v^(i.extra+1) : Nat) * (-X i - -H.table R i) ≤ ((H.F.u^(i.extra+1) : Nat) : Int) at g
  rw [show -X i - -H.table R i=H.table R i-X i by omega] at g
  exact ⟨1,by simpa only [Nat.one_mul] using g (by omega)⟩

def run (X : Counts d) : List (Instruction d) → Counts d
  | [] => X
  | a::w => run (a.apply X) w

/-- Only stream conditions on the input word list. Both choices of
reference endpoint are permitted at every intermediate presentation. -/
def tracked (H : Positive.Layout d) (R T X : Counts d) : List (Instruction d) → Prop
  | [] => True
  | a::w => (small H R X ∨ small H T X) ∧ a.safe H.s X ∧ tracked H R T (a.apply X) w

theorem compare {l : List (Instruction d)} (h : tracked H R T X l)
    (last : ∀ b, column (run X l) b = column (H.table T) b) : H.Compare R T X := by
  induction l generalizing X with
  | nil =>
    have e : X=H.table T := column_inj last
    rw [e]; exact .done
  | cons a l ih =>
    obtain ⟨small',safe,rest⟩ := h
    exact .step (small'.imp close close) (Instruction.step safe) (ih rest last)

/-- An actual conjugacy from polynomial stream equalities and entry
bounds, through the common supply preparation and the two graph moves. -/
theorem conjugate {m n : Nat} {M : Mat m m} {N : Mat n n} {u : m ≤ d} {v : n ≤ d}
    (src : Move (Rectangle.unit M u) (lab (H.old R))) (dst : Move (Rectangle.unit N v) (lab (H.old T)))
    (a : H.Reserves R) (b : H.Reserves T)
    (e : ∀ i : Edge d, i.src = H.s ∨ i.src = H.r → R i = T i)
    (l : List (Instruction d)) (h : tracked H R T (H.table R) l)
    (last : ∀ j, column (run (H.table R) l) j = column (H.table T) j) :
    Topology.Conjugate M N :=
  Positive.Layout.conjugate src dst a b e (compare h last)

end SFTDimension.SupplierWords
