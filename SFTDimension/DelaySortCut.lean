import SFTDimension.DelaySortNormal

/-!
The endpoint cut is explicit. Given an exhaustive list of coordinates,
form the ordered product of the off-diagonal monomials in degrees
q, ..., 2q-1, with their actual signed integer multiplicities.
The list may repeat coordinates. This closes the algebraic endpoint
criterion without any supplied comparison word.
-/
namespace SFTDimension.LayerSymbol.Poly.DelaySort
open Kernel Laws

variable {J : Type} [DecidableEq J] {q : Nat} {x y : W J}

def slots (L : List J) (q : Nat) : List (Slot J q) :=
  L.flatMap fun i => L.flatMap fun j =>
    (List.range (2*q)).filterMap fun p =>
      if h : i ≠ j ∧ q ≤ p ∧ p < 2*q then some ⟨(i,j,p),h⟩ else none

theorem mem_slots (L : List J) (hL : ∀ i, i ∈ L) (s : Slot J q) : s ∈ slots L q := by
  rcases s with ⟨⟨i,j,p⟩,ij,hp,ep⟩
  apply List.mem_flatMap.mpr
  refine ⟨i,hL i,List.mem_flatMap.mpr ⟨j,hL j,List.mem_filterMap.mpr ?_⟩⟩
  exact ⟨p,List.mem_range.mpr ep,by simp [ij,hp,ep]⟩

theorem read_one (s : Slot J q) : read 1 s = 0 := by
  simp [read,unit,s.property.1]

theorem read_add (t : Triple J) (hq : 0 < q) (hx : Delayed q x) (hy : Delayed q y)
    (s : Slot J q) : read (x*y) s = read x s + read y s :=
  z_add _ _ (hx.span t hq) (hy.span t hq) s

theorem read_inv (t : Triple J) (hq : 0 < q) (hx : Delayed q x) (s : Slot J q) :
    read x⁻¹ s = -read x s := by
  have e : read (x⁻¹*x) s = 0 := by
    unfold read
    rw [act_mul,rev_act]
    simp [unit,s.property.1]
  rw [read_add t hq hx.inv hx] at e
  omega

omit [DecidableEq J] in
theorem Delayed.pow (h : Delayed q x) (n : Nat) : Delayed q (power x n) := by
  induction n with
  | zero => exact .one
  | succ _ ih => exact .mul ih h

omit [DecidableEq J] in
theorem late_letter (s : Slot J q) : Delayed q (letter s) := .e _ _ _ _ s.property.2.1

def multiple (s : Slot J q) : Int → W J
  | .ofNat n => power (letter s) n
  | .negSucc n => (power (letter s) (n+1))⁻¹

omit [DecidableEq J] in
theorem late_multiple (s : Slot J q) (m : Int) : Delayed q (multiple s m) := by
  cases m with
  | ofNat n => exact (late_letter s).pow n
  | negSucc n => exact ((late_letter s).pow (n+1)).inv

theorem read_multiple (t : Triple J) (hq : 0 < q) (s i : Slot J q) (m : Int) :
    read (multiple s m) i = if s=i then m else 0 := by
  have p (n : Nat) : read (power (letter s) n) i = if s=i then (n:Int) else 0 := by
    induction n with
    | zero => simp [power,read_one]
    | succ n ih =>
      have e : read (letter s) i = if s=i then 1 else 0 := z_basis t s i
      rw [power,read_add t hq ((late_letter s).pow n) (late_letter s),ih,e]
      split <;> omega
  cases m with
  | ofNat n => exact p n
  | negSucc n =>
    rw [multiple,read_inv t hq ((late_letter s).pow _),p]
    split <;> omega

/-- Last occurrence wins, so repeated coordinates are allowed. -/
def cutList (w : W J) : List (Slot J q) → W J
  | [] => 1
  | s :: l => if s ∈ l then cutList w l else multiple s (read w s) * cutList w l

theorem late_cutList (w : W J) (l : List (Slot J q)) : Delayed q (cutList w l) := by
  induction l with
  | nil => exact .one
  | cons s l ih =>
    rw [cutList]
    split
    · exact ih
    · exact .mul (late_multiple _ _) ih

theorem read_cutList (t : Triple J) (hq : 0 < q) (w : W J) (l : List (Slot J q))
    (i : Slot J q) : read (cutList w l) i = if i ∈ l then read w i else 0 := by
  induction l with
  | nil => simp [cutList,read_one]
  | cons s l ih =>
    rw [cutList]
    split
    · rw [ih]; grind
    · rw [read_add t hq (late_multiple _ _) (late_cutList w l),read_multiple t hq,ih]
      grind

def cutWord (L : List J) (q : Nat) (w : W J) := cutList w (slots L q)

theorem read_cutWord (t : Triple J) (hq : 0 < q) (L : List J) (hL : ∀ i, i ∈ L)
    (w : W J) (s : Slot J q) : read (cutWord L q w) s = read w s := by
  rw [cutWord,read_cutList t hq,if_pos (mem_slots L hL s)]

/-- The algebraic equivalence (2) ↔ (3) of the exact endpoint criterion.
All words have the same coordinates, including the witness on the left.
The quotient on the right kills precisely the normal closure of the high
letters modulo exact equality. No identification of this quotient with
a truncated polynomial matrix group is made. -/
theorem exact_endpoint (t : Triple J) (hq : 0 < q) (L : List J) (hL : ∀ i, i ∈ L)
    (w : W J) :
    (∃ a : W J, Delayed q a ∧ ∀ v, w.act v = a.act v) ↔
      let g := pr (top q) false (w * (cutWord L q w)⁻¹)
      g = 1 ∨ g = half t q := by
  have m : Delayed q (cutWord L q w) := late_cutList _ _
  rw [Exact.endpoint t hq m (fun s => (read_cutWord t hq L hL w s).symm)]
  simp only [Match,pmul,pinv]
  constructor
  · rintro (e|e)
    · left; rw [e,right_inv]
    · right; rw [e,assoc,right_inv,mul_one]
  rintro (e|e)
  · left
    apply cancel (c:=(pr (top q) false (cutWord L q w))⁻¹)
    rw [e,right_inv]
  right
  apply cancel (c:=(pr (top q) false (cutWord L q w))⁻¹)
  rw [e,assoc,right_inv,mul_one]

end SFTDimension.LayerSymbol.Poly.DelaySort
