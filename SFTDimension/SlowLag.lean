import SFTDimension.PeakTriangular
import SFTDimension.BakerTimeOne

/-! A primitive binary family with an exact nonnegative lag test.
Every positive chain, regardless of width, must pay this lag. -/
namespace SFTDimension.SlowLag
open RawMatrixDecision Signed ExactPair
open Peak.Triangular (two)

def box (a b c d : Nat) : Rect 2 2 :=
  fun i j => if i=0 then (if j=0 then a else b) else (if j=0 then c else d)

def A (n : Nat) := box (n+2) 1 2 (n+2)
def B (n : Nat) := box (n+3) 1 1 (n+1)
def U := box 1 0 1 1

def pair (n : Nat) : Nat → Nat × Nat
  | 0 => (1,0)
  | k+1 => let (a,b) := pair n k
           ((n+2)*a+2*b,a+(n+2)*b)

private theorem split (i : Fin 2) : i=0 ∨ i=1 := by omega
private theorem boxes {X Y : Rect 2 2} (a : X 0 0=Y 0 0) (b : X 0 1=Y 0 1)
    (c : X 1 0=Y 1 0) (d : X 1 1=Y 1 1) : X=Y := by
  funext i j
  rcases split i with rfl|rfl <;> rcases split j with rfl|rfl <;> assumption

variable {n k a b : Nat}

theorem powers (e : pair n k = (a,b)) :
    0 < a ∧ b ≤ a ∧ pow (A n) k = box a b (2*b) a ∧
      pow (B n) k = box (a+b) b b (a-b) := by
  induction k generalizing a b with
  | zero =>
    simp [pair] at e
    obtain ⟨rfl,rfl⟩ := e
    refine ⟨by decide,by decide,?_,?_⟩ <;> apply boxes <;> rfl
  | succ k ih =>
    obtain ⟨x,y,h⟩ : ∃ x y, pair n k=(x,y) := ⟨_,_,rfl⟩
    obtain ⟨pos,le,p,q⟩ := ih h
    simp only [pair,h,Prod.mk.injEq] at e
    obtain ⟨rfl,rfl⟩ := e
    have g := Nat.mul_le_mul_left n le
    have l : x+(n+2)*y ≤ (n+2)*x+2*y := by
      simp only [Nat.add_mul]; omega
    refine ⟨Nat.add_pos_left (Nat.mul_pos (by omega) pos) _,l,?_,?_⟩
    · rw [pow,p]
      apply boxes <;> simp [two,A,box] <;> grind
    · rw [pow,q]
      obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le le
      rw [Nat.add_sub_cancel_left]
      apply boxes <;> simp [two,B,box] <;> grind

theorem necessary {R S : Rect 2 2} (e : pair n k = (a,b))
    (v : Valid (A n) (B n) R S k) : a ≤ 2*b := by
  obtain ⟨_,_,p,_⟩ := powers e
  obtain ⟨r,f,g,_⟩ := v
  rw [p] at g
  have x := congrFun (congrFun f 0) 0
  have y := congrFun (congrFun r 0) 1
  have z := congrFun (congrFun g 0) 0
  have w := congrFun (congrFun g 0) 1
  simp [two,A,B,box,Nat.add_mul,Nat.mul_add,Nat.mul_comm n] at x y z w
  have t : R 0 1 ≤ R 0 0 := by omega
  have d := Nat.mul_le_mul_right (S 1 0) t
  have c := congrArg (fun l => R 0 0 * l) (show S 0 0 + S 1 0 = 2*S 0 1 by omega)
  dsimp only at c
  rw [Nat.mul_add,←Nat.mul_assoc _ 2,Nat.mul_comm _ 2,Nat.mul_assoc] at c
  omega

theorem lag_iff (e : pair n k = (a,b)) :
    (∃ R S, Valid (A n) (B n) R S k) ↔ a ≤ 2*b := by
  refine ⟨fun ⟨_,_,v⟩ => necessary e v,?_⟩
  intro l
  obtain ⟨_,le,p,q⟩ := powers e
  refine ⟨U,box a b (2*b-a) (a-b),?_⟩
  unfold Valid
  rw [p,q]
  obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le le
  obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le (show x ≤ b by omega)
  rw [show 2*(x+y)-(x+y+x)=y by omega, Nat.add_sub_cancel_left]
  refine ⟨?_,?_,?_,?_⟩ <;> apply boxes <;> simp [two,A,B,box,U] <;> grind

theorem slope (e : pair n k = (a,b)) : (n+2)*b ≤ k*a := by
  induction k generalizing a b with
  | zero => simp [pair] at e; rw [←e.2]; simp
  | succ k ih =>
    obtain ⟨x,y,h⟩ : ∃ x y, pair n k=(x,y) := ⟨_,_,rfl⟩
    have old := Nat.mul_le_mul_left (n+2) (ih h)
    simp only [pair,h,Prod.mk.injEq] at e
    obtain ⟨rfl,rfl⟩ := e
    calc
      _ ≤ (k+1)*((n+2)*x) := by
        rw [Nat.mul_add,Nat.add_mul k,Nat.one_mul,Nat.add_comm ((n+2)*x),
          Nat.mul_left_comm k (n+2)]
        exact Nat.add_le_add_right old _
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_add_right ..)

theorem progress (e : pair n k = (a,b)) (bound : k ≤ n+3) :
    k*a ≤ (n+3)*(2*b) := by
  induction k generalizing a b with
  | zero => simp
  | succ k ih =>
    obtain ⟨x,y,h⟩ : ∃ x y, pair n k=(x,y) := ⟨_,_,rfl⟩
    simp only [pair,h,Prod.mk.injEq] at e
    obtain ⟨rfl,rfl⟩ := e
    by_cases q : x ≤ 2*y
    · have r := Nat.mul_le_mul_left n q
      rw [Nat.mul_left_comm n 2] at r
      apply Nat.le_trans (Nat.mul_le_mul_right _ bound)
      apply Nat.mul_le_mul_left
      simp only [Nat.add_mul]
      omega
    have old := Nat.mul_le_mul_left (n+2) (ih h (by omega))
    calc
      _ ≤ (k+1)*((n+2)*x+x) := Nat.mul_le_mul_left _ (by omega)
      _ = (n+2)*(k*x) + ((k+1)*x+(n+2)*x) := by grind
      _ ≤ (n+2)*((n+3)*(2*y)) + (n+3)*(2*x) := by
        apply Nat.add_le_add old
        have v := Nat.mul_le_mul_right x (show (k+1)+(n+2) ≤ 2*(n+3) by omega)
        rw [Nat.add_mul (k+1),Nat.mul_comm 2 (n+3),Nat.mul_assoc] at v
        exact v
      _ = _ := by grind

theorem upper (n : Nat) : ∃ R S, Valid (A n) (B n) R S (n+3) := by
  obtain ⟨a,b,e⟩ : ∃ a b, pair n (n+3)=(a,b) := ⟨_,_,rfl⟩
  exact (lag_iff e).mpr (Nat.le_of_mul_le_mul_left (progress e (Nat.le_refl _)) (by omega))

theorem lower {R S : Rect 2 2} (v : Valid (A n) (B n) R S k) : n+2 ≤ 2*k := by
  obtain ⟨a,b,e⟩ : ∃ a b, pair n k=(a,b) := ⟨_,_,rfl⟩
  have t := necessary e v
  have h := (powers e).1
  have p := Nat.mul_le_mul_left k t
  rw [←Nat.mul_assoc,Nat.mul_comm k 2,Nat.mul_assoc] at p
  exact Nat.le_of_mul_le_mul_right (Nat.le_trans (slope e) (by rwa [Nat.mul_assoc])) (by omega)

theorem chain_lower (p : RawMatrixDecision.Chain (A n) (B n) k) : n+2 ≤ 2*k := by
  obtain ⟨R,S,h⟩ := chain_iff_pair.mp p
  exact lower ((valid_iff _ _ _ _ _).mpr h.toPaired.se)

theorem primitive (n : Nat) : Primitive (matrix (A n)) ∧ Primitive (matrix (B n)) := by
  constructor <;> apply (prim_iff _).mp <;> refine ⟨by decide,1,by decide,?_⟩ <;>
    intro i j <;> rcases split i with rfl|rfl <;> rcases split j with rfl|rfl <;>
    simp [pow,two,A,B,box]

theorem conjugate (n : Nat) : Topology.Conjugate (matrix (A n)) (matrix (B n)) := by
  obtain ⟨x,y⟩ := primitive n
  have f : TwoVertex.FullSupply (matrix (A n)) := by
    apply ExactRange.supply_of_crossing (i:=0) (j:=1) (by decide)
    all_goals rw [read_matrix]; simp [A,box]
  obtain ⟨R,S,h⟩ := upper n
  exact AllSFT.conjugate_iff.mpr ((ExactRange.se_iff_strong x y f).mp
    ⟨_,_,_,(valid_iff _ _ _ _ _).mp h⟩)

theorem radius_lower (F : BlockIso (matrix (A n)) (matrix (B n))) :
    n+2 ≤ 20 * max F.m F.n + 6 := by
  obtain ⟨x,y⟩ := primitive n
  have := chain_lower (chain_iff.mpr (Williams.quantitative x y F))
  omega

#print axioms lag_iff
#print axioms upper
#print axioms lower
#print axioms conjugate
#print axioms chain_lower
#print axioms radius_lower
end SFTDimension.SlowLag
