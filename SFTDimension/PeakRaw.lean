import SFTDimension.PeakMoves

/-! Raw width includes the initial and final matrix sizes. Each move
contains only a pair of finite rectangular arrays of natural numbers. -/
namespace SFTDimension.Peak
open RawMatrixDecision Bipartite Signed
variable {d e w k : Nat} {A : Rect d d} {B : Rect e e}

inductive WidthChain (w : Nat) : {d e : Nat} → Rect d d → Rect e e → Nat → Prop where
  | nil {d} (A : Rect d d) (size : d ≤ w) : WidthChain w A A 0
  | cons {d r e k} (R : Rect d r) (S : Rect r d) {B : Rect e e} (size : d ≤ w) :
      WidthChain w (mul S R) B k → WidthChain w (mul R S) B (k+1)

theorem WidthChain.chain (p : WidthChain w A B k) : Chain A B k := by
  induction p with
  | nil => exact .nil _
  | cons R S _ _ ih => exact .cons R S ih

theorem WidthChain.fits (p : WidthChain w A B k) : Fits ⟨d,matrix A⟩ ⟨e,matrix B⟩ w k := by
  induction p with
  | nil A a => exact ⟨a,a,.nil _⟩
  | cons R S a _ ih =>
    rw [write_mul] at ih
    rw [write_mul]
    exact ⟨a,ih.2.1,.cons ⟨a,ih.1,⟨_,_,matrix R,matrix S⟩,rfl,rfl⟩ ih.2.2⟩

theorem width_of_fits {x y : Node} (p : Fits x y w k) :
    WidthChain w (mult x.M) (mult y.M) k := by
  obtain ⟨l,r,h⟩ := p
  induction h with
  | nil => exact .nil _ l
  | cons g _ ih =>
    obtain ⟨_,v,t,rfl,rfl⟩ := g
    have tail := ih v r
    simp only [src,dst,read_mul] at tail ⊢
    exact .cons (mult t.R) (mult t.S) l tail

theorem width_iff : WidthChain w A B k ↔ Fits ⟨d,matrix A⟩ ⟨e,matrix B⟩ w k :=
  ⟨WidthChain.fits,fun h => by simpa only [read_matrix] using width_of_fits h⟩

structure RawNode where
  n : Nat
  M : Rect n n

instance : DecidableEq RawNode := fun ⟨d,A⟩ ⟨e,B⟩ => by
  by_cases h : d=e
  · subst e
    exact decidable_of_iff (∀ i j, A i j = B i j)
      ⟨fun p => by rw [show A = B from funext (fun i => funext (p i))],
        fun p => by cases p; intros; rfl⟩
  · exact isFalse (fun eq => h (congrArg RawNode.n eq))

structure RawMove where
  d : Nat
  e : Nat
  R : Rect d e
  S : Rect e d

def Node.raw (x : Node) : RawNode := ⟨x.n,mult x.M⟩
def Move.raw (t : Move) : RawMove := ⟨t.d,t.e,mult t.R,mult t.S⟩
def RawMove.src (t : RawMove) : RawNode := ⟨t.d,mul t.R t.S⟩
def RawMove.dst (t : RawMove) : RawNode := ⟨t.e,mul t.S t.R⟩

def rawCheck (x y : RawNode) (l : List RawMove) : Bool := check RawMove.src RawMove.dst x y l

theorem raw_eq {x y : Node} : x.raw = y.raw ↔ x = y := by
  let write (z : RawNode) : Node := ⟨z.n,matrix z.M⟩
  exact ⟨fun h => by simpa only [write,Node.raw,write_mult] using congrArg write h,
    congrArg Node.raw⟩

theorem rawCheck_iff (x y : Node) (l : List Move) :
    rawCheck x.raw y.raw (l.map Move.raw) = true ↔ check src dst x y l = true := by
  unfold rawCheck
  induction l generalizing x with
  | nil => simp only [List.map_nil,check,decide_eq_true_iff,raw_eq]
  | cons t l ih =>
    have a : t.raw.src = (src t).raw := by simp only [Move.raw,RawMove.src,Node.raw,src,read_mul]
    have b : t.raw.dst = (dst t).raw := by simp only [Move.raw,RawMove.dst,Node.raw,dst,read_mul]
    simp only [List.map_cons,check,Bool.and_eq_true,decide_eq_true_iff,a,b,raw_eq,ih]

/-- Check each width, including the endpoints even for an empty list. -/
def rawWithin (w : Nat) (x y : RawNode) (l : List RawMove) : Bool :=
  decide (x.n ≤ w ∧ y.n ≤ w) && l.all fun t => decide (t.d ≤ w ∧ t.e ≤ w)

theorem width_of_rawCheck {x y : RawNode} {l : List RawMove}
    (p : rawCheck x y l = true) (q : rawWithin w x y l = true) :
    WidthChain w x.M y.M l.length := by
  unfold rawCheck at p
  unfold rawWithin at q
  induction l generalizing x with
  | nil =>
    simp [check] at p
    subst x
    simp only [Bool.and_eq_true,decide_eq_true_iff] at q
    exact .nil _ q.1.1
  | cons t l ih =>
    rw [check,Bool.and_eq_true,decide_eq_true_iff] at p
    obtain ⟨rfl,a⟩ := p
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_iff] at q
    refine .cons t.R t.S q.2.1.1 (ih a ?_)
    simp only [Bool.and_eq_true,decide_eq_true_iff]
    exact ⟨⟨q.2.1.2,q.1.2⟩,q.2.2⟩

theorem width_iff_rawCheck : WidthChain w A B k ↔
    ∃ l : List RawMove, l.length = k ∧ rawCheck ⟨d,A⟩ ⟨e,B⟩ l = true ∧
      rawWithin w ⟨d,A⟩ ⟨e,B⟩ l = true := by
  constructor
  · intro p
    induction p with
    | nil A a => exact ⟨[],rfl,by simp [rawCheck,check],by simp [rawWithin,a]⟩
    | cons R S a _ ih =>
      obtain ⟨l,rfl,p,q⟩ := ih
      simp only [rawWithin,Bool.and_eq_true,decide_eq_true_iff] at q
      refine ⟨⟨_,_,R,S⟩ :: l,rfl,?_,?_⟩
      · rw [rawCheck,check,Bool.and_eq_true,decide_eq_true_iff]
        exact ⟨rfl,p⟩
      · simp only [rawWithin,List.all_cons,Bool.and_eq_true,decide_eq_true_iff]
        exact ⟨⟨a,q.1.2⟩,⟨a,q.1.1⟩,q.2⟩
  · rintro ⟨_,rfl,p,q⟩
    exact width_of_rawCheck p q

#print axioms width_iff
#print axioms rawCheck_iff
#print axioms width_iff_rawCheck
end SFTDimension.Peak
