import SFTDimension.HubChart
import SFTDimension.PositiveHub
import SFTDimension.SupplierWords

/-!
A concrete target-copy layout: each copy projects to its old target,
and old vertices project to themselves. The matrices in HubChart
are now read from counts of the physical split, not assumed.
-/

namespace SFTDimension.HubChart
open Lean.Grind Semiring Std SeriesInverse SeriesDeterminant AnalyticMatrix AnalyticSpare
open IntegralRounding (sum sum_zero sum_pick sum_add)
attribute [local instance] Semiring.natCast Ring.intCast
variable {K : Type} [CommRing K] {d : Nat}

local infixl:70 " ⊙ " => SeriesDeterminant.compose
local infixl:65 " +ₘ " => AnalyticMatrix.add
local infixl:65 " -ₘ " => AnalyticMatrix.sub

structure CopyLayout (d : Nat) where
  old : Fin d → Bool
  project : Fin d → Fin d
  retained : ∀ i, old i = true → project i = i
  target : ∀ i, old (project i) = true

namespace CopyLayout
variable (L : CopyLayout d)

def C : M K d := fun i j =>
  if L.old j = false ∧ i = L.project j then unit K else fun _ => 0

def D (V : M K d) : M K d := fun i j =>
  if L.old i = false then V i j else fun _ => 0

def coarse (V : M K d) : M K d := fun i j n =>
  sum d (fun k => if L.project k = i then V k j n else 0)

def fine (V : M K d) : M K d := fun i j => V i (L.project j)

/-- Departure assignments have only old targets, before duplicating them. -/
def Assigned (V : M K d) := ∀ i j, L.old j = false → V i j = fun _ => 0

theorem C_right (V : M K d) (i j : Fin d) :
    (V ⊙ L.C) i j = if L.old j = false then V i (L.project j) else fun _ => 0 := by
  funext n
  unfold C compose
  by_cases e : L.old j = false
  · rw [if_pos e,←sum_pick (L.project j) (V i (L.project j) n)]
    apply congrArg (sum d)
    funext k
    by_cases h : k=L.project j
    · subst k; simp only [e,and_true,if_true,mul_unit]
    · simp only [e,true_and,h,if_false,SeriesInverse.comm (V i k),zero_left]
  · rw [if_neg e]
    apply sum_zero
    intro k
    simp [e,SeriesInverse.comm (V i k),zero_left]

theorem C_left (V : M K d) (i j : Fin d) (n : Nat) :
    (L.C ⊙ V) i j n = sum d (fun k =>
      if L.old k = false ∧ L.project k = i then V k j n else 0) := by
  unfold compose C
  apply congrArg (sum d)
  funext k
  by_cases e : L.old k = false ∧ L.project k = i
  · rw [if_pos ⟨e.1,e.2.symm⟩,if_pos e,unit_mul]
  · rw [if_neg (fun x => e ⟨x.1,x.2.symm⟩),zero_left,if_neg e]

theorem coarse_relation (V : M K d) :
    L.coarse V = V -ₘ L.D V +ₘ L.C ⊙ L.D V := by
  funext i j n
  simp only [add,sub,neg,C_left]
  unfold coarse
  have eq (k : Fin d) :
      (if L.project k = i then V k j n else 0) =
      (if k=i ∧ L.old k = true then V k j n else 0)+
        (if L.old k = false ∧ L.project k = i then L.D V k j n else 0) := by
    cases t : L.old k
    · simp [t,D]; grind
    · rw [L.retained k t]
      simp; grind
  simp only [eq,sum_add]
  have eq' : (sum d (fun k => if k=i ∧ L.old k = true then V k j n else 0)) =
      if L.old i = true then V i j n else 0 := by
    rw [←sum_pick i (if L.old i = true then V i j n else 0)]
    apply congrArg (sum d)
    funext k
    by_cases e : k=i
    · subst k; simp
    · simp [e]
  rw [eq']
  cases t : L.old i <;> simp only [D,t,if_true,if_false,Bool.false_eq_true] <;> grind

theorem fine_relation {V : M K d} (a : L.Assigned V) :
    L.fine V = V ⊙ (I +ₘ L.C) := by
  funext i j n
  simp only [fine,mul_add_right,right_id,add,C_right]
  cases t : L.old j
  · rw [a _ _ t]
    simp; grind
  · rw [L.retained j t]
    simp; grind

theorem moved_departures (V : M K d) :
    V = L.coarse V +ₘ L.D V -ₘ L.C ⊙ L.D V := by
  rw [coarse_relation]
  funext i j n; simp only [add,sub,neg]; grind

theorem support {V : M K d} (a : L.Assigned V) :
    L.C ⊙ L.coarse V = Z ∧ L.coarse V ⊙ L.D V = Z ∧
      (L.C : M K d) ⊙ L.C = Z ∧ L.D V ⊙ L.D V = Z := by
  apply support_conditions (fun i => L.old i = true)
  · intro i j h
    funext n
    unfold coarse
    apply sum_zero
    intro k
    rcases h with ni|nj
    · rw [if_neg]
      intro e
      exact ni (e ▸ L.target k)
    · rw [a k j (by cases hh : L.old j <;> simp_all)]; split <;> rfl
  · intro i j h
    unfold C
    rw [if_neg]
    rintro ⟨e,rfl⟩
    exact h.elim (fun n => n (L.target j)) (fun e' => by simp_all)
  · intro i j h
    unfold D
    rcases h with hi|hj
    · simp [hi]
    · rw [a i j (by cases hh : L.old j <;> simp_all)]; split <;> rfl

theorem exact_split {V : M K d} (a : L.Assigned V) :
    (I -ₘ L.C) ⊙ (I -ₘ L.coarse V) ⊙ rightChart L.C (L.D V) = I -ₘ L.fine V := by
  have h := L.support a
  unfold rightChart
  rw [←mul_assocM,split_core _ _ _ h.1 h.2.1 h.2.2.1,←L.moved_departures,←L.fine_relation a]

end CopyLayout
end SFTDimension.HubChart

namespace SFTDimension.HubChart
open Lean.Grind Semiring Std SeriesInverse SeriesDeterminant AnalyticMatrix AnalyticSpare
open IntegralRounding (sum sum_zero sum_pick)
attribute [local instance] Semiring.natCast Ring.intCast
open Rectangle
variable {d : Nat}

local infixl:70 " ⊙ " => SeriesDeterminant.compose
local infixl:65 " +ₘ " => AnalyticMatrix.add
local infixl:65 " -ₘ " => AnalyticMatrix.sub

/-- Adjacency of an actual weighted graph as an integral series matrix. -/
def adjacency (R : Counts d) : M Int d := fun i j n =>
  match n with
  | 0 => 0
  | k+1 => R ⟨i,j,k⟩

private theorem sum_append_int (a b : List Int) : (a++b).sum = a.sum+b.sum := by
  induction a with
  | nil => simp
  | cons x a ih => simp only [List.cons_append,List.sum_cons,ih]; omega

theorem sum_finRange_int (f : Fin d → Int) :
    sum d f = ((List.finRange d).map f).sum := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [IntegralRounding.sum,ih,List.finRange_succ_last,List.map_append,List.map_map,sum_append_int]
    simp; rfl

theorem sum_counts (p : Fin d → Fin d) (R : Counts d) (h : Good R) (i : Edge d) :
    Rectangle.Positive.Split.coarse p R i =
      sum d (fun k => if p k = i.src then R ⟨k,i.dst,i.extra⟩ else 0) := by
  rw [sum_finRange_int]
  unfold Rectangle.Positive.Split.coarse Rectangle.Positive.Split.names
  generalize List.finRange d = L
  induction L with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons,List.length_append,Int.natCast_add,List.map_cons,List.sum_cons,ih]
    unfold Rectangle.Positive.Split.part
    split
    · simp [Int.toNat_of_nonneg (h ⟨a,i.dst,i.extra⟩)]
    · simp

theorem coarse_adjacency (L : CopyLayout d) {R : Counts d} (h : Good R) :
    L.coarse (adjacency R) = adjacency (Rectangle.Positive.Split.coarse L.project R) := by
  funext i j n
  cases n with
  | zero =>
    unfold CopyLayout.coarse adjacency
    exact sum_zero _ (fun k=>by split <;> rfl)
  | succ n => exact (sum_counts L.project R h ⟨i,j,n⟩).symm

theorem fine_adjacency (L : CopyLayout d) (R : Counts d) :
    L.fine (adjacency R) = adjacency (Rectangle.Positive.Split.fine L.project R) := rfl

theorem adjacency_assigned (L : CopyLayout d) {R : Counts d}
    (h : ∀ i j n, L.old j = false → R ⟨i,j,n⟩ = 0) :
    L.Assigned (adjacency R) := by
  intro i j e
  funext n
  cases n with
  | zero => rfl
  | succ n => exact h i j n e

theorem physical_split (L : CopyLayout d) {R : Counts d} (h : Good R)
    (old : ∀ i j n, L.old j = false → R ⟨i,j,n⟩ = 0) :
    (I -ₘ L.C) ⊙ (I -ₘ adjacency (Rectangle.Positive.Split.coarse L.project R)) ⊙
      rightChart L.C (L.D (adjacency R)) =
        I -ₘ adjacency (Rectangle.Positive.Split.fine L.project R) := by
  rw [←coarse_adjacency L h,←fine_adjacency]
  exact L.exact_split (adjacency_assigned L old)

/-- The single-edge grouping reads as a left monomial even at time
one. The constant term is kept; no passage to an eventual conjugacy. -/
def bridgeMatrix (a : Edge d) : M Int d :=
  sparse a.src a.dst (fun n => if n = a.extra+1 then 1 else 0)

def group (R : Counts d) (a : Edge d) : Counts d := fun i => R i + change R a i

theorem left_sparse (F : M Int d) (i j : Fin d) (x : Nat → Int) (a b : Fin d) :
    (sparse i j x ⊙ F) a b = if a=i then mul x (F j b) else fun _ => 0 := by
  funext n
  unfold compose sparse
  by_cases e : a=i
  · rw [if_pos e,←sum_pick j (mul x (F j b) n)]
    apply congrArg (sum d); funext k
    by_cases h : k=j
    · subst k; simp [e]
    · simp [e,h,zero_left]
  · rw [if_neg e]
    apply sum_zero; intro k
    simp [e,zero_left]

theorem mul_monomial (x : Nat → Int) (p n : Nat) :
    mul (fun k => if k=p then 1 else 0) x n = if p≤n then x (n-p) else 0 := by
  rw [SeriesInverse.comm]
  unfold mul total
  by_cases h : p≤n
  · let i : Fin (n+1) := ⟨p,by omega⟩
    rw [if_pos h,←sum_pick i (x (n-p))]
    apply congrArg (IntegralRounding.sum (n+1))
    funext j
    by_cases e : j=i
    · subst j; simp [i]
    · have ne : j.val ≠ p := fun ep => e (Fin.ext ep)
      simp [ne,e]
  · rw [if_neg h]
    apply sum_zero
    intro j
    have ne : j.val ≠ p := by omega
    simp [ne]

theorem presentation_column (R : Counts d) (i j : Fin d) :
    (I -ₘ adjacency R) i j = SupplierWords.column R j i := by
  funext n
  cases n with
  | zero => simp [I,identity,adjacency,sub,add,neg,SupplierWords.column] <;> split <;> simp [SeriesInverse.unit]
  | succ n => simp [I,identity,adjacency,sub,add,neg,SupplierWords.column] <;> split <;> simp [SeriesInverse.unit]

theorem group_presentation (R : Counts d) (a : Edge d) :
    (I +ₘ bridgeMatrix a) ⊙ (I -ₘ adjacency R) =
      I -ₘ adjacency (group R a) := by
  rw [mul_add_left,left_id]
  funext i j n
  simp only [add]
  rw [presentation_column,presentation_column,bridgeMatrix,left_sparse]
  split
  next e =>
    rw [presentation_column,mul_monomial]
    cases n with
    | zero => rw [if_neg (by omega)]; simp [SupplierWords.column]
    | succ n =>
      have z := SupplierWords.one_term R a.src a.dst i j a.extra n
      rw [show (⟨a.src,a.dst,a.extra⟩ : Edge d)=a by cases a; rfl] at z
      simp only [e,true_and] at z
      rw [z]
      simp only [SupplierWords.column,group]
      rw [e]
      omega
  next e =>
    cases n with
    | zero => simp [SupplierWords.column]
    | succ n =>
      have z := SupplierWords.one_term R a.src a.dst i j a.extra n
      rw [show (⟨a.src,a.dst,a.extra⟩ : Edge d)=a by cases a; rfl] at z
      simp only [e,false_and,if_false] at z
      simp only [SupplierWords.column,group]
      omega

end SFTDimension.HubChart
