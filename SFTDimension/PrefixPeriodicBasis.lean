import SFTDimension.InactiveBasis
import SFTDimension.SignedLocal

/-!
A prefix-countdown graph is graded by the number of already elapsed
deterministic ticks. Each edge either resets its level to zero or
increments by one. A closed path of length n cannot use a level
>=n; in particular removing resets of duration >K cannot change
any least-period basis through K. This remains true for arbitrary
nonnegative multiplicities of those resets.

This file gives a common canonical orbit basis for two separate
nonnegative lifts of a signed weighted prefix table, provided the
truncated graph matrices (on the same vertex index set) agree.
-/
namespace SFTDimension.Signed.PrefixBasis
open Bipartite PeriodBound OrbitCount PeriodicAction
noncomputable section

variable {d n K : Nat} {A : Mat d d} (level : Fin d→Nat)

def Graded (A : Mat d d) (level : Fin d→Nat) : Prop :=
  ∀ a : Arrow A,level a.dst=0∨level a.dst=level a.src+1

def levelAt (x : Point A) (i : Int) := level (x.word i).src

theorem next_level (h : Graded A level) (x : Point A) (i : Int) :
    levelAt level x (i+1)=0∨levelAt level x (i+1)=levelAt level x i+1 := by
  unfold levelAt
  simpa only [x.next i] using h (x.word i)

theorem prev_level (h : Graded A level) (x : Point A) (i : Int)
    (pos : 0<levelAt level x i) :
    levelAt level x i=levelAt level x (i-1)+1 := by
  have H := next_level level h x (i-1)
  rw [show i-1+1=i by omega] at H
  exact H.resolve_left (by omega)

theorem prev_many (h : Graded A level) (x : Point A) (i : Int) (j : Nat)
    (large : j≤levelAt level x i) :
    levelAt level x i=levelAt level x (i-j)+j := by
  induction j generalizing i with
  | zero=>simp
  | succ j ih=>
    have H := prev_level level h x i (by omega)
    have t := ih (i-1) (by omega)
    rw [H,t]
    rw [show i-1-(j:Int)=i-((j+1:Nat):Int) by omega]
    omega

theorem periodic_bounded (h : Graded A level) (x : Point A) (hx : Least x n) (i : Int) :
    levelAt level x i<n := by
  by_cases hb : levelAt level x i<n
  · exact hb
  exfalso
  have H := prev_many level h x i n (by omega)
  have he := congrArg (fun y : Point A=>y.word (i-n)) hx.2.1
  change x.word ((n:Int)+(i-n))=x.word (i-n) at he
  rw [show (n:Int)+(i-n)=i by omega] at he
  unfold levelAt at H
  rw [←he] at H
  have := hx.1
  omega

/-- Drop only reset arrows from levels >=K. All tick slots and
all other matrix entries retain exactly their original order. -/
def retain (K : Nat) (i j : Fin d) : Bool :=
  decide (level i<K∨level j≠0)

def truncate (A : Mat d d) (K : Nat) : Mat d d :=
  Signed.matrix fun i j=>if retain level K i j then mult A i j else 0

theorem trunc_count (A : Mat d d) (K : Nat) (i j : Fin d) :
    mult (truncate level A K) i j=((arrows A i j).filter (fun a=>retain level K a.src a.dst)).length := by
  rw [truncate,Signed.mult_matrix]
  cases he : retain level K i j
  · simp [arrows,List.filter_map,Function.comp_def,he]
    induction List.finRange (mult A i j) with
    | nil=>rfl
    | cons x l ih=>simp only [List.filter_cons,Bool.false_eq_true,if_false] ; exact ih
  · simp [arrows,List.filter_map,Function.comp_def,he]
    rw [List.filter_eq_self.mpr (fun _ _=>rfl),List.length_finRange]

def truncEmbedding (A : Mat d d) (K : Nat) : Embed (truncate level A K) A :=
  Classical.choose (submatrix
    (R:=truncate level A K) (U:=A) (fun a=>retain level K a.src a.dst) (trunc_count level A K))

theorem truncEmbedding_keep (A : Mat d d) (K : Nat) (a : Arrow A) :
    (truncEmbedding level A K).keep a=retain level K a.src a.dst :=
  congrFun (Classical.choose_spec (submatrix
    (R:=truncate level A K) (U:=A) (fun a=>retain level K a.src a.dst) (trunc_count level A K))) a

theorem trunc_active (h : Graded A level) (bound : n≤K) (x : Point A) (hx : Least x n) :
    (truncEmbedding level A K).active n x=true := by
  apply ((truncEmbedding level A K).active_iff hx).mpr
  intro i
  rw [truncEmbedding_keep,retain,decide_eq_true_eq]
  exact Or.inl (Nat.lt_of_lt_of_le (periodic_bounded level h x hx i) bound)

theorem trunc_representative (h : Graded A level) (bound : n≤K)
    (i : Fin (count (truncate level A K) n)) :
    (truncEmbedding level A K).point (representative (truncate level A K) n i)=
      representative A n (i.cast (Embed.inactive_count _ (trunc_active level h bound))) :=
  Embed.inactive_representative _ (trunc_active level h bound) i

variable {B : Mat d d}

theorem common_counts (hA : Graded A level) (hB : Graded B level)
    (eq : truncate level A K=truncate level B K) (bound : n≤K) :
    count A n=count B n := by
  rw [←Embed.inactive_count _ (trunc_active level hA bound),
    ←Embed.inactive_count _ (trunc_active level hB bound),eq]

/-! The reflected prefix uses the dual grading. This is the row
dimension convention on the physical graph, with high departures
rather than high resets. -/
def CoGraded (A : Mat d d) (level : Fin d→Nat) : Prop :=
  ∀ a : Arrow A,level a.src=0∨level a.src=level a.dst+1

theorem co_next (h : CoGraded A level) (x : Point A) (i : Int)
    (pos : 0<levelAt level x i) :
    levelAt level x i=levelAt level x (i+1)+1 := by
  have H := h (x.word i)
  unfold levelAt at *
  rw [x.next i] at H
  exact H.resolve_left (by omega)

theorem co_many (h : CoGraded A level) (x : Point A) (i : Int) (j : Nat)
    (large : j≤levelAt level x i) :
    levelAt level x i=levelAt level x (i+j)+j := by
  induction j generalizing i with
  | zero=>simp
  | succ j ih=>
    have H := co_next level h x i (by omega)
    have t := ih (i+1) (by omega)
    rw [H,t]
    rw [show i+1+(j:Int)=i+((j+1:Nat):Int) by omega]
    omega

theorem co_periodic_bounded (h : CoGraded A level) (x : Point A) (hx : Least x n) (i : Int) :
    levelAt level x i<n := by
  by_cases hb : levelAt level x i<n
  · exact hb
  exfalso
  have H := co_many level h x i n (by omega)
  have he := congrArg (fun y : Point A=>y.word i) hx.2.1
  change x.word ((n:Int)+i)=x.word i at he
  rw [Int.add_comm] at he
  unfold levelAt at H
  rw [he] at H
  have := hx.1
  omega

def coretain (K : Nat) (i j : Fin d) : Bool :=
  retain level K j i

def cotruncate (A : Mat d d) (K : Nat) : Mat d d :=
  Signed.matrix fun i j=>if coretain level K i j then mult A i j else 0

theorem cotrunc_count (A : Mat d d) (K : Nat) (i j : Fin d) :
    mult (cotruncate level A K) i j=((arrows A i j).filter (fun a=>coretain level K a.src a.dst)).length := by
  rw [cotruncate,Signed.mult_matrix]
  cases he : coretain level K i j
  · simp [arrows,List.filter_map,Function.comp_def,he]
    induction List.finRange (mult A i j) with
    | nil=>rfl
    | cons x l ih=>simp only [List.filter_cons,Bool.false_eq_true,if_false] ; exact ih
  · simp [arrows,List.filter_map,Function.comp_def,he]
    rw [List.filter_eq_self.mpr (fun _ _=>rfl),List.length_finRange]

def cotruncEmbedding (A : Mat d d) (K : Nat) : Embed (cotruncate level A K) A :=
  Classical.choose (submatrix
    (R:=cotruncate level A K) (U:=A) (fun a=>coretain level K a.src a.dst) (cotrunc_count level A K))

theorem cotruncEmbedding_keep (A : Mat d d) (K : Nat) (a : Arrow A) :
    (cotruncEmbedding level A K).keep a=coretain level K a.src a.dst :=
  congrFun (Classical.choose_spec (submatrix
    (R:=cotruncate level A K) (U:=A) (fun a=>coretain level K a.src a.dst) (cotrunc_count level A K))) a

theorem cotrunc_active (h : CoGraded A level) (bound : n≤K) (x : Point A) (hx : Least x n) :
    (cotruncEmbedding level A K).active n x=true := by
  apply ((cotruncEmbedding level A K).active_iff hx).mpr
  intro i
  rw [cotruncEmbedding_keep,coretain,retain,decide_eq_true_eq]
  have z := co_periodic_bounded level h x hx (i+1)
  unfold levelAt at z
  rw [←x.next i] at z
  exact Or.inl (Nat.lt_of_lt_of_le z bound)

theorem cotrunc_representative (h : CoGraded A level) (bound : n≤K)
    (i : Fin (count (cotruncate level A K) n)) :
    (cotruncEmbedding level A K).point (representative (cotruncate level A K) n i)=
      representative A n (i.cast (Embed.inactive_count _ (cotrunc_active level h bound))) :=
  Embed.inactive_representative _ (cotrunc_active level h bound) i

theorem co_common_counts (hA : CoGraded A level) (hB : CoGraded B level)
    (eq : cotruncate level A K=cotruncate level B K) (bound : n≤K) :
    count A n=count B n := by
  rw [←Embed.inactive_count _ (cotrunc_active level hA bound),
    ←Embed.inactive_count _ (cotrunc_active level hB bound),eq]

#print axioms co_periodic_bounded
#print axioms cotrunc_representative
#print axioms co_common_counts

#print axioms periodic_bounded
#print axioms trunc_representative
#print axioms common_counts
end
end SFTDimension.Signed.PrefixBasis
