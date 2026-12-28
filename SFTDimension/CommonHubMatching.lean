import SFTDimension.ReturnRenewal

/-! Common based and first-return counts from a rectangular intertwiner.
The second presentation is the reflection of a suffix-reset graph on
the transposed second matrix. Reversal of the reset graph is essential:
it produces an initial-word marker on the original second shift. -/
namespace SFTDimension.CommonHubMatching
open Bipartite CommonHubCount ReturnRenewal
variable {d e f : Nat} {A : Mat d d} {B : Mat e e} {R : Mat d e}

def tr (M : Mat d e) : Mat e d :=
  Mat.fromRows (fun i j => M (unitVec j) i)
    (fun i j => M.pos _ (by intro a; unfold unitVec; split <;> simp) i)

theorem mult_tr (M : Mat d e) (i : Fin e) (j : Fin d) : mult (tr M) i j=mult M j i := by
  unfold tr mult
  rw [Mat.fromRows_unit]

theorem matrix_ext {M N : Mat d e} (h : ∀ i j, mult M i j=mult N i j) : M=N := by
  apply Mat.ext
  apply funext
  apply Mat.by_rows
  intro i
  funext j
  rw [←mult_cast,←mult_cast,h]

theorem tr_tr (M : Mat d e) : tr (tr M)=M :=
  matrix_ext (fun i j => (mult_tr (tr M) i j).trans (mult_tr M j i))

theorem tr_mul (X : Mat d e) (Y : Mat e f) :
    tr (X.thenM Y)=(tr Y).thenM (tr X) := by
  apply matrix_ext
  intro i j
  rw [mult_tr,mul_sum,mul_sum]
  congr 1
  apply List.map_congr_left
  intro k hk
  rw [mult_tr,mult_tr,Nat.mul_comm]

theorem tr_id (d : Nat) : tr (Mat.id d)=Mat.id d := by
  apply matrix_ext
  intro i j
  rw [mult_tr]
  unfold mult Mat.id unitVec
  by_cases h : i=j
  · subst j; rfl
  · simp [h,Ne.symm h]

theorem tr_pow (M : Mat d d) (n : Nat) : tr (M.pow n)=(tr M).pow n := by
  induction n with
  | zero => exact tr_id d
  | succ n ih =>
    change tr ((M.pow n).thenM M)=_
    rw [tr_mul,ih]
    apply Mat.ext
    apply funext
    exact (tr M).pow_turn n

theorem intertwine_pow (h : A.thenM R=R.thenM B) (n : Nat) :
    (A.pow n).thenM R=R.thenM (B.pow n) := by
  have act (x : Vec d) : R (A x)=B (R x) := congrArg (fun M : Mat d e => M x) h
  apply Mat.ext
  funext x
  change R (A.pow n x)=B.pow n (R x)
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Mat.pow_succ,act,ih,Mat.pow_succ]

theorem matching_entry (h : A.thenM R=R.thenM B) (n : Nat) (i : Fin d) (j : Fin e) :
    mult ((A.pow n).thenM R) i j=mult (((tr B).pow n).thenM (tr R)) j i := by
  rw [intertwine_pow h n,←tr_pow,←tr_mul,mult_tr]

namespace Graph
variable (G : ReturnRenewal.Graph)

def reverse : ReturnRenewal.Graph :=
  ⟨G.Vertex,G.Label,fun v a w => G.step w a v,G.hub⟩

theorem reverse_reverse : reverse (reverse G)=G := by cases G; rfl

variable {G} {n : Nat}

def reverseLoop (p : Loop G n) : Loop (reverse G) n where
  vertex i := p.vertex ⟨n-i.val,by omega⟩
  word i := p.word ⟨n-1-i.val,by omega⟩
  start := by
    have e : (⟨n-(0 : Fin (n+1)).val,by omega⟩ : Fin (n+1))=⟨n,by omega⟩ := Fin.ext (by change n-0=n; omega)
    rw [e]; exact p.stop
  stop := by
    have e : (⟨n-(⟨n,by omega⟩ : Fin (n+1)).val,by omega⟩ : Fin (n+1))=0 := Fin.ext (by change n-n=0; omega)
    rw [e]; exact p.start
  next i := by
    change G.step (p.vertex ⟨n-(i.val+1),by omega⟩) (p.word ⟨n-1-i.val,by omega⟩) (p.vertex ⟨n-i.val,by omega⟩)
    have e1 : (⟨n-(i.val+1),by omega⟩ : Fin (n+1))=⟨n-1-i.val,by omega⟩ := Fin.ext (by change n-(i.val+1)=n-1-i.val; omega)
    have e2 : (⟨n-i.val,by omega⟩ : Fin (n+1))=⟨(n-1-i.val)+1,by omega⟩ := Fin.ext (by change n-i.val=(n-1-i.val)+1; have := i.isLt; omega)
    rw [e1,e2]
    exact p.next ⟨n-1-i.val,by omega⟩

theorem reverseLoop_inj : Function.Injective (reverseLoop (G:=G) (n:=n)) := by
  intro p q eq
  apply Loop.ext
  · intro j
    have h := congrArg (fun w : Loop (reverse G) n => w.vertex ⟨n-j.val,by omega⟩) eq
    change p.vertex ⟨n-(n-j.val),by omega⟩=q.vertex ⟨n-(n-j.val),by omega⟩ at h
    have e : (⟨n-(n-j.val),by omega⟩ : Fin (n+1))=j := Fin.ext (by change n-(n-j.val)=j.val; have := j.isLt; omega)
    rwa [e] at h
  · intro j
    have h := congrArg (fun w : Loop (reverse G) n => w.word ⟨n-1-j.val,by omega⟩) eq
    change p.word ⟨n-1-(n-1-j.val),by omega⟩=q.word ⟨n-1-(n-1-j.val),by omega⟩ at h
    have e : (⟨n-1-(n-1-j.val),by omega⟩ : Fin n)=j := Fin.ext (by change n-1-(n-1-j.val)=j.val; have := j.isLt; omega)
    rwa [e] at h

theorem reverseLoop_surj : Function.Surjective (reverseLoop (G:=G) (n:=n)) := by
  cases G
  intro p
  let q := reverseLoop p
  -- reversal of the reversed graph restores the original labelled graph
  refine ⟨q,?_⟩
  apply Loop.ext
  · intro j
    change p.vertex ⟨n-(n-j.val),by omega⟩=p.vertex j
    congr 1; apply Fin.ext; change n-(n-j.val)=j.val; have := j.isLt; omega
  · intro j
    change p.word ⟨n-1-(n-1-j.val),by omega⟩=p.word j
    congr 1; apply Fin.ext; change n-1-(n-1-j.val)=j.val; have := j.isLt; omega

theorem reverse_card (h : Card (Loop G n) m) : Card (Loop (reverse G) n) m :=
  Card.transport h reverseLoop reverseLoop_inj reverseLoop_surj

end Graph

open SuffixMatchReset
variable {H : Nat} {j : Fin e}

/-- Two genuine reset graphs (the second reflected back to original
time) have identical based counts under the rectangular intertwining
identity. For the first marker we use terminal words, for the second
we equivalently use initial words by reversing all named arrows. -/
theorem common_based (h : A.thenM R=R.thenM B)
    (F : TerminalFamily A R j H)
    (K : TerminalFamily (tr B) (tr R) F.pivot.dst H)
    (cross : K.pivot.dst=j) :
    ∃ b : Nat → Nat,
      (∀ n, Card (Loop (resetGraph F.spec) n) (b n)) ∧
      (∀ n, Card (Loop (Graph.reverse (resetGraph K.spec)) n) (b n)) := by
  refine ⟨Terminal.baseCount F,Terminal.base_card F,?_⟩
  intro n
  have hc := Terminal.base_card K n
  have e : Terminal.baseCount F n=Terminal.baseCount K n := by
    unfold Terminal.baseCount
    split <;> try rfl
    split <;> try rfl
    rw [cross,matching_entry h]
  rw [e]
  exact Graph.reverse_card hc

/-- Exact first-return equality, simultaneously for all lengths.
This is a finite-path theorem for the actual reset-state graphs,
not an assertion that the full shifts are conjugate. -/
theorem common_returns (h : A.thenM R=R.thenM B)
    (F : TerminalFamily A R j H)
    (K : TerminalFamily (tr B) (tr R) F.pivot.dst H)
    (cross : K.pivot.dst=j) :
    ∃ b f : Nat → Nat,
      (∀ n, Card (Loop (resetGraph F.spec) n) (b n)) ∧
      (∀ n, Card (Loop (Graph.reverse (resetGraph K.spec)) n) (b n)) ∧
      (∀ n, Card (First (resetGraph F.spec) n) (f n)) ∧
      (∀ n, Card (First (Graph.reverse (resetGraph K.spec)) n) (f n)) := by
  obtain ⟨b,a,c⟩ := common_based h F K cross
  obtain ⟨f,fa⟩ := first_sizes b a
  obtain ⟨g,gc⟩ := first_sizes b c
  have e := first_equal b f g a c fa gc
  exact ⟨b,f,a,c,fa,fun n => (e n).symm ▸ gc n⟩

end SFTDimension.CommonHubMatching
