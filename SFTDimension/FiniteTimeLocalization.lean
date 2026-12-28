import SFTDimension.BetweenLattices

/-!
For finite torsion in ordinary lattice quotients, inverting time is
exactly passing to the stabilized image of time. These results also
give an explicit finite length cutoff independent of the order of the
eventual permutation.

The list in the statements is a complete enumeration; it need not be
duplicate-free. No finite group or matrix search is performed here.
-/
namespace SFTDimension.FiniteTimeLocalization
open BetweenLattices
variable {X : Type}

/-- Bounded repetition in a list of length n: the n+1 terms indexed
from zero through n cannot all be distinct. -/
theorem repeats_bounded (l : List X) (p : Nat → X) (all : ∀ i, i ≤ l.length → p i ∈ l) :
    ∃ i j, i < j ∧ j ≤ l.length ∧ p i = p j := by
  induction l generalizing p with
  | nil => exact False.elim (List.not_mem_nil (a:=p 0) (all 0 (by simp)))
  | cons a l ih =>
    classical
    by_cases h : ∃ k, k ≤ l.length+1 ∧ p k = a
    · obtain ⟨k,hk,eq⟩ := h
      by_cases h' : ∃ m, m ≤ l.length+1 ∧ m ≠ k ∧ p m = a
      · obtain ⟨m,hm,ne,em⟩ := h'
        by_cases le : k < m
        · exact ⟨k,m,le,hm,eq.trans em.symm⟩
        · exact ⟨m,k,by omega,hk,em.trans eq.symm⟩
      let skip (i : Nat) : Nat := if i < k then i else i+1
      have lim (i : Nat) (hi : i ≤ l.length) : skip i ≤ l.length+1 := by
        unfold skip; split <;> omega
      have ne (i : Nat) : skip i ≠ k := by unfold skip; split <;> omega
      have inc {i j : Nat} (lt : i < j) : skip i < skip j := by
        unfold skip; split <;> split <;> omega
      have ain (i : Nat) (hi : i ≤ l.length) : p (skip i) ∈ l := by
        exact (List.mem_cons.mp (all _ (lim _ hi))).resolve_left
          (fun e => h' ⟨_,lim _ hi,ne _,e⟩)
      obtain ⟨i,j,lt,hj,e⟩ := ih (fun i => p (skip i)) ain
      exact ⟨skip i,skip j,inc lt,lim j hj,e⟩
    · obtain ⟨i,j,lt,hj,e⟩ := ih p (fun n hn =>
        (List.mem_cons.mp (all n (by simp; omega))).resolve_left (fun e => h ⟨n,by omega,e⟩))
      exact ⟨i,j,lt,by simp; omega,e⟩

def Image (f : X → X) (n : Nat) (y : X) : Prop := ∃ x, iter f n x = y

theorem periodic_tail (l : List X) (all : ∀ x : X, x ∈ l)
    (f : X → X) (x : X) : ∃ r : Nat, 0 < r ∧
      ∀ n, l.length ≤ n → iter f (n+r) x = iter f n x := by
  obtain ⟨i,j,ij,jl,e⟩ := repeats_bounded l (fun i => iter f i x) (fun _ _ => all _)
  let r := j-i
  have er : iter f (i+r) x = iter f i x := by rw [show i+r=j by unfold r; omega,e]
  refine ⟨r,by unfold r; omega,?_⟩
  intro n hn
  have h := congrArg (iter f (n-i)) er
  rw [←iter_add,←iter_add] at h
  rw [show i+r+(n-i)=n+r by omega,show i+(n-i)=n by omega] at h
  exact h

theorem image_step (f : X → X) (n : Nat) {y : X} (h : Image f (n+1) y) :
    Image f n y := by
  obtain ⟨x, e⟩ := h
  exact ⟨f x,(show iter f n (f x)=iter f (n+1) x by rw [turn]; rfl).trans e⟩

theorem image_mono (f : X → X) {n m : Nat} (le : n ≤ m) {y : X}
    (h : Image f m y) : Image f n y := by
  induction le with
  | refl => exact h
  | step h' ih => exact ih (image_step f _ h)

theorem image_stable (l : List X) (all : ∀ x : X, x ∈ l) (f : X → X) (n : Nat)
    (hn : l.length ≤ n) : Image f (n+1) = Image f n := by
  funext y
  apply propext
  refine ⟨image_step f n,?_⟩
  rintro ⟨x,e⟩
  obtain ⟨r,pos,per⟩ := periodic_tail l all f x
  refine ⟨iter f (r-1) x,?_⟩
  rw [←iter_add,show r-1+(n+1)=n+r by omega,per n hn,e]

/-- Every point of the stabilized image has a finite positive period. -/
theorem image_periodic (l : List X) (all : ∀ x : X, x ∈ l)
    (f : X → X) {y : X} (h : Image f l.length y) :
    ∃ r : Nat, 0 < r ∧ iter f r y = y := by
  obtain ⟨x,rfl⟩ := h
  obtain ⟨r,pos,per⟩ := periodic_tail l all f x
  exact ⟨r,pos,by rw [←iter_add,per _ (by omega)]⟩

/-- Time restricts to a permutation of the stabilized image. -/
theorem perm_image (l : List X) (all : ∀ x : X, x ∈ l) (f : X → X) :
    (∀ x y, Image f l.length x → Image f l.length y → f x = f y → x = y) ∧
    (∀ y, Image f l.length y → ∃ x, Image f l.length x ∧ f x = y) := by
  constructor
  · intro x y hx hy e
    obtain ⟨r,hr,rx⟩ := image_periodic l all f hx
    obtain ⟨s,hs,sy⟩ := image_periodic l all f hy
    have mulPeriod (x : X) (r : Nat) (rx : iter f r x = x) (s : Nat) : iter f (r*s) x = x := by
      induction s with
      | zero => rfl
      | succ s ih => rw [Nat.mul_succ,iter_add,ih,rx]
    have eq := congrArg (iter f (r*s-1)) e
    change iter f (r*s-1) (f x) = iter f (r*s-1) (f y) at eq
    rw [turn,turn] at eq
    change iter f (r*s-1+1) x = iter f (r*s-1+1) y at eq
    rw [show r*s-1+1=r*s by have := Nat.mul_pos hr hs; omega,mulPeriod x r rx s,Nat.mul_comm r s,mulPeriod y s sy r] at eq
    exact eq
  · intro y hy
    obtain ⟨x,e⟩ := (show Image f (l.length+1) y by rw [image_stable l all f _ (by omega)]; exact hy)
    exact ⟨iter f l.length x,⟨x,rfl⟩,e⟩

/-- The direct limit of a finite group under multiplication by time
is zero exactly when time to the power of the group's cardinality
annihilates every element. The left side is the elementwise criterion
for vanishing in that direct limit. This lemma needs only a
distinguished fixed zero of a finite set. -/
theorem vanish_iff (l : List X) (all : ∀ x : X, x ∈ l) (f : X → X)
    (z : X) (fixed : f z = z) :
    (∀ x, ∃ n, iter f n x = z) ↔ ∀ x, iter f l.length x = z := by
  have fz (n : Nat) : iter f n z = z := by
    induction n with
    | zero => rfl
    | succ n ih => rw [iter,ih,fixed]
  constructor
  · intro h x
    let y := iter f l.length x
    have hy : Image f l.length y := ⟨x,rfl⟩
    have hz : Image f l.length z := ⟨z,fz _⟩
    obtain ⟨n,e⟩ := h y
    have injpow (x y : X) (hx : Image f l.length x) (hy : Image f l.length y)
        (n : Nat) (e : iter f n x = iter f n y) : x = y := by
      induction n with
      | zero => exact e
      | succ n ih =>
        apply ih
        apply (perm_image l all f).1 _ _ ?_ ?_ e
        · obtain ⟨a,rfl⟩ := hx
          exact ⟨iter f n a,by rw [←iter_add,←iter_add,Nat.add_comm n]⟩
        · obtain ⟨a,rfl⟩ := hy
          exact ⟨iter f n a,by rw [←iter_add,←iter_add,Nat.add_comm n]⟩
    exact injpow y z hy hz n (e.trans (fz n).symm)
  · intro h x
    exact ⟨l.length,h x⟩


/-- Explicit Boolean test of finite torsion vanishing from the ordinary
finite abelian-group representation supplied by integer lattice algebra. -/
def zeroTest [BEq X] (l : List X) (f : X → X) (z : X) : Bool :=
  l.all (fun x => iter f l.length x == z)

theorem zeroTest_correct [BEq X] [LawfulBEq X] (l : List X) (all : ∀ x : X, x ∈ l)
    (f : X → X) (z : X) (fixed : f z = z) :
    zeroTest l f z = true ↔ ∀ x, ∃ n, iter f n x = z := by
  rw [vanish_iff l all f z fixed]
  simp only [zeroTest,List.all_eq_true,beq_iff_eq]
  exact ⟨fun h x => h x (all x),fun h x _ => h x⟩

theorem image_iter_injective (l : List X) (all : ∀ x : X, x ∈ l) (f : X → X)
    (n : Nat) {x y : X} (hx : Image f l.length x) (hy : Image f l.length y)
    (e : iter f n x = iter f n y) : x = y := by
  induction n with
  | zero => exact e
  | succ n ih =>
    apply ih
    apply (perm_image l all f).1 _ _ ?_ ?_ e
    · obtain ⟨a,rfl⟩ := hx
      exact ⟨iter f n a,by rw [←iter_add,←iter_add,Nat.add_comm n]⟩
    · obtain ⟨a,rfl⟩ := hy
      exact ⟨iter f n a,by rw [←iter_add,←iter_add,Nat.add_comm n]⟩

theorem image_iter_surjective (l : List X) (all : ∀ x : X, x ∈ l) (f : X → X)
    (n : Nat) {y : X} (hy : Image f l.length y) :
    ∃ x, Image f l.length x ∧ iter f n x = y := by
  induction n generalizing y with
  | zero => exact ⟨y,hy,rfl⟩
  | succ n ih =>
    obtain ⟨z,hz,ez⟩ := (perm_image l all f).2 y hy
    obtain ⟨x,hx,ex⟩ := ih hz
    exact ⟨x,hx,by rw [iter,ex,ez]⟩

/-- Two representatives in the algebraic direct limit. This definition
does not suppose time is injective on the original finite group. -/
def StageEq (f : X → X) (i : Nat) (x : X) (j : Nat) (y : X) : Prop :=
  ∃ k, i ≤ k ∧ j ≤ k ∧ iter f (k-i) x = iter f (k-j) y

theorem StageEq.later (f : X → X) {i j k : Nat} {x y : X}
    (hi : i ≤ k) (hj : j ≤ k)
    (e : iter f (k-i) x = iter f (k-j) y) (m : Nat) (hm : k ≤ m) :
    iter f (m-i) x = iter f (m-j) y := by
  have he := congrArg (iter f (m-k)) e
  rw [←iter_add,←iter_add,show k-i+(m-k)=m-i by omega,show k-j+(m-k)=m-j by omega] at he
  exact he

theorem StageEq.trans {f : X → X} {i j k : Nat} {x y z : X}
    (h : StageEq f i x j y) (g : StageEq f j y k z) :
    StageEq f i x k z := by
  obtain ⟨n,ni,nj,en⟩ := h
  obtain ⟨m,mj,mk,em⟩ := g
  exact ⟨max n m,by omega,by omega,
    (StageEq.later f ni nj en _ (by omega)).trans (StageEq.later f mj mk em _ (by omega))⟩

/-- Every stage representative is equivalent to exactly one stabilized
image element represented at time zero. Existence computes a candidate
by applying a sufficiently large power and then the inverse permutation
on the finite image. Uniqueness is actual equality in the finite set. -/
theorem stage_normal_form (l : List X) (all : ∀ x : X, x ∈ l) (f : X → X)
    (i : Nat) (x : X) :
    ∃ y, Image f l.length y ∧ StageEq f i x 0 y ∧
      ∀ z, Image f l.length z → StageEq f i x 0 z → z = y := by
  have hx : Image f l.length (iter f l.length x) := ⟨x,rfl⟩
  obtain ⟨y,hy,ey⟩ := image_iter_surjective l all f (l.length+i) hx
  have e : StageEq f i x 0 y := ⟨l.length+i,by omega,by omega,by
    rw [show l.length+i-i=l.length by omega,Nat.sub_zero,ey]⟩
  refine ⟨y,hy,e,?_⟩
  intro z hz h
  have e' : StageEq f 0 z i x := by
    obtain ⟨k,hi,hj,he⟩ := h
    exact ⟨k,hj,hi,he.symm⟩
  obtain ⟨k,_,_,eq⟩ := e'.trans e
  exact image_iter_injective l all f (k-0) hz hy eq

end SFTDimension.FiniteTimeLocalization
