import SFTDimension.Limit

/-! Ordered dimension isomorphisms and positive matrix representatives. -/
namespace SFTDimension
open Dim
variable {d e f : Nat} {A : Mat d d} {B : Mat e e} {C : Mat f f}

/-- A morphism of ordered dimension triples. -/
structure Morphism (u : Dim A → Dim B) : Prop where
  add : ∀ x y, u (x+y) = u x + u y
  neg : ∀ x, u (-x) = -u x
  zero : u 0 = 0
  pos : ∀ x, positive x → positive (u x)
  equiv : ∀ x, u (time A x) = time B (u x)

structure Iso (A : Mat d d) (B : Mat e e) where
  act : Dim A → Dim B
  inv : Dim B → Dim A
  forward : Morphism act
  backward : Morphism inv
  left : ∀ x, inv (act x) = x
  right : ∀ y, act (inv y) = y

/-- Delay k is the correction by inverse time, separate from the lag of an SSE. -/
def Represents (u : Dim A → Dim B) (R : Mat d e) (k : Nat) : Prop :=
  ∀ n x, u (stage A n x) = stage B (n+k) (R x)

variable {u : Dim A → Dim B} {v : Dim B → Dim C} {R : Mat d e} {S : Mat e f} {k l : Nat}

theorem Represents.comp (h : Represents u R k) (g : Represents v S l) :
    Represents (v ∘ u) (R.thenM S) (k+l) := by
  intro n x
  rw [Function.comp_apply,h,g,Nat.add_assoc]
  rfl

theorem Represents.pad (h : Represents u R k) (t : Nat) :
    Represents u (R.thenM (B.pow t)) (k+t) := by
  intro n x
  rw [h,← Nat.add_assoc]
  exact (stage_move _ _ _).symm

theorem Represents.morphism (h : Represents u R k) : Morphism u where
  add x y := by
    obtain ⟨i,p,q,rfl,rfl⟩ := same_stage x y
    rw [← stage_add,h,h,h,show R (fun j => p j + q j) = _ from funext (R.add p q),stage_add]
  neg x := by
    obtain ⟨i,p,rfl⟩ := stage_surj x
    rw [← stage_neg,h,h,show R (fun j => -p j) = _ from funext (R.neg p),stage_neg]
  zero := by simpa using h 0 (fun _ => 0)
  pos x hx := by
    obtain ⟨n,hn⟩ := pos_surj x hx
    obtain ⟨p,hp,rfl⟩ := hn n (Nat.le_refl n)
    rw [h]
    exact stage_pos _ (R.pos _ hp)
  equiv x := by
    have hd (z) : u (delay z) = delay (u z) := by
      obtain ⟨n,p,rfl⟩ := stage_surj z
      rw [delay_stage,h,h,delay_stage,Nat.add_right_comm]
    rw [← time_delay (u (time A x)),← hd,delay_time]

theorem Morphism.delay_eq (h : Morphism u) (x) : u (delay x) = delay (u x) := by
  rw [← delay_time (u (delay x)),← h.equiv,time_delay]

theorem Morphism.uniform_stage (h : Morphism u) : ∃ k R, Represents u R k := by
  have basis (i : Fin d) : ∃ n, ∀ k ≥ n, ∃ w, Pos w ∧ stage B k w = u (stage A 0 (unitVec i)) :=
    pos_surj _ (h.pos _ (stage_pos _ (fun j => by unfold unitVec; split <;> omega)))
  obtain ⟨k,hk⟩ := uniform_fin basis
  let row := fun i => Classical.choose (hk k (Nat.le_refl k) i)
  have spec (i) : Pos (row i) ∧ stage B k (row i) = u (stage A 0 (unitVec i)) :=
    Classical.choose_spec (hk k (Nat.le_refl k) i)
  let R := Mat.fromRows row (fun i => (spec i).1)
  have base : ∀ x, u (stage A 0 x) = stage B k (R x) := by
    apply vec_ind
    · simp [h.zero]
    · intro i
      unfold R
      rw [Mat.fromRows_unit,(spec i).2]
    · intro x y hx hy
      rw [stage_add,h.add,hx,hy,show R (fun i => x i + y i) = _ from funext (R.add x y),stage_add]
    · intro x hx
      rw [stage_neg,h.neg,hx,show R (fun i => -x i) = _ from funext (R.neg x),stage_neg]
  refine ⟨k,R,fun n x => ?_⟩
  induction n with
  | zero => simpa using base x
  | succ n ih =>
    rw [← delay_stage,h.delay_eq,ih,delay_stage,Nat.add_right_comm]

/-- Equality in the limit becomes literal equality at all sufficiently late
common stages. This is uniform in the whole integer vector. -/
theorem align {P Q : Mat d e}
    (h : ∀ x, stage B k (P x) = stage B l (Q x)) :
    ∃ t, ∀ n ≥ t, ∀ x, B.pow (n-k) (P x) = B.pow (n-l) (Q x) := by
  obtain ⟨t,ht⟩ := uniform_fin (fun i => eq_stage.mp (h (unitVec i)))
  exact ⟨t,fun n hn => Mat.by_rows (R := P.thenM (B.pow (n-k)))
       (S := Q.thenM (B.pow (n-l))) (ht n hn)⟩

theorem Morphism.intertwiner (h : Morphism u) :
    ∃ k R, Represents u R k ∧ ∀ x, R (A x) = B (R x) := by
  obtain ⟨k,R,g⟩ := h.uniform_stage
  have p (x) : stage B (0+k) (R (A x)) = stage B (0+k) (B (R x)) := by
    rw [← g, ← time_stage,h.equiv,g,time_stage]
  obtain ⟨t,ht⟩ := align (P := A.thenM R) (Q := R.thenM B) p
  refine ⟨_,_,g.pad (t-(0+k)),fun x => ?_⟩
  exact (ht t (Nat.le_refl _) x).trans (B.pow_turn _ (R x))

/-- The four matrix equations of ordinary shift equivalence. -/
structure SE (A : Mat d d) (B : Mat e e) (R : Mat d e) (S : Mat e d) (lag : Nat) : Prop where
  forward : ∀ x, R (A x) = B (R x)
  backward : ∀ y, S (B y) = A (S y)
  rs : ∀ x, S (R x) = A.pow lag x
  sr : ∀ y, R (S y) = B.pow lag y

theorem eventual_power {T : Mat d d} (h : Represents (@id (Dim A)) T k) :
    ∃ t, ∀ n ≥ t, ∀ x, A.pow n (T x) = A.pow (k+n) x := by
  have g (x) : stage A k (T x) = stage A 0 (Mat.id d x) := by
    simpa [Mat.id] using (h 0 x).symm
  obtain ⟨t,ht⟩ := align g
  refine ⟨t,fun n hn x => ?_⟩
  simpa [Mat.id] using ht (k+n) (by omega) x

/-- Every *specified* ordered dimension isomorphism has nonnegative
SE data. Both prescribed maps are recovered with their own time corrections.
No injectivity hypothesis on the adjacency matrices is required. -/
theorem Iso.shift_equivalence (U : Iso A B) :
    ∃ k l R S, Represents U.act R k ∧ Represents U.inv S l ∧ SE A B R S (k+l) := by
  obtain ⟨k,R,r,hr⟩ := U.forward.intertwiner
  obtain ⟨l,S,s,hs⟩ := U.backward.intertwiner
  have h := r.comp s
  rw [show U.inv ∘ U.act = id from funext U.left] at h
  have g := s.comp r
  rw [show U.act ∘ U.inv = id from funext U.right] at g
  obtain ⟨p,hp⟩ := eventual_power h
  obtain ⟨q,hq⟩ := eventual_power g
  let t := p+q
  refine ⟨_,_,_,_,r.pad t,s,?_,hs,?_,?_⟩
  · intro x
    change B.pow t (R (A x)) = B (B.pow t (R x))
    rw [hr,Mat.pow_turn]
  · intro x
    change S (B.pow t (R x)) = _
    rw [commute_pow S hs, Nat.add_right_comm]
    exact hp t (by unfold t; omega) x
  · intro y
    rw [show k+t+l=l+k+t by omega]
    exact hq t (by unfold t; omega) y

/-- Apply the inverse of time k times. -/
def late {A : Mat d d} : Nat → Dim A → Dim A
  | 0 => id
  | n+1 => delay ∘ late n

theorem late_stage (n k : Nat) (x : Vec d) :
    late n (stage A k x) = stage A (k+n) x := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [late,Function.comp_apply,ih,delay_stage,Nat.add_succ]

theorem map_rep (R : Mat d e) (h : ∀ x, R (A x) = B (R x)) (k : Nat) :
    Represents (late k ∘ map R h) R k := by
  intro n x
  rw [Function.comp_apply,map_stage,late_stage]

def SE.iso {T : Mat e d} (h : SE A B R T (k+l)) : Iso A B where
  act := late k ∘ map R h.forward
  inv := late l ∘ map T h.backward
  forward := (map_rep R h.forward k).morphism
  backward := (map_rep T h.backward l).morphism
  left x := by
    obtain ⟨n,x,rfl⟩ := stage_surj x
    simp only [Function.comp_apply,map_stage,late_stage,h.rs,Nat.add_assoc,stage_move]
  right y := by
    obtain ⟨n,y,rfl⟩ := stage_surj y
    simp only [Function.comp_apply,map_stage,late_stage,h.sr,Nat.add_assoc]
    rw [Nat.add_comm l k,stage_move]

end SFTDimension
