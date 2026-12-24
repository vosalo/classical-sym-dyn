import SFTDimension.Bridge

/-!
Downstream vertex sets along positive factorizations. Both diagonal
products are projections of the same chain, with zero padding kept
throughout. The reverse intertwiner respects the transported set too.
-/

namespace SFTDimension.BridgeTransport
open Bipartite

variable {d e f k l : Nat} {A : Mat d d} {B : Mat e e} {C : Mat f f}
variable {R : Mat d e} {S : Mat e d} {T : Mat e f} {U : Mat f e}
variable {p : Fin d → Bool} {q : Fin e → Bool} {r : Fin f → Bool}

def Carries (p : Fin d → Bool) (q : Fin e → Bool) (R : Mat d e) : Prop :=
  ∀ i j, p i = true → 0 < mult R i j → q j = true

def Closed (p : Fin d → Bool) (A : Mat d d) : Prop := Carries p p A

def project (p : Fin d → Bool) (c : Bool) : Mat d d where
  act x i := if p i = c then x i else 0
  add x y i := by split <;> simp
  pos x h i := by dsimp only; split; exact h i; exact Int.le_refl _

def mask (p : Fin d → Bool) (q : Fin e → Bool) (c : Bool) (R : Mat d e) : Mat d e :=
  ((project p c).thenM R).thenM (project q c)

theorem project_unit (p : Fin d → Bool) (c : Bool) (i : Fin d) :
    project p c (unitVec i) = if p i = c then unitVec i else fun _ => 0 := by
  funext j
  by_cases e : i = j
  · subst j
    by_cases h : p i = c <;> simp [project,h]
  · by_cases h : p i = c <;> simp [project,unitVec,e,h]

theorem mult_mask (p : Fin d → Bool) (q : Fin e → Bool) (c : Bool) (R : Mat d e) (i j) :
    mult (mask p q c R) i j = if p i = c ∧ q j = c then mult R i j else 0 := by
  change (if q j = c then R (project p c (unitVec i)) j else (0:Int)).toNat = _
  rw [project_unit]
  by_cases a : p i = c <;> by_cases b : q j = c <;> simp [a,b,mult]


theorem mult_ext {X Y : Mat d e} (h : ∀ i j, mult X i j = mult Y i j) : X = Y := by
  apply Mat.ext
  apply funext
  apply Mat.by_rows
  intro i
  funext j
  rw [← mult_cast,← mult_cast,h]

theorem then_pos {i : Fin d} {j : Fin e} {a : Fin f}
    (h : 0 < mult R i j) (g : 0 < mult T j a) : 0 < mult (R.thenM T) i a :=
  Nat.zero_lt_of_lt (pack (show R.thenM T = _ from rfl)
    ⟨⟨i,j,⟨0,h⟩⟩,⟨j,a,⟨0,g⟩⟩,rfl⟩).copy.isLt

theorem carries_id (p : Fin d → Bool) : Carries p p (Mat.id d) := by
  intro i j h g
  by_cases e : i = j
  · rwa [← e]
  · simp [mult,Mat.id,unitVec,e] at g

theorem Carries.thenM (h : Carries p q R) (g : Carries q r T) :
    Carries p r (R.thenM T) := by
  intro i j hi hj
  let a : Arrow (R.thenM T) := ⟨i,j,⟨0,hj⟩⟩
  let t := unpack (show R.thenM T = _ from rfl) a
  have l : t.left.src = i := (fields _ _).1
  have s : t.right.dst = j := (fields _ _).2
  rw [← l] at hi
  rw [← s]
  apply g _ _ _ (Nat.zero_lt_of_lt t.right.copy.isLt)
  rw [← t.ok]
  exact h _ _ hi (Nat.zero_lt_of_lt t.left.copy.isLt)


theorem Carries.mask_then (h : Carries p q R) (g : Carries q r T) (c : Bool) :
    (mask p q c R).thenM (mask q r c T) = mask p r c (R.thenM T) := by
  apply mult_ext
  intro i j
  rw [mul_sum, mult_mask, mul_sum]
  by_cases ends : p i = c ∧ r j = c
  · rw [if_pos ends]
    apply congrArg List.sum
    apply List.map_congr_left
    intro a _
    rw [mult_mask,mult_mask]
    by_cases mid : q a = c
    · rw [if_pos ⟨ends.1,mid⟩,if_pos ⟨mid,ends.2⟩]
    rw [if_neg (fun m => mid m.2),Nat.zero_mul]
    cases c with
    | true =>
      have z : mult R i a = 0 := Nat.eq_zero_of_not_pos fun ht => mid (h i a ends.1 ht)
      rw [z,Nat.zero_mul]
    | false =>
      have ma : q a = true := by cases e : q a <;> simp_all
      have z : mult T a j = 0 :=
        Nat.eq_zero_of_not_pos fun ht => Bool.false_ne_true (ends.2.symm.trans (g a j ma ht))
      rw [z,Nat.mul_zero]
  · rw [if_neg ends]
    induction List.finRange e with
    | nil => rfl
    | cons a l ih =>
      rw [List.map_cons,List.sum_cons,ih,mult_mask,mult_mask]
      split
      next h₁ => rw [if_neg (fun h₂ => ends ⟨h₁.1,h₂.2⟩),Nat.mul_zero]
      next => rw [Nat.zero_mul]

theorem compose_se (h : SE A B R S k) (g : SE B C T U l) :
    SE A C (R.thenM T) (U.thenM S) (k+l) where
  forward x := by simp only [Mat.thenM,h.forward,g.forward]
  backward y := by simp only [Mat.thenM,g.backward,h.backward]
  rs x := by
    change S (U (T (R x))) = _
    rw [g.rs,Dim.commute_pow S h.backward,h.rs,A.pow_add]
  sr y := by
    change T (R (S (U y))) = _
    rw [h.sr,Dim.commute_pow T g.forward,g.sr,Nat.add_comm,C.pow_add]


/-- The immediate image through the first factor is closed under the
other product. No condition on isolated or transient vertices is needed. -/
def push (p : Fin d → Bool) (R : Mat d e) (j : Fin e) : Bool :=
  decide (∃ i : Fin d, p i = true ∧ 0 < mult R i j)

theorem carries_push (p : Fin d → Bool) (R : Mat d e) : Carries p (push p R) R :=
  fun i _ hi h => decide_eq_true ⟨i,hi,h⟩

theorem carries_back (hp : Closed p (R.thenM S)) : Carries (push p R) p S := by
  intro j a h g
  obtain ⟨i,hi,hr⟩ := of_decide_eq_true h
  exact hp i a hi (then_pos hr g)

/-- Simultaneous restriction to both diagonal classes. In the empty
chain, the masked identity is itself the forward factor of an elementary
loop on the padded submatrix. -/
theorem transport (h : Product A B R) (p : Fin d → Bool) (hp : Closed p A) :
    ∃ q : Fin e → Bool, Closed q B ∧ Carries p q R ∧
      (∀ c, Product (mask p p c A) (mask q q c B) (mask p q c R)) ∧
      ∃ S k, SE A B R S k ∧ Carries q p S := by
  induction h with
  | @nil d A =>
    refine ⟨p,hp,carries_id p,?_,Mat.id d,0,?_,carries_id p⟩
    · intro c
      exact .edge (elementary_of_factors _ (mask p p c A)
        ((carries_id p).mask_then hp c) (Carries.mask_then hp (carries_id p) c))
    · exact ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩
  | @edge d e A B R S h =>
    have rs : R.thenM S = A := Mat.ext (funext h.rs)
    have sr : S.thenM R = B := Mat.ext (funext h.sr)
    have f := carries_push p R
    have g : Carries (push p R) p S := carries_back (by rwa [rs])
    refine ⟨push p R,by rw [← sr]; exact g.thenM f,f,?_,S,1,h,g⟩
    intro c
    exact .edge (elementary_of_factors _ (mask (push p R) p c S)
      (by rw [f.mask_then g,rs]) (by rw [g.mask_then f,sr]))
  | @append d e f A B C P Q _ _ ih jh =>
    obtain ⟨q,hq,fp,dp,S,k,a,sp⟩ := ih p hp
    obtain ⟨r,hr,fq,dq,U,l,b,sq⟩ := jh q hq
    refine ⟨r,hr,fp.thenM fq,?_,U.thenM S,k+l,compose_se a b,sq.thenM sp⟩
    intro c
    rw [← fp.mask_then fq]
    exact (dp c).append (dq c)

end SFTDimension.BridgeTransport

