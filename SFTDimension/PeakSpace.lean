import SFTDimension.PeakFinal

/-! A logarithmic-depth midpoint test for width-bounded SSE. The list
specifies the ranges of the quantifiers. Its streaming implementation
and bit costs are discussed in the accompanying note. -/
namespace SFTDimension.Peak
open ArithMixMod

private theorem flat_bound {α β : Type} (l : List α) (f : α → List β) (m : Nat)
    (h : ∀ a ∈ l, (f a).length ≤ m) : (l.flatMap f).length ≤ l.length * m := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (ih (fun b hb => h b (by simp [hb]))) (h a (by simp))

theorem catalog_size (w c : Nat) :
    (catalog w c).length ≤ (w+1)^2 * (c+1)^(w*w+w*w) := by
  rw [Nat.pow_two,Nat.mul_assoc]
  unfold catalog
  refine Nat.le_trans (flat_bound _ _ ((w+1)*(c+1)^(w*w+w*w)) ?_) (by simp)
  intro d hd
  refine Nat.le_trans (flat_bound _ _ ((c+1)^(w*w+w*w)) ?_) (by simp)
  intro e he
  have a := Nat.le_of_lt_succ (List.mem_range.mp hd)
  have b := Nat.le_of_lt_succ (List.mem_range.mp he)
  refine Nat.le_trans (flat_bound _ _ ((c+1)^(e*d)) ?_) ?_
  · intro R _
    simp [candidates_size]
  · rw [candidates_size,← Nat.pow_add]
    exact Nat.pow_le_pow_right (by omega) (Nat.add_le_add (Nat.mul_le_mul a b) (Nat.mul_le_mul b a))

def depth (w c : Nat) := (w.log2+1)*2 + (c.log2+1)*(w*w+w*w)

theorem catalog_depth (w c : Nat) : (catalog w c).length ≤ 2 ^ depth w c := by
  refine Nat.le_trans (catalog_size w c) ?_
  rw [depth,Nat.pow_add 2,Nat.pow_mul 2,Nat.pow_mul 2]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.lt_log2_self (n:=w)) _)
    (Nat.pow_le_pow_left (Nat.lt_log2_self (n:=c)) _)

private theorem split_walk {P : Node → Node → Prop} {x y : Node} {k : Nat}
    (a : Walk P x y k) (i : Nat) (le : i ≤ k) :
    ∃ z, Walk P x z i ∧ Walk P z y (k-i) := by
  induction i generalizing x k with
  | zero => exact ⟨_,.nil _,a⟩
  | succ i ih =>
    cases a with
    | nil => omega
    | cons h t =>
      obtain ⟨z,u,v⟩ := ih t (by omega)
      exact ⟨z,.cons h u,by simpa using v⟩

def midpoint (l : List Move) : Nat → Node → Node → Bool
  | 0,x,y => decide (x=y) || l.any fun t => decide (src t = x ∧ dst t = y)
  | h+1,x,y => (y :: l.map src).any fun z => midpoint l h x z && midpoint l h z y

theorem midpoint_iff (l : List Move) (h : Nat) (x y : Node) :
    midpoint l h x y = true ↔ ∃ k, k ≤ 2^h ∧ Walk (From l) x y k := by
  induction h generalizing x y with
  | zero =>
    simp only [midpoint,Bool.or_eq_true,decide_eq_true_iff,List.any_eq_true,Nat.pow_zero]
    constructor
    · rintro (rfl|p)
      · exact ⟨0,by omega,.nil _⟩
      · exact ⟨1,by omega,.cons p (.nil _)⟩
    · rintro ⟨k,hk,p⟩
      cases p with
      | nil => exact .inl rfl
      | cons t u =>
        cases u with
        | nil => exact .inr t
        | cons => omega
  | succ h ih =>
    rw [midpoint,List.any_eq_true,Nat.pow_succ]
    simp only [Bool.and_eq_true,ih]
    constructor
    · rintro ⟨z,_,⟨i,a,b⟩,j,c,d⟩
      exact ⟨i+j,by omega,b.append d⟩
    · rintro ⟨k,hk,p⟩
      by_cases small : k ≤ 2^h
      · exact ⟨y,by simp,⟨k,small,p⟩,0,Nat.zero_le _,.nil _⟩
      obtain ⟨z,a,b⟩ := split_walk p (2^h) (by omega)
      refine ⟨z,?_,⟨_,Nat.le_refl _,a⟩,k-2^h,by omega,b⟩
      have mem {j : Nat} (t : Walk (From l) z y j) (pos : 0 < j) : z ∈ l.map src := by
        cases t with
        | nil => omega
        | cons g _ =>
          obtain ⟨m,u,v,_⟩ := g
          exact List.mem_map.mpr ⟨m,u,v⟩
      exact List.mem_cons_of_mem _ (mem b (by omega))

def bisectWidth (x y : Node) (w : Nat) : Bool :=
  decide (x.n ≤ w ∧ y.n ≤ w) && midpoint (moves x w) (depth w (bound x.M w)) x y

theorem bisectWidth_iff {x y : Node} (a : Cyclic x.M) (b : Cyclic y.M) (w : Nat) :
    bisectWidth x y w = true ↔ ∃ k, Fits x y w k := by
  rw [bisectWidth,Bool.and_eq_true,decide_eq_true_iff,midpoint_iff]
  constructor
  · rintro ⟨⟨p,q⟩,k,_,s⟩
    exact ⟨k,(catalog_iff a b).mpr ⟨p,q,s⟩⟩
  · rintro ⟨k,h⟩
    obtain ⟨n,l,_,r⟩ := compress a b h
    exact ⟨⟨h.1,h.2.1⟩,n,Nat.le_trans l (catalog_depth _ _),((catalog_iff a b).mp r).2.2⟩

#print axioms bisectWidth_iff
end SFTDimension.Peak

