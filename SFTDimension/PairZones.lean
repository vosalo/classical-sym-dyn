import SFTDimension.TotalBounds

/-! Restrict a paired product to specified incoming and outgoing sets at
both endpoints. Intermediate vertices may be supported from either side. -/
namespace SFTDimension.ExactPair
open ArithMixDescent Bipartite BridgeTransport MultiBridgeImage

variable {d e f k m n : Nat} {A : Mat d d} {B : Mat e e} {C : Mat f f}
  {R : Mat d e} {S : Mat e d} {X : Zone d} {Y : Zone e}

theorem trivial_pair (w : PairedProduct A B R S k) (h : k = 0) :
    d = e ∧ HEq A B ∧ HEq R (Mat.id d) ∧ HEq S (Mat.id d) := by
  induction w with
  | nil => exact ⟨rfl,HEq.rfl,HEq.rfl,HEq.rfl⟩
  | edge => contradiction
  | @append d e f A B C P Q U V m n _ _ i j =>
    obtain ⟨rfl,t,u,v⟩ := i (by omega)
    obtain ⟨rfl,w,x,y⟩ := j (by omega)
    obtain rfl := eq_of_heq t
    obtain rfl := eq_of_heq w
    rw [eq_of_heq u,eq_of_heq v,eq_of_heq x,eq_of_heq y]
    exact ⟨rfl,HEq.rfl,HEq.rfl,HEq.rfl⟩

private theorem links_pow (h : Links X X A) (n : Nat) : Links X X (A.pow n) := by
  induction n with
  | zero =>
    intro i j ht
    have e : i = j := by
      by_cases eq : i = j
      · exact eq
      · simp [Mat.pow,Mat.id,mult,unitVec,eq] at ht
    subst j
    exact ⟨id,id⟩
  | succ n ih => exact ih.mul h

theorem next_links (a : Links X X A) (w : SE A B R S k) :
    Links (next X R S) (next X R S) B := by
  have fw : R.thenM B = A.thenM R := Mat.ext (funext fun x => (w.forward x).symm)
  have bw : B.thenM S = S.thenM A := Mat.ext (funext w.backward)
  intro i j pos
  constructor
  · rintro ⟨t,h,g⟩
    have u := then_pos g pos
    rw [fw] at u
    obtain ⟨l,p,q⟩ := split_pos u
    exact ⟨l,(a _ _ p).1 h,q⟩
  · rintro ⟨t,h,g⟩
    have u := then_pos pos g
    rw [bw] at u
    obtain ⟨l,p,q⟩ := split_pos u
    exact ⟨l,(a _ _ q).2 h,p⟩

def both (X Y : Zone d) : Zone d where
  src i := X.src i ∨ Y.src i
  dst i := X.dst i ∨ Y.dst i

theorem both_links {L M : Zone d} (a : Links L L A) (b : Links M M A) :
    Links (both L M) (both L M) A := by
  intro i j pos
  exact ⟨Or.imp (a _ _ pos).1 (b _ _ pos).1,Or.imp (a _ _ pos).2 (b _ _ pos).2⟩

theorem middle {U : Mat d f} {V : Mat f d} {G : Mat f e} {H : Mat e f}
    (l : SE A C U V m) (t : SE C B G H n)
    (a : Links X X A) (b : Links Y Y B) (r : Links X Y (U.thenM G))
    (s : Links Y X (H.thenM V)) :
    ∃ Z : Zone f, Links Z Z C ∧ Links X Z U ∧ Links Z X V ∧ Links Z Y G ∧ Links Y Z H := by
  let Z := both (next X U V) (next Y H G)
  have c : Links Z Z C := both_links (next_links a l) (next_links b t.flip)
  have left := links (X:=X) (R:=U) (S:=V) (by
    rw [show U.thenM V = A.pow m from Mat.ext (funext l.rs)]
    exact links_pow a _)
  have right := links (X:=Y) (R:=H) (S:=G) (by
    rw [show H.thenM G = B.pow n from Mat.ext (funext t.sr)]
    exact links_pow b _)
  have u : Links X Z U := by
    intro i j t
    refine ⟨fun h => Or.inl ((left.1 i j t).1 h),?_⟩
    rintro (h|⟨l,h,g⟩)
    · exact (left.1 i j t).2 h
    · exact (r _ _ (then_pos t g)).2 h
  have v : Links Z X V := by
    intro i j t
    refine ⟨?_,fun h => Or.inl ((left.2 i j t).2 h)⟩
    rintro (h|⟨l,h,g⟩)
    · exact (left.2 i j t).1 h
    · exact (s _ _ (then_pos g t)).1 h
  have g : Links Z Y G := by
    intro i j t
    refine ⟨?_,fun h => Or.inr ((right.2 i j t).2 h)⟩
    rintro (⟨l,h,o⟩|h)
    · exact (r _ _ (then_pos o t)).1 h
    · exact (right.2 i j t).1 h
  have h : Links Y Z H := by
    intro i j t
    refine ⟨fun w => Or.inr ((right.1 i j t).1 w),?_⟩
    rintro (⟨l,w,o⟩|w)
    · exact (s _ _ (then_pos t o)).2 w
    · exact (right.1 i j t).2 w
  exact ⟨Z,c,u,v,g,h⟩

theorem restrict_pair (w : PairedProduct A B R S k) (pos : 0 < k)
    (a : Links X X A) (b : Links Y Y B) (r : Links X Y R) (s : Links Y X S) :
    PairedProduct (trim X X A) (trim Y Y B) (trim X Y R) (trim Y X S) k := by
  induction w with
  | nil => contradiction
  | @edge d e A B R S h =>
    have u : R.thenM S = A := Mat.ext (funext h.rs)
    have v : S.thenM R = B := Mat.ext (funext h.sr)
    exact .edge (elementary_of_factors _ _ (by rw [trim_mul r s,u]) (by rw [trim_mul s r,v]))
  | @append d f e A C B U V G H m n p q ih jh =>
    by_cases hz : m = 0
    · obtain ⟨rfl,u,v,g⟩ := trivial_pair p hz
      obtain rfl := eq_of_heq u
      subst m
      rw [eq_of_heq v,eq_of_heq g,Nat.zero_add]
      rw [eq_of_heq v] at r
      rw [eq_of_heq g] at s
      exact jh (by omega) a b r s
    by_cases hy : n = 0
    · obtain ⟨rfl,u,v,g⟩ := trivial_pair q hy
      obtain rfl := eq_of_heq u
      subst n
      rw [eq_of_heq v,eq_of_heq g,Nat.add_zero]
      rw [eq_of_heq v] at r
      rw [eq_of_heq g] at s
      exact ih (by omega) a b r s
    obtain ⟨Z,c,u,v,g,h⟩ := middle p.se q.se a b r s
    rw [←trim_mul u g,←trim_mul h v]
    exact (ih (by omega) a c u v).append (jh (by omega) c b g h)

#print axioms restrict_pair
end SFTDimension.ExactPair
