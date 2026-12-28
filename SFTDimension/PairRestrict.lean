import SFTDimension.PairZones
import SFTDimension.PairCrop

/-! Simultaneous restriction at opposite endpoints of a positive-length
paired product. A finite listing retains exactly the vertices in both
the prescribed incoming set and the prescribed outgoing set. -/
namespace SFTDimension.ExactPair
open ArithMixDescent Bipartite
variable {d e f k i j l : Nat} {A : Mat d d} {B : Mat e e}
  {R : Mat d e} {S : Mat e d} {X : Zone d} {Y : Zone e} {Z : Zone f}

structure Listing (X : Zone d) (u : Fin i → Fin d) : Prop where
  src : ∀ a, X.src (u a)
  dst : ∀ a, X.dst (u a)
  total : ∀ g : Fin d → Nat, (∀ a, ¬ (X.src a ∧ X.dst a) → g a = 0) →
    ((List.finRange i).map (fun a => g (u a))).sum = ((List.finRange d).map g).sum

theorem Listing.whole (d : Nat) : Listing (whole d) id :=
  ⟨fun _ => trivial,fun _ => trivial,fun _ _ => rfl⟩

theorem Listing.kept (p : Fin d → Bool) (eq : ∀ a, p a = true ↔ X.src a ∧ X.dst a) :
    Listing X (kept p).get := by
  have h (a : Fin (ExactPair.kept p).length) :=
    (eq _).mp (mem_kept.mp (List.get_mem (ExactPair.kept p) a))
  refine ⟨fun a => (h a).1,fun a => (h a).2,?_⟩
  intro g off
  apply sum_kept
  intro a z
  exact off a (fun t => Bool.noConfusion (z.symm.trans ((eq a).mpr t)))

theorem Listing.mul {u : Fin i → Fin d} {v : Fin j → Fin e} {w : Fin l → Fin f} {T : Mat e f}
    (h : Listing X u) (g : Listing Y v) (q : Listing Z w) (r : Links X Y R) (t : Links Y Z T) :
    (sub u v R).thenM (sub v w T) = sub u w (R.thenM T) := by
  apply (matrix_eq _ _).mp
  intro a b
  rw [at_sub,mul_sum,mul_sum]
  simp only [at_sub]
  apply g.total (fun z => mult R (u a) z * mult T z (w b))
  intro z off
  by_cases c : 0 < mult R (u a) z
  · by_cases s : 0 < mult T z (w b)
    · exact (off ⟨(r _ _ c).1 (h.src a),(t _ _ s).2 (q.dst b)⟩).elim
    · rw [Nat.eq_zero_of_not_pos s,Nat.mul_zero]
  · rw [Nat.eq_zero_of_not_pos c,Nat.zero_mul]

theorem restrict_both (w : PairedProduct A B R S k) (pos : 0 < k)
    (a : Links X X A) (b : Links Y Y B) (r : Links X Y R) (s : Links Y X S)
    {u : Fin i → Fin d} {v : Fin j → Fin e} (h : Listing X u) (g : Listing Y v) :
    PairedProduct (sub u u A) (sub v v B) (sub u v R) (sub v u S) k := by
  induction w generalizing i j with
  | nil => contradiction
  | @edge d e A B R S c =>
    have p : R.thenM S = A := Mat.ext (funext c.rs)
    have q : S.thenM R = B := Mat.ext (funext c.sr)
    exact .edge (elementary_of_factors _ _ (by rw [h.mul g h r s,p]) (by rw [g.mul h g s r,q]))
  | @append d f e A C B U V G H m n p q ih jh =>
    by_cases hz : m = 0
    · obtain ⟨rfl,l,t,o⟩ := trivial_pair p hz
      obtain rfl := eq_of_heq l
      subst m
      rw [eq_of_heq t,eq_of_heq o,Nat.zero_add]
      rw [eq_of_heq t] at r
      rw [eq_of_heq o] at s
      exact jh (by omega) a b r s h g
    by_cases hy : n = 0
    · obtain ⟨rfl,l,t,o⟩ := trivial_pair q hy
      obtain rfl := eq_of_heq l
      subst n
      rw [eq_of_heq t,eq_of_heq o,Nat.add_zero]
      rw [eq_of_heq t] at r
      rw [eq_of_heq o] at s
      exact ih (by omega) a b r s h g
    obtain ⟨Z,c,t,w,y,z⟩ := middle p.se q.se a b r s
    classical
    let mask (x : Fin f) := decide (Z.src x ∧ Z.dst x)
    have mid : Listing Z (kept mask).get := Listing.kept mask (by intro x; simp [mask])
    rw [← h.mul mid g t y, ← g.mul mid h z w]
    exact (ih (by omega) a c t w h mid).append (jh (by omega) c b y z mid g)

#print axioms restrict_both

end SFTDimension.ExactPair
