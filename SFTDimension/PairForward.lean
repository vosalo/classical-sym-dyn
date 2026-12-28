import SFTDimension.PairDecision
import SFTDimension.PairShort
import SFTDimension.PairSupport
import SFTDimension.PairSink
import SFTDimension.PairSource

/-! No supplied reverse product, lag, or dimension map. Enumerate supports
and check the explicitly reconstructed paired product. -/
namespace SFTDimension.ExactPair
open ArithMixDescent ArithMixReduce ArithMixMod Bipartite LocalDecision
variable {d e f g : Nat} {A : Mat d d} {B : Mat e e} {R : Mat d e}

theorem Listing.size {X : Zone d} {u : Fin f → Fin d} (h : Listing X u) : f ≤ d := by
  classical
  let a := fun i => if X.src i ∧ X.dst i then 1 else 0
  have t := h.total a (fun i z => if_neg z)
  have l (xs : List (Fin f)) : (xs.map (fun i => a (u i))).sum = xs.length := by
    induction xs with
    | nil => rfl
    | cons i xs ih =>
      rw [List.map_cons,List.sum_cons,ih,List.length_cons, Nat.add_comm]
      rw [show a (u i) = 1 from if_pos ⟨h.src i,h.dst i⟩]
  have r (ys : List (Fin d)) : (ys.map a).sum ≤ ys.length := by
    induction ys with
    | nil => exact Nat.le_refl _
    | cons i ys ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons]
      have : a i ≤ 1 := by unfold a; split <;> decide
      omega
  rw [l,List.length_finRange] at t
  have p := r (List.finRange d)
  rwa [← t,List.length_finRange] at p

def span (R : Mat d e) (B : Mat e e) := (states B (mass R)).length

theorem bounded_core (h : Product A B R) (hr : Full R) :
    ∃ Q ∈ candidates (cap (B.pow (span R B))+1) e d, PairedProduct A B R Q (span R B) := by
  obtain ⟨S,m,le,z⟩ := short_full h hr (Nat.le_refl _)
  have w := z.padL (span R B - m)
  rw [Nat.add_sub_of_le (show m ≤ span R B from le)] at w
  refine ⟨_,mem_box ?_,w⟩
  have eq : (S.thenM (A.pow (span R B - m))).thenM R = B.pow (span R B) :=
    Mat.ext (funext w.se.sr)
  intro j i
  obtain ⟨t,a⟩ := hr.1 i
  have bound := term_le (S.thenM (A.pow (span R B - m))) R j i t
  rw [eq] at bound
  exact Nat.le_trans (Nat.le_mul_of_pos_right _ a) (Nat.le_trans bound (le_cap _ _ _))

def atSupport (A : Mat d d) (B : Mat e e) (R : Mat d e)
    (u : Fin f → Fin d) (v : Fin g → Fin e) : Bool :=
  let n := span (sub u v R) (sub v v B)
  (candidates (cap ((sub v v B).pow n)+1) g f).any fun Q =>
    test (d+n+e) A B R ((sub id v (B.pow e)).thenM (Q.thenM (sub u id (A.pow d))))

def forward (A : Mat d d) (B : Mat e e) (R : Mat d e) : Bool :=
  (List.range (d+1)).any fun f => (List.range (e+1)).any fun g =>
    (vectors (List.finRange d) f).any fun u =>
    (vectors (List.finRange e) g).any fun v => atSupport A B R u v

theorem rebuild {k : Nat} {S : Mat e d} (h : PairedProduct A B R S k)
    (u : Fin f → Fin d) (v : Fin g → Fin e)
    (p : PairedProduct A (sub u u A) (sub id u (Mat.id d)) (sub u id (A.pow d)) d)
    (q : PairedProduct (sub v v B) B (sub v id (Mat.id e)) (sub id v (B.pow e)) e)
    (a : (sub id u (Mat.id d)).thenM (sub u id R) = R)
    (b : (sub id v R).thenM (sub v id (Mat.id e)) = R)
    (x : Listing ⟨fun _ => True, fun i => ∃ j, 0 < mult R i j⟩ u)
    (y : Listing ⟨fun i => ∃ j, 0 < mult R j i, fun _ => True⟩ v) :
    atSupport A B R u v = true := by
  obtain ⟨hr,prod⟩ := full_core h x y
  obtain ⟨T,mem,t⟩ := bounded_core prod hr
  have eq := sub_mul id v (sub id u (Mat.id d)) (sub u id R)
  rw [sub_self,sub_assoc',a] at eq
  have w := (p.append t).append q
  rw [eq,b] at w
  exact List.any_eq_true.mpr ⟨T,mem,(test_iff _ _ _ _ _).mpr w⟩

theorem forward_iff (A : Mat d d) (B : Mat e e) (R : Mat d e) :
    forward A B R = true ↔ Product A B R := by
  simp only [forward,List.any_eq_true,List.mem_range]
  constructor
  · rintro ⟨f,_,g,_,u,_,v,_,z⟩
    unfold atSupport at z
    obtain ⟨_,_,p⟩ := List.any_eq_true.mp z
    exact ((test_iff _ _ _ _ _).mp p).forget
  · intro h
    obtain ⟨S,k,w⟩ := PairedProduct.enrich h
    obtain ⟨f,u,p,a,x⟩ := drop_rows_bound w.se
    obtain ⟨g,v,q,b,y⟩ := drop_cols_bound w.se
    exact ⟨f,Nat.lt_succ_of_le x.size,g,Nat.lt_succ_of_le y.size,
      u,mem_vectors List.mem_finRange _,v,mem_vectors List.mem_finRange _,
      rebuild w u v p q a b x y⟩

#print axioms forward_iff
end SFTDimension.ExactPair
