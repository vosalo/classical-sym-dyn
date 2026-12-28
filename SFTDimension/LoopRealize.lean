import SFTDimension.LoopPeel
import SFTDimension.LoopPair

/-! Any nonnegative supported upper unitriangular time intertwiner is
a product after delay. No bound on the number of comparable components. -/
namespace SFTDimension.LoopTransfer
open Bridge BridgeDecompose Bipartite VertexRelabel
variable {d e k : Nat} {A : Mat d d} {B : Mat e e} {R : Mat d e} {S : Mat e d}

theorem triangular {D : Mat d d} (a : UnitTri A)
    (diagD : ∀ i, mult D i i = 1) (sup : ∀ i j, 0 < mult D i j → Below A i j) :
    UnitTri D := by
  refine ⟨diagD,fun i j l => Nat.eq_zero_of_not_pos fun p => ?_⟩
  obtain ⟨n,h⟩ := sup i j p
  rw [(a.pow n).2 _ _ l] at h
  contradiction

theorem realize_square {C D : Mat d d} (a : UnitTri A) (u : UnitTri D)
    (c : A.thenM D = D.thenM C)
    (s : ∀ i j, 0 < mult D i j → Below A i j) :
    ∃ k, Product A C ((A.pow k).thenM D) := by
  induction d with
  | zero =>
    have eq (X : Mat 0 0) : X = Mat.id 0 := AllSFT.by_mult fun i => Fin.elim0 i
    rw [eq A,eq C,eq D]
    exact ⟨0,.nil _⟩
  | succ d ih =>
    obtain ⟨Q,Y,rfl⟩ := target_last a u c
    obtain ⟨P,X,rfl,p⟩ := split_sink a
    obtain ⟨E,T,rfl,v⟩ := split_sink u
    have fw : P.thenM E = E.thenM Q := by
      unfold ext at c
      rw [product,product] at c
      exact (upper_injective c).1
    have se (i j : Fin d) (e : 0 < mult E i j) : Below P i j := by
      apply (restrict_below P X i j).mp
      apply s
      rwa [ext,tl]
    obtain ⟨k,pk⟩ := ih p v fw se
    have reach (i : Fin d) (e : 0 < mult T i 0) :
        Below (ext P X) (i.castAdd 1) (Fin.last d) := by
      apply s
      rwa [ext,show Fin.last d = (0:Fin 1).natAdd d by apply Fin.ext; simp,tr]
    have lp (i : Fin d) : 0 < mult P i i := by rw [p.1]; decide
    obtain ⟨n,r⟩ := spread_below lp reach
    let m := max n k
    obtain ⟨Z,z,run⟩ := fire lp (r m (Nat.le_max_left _ _))
    rw [spread_balance c m Z z] at run
    exact ⟨m,combine m (add_delay pk (Nat.le_max_right _ _)) run⟩

theorem realize (a : UnitTri A) (q : Names d e)
    (c : A.thenM R = R.thenM B)
    (u : ∀ i, mult R i (q.sigma i) = 1)
    (s : ∀ i j, 0 < mult R i (q.sigma j) → Below A i j) :
    ∃ k, Product A B ((A.pow k).thenM R) := by
  let D := R.thenM (duplication (flipped q))
  have g : ∀ i j, 0 < mult D i j → Below A i j := s
  have t := triangular (D:=D) a u g
  obtain ⟨n,h⟩ := realize_square a t (align_fw q c) g
  exact ⟨n,unalign q n h⟩

theorem delayed (a : UnitTri A) (b : UnitTri B) (h : SE A B R S k) :
    ∃ m, Product A B ((A.pow m).thenM R) := by
  obtain ⟨q,u,s,_⟩ := pairing a b h
  exact realize a q (Mat.ext (funext h.forward)) u s

theorem se_iff (a : UnitTri A) (b : UnitTri B) :
    Strong A B ↔ ∃ R S k, SE A B R S k := by
  constructor
  · intro p
    obtain ⟨U,prod⟩ := p.product
    exact ⟨U,BridgeProducts.shift_equivalence prod⟩
  · rintro ⟨_,_,_,h⟩
    obtain ⟨_,p⟩ := delayed a b h
    exact p.strong

theorem criterion (a : UnitTri A) (b : UnitTri B) :
    Strong A B ↔ ∃ q : Names d e, ∃ R : Mat d e, A.thenM R = R.thenM B ∧
      (∀ i, mult R i (q.sigma i) = 1) ∧
      (∀ i j, 0 < mult R i (q.sigma j) → Below A i j) := by
  constructor
  · intro p
    obtain ⟨R,S,k,h⟩ := (se_iff a b).mp p
    obtain ⟨q,u,s,_⟩ := pairing a b h
    exact ⟨q,R,Mat.ext (funext h.forward),u,s⟩
  · rintro ⟨q,R,c,u,s⟩
    obtain ⟨_,p⟩ := realize a q c u s
    exact p.strong

#print axioms delayed
#print axioms se_iff
#print axioms criterion
end SFTDimension.LoopTransfer
