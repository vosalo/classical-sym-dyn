import SFTDimension.FedClass
import SFTDimension.ArithMixMod

/-! Testing a proposed exponent of the integral Sylvester cokernel. -/
namespace SFTDimension.CycleFire
open Bridge Bipartite LoopTransfer MultiBridgeImage ArithMixReduce BridgeDecompose ArithMixMod

variable {d f : Nat} {P : Mat d d} {G : Mat f f} {X Y Z W : Mat d f}

def Annihilates (P : Mat d d) (G : Mat f f) (q : Nat) :=
  ∀ U V : Mat d f, EqM q U V → Same P G U V

theorem Same.add (h : Same P G X Y) (k : Same P G Z W) :
    Same P G (plus X Z) (plus Y W) := by
  obtain ⟨U,V,a⟩ := h
  obtain ⟨B,C,b⟩ := k
  refine ⟨plus U B,plus V C,Mat.ext ?_⟩
  funext x j
  have c := congrArg (fun M => M x j) a
  have l := congrArg (fun M => M x j) b
  simp only [plus,Mat.thenM,Mat.add] at c l ⊢
  omega

def oneCell (u : IJ d f) (q : Nat) := Signed.matrix fun i j => if (i,j)=u then q else 0

def annTest (P : Mat d d) (G : Mat f f) (q : Nat) :=
  (indices d f).all fun u => sameTest P G (oneCell u q) (zero d f)

private theorem add_zero_class (h : Same P G X (zero d f)) (k : Same P G Z (zero d f)) :
    Same P G (plus X Z) (zero d f) := by
  simpa only [zero_right] using h.add k

private theorem multiples {q : Nat} (h : ∀ u, Same P G (oneCell u q) (zero d f))
    (u : IJ d f) (m : Nat) : Same P G (oneCell u (q*m)) (zero d f) := by
  induction m with
  | zero =>
    have t : oneCell u (q*0)=zero d f := by
      apply Signed.mat_ext; intro i j
      simp [oneCell,Signed.mult_matrix]
      rfl
    rw [t]
    exact .refl _ _ _
  | succ m ih =>
    have t : oneCell u (q*(m+1))=plus (oneCell u (q*m)) (oneCell u q) := by
      apply Signed.mat_ext; intro i j
      change _ = atPos _ (i,j)
      rw [read]
      simp only [atPos,oneCell,Signed.mult_matrix,Nat.mul_succ]
      split <;> simp
    rw [t]
    exact add_zero_class ih (h u)

private def scaled (q : Nat) (w : IJ d f → Nat) :=
  Signed.matrix fun i j => q*w (i,j)

private theorem vanishes {q : Nat} (h : ∀ u, Same P G (oneCell u q) (zero d f))
    (L : List (IJ d f)) (w : IJ d f → Nat) (supp : ∀ u, u ∉ L → w u=0) :
    Same P G (scaled q w) (zero d f) := by
  induction L generalizing w with
  | nil =>
    have t : scaled q w=zero d f := by
      apply Signed.mat_ext; intro i j
      simp [scaled,Signed.mult_matrix,supp]
      rfl
    rw [t]
    exact .refl _ _ _
  | cons u L ih =>
    let z := fun i=>if i=u then 0 else w i
    have mem : ∀ v, v ∉ L → z v=0 := by
      intro v g; unfold z
      split
      · rfl
      · exact supp v (by simp [*])
    have t : scaled q w=plus (oneCell u (q*w u)) (scaled q z) := by
      apply Signed.mat_ext; intro i j
      change _=atPos _ (i,j)
      rw [read]
      simp only [atPos,oneCell,scaled,Signed.mult_matrix,z]
      split <;> simp [*]
    rw [t]
    exact add_zero_class (multiples h _ _) (ih z mem)

theorem annTest_iff {q : Nat} (_hq : 0 < q) :
    annTest P G q = true ↔ Annihilates P G q := by
  simp only [annTest,List.all_eq_true,sameTest_iff]
  constructor
  · intro pass U V eq
    have vanished (T : Mat d f) : Same P G (scaled q (fun u=>atPos T u/q)) (zero d f) :=
      vanishes (fun u=>pass _ (mem_indices u)) (indices d f) _ (fun u no=>(no (mem_indices u)).elim)
    have t : plus U (scaled q (fun u=>atPos V u/q)) = plus V (scaled q (fun u=>atPos U u/q)) := by
      apply Signed.mat_ext
      intro i j
      change atPos _ (i,j)=atPos _ (i,j)
      rw [read,read]
      simp only [atPos,scaled,Signed.mult_matrix]
      have a := Nat.mod_add_div (mult U i j) q
      have b := Nat.mod_add_div (mult V i j) q
      rw [eq i j] at a
      omega
    have a := (Same.refl P G U).add (vanished V)
    have b := (Same.refl P G V).add (vanished U)
    rw [zero_right,t] at a
    rw [zero_right] at b
    exact a.symm.trans b
  · intro h u _
    apply h
    intro i j
    rw [oneCell,Signed.mult_matrix]
    have z : mult (zero d f) i j=0 := rfl
    rw [z]
    split <;> simp

#print axioms annTest_iff
end SFTDimension.CycleFire
