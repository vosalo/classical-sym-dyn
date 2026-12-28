import SFTDimension.CycleSink
import SFTDimension.PowerLift

namespace SFTDimension.CycleFire
open Bridge Bipartite LoopTransfer MultiBridgeImage ArithMixReduce BridgeDecompose VertexRelabel
variable {n d e : Nat} {P : Mat d d} {X : Mat d e} {H : Mat e e}

/-- Arbitrary connecting tables, with a common return time on all diagonal blocks. -/
inductive Tower (n : Nat) : {d : Nat} → Mat d d → Prop where
  | empty (A : Mat 0 0) : Tower n A
  | add {d e : Nat} {P : Mat d d} {H : Mat e e} (a : Tower n P)
      (b : H.pow n = Mat.id e) (X : Mat d e) : Tower n (upper P X H)

theorem Tower.tri (a : Tower n P) : UnitTri (P.pow n) := by
  induction a with
  | empty => exact ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | @add d e P H a b X ih =>
    rw [power_upper,b]
    constructor
    · intro i
      cases i using Fin.addCases
      · rw [tl,ih.1]
      · rw [br]; simp [mult,unitVec,Mat.id]
    · intro i j
      cases i using Fin.addCases <;> cases j using Fin.addCases <;> intro lt
      · rw [tl]; exact ih.2 _ _ lt
      · simp [Fin.lt_def] at lt; omega
      · rw [bl]
      · rw [br]
        simp only [Fin.lt_def,Fin.val_natAdd] at lt
        simp [mult,unitVec,Mat.id,Fin.ext_iff,
          Nat.ne_of_gt (Nat.lt_of_add_lt_add_left lt)]

theorem pow_mul (P : Mat d d) (n k : Nat) :
    (P.pow n).pow k = P.pow (k*n) := Mat.ext (funext (PowerLift.power_mul _ _ _))

theorem repeats (b : H.pow n = Mat.id e) (k : Nat) : H.pow (k*n) = Mat.id e := by
  rw [←pow_mul,b]
  induction k with
  | zero => rfl
  | succ k ih => rw [Mat.pow,ih]; rfl

private theorem split_map {R : Mat (d+e) (d+e)}
    (b : H.pow n = Mat.id e) (u : ∀ i, mult R i i = 1)
    (s : ∀ i j, 0 < mult R i j → Below ((upper P X H).pow n) i j) :
    ∃ D : Mat d d, ∃ T : Mat d e, R = upper D T (Mat.id e) := by
  have last (i : Fin e) (j : Fin (d+e)) :
      mult R (i.natAdd d) j = mult (Mat.id (d+e)) (i.natAdd d) j := by
    by_cases q : i.natAdd d = j
    · subst j; rw [u]; simp [mult,Mat.id,unitVec]
    have z : mult R (i.natAdd d) j = 0 := by
      apply Nat.eq_zero_of_not_pos
      intro h
      obtain ⟨k,c⟩ := s _ _ h
      rw [pow_mul,power_upper,repeats b] at c
      cases j using Fin.addCases with
      | left j => rw [bl] at c; contradiction
      | right j =>
        rw [br] at c
        have ne : i ≠ j := by rintro rfl; contradiction
        simp [mult,Mat.id,unitVec,ne] at c
    rw [z]; simp [mult,Mat.id,unitVec,q]
  obtain ⟨D,T,E,h⟩ := decompose (d:=d) (e:=e) (f:=d) (g:=e) R (by
    intro i j
    rw [last]
    have ne : i.natAdd d ≠ j.castAdd e := by simp [Fin.ext_iff]; omega
    simp [mult,Mat.id,unitVec,ne])
  have eq : E = Mat.id e := by
    apply AllSFT.by_mult
    intro i j
    rw [←br (D:=D) (T:=T),←h,last]
    simp [mult,Mat.id,unitVec,Fin.ext_iff]
  exact ⟨D,T,by rw [h,eq]⟩

private theorem split_target {D : Mat d d} {T : Mat d e} {B : Mat (d+e) (d+e)}
    (f : (upper P X H).thenM (upper D T (Mat.id e)) =
      (upper D T (Mat.id e)).thenM B) :
    ∃ Q : Mat d d, ∃ Y : Mat d e, B = upper Q Y H := by
  have id (i : Fin e) : upper D T (Mat.id e) (unitVec (i.natAdd d)) = unitVec (i.natAdd d) := by
    funext j
    rw [← mult_cast]
    cases j using Fin.addCases with
    | left j =>
      have ne : i.natAdd d ≠ j.castAdd e := by simp [Fin.ext_iff]; omega
      rw [bl]; simp [unitVec,ne]
    | right j =>
      rw [br,mult_cast]; simp [unitVec,Mat.id,Fin.ext_iff]
  simp only [Bridge.product,times_id] at f
  have eq (i : Fin e) (j : Fin (d+e)) : mult B (i.natAdd d) j =
      mult (upper (P.thenM D) (plus (P.thenM T) X) H) (i.natAdd d) j := by
    rw [f]; simp only [mult,Mat.thenM,id]
  obtain ⟨Q,Y,E,g⟩ := decompose (d:=d) (e:=e) (f:=d) (g:=e) B (by
    intro i j; rw [eq,bl])
  have same : E = H := by
    apply AllSFT.by_mult
    intro i j
    rw [←br (D:=Q) (T:=Y),←g,eq,br]
  exact ⟨Q,Y,by rw [g,same]⟩

theorem realize_square (hn : 0 < n) (a : Tower n P) {B R : Mat d d}
    (f : P.thenM R = R.thenM B) (u : ∀ i, mult R i i = 1)
    (s : ∀ i j, 0 < mult R i j → Below (P.pow n) i j) :
    ∃ m, Product P B ((P.pow m).thenM R) := by
  induction a with
  | empty A =>
    have eq (X : Mat 0 0) : X = Mat.id 0 := AllSFT.by_mult fun i => Fin.elim0 i
    rw [eq A,eq B,eq R]; exact ⟨0,.nil _⟩
  | @add d e P H a b X ih =>
    obtain ⟨D,T,rfl⟩ := split_map b u s
    obtain ⟨Q,Y,rfl⟩ := split_target f
    have fw : P.thenM D = D.thenM Q := by
      rw [Bridge.product,Bridge.product] at f
      exact (upper_injective f).1
    have diag (i : Fin d) : mult D i i = 1 := by
      have g := u (i.castAdd e)
      rwa [tl] at g
    have sup (i j : Fin d) (p : 0 < mult D i j) : Below (P.pow n) i j := by
      obtain ⟨k,c⟩ := s (i.castAdd e) (j.castAdd e) (by rwa [tl])
      rw [pow_mul,power_upper,tl] at c
      exact ⟨k,by rwa [pow_mul]⟩
    obtain ⟨k,h⟩ := ih fw diag sup
    apply attach ⟨n,hn,b⟩ h f
    intro i j p
    obtain ⟨r,c⟩ := s (i.castAdd e) (j.natAdd d) (by rwa [BridgeDecompose.tr])
    rw [pow_mul,power_upper,BridgeDecompose.tr] at c
    exact ⟨r*n,repeats b r,c⟩

theorem realize (hn : 0 < n) (a : Tower n P) {B : Mat e e} {R : Mat d e}
    (q : Names d e) (f : P.thenM R = R.thenM B)
    (u : ∀ i, mult R i (q.sigma i) = 1)
    (s : ∀ i j, 0 < mult R i (q.sigma j) → Below (P.pow n) i j) :
    ∃ m, Product P B ((P.pow m).thenM R) := by
  obtain ⟨m,h⟩ := CycleFire.realize_square hn a (align_fw q f) u s
  exact ⟨m,unalign q m h⟩

#print axioms realize
end SFTDimension.CycleFire
