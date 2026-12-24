import SFTDimension.NilCost
import SFTDimension.TowerArrow

/-!
For a delayed unipotent, replace a change of localized lattice by a
finite system of sequences. Projection to entry zero has a return
map at lag k*t. The shift on sequences is strictly nilpotent. This
avoids inverting time on the original free abelian group.
-/
namespace SFTDimension.Signed
variable {d k t n : Nat} {A N R : ZMat d d}

namespace NilTower
variable (U : NilTower A N k t)

theorem operators (comm : ∀ x, N (A x) = A (N x)) :
    ∃ T J : ZMat U.m U.m,
      (∀ i z, U.P i (T z) = A (U.P i z)) ∧
      (∀ i z, U.P i (J z) = U.P (i+1) z) ∧
      (∀ x, J (T x) = T (J x)) ∧
      (∀ x, J.iter t x = fun _ => 0) := by
  obtain ⟨T,ht⟩ := U.lift (fun i => (U.P i).mul A)
    (by intro i hi x; change A (U.P i x) = _; rw [U.zero i hi,A.zero])
    (by
      intro i x
      change A.iter k (A (U.P (i+1) x)) = N (A (U.P i x))
      rw [A.turn,U.link,comm])
  obtain ⟨J,hj⟩ := U.lift (fun i => U.P (i+1))
    (fun i hi => U.zero _ (by omega)) (fun i => U.link _)
  change ∀ i z, U.P i (T z) = A (U.P i z) at ht
  change ∀ i z, U.P i (J z) = U.P (i+1) z at hj
  refine ⟨T,J,ht,hj,?_,?_⟩
  · intro x
    apply U.inj
    intro i
    rw [hj,ht,ht,hj]
  · intro x
    have iter (l i : Nat) : U.P i (J.iter l x) = U.P (i+l) x := by
      induction l generalizing i with
      | zero => rfl
      | succ l ih =>
        change U.P i (J (J.iter l x)) = _
        rw [hj,ih,show i+1+l = i+(l+1) by omega]
    apply U.inj
    intro i
    rw [iter,U.zero (i+t) (by omega),ZMat.zero]

theorem lift_transport (comm : ∀ x, N (A x) = A (N x))
    (nil : ∀ x, N.iter t x = fun _ => 0) :
    ∃ (T J : ZMat U.m U.m) (w : Transport A T),
      w.k = 0 ∧ w.l = k*t ∧ w.S = U.P 0 ∧
      (∀ i z, U.P i (J z) = U.P (i+1) z) ∧
      (∀ x, J (T x) = T (J x)) ∧ (∀ x, J.iter t x = fun _ => 0) := by
  obtain ⟨T,J,ht,hj,c,z⟩ := U.operators comm
  obtain ⟨W,a,b,f⟩ := U.arrow comm nil
  have iter (l i : Nat) (x) : U.P i (T.iter l x) = A.iter l (U.P i x) := by
    induction l with
    | zero => rfl
    | succ l ih =>
      change U.P i (T (T.iter l x)) = A (A.iter l (U.P i x))
      rw [ht,ih]
  have se : IntegralSE A T W (U.P 0) (0+k*t) := by
    rw [Nat.zero_add]
    refine ⟨fun x => U.inj _ _ (fun i => (f x i).trans (ht i _).symm),ht 0,a,?_⟩
    exact fun z => U.inj _ _ (fun i => (b i z).trans (iter _ i z).symm)
  exact ⟨T,J,⟨W,U.P 0,0,k*t,se⟩,rfl,rfl,rfl,hj,c,z⟩
end NilTower

theorem Walk.unipotent (p : Walk A A R k)
    (comm : ∀ x, N (A x) = A (N x))
    (nil : ∀ x, N.iter t x = fun _ => 0)
    (rep : ∀ x i, R x i = A.iter k x i + N x i)
    (hn : 0 < n) : p.value n = 0 := by
  letI : NeZero n := ⟨Nat.ne_of_gt hn⟩
  obtain ⟨U⟩ := NilTower.nonempty A N k t
  obtain ⟨T,J,w,_,_,hs,hj,c,z⟩ := U.lift_transport comm nil
  obtain ⟨edge,zero⟩ := zero_edge z c
  let q := (w.walk.comp edge).comp w.flip.walk
  have align (x) : A.iter (w.k+w.l) (R x) =
      A.iter k (w.S (plusId J (w.R x))) := by
    have link (y) : A.iter k (w.S (J y)) = N (w.S y) := by
      rw [hs,hj]; exact U.link 0 y
    have pass (a : Nat) : A.iter a (R x) = R (A.iter a x) := by
      induction a with
      | zero => rfl
      | succ a ih =>
        change A (A.iter a (R x)) = R (A (A.iter a x))
        rw [ih,p.intertwines]
    rw [pass,← w.se.rs]
    funext j
    rw [rep]
    change _ = A.iter k (w.S (fun i => w.R x i + J (w.R x) i)) j
    rw [funext (w.S.add _ _),(A.iter k).add,link]
  have time : (w.k+w.l) + k = k + (w.k+0+w.flip.k) := by
    change (w.k+w.l)+k = k+(w.k+0+w.l)
    omega
  have e := Walk.independent (n:=n) p q (w.k+w.l) k time align
  rw [e]
  change ((w.val n + edge.value n) % n + w.flip.val n) % n = 0
  rw [zero _ hn,Nat.add_zero,Nat.mod_eq_of_lt (w.bound hn),w.flip_zero hn]

end SFTDimension.Signed
