import SFTDimension.CycleRestriction

/-! A sink made of cycles can be recognized by a rectangle of return
paths. Periodic rows cannot leak upstream through an intertwiner. -/
namespace SFTDimension.CycleFire
open Bridge BridgeTransport BridgeEnds BridgeDecompose Bipartite MultiBridgeImage BridgeUnpad

variable {d e r f n m : Nat} {P : Mat d d} {Q : Mat r r} {H : Mat e e} {G : Mat f f}
  {X : Mat d e} {Y : Mat r f} {R : Mat (d+e) (r+f)}

def Fed (P : Mat d d) (X : Mat d e) (H : Mat e e) :=
  ∃ k, H.pow k = Mat.id e ∧ ∀ i j, 0 < mult (bridgePower P X H k) i j

theorem Fed.common (a : Fed P X H) (hn : 0 < n) :
    ∃ k, H.pow (k*n) = Mat.id e ∧ ∀ i j, 0 < mult (bridgePower P X H (k*n)) i j := by
  obtain ⟨k,c,b⟩ := a
  cases n with
  | zero => contradiction
  | succ n =>
    refine ⟨k,by rw [Nat.mul_comm]; exact repeats c _,?_⟩
    rw [Nat.mul_succ,Nat.add_comm]
    have g : (upper P X H).pow (k+k*n) =
        ((upper P X H).pow k).thenM ((upper P X H).pow (k*n)) :=
      Mat.ext (funext ((upper P X H).pow_add k (k*n)))
    have cy : H.pow (k*n) = Mat.id e := by rw [Nat.mul_comm]; exact repeats c _
    simp only [power_upper,Bridge.product,cy,times_id] at g
    rw [(upper_injective g).2.1]
    intro i j
    change 0 < atPos _ (i,j)
    rw [read]
    exact Nat.lt_of_lt_of_le (b i j) (Nat.le_add_left _ _)

theorem fed_closed (hf : 0 < f) (hn : 0 < n) (hc : H.pow n = Mat.id e)
    (b : Fed Q Y G)
    (w : ∀ x, R ((upper P X H) x) = (upper Q Y G) (R x)) :
    ∀ i : Fin e, ∀ j : Fin r, mult R (i.natAdd d) (j.castAdd f) = 0 := by
  obtain ⟨k,c,p⟩ := b.common hn
  let V := R.thenM (takeLeft r f)
  intro i j
  let z := unitVec (i.natAdd d)
  let t : Fin f := ⟨0,hf⟩
  have a : top (d:=d) (e:=e) z = (fun _ => 0) := by
    funext l
    simp [z,top,unitVec,Fin.ext_iff]; omega
  have jz : (upper P X H).pow (k*n) z = z := by
    rw [power_upper,repeats hc]
    funext l
    cases l using Fin.addCases with
    | left l => simp [upper,cat,a]; exact (congrFun a l).symm
    | right l => simp [upper,cat,a,Mat.id,bot]
  have u := Dim.commute_pow R w (k*n) z
  rw [jz,power_upper,c] at u
  have v := congrFun u (t.natAdd r)
  simp only [upper,cat,Fin.addCases_right,Mat.id,bot] at v
  have zc : mult (V.thenM (bridgePower Q Y G (k*n))) (i.natAdd d) t = 0 := by
    change ((bridgePower Q Y G (k*n)) (top (R z)) t).toNat = _
    omega
  have a' := ArithMixReduce.term_le V (bridgePower Q Y G (k*n)) (i.natAdd d) j t
  rw [zc] at a'
  apply Classical.byContradiction
  intro h
  have y : 0 < mult V (i.natAdd d) j := Nat.pos_of_ne_zero h
  exact Nat.not_lt_of_ge a' (Nat.mul_pos y (p j t))


theorem restrict_sink {D : Mat d r} {T : Mat d f} {E : Mat e f} {F : Mat f e}
    (h : Product (upper P X H) (upper Q Y G) (upper D T E))
    (inv : F.thenM E = Mat.id f) : Product P Q D ∧ Product H G E := by
  have g : push (down d e) (upper D T E) = down r f := by
    funext j
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro a
      obtain ⟨i,p,b⟩ := of_decide_eq_true a
      cases i using Fin.addCases with
      | left => simp at p
      | right i =>
        cases j using Fin.addCases with
        | left => rw [bl] at b; contradiction
        | right => simp
    · intro a
      cases j using Fin.addCases with
      | left => simp at a
      | right j =>
        obtain ⟨i,_,u⟩ := split_pos (show 0 < mult (F.thenM E) j j by
          rw [inv]; simp [mult,Mat.id,unitVec])
        exact carries_push _ _ (i.natAdd d) _ (down_right _) (by rw [br]; exact u)
  have t := (restrict_exact h _ (down_closed P X H)).2
  rw [g] at t
  exact BridgeUnpad.unpad t

theorem fed_product (he : 0 < e) (hf : 0 < f) (hn : 0 < n) (hm : 0 < m)
    (hc : H.pow n = Mat.id e) (gc : G.pow m = Mat.id f)
    (a : Fed P X H) (b : Fed Q Y G)
    (s : Product (upper P X H) (upper Q Y G) R) :
    ∃ (D : Mat d r) (E : Mat e f) (T : Mat d f), R = upper D T E ∧
      Product P Q D ∧ Product H G E ∧ (∃ F, E.thenM F = Mat.id e ∧ F.thenM E = Mat.id f) ∧
      H.thenM E = E.thenM G ∧ plus (P.thenM T) (X.thenM E) = plus (D.thenM Y) (T.thenM G) := by
  obtain ⟨S,k,p⟩ := PairedProduct.enrich s
  have le : k ≤ k*m*n := Nat.le_trans (Nat.le_mul_of_pos_right _ hm) (Nat.le_mul_of_pos_right _ hn)
  have w := (p.padL (k*m*n-k)).se
  rw [Nat.add_sub_of_le le] at w
  suffices ∀ V, SE (upper P X H) (upper Q Y G) R V (k*m*n) →
      ∃ (D : Mat d r) (E : Mat e f) (T : Mat d f), R = upper D T E ∧
        Product P Q D ∧ Product H G E ∧ (∃ F, E.thenM F = Mat.id e ∧ F.thenM E = Mat.id f) ∧
        H.thenM E = E.thenM G ∧ plus (P.thenM T) (X.thenM E) = plus (D.thenM Y) (T.thenM G)
      from this _ w
  intro V h
  obtain ⟨D,T,E,rfl⟩ := decompose R (fed_closed hf hn hc b h.forward)
  obtain ⟨U,Z,F,rfl⟩ := decompose V (fed_closed he hm gc a h.backward)
  have fwd : (upper P X H).thenM (upper D T E) = (upper D T E).thenM (upper Q Y G) :=
    Mat.ext (funext h.forward)
  have rs : (upper D T E).thenM (upper U Z F) = (upper P X H).pow (k*m*n) :=
    Mat.ext (funext h.rs)
  have sr : (upper U Z F).thenM (upper D T E) = (upper Q Y G).pow (k*m*n) :=
    Mat.ext (funext h.sr)
  have gy : G.pow (k*m*n) = Mat.id f := by rw [Nat.mul_right_comm]; exact repeats gc _
  simp only [Bridge.product,power_upper,gy,repeats hc] at rs sr fwd
  have inv := (upper_injective sr).2.2
  obtain ⟨pd,pe⟩ := restrict_sink s inv
  exact ⟨D,E,T,rfl,pd,pe,⟨F,(upper_injective rs).2.2,inv⟩,
    (upper_injective fwd).2.2,(upper_injective fwd).2.1⟩

theorem fed_necessary (he : 0 < e) (hf : 0 < f) (hn : 0 < n) (hm : 0 < m)
    (hc : H.pow n = Mat.id e) (gc : G.pow m = Mat.id f)
    (a : Fed P X H) (b : Fed Q Y G)
    (s : Strong (upper P X H) (upper Q Y G)) :
    ∃ (D : Mat d r) (E : Mat e f) (T : Mat d f), Product P Q D ∧
      (∃ F, E.thenM F = Mat.id e ∧ F.thenM E = Mat.id f) ∧
      H.thenM E = E.thenM G ∧ plus (P.thenM T) (X.thenM E) = plus (D.thenM Y) (T.thenM G) := by
  obtain ⟨R,p⟩ := s.product
  obtain ⟨D,E,T,_,pd,_,inv,c,w⟩ := fed_product he hf hn hm hc gc a b p
  exact ⟨D,E,T,pd,inv,c,w⟩

#print axioms fed_product
#print axioms fed_necessary
end SFTDimension.CycleFire
