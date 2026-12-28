import SFTDimension.FedClass
import SFTDimension.FedRestriction

namespace SFTDimension.CycleFire
open Bridge Bipartite LoopTransfer MultiBridgeImage ArithMixReduce BridgeDecompose

variable {d e r f n : Nat} {P : Mat d d} {Q : Mat r r} {G : Mat f f} {H : Mat e e}
 {X Z U V : Mat d e} {Y : Mat r e} {D : Mat d r} {E : Mat e f}

theorem shift_balance (X : Mat d e) (cy : H.pow n = Mat.id e) :
    plus (P.thenM (bridgePower P X H n)) X =
      plus ((P.pow n).thenM X) ((bridgePower P X H n).thenM H) := by
  have t : (upper P X H).thenM ((upper P X H).pow n) =
      ((upper P X H).pow n).thenM (upper P X H) := Mat.ext (funext ((upper P X H).pow_turn n))
  rw [power_upper,cy,Bridge.product,Bridge.product,times_id] at t
  exact (upper_injective t).2.1

theorem Same.shift (X : Mat d e) (cy : H.pow n = Mat.id e) :
    Same P H X ((P.pow n).thenM X) := by
  refine ⟨bridgePower P X H n,zero d e,?_⟩
  simp only [Balance,times_zero,zero_times,zero_right,←shift_balance X cy,commute_plus X]

theorem pull_power (h : Product P Q D) (Y : Mat r e) (H : Mat e e) (m : Nat) :
    bridgePower P (D.thenM Y) H m = D.thenM (bridgePower Q Y H m) := by
  obtain ⟨S,k,v⟩ := BridgeProducts.shift_equivalence h
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [bridgePower,bridgePower,ih]
    apply Mat.ext
    funext x j
    simp only [plus,Mat.thenM,Dim.commute_pow D v.forward]

theorem fill_transfer (p : Primitive P) (q : Primitive Q)
    (b : Fed Q Y H) (hn : 0 < n) (cy : H.pow n = Mat.id e)
    (pd : Product P Q D) (V : Mat d e) :
    ∃ m, H.pow m = Mat.id e ∧ ∃ W, bridgePower P (D.thenM Y) H m = plus W V := by
  obtain ⟨m,c,_,t⟩ := fed_growth (fed_primitive_rows q) b hn cy (cap V)
  let A := bridgePower P (D.thenM Y) H m
  refine ⟨m,c,Signed.matrix fun i j => mult A i j - mult V i j,?_⟩
  apply Signed.mat_ext
  intro i j
  obtain ⟨u,h⟩ := BridgeProducts.row p pd i
  have le : mult V i j ≤ mult A i j := by
    unfold A
    rw [pull_power pd]
    exact Nat.le_trans (le_cap V i j) (Nat.le_trans (t u j)
      (Nat.le_trans (Nat.le_mul_of_pos_left _ h) (term_le _ _ _ _ _)))
  change mult A i j = atPos _ (i,j)
  rw [read]
  simp only [atPos,Signed.mult_matrix,Nat.sub_add_cancel le]

theorem clear_transfer (h : Balance P H X Z U V) (cy : H.pow n = Mat.id e)
    {W : Mat d e} (w : bridgePower P Z H n = plus W V) :
    plus (P.thenM (plus U W)) X = plus ((P.pow n).thenM Z) ((plus U W).thenM H) := by
  have g := shift_balance (P:=P) Z cy
  rw [w] at g
  apply Mat.ext
  funext x j
  have s := congrArg (fun M => M x j) h
  have r := congrArg (fun M => M x j) g
  simp only [plus,Mat.thenM,Mat.add] at s r ⊢
  omega

theorem attach_signed (p : Primitive P) (q : Primitive Q) (a : Fed P X H) (b : Fed Q Y H)
    (hn : 0 < n) (cy : H.pow n = Mat.id e)
    (pd : Product P Q D) (h : Same P H X (D.thenM Y)) :
    ∃ m T, Product (upper P X H) (upper Q Y H)
      (upper ((P.pow m).thenM D) T (Mat.id e)) ∧ H.pow m = Mat.id e := by
  obtain ⟨U,V,g⟩ := h
  obtain ⟨m,c,W,w⟩ := fill_transfer p q b hn cy pd V
  have r := clear_transfer g c w
  have t := (Product.power P m).append pd
  obtain ⟨_,_,u⟩ := BridgeProducts.shift_equivalence t
  have fw : (upper P X H).thenM (upper ((P.pow m).thenM D) (plus U W) (Mat.id e)) =
      (upper ((P.pow m).thenM D) (plus U W) (Mat.id e)).thenM (upper Q Y H) := by
    rw [Bridge.product,Bridge.product,times_id,id_times,times_id,r,
      show P.thenM ((P.pow m).thenM D) = ((P.pow m).thenM D).thenM Q from Mat.ext (funext u.forward)]
    rfl
  obtain ⟨l,hl,z⟩ := a
  obtain ⟨j,f⟩ := sink (k:=0) ⟨n,hn,cy⟩ t fw (fun i j _ => ⟨l,hl,z i j⟩)
  have out := f (j*n) (Nat.le_mul_of_pos_right _ hn) (repeats cy j)
  rw [power_upper,Bridge.product,repeats cy,times_id] at out
  refine ⟨j*n+m,plus ((P.pow (j*n)).thenM (plus U W)) (bridgePower P X H (j*n)),?_,?_⟩
  · rw [show P.pow (j*n+m) = (P.pow (j*n)).thenM (P.pow m) from Mat.ext (funext (P.pow_add _ _))]
    exact out
  · rw [show H.pow (j*n+m) = (H.pow (j*n)).thenM (H.pow m) from Mat.ext (funext (H.pow_add _ _)),
      repeats cy,c,id_times]

end SFTDimension.CycleFire
