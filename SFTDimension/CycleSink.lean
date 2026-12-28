import SFTDimension.CycleReserve

/-! A sink made of cycles can be adjoined to an arbitrary realized
upstream factor with a supported transfer. All products are at time one. -/
namespace SFTDimension.CycleFire
open Bridge Bipartite LoopTransfer MultiBridgeImage ArithMixReduce BridgeDecompose

variable {d e r k : Nat} {P : Mat d d} {Q : Mat r r} {H : Mat e e}
  {X T : Mat d e} {Y : Mat r e} {D : Mat d r}

theorem liftChain (h : Product P Q D) (y : Mat r e) (H : Mat e e) :
    Product (upper P (D.thenM y) H) (upper Q y H)
      (upper D (zero d e) (Mat.id e)) := by
  induction h with
  | @nil d A =>
    have u : upper (Mat.id d) (zero d e) (Mat.id e) = Mat.id (d+e) := by
      apply Mat.ext
      funext x i
      cases i using Fin.addCases <;> simp [upper,zero,cat,top,bot,Mat.id]
    rw [u]; exact .nil _
  | @edge n m A B R S p =>
    have a : R.thenM S = A := Mat.ext (funext p.rs)
    have b : S.thenM R = B := Mat.ext (funext p.sr)
    refine .edge (elementary_of_factors _ (upper S y H) ?_ ?_)
    · simp [Bridge.product,a]
    · simp [Bridge.product,b]
  | @append n m l A B C R S p q ih jh =>
    have c := (ih (S.thenM y)).append (jh y)
    simp only [Bridge.product,times_zero,zero_right,times_id] at c
    exact c

theorem delayed_step {L : Mat e e} (inv : L.thenM H = Mat.id e)
    (hinv : H.thenM L = Mat.id e) (m : Nat) (cy : H.pow m = Mat.id e)
    (h : Product P Q ((P.pow m).thenM D))
    (fw : (upper P X H).thenM (upper D T (Mat.id e)) =
      (upper D T (Mat.id e)).thenM (upper Q Y H))
    (phase : Phased P X H T)
    (full : ∀ i, Seen P L X i → 0 < atPos (reserve P L X m) i) :
    Product (upper P X H) (upper Q Y H) (((upper P X H).pow m).thenM (upper D T (Mat.id e))) := by
  let V := plus ((P.pow m).thenM T) (bridgePower P X H m)
  let W := (P.pow m).thenM D
  have eq : ((upper P X H).pow m).thenM (upper D T (Mat.id e)) = upper W V (Mat.id e) := by
    rw [power_upper,Bridge.product,cy]; rfl
  have inter : (upper P X H).thenM (upper W V (Mat.id e)) =
      (upper W V (Mat.id e)).thenM (upper Q Y H) := by
    rw [←eq]
    have turn : (upper P X H).thenM ((upper P X H).pow m) =
        ((upper P X H).pow m).thenM (upper P X H) := Mat.ext (funext ((upper P X H).pow_turn m))
    change ((upper P X H).thenM ((upper P X H).pow m)).thenM (upper D T (Mat.id e)) = _
    rw [turn]
    change ((upper P X H).pow m).thenM ((upper P X H).thenM (upper D T (Mat.id e))) = _
    rw [fw]; rfl
  rw [Bridge.product,Bridge.product] at inter
  have bal : plus (W.thenM Y) (V.thenM H) = plus X (K P L (V.thenM H)) := by
    have e : K P L (V.thenM H) = P.thenM V := by
      change (P.thenM V).thenM (H.thenM L) = _
      rw [hinv]; rfl
    rw [e,commute_plus X]
    exact (upper_injective inter).2.1.symm
  have f := (CycleFire.fire inv (covered inv phase cy full) bal).append (liftChain h Y H)
  have reduce : (V.thenM H).thenM L = V := by
    change V.thenM (H.thenM L) = _
    rw [hinv]; rfl
  rw [eq]
  change Product _ _ ((upper _ ((V.thenM H).thenM L) _).thenM _) at f
  simp only [reduce,Bridge.product,times_zero,zero_left,times_id,id_times] at f
  exact f

theorem sink (cyclic : ∃ n, 0 < n ∧ H.pow n = Mat.id e)
    (h : Product P Q ((P.pow k).thenM D))
    (fw : (upper P X H).thenM (upper D T (Mat.id e)) =
      (upper D T (Mat.id e)).thenM (upper Q Y H))
    (phase : Phased P X H T) :
    ∃ b, ∀ m, b ≤ m → H.pow m = Mat.id e →
      Product (upper P X H) (upper Q Y H) (((upper P X H).pow m).thenM (upper D T (Mat.id e))) := by
  obtain ⟨_|n,hp,c⟩ := cyclic
  · omega
  have inv : (H.pow n).thenM H = Mat.id e := c
  have back : H.thenM (H.pow n) = Mat.id e := (Mat.ext (funext (H.pow_turn n))).trans inv
  obtain ⟨a,s⟩ := fills P (H.pow n) X
  exact ⟨max a k,fun m le cy => delayed_step inv back m cy (add_delay h (by omega))
    fw phase (s m (by omega))⟩

theorem attach (cyclic : ∃ n, 0 < n ∧ H.pow n = Mat.id e)
    (h : Product P Q ((P.pow k).thenM D))
    (fw : (upper P X H).thenM (upper D T (Mat.id e)) =
      (upper D T (Mat.id e)).thenM (upper Q Y H))
    (phase : Phased P X H T) :
    ∃ m, Product (upper P X H) (upper Q Y H)
      (((upper P X H).pow m).thenM (upper D T (Mat.id e))) := by
  obtain ⟨b,s⟩ := sink cyclic h fw phase
  obtain ⟨n,hp,c⟩ := cyclic
  refine ⟨b*n,s _ (Nat.le_mul_of_pos_right _ hp) ?_⟩
  suffices ∀ j, H.pow (j*n) = Mat.id e from this b
  intro j
  induction j with
  | zero => rw [Nat.zero_mul]; rfl
  | succ j ih =>
    rw [Nat.succ_mul,show H.pow (j*n+n) = (H.pow (j*n)).thenM (H.pow n) from
      Mat.ext (funext (H.pow_add _ _)),ih,c]
    rfl

#print axioms sink
#print axioms attach
end SFTDimension.CycleFire
