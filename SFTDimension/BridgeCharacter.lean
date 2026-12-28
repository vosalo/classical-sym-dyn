import SFTDimension.PhaseMarked

namespace SFTDimension.ClockTrace
open Lean.Grind Semiring OrderGraph.RationalCoordinate Signed Signed.Effective
variable {n d e : Nat} {C : ZMat n n} {P : Mat d d} {Q : Mat e e}

theorem comm_shadow (M : End n) (a b : Algebra M) (W : End n)
    (h : a.val + M*W = b.val + W*M) : proj M a = proj M b := by
  apply (project_eq M a b).mpr
  intro y
  have g : M*y.val = y.val*M := y.property
  have e : a.val - b.val = W*M - M*W := by grind
  change trace (M*(a.val-b.val)*y.val) = 0
  rw [e,Ring.sub_eq_add_neg,left_distrib,Ring.mul_neg,right_distrib,Ring.neg_mul,
    ←Ring.sub_eq_add_neg,(laws _).sub,←mul_assoc M W M, mul_assoc (M*W) M y.val,
    g,←mul_assoc (M*W) y.val M,cycle _ M,←mul_assoc M (M*W) y.val]
  grind

theorem comm_obs (D : Summand C (integral P)) (E : Summand C (integral Q))
    (s t : Data P Q) (eq : s.k = t.k) (W : Mat d e)
    (h : ∀ x j, s.P x j + Q (W x) j = t.P x j + W (P x) j) :
    (D.readData E s).pair.x = (D.readData E t).pair.x := by
  let u := Transport.ofData s
  let v := Transport.ofData t
  change D.observe E u = D.observe E v
  apply cancel_time (End.integralMap C) (0+u.k)
  dsimp only
  conv => rhs; rw [show u.k=v.k from eq,D.advanced E v 0]
  rw [D.advanced E u 0,pow_zero,one_mul,one_mul]
  apply comm_shadow _ _ _ (End.integralMap (D.block E (integral W)))
  change End.integralMap (D.block E u.R) + End.integralMap C * _ =
    End.integralMap (D.block E v.R) + _ * End.integralMap C
  rw [←End.integral_comp,←End.integral_comp]
  apply End.eq_basis
  intro i j
  change (End.integralMap _).entry i j + (End.integralMap _).entry i j =
    (End.integralMap _).entry i j + (End.integralMap _).entry i j
  rw [End.integral_entry,End.integral_entry,End.integral_entry,End.integral_entry]
  let x := D.get (unitVec i)
  have f : (fun j => s.P x j + Q (W x) j) = (fun j => t.P x j + W (P x) j) := funext (h x)
  have z := congrArg (fun y => E.inc y j) f
  simp only [E.inc.add] at z
  change (E.inc (s.P x) j : Rat) + (C (E.inc (W x)) j : Rat) =
    (E.inc (t.P x) j : Rat) + (E.inc (W (D.get (C (unitVec i)))) j : Rat)
  rw [E.into,D.out]
  rw [←Rat.intCast_add,←Rat.intCast_add]
  exact congrArg (fun a : Int => (a:Rat)) z

end SFTDimension.ClockTrace

namespace SFTDimension.Shear
open Bipartite Bridge BridgeGrowth Signed Signed.Effective BridgeTransport ClockTrace
open PreparedActualExistence PeriodicAction PlaqueAction
variable {d e k : Nat} {P : Mat d d} {Q : Mat e e} {R : Mat d e} {S : Mat e d}

/-- A commutator difference between two time intertwiners is invisible
to all signed characters. No diagonalizability hypothesis. -/
theorem comm_transfer (p : Primitive P) (q : Primitive Q)
    (s t : Data P Q) (eq : s.k = t.k) (W : Mat d e)
    (h : ∀ x j, s.P x j + Q (W x) j = t.P x j + W (P x) j)
    (a : Attains P Q (integral s.P)) : Attains P Q (integral t.P) := by
  let D := sourceSide P Q
  let E := targetSide P Q
  have same := D.same E p (s:=s) (t:=t) (.inl (comm_obs D E s t eq W h))
  rw [attain_path (V:=s.iso.act) (map_rep s.P s.h.forward s.k) s.h.forward,
    ExactRange.marked p q s.iso] at a
  rw [attain_path (V:=t.iso.act) (map_rep t.P t.h.forward t.k) t.h.forward,
    ExactRange.marked p q t.iso]
  obtain ⟨b,hb,f⟩ := a
  exact ⟨b,hb,fun i hi z => (same i (by omega)).symm.trans (f i hi z)⟩

theorem connector_pull (w : Attains P Q (integral R)) {f : Nat} (Y : Mat e f) (G : Mat f f) :
    Strong (upper P (R.thenM Y) G) (upper Q Y G) := by
  obtain ⟨c,j,D,u,v⟩ := w
  have b : (P.pow j).thenM R = D := by
    apply Mat.ext; funext x
    exact (commute c j x).trans (v x)
  have f := BridgeProducts.left (Product.power P j) (R.thenM Y) G
  have t := BridgeProducts.left u Y G
  rw [←b] at t
  exact f.symm.trans t

theorem connector_read (p : Primitive P) (q : Primitive Q) (a : SE P Q R S k)
    (w : Strong (upper P R Q) (upper Q (Mat.id e) Q)) :
    Attains P Q (integral R) := by
  have y : PositiveEntry (Mat.id e) := by
    let i : Fin e := ⟨0,q.1⟩
    exact ⟨i,i,by simp [mult,Mat.id,unitVec]⟩
  obtain ⟨L,h⟩ := w.product
  obtain ⟨D,T,E,rfl,u,v⟩ := restrict_product p q q q y h
  obtain ⟨_,m,b⟩ := PairedProduct.enrich u
  obtain ⟨_,r,g⟩ := PairedProduct.enrich v
  let s : Data P Q := ⟨_,_,0,m,by rw [Nat.zero_add]; exact b.se⟩
  let t : Data P Q := ⟨_,_,0,k+r,by rw [Nat.zero_add]; exact compose_se a g.se⟩
  have e1 (x : Vec d) (j : Fin e) :
      s.P x j + Q (T x) j = t.P x j + T (P x) j := by
    have z := congrArg (fun z => bot (d:=e) (e:=e) z j)
      ((BridgeProducts.shift_equivalence h).choose_spec.choose_spec.forward
        (cat x (fun _ : Fin e => 0)))
    simp only [upper,top_cat,bot_cat,Mat.zero,Mat.id,Int.add_zero] at z
    change D x j + Q (T x) j = E (R x) j + T (P x) j
    exact z.symm.trans (Int.add_comm _ _)
  exact Attains.cancel_right v a.forward
    (comm_transfer p q s t rfl T e1 (Attains.of_product u))

theorem connector_iff (p : Primitive P) (q : Primitive Q) (v : Data P Q) :
    Strong (upper P v.P Q) (upper Q (Mat.id e) Q) ↔
      ∃ F : BlockIso P Q, canonical F = v.iso.act := by
  rw [realizes_iff_path,←attain_path (V:=v.iso.act) (map_rep v.P v.h.forward v.k) v.h.forward]
  exact ⟨connector_read p q v.h,fun a => connector_pull a (Mat.id e) Q⟩

#print axioms connector_iff
end SFTDimension.Shear

namespace SFTDimension.Shear
open Bipartite Bridge MultiBridgeImage Signed Signed.Effective
variable {d e f k : Nat} {P : Mat d d} {Q : Mat e e} {R : Mat d e} {S : Mat e d}

theorem connector_se (a : SE P Q R S k) (Y : Mat e f) (G : Mat f f) :
    SE (upper P (R.thenM Y) G) (upper Q Y G)
      (upper R (zero d f) (Mat.id f)) (upper S (bridgePower Q Y G k) (G.pow k)) k := by
  have t : P.thenM R = R.thenM Q := Mat.ext (funext a.forward)
  have w : Q.thenM S = S.thenM P := Mat.ext (funext a.backward)
  have u : R.thenM S = P.pow k := Mat.ext (funext a.rs)
  have v : S.thenM R = Q.pow k := Mat.ext (funext a.sr)
  have l : G.thenM (G.pow k) = (G.pow k).thenM G := Mat.ext (funext (G.pow_turn k))
  have z : (upper Q Y G).thenM ((upper Q Y G).pow k) =
      ((upper Q Y G).pow k).thenM (upper Q Y G) := Mat.ext (funext ((upper Q Y G).pow_turn k))
  rw [power_upper,Bridge.product,Bridge.product] at z
  have b := (BridgeDecompose.upper_injective z).2.1
  have c (m : Nat) : bridgePower P (R.thenM Y) G m = R.thenM (bridgePower Q Y G m) := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [bridgePower,bridgePower,ih]
      have h : (P.pow m).thenM R = R.thenM (Q.pow m) := Mat.ext (funext (Dim.commute_pow R a.forward m))
      change plus (((P.pow m).thenM R).thenM Y) _ = _
      rw [h]
      rfl
  constructor
  · have eq : (upper P (R.thenM Y) G).thenM (upper R (zero d f) (Mat.id f)) =
        (upper R (zero d f) (Mat.id f)).thenM (upper Q Y G) := by simp [Bridge.product,t]
    exact fun x => congrArg (fun M => M.act x) eq
  · have eq : (upper Q Y G).thenM (upper S (bridgePower Q Y G k) (G.pow k)) =
        (upper S (bridgePower Q Y G k) (G.pow k)).thenM (upper P (R.thenM Y) G) := by
      rw [Bridge.product,Bridge.product,w,l,b,←v]
      rfl
    exact fun x => congrArg (fun M => M.act x) eq
  · have eq : (upper R (zero d f) (Mat.id f)).thenM (upper S (bridgePower Q Y G k) (G.pow k)) =
        (upper P (R.thenM Y) G).pow k := by simp [Bridge.product,power_upper,c,u]
    exact fun x => congrArg (fun M => M.act x) eq
  · have eq : (upper S (bridgePower Q Y G k) (G.pow k)).thenM (upper R (zero d f) (Mat.id f)) =
        (upper Q Y G).pow k := by simp [Bridge.product,power_upper,v]
    exact fun x => congrArg (fun M => M.act x) eq

theorem connector_decision (p : Primitive P) (q : Primitive Q) (v : Data P Q) :
    let A := upper P v.P Q
    let B := upper Q (Mat.id e) Q
    RawMatrixDecision.ShiftEquivalent (mult A) (mult B) ∧
      (RawMatrixDecision.SSE (mult A) (mult B) ↔ Compatible v.iso) := by
  dsimp only
  rw [RawMatrixDecision.shift_iff,RawMatrixDecision.sse_iff,
    RawMatrixDecision.write_mult,RawMatrixDecision.write_mult,
    connector_iff p q v,ExactRange.canonical_range p q]
  exact ⟨⟨_,_,_,connector_se v.h (Mat.id e) Q⟩,Iff.rfl⟩

#print axioms connector_decision
end SFTDimension.Shear
