import SFTDimension.StreamReplaced

/-!
# Two-slot polynomial frames for Lemma 5.1

For a fixed pair of exponents p,q we approximate the four-letter
factorization of diag(1+t^(p+q), (1+t^(p+q))⁻¹). We track the word
class, not just its matrix. The approximation index can be raised
without disturbing the word class at any earlier precision.
-/
namespace SFTDimension.Stream.SeriesSlot
open Whitehead PresentationModel Precision LayerSymbol DirectCut Shear Recut
open Lean.Grind AddCommMonoid AddCommGroup

variable {d n k p q : Nat}

def unitAt (r : Nat) : Hom T T := (Hom.ident T).plus (T.power r)

theorem unitDelay (r : Nat) : Delayed r (unitAt r) :=
  fun x => add_deep ⟨x,rfl⟩

theorem unitOne {r : Nat} (hr : 1 ≤ r) : Delayed 1 (unitAt r) :=
  fun x => Precision.drop (unitDelay r x) hr

def inverseAt (r k : Nat) : Hom T T := DirectCut.trunc (unitAt r) k

theorem invert {r : Nat} (hr : 1 ≤ r) (k : Nat) (z : T) :
    Cong k (unitAt r (inverseAt r k z)) z := approx (unitOne hr) k z

theorem inverseCong {r j : Nat} (hr : 1 ≤ r) (hk : n ≤ k) (hj : n ≤ j) :
    Match n (inverseAt r k) (inverseAt r j) :=
  fun x => cancel_cong (unitOne hr)
    ((Precision.drop (invert hr k x) hk).trans (Precision.drop (invert hr j x) hj).symm)

theorem invDelayAt {r : Nat} (hr : 1 ≤ r) (hk : r ≤ k) : Delayed r (inverseAt r k) :=
  fun x => (unitDelay r _).symm.trans (Precision.drop (invert hr k x) hk)

/-- Matrix product E(A) H(B) E(A/U)⁻¹ H(BU)⁻¹ with U = 1+AB. -/
def frame (d p q k : Nat) : Auto (Board d) :=
  ((E (M d) (T.power p)).comp (H (M d) (T.power q))).comp
    ((H (M d) ((T.power q).comp (unitAt (p+q)))).comp
      (E (M d) ((T.power p).comp (inverseAt (p+q) k)))).inv

def approxDiag (d r k : Nat) (z : Board d) : Board d :=
  (z.1,unitAt r z.2.1,inverseAt r k z.2.2)

private theorem before (hp : 1 ≤ p+q) (k : Nat) (x y : T) :
    let a := x + T.power p (inverseAt (p+q) k y)
    let b := y + T.power q (unitAt (p+q) a)
    Cong k (x + T.power p (y + T.power q x)) (unitAt (p+q) a) ∧
    Cong k (y + T.power q x) (inverseAt (p+q) k b) := by
  intro a b
  have high : Cong k (x + T.power p (y + T.power q x)) (unitAt (p+q) a) := by
    unfold a
    rw [(unitAt (p+q)).add,(unitAt (p+q)).power,(T.power p).add,add_comm (T.power p y),←add_assoc,←DirectCut.power_add]
    exact (Cong.refl _ (unitAt (p+q) x)).add (map_cong (T.power p) (invert hp k y).symm)
  refine ⟨high,?_⟩
  apply cancel_cong (unitOne hp)
  apply Cong.trans _ (invert hp k b).symm
  have per : unitAt (p+q) (y + T.power q x) =
      y + T.power q (x + T.power p (y + T.power q x)) := by
    change y + T.power q x + T.power (p+q) (y + T.power q x) = _
    rw [Nat.add_comm p q,DirectCut.power_add,(T.power q).add x,add_assoc]
  rw [per]
  exact (Cong.refl _ y).add (map_cong (T.power q) high)

theorem frameDiag (hp : 1 ≤ p+q) (k : Nat) (z : Board d) :
    Cong k ((frame d p q k).f z) (approxDiag d (p+q) k z) := by
  let B := (H (M d) ((T.power q).comp (unitAt (p+q)))).comp
      (E (M d) ((T.power p).comp (inverseAt (p+q) k)))
  suffices ∀ w, Cong k ((frame d p q k).f (B.f w)) (approxDiag d (p+q) k (B.f w)) by
    have e := this (B.g z)
    rwa [B.right] at e
  rintro ⟨c,x,y⟩
  change Cong k ((E (M d) _).f ((H (M d) _).f (B.g (B.f (c,x,y))))) _
  rw [B.left,h_eval,e_eval]
  unfold B
  rw [comp_apply,e_eval,h_eval]
  have h := before hp k x y
  exact cong_direct (.refl _ c) (cong_direct h.1 h.2)

theorem frameCong {j : Nat} (hp : 1 ≤ p+q) (hk : n+1 ≤ k) (hj : n+1 ≤ j) :
    EqualAt n (frame d p q k) (frame d p q j) :=
  ((eq_upper (DirectCut.refl _ _)).mul (eq_lower (DirectCut.refl _ _))).mul
    ((eq_lower (DirectCut.refl _ _)).mul (eq_upper (u := (T.power p).comp (inverseAt (p+q) k)) (v := (T.power p).comp (inverseAt (p+q) j))
      (fun z => map_cong (T.power p) (inverseCong hp hk hj z)))).inv

def commWord (j : Fin d) (p q : Nat) : Word d :=
  Poly.up (triple j) p * Poly.lo (triple j) q *
    ((Poly.lo (triple j) q * Poly.up (triple j) p)⁻¹)

theorem frameComm (j : Fin d) (hp : n+1 = p+q) (hk : n+1 ≤ k) :
    EqualAt n (frame d p q k) (run (commWord j p q)) := by
  rw [commWord,run_mul,run_mul,run_inv,run_mul,run_up,run_lo]
  have e : Delayed (n+1) (inverseAt (p+q) k) := by
    rw [hp] at hk ⊢
    exact invDelayAt (by omega) hk
  have f : Delayed (n+1) (unitAt (p+q)) := by rw [hp]; exact unitDelay _
  exact ((eq_upper (DirectCut.refl _ _)).mul (eq_lower (DirectCut.refl _ _))).mul
    ((eq_lower (u := (T.power q).comp (unitAt (p+q))) (v := T.power q) (fun z => map_cong (T.power q) (f z))).mul
      (eq_upper (u := (T.power p).comp (inverseAt (p+q) k)) (v := T.power p) (fun z => map_cong (T.power p) (e z)))).inv

theorem commValue (j : Fin d) (hp : n+1 = p+q) :
    Poly.pr n false (commWord j p q) = power (Poly.roots (triple j) n).generator q := by
  unfold commWord
  rw [show (Poly.lo (triple j) q * Poly.up (triple j) p)⁻¹ =
    (Poly.up (triple j) p)⁻¹ * (Poly.lo (triple j) q)⁻¹ from rfl,
    Poly.pmul,Poly.pmul,Poly.pmul,Poly.pinv,Poly.pinv,←Laws.assoc]
  exact (Poly.roots (triple j) n).layer (i:=0) (j:=1) (by decide) hp

/-- The two frames have equal diagonal approximation, since their
exponent totals agree. Their opposite-root brackets differ by one. -/
def eight (d p q k : Nat) : Auto (Board d) :=
  (frame d p (q+1) k).comp (frame d (p+1) q k).inv

theorem eightDelay (p q k : Nat) : Delayed k (eight d p q k).f := by
  intro z
  let A := frame d (p+1) q k
  have x := frameDiag (p:=p) (q:=q+1) (by omega) k (A.g z)
  have y := frameDiag (p:=p+1) (q:=q) (by omega) k (A.g z)
  rw [show p+1+q = p+(q+1) by omega,show (frame d (p+1) q k).f (A.g z) = z from A.right z] at y
  exact x.trans y.symm

theorem eightCong {j : Nat} (hk : n+1 ≤ k) (hj : n+1 ≤ j) :
    EqualAt n (eight d p q k) (eight d p q j) :=
  (frameCong (p:=p) (q:=q+1) (by omega) hk hj).mul
    (frameCong (p:=p+1) (q:=q) (by omega) hk hj).inv

theorem eightSymbol (j : Fin d) (sum : n = p+q) (hk : n+1 ≤ k) :
    EqualAt n (eight d p q k) (run (Poly.symbol (triple j) n)) := by
  have a : n+1 = p+(q+1) := by omega
  have b : n+1 = p+1+q := by omega
  apply ((frameComm j a hk).mul (frameComm j b hk).inv).trans
  refine ⟨commWord j p (q+1) * (commWord j (p+1) q)⁻¹,_,?_,rfl,Poly.pe.mp ?_⟩
  · rw [run_mul,run_inv]
  · rw [Poly.pmul,Poly.pinv,commValue j a,commValue j b,Poly.symbol_exact,
      Nat.add_comm q 1,LayerSymbol.power_add,Laws.assoc,Laws.right_inv,Laws.mul_one,
      power,power,Laws.one_mul]

end SFTDimension.Stream.SeriesSlot
