import SFTDimension.StreamPrecision
import SFTDimension.DelaySortNormal

/-!
# Literal truncation of the two-slot identity word

All polynomial words in this file are in signed monomial letters.
For the geometric label we retain the successive terms
t^p, -t^(p+r), t^(p+2r), ... strictly below the cutoff. The
approximation used to prove existence in StreamFrame need only
agree with this truncation as an *elementary word* at the cutoff.
-/
namespace SFTDimension.Stream.SeriesSlot
open Whitehead PresentationModel Precision LayerSymbol DirectCut Shear Recut Interpolate
open Lean.Grind AddCommMonoid AddCommGroup

variable {d n k l h p q r : Nat} {U V : Auto (Board d)}

/-- Every letter is on the two slots and has degree in [l,k). -/
inductive Band (l k : Nat) : Word d → Prop where
  | one : Band l k 1
  | up (p : Nat) (s : Bool) (lo : l ≤ p) (hi : p < k) : Band l k (.e .a .b p s)
  | dn (p : Nat) (s : Bool) (lo : l ≤ p) (hi : p < k) : Band l k (.e .b .a p s)
  | mul {u v} : Band l k u → Band l k v → Band l k (u*v)

theorem Band.inv {u : Word d} (e : Band l k u) : Band l k u⁻¹ := by
  induction e with
  | one => exact .one
  | up p s lo hi => exact .up p (!s) lo hi
  | dn p s lo hi => exact .dn p (!s) lo hi
  | mul _ _ i j => exact .mul j i

theorem Band.repeated {u : Word d} (e : Band l k u) (a : Nat) : Band l k (power u a) := by
  induction a with
  | zero => exact .one
  | succ a i => exact i.mul e

theorem Band.late {u : Word d} (e : Band l k u) : Poly.DelaySort.Delayed l u := by
  induction e with
  | one => exact .one
  | up p s lo _ => exact .e _ _ _ _ lo
  | dn p s lo _ => exact .e _ _ _ _ lo
  | mul _ _ i j => exact .mul i j

def cutUp (d p k : Nat) : Word d := if p < k then Poly.E .a .b p else 1
def cutDn (d p k : Nat) : Word d := if p < k then Poly.E .b .a p else 1

/-- Geometric series starting at p with alternating signs and step r.
Fuel k suffices for truncation below k whenever r is positive. -/
def geometric (d p r k : Nat) : Nat → Word d
  | 0 => 1
  | a+1 => if p < k then Poly.E .a .b p * (geometric d (p+r) r k a)⁻¹ else 1

def frameCut (d p q k : Nat) : Word d :=
  cutUp d p k * cutDn d q k *
    ((cutDn d q k * cutDn d (q+(p+q)) k * geometric d p (p+q) k k)⁻¹)

def eightCut (d p q k : Nat) : Word d :=
  frameCut d p (q+1) k * (frameCut d (p+1) q k)⁻¹

def Recipe.cut (d k : Nat) : {h : Nat} → Recipe l h → Word d
  | _, .start => 1
  | n+1, .step prev a _ => power (eightCut d l (n-l) k) a * prev.cut d k

theorem upBand (hp : l ≤ p) : Band l k (cutUp d p k) := by
  rw [cutUp]; split
  · exact .up p false hp (by assumption)
  · exact .one

theorem dnBand (hp : l ≤ p) : Band l k (cutDn d p k) := by
  rw [cutDn]; split
  · exact .dn p false hp (by assumption)
  · exact .one

theorem geomBand (hp : l ≤ p) (a : Nat) : Band l k (geometric d p r k a) := by
  induction a generalizing p with
  | zero => exact .one
  | succ a i =>
    rw [geometric]; split
    · exact .mul (.up p false hp (by assumption)) (i (p:=p+r) (by omega)).inv
    · exact .one

theorem frameBand (hp : l ≤ p) (hq : l ≤ q) : Band l k (frameCut d p q k) :=
  .mul (.mul (upBand hp) (dnBand hq))
    (((dnBand hq).mul (dnBand (p:=q+(p+q)) (by omega))).mul (geomBand hp k)).inv

theorem Recipe.band (w : Recipe l h) (d k : Nat) : Band l k (w.cut d k) := by
  induction w with
  | start => exact .one
  | @step n prev a _ i =>
    have le := prev.startBound
    have t : Band l k (eightCut d l (n-l) k) :=
      .mul (frameBand (Nat.le_refl _) (by omega)) (frameBand (by omega) (by omega)).inv
    exact .mul (t.repeated a) i

theorem upGone (hp : n+1 ≤ p) (f : Hom T T) :
    EqualAt n (ident _) (E (M d) ((T.power p).comp f)) := by
  have z : ident (Board d) = E (M d) (Slots.nil T T) := by
    apply auto_ext
    rintro ⟨c,i,w⟩
    rw [e_eval]
    exact Prod.ext rfl (Prod.ext (add_zero _).symm rfl)
  rw [z]
  apply eq_upper
  intro x
  apply Cong.symm
  exact DirectCut.weaken (show Multiple p (T.power p (f x) - 0) from
    ⟨f x,by rw [sub_eq_add_neg,neg_zero,add_zero]⟩) hp

theorem upCut (j : Fin d) : EqualAt n (run (cutUp d p (n+1))) (E (M d) (T.power p)) := by
  rw [cutUp]; split
  · rw [show (Poly.E .a .b p : Word d) = Poly.up (triple j) p from rfl,run_up]
    exact eq_upper (DirectCut.refl _ _)
  · exact upGone (p:=p) (by omega) (Hom.ident T)

theorem dnCut (j : Fin d) : EqualAt n (run (cutDn d p (n+1))) (H (M d) (T.power p)) := by
  rw [cutDn]; split
  · rw [show (Poly.E .b .a p : Word d) = Poly.lo (triple j) p from rfl,run_lo]
    exact eq_lower (DirectCut.refl _ _)
  · have z : run (1 : Word d) = H (M d) (Slots.nil T T) := by
      apply auto_ext
      rintro ⟨c,i,w⟩
      rw [h_eval]
      exact Prod.ext rfl (Prod.ext rfl (add_zero _).symm)
    rw [z]
    apply eq_lower
    intro x
    apply Cong.symm
    exact DirectCut.weaken (show Multiple p (T.power p x - 0) from
      ⟨x,by rw [sub_eq_add_neg,neg_zero,add_zero]⟩) (by omega)

theorem geomStep (hr : 1 ≤ r) (p : Nat) :
    EqualAt n ((E (M d) (T.power p)).comp
      (E (M d) ((T.power (p+r)).comp (inverseAt r (n+1)))).inv)
      (E (M d) ((T.power p).comp (inverseAt r (n+1)))) := by
  let f := (T.power (p+r)).comp (inverseAt r (n+1))
  have eq : (E (M d) (T.power p)).comp (E (M d) f).inv =
      E (M d) ((T.power p).plus f.minus) := by
    rw [neg_e]
    apply auto_ext
    rintro ⟨c,i,z⟩
    rw [comp_apply,e_eval,e_eval,e_eval,Hom.plus_fn,add_assoc,add_comm (f.minus z)]
  rw [eq]
  apply eq_upper
  intro x
  have e := (map_cong (T.power p) (invert hr (n+1) x)).symm
  change Cong (n+1) (T.power p x)
    (T.power p (inverseAt r (n+1) x + T.power r (inverseAt r (n+1) x))) at e
  rw [(T.power p).add,←DirectCut.power_add] at e
  have b := e.add (Cong.refl _ (-f x))
  rw [add_assoc,show T.power (p+r) (inverseAt r (n+1) x) = f x from rfl,
    add_neg_cancel,add_zero] at b
  exact b

theorem geomCut (j : Fin d) (hr : 1 ≤ r) {a : Nat} (ha : n+1 ≤ p+a) :
    EqualAt n (run (geometric d p r (n+1) a))
      (E (M d) ((T.power p).comp (inverseAt r (n+1)))) := by
  induction a generalizing p with
  | zero => exact upGone (by omega) _
  | succ a i =>
    rw [geometric]; split
    · rw [run_mul,run_inv,show (Poly.E .a .b p : Word d) = Poly.up (triple j) p from rfl,run_up]
      exact ((eq_upper (DirectCut.refl _ _)).mul (i (p:=p+r) (by omega)).inv).trans (geomStep hr p)
    · exact upGone (by omega) _

theorem frameCutClass (j : Fin d) (hr : 1 ≤ p+q) :
    EqualAt n (run (frameCut d p q (n+1))) (frame d p q (n+1)) := by
  have eq : H (M d) ((T.power q).comp (unitAt (p+q))) =
      (H (M d) (T.power q)).comp (H (M d) (T.power (q+(p+q)))) := by
    apply auto_ext
    rintro ⟨c,i,z⟩
    rw [comp_apply,h_eval,h_eval,h_eval,Hom.comp_fn,unitAt,Hom.plus_fn,Hom.ident_fn,
      (T.power q).add,←DirectCut.power_add,add_assoc,add_comm (T.power q i)]
  rw [frame,eq,frameCut,run_mul,run_mul,run_inv,run_mul,run_mul]
  exact ((upCut j).mul (dnCut j)).mul
    (((dnCut j).mul (dnCut j)).mul (geomCut j hr (by omega))).inv

theorem eightCutClass (j : Fin d) :
    EqualAt n (run (eightCut d p q (n+1))) (eight d p q (n+1)) := by
  rw [eightCut,run_mul,run_inv]
  exact (frameCutClass j (p:=p) (q:=q+1) (by omega)).mul
    (frameCutClass j (p:=p+1) (q:=q) (by omega)).inv

theorem Recipe.cutClass (w : Recipe l h) (j : Fin d) :
    EqualAt n (run (w.cut d (n+1))) (w.atCut d (n+1)) := by
  induction w with
  | start => exact ⟨1,1,rfl,rfl,.r _⟩
  | @step i prev a _ ih =>
    rw [Recipe.cut,run_mul,←repeatRun,Recipe.atCut]
    exact (repeated (eightCutClass j) a).mul ih

theorem Recipe.cutDelay (w : Recipe l h) (j : Fin d) (k : Nat) :
    Delayed k (run (w.cut d k)).f := by
  cases k with
  | zero => exact fun _ => ⟨_,rfl⟩
  | succ n =>
    have e : Normal T (n+1) ((run (w.cut d (n+1))).comp (w.atCut d (n+1)).inv) :=
      (w.cutClass (n:=n) j).apart
    have r := delayMul e.delay (w.delay _ _)
    have c : ((run (w.cut d (n+1))).comp (w.atCut d (n+1)).inv).comp (w.atCut d (n+1)) =
        run (w.cut d (n+1)) :=
      auto_ext (fun x => congrArg (run (w.cut d (n+1))).f.fn ((w.atCut d (n+1)).left x))
    rwa [c] at r

/-- Coefficientwise identity of the entire loop on arbitrary streams.
The cutoff may be any integer strictly larger than the tested degree. -/
theorem Recipe.cutIdentity (w : Recipe l h) (j : Fin d) (x : Poly.V (Idx d)) (i : Idx d)
    (lt : n < k) : (w.cut d k).act x i n = x i n := by
  let trunc (z : Fin d → Nat → Int) : M d :=
    ⟨fun m i => if m ≤ n then z i m else 0,n,fun m hm => by funext i; exact if_neg (by omega)⟩
  let scalarCut (z : Nat → Int) : T :=
    ⟨fun m _ => if m ≤ n then z m else 0,n,fun m hm => by funext i; exact if_neg (by omega)⟩
  let z : Board d := (trunc (fun i => x (.old i)),scalarCut (x .a),scalarCut (x .b))
  have e : Poly.Same n (code z) x := by
    intro m t ht
    cases m <;> exact if_pos ht
  rw [← Poly.same_act _ e i n (Nat.le_refl n),low_run (w.cutDelay j k) _ _ _ lt]
  exact e i n (Nat.le_refl n)

theorem Recipe.cutAgreement (w : Recipe l h) (j : Fin d) (hh : 1 ≤ h) (hk : h ≤ k) :
    EqualAt (h-1) (run (w.cut d k)) (w.atCut d k) := by
  cases k with
  | zero => omega
  | succ n => exact (w.cutClass j).weaken (by omega)

end SFTDimension.Stream.SeriesSlot
