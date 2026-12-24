import SFTDimension.StreamFlatten

/-!
# From a physical cut to exact polynomial endpoints

On a board with d+2 positions assume the two exact maps supplied by the
cut have the Ready invariant. Take two comparison words, with every letter
late and the products intertwining up to precision h. The construction
uses two fresh coordinates. The residual loop word and both endpoint
words are genuine signed monomial words. The theorem uses no comparison
in the auxiliary Same relation as an input.
-/
namespace SFTDimension.Stream.SeriesSlot
open Whitehead PresentationModel Precision LayerSymbol DirectCut Shear Recut Interpolate
open Lean.Grind AddCommMonoid AddCommGroup

variable {d n k l h p q : Nat} {U V : Auto (Board d)} {W : Space}

def extendIdx (i : Idx d) : Idx (d+2) := .old (number i)

def extend : Word d → Word (d+2)
  | .one => 1
  | .e i j p s => .e (extendIdx i) (extendIdx j) p s
  | .mul u v => extend u * extend v

theorem extendLate {w : Word d} (e : Poly.DelaySort.Delayed l w) :
    Poly.DelaySort.Delayed l (extend w) := by
  induction e with
  | one => exact .one
  | e i j p s hp => exact .e _ _ _ _ hp
  | mul _ _ i j => exact .mul i j

theorem numInj : Function.Injective (number (d:=d)) := by
  intro i j e
  simpa only [pos_number] using congrArg position e

theorem packIns (i : Idx d) (x : T) : pack d (ins i x) = put (number i) x := by
  apply PresentationModel.ext
  intro t; funext j
  change code (ins i x) (position j) t = if j = number i then x.atN t 0 else 0
  rw [ins_code]
  have e : position j = i ↔ j = number i := by
    constructor
    · intro a
      rw [←a,number_pos]
    · rintro rfl; exact pos_number _
  simp only [e]

theorem projUnpack (i : Idx d) (x : M (d+2)) :
    proj i (unpack d x) = get (number i) x := by
  apply PresentationModel.ext
  intro t; funext j
  rw [show j=0 by omega]
  exact codeUnpack x i t

def extended (U : Auto (Board d)) := transfer (padded T (packed U))

theorem extendedApply (U : Auto (Board d)) (x : M (d+2)) (i z : T) :
    (extended U).f (x,i,z) = (pack d (U.f (unpack d x)),i,z) := rfl

theorem extendLetter (i j : Idx d) (p : Nat) :
    letter (extendIdx i) (extendIdx j) p = extended (letter i j p) := by
  by_cases e : i = j
  · subst j
    rw [letter,dif_pos rfl,letter,dif_pos rfl]
    apply auto_ext
    rintro ⟨x,a₀,b₀⟩
    rw [extendedApply,show (ident (Board d)).f (unpack d x) = unpack d x from rfl,packUnpack]
    rfl
  have g : extendIdx i ≠ extendIdx j := fun eq => e (numInj (Idx.old.inj eq))
  rw [letter,dif_neg g,letter,dif_neg e]
  apply auto_ext
  rintro ⟨x,a₀,b₀⟩
  rw [extendedApply]
  change (x + put (number i) (T.power p (get (number j) x)),a₀+0,b₀+0) =
    (pack d (unpack d x + ins i (T.power p (proj j (unpack d x)))),a₀,b₀)
  rw [Hom.add,packUnpack,packIns,projUnpack,add_zero,add_zero]

theorem extendRun (u : Word d) : run (extend u) = extended (run u) := by
  induction u with
  | one =>
    apply auto_ext
    rintro ⟨x,i,z⟩
    rw [extendedApply,show (run (.one : Word d)).f (unpack d x) = unpack d x from rfl,packUnpack]
    rfl
  | e i j p s =>
    cases s
    · exact extendLetter i j p
    · exact congrArg Auto.inv (extendLetter i j p)
  | mul u v a b =>
    rw [extend,run_mul,a,b]
    unfold extended
    rw [run,packedMul]
    rfl

theorem extendClass {u v : Word d} (hh : 1 ≤ h) (e : Poly.Rel (h-1) false u v) :
    EqualAt (h-1) (extended (run u)) (run (extend v)) := by
  rw [extendRun]
  exact atDepth hh (packedSame hh ⟨u,v,rfl,rfl,e⟩)

/-- The cut output Ready and the jet comparison have distinct roles.
Only the former is required to induce the prescribed isomorphism.
Each later pair of comparison representatives may change by any exact
elementary relation or insertion/deletion of letters at degrees ≥ h. -/
theorem readyWords (hl : 1 ≤ l) (le : 2*l ≤ h) (lk : 2*l ≤ k)
    (P Q : Presentation (Board d) W)
    (old : ∀ x, U.f (P.F x) = Q.F (V.f x))
    (act : ∀ x, Q.π (U.f x) = P.π x)
    (ready : Ready (2*l-1) k U V)
    (u v : Word d) (c : Poly.DelaySort.Delayed (2*l) u) (r : Poly.DelaySort.Delayed (2*l) v)
    (jet : ∀ x, Cong h ((run u).f (P.F x)) (Q.F ((run v).f x))) :
    let P' := (packedPres P).prepend T
    let Q' := (packedPres Q).prepend T
    ∃ (L R : Auto (direct T (M (d+2)))) (w : Recipe l h),
      (∀ x, L.f (P'.F x) = Q'.F (R.f x)) ∧
      (∀ x, Q'.π (L.f x) = P'.π x) ∧
      ∀ N : Nat, h ≤ N →
      Band l N (w.cut (d+2) N) ∧ Delayed N (run (w.cut (d+2) N)).f ∧
      ∀ u' v' : Word d, Poly.Rel (h-1) false u u' → Poly.Rel (h-1) false v v' →
      ∀ q : Nat, 2*q ≤ h →
      ∃ a b : Word (d+2), Poly.DelaySort.Delayed q a ∧ Poly.DelaySort.Delayed q b ∧
        run (a * extend u') = transfer (inside L) ∧
        run (b * (w.cut (d+2) N * extend v')) = transfer (inside R) := by
  intro P' Q'
  have hm : 1 ≤ 2*l := by omega
  have hh : 1 ≤ h := by omega
  obtain ⟨late,_,e⟩ := ready
  obtain ⟨L,R,w,eq,action,_,_,proof⟩ :=
    exactWords (d:=d+2) ⟨0,by omega⟩ hl le (packedPres P) (packedPres Q)
      (packed U) (packed V) (packedLink old) (packedAct act) (packedBack e)
      (packedSame hm e) (packedDelay (fun x => Precision.drop (late x) lk))
      (packed (run u)) (packed (run v)) (packedNormal (wordNormal c))
      (packedNormal (wordNormal r)) (packedJet jet)
  refine ⟨L,R,w,eq,action,?_⟩
  intro N hN
  obtain ⟨band,dl,finish⟩ := proof N hN
  refine ⟨band,dl,?_⟩
  intro u' v' cu cv q hq
  exact finish _ _ (extendClass hh cu) (extendClass hh cv) q hq

end SFTDimension.Stream.SeriesSlot
