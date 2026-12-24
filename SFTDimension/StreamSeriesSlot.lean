import SFTDimension.StreamFrame

/-!
# Two-slot representatives at every higher cutoff

For fixed low and high precisions the output is a single sequence of
bounded digits, independent of how far out the geometric inverses are
taken. At each higher cutoff it gives a polynomial product on the same
two slots, agreeing with the identity through that cutoff and with the
required word class through the original high precision.

These are finite algebraic statements. They carry no real norm bounds.
-/
namespace SFTDimension.Stream.SeriesSlot
open Whitehead PresentationModel Precision LayerSymbol DirectCut Shear Recut
open Lean.Grind AddCommMonoid AddCommGroup

variable {d n k l h : Nat} {U V X Y : Auto (Board d)}

def repeatA (U : Auto (Board d)) : Nat → Auto (Board d)
  | 0 => ident _
  | n+1 => (repeatA U n).comp U

theorem repeated (e : EqualAt n U V) (a : Nat) :
    EqualAt n (repeatA U a) (repeatA V a) := by
  induction a with
  | zero => exact ⟨1,1,rfl,rfl,.r _⟩
  | succ a i => exact i.mul e

theorem repeatRun (w : Word d) (a : Nat) :
    repeatA (run w) a = run (power w a) := by
  induction a with
  | zero => rfl
  | succ a i => rw [repeatA,power,run_mul,i]

theorem delayMul (e : Delayed k U.f) (f : Delayed k V.f) :
    Delayed k (U.comp V).f := fun z => (e (V.f z)).trans (f z)

theorem delayRepeat (e : Delayed k U.f) (a : Nat) :
    Delayed k (repeatA U a).f := by
  induction a with
  | zero => exact fun _ => .refl _ _
  | succ a i => exact delayMul i e

/-- At each step n+1, the block uses exponent pairs (l,n-l+1)
and (l+1,n-l), with all four exponents at least l. -/
inductive Recipe (l : Nat) : Nat → Type where
  | start : Recipe l (2*l)
  | step {n} (prev : Recipe l n) (count : Nat) (lt : count < n+1) : Recipe l (n+1)

theorem Recipe.startBound (w : Recipe l h) : 2*l ≤ h := by
  induction w with
  | start => exact Nat.le_refl _
  | step _ _ _ i => exact Nat.le.step i

def Recipe.atCut (d k : Nat) : {h : Nat} → Recipe l h → Auto (Board d)
  | _, .start => ident _
  | n+1, .step prev a _ =>
    (repeatA (eight d l (n-l) k) a).comp (prev.atCut d k)

theorem Recipe.delay (w : Recipe l h) (d k : Nat) :
    Delayed k (w.atCut d k).f := by
  induction w with
  | start => exact fun _ => .refl _ _
  | step prev a _ i => exact delayMul (delayRepeat (eightDelay _ _ _) a) i

theorem Recipe.coherent (w : Recipe l h) {r : Nat} (hk : n+1 ≤ k) (hr : n+1 ≤ r) :
    EqualAt n (w.atCut d k) (w.atCut d r) := by
  induction w with
  | start => exact ⟨1,1,rfl,rfl,.r _⟩
  | step prev a _ i => exact (repeated (eightCong hk hr) a).mul i

private theorem next (j : Fin d) (hn : 0 < n) (bound : l ≤ n)
    (low : EqualAt (n-1) U V) (du : Delayed (n+1) U.f) (dv : Delayed (n+1) V.f) :
    ∃ a : Nat, a < n+1 ∧ EqualAt n U ((repeatA (eight d l (n-l) (n+1)) a).comp V) := by
  obtain ⟨u,v,rfl,rfl,r⟩ := low
  have iv : Delayed (n+1) (run v⁻¹).f := by rw [run_inv]; exact invDelay dv
  have last (i index : Idx d) :
      u.act (v⁻¹.act (Poly.unit index)) i n = Poly.unit index i n := by
    rw [←ins_unit,←run_code,low_run du _ _ _ (by omega),run_code,low_run iv _ _ _ (by omega)]
  obtain ⟨a,lt,rel,_,_⟩ := Poly.lift_word (triple j) hn r last
  have b := repeated (eightSymbol j (p:=l) (q:=n-l) (n:=n) (by omega) (Nat.le_refl _)) a
  rw [repeatRun] at b
  refine ⟨a,lt,?_⟩
  have ev : EqualAt n (run v) (run v) := ⟨v,v,rfl,rfl,.r _⟩
  exact EqualAt.trans ⟨u,_,rfl,rfl,rel⟩ (b.symm.mul ev)

/-- The finite-precision version of Lemma 5.1. The input word equality
at precision 2*l and matrix equality to identity at precision h suffice.
The output uses a fixed third index only in the proof of generation.
Every factor in every resulting recipe acts on the two added slots. -/
theorem represent (j : Fin d) (hl : 1 ≤ l) (le : 2*l ≤ h)
    (low : EqualAt (2*l-1) U V) (du : Delayed h U.f) (dv : Delayed h V.f) :
    ∃ w : Recipe l h, ∀ k : Nat, h ≤ k →
      EqualAt (h-1) U ((w.atCut d k).comp V) := by
  induction le with
  | refl => exact ⟨.start,fun _ _ => low⟩
  | @step n le ih =>
    obtain ⟨w,e⟩ := ih (fun z => Precision.drop (du z) (by omega))
      (fun z => Precision.drop (dv z) (by omega))
    have wl := w.startBound
    obtain ⟨a,lt,eq⟩ := next (l:=l) (n:=n) j (by omega) (by omega) (e (n+1) (by omega))
      du (delayMul (w.delay _ _) dv)
    refine ⟨.step w a lt,?_⟩
    intro k hk
    have same := (Recipe.step w a lt).coherent (d:=d) (Nat.le_refl (n+1)) hk
    have sv : EqualAt n V V := by
      obtain ⟨_,v,_,rfl,_⟩ := low
      exact ⟨v,v,rfl,rfl,.r _⟩
    apply EqualAt.trans _ (same.mul sv)
    rw [Recipe.atCut,Precision.assoc]
    exact eq

/-- Single residual, with explicit high-precision normal correction,
valid for every larger cutoff. -/
theorem removeResidual (j : Fin d) (hl : 1 ≤ l) (le : 2*l ≤ h)
    (low : EqualAt (2*l-1) U (ident _)) (du : Delayed h U.f) :
    ∃ w : Recipe l h, ∀ k : Nat, h ≤ k →
      Delayed k (w.atCut d k).f ∧ Normal T h (U.comp (w.atCut d k).inv) := by
  obtain ⟨w,e⟩ := represent j hl le low du (fun _ => .refl _ _)
  refine ⟨w,fun k hk => ⟨w.delay _ _,?_⟩⟩
  have a := (e k hk).apart
  rw [show h-1+1 = h by omega] at a
  exact a

end SFTDimension.Stream.SeriesSlot
