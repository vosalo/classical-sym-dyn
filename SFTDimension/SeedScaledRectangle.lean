import SFTDimension.SeedScaledPhysicalBurst

/-! The two roots of a deep monomial are split unevenly. The first
root spends the entire source weight; the second uses a protected
zero-weight mark. The chart conjugations retain the individual cap. -/
namespace SFTDimension.HubChart
open Lean.Grind Semiring Std SeriesInverse SeriesDeterminant AnalyticMatrix AnalyticSpare
open IntegralRounding (sum sum_zero sum_pick power_nonneg)
open Rectangle Rectangle.Positive RankFreeCapNorm RankFreeDiscountNorm
open RankFreeEntryDet RankFreeReferenceAdjugate AnalyticSpareBounds
set_option linter.unusedSectionVars false
attribute [local instance] Semiring.natCast Ring.intCast

variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {d h : Nat} {r b e δ : K} {w : Fin d→Nat}
local infixl:70 " ⊙ " => SeriesDeterminant.compose
local infixl:65 " +ₘ " => AnalyticMatrix.add
local infixl:65 " -ₘ " => AnalyticMatrix.sub

theorem sparse_discount (rp : 0≤r) (ep : 0≤e)
    (i j : Fin d) {x : Nat→K}
    (m : ∀ n,mass r x n≤e*r^(w j)) :
    Discount r e w (sparse i j x) := by
  intro n a c
  unfold sparse; split
  · next eq =>
    rw [eq.2]; exact m n
  · rw [SeriesDeterminant.mass_zero]
    exact OrderedRing.mul_nonneg ep (power_nonneg rp _)

theorem mass_atom_bound (rp : 0≤r) (k : Nat) (s : Bool) (n : Nat) :
    mass r (atom (K:=K) k s) n≤r^k := by
  cases s
  · have eq : atom (K:=K) k false=powerTerm K k := by funext l; simp [atom,powerTerm]
    rw [eq]; exact powerTerm_mass rp _ n
  · have eq : weight r (atom (K:=K) k true)=weight r (powerTerm K k) := by
      funext l; unfold weight atom powerTerm; split <;> simp only [if_true,mag_neg]
    unfold mass; rw [eq]; exact powerTerm_mass rp _ n

theorem firstRect_scaled (rp : 0≤r) (bp : 0≤b) (ep : 0≤e)
    {P : M Int d} (chart : RightWeightBound r b (fun j=>r^w j) (sc P))
    (i p : Fin d) {x : Nat→Int} (m : ∀n,mass r (castLabel x) n≤e*r^(w i)) :
    Discount r (e*b) w (sc (firstRect P i p x)) := by
  unfold firstRect
  rw [sc_comp,sc_sparse]
  exact ((sparse_discount rp ep p i m).entryCaps rp ep).right_weighted rp bp ep
    (fun _=>power_nonneg rp _) chart |>.2

theorem secondRect_scaled (rp : 0≤r) (ep : 0≤e)
    {Q : M Int d} (chart : NormBound r b (sc Q))
    (p q j : Fin d) {y : Nat→Int} (zp : w p=0) (zq : w q=0)
    (m : ∀n,mass r (castLabel y) n≤e) :
    Discount r (b*(e+e)) w (sc (secondRect Q p q j y)) := by
  unfold secondRect
  rw [sc_comp,sc_sub,sc_sparse,sc_sparse]
  have g : Discount r e w (sparse j p (castLabel y)) :=
    sparse_discount rp ep j p (by rw [zp,pow_zero,mul_one]; exact m)
  have f : Discount r e w (sparse j q (castLabel y)) :=
    sparse_discount rp ep j q (by rw [zq,pow_zero,mul_one]; exact m)
  exact (g.add rp f.neg).left_mul rp (by grind) chart

theorem SourceDelayed.unweighted {Y : M Int d} (p : SourceDelayed w h Y) :
    SeriesDeterminant.Delayed h Y := by
  intro i j n hn
  exact p j i n (by dsimp only; omega)

namespace ProtectedHub
variable {L : CopyLayout d} {T : Twins L} {V : M Int d} (H : ProtectedHub L T V)

/-- Only four chart estimates are needed; they concern the transpose
and not the ordinary row norm of the physical matrix. -/
structure ScaledChartMass (H : ProtectedHub L T V) (r b : K) (w : Fin d→Nat) : Prop where
  left : RightWeightBound r b (fun j=>r^w j) (sc H.Pleft)
  leftInv : NormBound r b (sc H.PleftInv)
  right : RightWeightBound r b (fun j=>r^w j) (sc H.Pright)
  rightInv : NormBound r b (sc H.PrightInv)

theorem frame_scaled_near {A F : M Int d}
    (rp : 0≤r) (bp : 0≤b) (ep : 0≤e)
    (chart : H.ScaledChartMass r b w)
    (hub : w H.hub=0) (new : ∀i,L.old i=false→w i=0)
    (p : SourceScaledNear w h r e F A) :
    SourceScaledNear w h r (b*e*b) (H.frame F) (H.frame A) := by
  have eq : H.frame A -ₘ H.frame F=H.Pleft ⊙ (A -ₘ F) ⊙ H.PrightInv :=
    sandwich_difference _ _ _ _
  have f := H.filtered_charts w hub new
  constructor
  · rw [eq]; exact (SourceDelayed.comp_right f.1 p.delayed).comp_left
  · rw [eq,sc_comp,sc_comp,←mul_assocM]
    have z := p.discount.left_mul rp ep chart.rightInv
    exact ((z.entryCaps rp (OrderedRing.mul_nonneg bp ep)).right_weighted rp bp
      (OrderedRing.mul_nonneg bp ep) (fun _=>power_nonneg rp _) chart.left).2

theorem frame_filtered {F : M Int d} (hub : w H.hub=0)
    (new : ∀i,L.old i=false→w i=0) (f : SourceFiltered w F) :
    SourceFiltered w (H.frame F) := by
  have p := H.filtered_charts w hub new
  exact (p.1.comp f).comp p.2.2.2

end ProtectedHub

/-- Uniform per-source estimate for the actual rectangle factors. -/
theorem scaled_halves {P Q : M Int d} (rp : 0≤r) (r1 : r≤1) (bp : 0≤b)
    (Pcap : RightWeightBound r b (fun j=>r^w j) (sc P))
    (Qcap : NormBound r b (sc Q))
    (Pf : SourceFiltered w P)
    (i j p q : Fin d) (zp : w p=0) (zq : w q=0)
    (k : Nat) (late : h+h+w i≤k) (s : Bool) :
    let X := firstRect P i p (powerTerm Int (h+w i))
    let Y := secondRect Q p q j (atom (K:=Int) (k-(h+w i)) s)
    SourceDelayed w h X ∧ SourceDelayed w h Y ∧
    Discount r ((b+b)*r^h) w (sc X) ∧ Discount r ((b+b)*r^h) w (sc Y) := by
  dsimp only
  have hd : h≤k-(h+w i) := by omega
  have hp := power_nonneg (K:=K) rp h
  have xlate := firstRect_weighted Pf i p (powerTerm Int (h+w i)) (powerTerm_delay _ _)
  have ylate := secondRect_weighted (w:=w) (h:=h) Q p q j
      (atom (K:=Int) (k-(h+w i)) s)
      (by rw [zp,Nat.add_zero]; exact delay_atom _ _ _ hd)
      (by rw [zq,Nat.add_zero]; exact delay_atom _ _ _ hd)
  refine ⟨xlate,ylate,?_,?_⟩
  · have x := firstRect_scaled (w:=w) rp bp hp Pcap i p (x:=powerTerm Int (h+w i))
        (by rw [cast_power,←pow_add]; exact powerTerm_mass rp _)
    apply x.mono rp
    have t := OrderedRing.mul_nonneg bp hp
    grind
  · have y := secondRect_scaled (w:=w) rp hp Qcap p q j
      (y:=atom (K:=Int) (k-(h+w i)) s) zp zq
      (by intro n; rw [cast_atom]; exact IsPreorder.le_trans _ _ _ (mass_atom_bound rp _ _ _) (pow_antitone rp r1 hd))
    apply y.mono rp
    grind

#print axioms ProtectedHub.frame_scaled_near
#print axioms scaled_halves
end SFTDimension.HubChart
