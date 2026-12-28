import SFTDimension.ShiftedSupply
import SFTDimension.PositiveSupply
import SFTDimension.RectPhysicalRoute

/-! A genuinely relative buffer criterion, with a single common legal
preparation for an entire supplied signed finite route. -/
namespace SFTDimension.Rectangle.Positive
open SFTDimension.Supply Retiming
variable {d : Nat} {s : Fin d} {F : Family} {e : Fin d→Nat} {X Y Z : Counts d}

def RelativeBuffered (F : Family) (s : Fin d) (e : Fin d→Nat) (X : Counts d) : Prop :=
  ∃ A : Counts d, F.Ready s e A ∧ FiniteTable A ∧
    (∀ j : Edge d,j.src=s→A j=X j) ∧
    ∀ j, X j<A j → ∃ C b : Nat,
      (j.dst≠s→0<b ∧ 0<A ⟨s,j.dst,b-1⟩) ∧
      e j.src + F.threshold C 0 b≤j.extra ∧
      (F.v^(j.extra-e j.src+1):Nat)*(A j-X j)≤((C*F.u^(j.extra-e j.src+1):Nat):Int)

theorem relative_self (a : F.Ready s e X) (f : FiniteTable X) : RelativeBuffered F s e X :=
  ⟨X,a,f,fun _ _=>rfl,fun _ h=>False.elim (Int.lt_irrefl _ h)⟩

theorem RelativeBuffered.absorb (h : RelativeBuffered F s e X) (f : Poly X) :
    ∃ n : Nat, ∀ q≥n, Good (F.prepared s e q X) := by
  obtain ⟨A,a,fa,k,r⟩ := h
  obtain ⟨n,hx⟩ := f
  obtain ⟨m,ha⟩ := poly_of_good a.good fa
  refine ⟨m+n,fun q hq=>F.absorb s e q a k ?_⟩
  intro j hj
  obtain ⟨C,b,hb,hl,hr⟩ := r j hj
  have hq' : j.extra<q := by
    apply Nat.lt_of_not_ge; intro p
    rw [hx j (by omega),ha j (by omega)] at hj
    omega
  have hne : j.src≠s := by
    intro eq
    have := k j eq
    omega
  have z := F.uniform_relative C (e j.src) b s j.src j.dst e A a hne rfl hb j.extra q hl hq'
  have w := Int.le_trans hr z
  have pos : (0:Int)<(↑(F.v^(j.extra-e j.src+1)) : Int) := by
    have := Nat.pow_pos F.pos (n:=j.extra-e j.src+1)
    omega
  exact Int.le_of_mul_le_mul_left w pos

inductive RelativeRoute (F : Family) (s : Fin d) (e : Fin d→Nat) : Counts d→Counts d→Prop where
  | done {X} (hx : RelativeBuffered F s e X) : RelativeRoute F s e X X
  | step {X Y Z} (hx : RelativeBuffered F s e X) (p : Step s X Y)
      (k : RelativeRoute F s e Y Z) : RelativeRoute F s e X Z

theorem RelativeRoute.transport (h : RelativeRoute F s e X Z) (f : Poly X) :
    ∃ n : Nat,∀ q≥n,Good (F.prepared s e q X) ∧ Chain (F.prepared s e q X) (F.prepared s e q Z) := by
  induction h with
  | done hx =>
    obtain ⟨n,u⟩ := hx.absorb f
    exact ⟨n,fun q hq=>⟨u q hq,.refl _⟩⟩
  | step hx p _ ih =>
    obtain ⟨n,u⟩ := hx.absorb f
    obtain ⟨m,v⟩ := ih (p.poly f)
    refine ⟨n+m,fun q hq=>?_⟩
    have a := u q (by omega)
    obtain ⟨b,c⟩ := v q (by omega)
    exact ⟨a,(p.transport f a b).trans c⟩

theorem RelativeRoute.chain (h : RelativeRoute F s e X Z) (f : FiniteTable X)
    (a : F.Ready s e X) (b : F.Ready s e Z) : Chain X Z := by
  obtain ⟨n,u⟩ := h.transport (poly_of_good a.good f)
  exact (Chain.step (F.legal s e n a)).trans
    ((u n (Nat.le_refl _)).2.trans (.back (.step (F.legal s e n b))))

#print axioms RelativeRoute.chain
end SFTDimension.Rectangle.Positive

namespace SFTDimension.HubChart
open Lean.Grind Semiring Std SeriesInverse SeriesDeterminant AnalyticMatrix AnalyticSpare
open Rectangle Rectangle.Positive
variable {d h : Nat} {s : Fin d} {A B : M Int d} {l : List (M Int d)}
    {F : Supply.Family} {e : Fin d→Nat}

theorem MatrixRoute.relative (p : MatrixRoute s h A B l) (hh : 0<h)
    (id : ∀ i j,A i j 0=I i j 0)
    (last : RelativeBuffered F s e (read_presentation B))
    (buffer : ∀ X∈l,RelativeBuffered F s e (read_presentation X)) :
    RelativeRoute F s e (read_presentation A) (read_presentation B) := by
  induction p with
  | nil => exact .done last
  | cons m _ ih =>
    exact .step (buffer _ List.mem_cons_self) (m.to_graph hh id)
      (ih (fun i j=>(m.early i j 0 hh).symm.trans (id i j)) last (fun X h=>buffer X (List.mem_cons_of_mem _ h)))

#print axioms MatrixRoute.relative
end SFTDimension.HubChart
