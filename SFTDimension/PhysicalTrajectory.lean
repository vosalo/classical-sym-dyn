import SFTDimension.PhysicalCoefficient
import SFTDimension.ConjugacyFront

/-!
Physical operator trajectories, with both row and column steps.
Agreement of the initial segment follows from delay. A coefficient
bound is needed only for a loss relative to one reference table.
No positivity assumption on any intermediate signed table is used.
-/
namespace SFTDimension.Stream.Physical
open Whitehead PresentationModel Precision LayerSymbol DirectCut Shear SeriesSlot
open Lean.Grind AddCommMonoid AddCommGroup
open Rectangle Rectangle.Positive.Coeff
variable {e h : Nat} {s : Fin (e+2)} {A B C : Counts (e+2)}

inductive OperatorStep (h : Nat) (s : Fin (e+2)) (A B : Counts (e+2)) : Prop where
  | left {Y P : Hom (Board e) (Board e)} {m : Fin 4 → Idx e}
      (hm : Function.Injective m) (hp : Supports m P) (r : Shear.Rect P Y)
      (d : Deep h Y) (a : Acts Y A B)
      (fix : Kills (proj (position s)) Y)
  | right {Y P : Hom (Board e) (Board e)} {m : Fin 4 → Idx e}
      (hm : Function.Injective m) (hp : Supports m P) (r : Shear.Rect P Y)
      (d : Deep h Y) (a : Acts Y (transpose A) (transpose B))
      (fix : ∀ i : Edge (e+2), i.src = s → A i = B i)

theorem OperatorStep.convert (hh : 0 < h) (z : OperatorStep h s A B) :
    Positive.Step s A B := by
  cases z with
  | left hm hp r d a fix =>
    obtain ⟨sig,_,p⟩ := signed_action hm hp r d hh a
    apply Rectangle.Positive.Coeff.left p sig
    intro i eq
    rw [coeff,code,eq,fix]
    rfl
  | right hm hp r d a fix =>
    obtain ⟨sig,_,p⟩ := signed_action hm hp r d hh a
    exact Rectangle.Positive.Coeff.right p sig fix

theorem OperatorStep.early (z : OperatorStep h s A B)
    (i : Edge (e+2)) (hi : i.extra+1 < h) : A i = B i := by
  cases z with
  | left hm hp r d a fix =>
    obtain ⟨_,_,p⟩ := signed_action hm hp r d (by omega) a
    exact (short (w:=h-1) p (fun j hj => delayed_at d (by omega) _ _) i (by omega)).symm
  | right hm hp r d a fix =>
    obtain ⟨_,_,p⟩ := signed_action hm hp r d (by omega) a
    exact (short (w:=h-1) p (fun j hj => delayed_at d (by omega) _ _) i.rev
      (show i.extra < _ by omega)).symm

/-- Only sources are recorded, so concatenation has no duplicated boundary. -/
inductive Trajectory (h : Nat) (s : Fin (e+2)) :
    Counts (e+2) → Counts (e+2) → List (Counts (e+2)) → Prop where
  | nil {A : Counts (e+2)} : Trajectory h s A A []
  | cons {A B C : Counts (e+2)} {l} (a : OperatorStep h s A B) (b : Trajectory h s B C l) :
      Trajectory h s A C (A::l)

namespace Trajectory
variable {l k : List (Counts (e+2))} {H : Positive.Layout (e+2)} {R T : Counts (e+2)}

theorem trans (p : Trajectory h s A B l) (q : Trajectory h s B C k) :
    Trajectory h s A C (l ++ k) := by
  induction p with
  | nil => exact q
  | cons a _ ih => exact .cons a (ih q)

theorem early (p : Trajectory h s A B l) (i : Edge (e+2)) (hi : i.extra+1 < h) :
    A i = B i := by
  induction p with
  | nil => rfl
  | cons a _ ih => exact (a.early i hi).trans ih

theorem both (p : Trajectory h s A B l) (x : C ∈ l)
    (i : Edge (e+2)) (hi : i.extra+1 < h) : A i = C i ∧ B i = C i := by
  induction p with
  | nil => simp at x
  | cons a b ih =>
    rcases List.mem_cons.mp x with rfl|u
    · exact ⟨rfl,((a.early i hi).trans (b.early i hi)).symm⟩
    obtain ⟨f,g⟩ := ih u
    exact ⟨(a.early i hi).trans f,g⟩

theorem compare (hh : 0 < h) (p : Trajectory h H.s A (H.table T) l)
    (control : ∀ X ∈ l, H.Close R X ∨ H.Close T X) :
    H.Compare R T A := by
  generalize q : H.table T = B at p
  induction p with
  | nil => rw [←q]; exact .done
  | cons a _ ih =>
    exact .step (control _ List.mem_cons_self) (a.convert hh)
      (ih (fun X u => control X (List.mem_cons_of_mem _ u)) q)

/-- The denominator of the reference exponential is H.F.v.
The estimate can use a separate constant for each coefficient. -/
def Late (H : Positive.Layout (e+2)) (h : Nat) (R X : Counts (e+2)) : Prop :=
  ∀ i, h ≤ i.extra+1 → X i < H.table R i → ∃ D : Nat, H.bound D i ≤ i.extra ∧
    (H.F.v^(i.extra+1) : Nat) * (H.table R i - X i) ≤
      ((D*H.F.u^(i.extra+1) : Nat) : Int)

theorem close_of_late (a : Late H h R A)
    (b : ∀ i : Edge (e+2), i.extra+1 < h → H.table R i = A i) : H.Close R A := by
  intro i lt
  exact a i (Nat.le_of_not_gt fun t => (Int.ne_of_lt lt) (b i t).symm) lt

theorem join (hh : 0 < h) (p : Trajectory h H.s (H.table R) (H.table T) l)
    (a : H.Reserves R) (b : H.Reserves T)
    (same : ∀ i : Edge (e+2), i.src = H.s ∨ i.src = H.r → R i = T i)
    (control : ∀ X ∈ l, Late H h R X ∨ Late H h T X) :
    Positive.Join (H.old R) (H.old T) := by
  refine ⟨H,R,T,rfl,rfl,a,b,same,p.compare hh ?_⟩
  intro X u
  exact (control X u).imp
    (fun c => close_of_late c fun i t => (p.both u i t).1)
    (fun c => close_of_late c fun i t => (p.both u i t).2)

theorem conjugate {m n : Nat} {M : Mat m m} {N : Mat n n} {u : m ≤ e+2} {v : n ≤ e+2}
    (src : Move (Rectangle.unit M u) (lab (H.old R)))
    (dst : Move (Rectangle.unit N v) (lab (H.old T)))
    (hh : 0 < h) (p : Trajectory h H.s (H.table R) (H.table T) l)
    (a : H.Reserves R) (b : H.Reserves T)
    (same : ∀ i : Edge (e+2), i.src = H.s ∨ i.src = H.r → R i = T i)
    (control : ∀ X ∈ l, Late H h R X ∨ Late H h T X) :
    Topology.Conjugate M N :=
  (p.join hh a b same control).conjugate src dst

end Trajectory
end SFTDimension.Stream.Physical

