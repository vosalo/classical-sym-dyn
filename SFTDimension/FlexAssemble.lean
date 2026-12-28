import SFTDimension.FlexDimensionBound
import SFTDimension.FlexCoverage

/-! Assemble a calibrated flag from a local strict extension rule.
The permissible number of layers is the remaining rational dimension. -/
namespace SFTDimension.ClockTrace.Flex.Frame
open Lean.Grind Semiring OrderGraph OrderGraph.RationalCoordinate
open OrderGraph.Normalization (zero plus scale)
variable {m : Nat} {A : Lat m} {g : Gauge m} {S : End m} {K D b : Nat} {R : Rat}

theorem assemble (Good : Lat m → Prop) (init : Good (fun x=>x=zero))
    (step : ∀ W : Lat m, Normalization.Space W → Good W → (∃ x, ¬ W x) →
      ∃ V : Lat m, Normalization.Space V ∧ Good V ∧ (∃ x,V x ∧ ¬W x) ∧
        ∃ c : LayerData A W V g S K D b, c.t≤R) :
    ∃ z : Calibrated A g S K D b, ∀ i hi,(z.layer i hi).t ≤ R := by
  have aux (n : Nat) (W : Lat m) (hw : Normalization.Space W) (u : Good W)
      (cost : m-dim W ≤ n) :
      ∃ (f : Nat → Lat m) (l : Nat), f 0=W ∧ l ≤ m-dim W ∧
        (∀ i, Normalization.Space (f i)) ∧ (∀ x,f l x) ∧
        ∀ i, i<l → ∃ c : LayerData A (f i) (f (i+1)) g S K D b, c.t≤R := by
    induction n using Nat.strongRecOn generalizing W with
    | ind n ih =>
      by_cases out : ∃ x, ¬ W x
      · obtain ⟨V,hv,v,ex,c,r⟩ := step W hw u out
        have strict := dim_strict hw hv c.extend ex
        have bound := dim_bound V
        obtain ⟨f,l,e,hl,hf,last,layer⟩ := ih (m-dim V) (by omega) V hv v (Nat.le_refl _)
        subst V
        let F : Nat → Lat m := fun i=>Nat.casesOn i W f
        refine ⟨F,l+1,rfl,by omega,?_,last,?_⟩
        · intro i
          cases i with
          | zero => exact hw
          | succ i => exact hf i
        · intro i hi
          cases i with
          | zero => exact ⟨c,r⟩
          | succ i => exact layer i (by omega)
      · exact ⟨fun _=>W,0,rfl,Nat.zero_le _,fun _=>hw,
          fun x=>Classical.byContradiction (fun h=>out ⟨x,h⟩),by intros; omega⟩
  have hw : Normalization.Space (fun x : VecQ m=>x=zero) := by
    refine ⟨rfl,?_,?_⟩
    · rintro _ _ rfl rfl
      funext i; exact add_zero _
    · rintro a _ rfl
      funext i; exact mul_zero _
  obtain ⟨f,l,e,hl,hf,last,layer⟩ := aux m _ hw init (Nat.sub_le _ _)
  let z : Calibrated A g S K D b :=
    ⟨f,l,Nat.le_trans hl (Nat.sub_le ..),hf,fun x=>by rw [e]; exact id,last,
      fun i hi=>Classical.choose (layer i hi)⟩
  exact ⟨z,fun i hi=>Classical.choose_spec (layer i hi)⟩

#print axioms assemble
end SFTDimension.ClockTrace.Flex.Frame
