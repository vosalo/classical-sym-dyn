import SFTDimension.ForkLayers

namespace SFTDimension.Shear
open Bipartite Components LocalDecision
variable {d e p : Nat} {A : Mat d d} {B : Mat e e}

def clocks (A : Mat d d) (p : Nat) : List (Layers A p) :=
  (vectors (List.finRange p) d).filterMap fun (f : Fin d → Fin p) =>
    if h : 0 < p ∧ Cyclic.Advances A p (fun i => (f i).val) then
      some ⟨h.1,fun i => (f i).val,fun i => (f i).isLt,h.2⟩
    else none

theorem mem_clocks (c : Layers A p) : c ∈ clocks A p := by
  let f (i) : Fin p := ⟨c.color i,c.bound i⟩
  refine List.mem_filterMap.mpr ⟨f,mem_vectors List.mem_finRange f,?_⟩
  rw [dif_pos ⟨c.pos,c.step⟩]

def Choices (A : Mat d d) := Σ p : Nat, Layers A p

def choices (A : Mat d d) : List (Choices A) :=
  (List.range (d+2)).flatMap fun p => (clocks A p).map (fun c => ⟨p,c⟩)

def Layered (A : Mat d d) : Prop := ∃ p, ∃ c : Layers A p, Aperiodic c.base

def layerTest (A : Mat d d) := (choices A).any fun c => hasWait (prune c.2.base).M

theorem oneLayer (A : Mat d d) : ∃ c : Layers A 1, c.base = A := by
  refine ⟨⟨by decide,fun _ => 0,fun _ => Nat.zero_lt_one,fun _ _ _ => by simp⟩,?_⟩
  apply AllSFT.by_mult; intro i j
  rw [Layers.base,BridgeTransport.mult_mask,if_pos (by exact ⟨rfl,rfl⟩)]
  rfl

theorem Aperiodic.layered (a : Aperiodic A) : Layered A := by
  obtain ⟨c,h⟩ := oneLayer A
  exact ⟨1,c,by rwa [h]⟩

theorem choice_in (c : Layers A p) (h : p ≤ d+1) : (⟨p,c⟩ : Choices A) ∈ choices A :=
  List.mem_flatMap.mpr ⟨p,List.mem_range.mpr (by omega),List.mem_map.mpr ⟨c,mem_clocks c,rfl⟩⟩

theorem layer_of_test (h : layerTest A = true) : Layered A := by
  obtain ⟨⟨p,c⟩,_,t⟩ := List.any_eq_true.mp h
  exact ⟨p,c,(prune_components _).mp t⟩

def goodReturn (A : Mat d d) (B : Mat e e) := compareAll A B == some true

theorem goodReturn_iff (a : Aperiodic A) : goodReturn A B = true ↔ Strong A B := by
  rw [goodReturn,beq_iff_eq]
  have z := compare_spec A B
  cases h : compareAll A B <;> rw [h] at z
  · exact (z.1 a).elim
  · rw [Option.some.injEq]; exact z.2

def matchLayer (A : Mat d d) (B : Mat e e) : Bool :=
  (choices A).any fun c =>
    hasWait (prune c.2.base).M && (clocks B c.1).any fun t => goodReturn c.2.base t.base

end SFTDimension.Shear
