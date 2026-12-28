import SFTDimension.CycleParse

namespace SFTDimension.CycleFire
open Bridge Bipartite LoopTransfer VertexRelabel BridgeDecompose MultiBridgeImage

variable {d n : Nat} {A : Mat d d}

/-- At each grade all vertices are transient, or the common power
restricts to the identity. -/
structure Grade (n : Nat) (A : Mat d d) (g : Fin d → Nat) : Prop where
  sorted : ∀ i j, i < j → g i ≤ g j
  up : ∀ i j, 0 < mult A i j → g i ≤ g j
  dead : ∀ i j, g i = g j → g i % 2 = 0 → mult A i j = 0
  live : ∀ i j, g i = g j → g i % 2 = 1 → mult (A.pow n) i j = mult (Mat.id d) i j

private theorem least (l : List (Fin d)) (p : Fin d → Prop)
    (h : ∃ i ∈ l, p i) : ∃ i ∈ l, p i ∧ ∀ j ∈ l, p j → i ≤ j := by
  induction l with
  | nil => simp at h
  | cons i l ih =>
    by_cases q : ∃ j ∈ l, p j
    · obtain ⟨j,u,a,b⟩ := ih q
      by_cases e : p i ∧ i ≤ j
      · refine ⟨i,by simp,e.1,?_⟩
        intro k m c
        rcases List.mem_cons.mp m with rfl|v
        · omega
        exact Fin.le_trans e.2 (b k v c)
      refine ⟨j,List.mem_cons_of_mem _ u,a,?_⟩
      intro k m c
      rcases List.mem_cons.mp m with rfl|v
      · have : ¬ k ≤ j := fun z => e ⟨c,z⟩
        omega
      exact b k v c
    · obtain ⟨j,m,a⟩ := h
      have eq : j = i := (List.mem_cons.mp m).resolve_right (fun v => q ⟨j,v,a⟩)
      refine ⟨j,m,a,?_⟩
      intro k r c
      have := (List.mem_cons.mp r).resolve_right (fun v => q ⟨k,v,c⟩)
      omega

private theorem cut {g : Fin d → Nat} (a : Grade n A g) (p : 0 < d) :
    ∃ r s z : Nat, d = r+s ∧ 0 < s ∧
      (∀ i, (i : Fin d).val < r → g i < z) ∧ (∀ i, r ≤ (i : Fin d).val → g i = z) := by
  let t : Fin d := ⟨d-1,by omega⟩
  obtain ⟨b,_,h,w⟩ := least (List.finRange d) (fun i => g i = g t)
    ⟨t,List.mem_finRange _,rfl⟩
  refine ⟨b.val,d-b.val,g t,by omega,by omega,?_,?_⟩
  · intro i l
    have := a.sorted i b l
    have ne : g i ≠ g t := fun e => (Nat.not_le.mpr l) (w i (List.mem_finRange _) e)
    omega
  · intro i l
    have m : g b ≤ g i := by
      by_cases e : b = i
      · rw [e]; omega
      exact a.sorted b i (by omega)
    have v : g i ≤ g t := by
      by_cases e : i = t
      · rw [e]; omega
      exact a.sorted i t (by have et : t.val = d-1 := rfl; omega)
    omega

private theorem gradedStep {r s z : Nat} (A : Mat (r+s) (r+s)) (g : Fin (r+s) → Nat)
    (a : Grade n A g) (p : 0 < s)
    (l : ∀ i : Fin (r+s), i.val < r → g i < z) (u : ∀ i : Fin (r+s), r ≤ i.val → g i = z)
    (ih : ∀ (P : Mat r r) (f : Fin r → Nat), Grade n P f → Blocks n P) :
    Blocks n A := by
  have lo (i : Fin r) : g (i.castAdd s) < z := l _ i.isLt
  have hi (i : Fin s) : g (i.natAdd r) = z := u _ (by simp)
  obtain ⟨P,X,H,e⟩ := decompose (d:=r) (e:=s) (f:=r) (g:=s) A (by
    intro i j
    exact Nat.eq_zero_of_not_pos fun h => by
      have := a.up _ _ h
      have := hi i
      have := lo j
      omega)
  subst A
  have f := ih P (fun i => g (i.castAdd s)) (by
    constructor
    · intro i j t; exact a.sorted _ _ t
    · intro i j t; exact a.up _ _ (by rwa [tl])
    · intro i j e t
      have b := a.dead _ _ e t
      rwa [tl] at b
    · intro i j e t
      have b := a.live _ _ e t
      rw [power_upper,tl] at b
      rw [b]
      simp [mult,Mat.id,unitVec,Fin.ext_iff])
  apply Blocks.step f p
  by_cases b : z % 2 = 0
  · left
    apply AllSFT.by_mult
    intro i j
    have c := a.dead _ _ ((hi i).trans (hi j).symm) (by rw [hi]; exact b)
    rw [br] at c
    exact c
  · right
    apply AllSFT.by_mult
    intro i j
    have c := a.live _ _ ((hi i).trans (hi j).symm) (by rw [hi]; omega)
    rw [power_upper,br] at c
    rw [c]
    simp [mult,Mat.id,unitVec,Fin.ext_iff]

theorem Grade.blocks {g : Fin d → Nat} (a : Grade n A g) : Blocks n A := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    by_cases h : d = 0
    · subst d; exact .empty _
    obtain ⟨r,s,z,e,p,l,u⟩ := cut a (by omega)
    subst d
    exact gradedStep A g a p l u fun P f t => ih r (by omega) t
end SFTDimension.CycleFire
