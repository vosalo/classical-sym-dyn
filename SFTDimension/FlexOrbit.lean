import SFTDimension.FlexReader

/-! Any finite observation of terminal arrows stable under right translation
admits a uniform covering list. The observation itself is proof-only. -/
namespace SFTDimension.ClockTrace.Flex
open FilteredRadical
private theorem saturate {α β : Type} (L : List β) (f : α → β) (all : ∀ i, f i ∈ L)
    (s : Nat → List α) (mono : ∀ n, s n ⊆ s (n+1)) :
    ∃ k, k ≤ L.length ∧ ∀ x ∈ s (k+1), ∃ y ∈ s k, f x = f y := by
  classical
  let r : Nat → β → Bool := fun k b => decide (∃ i ∈ s k, b = f i)
  have le (k : Nat) (b : β) : r k b → r (k+1) b := by
    simp only [r,decide_eq_true_eq]
    rintro ⟨i,h,e⟩
    exact ⟨i,mono k h,e⟩
  have sub (k : Nat) : (L.filter (r k)).Sublist (L.filter (r (k+1))) := by
    have eq : (L.filter (r (k+1))).filter (r k) = L.filter (r k) := by
      rw [List.filter_filter]
      congr 1
      funext i
      cases h : r k i with
      | false => simp
      | true => simp [le k i h]
    exact eq ▸ (List.filter_sublist (p:=r k) (l:=L.filter (r (k+1))))
  obtain ⟨k,hk,h⟩ : ∃ k, k ≤ L.length ∧ (L.filter (r k)).length =
      (L.filter (r (k+1))).length := by
    apply Classical.byContradiction
    intro no
    have grow (k : Nat) (bound : k ≤ L.length+1) : k ≤ (L.filter (r k)).length := by
      induction k with
      | zero => omega
      | succ k ih =>
        have g := Nat.lt_of_le_of_ne (sub k).length_le (fun e => no ⟨k,by omega,e⟩)
        have := ih (by omega)
        omega
    have := grow (L.length+1) (Nat.le_refl _)
    have t := List.length_filter_le (r (L.length+1)) L
    omega
  refine ⟨k,hk,?_⟩
  intro i v
  have g : f i ∈ L.filter (r k) := by
    rw [(sub k).eq_of_length h]
    exact List.mem_filter.mpr ⟨all i,decide_eq_true ⟨i,v,rfl⟩⟩
  exact of_decide_eq_true (List.mem_filter.mp g).2

section
variable {R V G K : Type} [Lean.Grind.Ring R] [DecidableEq V]
    (M : LoopGraph R V G) (q : V)
def rounds (x : M.T q) : Nat → List (M.T q)
  | 0 => [x]
  | k+1 =>
    let l := rounds x k
    l ++ l.flatMap (fun v => (FilteredOrbit.alphabet M.loops).map (M.act v))

def terminal (n : Nat) : List (M.T q) :=
  if h : q ∈ M.visited then rounds M q (M.chosen q ((M.visited_iff _).mp h)) n else []

theorem terminal_cover (L : List K) (f : M.T q → K) (all : ∀ i, f i ∈ L)
    (stable : ∀ u v, f u = f v → ∀ g, f (M.act u g) = f (M.act v g))
    (v : M.T q) (reach : ∃ k, M.Walk M.start v k) :
    ∃ w ∈ terminal M q L.length, f v=f w := by
  have h := (M.visited_iff q).mpr (reach.choose_spec.reachable.mp M.initial)
  unfold terminal
  rw [dif_pos h]
  let x := M.chosen q ((M.visited_iff _).mp h)
  let r := rounds M q x
  have mono (i : Nat) : r i ⊆ r (i+1) := by
    intro w hw; unfold r; rw [rounds]; exact List.mem_append_left _ hw
  have later {i j : Nat} (le : i ≤ j) : r i ⊆ r j := by
    induction le with
    | refl => exact fun _ a=>a
    | step _ ih => exact List.Subset.trans ih (mono _)
  obtain ⟨k,b,s⟩ := saturate L f all r mono
  have gen {g : U R} (p : ImplicitOrbit.Generated (FilteredOrbit.alphabet M.loops) g) :
      ∃ w ∈ r k, f (M.act x g)=f w := by
    induction p with
    | unit => exact ⟨x,later (Nat.zero_le k) (by simp [r,rounds]),congrArg f (M.one x)⟩
    | @next y a _ ha ih =>
      obtain ⟨w,hw,u⟩ := ih
      have mem : M.act w a ∈ r (k+1) := by
        unfold r; rw [rounds]
        exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨w,hw,List.mem_map.mpr ⟨a,ha,rfl⟩⟩)
      obtain ⟨z,m,e⟩ := s _ mem
      exact ⟨z,m,(congrArg f (M.mul x y a).symm).trans ((stable _ _ u _).trans e)⟩
  obtain ⟨g,p,rfl⟩ := (M.coset ((M.visited_iff _).mp h) v).mp reach
  obtain ⟨w,hw,e⟩ := gen (FilteredOrbit.generated_pair p).1
  exact ⟨w,later b hw,e⟩

end
end SFTDimension.ClockTrace.Flex
