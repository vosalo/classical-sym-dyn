import SFTDimension.LatticeResidues

/-! Stabilization of a finite additive clock by index doubling. -/
namespace SFTDimension.ResidueDepth
open Lean.Grind BetweenLattices LatticeResidues
variable {V : Type} [IntModule V] {T : V → V}

def stage (T : V → V) (i : Nat) (x : V) := ∃ y, iter T i y = x

omit [IntModule V] in
private theorem down {i : Nat} {x : V} (h : stage T (i+1) x) : stage T i x := by
  obtain ⟨y,rfl⟩ := h
  exact ⟨T y,turn T i y⟩

private theorem double (h : Additive T) {i : Nat} {a : V}
    (ha : stage T i a) (bad : ¬stage T (i+1) a)
    (l : List V) (nd : l.Nodup) (sub : ∀ x∈l, stage T (i+1) x) :
    ∃ r : List V, r.Nodup ∧ (∀ x∈r, stage T i x) ∧ r.length = l.length*2 := by
  refine ⟨l ++ l.map (a+·), List.nodup_append.mpr ⟨nd,?_,?_⟩,?_,by
    rw [List.length_append,List.length_map,Nat.mul_two]⟩
  · apply List.pairwise_map.mpr
    exact List.Pairwise.imp (by intro x y g e; apply g; change a+x=a+y at e; grind) nd
  · intro x hx b hb eq
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hb
    obtain ⟨u,hu⟩ := sub x hx
    obtain ⟨v,hv⟩ := sub y hy
    apply bad
    refine ⟨u + -v,?_⟩
    rw [h.power _ _ _, (h.power _).neg,hu,hv,eq]
    grind
  · intro x hx
    rcases List.mem_append.mp hx with g|g
    · exact down (sub _ g)
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp g
    obtain ⟨u,rfl⟩ := ha
    obtain ⟨v,rfl⟩ := down (sub _ hy)
    exact ⟨u+v,h.power i u v⟩

private theorem grow (h : Additive T) (k i : Nat)
    (strict : ∀ j, i ≤ j → j < i+k → ∃ a, stage T j a ∧ ¬stage T (j+1) a) :
    ∃ l : List V, l.Nodup ∧ (∀ x∈l, stage T i x) ∧ l.length = 2^k := by
  induction k generalizing i with
  | zero =>
    exact ⟨[iter T i 0],by simp,by intro x hx; rw [List.mem_singleton.mp hx]; exact ⟨_,rfl⟩,rfl⟩
  | succ k ih =>
    obtain ⟨l,nd,sub,len⟩ := ih (i+1) (fun j u v => strict j (by omega) (by omega))
    obtain ⟨a,ha,bad⟩ := strict i (by omega) (by omega)
    obtain ⟨r,n,s,e⟩ := double h ha bad l nd sub
    exact ⟨r,n,s,by rw [e,len,Nat.pow_succ]⟩

private theorem length_le_of_subset {α : Type} [DecidableEq α] {xs ys : List α}
    (nd : xs.Nodup) (sublist : xs ⊆ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx,hn⟩ := List.nodup_cons.mp nd
    obtain ⟨hy,hs⟩ := List.cons_subset.mp sublist
    have le := ih (ys := ys.erase x) hn (by
      intro q hq
      have ne : q ≠ x := by rintro rfl; contradiction
      exact (List.mem_erase_of_ne ne).mpr (hs hq))
    have := List.length_pos_of_mem hy
    rw [List.length_erase_of_mem hy] at le
    simp only [List.length_cons]
    omega

theorem eventual (h : Additive T) (l : List V) (full : ∀ x, x ∈ l)
    (b : Nat) (small : l.length < 2^(b+1)) (P : V → Prop) :
    (∃ k, ∀ x, P (iter T k x)) ↔ ∀ x, P (iter T b x) := by
  classical
  refine ⟨?_,fun g => ⟨_,g⟩⟩
  have stop : ∃ i, i ≤ b ∧ ∀ x, stage T i x → stage T (i+1) x := by
    apply Classical.byContradiction
    intro no
    have strict (j : Nat) (_ : 0 ≤ j) (hj : j < 0+(b+1)) :
        ∃ a, stage T j a ∧ ¬stage T (j+1) a := by
      apply Classical.byContradiction
      intro contra
      exact no ⟨j,by omega,fun x hx => Classical.byContradiction (fun g => contra ⟨x,hx,g⟩)⟩
    obtain ⟨r,n,_,e⟩ := grow h _ _ strict
    have le := length_le_of_subset (ys:=l) n (fun {x} _ => full x)
    omega
  obtain ⟨i,hi,st⟩ := stop
  have lift (k : Nat) (x : V) : stage T (k+i) (iter T i x) := by
    induction k generalizing x with
    | zero => rw [Nat.zero_add]; exact ⟨x,rfl⟩
    | succ k ih =>
      obtain ⟨y,e⟩ := st _ ⟨x,rfl⟩
      obtain ⟨z,g⟩ := ih y
      exact ⟨z,by rw [show k+1+i=k+i+1 by omega,iter,g]; exact e⟩
  rintro ⟨k,g⟩ x
  obtain ⟨y,e⟩ := lift k (iter T (b-i) x)
  rw [←iter_add,show b-i+i=b by omega,Nat.add_comm k,iter_add] at e
  rw [←e]; exact g _

def depth (m D : Nat) := (D-1).log2 * m + (if D ≤ 1 then 0 else m)

theorem residue {m D : Nat} [NeZero D] (Z : Signed.ZMat m m)
    (P : Residues m D → Prop) :
    (∃ k, ∀ x, P (iter (modMat Z) k x)) ↔ ∀ x, P (iter (modMat Z) (depth m D) x) := by
  apply eventual (modMat_add Z) (all D m) all_complete
  rw [all_length]
  have u : D ≤ 2^((D-1).log2 + 1) := by have := Nat.lt_log2_self (n:=D-1); omega
  have t : D^m ≤ 2^(depth m D) := by
    unfold depth
    split
    · have a : D^m ≤ 1^m := Nat.pow_le_pow_left (by assumption) _
      rw [Nat.one_pow] at a
      exact Nat.le_trans a (Nat.pow_pos (by decide))
    · have a := Nat.pow_le_pow_left u m
      rw [←Nat.pow_mul,Nat.add_mul,Nat.one_mul] at a
      exact a
  exact Nat.lt_of_le_of_lt t (Nat.pow_lt_pow_right (by decide) (by omega))

#print axioms residue
end SFTDimension.ResidueDepth
