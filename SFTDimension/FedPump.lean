import SFTDimension.FedWalk

/-! A finite truncation carrying forward residue, time phase and the
simultaneous sign characters. The truncation needs no test of equality
of dimension isomorphisms or of arbitrary words. -/
namespace SFTDimension.CycleFire
open Signed Signed.Effective OrbitCount JointSigned ArithMixMod Bipartite LocalDecision
variable {d e q p : Nat} {X : Mat d d} {Y : Mat e e}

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

private abbrev State (q p d e c : Nat) :=
  (Fin d → Fin e → Fin q) × Fin p × (Fin c → Fin c)

private def states (q p d e c : Nat) : List (State q p d e c) :=
  (vectors (vectors (List.finRange q) e) d).flatMap fun R =>
    (List.finRange p).flatMap fun a =>
      (vectors (List.finRange c) c).map fun v => (R,a,v)

private theorem mem_states {c : Nat} (s : State q p d e c) :
    s ∈ states q p d e c :=
  List.mem_flatMap.mpr ⟨s.1,mem_vectors (mem_vectors List.mem_finRange) _,
    List.mem_flatMap.mpr ⟨s.2.1,List.mem_finRange _,
      List.mem_map.mpr ⟨s.2.2,mem_vectors List.mem_finRange _,rfl⟩⟩⟩

private noncomputable def key (hq : 0 < q) (hp : 0 < p) (t : Data X Y) :
    State q p d e (counts X).length :=
  (fun i j => ⟨mult t.P i j % q,Nat.mod_lt _ hq⟩,⟨t.k%p,Nat.mod_lt _ hp⟩,
    fun i => if h : 0 < i.val then ⟨chi t.iso i.val,Nat.lt_trans (chi_bound t.iso h) i.isLt⟩ else i)

private def Match (q p : Nat) (u v : Data X Y) :=
  EqM q u.P v.P ∧ u.k % p = v.k % p ∧ DenseImage.Agree u.iso v.iso

private theorem matching {hq : 0 < q} {hp : 0 < p} {u v : Data X Y}
    (h : key hq hp u = key hq hp v) : Match q p u v := by
  refine ⟨fun i j => congrArg (fun z => (z.1 i j).val) h,
    congrArg (fun z => z.2.1.val) h,?_⟩
  intro i g
  have s := congrArg (fun z => (z.2.2 ⟨i,g.2.1⟩).val) h
  have pos : 0 < i := Nat.lt_of_lt_of_le (by decide : 0 < 2) g.1
  simpa only [key,dif_pos pos] using s

private theorem matching_step {u v : Data X Y} (a : Data X X) (h : Match q p u v) :
    Match q p (comp a u) (comp a v) := by
  refine ⟨(EqM.refl q a.P).mul h.1,?_,?_⟩
  · change (a.k+u.k)%p = (a.k+v.k)%p
    rw [Nat.add_mod a.k u.k,Nat.add_mod a.k v.k,h.2.1]
  · intro i g
    have pos : 0 < i := Nat.lt_of_lt_of_le (by decide : 0 < 2) g.1
    rw [chi_ext _ _ (comp_act a u) pos,chi_ext _ _ (comp_act a v) pos,
      chi_comp _ _ pos,chi_comp _ _ pos,h.2.2 i g]

private def rounds (gs : List (Data X X)) (t : Data X Y) : Nat → List (Data X Y)
  | 0 => [t]
  | k+1 => let l := rounds gs t k
           l ++ gs.flatMap fun a => l.map (comp a)

private theorem longer {gs : List (Data X X)} {t : Data X Y} {k n : Nat} (le : k ≤ n) :
    rounds gs t k ⊆ rounds gs t n := by
  intro v hv
  induction n with
  | zero => rwa [Nat.eq_zero_of_le_zero le] at hv
  | succ n ih =>
    by_cases h : k=n+1
    · rwa [h] at hv
    rw [rounds]
    exact List.mem_append.mpr (.inl (ih (by omega)))

def pump (q p : Nat) (gs : List (Data X X)) (t : Data X Y) : List (Data X Y) :=
  rounds gs t (states q p d e (counts X).length).length

theorem pump_cover {gs w : List (Data X X)} (hq : 0 < q) (hp : 0 < p)
    (t : Data X Y) (hw : w ⊆ gs) :
    ∃ v ∈ pump q p gs t, EqM q (replay w t).P v.P ∧ (replay w t).k % p = v.k % p ∧
      DenseImage.Agree (replay w t).iso v.iso := by
  obtain ⟨k,b,s⟩ := saturate _ (key (X:=X) (Y:=Y) hq hp) (fun _ => mem_states _)
    (rounds gs t) (fun n => longer (Nat.le_succ n))
  suffices ∃ v ∈ rounds gs t k, Match q p (replay w t) v by
    obtain ⟨v,m,h⟩ := this
    exact ⟨v,longer b m,h⟩
  induction w with
  | nil =>
    have h : t ∈ rounds gs t k := longer (Nat.zero_le k) (by simp [rounds])
    exact ⟨t,h,EqM.refl _ _,rfl,DenseImage.eqv.refl _⟩
  | cons a w ih =>
    obtain ⟨v,m,g⟩ := ih (fun _ u => hw (List.mem_cons_of_mem _ u))
    have n : comp a v ∈ rounds gs t (k+1) := by
      rw [rounds]
      exact List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨a,hw List.mem_cons_self,
        List.mem_map.mpr ⟨v,m,rfl⟩⟩))
    obtain ⟨u,i,l⟩ := s _ n
    have p₁ := matching_step a g
    have p₂ := matching l
    exact ⟨u,i,p₁.1.trans p₂.1,p₁.2.1.trans p₂.2.1,DenseImage.eqv.trans p₁.2.2 p₂.2.2⟩

theorem pump_sound {gs : List (Data X X)} {t v : Data X Y} (h : v ∈ pump q p gs t) :
    ∃ w, w ⊆ gs ∧ replay w t = v := by
  unfold pump at h
  generalize (states q p d e (counts X).length).length = k at h
  induction k generalizing v with
  | zero =>
    rw [rounds,List.mem_singleton] at h
    exact ⟨[],by simp,h.symm⟩
  | succ k ih =>
    rw [rounds] at h
    rcases List.mem_append.mp h with m|m
    · exact ih m
    obtain ⟨a,i,j⟩ := List.mem_flatMap.mp m
    obtain ⟨u,g,rfl⟩ := List.mem_map.mp j
    obtain ⟨w,r,h⟩ := ih g
    refine ⟨a::w,?_,by rw [replay,h]⟩
    intro b t
    rcases List.mem_cons.mp t with rfl|e
    · exact i
    exact r e

#print axioms pump
#print axioms pump_cover
#print axioms pump_sound
end SFTDimension.CycleFire
