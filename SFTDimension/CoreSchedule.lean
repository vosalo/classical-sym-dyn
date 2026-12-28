import SFTDimension.RankTiling

/-! Scheduling on a fixed set of ordinary vertices even though each
loop extraction is allowed to create new vertices. The input of the
scheduler is a verified single-edge operation, not a bound on rank. -/
namespace SFTDimension.CoreSchedule
open Rectangle
variable {c : Nat} {o : Fin c}

structure State (c : Nat) where
  rank : Nat
  core : c≤rank
  table : Counts rank
  good : Good table
  finite : IsolateShort.FiniteTable table

def State.coreCounts (X : State c) : Counts c :=
  fun i => X.table (RankTiling.incEdge X.core i)

def State.hub (X : State c) (o : Fin c) : Fin X.rank := Rectangle.inc X.core o

def Reach (o : Fin c) (X Y : State c) : Prop :=
  ∃ f : RankTiling.Iso (lab X.table) (lab Y.table),
    RankTiling.Keeps (X.hub o) (Y.hub o) f

theorem Reach.refl (X : State c) : Reach o X X :=
  ⟨RankTiling.Iso.ident _,fun _ _ _ => Iff.rfl⟩

theorem Reach.trans {X Y Z : State c} (a : Reach o X Y) (b : Reach o Y Z) :
    Reach o X Z := by
  obtain ⟨f,h⟩ := a
  obtain ⟨g,k⟩ := b
  exact ⟨f.comp g,h.comp k⟩

def Internal (o : Fin c) (i : Edge c) : Prop := i.src≠o ∧ i.dst≠o

def Cleared (o : Fin c) (X : State c) (n : Nat) : Prop :=
  ∀ i, Internal o i → i.extra<n → X.coreCounts i=0

def SingleEdge (o : Fin c) (P : State c → Prop) (H : Nat) : Prop :=
  ∀ X i, P X → Internal o i → i.extra<H → Cleared o X i.extra → 0 < X.coreCounts i →
    ∃ Y, Reach o X Y ∧ P Y ∧ Y.coreCounts i=X.coreCounts i-1 ∧
      ∀ j, Internal o j → j≠i → j.extra≤i.extra → Y.coreCounts j=X.coreCounts j

variable {P : State c → Prop} {X : State c} {H : Nat}

theorem drain (step : SingleEdge o P H) (p : P X) (i : Edge c)
    (hi : Internal o i) (small : i.extra<H) (clear : Cleared o X i.extra) :
    ∃ Y, Reach o X Y ∧ P Y ∧ Y.coreCounts i=0 ∧
      (∀ j, Internal o j → j≠i → j.extra≤i.extra → Y.coreCounts j=X.coreCounts j) := by
  suffices q : ∀ n : Nat, X.coreCounts i≤(n:Int) →
    ∃ Y, Reach o X Y ∧ P Y ∧ Y.coreCounts i=0 ∧
      (∀ j, Internal o j → j≠i → j.extra≤i.extra → Y.coreCounts j=X.coreCounts j) from
    q (X.coreCounts i).toNat (by have := X.good (RankTiling.incEdge X.core i); change 0≤X.coreCounts i at this; omega)
  intro n
  induction n generalizing X with
  | zero =>
    intro h
    have q := X.good (RankTiling.incEdge X.core i)
    change 0≤X.coreCounts i at q
    exact ⟨X,.refl X,p,by omega,fun _ _ _ _ => rfl⟩
  | succ n ih =>
    intro h
    by_cases z : X.coreCounts i=0
    · exact ⟨X,.refl X,p,z,fun _ _ _ _ => rfl⟩
    have q := X.good (RankTiling.incEdge X.core i)
    change 0≤X.coreCounts i at q
    obtain ⟨C,r,pc,eq,k⟩ := step X i p hi small clear (by omega)
    have cl : Cleared o C i.extra := fun j hj lt =>
      (k j hj (fun e => by rw [e] at lt; omega) (by omega)).trans (clear j hj lt)
    obtain ⟨Y,s,py,he,f⟩ := ih pc cl (by omega)
    exact ⟨Y,r.trans s,py,he,fun j hj ne le => (f j hj ne le).trans (k j hj ne le)⟩

theorem layer (step : SingleEdge o P H) (p : P X) (k : Nat)
    (small : k<H) (clear : Cleared o X k) (L : List (Edge c)) (level : ∀ i∈L, i.extra=k) :
    ∃ Y, Reach o X Y ∧ P Y ∧ Cleared o Y k ∧
      (∀ j∈L, Internal o j → Y.coreCounts j=0) ∧
      (∀ j, Internal o j → j∉L → j.extra≤k → Y.coreCounts j=X.coreCounts j) := by
  induction L generalizing X with
  | nil => exact ⟨X,.refl X,p,clear,by simp,fun _ _ _ _ => rfl⟩
  | cons i L ih =>
    obtain ⟨C,r,pc,cl,v,f⟩ := ih p clear (fun j hj => level j (by simp [hj]))
    by_cases h : Internal o i
    · have ek : i.extra=k := level i (by simp)
      obtain ⟨Y,s,py,z,g⟩ := drain step pc i h (by omega) (ek.symm ▸ cl)
      refine ⟨Y,r.trans s,py,?_,?_,?_⟩
      · intro j jj low
        exact (g j jj (fun e => by rw [e,ek] at low; omega) (by omega)).trans (cl j jj low)
      · intro j mem jj
        by_cases e : j=i
        · rwa [e]
        · exact (g j jj e (by rw [ek,level j mem]; omega)).trans
            (v j ((List.mem_cons.mp mem).resolve_left e) jj)
      · intro j jj no le
        have ne : j≠i := fun e => no (by simp [e])
        exact (g j jj ne (by omega)).trans (f j jj (fun m => no (by simp [m])) le)
    · refine ⟨C,r,pc,cl,?_,fun j jj no le => f j jj (fun m => no (by simp [m])) le⟩
      intro j mem jj
      exact v j ((List.mem_cons.mp mem).resolve_left (fun e => h (e ▸ jj))) jj

/-- Finite termination on the ordinary core, despite unbounded possible
intermediate ranks. The outer induction is duration and the inner one
is old-arrow multiplicity; each local step preserves every already
cleared internal coefficient. -/
theorem prepare (step : SingleEdge o P H) (p : P X) (h : Nat) (bound : h≤H) :
    ∃ Y, Reach o X Y ∧ P Y ∧ Cleared o Y h := by
  induction h with
  | zero => exact ⟨X,.refl X,p,by intro j _ lt; omega⟩
  | succ k ih =>
    obtain ⟨C,r,pc,cl⟩ := ih (by omega)
    obtain ⟨Y,s,py,cy,z,_⟩ := layer step pc k (by omega) cl (IsolateShort.layer c k)
      (fun j hj => IsolateShort.mem_layer.mp hj)
    exact ⟨Y,r.trans s,py,fun i hi lt => by
      by_cases eq : i.extra=k
      · exact z i (IsolateShort.mem_layer.mpr eq) hi
      · exact cy i hi (by omega)⟩

end SFTDimension.CoreSchedule
