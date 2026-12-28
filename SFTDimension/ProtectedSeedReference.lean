import SFTDimension.MarkedWeightedDeletion

/-! Weighted analytic bounds for the actual one-unit borders.  One
protected exit of duration b(j)+1 has mass exactly r^(b(j)+1), hence
it is bounded by the source weight r^w(j) whenever w(j)≤b(j)+1.
The arbitrarily long remaining exits are charged individually to the
same weight.  Entrances have zero-weight source and a column bound;
the weighted sum of destination weights pays for them. -/
namespace SFTDimension.ReturnPathMass
open Rectangle Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant AddCommMonoid AddCommGroup
open IntegralRounding (sum sum_zero sum_add sum_pick magnitude power_nonneg)
open RankFreeCapNorm
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
variable {d : Nat} {A : Counts d} {o : Fin d}
variable {K : Type} [CommRing K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {r : K}

/-- Unit-coefficient monomials cost no more than their weighted degree. -/
theorem mass_one_monomial (rp : 0≤r) (k n : Nat) :
    mass r (fun i=>if i=k then (1:K) else 0) n≤r^k := by
  have p := power_nonneg rp k
  unfold mass
  have e : weight r (fun i=>if i=k then (1:K) else 0) = fun i=>if i=k then r^k else 0 := by
    funext i; by_cases q : i=k
    · subst i; change magnitude (if k=k then (1:K) else 0)*r^k=(if k=k then r^k else 0)
      rw [if_pos rfl,if_pos rfl]
      have t := OrderedRing.zero_le_one (R:=K)
      simp [magnitude,t,one_mul]
    · change magnitude (if i=k then (1:K) else 0)*r^i=(if i=k then r^k else 0)
      rw [if_neg q,if_neg q]
      have t : (0:K)≤0 := IsPreorder.le_refl _
      simp [magnitude,t,zero_mul]
  rw [e,total]
  by_cases q : k<n
  · let j : Fin n := ⟨k,q⟩
    have eq : (fun i : Fin n=>if i.val=k then r^k else 0) = fun i=>if i=j then r^k else 0 := by
      funext i; by_cases h : i.val=k
      · have x : i=j := Fin.ext h; rw [if_pos h,if_pos x]
      · rw [if_neg h,if_neg (fun x=>h (congrArg Fin.val x))]
    rw [eq,sum_pick]; exact IsPreorder.le_refl _
  · rw [sum_zero _ (fun i=>by
      have ne : i.val≠k := fun h=>q (h ▸ i.isLt)
      rw [if_neg ne])]; exact p

/-- The selected short part of the exit stream is precisely the one
protected monomial; the selected long part is the only residual. -/
theorem capped_exit_stream_split (O b : Fin d→Nat)
    (early : ∀j,MarkedBorder.Exit o O j→A j=(if j.extra=b j.src then 1 else 0))
    (deep : ∀j,b j<O j) (j : Fin d) (ne : j≠o) :
    selectedAdj (K:=K) A (Exits o) j o =
      fun k=>(if k=b j+1 then (1:K) else 0)+selectedAdj A (ExitTail o O) j o k := by
  funext k
  cases k with
  | zero=>change (0:K)= (if 0=b j+1 then 1 else 0)+0; simp; grind
  | succ k=>
    change (if Exits o ⟨j,o,k⟩ then (A ⟨j,o,k⟩:K) else 0)=
      (if k+1=b j+1 then 1 else 0)+(if ExitTail o O ⟨j,o,k⟩ then (A ⟨j,o,k⟩:K) else 0)
    have ex : Exits o ⟨j,o,k⟩ := ⟨ne,rfl⟩
    rw [if_pos ex]
    by_cases q : k<O j
    · have zt : ¬ExitTail o O ⟨j,o,k⟩ := fun z=>Nat.not_le_of_lt q z.2
      rw [if_neg zt,early ⟨j,o,k⟩ ⟨rfl,ne,q⟩,AddCommMonoid.add_zero]
      by_cases z : k=b j
      · simp [z,Ring.intCast_one]
      · simp [z,Ring.intCast_zero]
    · rw [if_pos (show ExitTail o O ⟨j,o,k⟩ from ⟨ex,Nat.le_of_not_gt q⟩),
        if_neg (by have := deep j; omega),zero_add]

theorem capped_entry_stream_split (I b : Fin d→Nat)
    (early : ∀j,MarkedBorder.Entry o I j→A j=(if j.extra=b j.dst then 1 else 0))
    (deep : ∀j,b j<I j) (j : Fin d) (ne : j≠o) :
    selectedAdj (K:=K) A (Entries o) o j =
      fun k=>(if k=b j+1 then (1:K) else 0)+selectedAdj A (EntryTail o I) o j k := by
  funext k
  cases k with
  | zero=>change (0:K)= (if 0=b j+1 then 1 else 0)+0; simp; grind
  | succ k=>
    change (if Entries o ⟨o,j,k⟩ then (A ⟨o,j,k⟩:K) else 0)=
      (if k+1=b j+1 then 1 else 0)+(if EntryTail o I ⟨o,j,k⟩ then (A ⟨o,j,k⟩:K) else 0)
    have ex : Entries o ⟨o,j,k⟩ := ⟨rfl,ne⟩
    rw [if_pos ex]
    by_cases q : k<I j
    · have zt : ¬EntryTail o I ⟨o,j,k⟩ := fun z=>Nat.not_le_of_lt q z.2
      rw [if_neg zt,early ⟨o,j,k⟩ ⟨rfl,ne,q⟩,AddCommMonoid.add_zero]
      by_cases z : k=b j
      · simp [z,Ring.intCast_one]
      · simp [z,Ring.intCast_zero]
    · rw [if_pos (show EntryTail o I ⟨o,j,k⟩ from ⟨ex,Nat.le_of_not_gt q⟩),
        if_neg (by have := deep j; omega),zero_add]

/-- Support of an actual selected border stream. -/
theorem exit_offhub_zero (i j : Fin d) (ne : j≠o) :
    selectedAdj (K:=K) A (Exits o) i j=fun _=>0 := by
  funext n; cases n with
  | zero=>rfl
  | succ n=>unfold selectedAdj Exits; simp [ne]

theorem entry_nonhubsource_zero (i j : Fin d) (ne : i≠o) :
    selectedAdj (K:=K) A (Entries o) i j=fun _=>0 := by
  funext n; cases n with
  | zero=>rfl
  | succ n=>unfold selectedAdj Entries; simp [ne]

theorem hub_exit_diag_zero : selectedAdj (K:=K) A (Exits o) o o=fun _=>0 := by
  funext n; cases n with
  | zero=>rfl
  | succ n=>unfold selectedAdj Exits; simp

theorem hub_entry_diag_zero : selectedAdj (K:=K) A (Entries o) o o=fun _=>0 := by
  funext n; cases n with
  | zero=>rfl
  | succ n=>unfold selectedAdj Entries; simp

/-- Rank-independent weighted-right estimate on the complete exit
block, not just its residual after forgetting the physical seeds. -/
theorem capped_exit_right_weight (w O b : Fin d→Nat) (wh : ∀j,w j≤b j+1)
    (hub : w o=0) (rp : 0≤r) (r1 : r≤1) (ε : K) (ep : 0≤ε)
    (early : ∀j,MarkedBorder.Exit o O j→A j=(if j.extra=b j.src then 1 else 0))
    (deep : ∀j,b j<O j)
    (tails : ∀n j,mass r (selectedAdj A (ExitTail o O) j o) n≤ε*r^w j) :
    RightWeightBound r (1+ε) (fun j=>r^w j) (fun i j=>selectedAdj A (Exits o) j i) := by
  intro n j
  change sum d (fun i=>r^w i*mass r (selectedAdj A (Exits o) j i) n)≤_
  have eq : sum d (fun i=>r^w i*mass r (selectedAdj (K:=K) A (Exits o) j i) n) =
      mass r (selectedAdj A (Exits o) j o) n := by
    rw [←sum_pick o (mass r (selectedAdj A (Exits o) j o) n)]
    apply congrArg (sum d); funext i
    by_cases q : i=o
    · subst i; rw [if_pos rfl,hub,pow_zero,one_mul]
    · rw [if_neg q,exit_offhub_zero j i q,SeriesDeterminant.mass_zero,mul_zero]
  rw [eq]
  by_cases q : j=o
  · subst j; change mass r (selectedAdj A (Exits o) o o) n≤(1+ε)*r^w o
    rw [hub_exit_diag_zero,SeriesDeterminant.mass_zero,hub,pow_zero,mul_one]; grind
  · rw [capped_exit_stream_split O b early deep j q]
    have e := mass_add rp (fun i=>if i=b j+1 then (1:K) else 0) (selectedAdj A (ExitTail o O) j o) n
    have a := IsPreorder.le_trans _ _ _ (mass_one_monomial rp (b j+1) n)
      (StableTrackingNorm.power_antitone r rp r1 (wh j))
    have t := OrderedAdd.add_le_add a (tails n j)
    exact IsPreorder.le_trans _ _ _ e (IsPreorder.le_trans _ _ _ t (by grind))

/-- A retained short entrance of known multiplicity one costs at most
one in its destination column, even with arbitrarily many such columns. -/
theorem capped_entry_col_bound (I b : Fin d→Nat) (rp : 0≤r) (r1 : r≤1) (ε : K) (ep : 0≤ε)
    (early : ∀j,MarkedBorder.Entry o I j→A j=(if j.extra=b j.dst then 1 else 0))
    (deep : ∀j,b j<I j)
    (tails : NormBound r ε (fun i j=>selectedAdj A (EntryTail o I) j i)) :
    NormBound r (1+ε) (fun i j=>selectedAdj A (Entries o) j i) := by
  intro n j
  change sum d (fun i=>mass r (selectedAdj A (Entries o) i j) n)≤_
  have eq : sum d (fun i=>mass r (selectedAdj (K:=K) A (Entries o) i j) n) =
      mass r (selectedAdj A (Entries o) o j) n := by
    rw [←sum_pick o (mass r (selectedAdj A (Entries o) o j) n)]
    apply congrArg (sum d); funext i
    by_cases q : i=o
    · subst i; rw [if_pos rfl]
    · rw [if_neg q,entry_nonhubsource_zero i j q,SeriesDeterminant.mass_zero]
  rw [eq]
  by_cases q : j=o
  · subst j; rw [hub_entry_diag_zero,SeriesDeterminant.mass_zero]; grind
  · rw [capped_entry_stream_split I b early deep j q]
    have e := mass_add rp (fun i=>if i=b j+1 then (1:K) else 0) (selectedAdj A (EntryTail o I) o j) n
    have a := IsPreorder.le_trans _ _ _ (mass_one_monomial rp (b j+1) n)
      (StableTrackingNorm.power_antitone r rp r1 (Nat.zero_le (b j+1)))
    rw [pow_zero] at a
    exact IsPreorder.le_trans _ _ _ e (OrderedAdd.add_le_add a (selected_entry_norm_bound r rp _ tails n j o))

#print axioms mass_one_monomial
#print axioms capped_exit_right_weight
#print axioms capped_entry_col_bound
end SFTDimension.ReturnPathMass
