import SFTDimension.ProtectedSeedBorder
import SFTDimension.SeedScaledChart

/-! Separate first-return estimates for the long part of each border.
They apply even in the presence of the explicitly retained short
unit letters. The exit estimate is source-scaled, not rank-scaled. -/
namespace SFTDimension.ReturnPathMass
open Rectangle Lean.Grind Semiring Std AnalyticMatrix SeriesInverse AddCommMonoid AddCommGroup
open IntegralRounding (sum sum_zero sum_add sum_pick magnitude power_nonneg)
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
variable {d : Nat} {A : Counts d} {o : Fin d}
variable {K : Type} [CommRing K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]

def EntryTail (o : Fin d) (L : Fin d→Nat) (j : Edge d) : Prop :=
  Entries o j ∧ L j.dst≤j.extra

def ExitTail (o : Fin d) (L : Fin d→Nat) (j : Edge d) : Prop :=
  Exits o j ∧ L j.src≤j.extra

instance : DecidablePred (EntryTail o L) := fun j=>by unfold EntryTail; infer_instance
instance : DecidablePred (ExitTail o L) := fun j=>by unfold ExitTail; infer_instance

theorem selected_entry_norm_bound (r : K) (hr : 0≤r) (A : M K d) {b : K}
    (bound : NormBound r b A) (n : Nat) (i j : Fin d) : mass r (A i j) n≤b := by
  rw [←sum_pick j (mass r (A i j) n)]
  apply IsPreorder.le_trans _ _ _ (sum_mono (g:=fun k=>mass r (A i k) n) (fun k=>?_)) (bound n i)
  by_cases q : k=j
  · subst k; rw [if_pos rfl]; exact IsPreorder.le_refl _
  · rw [if_neg q]; exact mass_nonneg hr _ n

theorem entry_tail_col_bound
    (good : Good A) (C : Other o→Letter A)
    (atC : ∀ v, (C v).edge.src=v.val ∧ (C v).edge.dst=o)
    (B L : Fin d→Nat) (short : ∀ v,(C v).edge.extra+1≤B v.val)
    (s u M ε : K) (sp : 0<s) (hs : s≤1) (up : 0≤u) (hu : u≤1) (en : 0≤ε)
    (budget : ∀ j,u^(L j+1)*M≤s^(B j)*ε)
    (ret : FullFirstMassBound A o s M) :
    NormBound (s*u) ε (fun i j=>selectedAdj A (EntryTail o L) j i) := by
  apply selected_letter_col_norm good (EntryTail o L) (appendExit C)
    (appendExit_injective C) s u M ε sp hs up hu en B (fun v=>L v+1) budget ret
  · intro a q; exact Or.inl (appendExit_first C atC a q.1.1 q.1.2)
  · intro a q
    unfold appendExit; rw [dif_pos q.1.2]
    have z := short ⟨a.edge.dst,q.1.2⟩
    change (C ⟨a.edge.dst,q.1.2⟩).edge.extra+1≤B a.edge.dst at z
    simp [length]; omega
  · intro a q; have := q.2; omega

/-- The normalized source-dependent cap on one exit stream: no sum
across vertices is necessary to bound the individual stream. -/
theorem exit_tail_entry_bound
    (good : Good A) (C : Other o→Letter A)
    (atC : ∀ v, (C v).edge.src=o ∧ (C v).edge.dst=v.val)
    (short : ∀ v,(C v).edge.extra+1≤b) (L : Fin d→Nat)
    (s u M : K) (ε : Fin d→K) (sp : 0<s) (hs : s≤1) (up : 0≤u) (hu : u≤1)
    (en : ∀ j,0≤ε j) (budget : ∀ j,u^(L j+1)*M≤s^b*ε j)
    (ret : FullFirstMassBound A o s M) :
    ∀ n j,mass (s*u) (selectedAdj A (ExitTail o L) j o) n≤ε j := by
  intro n j
  let Q : Edge d→Prop := fun e=>ExitTail o L e ∧ e.src=j
  letI : DecidablePred Q := fun e=>by unfold Q; infer_instance
  have p := selected_letter_col_norm good Q (prependEntry C)
    (prependEntry_injective C) s u M (ε j) sp hs up hu (en j) (fun _=>b)
    (fun _=>L j+1) (fun _=>budget j) ret
    (fun a q=>Or.inl (prependEntry_first C atC a q.1.1.1 q.1.1.2))
    (by
      intro a q; unfold prependEntry; rw [dif_pos q.1.1.1]
      have z := short ⟨a.edge.src,q.1.1.1⟩
      simp [length]; omega)
    (by intro a q; change L j+1≤a.edge.extra+1; have e := q.1.2; rw [q.2] at e; omega)
  have eq : selectedAdj (K:=K) A (ExitTail o L) j o=selectedAdj A Q j o := by
    funext k; cases k with
    | zero=>rfl
    | succ k=> unfold selectedAdj Q; simp
  rw [eq]; exact selected_entry_norm_bound _ (OrderedRing.mul_nonneg (by grind) up) _ p n o j

#print axioms entry_tail_col_bound
#print axioms exit_tail_entry_bound
end SFTDimension.ReturnPathMass
