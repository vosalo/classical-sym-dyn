import SFTDimension.WeightedSeriesWord

/-! Prefix-controlled truncation: no cost proportional to the length
of a formal word.  The finite cutoff may depend on all its prefixes. -/
namespace SFTDimension.PrefixCutConversion
open LayerSymbol LayerSymbol.Laws LoopTracking LoopShortening PrefixBufferedMesh
variable {A G : Type} [Mul G] [One G] [Inv G] [Laws G]
  {C : Control G} {atom : G→Prop} {ρ : A→G} {τ : Nat→A→G}
  {i j : Nat}

theorem walk_reverse {P : G→Prop} {x y : G}
    (p : Walk atom P x y) (a : ∀u,atom u→atom u⁻¹) : Walk atom P y x := by
  induction p with
  | stay h => exact .stay h
  | @move u v h k t =>
    have e : (u*v)*v⁻¹=u := by rw [assoc,right_inv,mul_one]
    have q := Walk.move t (a _ k) (e.symm ▸ h)
    rwa [e] at q
  | trans _ _ h t => exact t.trans h

theorem CutWalk.rev {w : Word A} (h : CutWalk C atom τ i w)
    (a : ∀u,atom u→atom u⁻¹) : CutWalk C atom τ (i+i) (rev w) := by
  apply h.imp
  intro N q
  have inv := C.inv q.end_ok
  have w := (walk_reverse q a).translate ((cuts τ w N)⁻¹) (fun _ z=>C.mul inv z)
  rw [left_inv,mul_one] at w
  simpa only [cuts,read_rev] using w

/-- Uniform prefix envelope for walks along a cut word. -/
theorem prefixes_cut
    (conv : ∀a,C.lim (fun N=>τ N a) (ρ a))
    (letters : ∀t : A×Bool,Late (fun N=>Walk atom (C.ball j) 1 (letter (τ N) t)))
    (w : Word A) (small : ∀n,n≤w.length→C.ball i (read ρ (w.take n))) :
    CutWalk C atom τ (i+1+j) w := by
  have pref (n) (hn : n≤w.length) : Late (fun N=>C.ball (i+1) (cuts τ (w.take n) N)) := by
    have e : Near C i 1 (read ρ (w.take n)) := by
      unfold Near
      rw [←inv_unique (one_mul (1:G)),one_mul]
      exact small n hn
    have l := late_near (approx C conv (w.take n)) e
    unfold Near at l
    simpa only [←inv_unique (one_mul (1:G)),one_mul] using l
  have build (n : Nat) (hn : n≤w.length) : CutWalk C atom τ (i+1+j) (w.take n) := by
    induction n with
    | zero => exact ⟨0,fun _ _=>.stay (C.mono (Nat.zero_le _) C.one)⟩
    | succ n ih =>
      have lt : n<w.length := by omega
      let t := w[n]'lt
      have e : w.take (n+1)=w.take n++[t] := List.take_succ_eq_append_getElem lt
      rw [e]
      have h := ih (by omega)
      apply ((h.both (pref n (by omega))).both (letters t)).imp
      rintro N ⟨⟨p,q⟩,s⟩
      have v := s.insert q
      rw [cuts,read_append]
      change Walk atom _ 1 (cuts τ (w.take n) N * (letter (τ N) t * 1))
      rw [mul_one]
      exact p.trans v
  have h := build w.length (Nat.le_refl _)
  simpa only [List.take_length] using h

theorem prefixes_edge
    (conv : ∀a,C.lim (fun N=>τ N a) (ρ a))
    (letters : ∀t : A×Bool,Late (fun N=>Walk atom (C.ball j) 1 (letter (τ N) t)))
    (a : ∀u,atom u→atom u⁻¹)
    (w : Word A) (small : ∀n,n≤w.length→C.ball i (read ρ (w.take n))) :
    Edge C atom τ ((i+1+j)+(i+1+j)) w := by
  have q := prefixes_cut conv letters w small
  exact ⟨q.weaken (Nat.le_add_right _ _),CutWalk.rev q a⟩

#print axioms prefixes_edge
end SFTDimension.PrefixCutConversion

namespace SFTDimension.WeightedSeriesWord
open Lean.Grind Semiring Std AnalyticMatrix AnalyticSpare AnalyticRoots
open SeriesInverse SeriesDeterminant AnalyticSpareBounds WeightFilteredAlgebra
open RankFreeDiscountNorm RankFreeEntryDet RankFreeCapNorm WeightedNormalEndpoint
open WeightedSmallControl WeightedLoopCorrection RankFreePrefixCapRoute
open LayerSymbol LayerSymbol.Laws LoopTracking LoopShortening PrefixBufferedMesh
open PrefixCutConversion
attribute [local instance] Semiring.natCast Ring.intCast
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
 {d a : Nat} {b η T δ : K} {r : {x : K // 0≤x}} {w : Fin d→Nat}
set_option linter.unusedSectionVars false

theorem prefix_bound_edge (P : Data (r:=r) w T δ) (arch : Arch K)
    {i j : Nat} {γ : K} (ep : 0≤η)
    (qi : γ≤coefficient T δ i) (qj : η≤coefficient T δ j)
    (l : Word (WAlphabet K d a r η w)) (h : PrefixBound γ w l) :
    Edge (scaledControl P) (WeightedAtom a w) wcut ((i+1+j)+(i+1+j)) l := by
  apply prefixes_edge (ρ:=wfull)
  · intro u; exact cutRoot_limit arch u.val
  · intro t
    exact ⟨0,fun N _=>(weighted_cut_walk ep t N).weaken (fun _ z=>z.mono qj)⟩
  · intro _ h; exact WeightedAtom.inverse h
  · intro n hn
    exact (h n hn).mono qi

theorem cap_route_edge {U : AnalyticMatrix.Unit K d r}
    (P : Data (r:=r) w T δ) (arch : Arch K) (h : CapRoute r.val b η w a U.f I)
    (start : SmallVertex b w U) (bp : 0≤b) (small : b*T+b*T≤1)
    (ha : 0<a) (ep : 0≤η) {i j : Nat}
    (qi : (b+b)+(b+b)+T*(b+b)*(b+b)≤coefficient T δ i)
    (qj : η≤coefficient T δ j) :
    ∃ l : Word (WAlphabet K d a r η w),read wfull l=U ∧
      Edge (scaledControl P) (WeightedAtom a w) wcut ((i+1+j)+(i+1+j)) l := by
  obtain ⟨l,e,hp⟩ := cap_route_word h start bp P.st small ha ep (by have := P.rl; grind)
  exact ⟨l,e,prefix_bound_edge P arch ep qi qj l hp⟩

#print axioms cap_route_edge
end SFTDimension.WeightedSeriesWord
