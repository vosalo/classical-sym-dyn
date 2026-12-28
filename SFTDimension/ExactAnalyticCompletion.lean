import SFTDimension.OrderedWordEndpoint
import SFTDimension.AnalyticStableTrack
import SFTDimension.ArchFloor

/-! Exact two-scale tracking with delay-subgroup rather than a supplied
endpoint alphabet certificate. The norm parameters can be chosen before
the sampled path and its polynomial endpoint are given. -/
namespace SFTDimension.ExactAnalyticCompletion
open Lean.Grind Semiring Std AnalyticMatrix AnalyticRoots
open SeriesInverse SeriesDeterminant LayerSymbol.Poly LoopTracking
open OrderedScale OrderedWordEndpoint AnalyticStableTrack
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {d a b n : Nat} {r : {x : K // 0≤x}}
variable {ε δ ε' δ' : K}

attribute [local instance] Semiring.natCast Ring.intCast

theorem readW_integral (w : W (Fin d)) :
    AllIntegral (readW r w).f := by
  have e : columns (K:=K) (fun j : Fin d => LayerSymbol.Poly.unit j)=I := by
    funext i j n
    unfold columns LayerSymbol.Poly.unit I identity SeriesInverse.unit
    by_cases ij : i=j <;> by_cases hn : n=0 <;> simp [ij,hn] <;> grind
  have f := readW_action (r:=r) w (fun j => LayerSymbol.Poly.unit j)
  rw [e,right_id] at f
  intro i j k
  exact ⟨w.act (LayerSymbol.Poly.unit j) i k, by rw [f]; rfl⟩

def radius₁ (d : Nat) := 1+max (4*((d+1)*(d+1)+4*(d+1))*1) 2
def radius₂ (d : Nat) := 1+1+((d+1)*(d+1)+4*(d+1))*1

/-- The exact endpoint is automatically on the fine integral grid, and
its word on the fine alphabet is constructed from normal-closure data.
Coefficient congruence alone is not the normal-closure hypothesis. -/
theorem track_congruence (arch : Arch K)
    (P : Params d a r.val ε δ) (Q : Params d b r.val ε' δ')
    (dp : 0<δ) (ab : a+a≤b) (l : δ'≤δ) (short : δ'≤ε) (incl : ε'≤δ)
    (target : Nat → Unit K (d+1) r) (start : target 0=1)
    (deep : ∀ i, i≤n → DeepSL (b+b) (target i))
    (near : ∀ i, i<n → Near (control ε' Q.ep) 2 (target i) (target (i+1)))
    (t : Triple (Fin (d+1))) (w : W (Fin (d+1)))
    (rel : Rel (DelaySort.top b) false w 1)
    (endpoint : readW r w=target n) :
    ∃ X, Track (control δ dp) (SignedAtom a) (stable ∘ target) n
      (radius₁ d) (radius₂ d) X (stable (target n))⁻¹ := by
  obtain ⟨z,e,hz,f⟩ := shared_endpoint Q (by omega : a≤b) l t rel
  have gr : GridSL (b+b) (target n) :=
    ⟨deep n (Nat.le_refl _),endpoint ▸ readW_integral w⟩
  exact concrete_track (ArchFloor.floor arch) arch P Q dp ab l short incl target start deep near gr z hz (e.trans endpoint) f

/-- For any required control budget and least delay there is a fixed
choice of coarse and fine scale. All admissible comparisons at those
scales, of arbitrary sampled length, then have exact signed tracks.
No upper bound on the length or on the polynomial degree is asserted. -/
theorem uniform (arch : Arch K) (d a₀ : Nat) (r : {x : K // 0≤x})
    (rp : 0<r.val) (rl : r.val<1) {η : K} (hp : 0<η) :
    ∃ a ε δ b ε' δ',
      a₀≤a ∧ a+a≤b ∧ rad δ (max (radius₁ d) (radius₂ d))≤η ∧
      ∃ (dp : 0<δ) (_ : Params d a r.val ε δ) (Q : Params d b r.val ε' δ'),
      ∀ (n : Nat) (target : Nat → Unit K (d+1) r), target 0=1 →
        (∀ i, i≤n → DeepSL (b+b) (target i)) →
        (∀ i, i<n → Near (control ε' Q.ep) 2 (target i) (target (i+1))) →
        ∀ (_t : Triple (Fin (d+1))) (w : W (Fin (d+1))),
          Rel (DelaySort.top b) false w 1 → readW r w=target n →
          ∃ X, Track (control δ dp) (SignedAtom a) (stable ∘ target) n
            (radius₁ d) (radius₂ d) X (stable (target n))⁻¹ := by
  obtain ⟨a,ε,δ,b,ε',δ',ha,ab,hr,dp,df,sh,l,inc,P,Q⟩ :=
    nested_params arch d a₀ (max (radius₁ d) (radius₂ d)) rp rl hp
  exact ⟨a,ε,δ,b,ε',δ',ha,ab,hr,dp,P,Q,fun n target st de ne t w re endp =>
    track_congruence arch P Q dp ab l sh inc target st de ne t w re endp⟩

end SFTDimension.ExactAnalyticCompletion
