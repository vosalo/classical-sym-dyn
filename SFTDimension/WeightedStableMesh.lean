import SFTDimension.WeightedRoundedScale
import SFTDimension.SeedScaledPerronPathError

/-! Transport a weighted path and its contracted mesh to two unused
weight-zero slots.  The two spare slots are available to the exact
commutator correction without being used by the original mesh. -/
namespace SFTDimension.WeightedStableMesh
open Lean.Grind Semiring Std AnalyticMatrix AnalyticSpare AnalyticRoots
open SeriesInverse SeriesDeterminant AnalyticSpareBounds WeightFilteredAlgebra
open RankFreeDiscountNorm RankFreeEntryDet RankFreeCapNorm WeightedNormalEndpoint
open WeightedSmallControl WeightedLoopCorrection RankFreePrefixCapRoute
open WeightedSeriesWord PrefixBufferedMesh PrefixRoundedMesh
open RankFreeWeightedRounding RankFreeDiscountRounding RankFreeScaledRoute
open WeightedRoundedScale SeedScaledPerron WeightedPerronPaths AnalyticStableTrack
open LayerSymbol LayerSymbol.Laws LoopTracking LoopShortening
open IntegralRounding (sum sum_zero sum_pick magnitude power_nonneg)
attribute [local instance] Semiring.natCast Ring.intCast
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
 {d a b : Nat} {η β T δ ε : K} {r : {x : K // 0≤x}} {w : Fin d→Nat}
set_option linter.unusedSectionVars false

def stableWeights (w : Fin d→Nat) : Fin (d+2)→Nat :=
  appendWeights (appendWeights w 0) 0

def stableWLetter (u : WAlphabet K d a r η w) : Alphabet K (d+2) a r η :=
  stableLetter u.val

theorem append_sym {U : AnalyticMatrix.Unit K d r} {γ : K} (gp : 0≤γ)
    (h : SymDiscount γ w U) :
    SymDiscount γ (appendWeights w 0) (appendUnit U) := by
  constructor
  · have q := append_discount gp 0 h.1
    rwa [appendSlot_I] at q
  · have q := append_discount gp 0 h.2
    rwa [appendSlot_I] at q

theorem stable_sym {U : AnalyticMatrix.Unit K d r} {γ : K} (gp : 0≤γ)
    (h : SymDiscount γ w U) :
    SymDiscount γ (stableWeights w) (stable U) :=
  append_sym gp (append_sym gp h)

theorem append_atom {U : AnalyticMatrix.Unit K d r} (h : WeightedAtom a w U) :
    WeightedAtom a (appendWeights w 0) (appendUnit U) := by
  obtain ⟨i,j,ne,k,late,sg,rfl⟩ := h
  refine ⟨i.castSucc,j.castSucc,fun q=>ne (Fin.castSucc_inj.mp q),k,?_,sg,?_⟩
  · simpa [appendWeights] using late
  · apply AnalyticMatrix.Unit.ext
    exact appendSlot_shear _ _ _

theorem stable_atom {U : AnalyticMatrix.Unit K d r} (h : WeightedAtom a w U) :
    WeightedAtom a (stableWeights w) (stable U) :=
  append_atom (append_atom h)

theorem stable_walk (P : Data (r:=r) w T δ) (Q : Data (r:=r) (stableWeights w) T δ)
    {k : Nat} {x y : AnalyticMatrix.Unit K d r}
    (h : Walk (WeightedAtom a w) ((scaledControl P).ball k) x y) :
    Walk (WeightedAtom a (stableWeights w)) ((scaledControl Q).ball k) (stable x) (stable y) := by
  have gp := coefficient_nonneg (δ:=δ) P.tp (by have := P.dp;grind) k
  induction h with
  | stay h => exact .stay (stable_sym gp h)
  | move h z v =>
    rw [stable_mul]
    refine .move (stable_sym gp h) (stable_atom z) ?_
    rw [←stable_mul]
    exact stable_sym gp v
  | trans _ _ h g => exact h.trans g

theorem stable_wfull_read (l : Word (WAlphabet K d a r η w)) :
    stable (read wfull l)=read (fullRoot ∘ stableWLetter) l := by
  rw [stable_read]
  congr 1
  funext u
  exact stable_full u.val

theorem stable_wcut_read (l : Word (WAlphabet K d a r η w)) (N : Nat) :
    stable (cuts wcut l N)=cuts (fun N=>cutRoot N ∘ stableWLetter) l N := by
  unfold cuts
  rw [stable_read]
  congr 1
  funext u
  exact stable_cut u.val N

theorem stable_cut_walk (P : Data (r:=r) w T δ) (Q : Data (r:=r) (stableWeights w) T δ)
    {k : Nat} {l : Word (WAlphabet K d a r η w)}
    (h : CutWalk (scaledControl P) (WeightedAtom a w) wcut k l) :
    CutWalk (scaledControl Q) (WeightedAtom a (stableWeights w)) (fun N=>cutRoot N ∘ stableWLetter) k l := by
  apply h.imp
  intro N v
  have z := stable_walk P Q v
  rwa [stable_one,stable_wcut_read] at z

theorem stable_edge (P : Data (r:=r) w T δ) (Q : Data (r:=r) (stableWeights w) T δ)
    {k : Nat} {l : Word (WAlphabet K d a r η w)}
    (h : Edge (scaledControl P) (WeightedAtom a w) wcut k l) :
    Edge (scaledControl Q) (WeightedAtom a (stableWeights w)) (fun N=>cutRoot N ∘ stableWLetter) k l :=
  ⟨stable_cut_walk P Q h.1,stable_cut_walk P Q h.2⟩

theorem stable_near (P : Data (r:=r) w T δ) (Q : Data (r:=r) (stableWeights w) T δ)
    {k : Nat} {x y : AnalyticMatrix.Unit K d r}
    (h : Near (scaledControl P) k x y) :
    Near (scaledControl Q) k (stable x) (stable y) := by
  unfold Near at *
  have z := stable_sym (coefficient_nonneg (δ:=δ) P.tp (by have := P.dp;grind) k) h
  rwa [stable_mul,stable_inv] at z

def stable_mesh (P : Data (r:=r) w T δ) (Q : Data (r:=r) (stableWeights w) T δ)
    {k m : Nat} {l : Word (WAlphabet K d a r η w)}
    (M : Mesh (scaledControl P) (WeightedAtom a w) wfull wcut k m l) :
    Mesh (scaledControl Q) (WeightedAtom a (stableWeights w))
      (fullRoot ∘ stableWLetter) (fun N=>cutRoot N ∘ stableWLetter) k m l where
  V i j := stable (M.V i j)
  positive := M.positive
  bottom i h := by rw [M.bottom i h,stable_one]
  top i h := by rw [M.top i h,stable_wfull_read]
  left i h := by rw [M.left i h,stable_one]
  right i h := by rw [M.right i h,stable_one]
  horizontal t tp tm i hi := by
    obtain ⟨x,e,q⟩ := M.horizontal t tp tm i hi
    refine ⟨x,stable_edge P Q e,?_⟩
    rw [←stable_wfull_read,←stable_mul,q]
  diagonal t ht i ip hi := by
    obtain ⟨x,e,q⟩ := M.diagonal t ht i ip hi
    refine ⟨x,stable_edge P Q e,?_⟩
    rw [←stable_wfull_read,←stable_mul,q]
  top_edge i h := stable_edge P Q (M.top_edge i h)

/-- The local rounding scale and all mesh edges are constructed in
rank d. Only the exact commutator correction uses the two extra slots. -/
theorem track (F : IntegralRounding.Floor K) (arch : Arch K)
    {k i j r₀ n : Nat} {b₁ b₂ : Nat} {β₁ β₂ ε₁ ε₂ : K} {w : Fin (d+1)→Nat}
    (P : Params w r T ε₁ δ β₁ η a b₁ k i j)
    (Q : Params w r T ε₂ δ β₂ η a b₂ k i j)
    (out : Data (r:=r) (stableWeights w) T δ)
    (depth : b₁+b₁≤b₂) (short : β₂+β₂≤coefficient T ε₁ 1)
    (inc : coefficient T ε₂ 1≤coefficient T δ r₀)
    (target : Nat→AnalyticMatrix.Unit K (d+1) r) (start : target 0=1)
    (deep : ∀ i,i≤n→WDeep w (b₂+b₂) (target i))
    (near : ∀ i,i<n→Near (scaledControl Q.input) 2 (target i) (target (i+1)))
    (last : WGrid w (b₂+b₂) (target n))
    (D : Word (WAlphabet K (d+1) a r η w)) (pd : ∀ t∈D,permitted b₂ (β₂+β₂) t.1)
    (endD : read wfull D=target n)
    (fixed : Late (fun N=>cuts wcut D N=read wfull D)) :
    ∃ X,Track (scaledControl out) (WeightedAtom a (stableWeights w)) (stable ∘ target) n
      (max (1+(k+k+(k+k))) 2) (r₀+1+k) X (stable (target n))⁻¹ := by
  let fine := scale F Q arch
  let H := shrink F P arch depth (by have := Q.ep;grind) short
  obtain ⟨l,len,b,pw,q⟩ := fine.follow target start deep near
  have endEq := q n (Nat.le_refl _)
  rw [List.take_of_length_le (Nat.le_of_eq len),fine.fixed last] at endEq
  have z : ∀t∈D++rev l.flatten,permitted b₂ (β₂+β₂) t.1 := by
    intro t ht
    rcases List.mem_append.mp ht with h|h
    · exact pd t h
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp h)
      exact pw u hu
  obtain ⟨m,⟨M⟩⟩ := H.make z (by rw [read_append,read_rev,endEq,endD,right_inv])
  let N := stable_mesh P.output out M
  have conv (u : WAlphabet K (d+1) a r η w) :
      (scaledControl out).lim (fun N=>cutRoot N (stableWLetter u)) (fullRoot (stableWLetter u)) :=
    cutRoot_limit arch _
  have ep : 0<η := by
    have := P.cap
    have := P.rc
    have := AnalyticSpareBounds.pos_pow P.input.rp b₁
    grind
  have comm := comm_twoSpare_weighted (a:=a) arch out ep
    (stableWLetter (a:=a) (η:=η) (w:=w) (r:=r)) (cast_ne_last (Fin.last (d+1)))
    (fun u=>supported_first u.val) (fun u=>supported_second u.val)
  have f : Late (fun N=>cuts (fun N=>cutRoot N ∘ stableWLetter) D N=read (fullRoot ∘ stableWLetter) D) := by
    apply fixed.imp
    intro N h
    rw [←stable_wcut_read,←stable_wfull_read,h]
  have ht := PrefixBufferedMesh.exact_track (r:=r₀) conv comm (fun _ z=>z.inverse) D l N f
    (fun _ hi=>stable_cut_walk Q.output out (b _ (List.getElem_mem hi)).1) (stable ∘ target) (by
      intro i hi
      have g : i≤n := by omega
      change Near (scaledControl out) r₀ (stable (target i))
        (read (fullRoot ∘ stableWLetter) (l.take i).flatten)
      rw [←stable_wfull_read,q i g]
      apply stable_near Q.output out
      exact (fine.error (deep _ g)).mono inc)
  obtain ⟨n₀,h⟩ := ht
  have fin := h n₀ (Nat.le_refl _)
  have e : read (fun u : WAlphabet K (d+1) a r η w=>fullRoot (stableWLetter u)) D=stable (target n) :=
    (stable_wfull_read D).symm.trans (congrArg stable endD)
  rw [len,e] at fin
  exact ⟨_,fin⟩

#print axioms track


theorem finite_weighted_exact {d : Nat} {w : Fin d→Nat}
    {l : Word (WAlphabet K d a r η w)}
    (h : ∀ t∈l,FiniteLabel t.1.val.factor.label) :
    Late (fun N=>cuts wcut l N=read wfull l) := by
  induction l with
  | nil => exact ⟨0,fun _ _=>rfl⟩
  | cons t l ih =>
    obtain ⟨L,fin⟩ := h t List.mem_cons_self
    have q := ih (fun u hu=>h _ (List.mem_cons_of_mem _ hu))
    have f : Late (fun N=>letter (wcut N) t=letter wfull t) := by
      refine ⟨L,fun N le=>?_⟩
      unfold letter wcut wfull
      dsimp only
      rw [cutRoot_exact t.1.val L N le fin]
    exact (f.both q).imp (fun N ⟨e,g⟩=>by
      change letter (wcut N) t*cuts wcut l N=letter wfull t*read wfull l
      rw [e,g])

theorem track_generated (F : IntegralRounding.Floor K) (arch : Arch K)
    {k i j r₀ n : Nat} {b₁ b₂ : Nat} {β₁ β₂ ε₁ ε₂ : K} {w : Fin (d+1)→Nat}
    (P : Params w r T ε₁ δ β₁ η a b₁ k i j)
    (Q : Params w r T ε₂ δ β₂ η a b₂ k i j)
    (out : Data (r:=r) (stableWeights w) T δ)
    (depth : b₁+b₁≤b₂) (short : β₂+β₂≤coefficient T ε₁ 1)
    (inc : coefficient T ε₂ 1≤coefficient T δ r₀)
    (target : Nat→AnalyticMatrix.Unit K (d+1) r) (start : target 0=1)
    (deep : ∀ i,i≤n→WDeep w (b₂+b₂) (target i))
    (near : ∀ i,i<n→Near (scaledControl Q.input) 2 (target i) (target (i+1)))
    (last : WGrid w (b₂+b₂) (target n))
    (endpoint : Generated b₂ w (target n)) :
    ∃ X,Track (scaledControl out) (WeightedAtom a (stableWeights w)) (stable ∘ target) n
      (max (1+(k+k+(k+k))) 2) (r₀+1+k) X (stable (target n))⁻¹ := by
  obtain ⟨l,e,h⟩ := endpoint.word (by have := Q.input.rl;grind)
    (by have := Q.rc;have := Q.ep;grind : r.val^b₂≤β₂+β₂)
  let D := liftWord Q.depth Q.cap l
  have fin : ∀t∈D,FiniteLabel t.1.val.factor.label := by
    intro t ht
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
    exact h u hu
  exact track F arch P Q out depth short inc target start deep near last D
    (liftWord_permitted Q.depth Q.cap l) ((liftWord_eval Q.depth Q.cap l).trans e)
    (finite_weighted_exact fin)

#print axioms track_generated
end SFTDimension.WeightedStableMesh
