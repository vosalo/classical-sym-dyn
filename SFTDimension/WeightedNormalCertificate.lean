import SFTDimension.WeightedLayerDescent
import SFTDimension.FreePolynomialMatrix
import SFTDimension.StreamComparisonMatrix

/-! The two checked auxiliary slots in a `Precision.Normal` certificate
can occupy the *last* two positions of the weighted analytic board.
The coordinate order matters: the older `number` orders the two slots first.
This bridge identifies the exact readout and not just its matrix jet. -/
namespace SFTDimension.WeightedNormalCertificate
open Lean.Grind Semiring Std AnalyticMatrix AnalyticStableTrack
open LayerSymbol.Poly SeriesInverse SeriesDeterminant
open Whitehead PresentationModel Stream Precision
open Stream.SeriesSlot FreePolynomialMatrix
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false

variable {d n : Nat}
def tailNum : Idx d → Fin (d+2)
  | .a => (Fin.last d).castSucc
  | .b => Fin.last (d+1)
  | .old i => i.castSucc.castSucc

def tailPos (i : Fin (d+2)) : Idx d :=
  Fin.lastCases .b (Fin.lastCases .a Idx.old) i

@[simp] theorem tailPos_tailNum (i : Idx d) : tailPos (tailNum i)=i := by
  cases i <;> simp [tailPos,tailNum]

@[simp] theorem tailNum_tailPos (i : Fin (d+2)) : tailNum (tailPos i)=i := by
  cases i using Fin.lastCases <;> simp [tailPos,tailNum]
  rename_i i
  cases i using Fin.lastCases <;> simp

theorem tailNum_inj {i j : Idx d} : tailNum i=tailNum j ↔ i=j :=
  ⟨fun h=>by simpa only [tailPos_tailNum] using congrArg tailPos h,congrArg _⟩

def tailWord : Word d → W (Fin (d+2))
  | .one => 1
  | .e i j p s => .e (tailNum i) (tailNum j) p s
  | .mul u v => .mul (tailWord u) (tailWord v)

theorem tailWord_act (u : Word d) (v : V (Fin (d+2))) (i : Idx d) (n : Nat) :
    (tailWord u).act v (tailNum i) n = u.act (fun i n=>v (tailNum i) n) i n := by
  induction u generalizing v i n with
  | one => rfl
  | e i j p s => simp [tailWord,W.act,tailNum_inj]
  | mul u w a b =>
    change (tailWord u).act ((tailWord w).act v) (tailNum i) n = u.act (w.act _) i n
    rw [a]
    congr 1
    funext j k
    exact b _ _ _

theorem tailWord_rel {u v : Word d} (e : Rel n false u v) :
    Rel n false (tailWord u) (tailWord v) := by
  induction e with
  | exactEq eq =>
    apply Rel.exactEq
    intro z; funext j n
    obtain ⟨i,rfl⟩ : ∃ i, tailNum i=j := ⟨tailPos j,tailNum_tailPos j⟩
    rw [tailWord_act,tailWord_act,eq]
  | high i j p h => exact .high (tailNum i) (tailNum j) p h
  | swap _ _ _ _ _ e _ => cases e
  | sym _ i => exact i.sym
  | join _ _ i j => exact i.join j
  | mul _ _ i j => exact .mul i j

variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {r : {x : K // 0≤x}}

theorem readW_coeff (w : W (Fin d)) (i j : Fin d) (n : Nat) :
    (OrderedWordEndpoint.readW r w).f i j n = (w.act (LayerSymbol.Poly.unit j) i n : K) := by
  let v := fun j : Fin d=>LayerSymbol.Poly.unit j
  have E : OrderedWordEndpoint.columns (K:=K) v=AnalyticMatrix.I := by
    funext i j n
    unfold v OrderedWordEndpoint.columns LayerSymbol.Poly.unit AnalyticMatrix.I identity SeriesInverse.unit
    by_cases ij : i=j <;> by_cases hn : n=0 <;> simp [ij,hn] <;> grind
  have f := OrderedWordEndpoint.readW_action (K:=K) (r:=r) w v
  rw [E,right_id] at f
  exact congrFun (congrFun (congrFun f i) j) n

theorem read_tail_coeff (u : Word d) (i j : Idx d) (n : Nat) :
    (OrderedWordEndpoint.readW r (tailWord u)).f (tailNum i) (tailNum j) n =
      (code ((run u).f (ins j scalar)) i n : K) := by
  rw [readW_coeff,tailWord_act]
  have e : (fun i n=>LayerSymbol.Poly.unit (tailNum j) (tailNum i) n) =
      LayerSymbol.Poly.unit j := by
    funext i n
    simp [LayerSymbol.Poly.unit,tailNum_inj]
  rw [e,←ins_unit,←run_code]

theorem put_scalar_gen (j : Fin d) : put j scalar=gen j := by
  apply PresentationModel.ext
  intro n
  funext i
  rw [gen_coeff]
  change (if i=j then (if n=0 then (1:Int) else 0) else 0) = _
  by_cases ij : i=j <;> by_cases hn : n=0 <;> simp [ij,hn]

theorem board_read_coeff (A : Auto (M d)) (i j : Idx d) (n : Nat) :
    (code ((transfer (padded T A)).f (ins j scalar)) i n : K) =
      (appendSlot (appendSlot (readK (K:=K) A.f))) (tailNum i) (tailNum j) n := by
  cases i <;> cases j <;> simp only [tailNum,appendSlot_cc,appendSlot_cl,appendSlot_lc,appendSlot_ll]
  · change (scalar.atN n 0 : K) = SeriesInverse.unit K n
    unfold scalar SeriesInverse.unit
    by_cases h : n=0 <;> simp only [h,if_true,if_false,Ring.intCast_zero,Ring.intCast_one]
  · change ((0:Int):K)=0; exact Ring.intCast_zero
  · change ((0:Int):K)=0; exact Ring.intCast_zero
  · change ((0:Int):K)=0; exact Ring.intCast_zero
  · change (scalar.atN n 0 : K) = SeriesInverse.unit K n
    unfold scalar SeriesInverse.unit
    by_cases h : n=0 <;> simp only [h,if_true,if_false,Ring.intCast_zero,Ring.intCast_one]
  · change ((0:Int):K)=0; exact Ring.intCast_zero
  · rename_i i
    change ((A.f 0).atN n i : K) = 0
    rw [A.f.zero]
    exact Ring.intCast_zero
  · rename_i i
    change ((A.f 0).atN n i : K) = 0
    rw [A.f.zero]
    exact Ring.intCast_zero
  · rename_i i j
    change ((A.f (put j scalar)).atN n i : K) = readK A.f i j n
    rw [put_scalar_gen]
    rfl

/-- An exact normal certificate uses just two appended identity slots
with the actual matrix readout and inherited coarse class. -/
theorem normal_read {A : Auto (M d)} {m : Nat} (e : Normal T m A) (mh : 1≤m) :
    ∃ x : W (Fin (d+2)),
      Rel (m-1) false x 1 ∧
      OrderedWordEndpoint.readW r x=appendUnit (appendUnit (readUnit A r)) := by
  have eq := atDepth mh e.samePadded
  obtain ⟨u,v,hu,hv,rel⟩ := eq
  have v0 : run v=run (1:Word d) := hv
  have rel0 := rel.join (.exactEq (faithful v0))
  refine ⟨tailWord u,tailWord_rel rel0,?_⟩
  apply AnalyticMatrix.Unit.ext
  funext i j n
  obtain ⟨i,rfl⟩ : ∃ pos : Idx d, tailNum pos=i := ⟨tailPos i,tailNum_tailPos i⟩
  obtain ⟨j,rfl⟩ : ∃ pos : Idx d, tailNum pos=j := ⟨tailPos j,tailNum_tailPos j⟩
  rw [read_tail_coeff,hu]
  exact board_read_coeff A i j n

/-- New slots carry weight zero, leaving the old column weights unchanged. -/
def padWeights (w : Fin d → Nat) : Fin (d+2) → Nat :=
  Fin.lastCases 0 (Fin.lastCases 0 w)

theorem padWeights_bound {w : Fin d → Nat} {a q : Nat} (aq : a≤q)
    (bound : ∀ i, a+w i≤q) : ∀ i, a+padWeights w i≤q := by
  intro i
  cases i using Fin.lastCases
  · simpa [padWeights] using aq
  · rename_i i
    cases i using Fin.lastCases
    · simpa [padWeights] using aq
    · rename_i i
      simpa [padWeights] using bound i

def tailTriple (j : Fin d) : Triple (Fin (d+2)) :=
  ⟨tailNum .a,tailNum .b,tailNum (.old j),
    fun e=>by have := tailNum_inj.mp e; contradiction,
    fun e=>by have := tailNum_inj.mp e; contradiction,
    fun e=>by have := tailNum_inj.mp e; contradiction⟩

theorem append_prefix {H : Nat} {A : AnalyticMatrix.M K d}
    (p : Prefix H A I) : Prefix H (appendSlot A) I := by
  rw [←appendSlot_I]
  intro i j k hk
  cases i using Fin.lastCases <;> cases j using Fin.lastCases
  · simp
  · simp
  · simp
  · simp only [appendSlot_cc]
    exact p _ _ _ hk

/-- A concrete normal certificate and one high ordinary precision are
sufficient for weighted generation after exactly two appended slots.
The low-class depth does not grow with the largest column weight. -/
theorem generated_of_normal (j : Fin d) (A : Auto (M d)) (w : Fin d→Nat)
    (arch : AnalyticMatrix.Arch K) {a q m : Nat} {c : K}
    (ha : 0<a) (am : 2*a≤m) (mq : m≤2*q)
    (bound : ∀ i, a+w i≤q)
    (rp : 0<r.val) (rl : r.val≤1) (rc : r.val^a≤c) (tiny : c+c≤1)
    (low : Normal T m A)
    (jet : Whitehead.Delayed (2*q) A.f) :
    WeightedNormalEndpoint.Generated a (padWeights w)
      (appendUnit (appendUnit (readUnit A r))) := by
  obtain ⟨x,lx,ex⟩ := normal_read (r:=r) low (by omega)
  have pr : Prefix (2*q) (readUnit A r).f I := by
    intro i j' n hn
    rw [←readK_identity (K:=K)]
    exact readK_late (G:=Hom.ident _) (jet (gen j')) i n hn
  have ep : Prefix (2*q) (OrderedWordEndpoint.readW r x).f I := by
    rw [ex]
    exact append_prefix (append_prefix pr)
  have qbound : a≤q := by have := bound j; omega
  rw [←ex]
  apply WeightedLayerDescent.generated_prefix (q:=q) (m:=m-1) (tailTriple j)
    (by simp [tailTriple,tailNum,padWeights]) (by simp [tailTriple,tailNum,padWeights])
    arch ha (by omega) (by unfold DelaySort.top; omega)
    (padWeights_bound qbound bound) rp rl rc tiny x lx ep

#print axioms normal_read
#print axioms generated_of_normal
end SFTDimension.WeightedNormalCertificate
