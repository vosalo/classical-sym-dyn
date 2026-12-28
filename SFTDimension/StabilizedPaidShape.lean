import SFTDimension.PackedIdentityShape
import SFTDimension.DiscountedPerronTrace

namespace SFTDimension.StabilizedPaidShape
open Rectangle PrepaidPorts.Board MarkedBorder
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open ActiveBoard WeightedJetNormal WeightedPerronPaths WeightedStableMesh
open AnalyticStableTrack SeriesBlockComparison PaidTraceEmbedding PackedIdentityShape
open WeightedPathSampling SeedScaledPerron AnalyticJointError HubChart
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

def quad (d : Nat) : Nat := (d+d)+(d+d)
def qw {d : Nat} (w : Fin d→Nat) : Fin (quad d)→Nat :=
  Fin.addCases (Fin.addCases w w) (Fin.addCases w w)
def sixWeights {d : Nat} (w : Fin d→Nat) : Fin (quad d+6)→Nat :=
  stableWeights (appendWeights (pad3Weights (qw w)) 0)

theorem quad_eq (d : Nat) : quad d=4*d := by unfold quad; omega

theorem append_weight_at {d : Nat} (w : Fin d→Nat) (i : Fin (d+1)) :
    appendWeights w 0 i=if h:i.val<d then w ⟨i.val,h⟩ else 0 := by
  cases i using Fin.lastCases with
  | last => simp [appendWeights]
  | cast i => simp [appendWeights, i.isLt]

theorem padded3_at {d : Nat} (w : Fin d→Nat) (i : Fin (d+3)) :
    pad3Weights w i=if h:i.val<d then w ⟨i.val,h⟩ else 0 := by
  unfold pad3Weights WeightedNormalCertificate.padWeights
  change appendWeights (appendWeights (appendWeights w 0) 0) 0 i=_
  rw [append_weight_at]
  split <;> rename_i h
  · rw [append_weight_at]
    split <;> rename_i h'
    · rw [append_weight_at]
    · rw [dif_neg (by (try simp only [Fin.val_mk] at *); omega)]
  · rw [dif_neg (by (try simp only [Fin.val_mk] at *); omega)]

theorem six_at {d : Nat} (w : Fin d→Nat) (i : Fin (quad d+6)) :
    sixWeights w i=if h:i.val<quad d then qw w ⟨i.val,h⟩ else 0 := by
  unfold sixWeights stableWeights
  rw [append_weight_at]
  split <;> rename_i h
  · rw [append_weight_at]
    split <;> rename_i h'
    · rw [append_weight_at]
      split <;> rename_i h''
      · rw [padded3_at]
      · rw [dif_neg (by (try simp only [Fin.val_mk] at *); omega)]
    · rw [dif_neg (by (try simp only [Fin.val_mk] at *); omega)]
  · rw [dif_neg (by (try simp only [Fin.val_mk] at *); omega)]

theorem qw_mod {d : Nat} (o : Fin d) (w : Fin d→Nat) (i : Fin (quad d)) :
    qw w i=w ⟨i.val%d,Nat.mod_lt _ (Nat.zero_lt_of_lt o.isLt)⟩ := by
  unfold qw quad at *
  cases i using Fin.addCases with
  | left i =>
    cases i using Fin.addCases with
    | left i =>
      simp only [Fin.addCases_left]
      congr 1; apply Fin.ext
      exact (Nat.mod_eq_of_lt i.isLt).symm
    | right i =>
      simp only [Fin.addCases_left,Fin.addCases_right]
      congr 1; apply Fin.ext
      change i.val=(d+i.val)%d
      rw [Nat.add_mod]; simp [Nat.mod_eq_of_lt i.isLt]
  | right i =>
    cases i using Fin.addCases with
    | left i =>
      simp only [Fin.addCases_right,Fin.addCases_left]
      congr 1; apply Fin.ext
      change i.val=(d+d+i.val)%d
      rw [Nat.add_mod]; simp [Nat.add_mod d d, Nat.mod_eq_of_lt i.isLt]
    | right i =>
      simp only [Fin.addCases_right]
      congr 1; apply Fin.ext
      change i.val=(d+d+(d+i.val))%d
      rw [Nat.add_mod]; simp [Nat.add_mod d d,Nat.add_mod d i.val,Nat.mod_eq_of_lt i.isLt]

def embed {d : Nat} (o : Fin d) (i : Fin (quad d+6)) : Fin (rank d 10) :=
  place (p:=4) (s:=6) o (by omega) (Fin.cast (by rw [quad_eq]) i)

theorem embed_inj {d : Nat} (o : Fin d) : Function.Injective (embed o) := by
  intro i j h
  apply Fin.ext
  have e := place_inj o (by omega) h
  exact congrArg (fun z : Fin (4*d+6) => z.val) e

theorem embed_weight {d : Nat} (o : Fin d) (w : Fin d→Nat) (ho : w o=0) :
    weights (m:=10) o w ∘ embed o=sixWeights w := by
  funext i
  change weights (m:=10) o w (embed o i)=_
  unfold embed
  rw [place_weight _ _ _ ho,six_at]
  by_cases h : i.val<quad d
  · rw [dif_pos h,if_pos (show (Fin.cast (by rw [quad_eq]) i : Fin (4*d+6)).val<4*d from by simpa [quad_eq] using h)]
    rw [qw_mod o]; rfl
  · rw [dif_neg h,if_neg (show ¬(Fin.cast (by rw [quad_eq]) i : Fin (4*d+6)).val<4*d from by simpa [quad_eq] using h)]

theorem leQuad6 (d : Nat) : d≤quad d+6 := by unfold quad; omega

theorem embed_origin {d : Nat} (o : Fin d) (i : Fin d) :
    embed o (inc (leQuad6 d) i)=inc (old_le d 10) i := by
  apply Fin.ext
  unfold embed
  rw [place_old_val]
  · rfl
  · change i.val<4*d
    have := i.isLt
    omega

variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
 {d h : Nat} {r : {x : K // 0≤x}}

theorem embedded_pad (o : Fin d) (A : Counts d) :
    pad (embed o) (pad (inc (leQuad6 d)) (logicalPresentation (K:=K) A)) =
      logicalPresentation (RankTiling.pad A (rank d 10)) := by
  rw [pad_trans _ _ (RankTiling.inc_inj _) (embed_inj o),logical_pad (old_le d 10)]
  congr 1
  funext i
  exact embed_origin o i

theorem six_pad (A : M K d) :
    stableMatrix (appendSlot (appendSlot (appendSlot (appendSlot
      (pad (Fin.castAdd (d+d)) (pad (Fin.castAdd d) A)))))) =
      pad (inc (leQuad6 d)) A := by
  have p : pad (Fin.castAdd d) A=pad (inc (show d≤d+d by omega)) A := rfl
  unfold stableMatrix
  rw [p,packed_pad_old]
  simp only [append_pad_old]

theorem place_trace_six (o : Fin d) (w : Fin d→Nat) (ho : w o=0)
    {e : K} (ep : 0≤e) (A B : Counts d)
    {u v : AnalyticMatrix.Unit K (quad d+6) r}
    (t : ScaledAnalyticTrace
      (pad (inc (leQuad6 d)) (logicalPresentation A))
      (pad (inc (leQuad6 d)) (logicalPresentation B)) (sixWeights w) h e u v)
    (target : presentation (pad (inc (leQuad6 d)) (logicalPresentation A)) u v =
      (pad (inc (leQuad6 d)) (logicalPresentation B))) :
    let UU := EmbeddedAnalyticTrace.padUnit (embed o) (embed_inj o) u
    let VV := EmbeddedAnalyticTrace.padUnit (embed o) (embed_inj o) v
    let F := logicalPresentation (RankTiling.pad A (rank d 10))
    let G := logicalPresentation (RankTiling.pad B (rank d 10))
    ScaledAnalyticTrace F G (weights (m:=10) o w) h e UU VV ∧ presentation F UU VV=G := by
  rw [←embed_weight o w ho] at t
  have t' := EmbeddedAnalyticTrace.pad_trace (embed o) (embed_inj o) ep t
  rw [embedded_pad,embedded_pad] at t'
  have eq := EmbeddedAnalyticTrace.pad_presentation (embed o) (embed_inj o)
    (pad (inc (leQuad6 d)) (logicalPresentation A)) u v
  rw [embedded_pad,target,embedded_pad] at eq
  exact ⟨t',eq⟩

#print axioms embed_weight
#print axioms six_pad
#print axioms place_trace_six

open IntegralRounding (sum power_nonneg)
open WeightedSmallControl

theorem sum_append_zero (w : Fin d→Nat) (x : K) :
    sum (d+1) (fun j=>x^appendWeights w 0 j)=sum d (fun j=>x^w j)+1 := by
  rw [IntegralRounding.sum]
  simp only [appendWeights,Fin.lastCases_castSucc,Fin.lastCases_last,pow_zero]

theorem sum_quad (w : Fin d→Nat) (x : K) :
    sum (quad d) (fun j=>x^qw w j)=4*sum d (fun j=>x^w j) := by
  unfold quad qw
  rw [SeriesBlockComparison.sum_blocks,SeriesBlockComparison.sum_blocks,SeriesBlockComparison.sum_blocks]
  simp only [Fin.addCases_left,Fin.addCases_right]
  grind

theorem sum_pad3 (w : Fin d→Nat) (x : K) :
    sum (d+3) (fun j=>x^pad3Weights w j)=sum d (fun j=>x^w j)+3 := by
  change sum (d+3) (fun j=>x^appendWeights (appendWeights (appendWeights w 0) 0) 0 j)=_
  rw [sum_append_zero,sum_append_zero,sum_append_zero]
  grind

theorem sum_six (w : Fin d→Nat) (x : K) :
    sum (quad d+6) (fun j=>x^sixWeights w j)=4*sum d (fun j=>x^w j)+6 := by
  unfold sixWeights stableWeights
  rw [sum_append_zero,sum_append_zero,sum_append_zero,sum_pad3,sum_quad]
  grind

theorem sixWeights_bound (w : Fin d→Nat) (N : Nat) (hw : ∀j,w j≤N) :
    ∀j,sixWeights w j≤N := by
  intro j
  rw [six_at]
  split
  · rename_i h
    have idx : 0<d := by unfold quad at h; omega
    exact (qw_mod (⟨0,idx⟩ : Fin d) w _).symm ▸ hw _
  · omega

#print axioms sum_six
end SFTDimension.StabilizedPaidShape
