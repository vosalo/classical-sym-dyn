import SFTDimension.EmbeddedAnalyticTrace
import SFTDimension.PaidReferenceBounds
import SFTDimension.WeightedJetNormal

/-! A fixed finite number of paid copies accommodates arbitrary-rank
virtual stabilization, including the zero-weight spare positions. -/
namespace SFTDimension.PaidTraceEmbedding
open Rectangle PrepaidPorts.Board
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open ActiveBoard WeightedJetNormal WeightedPerronPaths WeightedStableMesh
open AnalyticStableTrack SeriesBlockComparison MarkedBorder
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
variable {d p s : Nat}

/-- The first p blocks occupy their own old/copy position; the last s
spares are placed at the weight-zero hub coordinate of distinct later
paid blocks. -/
def place (o : Fin d) (pp : 0<p) (i : Fin (p*d+s)) : Fin (rank d (p+s)) :=
  if h : i.val<p*d then
    ⟨i.val,by
      have q := Nat.mul_le_mul_right d (show p≤p+s from by omega)
      unfold rank
      omega⟩
  else port ⟨p-1+(i.val-p*d),by have := i.isLt; omega⟩ o

theorem place_old_val (o : Fin d) (pp : 0<p) (i : Fin (p*d+s)) (h : i.val<p*d) :
    (place o pp i).val=i.val := by simp [place,h]

theorem place_spare_val (o : Fin d) (pp : 0<p) (i : Fin (p*d+s)) (h : p*d≤i.val) :
    (place o pp i).val=d+(p-1+(i.val-p*d))*d+o.val := by
  simp [place,show ¬i.val<p*d by omega,port]

theorem place_spare_lower (o : Fin d) (pp : 0<p) (i : Fin (p*d+s)) (h : p*d≤i.val) :
    p*d≤(place o pp i).val := by
  rw [place_spare_val o pp i h,Nat.add_mul]
  have z : d+(p-1)*d=p*d := by
    have q : p=(p-1)+1 := by omega
    calc
      d+(p-1)*d = ((p-1)+1)*d := by rw [Nat.add_mul,Nat.one_mul,Nat.add_comm]
      _ = p*d := by rw [←q]
  omega

theorem place_inj (o : Fin d) (pp : 0<p) : Function.Injective (place (p:=p) (s:=s) o pp) := by
  intro i j e
  have v := congrArg Fin.val e
  by_cases hi : i.val<p*d
  · rw [place_old_val o pp i hi] at v
    by_cases hj : j.val<p*d
    · rw [place_old_val o pp j hj] at v
      exact Fin.ext v
    · have h := place_spare_lower o pp j (by omega)
      omega
  · by_cases hj : j.val<p*d
    · rw [place_old_val o pp j hj] at v
      have h := place_spare_lower o pp i (by omega)
      omega
    · rw [place_spare_val o pp i (by omega),place_spare_val o pp j (by omega)] at v
      have t : (p-1+(i.val-p*d))*d=(p-1+(j.val-p*d))*d := by omega
      have q := Nat.eq_of_mul_eq_mul_right (Nat.zero_lt_of_lt o.isLt) t
      exact Fin.ext (by omega)

theorem place_weight (o : Fin d) (pp : 0<p) (w : Fin d→Nat) (ho : w o=0)
    (i : Fin (p*d+s)) :
    weights (m:=p+s) o w (place o pp i)=
      if i.val<p*d then w ⟨i.val%d,Nat.mod_lt _ (Nat.zero_lt_of_lt o.isLt)⟩ else 0 := by
  unfold place
  split
  · rfl
  · change w (copyOf o (port _ o))=0
    rw [port_copy,ho]

theorem place_origin (o : Fin d) (pp : 0<p) (i : Fin d) :
    place (p:=p) (s:=s) o pp
      (inc (show d≤p*d+s from by
        have := Nat.mul_le_mul_right d (show 1≤p by omega)
        rw [Nat.one_mul] at this;omega) i)=inc (old_le d (p+s)) i := by
  apply Fin.ext
  apply place_old_val
  have := Nat.mul_le_mul_right d (show 1≤p by omega)
  rw [Nat.one_mul] at this
  have := i.isLt
  simp only [inc]
  omega

variable {K : Type} [CommRing K]

/-- Iterated padding is exactly padding along the composite, even when
the extra coordinates of the outer injection are not consecutive. -/
theorem pad_trans {a b c : Nat} (f : Fin a→Fin b) (g : Fin b→Fin c)
    (fi : Function.Injective f) (gi : Function.Injective g) (A : M K a) :
    pad g (pad f A)=pad (g∘f) A := by
  classical
  have gf := gi.comp fi
  funext i j n
  by_cases hi : ∃ k,g k=i
  · obtain ⟨i,rfl⟩ := hi
    by_cases hj : ∃ k,g k=j
    · obtain ⟨j,rfl⟩ := hj
      rw [pad_inside g gi]
      by_cases xi : ∃ k,f k=i
      · obtain ⟨i,rfl⟩ := xi
        by_cases xj : ∃ k,f k=j
        · obtain ⟨j,rfl⟩ := xj
          rw [pad_inside f fi]
          change A i j n=pad (g∘f) A ((g∘f) i) ((g∘f) j) n
          rw [pad_inside _ gf]
        · rw [pad_outside f A _ _ (.inr xj),pad_outside (g∘f) A _ _ (.inr (fun ⟨k,e⟩=>xj ⟨k,gi e⟩))]
          simp [I,identity,gi.eq_iff]
      · rw [pad_outside f A _ _ (.inl xi),pad_outside (g∘f) A _ _ (.inl (fun ⟨k,e⟩=>xi ⟨k,gi e⟩))]
        simp [I,identity,gi.eq_iff]
    · rw [pad_outside g (pad f A) _ _ (.inr hj),pad_outside (g∘f) A _ _ (.inr (fun ⟨k,e⟩=>hj ⟨f k,e⟩))]
  · rw [pad_outside g (pad f A) _ _ (.inl hi),pad_outside (g∘f) A _ _ (.inl (fun ⟨k,e⟩=>hi ⟨f k,e⟩))]

theorem logical_pad [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] {a b : Nat} (h : a≤b) (A : Counts a) :
    logicalPresentation (K:=K) (RankTiling.pad A b)=pad (inc h) (logicalPresentation A) := by
  classical
  funext i j n
  by_cases hi : i.val<a
  · let i' : Fin a := ⟨i.val,hi⟩
    have ei : inc h i'=i := rfl
    by_cases hj : j.val<a
    · let j' : Fin a := ⟨j.val,hj⟩
      have ej : inc h j'=j := rfl
      rw [←ei,←ej,logical_pad_old h,pad_inside _ (RankTiling.inc_inj h)]
    · rw [logical_pad_fresh h _ _ (.inr (by omega)),pad_outside _ _ _ _
        (.inr (fun ⟨k,e⟩=>hj (by rw [←e];exact k.isLt)))]
  · rw [logical_pad_fresh h _ _ (.inl (by omega)),pad_outside _ _ _ _
      (.inl (fun ⟨k,e⟩=>hi (by rw [←e];exact k.isLt)))]


theorem old_le_virtual (pp : 0<p) : d≤p*d+s := by
  have := Nat.mul_le_mul_right d (show 1≤p by omega)
  rw [Nat.one_mul] at this
  omega

/-- The placed virtual identity stabilization is precisely the old table
padded to the real paid board. No additional vertices are introduced. -/
theorem placed_pad [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
    (o : Fin d) (pp : 0<p) (A : Counts d) :
    pad (place (p:=p) (s:=s) o pp) (pad (inc (old_le_virtual (d:=d) (s:=s) pp))
      (logicalPresentation (K:=K) A)) =
    logicalPresentation (RankTiling.pad A (rank d (p+s))) := by
  rw [pad_trans _ _ (RankTiling.inc_inj _) (place_inj o pp),logical_pad (old_le d (p+s))]
  congr 1
  funext i
  exact place_origin o pp i

section Field
open SeedScaledPerron AnalyticJointError HubChart
variable {U : Type} [Field U] [LE U] [LT U] [IsLinearOrder U] [LawfulOrderLT U] [OrderedRing U] [DecidableLE U]
 {r : {x : U // 0≤x}} {h : Nat}

/-- A trace on the virtual board with the actual pulled-back weights
becomes a trace from the *literal* padded old presentations. -/
theorem place_trace (o : Fin d) (pp : 0<p) (w : Fin d→Nat) {e : U} (ep : 0≤e)
    (A B : Counts d) {u v : AnalyticMatrix.Unit U (p*d+s) r}
    (t : ScaledAnalyticTrace
      (pad (inc (old_le_virtual (p:=p) (d:=d) (s:=s) pp)) (logicalPresentation A))
      (pad (inc (old_le_virtual (p:=p) (d:=d) (s:=s) pp)) (logicalPresentation B))
      (weights (m:=p+s) o w ∘ place o pp) h e u v)
    (target : presentation
      (pad (inc (old_le_virtual (p:=p) (d:=d) (s:=s) pp)) (logicalPresentation A)) u v =
      (pad (inc (old_le_virtual (p:=p) (d:=d) (s:=s) pp)) (logicalPresentation B))) :
    let UU := EmbeddedAnalyticTrace.padUnit (place o pp) (place_inj o pp) u
    let VV := EmbeddedAnalyticTrace.padUnit (place o pp) (place_inj o pp) v
    let F := logicalPresentation (RankTiling.pad A (rank d (p+s)))
    let G := logicalPresentation (RankTiling.pad B (rank d (p+s)))
    ScaledAnalyticTrace F G (weights (m:=p+s) o w) h e UU VV ∧ presentation F UU VV=G := by
  have t' := EmbeddedAnalyticTrace.pad_trace (place o pp) (place_inj o pp) ep t
  rw [placed_pad,placed_pad] at t'
  have eq := EmbeddedAnalyticTrace.pad_presentation (place o pp) (place_inj o pp)
    (pad (inc (old_le_virtual (p:=p) (d:=d) (s:=s) pp)) (logicalPresentation A)) u v
  rw [placed_pad,target,placed_pad] at eq
  exact ⟨t',eq⟩
end Field

#print axioms place_inj
#print axioms place_weight
#print axioms pad_trans
#print axioms logical_pad
#print axioms placed_pad
#print axioms place_trace
end SFTDimension.PaidTraceEmbedding
