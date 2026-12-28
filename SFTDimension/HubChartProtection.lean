import SFTDimension.HubTwinChart

/-!
The actual prepared charts meet the four-mark and supplier conditions
before the signed comparison is chosen. The old hub is the only target
of all copies. A fixed supplier/distributor pair is excluded from all
active logical coordinates.
-/

namespace SFTDimension.HubChart
open Lean.Grind Semiring Std SeriesInverse SeriesDeterminant AnalyticMatrix AnalyticSpare
open IntegralRounding (sum sum_zero sum_pick)
attribute [local instance] Semiring.natCast Ring.intCast
open Rectangle
variable {d : Nat}

local infixl:70 " ⊙ " => SeriesDeterminant.compose
local infixl:65 " +ₘ " => AnalyticMatrix.add
local infixl:65 " -ₘ " => AnalyticMatrix.sub

theorem col_fixed {A B : M Int d} {s : Fin d}
    (h : ∀ i, B i s = I i s) : ∀ i, (A ⊙ B) i s = A i s := by
  intro i
  funext n
  have eq : (A ⊙ B) i s n = (A ⊙ I) i s n := by unfold compose; simp only [h]
  rw [eq,right_id]

theorem col_sub_fixed {A : M Int d} {s : Fin d}
    (h : ∀ i, A i s = fun _ => 0) : ∀ i, (I -ₘ A) i s = I i s := by
  intro j; funext n; simp [sub,add,neg,h]

theorem col_add_fixed {A : M Int d} {s : Fin d}
    (h : ∀ i, A i s = fun _ => 0) : ∀ i, (I +ₘ A) i s = I i s := by
  intro j; funext n; simp [add,h]

theorem row_add_fixed {A : M Int d} {s : Fin d}
    (h : ∀ j, A s j = fun _ => 0) : ∀ j, (I +ₘ A) s j = I s j := by
  intro j; funext n; simp [add,h]

theorem protect_row_product {A B : M Int d} {s : Fin d}
    (ha : ∀ j, A s j = I s j) (hb : ∀ j, B s j = I s j) :
    ∀ j, (A ⊙ B) s j = I s j := by rw [row_fixed ha]; exact hb

theorem protect_col_product {A B : M Int d} {s : Fin d}
    (ha : ∀ i, A i s = I i s) (hb : ∀ i, B i s = I i s) :
    ∀ i, (A ⊙ B) i s = I i s := by intro i; rw [col_fixed hb,ha]

structure ProtectedHub (L : CopyLayout d) (T : Twins L) (V : M Int d) where
  hub : Fin d
  only_hub : ∀ j, L.old j = false → L.project j = hub
  bridge : Edge d
  ends_distinct : bridge.src ≠ bridge.dst
  new_s : L.old bridge.src = false
  new_r : L.old bridge.dst = false
  ns : T.slots bridge.src = false
  nr : T.slots bridge.dst = false
  s_a : bridge.src ≠ T.a
  s_b : bridge.src ≠ T.b
  r_a : bridge.dst ≠ T.a
  r_b : bridge.dst ≠ T.b
  assigned : L.Assigned V
  twins_same : ∀ i, T.slots i = true → V i = V T.b
  marked : Fin 4 → Fin d
  distinct : Function.Injective marked
  marked_old : ∀ i, L.old (marked i) = true
  marked_hub : ∀ i, marked i ≠ hub

namespace ProtectedHub
variable {L : CopyLayout d} {T : Twins L} {V : M Int d} (H : ProtectedHub L T V)

def KL := leftChart L.C (bridgeMatrix H.bridge)
def KLinv := leftChartInv L.C (bridgeMatrix H.bridge)
def TR (_H : ProtectedHub L T V) := rightChart L.C (L.D V)
def TRinv (_H : ProtectedHub L T V) := rightChartInv L.C (L.D V)

def Pleft := H.KL ⊙ T.S
def PleftInv := T.Sinv ⊙ H.KLinv
def Pright := H.TRinv ⊙ T.S
def PrightInv := T.Sinv ⊙ H.TR

theorem inverse : H.Pleft ⊙ H.PleftInv = I ∧
    H.PleftInv ⊙ H.Pleft = I ∧ H.Pright ⊙ H.PrightInv = I ∧ H.PrightInv ⊙ H.Pright = I := by
  have g := L.support H.assigned
  have h := charts_inverse g.2.2.1 g.2.2.2 (bridge_square H.bridge H.ends_distinct)
  unfold Pleft PleftInv Pright PrightInv KL KLinv TR TRinv
  constructor
  · rw [mul_assocM,←mul_assocM T.S,T.inverse.1,left_id,h.1]
  constructor
  · rw [mul_assocM,←mul_assocM (leftChartInv _ _),h.2.1,left_id,T.inverse.2]
  constructor
  · rw [mul_assocM,←mul_assocM T.S,T.inverse.1,left_id,h.2.2.2]
  · rw [mul_assocM,←mul_assocM (rightChart _ _),h.2.2.1,left_id,T.inverse.2]

theorem mark_C_row (i : Fin 4) (j : Fin d) : (L.C : M Int d) (H.marked i) j = fun _=>0 := by
  unfold CopyLayout.C
  rw [if_neg]
  exact fun h => H.marked_hub i (h.2.trans (H.only_hub _ h.1))

theorem mark_D_row (i : Fin 4) (j : Fin d) : L.D V (H.marked i) j = fun _=>0 := by
  simp [CopyLayout.D,H.marked_old]

theorem mark_B_row (i : Fin 4) (j : Fin d) :
    bridgeMatrix H.bridge (H.marked i) j = fun _=>0 := by
  have ne : H.marked i ≠ H.bridge.src := by
    intro e; have t := H.marked_old i; rw [e,H.new_s] at t; contradiction
  funext n; simp [bridgeMatrix,sparse,ne]

theorem mark_C_col (j : Fin 4) (i : Fin d) : (L.C : M Int d) i (H.marked j) = fun _=>0 := by
  simp [CopyLayout.C,H.marked_old]

theorem mark_B_col (j : Fin 4) (i : Fin d) :
    bridgeMatrix H.bridge i (H.marked j) = fun _=>0 := by
  have ne : H.marked j ≠ H.bridge.dst := by
    intro e; have t := H.marked_old j; rw [e,H.new_r] at t; contradiction
  funext n; simp [bridgeMatrix,sparse,ne]

theorem left_marked_row (i : Fin 4) : ∀ j, H.Pleft (H.marked i) j = I (H.marked i) j := by
  unfold Pleft KL leftChart
  apply protect_row_product
  · exact protect_row_product (row_add_fixed (H.mark_B_row i)) (row_sub_fixed (H.mark_C_row i))
  · exact T.S_marked_row _ (H.marked_old i)

theorem right_marked_row (i : Fin 4) : ∀ j, H.Pright (H.marked i) j = I (H.marked i) j := by
  unfold Pright TRinv rightChartInv
  apply protect_row_product
  · exact protect_row_product (row_sub_fixed (H.mark_C_row i)) (row_add_fixed (H.mark_D_row i))
  · exact T.S_marked_row _ (H.marked_old i)

theorem leftInv_marked_col (j : Fin 4) : ∀ i, H.PleftInv i (H.marked j) = I i (H.marked j) := by
  unfold PleftInv KLinv leftChartInv
  apply protect_col_product
  · exact T.Sinv_marked_column _ (H.marked_old j)
  · exact protect_col_product (col_add_fixed (H.mark_C_col j)) (col_sub_fixed (H.mark_B_col j))

theorem rightInv_marked_entry (i : Fin d) (hi : T.Active i) (j : Fin 4) :
    H.PrightInv i (H.marked j) = I i (H.marked j) := by
  unfold PrightInv TR rightChart
  rw [←mul_assocM,col_fixed (A:=T.Sinv ⊙ (I -ₘ L.D V)) (col_add_fixed (H.mark_C_col j))]
  -- evaluate at marked column using the two-anchor covector
  have equalD : ∀ i, T.Active i →
      (T.Sinv ⊙ L.D V) i (H.marked j) = fun _=>0 := by
    intro i hi
    funext n
    unfold compose
    by_cases t : T.slots i = true
    · have hrow : ∀ k, T.Sinv i k = fun n => I i k n - I T.b k n :=
        fun k=>by rw [T.Sinv_row i k hi,if_pos t]
      simp only [hrow,Int.sub_eq_add_neg,SeriesDeterminant.left_add,SeriesDeterminant.left_neg,
        IntegralRounding.sum_add]
      have e : L.D V i (H.marked j) = L.D V T.b (H.marked j) := by
        unfold CopyLayout.D
        rw [if_pos (T.new_slot i t),if_pos T.new_b,H.twins_same i t]
      have q := congrFun e n
      have g (m : Nat) (f : Fin m → Int) :
          (IntegralRounding.sum m fun k => -f k) = -(IntegralRounding.sum m f) := by
        induction m with
        | zero => rfl
        | succ m ih => rw [IntegralRounding.sum,ih,IntegralRounding.sum]; omega
      rw [g]
      change (I ⊙ L.D V) i (H.marked j) n + - (I ⊙ L.D V) T.b (H.marked j) n = _
      rw [left_id]; omega
    · have o : L.old i = true := hi.resolve_right t
      simp only [T.Sinv_row i _ hi,if_neg t]
      change (I ⊙ L.D V) i (H.marked j) n=_
      rw [left_id]
      simp [CopyLayout.D,o]
  rw [mul_sub_right,right_id]
  funext n; simp only [sub,add,neg,equalD _ hi,T.Sinv_marked_column _ (H.marked_old j)]
  simp

/-- The basis change cannot put an active coordinate at either protected
vertex. This remains true for active logical identity slots. -/
theorem S_inactive_row (k i : Fin d)
    (ko : L.old k = false) (ks : T.slots k = false)
    (ka : k ≠ T.a) (hi : T.Active i) : T.S k i = fun _=>0 := by
  have ki : k≠i := by
    intro e; subst i
    rcases hi with q|q
    · simp [ko] at q
    · simp [ks] at q
  rw [T.S_col k i hi]
  funext n
  by_cases t : T.slots i = true <;> simp [t,I,identity,ki,ka]

theorem S_supplier (i : Fin d) (hi : T.Active i) : T.S H.bridge.src i = fun _=>0 :=
  S_inactive_row (T:=T) _ _ H.new_s H.ns H.s_a hi

theorem S_distributor (i : Fin d) (hi : T.Active i) : T.S H.bridge.dst i = fun _=>0 :=
  S_inactive_row (T:=T) _ _ H.new_r H.nr H.r_a hi

theorem KL_supplier :
    H.KL H.bridge.src = (I +ₘ bridgeMatrix H.bridge) H.bridge.src := by
  have a := (old_inactive L (V:=V) H.new_s).2
  have b := (old_inactive L (V:=V) H.new_r).2
  unfold KL leftChart
  rw [mul_add_left,left_id]
  funext j n
  simp only [add]
  rw [row_sub_fixed a,row_sparse_product]
  dsimp only
  rw [row_sub_fixed b]
  unfold bridgeMatrix sparse
  simp only [true_and]
  by_cases e : j=H.bridge.dst
  · subst j
    rw [if_pos rfl,show (I : M Int d) H.bridge.dst H.bridge.dst = SeriesInverse.unit Int by funext n; simp [I,identity],
      mul_unit]
  · rw [if_neg e,show (I : M Int d) H.bridge.dst j = fun _=>0 by funext n; simp [I,identity,Ne.symm e],
      SeriesInverse.comm,zero_left]

theorem through_supplier (A : M Int d) (a : A H.bridge.src =
    (I +ₘ bridgeMatrix H.bridge) H.bridge.src)
    (i : Fin d) (hi : T.Active i) : (A ⊙ T.S) H.bridge.src i = fun _=>0 := by
  have eq : (A ⊙ T.S) H.bridge.src i =
      ((I +ₘ bridgeMatrix H.bridge) ⊙ T.S) H.bridge.src i := by
    funext n; unfold compose; rw [a]
  rw [eq,mul_add_left,left_id]
  funext n; simp only [add]
  rw [H.S_supplier i hi,row_sparse_product]
  dsimp only
  rw [H.S_distributor i hi,SeriesInverse.comm,zero_left]
  rfl

/-- Every lifted left root supported in the active coordinates fixes
the supplier row, not just the total endpoint product. -/
theorem left_protection (i : Fin d) (hi : T.Active i) :
    H.Pleft H.bridge.src i = fun _=>0 :=
  H.through_supplier _ H.KL_supplier i hi

def physical := H.KL ⊙ (I -ₘ L.coarse V) ⊙ H.TR

/-- Transpose-free form of the right supplier test: the original
presentation's supplier row annihilates each active right direction. -/
theorem right_protection (i : Fin d) (hi : T.Active i) :
    (H.physical ⊙ H.Pright) H.bridge.src i = fun _=>0 := by
  have g := L.support H.assigned
  have h := charts_inverse g.2.2.1 g.2.2.2 (bridge_square H.bridge H.ends_distinct)
  unfold physical Pright
  rw [←mul_assocM, mul_assocM (H.KL ⊙ (I -ₘ L.coarse V)),
    show H.TR ⊙ H.TRinv = I from h.2.2.1,right_id]
  exact H.through_supplier _ (supplier_covector L V H.bridge H.new_s H.new_r) i hi

theorem physical_reframe : H.physical = H.Pleft ⊙ (I -ₘ L.coarse V) ⊙ H.PrightInv := by
  have md : ∀ i j, L.old i = false ∨ L.old j = false → L.coarse V i j = fun _=>0 := by
    intro i j h
    rcases h with e|e
    · exact (old_inactive L (V:=V) e).1 _
    · funext n; unfold CopyLayout.coarse
      apply sum_zero; intro k; rw [H.assigned k j e]; split <;> rfl
  unfold physical Pleft PrightInv
  simp only [mul_assocM]
  rw [←mul_assocM T.S (I -ₘ L.coarse V),T.central _ md,mul_assocM (I -ₘ L.coarse V),
    ←mul_assocM T.S T.Sinv,T.inverse.1,left_id]


end ProtectedHub
end SFTDimension.HubChart
