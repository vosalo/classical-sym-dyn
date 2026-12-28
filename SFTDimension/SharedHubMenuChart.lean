import SFTDimension.MarkedInventoryAlignment
import SFTDimension.ReturnSupplier

/-! The finite renewal supplier and an aligned extracted pair
jointly pay for a single physical chart with five disjoint spares. -/
namespace SFTDimension.HubChart.SharedPreparation
open Rectangle Retiming SFTDimension.Supply CoreSchedule CoreExtract

theorem finite_of_isolate {d : Nat} {A : Counts d} (h : IsolateShort.FiniteTable A) :
    FiniteTable A := by
  obtain ⟨k,hk⟩ := h
  refine ⟨k+1,fun x=>?_⟩
  have le : x.edge.extra≤k := by
    by_cases b : x.edge.extra≤k
    · exact b
    · have eq := hk x.edge (by omega)
      have := x.ok
      omega
  change x.edge.len≤k+1
  unfold Edge.len
  omega

namespace Canonical
variable {n : Nat} {A : Counts n}
variable (hn : 5≤n) (U : Family) (l : Nat) (f : Nat→Nat)

theorem menu_budget (family : U.A=f) (separate : U.D<l)
    (link : 0<f l) (distributor : 0<f (l+1)) (twins : 7≤f (l+2))
    (retained : 0<f (l+3)) (good : Good A) (finite : FiniteTable A)
    (menu : ∀ k, 0<k → k≤l+3 → A (arc (oldHub n hn) (oldHub n hn) k)=(f k:Int))
    (entrance seed : Fin n→Nat)
    (ent : ∀ j, j≠oldHub n hn → 0<A ⟨oldHub n hn,j,entrance j⟩)
    (ex : ∀ j, j≠oldHub n hn → 0<A ⟨j,oldHub n hn,seed j⟩) :
    (plan n 5 hn U (l-1) l (l+1) (l+2) entrance seed).Budget (RankTiling.pad A (rank n 5)) := by
  apply budget_pad n 5 hn U (l-1) l (l+1) (l+2) entrance seed good finite _ ent ex
  intro k
  by_cases late : l+3<k+1
  · rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),
      if_neg (by omega),if_neg (by omega)]
    exact good _
  · have eq := menu (k+1) (by omega) (by omega)
    change A ⟨oldHub n hn,oldHub n hn,k+1-1⟩ = _ at eq
    rw [Nat.add_sub_cancel] at eq
    rw [eq,family]
    by_cases small : k+1≤U.D
    · rw [if_pos small,if_neg (by omega),if_neg (by omega),
        if_neg (by omega),if_neg (by omega)]
      omega
    · rw [if_neg small]
      by_cases a : k=l-1
      · have := show k+1=l by omega
        rw [if_pos a,if_neg (by omega),if_neg (by omega),if_neg (by omega),this]
        omega
      · rw [if_neg a]
        by_cases b : k=l
        · rw [if_pos b,if_neg (by omega),if_neg (by omega),b]
          omega
        · rw [if_neg b]
          by_cases c : k=l+1
          · rw [if_pos c,if_neg (by omega),c,show l+1+1=l+2 by omega]
            omega
          · rw [if_neg c]
            split
            · next d => rw [d,show l+2+1=l+3 by omega]; omega
            · omega

end Canonical

variable {c h n m E t s N : Nat} {o : Fin c} {f : Nat→Nat}

/-- Reserve three tracking slots and two correction slots together,
with one identical assigned supplier/distributor matrix on the two
physical split charts. The payment is independent of extracted rank. -/
theorem aligned_common_chart (S : AlignedPair c o h n m E t E s N f)
    (core : 5≤c) (atZero : o.val=0)
    (U : Family) (l : Nat) (family : U.A=f) (separate : U.D<l)
    (link : 0<f l) (distributor : 0<f (l+1)) (twins : 7≤f (l+2))
    (retained : 0<f (l+3)) (cutoff : l+3≤N) :
    ∃ (P : Plan (Canonical.rank S.Y.rank 5)),
      P.Budget (RankTiling.pad S.Y.table (Canonical.rank S.Y.rank 5)) ∧
      P.Budget (RankTiling.pad S.right (Canonical.rank S.Y.rank 5)) ∧
      P.L.D (adjacency (P.assign (RankTiling.pad S.Y.table (Canonical.rank S.Y.rank 5)))) =
        P.L.D (adjacency (P.assign (RankTiling.pad S.right (Canonical.rank S.Y.rank 5)))) := by
  have hn : 5≤S.Y.rank := Nat.le_trans core S.Y.core
  have hub : Canonical.oldHub S.Y.rank hn=S.Y.hub o := Fin.ext atZero.symm
  let entrance (v : Fin S.Y.rank) := E
  let seed (v : Fin S.Y.rank) := E+S.durations v
  let P := Canonical.plan S.Y.rank 5 hn U (l-1) l (l+1) (l+2) entrance seed
  refine ⟨P,?_,?_,P.same_D⟩
  · apply Canonical.menu_budget hn U l f family separate link distributor twins retained S.Y.good (finite_of_isolate S.Y.finite)
    · intro k hp hs
      rw [hub]
      exact (S.menu k hp (by omega)).1
    · intro v hv
      have ne : v≠S.Y.hub o := fun eq=>hv (eq.trans hub.symm)
      rw [hub]
      exact (S.left_mark.connectors v ne 0 (Nat.zero_le _)).1
    · intro v hv
      have ne : v≠S.Y.hub o := fun eq=>hv (eq.trans hub.symm)
      rw [hub]
      exact (S.left_mark.connectors v ne 0 (Nat.zero_le _)).2
  · apply Canonical.menu_budget hn U l f family separate link distributor twins retained S.good (finite_of_isolate S.finite)
    · intro k hp hs
      rw [hub]
      exact (S.menu k hp (by omega)).2
    · intro v hv
      have ne : v≠S.Y.hub o := fun eq=>hv (eq.trans hub.symm)
      rw [hub]
      exact (S.right_mark.connectors v ne 0 (Nat.zero_le _)).1
    · intro v hv
      have ne : v≠S.Y.hub o := fun eq=>hv (eq.trans hub.symm)
      rw [hub]
      exact (S.right_mark.connectors v ne 0 (Nat.zero_le _)).2

end SFTDimension.HubChart.SharedPreparation
