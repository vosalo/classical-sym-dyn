import SFTDimension.SignedRelationTail
import SFTDimension.TwoTailBoundary

/-! Weighted countdown clock on a rectangular board. The polynomial
coefficient M(i,j,h) is at duration h+1, in the unreflected row-source
convention. The actual row clock uses base j -> level h of chain i,
so positive levels have the unique predecessor countdown arrow.
All coefficient slots may be signed. -/
namespace SFTDimension.Signed.Countdown
open Bipartite Periodic PeriodicAction OrbitCount PeriodBound RelationTail
open TwoTailBoundary (pair first_pair second_pair pair_split)

variable {d H : Nat}

abbrev Table (d : Nat) := Fin d→Fin d→Nat→Int
abbrev Index (d H : Nat) := Fin (d*H)
abbrev coord (i : Fin d) (h : Fin H) := pair i h
abbrev chain (pos : 0<H) (x : Index d H) := TwoTailBoundary.first pos x
abbrev level (pos : 0<H) (x : Index d H) := (TwoTailBoundary.second pos x).val

def base (pos : 0<H) (i : Fin d) : Index d H := coord i ⟨0,pos⟩

@[simp] theorem chain_coord (pos : 0<H) (i : Fin d) (h : Fin H) : chain pos (coord i h)=i := first_pair pos i h
@[simp] theorem level_coord (pos : 0<H) (i : Fin d) (h : Fin H) : level pos (coord i h)=h.val := congrArg Fin.val (second_pair pos i h)
@[simp] theorem chain_base (pos : 0<H) (i : Fin d) : chain pos (base pos i)=i := chain_coord pos i _
@[simp] theorem level_base (pos : 0<H) (i : Fin d) : level pos (base pos i)=0 := level_coord pos i _

theorem level_lt (pos : 0<H) (x : Index d H) : level pos x<H := (TwoTailBoundary.second pos x).isLt

theorem equal_of_coords (pos : 0<H) {u v : Index d H}
    (hc : chain pos u=chain pos v) (hl : level pos u=level pos v) : u=v := by
  have hc' : TwoTailBoundary.first pos u=TwoTailBoundary.first pos v := hc
  rw [←pair_split pos u,←pair_split pos v,hc',show TwoTailBoundary.second pos u=TwoTailBoundary.second pos v from Fin.ext hl]

def clock (pos : 0<H) (M : Table d) : ZMat (d*H) (d*H) :=
  ZMat.ofRows fun u v => if level pos u=0 then M (chain pos v) (chain pos u) (level pos v)
    else if chain pos u=chain pos v ∧ level pos v+1=level pos u then 1 else 0

@[simp] theorem clock_entry (pos : 0<H) (M : Table d) (u v : Index d H) :
    (clock pos M).entry u v=if level pos u=0 then M (chain pos v) (chain pos u) (level pos v)
      else if chain pos u=chain pos v ∧ level pos v+1=level pos u then 1 else 0 := ZMat.entry_ofRows _ _ _

theorem clock_base (pos : 0<H) (M : Table d) (i j : Fin d) (h : Fin H) :
    (clock pos M).entry (base pos j) (coord i h)=M i j h.val := by simp

theorem clock_internal (pos : 0<H) (M : Table d) (i : Fin d) (h : Fin H) (hp : 0<h.val) :
    (clock pos M) (unitVec (coord i h))=unitVec (coord i ⟨h.val-1,by omega⟩) := by
  funext v
  change (clock pos M).entry (coord i h) v=unitVec _ v
  rw [clock_entry,chain_coord,level_coord,if_neg (by omega)]
  by_cases q : coord i (⟨h.val-1,by omega⟩ : Fin H)=v
  · subst v; simp [unitVec]; omega
  · rw [unitVec,if_neg q,if_neg]
    intro he
    apply q
    exact equal_of_coords pos (by simp [he.1]) (by simp; omega)

theorem clock_slow (pos : 0<H) (M : Table d) (u v : Index d H)
    (he : (clock pos M).entry u v≠0) : level pos u≤level pos v+1 := by
  rw [clock_entry] at he
  split at he
  next e => omega
  next e =>
    split at he
    · omega
    · contradiction

/-- Raise every represented duration by k, clipping at the end of
the board. -/
def shift (pos : 0<H) (k : Nat) : ZMat (d*H) (d*H) where
  act x v := if hk : k≤level pos v then x (coord (chain pos v) ⟨level pos v-k,by have := level_lt pos v; omega⟩) else 0
  add x y i := by split <;> rfl

@[simp] theorem shift_coord (pos : 0<H) (k : Nat) (x : Vec (d*H)) (i : Fin d) (h : Fin H) :
    shift pos k x (coord i h)=if hk:k≤h.val then x (coord i ⟨h.val-k,by omega⟩) else 0 := by
  unfold shift; simp

theorem shift_at (pos : 0<H) (k : Nat) (x : Vec (d*H)) (v : Index d H) :
    shift pos k x v=if hk:k≤level pos v then x (coord (chain pos v) ⟨level pos v-k,by have := level_lt pos v; omega⟩) else 0 := rfl

@[simp] theorem shift_zero (pos : 0<H) (x : Vec (d*H)) : shift pos 0 x=x := by
  funext v; rw [shift_at,dif_pos (Nat.zero_le _)]
  simp only [Nat.sub_zero]
  exact congrArg x (pair_split pos v)

theorem shift_unit (pos : 0<H) (k : Nat) (i : Fin d) (h : Fin H) :
    shift pos k (unitVec (coord i h)) = if hk:h.val+k<H then unitVec (coord i ⟨h.val+k,hk⟩) else fun _=>0 := by
  funext v
  rw [shift_at]
  by_cases hk : h.val+k<H
  · rw [dif_pos hk]
    by_cases q:k≤level pos v
    · rw [dif_pos q]
      have eq : coord i h=coord (chain pos v) (⟨level pos v-k,by have := level_lt pos v; omega⟩ : Fin H) ↔
          coord i (⟨h.val+k,hk⟩ : Fin H)=v := by
        constructor
        · intro e
          have c := congrArg (chain pos) e
          have l := congrArg (level pos) e
          simp at c l
          exact equal_of_coords pos (by simp [c]) (by simp; omega)
        · intro e
          have c := congrArg (chain pos) e
          have l := congrArg (level pos) e
          simp at c l
          exact equal_of_coords pos (by simp [c]) (by simp; omega)
      simp only [unitVec,eq]
    · rw [dif_neg q,unitVec,if_neg]
      intro e
      apply q
      have l := congrArg (level pos) e
      simp at l
      omega
  · rw [dif_neg hk]
    by_cases q:k≤level pos v
    · rw [dif_pos q,unitVec,if_neg]
      intro e
      have l := congrArg (level pos) e
      simp at l
      have := level_lt pos v
      omega
    · rw [dif_neg q]

/-- Clip unreachable top levels before shifting. -/
def window (pos : 0<H) (k : Nat) : ZMat (d*H) (d*H) where
  act x v := if level pos v+k<H then x v else 0
  add x y i := by split <;> rfl

theorem window_unit (pos : 0<H) (k : Nat) (i : Fin d) (h : Fin H) :
    window pos k (unitVec (coord i h)) = if h.val+k<H then unitVec (coord i h) else fun _=>0 := by
  funext v
  change (if level pos v+k<H then unitVec (coord i h) v else 0) = _
  by_cases q:coord i h=v
  · subst v; by_cases t:h.val+k<H <;> simp [unitVec,t]
  · by_cases s:h.val+k<H <;> by_cases t:level pos v+k<H <;> simp [q,s,t,unitVec]

/-- Linear identity on the clipped shift, checked on every standard
basis vector, without any positivity assumption. -/
theorem clock_shift (pos : 0<H) (M : Table d) (k : Nat) :
    (shift pos (k+1)).mul (clock pos M) = (window pos (k+1)).mul (shift pos k) := by
  apply LateShear.zmat_ext
  intro u v
  rw [←pair_split pos u]
  let i := chain pos u
  let h := TwoTailBoundary.second pos u
  change (clock pos M (shift pos (k+1) (unitVec (coord i h)))) v =
    shift pos k (window pos (k+1) (unitVec (coord i h))) v
  rw [shift_unit,window_unit]
  by_cases q:h.val+(k+1)<H
  · rw [dif_pos q,if_pos q,clock_internal pos M i (⟨h.val+(k+1),q⟩ : Fin H) (by change 0<h.val+(k+1); omega),shift_unit]
    have he : h.val+k<H := by omega
    rw [dif_pos he]
    congr 2
  · rw [dif_neg q,if_neg q,ZMat.zero,ZMat.zero]

/-- Row separation avoids having to interpret a signed periodic point. -/
def row (pos : 0<H) (M : Table d) (i : Fin d) : Vec (d*H) := (clock pos M) (unitVec (base pos i))
@[simp] theorem row_at (pos : 0<H) (M : Table d) (i : Fin d) (v : Index d H) :
    row pos M i v=M (chain pos v) i (level pos v) := by
  change (clock pos M).entry (base pos i) v=_
  simp

def WindowBound (M : Table d) (H a : Nat) : Prop := ∀ i j h, H≤h+a→M i j h=0

theorem row_window (pos : 0<H) {a k : Nat} {M : Table d} (h : WindowBound M H a) (le : k≤a) (i : Fin d) :
    window pos k (row pos M i)=row pos M i := by
  funext v
  change (if level pos v+k<H then row pos M i v else 0) = _
  split
  · rfl
  next e=>symm; rw [row_at]; exact h _ _ _ (by omega)

#print axioms clock_shift
end SFTDimension.Signed.Countdown
