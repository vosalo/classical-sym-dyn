import SFTDimension.PrefixPeriodicBasis
import SFTDimension.KeptCost
import SFTDimension.SignedPath

/-! A long weighted prefix root can be implemented by a sequence of
signed integral shears on the *reflected* unit matrix. At each step the
selected entry is removed from one row and a column is duplicated.
No extra copies or time offsets are needed in this convention.
The cost calculation uses a nonnegative lift of the return factor;
its extra bipartite arrow must visit a forbidden high level. -/
namespace SFTDimension.Signed.LateShear
open Bipartite Periodic PeriodicAction OrbitCount PrefixBasis PeriodBound

variable {d n : Nat} {j p s : Fin d}

def shear (j p : Fin d) : Mat d d where
  act x k := x k + if k = p then x j else 0
  add x y k := by split <;> simp_all <;> omega
  pos x h k := by
    change 0 ≤ x k + if k = p then x j else 0
    have hp := h k; have hj := h j
    split <;> omega

theorem shear_row (i : Fin d) :
    shear j p (unitVec i) = fun v => unitVec i v + if i=j then unitVec p v else 0 := by
  funext v
  simp only [shear,unitVec]
  by_cases a : i=j
  · subst i
    by_cases b : v=p
    · subst v; simp
    · simp [b,Ne.symm b]
  · simp [a]

@[simp] theorem shear_entry (i k : Fin d) :
    mult (shear j p) i k = (if i=k then 1 else 0) + (if i=j ∧ k=p then 1 else 0) := by
  apply Int.ofNat_inj.mp
  rw [mult_cast,shear_row]
  unfold unitVec
  dsimp only
  rw [Int.natCast_add]
  by_cases a : i=j
  · rw [if_pos a]
    by_cases c : k=p
    · rw [if_pos c.symm,if_pos (And.intro a c)]
      split <;> rfl
    · rw [if_neg (Ne.symm c),if_neg (fun h : i=j ∧ k=p=>c h.2)]
      split <;> rfl
  · rw [if_neg a,if_neg (fun h : i=j ∧ k=p=>a h.1)]
    split <;> rfl

def subtractEdge (A : ZMat d d) (j s : Fin d) : ZMat d d where
  act x v := A x v - if v=s then x j else 0
  add x y v := by rw [A.add]; dsimp only; split <;> omega

@[simp] theorem subtract_entry (A : ZMat d d) (i k : Fin d) :
    (subtractEdge A j s).entry i k = A.entry i k - if i=j ∧ k=s then 1 else 0 := by
  unfold ZMat.entry subtractEdge
  simp only [unitVec]
  split <;> split <;> simp_all

theorem zmat_ext {e : Nat} {X Y : ZMat d e} (h : ∀ i k, X.entry i k=Y.entry i k) : X=Y := by
  rw [←X.expand,←Y.expand]
  congr 1; funext i k; exact h i k

/-- The factorization requires exactly one predecessor of the merge target.
No assumption is needed on the multiplicity of the selected edge. -/
theorem product_source (A : ZMat d d) (ne : j ≠ p)
    (pred : ∀ k, A.entry p k=unitVec s k) :
    (integral (shear j p)).mul (subtractEdge A j s) = A := by
  apply zmat_ext; intro i k
  change (subtractEdge A j s) (shear j p (unitVec i)) k = A.entry i k
  rw [shear_row]
  by_cases e : i=j
  · subst i
    simp only [(subtractEdge A j s).add]
    change (subtractEdge A j s).entry j k + (subtractEdge A j s).entry p k = _
    rw [subtract_entry,subtract_entry,pred]
    simp [unitVec,Ne.symm ne,eq_comm]
  · simp only [if_neg e,Int.add_zero]
    change (subtractEdge A j s).entry i k = _
    simp [e]

def target (A : ZMat d d) (j p s : Fin d) : ZMat d d :=
    (subtractEdge A j s).mul (integral (shear j p))

@[simp] theorem target_entry (A : ZMat d d) (i k : Fin d) (ne : j ≠ s) :
    (target A j p s).entry i k = A.entry i k - (if i=j ∧ k=s then 1 else 0) +
      (if k=p then A.entry i j else 0) := by
  change (shear j p ((subtractEdge A j s) (unitVec i))) k = _
  simp only [shear]
  change (subtractEdge A j s).entry i k + (if k=p then (subtractEdge A j s).entry i j else 0) = _
  simp [ne]

def walk (A : ZMat d d) (ne : j ≠ p) (pred : ∀ k,A.entry p k=unitVec s k) :
    Walk A (target A j p s) (integral (shear j p)) 0 :=
  .edge _ _ (product_source A ne pred) rfl

/-- Keep the diagonal arrows and delete the single off-diagonal arrow. -/
theorem diag_embed (ne : j ≠ p) :
    ∃ E : Embed (Mat.id d) (shear j p), E.keep = fun a=>decide (a.src=a.dst) := by
  apply submatrix
  intro i k
  by_cases q : i=k
  · subst k
    rw [List.filter_eq_self.mpr (by intro a ha; simp [arrows] at ha; obtain ⟨_,rfl⟩:=ha; simp)]
    rw [arrows,List.length_map,List.length_finRange,shear_entry]
    have e : ¬(i=j ∧ i=p) := by intro h; exact ne (h.1.symm.trans h.2)
    simp [mult,Mat.id,unitVec,e]
  · have e : (List.filter (fun a : Arrow (shear j p)=>decide (a.src=a.dst)) (arrows (shear j p) i k))=[] := by
      apply List.filter_eq_nil_iff.mpr
      intro a ha
      simp [arrows] at ha
      obtain ⟨_,rfl⟩:=ha
      simp [q]
    rw [e]
    simp [mult,Mat.id,unitVec,q]

private theorem keep_all (V : Mat d d) : ∃ E : Embed V V, E.keep=fun _=>true := by
  apply submatrix
  intro i k
  rw [List.filter_eq_self.mpr (fun _ _=>rfl)]
  simp [arrows]

/-- A nonzero edge of S in the protected congruent lift is a nonzero
edge in the signed S. In particular no new nonzero support is introduced. -/
theorem support (S : ZMat d d) (J : Nat) (x : Arrow (reduce J S)) :
    S.entry x.src x.dst ≠ 0 := by
  intro h
  have t := x.copy.isLt
  simp [reduce,h] at t

/-- The shear can be discarded in every protected periodic word.
The entire signed cost is zero, with the original canonical basis.
The grade here can be zero away from the single padded chain. -/
theorem zero_cost (S : ZMat d d) (level : Fin d→Nat) (hn : 0<n) (ne : j≠p)
    (lowj : level j=0) (highs : n≤level s)
    (pred : ∀ k, S.entry p k=unitVec s k)
    (graded : ∀ u v, S.entry u v ≠ 0 → level u=0∨level u=level v+1) :
    cost (integral (shear j p)) S n = 0 := by
  let V := reduce n S
  let U := shear j p
  have grades : CoGraded (U.thenM V) level := by
    intro a
    let t := unpack (R:=U) (S:=V) rfl a
    have hl := (fields (R:=U) (S:=V) rfl a).1
    have hr := (fields (R:=U) (S:=V) rfl a).2
    change t.left.src=a.src at hl
    change t.right.dst=a.dst at hr
    rw [←hl,←hr]
    by_cases q : t.left.src=t.left.dst
    · rw [q,t.ok]
      exact graded _ _ (support S n t.right)
    · have hlt : 0 < mult (shear j p) t.left.src t.left.dst := Nat.zero_lt_of_lt t.left.copy.isLt
      rw [shear_entry,if_neg q,Nat.zero_add] at hlt
      have he : t.left.src=j ∧ t.left.dst=p := by split at hlt <;> simp_all
      exact Or.inl (by rw [he.1,lowj])
  obtain ⟨E,hE⟩ := diag_embed ne
  obtain ⟨D,hD⟩ := keep_all V
  have all (m : Nat) (hm : 0<m) (le : m≤n) (i : Fin (count (U.thenM V) m)) :
      (E.prod D).active m (representative (U.thenM V) m i)=true := by
    let x := representative (U.thenM V) m i
    have hx : Least x m := OrbitCount.least i
    apply ((E.prod D).active_iff hx).mpr
    intro k
    let t := unpack (R:=U) (S:=V) rfl (x.word k)
    change (E.keep t.left && D.keep t.right) = true
    rw [hE,hD,Bool.and_true,decide_eq_true_eq]
    by_cases q : t.left.src=t.left.dst
    · exact q
    exfalso
    have hlt : 0 < mult (shear j p) t.left.src t.left.dst := Nat.zero_lt_of_lt t.left.copy.isLt
    rw [shear_entry,if_neg q,Nat.zero_add] at hlt
    have he : t.left.src=j ∧ t.left.dst=p := by split at hlt <;> simp_all
    have e : t.right.src=p := t.ok.symm.trans he.2
    have hz := support S n t.right
    rw [e,pred] at hz
    have ed : t.right.dst=s := by unfold unitVec at hz; split at hz <;> simp_all
    have hh := (fields (R:=U) (S:=V) rfl (x.word k)).2
    change t.right.dst=(x.word k).dst at hh
    have hs : (x.word (k+1)).src=s := (x.next k).symm.trans (hh.symm.trans ed)
    have small := co_periodic_bounded level grades x hx (k+1)
    unfold levelAt at small
    rw [hs] at small
    omega
  rw [cost_lift (show Cong n (integral U) (integral U) from fun _ _=>rfl) (reduce_spec n S) hn (Nat.le_refl n),
    ← kept_cost_through E D all hn,←cost_integral _ _ hn,identity _ hn]

#print axioms product_source
#print axioms target_entry
#print axioms zero_cost
end SFTDimension.Signed.LateShear
