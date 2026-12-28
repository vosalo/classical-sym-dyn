import SFTDimension.SignedLateShear

/-! Deleting inactive extra arrows from the first factor of a signed
RS comparison. Both factors are reduced modulo the protected modulus;
reduction never introduces a nonzero entry at a zero slot. A sink or
source projection has zero cost in either direction. -/
namespace SFTDimension.Signed.ProtectedFactors
open Bipartite Periodic PeriodicAction OrbitCount PeriodBound PrefixBasis LateShear LocalCost

variable {d n : Nat}

theorem mod_large (hn : 0<n) : 1<modulus n := by
  have dv := modulus_dvd (show 0<1 by omega : 0<1) hn
  have h := Nat.le_of_dvd (modulus_pos n) dv
  change 24 ≤ modulus n at h
  omega

@[simp] theorem reduce_diagonal (F : ZMat d d) (hn : 0<n) (i : Fin d)
    (h : F.entry i i=1) : mult (reduce n F) i i=1 := by
  rw [reduce,mult_matrix,h,Int.emod_eq_of_lt (by omega) (by have := mod_large hn; omega)]
  rfl

private theorem keep_all (V : Mat d d) : ∃ E : Embed V V, E.keep=fun _=>true := by
  apply submatrix
  intro i k
  rw [List.filter_eq_self.mpr (fun _ _=>rfl)]
  simp [arrows]

/-- Genuine ordered inclusion of the single diagonal arrows; no
assumption on off-diagonal entries. -/
theorem diag_embed (U : Mat d d) (diag : ∀ i,mult U i i=1) :
    ∃ E : Embed (Mat.id d) U, E.keep=fun a=>decide (a.src=a.dst) := by
  apply submatrix
  intro i k
  by_cases q : i=k
  · subst k
    rw [List.filter_eq_self.mpr (by intro a ha; simp [arrows] at ha; obtain ⟨_,rfl⟩:=ha; simp)]
    rw [arrows,List.length_map,List.length_finRange,diag]
    simp [mult,Mat.id,unitVec]
  · have e : (List.filter (fun a : Arrow U=>decide (a.src=a.dst)) (arrows U i k))=[] := by
      apply List.filter_eq_nil_iff.mpr
      intro a ha
      simp [arrows] at ha
      obtain ⟨_,rfl⟩:=ha
      simp [q]
    rw [e]
    simp [mult,Mat.id,unitVec,q]

/-- If all protected period points of the lifted bipartite product
use only diagonal arrows of the first factor then its signed cost is
zero, including the dyadic carry. -/
theorem zero_of_diagonal (R S : ZMat d d) (hn : 0<n)
    (diag : ∀ i,R.entry i i=1)
    (all : ∀ m : Nat, 0<m → m≤n → ∀ x : Point ((reduce n R).thenM (reduce n S)),
       Least x m → ∀ k : Int,
       let t := unpack (R:=reduce n R) (S:=reduce n S) rfl (x.word k)
       t.left.src=t.left.dst) :
    cost R S n=0 := by
  let U := reduce n R
  let V := reduce n S
  obtain ⟨E,hE⟩ := diag_embed U (fun i=>reduce_diagonal R hn i (diag i))
  obtain ⟨D,hD⟩ := keep_all V
  have active (m : Nat) (hm : 0<m) (le : m≤n) (i : Fin (count (U.thenM V) m)) :
      (E.prod D).active m (representative (U.thenM V) m i)=true := by
    let x := representative (U.thenM V) m i
    have hx : Least x m := OrbitCount.least i
    apply ((E.prod D).active_iff hx).mpr
    intro k
    let t := unpack (R:=U) (S:=V) rfl (x.word k)
    change (E.keep t.left && D.keep t.right)=true
    rw [hE,hD,Bool.and_true,decide_eq_true_eq]
    exact all m hm le x hx k
  rw [cost_lift (reduce_spec n R) (reduce_spec n S) hn (Nat.le_refl n),
    ←kept_cost_through E D active hn,←cost_integral _ _ hn,identity _ hn]

/-- A grade is allowed to jump UP arbitrarily in a single edge. But
it cannot decrease by more than one except from grade zero (where
the inequality is automatic). Thus a high grade cannot return to
zero too soon. -/
def Slow (A : Mat d d) (grade : Fin d→Nat) : Prop :=
    ∀ a : Arrow A, grade a.src≤grade a.dst+1

theorem slow_many {A : Mat d d} {grade : Fin d→Nat} (h : Slow A grade)
    (x : Point A) (i : Int) (m : Nat) : levelAt grade x i≤levelAt grade x (i+m)+m := by
  induction m generalizing i with
  | zero=>simp
  | succ m ih=>
    have he := h (x.word i)
    unfold levelAt at he
    rw [x.next i] at he
    have t := ih (i+1)
    rw [show i+1+(m:Int)=i+((m+1:Nat):Int) by omega] at t
    unfold levelAt at t ⊢
    omega

theorem periodic_word {A : Mat d d} {x : Point A} (h : Least x n) (i : Int) :
    x.word (i+n)=x.word i := by
  have he := congrArg (fun y : Point A=>y.word i) h.2.1
  change x.word ((n:Int)+i)=x.word i at he
  rwa [Int.add_comm] at he

/-- If a periodic point ever visits a forbidden tail, whose internal
edges strictly decrease its grade, then it has an entrance from
outside the tail. -/
theorem tail_entrance {A : Mat d d} {grade : Fin d→Nat} {tail : Fin d→Prop}
    (inside : ∀ a : Arrow A,tail a.src→tail a.dst→grade a.dst<grade a.src)
    (x : Point A) (hx : Least x n) (i : Int) (hi : tail (x.word i).src) :
    ∃ k : Int, ¬tail (x.word k).src ∧ tail (x.word (k+1)).src := by
  apply Classical.byContradiction
  intro no
  have back (k : Int) (h : tail (x.word (k+1)).src) : tail (x.word k).src := by
    apply Classical.byContradiction
    intro q
    exact no ⟨k,q,h⟩
  have big (m : Nat) : tail (x.word (i-m)).src ∧
      grade (x.word i).src+m ≤ grade (x.word (i-m)).src := by
    induction m with
    | zero=>simpa
    | succ m ih=>
      let k : Int := i-((m+1:Nat):Int)
      have eq : k+1=i-(m:Int) := by dsimp [k]; omega
      have h := back k (by rw [eq]; exact ih.1)
      have step := inside (x.word k) h (by rw [x.next,eq]; exact ih.1)
      rw [x.next,eq] at step
      refine ⟨h,?_⟩
      change _ ≤ grade (x.word k).src
      omega
  have hb := (big n).2
  have he := periodic_word hx (i-(n:Int))
  rw [show i-(n:Int)+n=i by omega] at he
  rw [←he] at hb
  have := hx.1
  omega

/-- A single entrance into the nilpotent tail must jump from level
zero to level at least n. Every subsequent edge drops level by at
most one. Hence no period <= n can visit the tail. -/
theorem tail_absent {A : Mat d d} {grade : Fin d→Nat} {tail : Fin d→Prop}
    (slow : Slow A grade)
    (inside : ∀ a : Arrow A,tail a.src→tail a.dst→grade a.dst<grade a.src)
    (entry : ∀ a : Arrow A, ¬tail a.src→tail a.dst→grade a.src=0∧n≤grade a.dst)
    {m : Nat} (le : m≤n) (x : Point A) (hx : Least x m) (i : Int) :
    ¬tail (x.word i).src := by
  intro h
  obtain ⟨k,k₀,k₁⟩ := tail_entrance inside x hx i h
  have he := entry (x.word k) k₀ (by rw [x.next]; exact k₁)
  rw [x.next] at he
  have hm := hx.1
  have small := slow_many slow x (k+1) (m-1)
  have eq : k+1+((m-1:Nat):Int)=k+m := by omega
  rw [eq] at small
  unfold levelAt at small
  rw [periodic_word hx k,he.1] at small
  omega

/-- Coordinate projection deleting one literal source or sink. -/
def erase (q : Fin d) : Mat d d where
  act x i := if i=q then 0 else x i
  add x y i := by split <;> simp
  pos x h i := by
    change 0 ≤ if i=q then 0 else x i
    split
    · omega
    · exact h i

@[simp] theorem erase_mult (q i k : Fin d) : mult (erase q) i k = if k=q then 0 else if i=k then 1 else 0 := by
  by_cases a : k=q
  · simp [mult,erase,a]
  · by_cases b : i=k <;> simp [mult,erase,unitVec,a,b]

theorem erase_embed (q : Fin d) : ∃ E : Embed (erase q) (Mat.id d), E.keep=fun a=>decide (a.dst≠q) := by
  apply submatrix
  intro i k
  rw [erase_mult]
  by_cases h : k=q
  · rw [if_pos h]
    have e : (List.filter (fun a : Arrow (Mat.id d)=>decide (a.dst≠q)) (arrows (Mat.id d) i k))=[] := by
      apply List.filter_eq_nil_iff.mpr
      intro a ha
      simp [arrows] at ha
      obtain ⟨_,rfl⟩:=ha
      simp [h]
    rw [e]; rfl
  · rw [if_neg h]
    rw [List.filter_eq_self.mpr (by intro a ha; simp [arrows] at ha; obtain ⟨_,rfl⟩:=ha; simp [h])]
    rw [arrows,List.length_map,List.length_finRange]
    simp [mult,Mat.id,unitVec]
    split <;> rfl

/-- Deleting a source or sink changes no protected costs. The signed
matrix may be entirely arbitrary outside the deleted coordinate. -/
theorem erase_cost (A : ZMat d d) (q : Fin d) (hn : 0<n)
    (inactive : (∀ i,A.entry q i=0) ∨ (∀ i,A.entry i q=0)) :
    cost (integral (erase q)) A n=0 := by
  let V := reduce n A
  obtain ⟨E,hE⟩ := erase_embed q
  obtain ⟨D,hD⟩ := keep_all V
  have all (m : Nat) (hm : 0<m) (le : m≤n) (i : Fin (count ((Mat.id d).thenM V) m)) :
      (E.prod D).active m (representative ((Mat.id d).thenM V) m i)=true := by
    let x := representative ((Mat.id d).thenM V) m i
    have hx : Least x m := OrbitCount.least i
    apply ((E.prod D).active_iff hx).mpr
    intro k
    let t := unpack (R:=Mat.id d) (S:=V) rfl (x.word k)
    change (E.keep t.left && D.keep t.right)=true
    rw [hE,hD,Bool.and_true,decide_eq_true_eq]
    intro eq
    have hz := LateShear.support A n t.right
    have qsrc : t.right.src=q := t.ok.symm.trans eq
    rcases inactive with sink|source
    · exact hz (qsrc ▸ sink t.right.dst)
    · have hp : t.left.src=t.left.dst := by
        have e : 0<mult (Mat.id d) t.left.src t.left.dst := Nat.zero_lt_of_lt t.left.copy.isLt
        by_cases f : t.left.src=t.left.dst
        · exact f
        · simp [mult,Mat.id,unitVec,f] at e
      have hs := (fields (R:=Mat.id d) (S:=V) rfl (x.word k)).1
      have hd := (fields (R:=Mat.id d) (S:=V) rfl (x.word (k-1))).2
      let u := unpack (R:=Mat.id d) (S:=V) rfl (x.word (k-1))
      change u.right.dst=(x.word (k-1)).dst at hd
      have hh := (x.next (k-1)).symm
      rw [show k-1+1=k by omega] at hh
      have ed : u.right.dst=q := hd.trans (hh.symm.trans (hs.symm.trans (hp.trans eq)))
      have nz := LateShear.support A n u.right
      exact nz (ed ▸ source u.right.src)
  have h₀ := kept_cost_through E D all hn
  rw [cost_lift (show Cong n (integral (erase q)) (integral (erase q)) from fun _ _=>rfl) (reduce_spec n A) hn (Nat.le_refl n),
    h₀,←cost_integral _ _ hn,identity _ hn]

#print axioms zero_of_diagonal
#print axioms tail_absent
#print axioms erase_cost
end SFTDimension.Signed.ProtectedFactors
