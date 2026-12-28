import SFTDimension.CommonHubMatching
import SFTDimension.BridgeGrowth

/-! Sufficient abundance for the actual terminal families: after
deleting one named arrow, the remaining matrix is primitive and
branching. The argument works with parallel arrows, and gives a spare
unselected terminal for each starting vertex. -/
namespace SFTDimension.TerminalAbundance
open Bipartite CommonHubCount CommonHubMatching
variable {d e H : Nat} {A : Mat d d} {R : Mat d e} (pivot : Arrow A)

def deleted : Mat d d :=
  Mat.fromRows (fun i j => ((mult A i j - if i=pivot.src ∧ j=pivot.dst then 1 else 0 : Nat) : Int))
    (by intro i j; exact Int.natCast_nonneg _)

theorem mult_deleted (i j : Fin d) :
    mult (deleted pivot) i j=mult A i j-(if i=pivot.src ∧ j=pivot.dst then 1 else 0) := by
  unfold deleted mult
  rw [Mat.fromRows_unit,Int.toNat_natCast]

def liftArrow (x : Arrow (deleted pivot)) : Arrow A := by
  let c := x.copy.val
  let bump := if x.src=pivot.src ∧ x.dst=pivot.dst ∧ pivot.copy.val≤c then 1 else 0
  refine ⟨x.src,x.dst,⟨c+bump,?_⟩⟩
  have b := Nat.lt_of_lt_of_eq x.copy.isLt (mult_deleted pivot x.src x.dst)
  change c < mult A x.src x.dst - (if x.src=pivot.src ∧ x.dst=pivot.dst then 1 else 0) at b
  unfold bump
  split
  next eq =>
    rw [if_pos ⟨eq.1,eq.2.1⟩] at b
    omega
  next eq =>
    split at b <;> omega

theorem lift_src (x : Arrow (deleted pivot)) : (liftArrow pivot x).src=x.src := rfl
theorem lift_dst (x : Arrow (deleted pivot)) : (liftArrow pivot x).dst=x.dst := rfl

theorem lift_ne (x : Arrow (deleted pivot)) : liftArrow pivot x≠pivot := by
  intro eq
  have hs : x.src=pivot.src := congrArg Arrow.src eq
  have ht : x.dst=pivot.dst := congrArg Arrow.dst eq
  have hv := congrArg (fun x : Arrow A => x.copy.val) eq
  change x.copy.val+(if x.src=pivot.src ∧ x.dst=pivot.dst ∧ pivot.copy.val≤x.copy.val then 1 else 0)=pivot.copy.val at hv
  split at hv
  next h => omega
  next h =>
    exact h ⟨hs,ht,by omega⟩

theorem lift_inj : Function.Injective (liftArrow pivot) := by
  intro x y he
  have hs : x.src=y.src := congrArg (fun a : Arrow A => a.src) he
  have ht : x.dst=y.dst := congrArg (fun a : Arrow A => a.dst) he
  have hv := congrArg (fun x : Arrow A => x.copy.val) he
  change x.copy.val+(if x.src=pivot.src ∧ x.dst=pivot.dst ∧ pivot.copy.val≤x.copy.val then 1 else 0)=
    y.copy.val+(if y.src=pivot.src ∧ y.dst=pivot.dst ∧ pivot.copy.val≤y.copy.val then 1 else 0) at hv
  have val : x.copy.val=y.copy.val := by
    split at hv <;> split at hv
    · omega
    · rename_i h h'
      have lt : y.copy.val<pivot.copy.val := by
        apply Nat.lt_of_not_ge
        intro z; exact h' ⟨hs.symm.trans h.1,ht.symm.trans h.2.1,z⟩
      omega
    · rename_i h h'
      have lt : x.copy.val<pivot.copy.val := by
        apply Nat.lt_of_not_ge
        intro z; exact h ⟨hs.trans h'.1,ht.trans h'.2.1,z⟩
      omega
    · omega
  obtain ⟨i,j,k⟩ := x
  obtain ⟨u,v,c⟩ := y
  simp only at hs ht val
  subst_vars
  rw [show k=c from Fin.ext val]

/-- Lift the packed deleted path and append the selected pivot. -/
theorem append_terminal (p : Arrow ((deleted pivot).pow H)) (hp : p.dst=pivot.src) :
    ∃ (q : Arrow (A.pow (H+1))), q.src=p.src ∧ q.dst=pivot.dst ∧
      read q ⟨H,by omega⟩=pivot ∧
      ∀ i : Fin H, read q ⟨i.val,by omega⟩=liftArrow pivot (read p i) := by
  obtain ⟨q,hs,ht,hr⟩ := exists_packed (vertex p) (fun i => liftArrow pivot (read p i))
    (fun i => read_src p i) (fun i => read_dst p i)
  let t : Tile (A.pow H) A := ⟨q,pivot,ht.trans ((vertex_last p).trans hp)⟩
  let r : Arrow (A.pow (H+1)) := pack rfl t
  have eq : splitLast r=t := unpack_pack rfl t
  refine ⟨r,hs.trans (vertex_first p),rfl,?_,?_⟩
  · rw [at_last,eq]
  · intro i
    rw [at_left r i,eq]; exact hr i

variable {j : Fin e}

/-- If path capacity strictly exceeds all desired suffix multiplicities,
there are the required terminal families and a spare unselected
terminal from every original starting vertex. -/
theorem family_of_capacity
    (cap : ∀ a : Fin d, mult R a j < mult ((deleted pivot).pow H) a pivot.src) :
    ∃ F : TerminalFamily A R j H, F.pivot=pivot ∧
      ∀ a : Fin d, ∃ q : Arrow (A.pow (H+1)), q.src=a ∧ q.dst=pivot.dst ∧
        read q ⟨H,by omega⟩=pivot ∧
        (∀ i : Fin (H+1), i.val<H → read q i≠pivot) ∧
        F.selected (TerminalFamily.memory q)=false := by
  let p (a : Fin d) (c : Fin (mult R a j)) : Arrow ((deleted pivot).pow H) :=
    ⟨a,pivot.src,⟨c.val,Nat.lt_trans c.isLt (cap a)⟩⟩
  let q (a : Fin d) (c : Fin (mult R a j)) :=
    Classical.choose (append_terminal pivot (p a c) rfl)
  have spec (a : Fin d) (c : Fin (mult R a j)) :
      (q a c).src=a ∧ (q a c).dst=pivot.dst ∧ read (q a c) ⟨H,by omega⟩=pivot ∧
        ∀ i : Fin H, read (q a c) ⟨i.val,by omega⟩=liftArrow pivot (read (p a c) i) :=
    Classical.choose_spec (append_terminal pivot (p a c) rfl)
  let F : TerminalFamily A R j H := {
    pivot := pivot
    word := q
    src := fun a c => (spec a c).1
    dst := fun a c => (spec a c).2.1
    last := fun a c => (spec a c).2.2.1
    avoids := fun a c i lt => by
      have h := (spec a c).2.2.2 ⟨i.val,lt⟩
      exact fun he => lift_ne pivot _ (h.symm.trans he)
    injective := fun a c t h => by
      have pp : p a c=p a t := read_ext rfl (fun i =>
        lift_inj pivot (((spec a c).2.2.2 i).symm.trans
          ((congrArg (fun z : Arrow (A.pow (H+1)) => read z ⟨i.val,by omega⟩) h).trans ((spec a t).2.2.2 i))))
      exact Fin.ext (congrArg (fun z : Arrow ((deleted pivot).pow H) => z.copy.val) pp)
  }
  refine ⟨F,rfl,?_⟩
  intro a
  let t : Arrow ((deleted pivot).pow H) := ⟨a,pivot.src,⟨mult R a j,cap a⟩⟩
  obtain ⟨v,hs,ht,last,rv⟩ := append_terminal pivot t rfl
  refine ⟨v,hs,ht,last,?_,?_⟩
  · intro i lt e
    exact lift_ne pivot _ ((rv ⟨i.val,lt⟩).symm.trans e)
  · cases e : F.selected (TerminalFamily.memory v)
    · rfl
    · obtain ⟨c,he⟩ := (F.match_word v).mp ⟨last,e⟩
      have u : p v.src c=t := read_ext hs (fun i =>
        lift_inj pivot (((spec v.src c).2.2.2 i).symm.trans
          ((congrArg (fun z : Arrow (A.pow (H+1)) => read z ⟨i.val,by omega⟩) he).trans (rv i))))
      have eq := congrArg (fun z : Arrow ((deleted pivot).pow H) => z.copy.val) u
      change c.val=mult R a j at eq
      have lt := Nat.lt_of_lt_of_eq c.isLt (congrArg (fun z => mult R z j) hs)
      change c.val<mult R a j at lt
      omega

/-- Under primitive and branching pivot deletion all sufficiently
long suffix lengths have enough choices, even uniformly in H. -/
theorem eventual_family (j : Fin e)
    (prim : Primitive (deleted pivot)) (branch : BridgeGrowth.Branching (deleted pivot)) :
    ∃ L, ∀ H≥L, ∃ F : TerminalFamily A R j H, F.pivot=pivot ∧
      ∀ a : Fin d, ∃ q : Arrow (A.pow (H+1)), q.src=a ∧ q.dst=pivot.dst ∧
        read q ⟨H,by omega⟩=pivot ∧
        (∀ i : Fin (H+1), i.val<H → read q i≠pivot) ∧
        F.selected (TerminalFamily.memory q)=false := by
  let M := ((List.finRange d).map (fun a => mult R a j)).sum
  obtain ⟨L,hL⟩ := BridgeGrowth.powers_large prim branch (M+1)
  have le (a : Fin d) : mult R a j≤M := by
    have aux (l : List (Fin d)) (h : a∈l) : mult R a j≤(l.map fun a => mult R a j).sum := by
      induction l with
      | nil => simp at h
      | cons x l ih =>
        rw [List.map_cons,List.sum_cons]
        rcases List.mem_cons.mp h with e|e
        · rw [e]; omega
        · have := ih e; omega
    exact aux _ (List.mem_finRange _)
  exact ⟨L,fun H hH => family_of_capacity pivot (fun a => by
    have := hL H hH a pivot.src
    have := le a
    omega)⟩


open CommonHubMatching ReturnRenewal
variable {B : Mat e e}

/-- Conditional common-hub theorem with no supplied terminal words:
primitive branching pivot deletions suffice, at a common finite
scale, for matching all first-return and based counts. -/
theorem common_from_deletions (q : Arrow (tr B))
    (h : A.thenM R=R.thenM B)
    (pa : Primitive (deleted pivot)) (ba : BridgeGrowth.Branching (deleted pivot))
    (pb : Primitive (deleted q)) (bb : BridgeGrowth.Branching (deleted q)) :
    ∃ H, ∃ F : TerminalFamily A R q.dst H,
      ∃ K : TerminalFamily (tr B) (tr R) F.pivot.dst H,
      F.pivot=pivot ∧ K.pivot=q ∧
      ∃ b f : Nat → Nat,
        (∀ n, Card (Loop (resetGraph F.spec) n) (b n)) ∧
        (∀ n, Card (Loop (Graph.reverse (resetGraph K.spec)) n) (b n)) ∧
        (∀ n, Card (First (resetGraph F.spec) n) (f n)) ∧
        (∀ n, Card (First (Graph.reverse (resetGraph K.spec)) n) (f n)) := by
  obtain ⟨L,hL⟩ := eventual_family (R:=R) pivot q.dst pa ba
  obtain ⟨M,hM⟩ := eventual_family (R:=tr R) q pivot.dst pb bb
  let H := max (max L M) 1
  obtain ⟨F,fp,_⟩ := hL H (by unfold H; omega)
  obtain ⟨K,kp,_⟩ := hM H (by unfold H; omega)
  subst pivot
  exact ⟨H,F,K,rfl,kp,common_returns h F K (congrArg Arrow.dst kp)⟩

end SFTDimension.TerminalAbundance
