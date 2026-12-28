import SFTDimension.TrackedWindows

/-! Finite window presentations separating every phase of every short
periodic orbit, without enumerating periodic points or choosing a
starting conjugacy to another shift. -/
namespace SFTDimension.ShortWindow
open Bipartite Williams PeriodicAction
variable {d m : Nat} {A : Mat d d} {x y : Point A}

def Short (m : Nat) (x : Point A) : Prop := ∃ p : Nat, 0<p ∧ p≤m ∧ x.shift p=x

theorem multiple {p : Nat} (h : x.shift p = x) (q : Nat) :
    x.shift ((p*q:Nat):Int) = x := by
  induction q with
  | zero => simp [OrbitCount.shift_zero]
  | succ q ih =>
    rw [Nat.mul_succ,Int.natCast_add,← OrbitCount.shift_add,ih,h]

theorem separates (hx : Short m x) (hy : Short m y)
    (w : OrbitCount.Window (m*m) x y) : x=y := by
  obtain ⟨p,hp,pm,px⟩ := hx
  obtain ⟨q,hq,qm,qy⟩ := hy
  have le : p*q≤m*m := Nat.mul_le_mul pm qm
  have hy' : y.shift ((p*q:Nat):Int)=y := by rw [Nat.mul_comm]; exact multiple qy p
  exact OrbitCount.window_eq (Nat.mul_pos hp hq) (multiple px q) hy'
    (fun i => w ⟨i.val,Nat.lt_of_lt_of_le i.isLt le⟩)

def Simple (A : Mat d d) : Prop := ∀ i j, mult A i j ≤ 1

def VertexSeparates (m : Nat) (A : Mat d d) : Prop :=
  ∀ x y : Point A, Short m x → Short m y → (x.word 0).src=(y.word 0).src → x=y

noncomputable section
open Classical

theorem exists_window (hp : Primitive A) (m : Nat) :
    ∃ (e : Nat) (B : Mat e e) (F : BlockIso A B) (U : Iso A B),
      Tracks U.act F.act ∧ VertexSeparates m B ∧ Simple B := by
  let hv := TrackedWindows.FullyRealized.primitive hp
  let P := TrackedWindows.edgePartition hv id Function.surjective_id
  have mp : P.Markov := TrackedWindows.partition_markov hv id Function.surjective_id
  obtain ⟨R,_,link,window⟩ := TrackedWindows.refine_window (Q:=P) mp
    (fun _ _ _ _ h => h) (m*m)
  obtain ⟨F,U,hF,eF⟩ := TrackedWindows.endpoint_link hv id Function.surjective_id
  obtain ⟨G,V,hG,eG⟩ := link
  let H := F.thenIso G
  have obs (x : Point A) : H.act x = TrackedWindows.point R x := by
    change G.act (F.act x) = _
    rw [show F.act x = TrackedWindows.point P x from eF x,eG]
  refine ⟨R.size,R.mat,H,U.thenIso V,?_,?_,?_⟩
  · exact hF.comp hG
  · intro y z hy hz same
    let a := H.inv y
    let b := H.inv z
    have ya : H.act a=y := H.right y
    have zb : H.act b=z := H.right z
    have sa : Short m a := by
      obtain ⟨p,hp,pm,per⟩ := hy
      exact ⟨p,hp,pm,(H.period a p).mp (by rwa [ya])⟩
    have sb : Short m b := by
      obtain ⟨p,hp,pm,per⟩ := hz
      exact ⟨p,hp,pm,(H.period b p).mp (by rwa [zb])⟩
    rw [←ya,←zb,obs,obs] at same
    change R.obs a 0=R.obs b 0 at same
    have eq := separates sa sb (fun i => EdgeNames.name_inj (by
      simpa only [Int.zero_add] using (((window a b 0 0).mp same).2 i.val (by omega) (by omega))))
    exact ya.symm.trans ((congrArg H.act eq).trans zb)
  · intro i j
    rw [Part.mat,mult_inc]
    split <;> omega

end

/-- The window method cannot have rank bounded independently of the
cutoff: distinct protected periodic phases require distinct vertices. -/
private theorem length_le {α : Type} [DecidableEq α] {xs ys : List α}
    (nd : xs.Nodup) (sublist : xs ⊆ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx,hn⟩ := List.nodup_cons.mp nd
    obtain ⟨hy,hs⟩ := List.cons_subset.mp sublist
    have le := ih (ys := ys.erase x) hn (by
      intro q hq
      have ne : q ≠ x := by rintro rfl; contradiction
      exact (List.mem_erase_of_ne ne).mpr (hs hq))
    have := List.length_pos_of_mem hy
    rw [List.length_erase_of_mem hy] at le
    simp only [List.length_cons]
    omega

theorem rank_lower (sep : VertexSeparates m A) (l : List (Point A))
    (nd : l.Nodup) (short : ∀ x∈l, Short m x) : l.length≤d := by
  let vertex := fun x : Point A => (x.word 0).src
  have nv : (l.map vertex).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem ?_ nd
    intro a b ha hb ne eq
    exact ne (sep a b (short a ha) (short b hb) eq)
  have le := length_le (ys:=List.finRange d) nv (fun a _ => List.mem_finRange a)
  simpa using le

end SFTDimension.ShortWindow
