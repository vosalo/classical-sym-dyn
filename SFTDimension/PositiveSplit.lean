import SFTDimension.PositiveSupply

/-!
Physical outsplit from multiplicities. An arbitrary finite vertex
projection specifies the copies. Each assigned departure multiplicity
is repeated at all lifts of its target. The original graph is recovered
by summing over source copies. No symbolic isomorphism is taken as input.
-/
namespace SFTDimension.Rectangle.Positive.Split
variable {d : Nat} (p : Fin d → Fin d) (R : Counts d)

def part (i : Edge d) (a : Fin d) : List (Fin d × Nat) :=
  if p a = i.src then
    (List.range (R ⟨a,i.dst,i.extra⟩).toNat).map fun n => (a,n)
  else []

def names (i : Edge d) := (List.finRange d).flatMap (part p R i)

def coarse : Counts d := fun i => (names p R i).length

def fine : Counts d := fun i => R ⟨i.src,p i.dst,i.extra⟩

theorem mem_part (i : Edge d) (a : Fin d) (z : Fin d × Nat) :
    z ∈ part p R i a ↔ p a = i.src ∧ z.1 = a ∧ (z.2:Int) < R ⟨a,i.dst,i.extra⟩ := by
  obtain ⟨x,n⟩ := z
  unfold part
  split
  next h =>
    simp only [List.mem_map,List.mem_range,Prod.mk.injEq,h,true_and]
    constructor
    · rintro ⟨k,hk,rfl,rfl⟩
      exact ⟨rfl,by omega⟩
    · rintro ⟨rfl,hn⟩
      exact ⟨n,by omega,rfl,rfl⟩
  next h => simp [h]

theorem mem_names (i : Edge d) (z : Fin d × Nat) :
    z ∈ names p R i ↔ p z.1 = i.src ∧ (z.2:Int) < R ⟨z.1,i.dst,i.extra⟩ := by
  constructor
  · intro h
    obtain ⟨x,_,hz⟩ := List.mem_flatMap.mp h
    obtain ⟨a,e,b⟩ := (mem_part p R i x z).mp hz
    rw [e]
    exact ⟨a,b⟩
  · rintro ⟨a,b⟩
    exact List.mem_flatMap.mpr ⟨z.1,List.mem_finRange _,(mem_part p R i _ z).mpr ⟨a,rfl,b⟩⟩

theorem nodup (i : Edge d) : (names p R i).Nodup := by
  have h : (List.finRange d).Nodup := by
    refine List.pairwise_iff_getElem.mpr ?_
    intro x y _ _ h e
    have := congrArg Fin.val e
    simp only [List.getElem_finRange, Fin.val_cast] at this
    omega
  unfold names
  generalize List.finRange d = L at *
  induction L with
  | nil => simp
  | cons a l ih =>
    obtain ⟨h1,h2⟩ := List.nodup_cons.mp h
    rw [List.flatMap_cons]
    refine List.nodup_append.mpr ⟨?_,ih h2,?_⟩
    · unfold part
      split
      · exact List.pairwise_map.mpr (List.Pairwise.imp
          (fun {_ _} ne e => ne (congrArg Prod.snd e)) List.nodup_range)
      · simp
    · rintro x hx y hy rfl
      obtain ⟨b,hb,hx'⟩ := List.mem_flatMap.mp hy
      have u := ((mem_part p R i a x).mp hx).2.1
      have v := ((mem_part p R i b x).mp hx').2.1
      rw [← v,u] at hb
      exact h1 hb

def tag (a : Letter (coarse p R)) : Fin d × Nat :=
  (names p R a.edge)[a.idx]'(Int.ofNat_lt.mp a.ok)

theorem tag_ok (a : Letter (coarse p R)) :
    p (tag p R a).1 = a.edge.src ∧
    ((tag p R a).2:Int) < R ⟨(tag p R a).1,a.edge.dst,a.edge.extra⟩ :=
  (mem_names p R _ _).mp (List.getElem_mem _)

theorem tag_inj {a b : Letter (coarse p R)} (e : a.edge = b.edge)
    (k : tag p R a = tag p R b) : a = b := by
  obtain ⟨i,x,hx⟩ := a
  obtain ⟨j,y,hy⟩ := b
  dsimp at e
  subst j
  refine Letter.ext ?_ ?_
  · rfl
  change x = y
  have h := List.pairwise_iff_getElem.mp (nodup p R i)
  by_cases u : x < y
  · exact False.elim (h x y (Int.ofNat_lt.mp hx) (Int.ofNat_lt.mp hy) u k)
  by_cases v : y < x
  · exact False.elim (h y x (Int.ofNat_lt.mp hy) (Int.ofNat_lt.mp hx) v k.symm)
  omega

theorem projection (b : Letter (fine p R)) :
    ∃ a : Letter (coarse p R), a.edge = ⟨p b.edge.src,p b.edge.dst,b.edge.extra⟩ ∧
      tag p R a = (b.edge.src,b.idx) := by
  let i : Edge d := ⟨p b.edge.src,p b.edge.dst,b.edge.extra⟩
  have h := (mem_names p R i (b.edge.src,b.idx)).mpr ⟨rfl,b.ok⟩
  obtain ⟨k,q⟩ := List.mem_iff_get.mp h
  exact ⟨⟨i,k.val,Int.ofNat_lt.mpr k.isLt⟩,rfl,q⟩

noncomputable def split {n : Nat} (h : Bounded (lab (coarse p R)) n) :
    Outsplit (lab (coarse p R)) (lab (fine p R)) where
  proj b := (projection p R b).choose
  copy a := (tag p R a).1
  src b := (congrArg Prod.fst (projection p R b).choose_spec.2).symm
  len := by
    intro b
    unfold lab
    rw [(projection p R b).choose_spec.1]
    rfl
  compatible := by
    intro b a x
    unfold lab at *
    rw [(projection p R b).choose_spec.1]
    change p b.edge.dst = a.edge.src
    rw [x,(tag_ok p R a).1]
  lift := by
    intro a a' h
    let j : Edge d := ⟨(tag p R a).1,(tag p R a').1,a.edge.extra⟩
    have hj : p (tag p R a').1 = a.edge.dst := (tag_ok p R a').1.trans h.symm
    have v : ((tag p R a).2 : Int) < fine p R j := by
      unfold fine
      dsimp [j]
      rw [hj]
      exact (tag_ok p R a).2
    let b : Letter (fine p R) := ⟨j,(tag p R a).2,v⟩
    refine ⟨b,tag_inj p R ?_ (projection p R b).choose_spec.2,rfl⟩
    rw [(projection p R b).choose_spec.1]
    dsimp [b,j]
    rw [(tag_ok p R a).1,hj]
  unique := by
    intro b c a' he x y
    have t := (projection p R b).choose_spec.2
    rw [he,(projection p R c).choose_spec.2] at t
    have u := (projection p R b).choose_spec.1
    rw [he,(projection p R c).choose_spec.1] at u
    have len := congrArg Edge.extra u.symm
    exact Letter.ext (Edge.ext (congrArg Prod.fst t.symm) (x.trans y.symm)
      len) (congrArg Prod.snd t.symm)
  bound := n
  bounded := h

theorem move (f : Retiming.FiniteTable (coarse p R)) :
    Move (lab (coarse p R)) (lab (fine p R)) := by
  obtain ⟨_,h⟩ := f
  exact .split (split p R h)

theorem finite (f : Retiming.FiniteTable (coarse p R)) : Retiming.FiniteTable (fine p R) := by
  obtain ⟨n,h⟩ := f
  exact ⟨n,fun b => Int.le_trans (Int.le_of_eq ((split p R h).len b)) (h _)⟩

end SFTDimension.Rectangle.Positive.Split
