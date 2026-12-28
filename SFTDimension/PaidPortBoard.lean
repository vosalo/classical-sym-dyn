import SFTDimension.PrepaidPorts

/-! A concrete full identity stabilization, purchased using at most
two payments per copy at each old vertex. Copies of the hub are paid
at a fixed ordinary nonhub vertex of weight zero. This supplies every
coordinate of every algebraic copied block, not just nonhub slots. -/
namespace SFTDimension.PrepaidPorts.Board
open Rectangle CoreSchedule IsolateShort RankTiling HubPaddingSupply
open UniformPadding
variable {d m : Nat}

abbrev rank (d m : Nat) := d+m*d
theorem old_le (d m : Nat) : d≤rank d m := by unfold rank; omega

def port (k : Fin m) (j : Fin d) : Fin (rank d m) :=
  ⟨d+k.val*d+j.val,by
    have q := Nat.mul_le_mul_right d (show k.val+1≤m from k.isLt)
    rw [Nat.add_mul,Nat.one_mul] at q
    unfold rank
    have := j.isLt
    omega⟩

def copyOf (o : Fin d) (i : Fin (rank d m)) : Fin d :=
  ⟨i.val%d,Nat.mod_lt _ (Nat.zero_lt_of_lt o.isLt)⟩

theorem port_fresh (k : Fin m) (j : Fin d) : d≤(port k j).val := by
  change d≤d+k.val*d+j.val
  omega

theorem old_copy (o j : Fin d) : copyOf o (Rectangle.inc (old_le d m) j)=j := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt j.isLt

theorem port_copy (o : Fin d) (k : Fin m) (j : Fin d) : copyOf o (port k j)=j := by
  apply Fin.ext
  change (d+k.val*d+j.val)%d=j.val
  rw [Nat.add_mod (d+k.val*d) j.val, Nat.add_mod d (k.val*d)]
  simp [Nat.mod_eq_of_lt j.isLt]

theorem port_inj {k l : Fin m} {i j : Fin d}
    (eq : port k i=port l j) : k=l ∧ i=j := by
  have ij := (port_copy i k i).symm.trans ((congrArg (copyOf i) eq).trans (port_copy i l j))
  subst j
  have q := congrArg Fin.val eq
  change d+k.val*d+i.val=d+l.val*d+i.val at q
  have z : k.val*d=l.val*d := by omega
  have nd : 0<d := Nat.zero_lt_of_lt i.isLt
  have q := Nat.eq_of_mul_eq_mul_right nd z
  exact ⟨Fin.ext q,rfl⟩

theorem port_cover (o : Fin d) (z : Fin (rank d m)) (hz : d≤z.val) :
    ∃ k : Fin m,port k (copyOf o z)=z := by
  have dp : 0<d := Nat.zero_lt_of_lt o.isLt
  have lt : z.val-d<m*d := by have := z.isLt; unfold rank at this; omega
  have kd : (z.val-d)/d<m := (Nat.div_lt_iff_lt_mul dp).mpr lt
  let k : Fin m := ⟨(z.val-d)/d,kd⟩
  have r : d+(z.val-d)=z.val := by omega
  have q : z.val%d=(z.val-d)%d := by
    conv => lhs; rw [←r,Nat.add_mod]; simp
  refine ⟨k,Fin.ext ?_⟩
  change d+((z.val-d)/d)*d+z.val%d=z.val
  rw [q,Nat.mul_comm ((z.val-d)/d) d,Nat.add_assoc]
  have e := Nat.mod_add_div (z.val-d) d
  omega

variable (o a : Fin d) (E : Nat)
def srcHub : Fin (rank d m) := Rectangle.inc (old_le d m) o

def entrance (k : Fin m) (j : Fin d) : Edge (rank d m) :=
  ⟨srcHub o,port k j,E⟩

def block (k : Fin m) : List (Edge (rank d m)) :=
  (List.finRange d).map (entrance o E k)

def entrances : List (Edge (rank d m)) :=
  (List.finRange m).flatMap (block o E)

def payer (i : Edge (rank d m)) : Fin d :=
  if copyOf o i.dst=o then a else copyOf o i.dst

def ownPayment (j : Fin d) : Edge d :=
  ⟨o,j,E⟩

def onePayment (j : Fin d) : Edge d :=
  ownPayment o E (if j=o then a else j)

def exitTable (D : Fin d→Nat) : Counts (rank d m) :=
  fun i=>if d≤i.src.val ∧ i.dst=srcHub o ∧ i.extra=E+D (copyOf o i.src) then 1 else 0

def weights (D : Fin d→Nat) (i : Fin (rank d m)) : Nat := D (copyOf o i)

theorem entrance_mem_iff (i : Edge (rank d m)) : i∈entrances o E ↔
    i.src=srcHub o ∧ d≤i.dst.val ∧ i.extra=E := by
  constructor
  · intro mem
    obtain ⟨k,_,im⟩ := List.mem_flatMap.mp mem
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp im
    exact ⟨rfl,port_fresh k j,rfl⟩
  · intro ⟨s,f,l⟩
    obtain ⟨k,hk⟩ := port_cover o i.dst f
    have eq : entrance o E k (copyOf o i.dst)=i := Edge.ext s.symm hk l.symm
    rw [←eq]
    exact List.mem_flatMap.mpr ⟨k,List.mem_finRange _,List.mem_map.mpr ⟨_,List.mem_finRange _,rfl⟩⟩

private theorem nodup_map {α β : Type} {L : List α} {f : α→β}
    (nd : L.Nodup) (inj : Function.Injective f) : (L.map f).Nodup := by
  change List.Pairwise (·≠·) (L.map f)
  rw [List.pairwise_map]
  exact nd.imp (fun ne eq => ne (inj eq))

theorem entrances_nodup : (entrances (m:=m) o E).Nodup := by
  have nd {k : Nat} : (List.finRange k).Nodup := by
    refine List.pairwise_iff_getElem.mpr ?_
    intro a b _ _ h e
    have := congrArg Fin.val e
    simp only [List.getElem_finRange, Fin.val_cast] at this
    omega
  have each (k : Fin m) : (block o E k).Nodup :=
    nodup_map nd (fun _ _ he=> (port_inj (congrArg Edge.dst he)).2)
  have split (L : List (Fin m)) (hn : L.Nodup) : (L.flatMap (block o E)).Nodup := by
    induction L with
    | nil => simp
    | cons k l ih =>
      rw [List.nodup_cons] at hn
      rw [List.flatMap_cons,List.nodup_append]
      refine ⟨each k,ih hn.2,?_⟩
      intro i hi z hz eq
      subst z
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
      obtain ⟨l',hl,hm⟩ := List.mem_flatMap.mp hz
      obtain ⟨j',_,eq⟩ := List.mem_map.mp hm
      have p := (port_inj (congrArg Edge.dst eq)).1
      exact hn.1 (p ▸ hl)
  exact split _ nd

theorem incoming_exact (i : Edge (rank d m)) :
    multiplicity (entrances o E) i=(if i.src=srcHub o ∧ d≤i.dst.val ∧ i.extra=E then 1 else 0) := by
  split
  · next h =>
    have g := multiplicity_pos ((entrance_mem_iff o E i).mpr h)
    have z := DistributedReserve.multiplicity_le_one (entrances_nodup o E) i
    omega
  · next h =>
    exact multiplicity_zero (fun q=>h ((entrance_mem_iff o E i).mp q))

theorem payer_ne (ha : a≠o) (i : Edge (rank d m)) : payer o a i≠o := by
  unfold payer
  split <;> assumption

theorem payer_weight (D : Fin d→Nat) (ha : D a=D o) (i : Edge (rank d m)) :
    D (payer o a i)=D (copyOf o i.dst) := by
  unfold payer
  split
  · next he => rw [he,ha]
  · rfl

theorem payment_block (k : Fin m) :
    DistributedReserve.payList (o:=o) (payer o a) (block o E k)=
      (List.finRange d).map (onePayment o a E) := by
  unfold DistributedReserve.payList block
  rw [List.map_map]
  apply List.map_congr_left
  intro j _
  simp [entrance,payer,onePayment,ownPayment,port_copy]

theorem one_block_bound (j : Edge d) :
    multiplicity ((List.finRange d).map (onePayment o a E)) j≤2 := by
  have own_nd : ((List.finRange d).map (ownPayment o E)).Nodup := by
    apply nodup_map _ (fun _ _ eq=> congrArg Edge.dst eq)
    refine List.pairwise_iff_getElem.mpr ?_
    intro a b _ _ h e
    have := congrArg Fin.val e
    simp only [List.getElem_finRange,Fin.val_cast] at this
    omega
  have bound (L : List (Fin d)) :
      multiplicity (L.map (onePayment o a E)) j≤
      multiplicity (L.map (ownPayment o E)) j + multiplicity (L.map (ownPayment o E)) (ownPayment o E o) := by
    induction L with
    | nil => simp [multiplicity]
    | cons i l ih =>
      simp only [List.map_cons,multiplicity]
      by_cases q : i=o
      · subst i
        rw [show onePayment o a E o=ownPayment o E a by simp [onePayment],if_pos rfl]
        split <;> split <;> omega
      · rw [show onePayment o a E i=ownPayment o E i by simp [onePayment,q]]
        have ne : ownPayment o E i≠ownPayment o E o := fun e=>q (congrArg Edge.dst e)
        rw [if_neg ne]
        split <;> omega
  have b := bound (List.finRange d)
  have x := DistributedReserve.multiplicity_le_one own_nd j
  have y := DistributedReserve.multiplicity_le_one own_nd (ownPayment o E o)
  omega

theorem payment_bound (j : Edge d) :
    multiplicity (DistributedReserve.payList (o:=o) (payer o a) (entrances (m:=m) o E)) j≤(2*m:Int) := by
  have aux (L : List (Fin m)) :
      multiplicity (DistributedReserve.payList (o:=o) (payer o a) (L.flatMap (block o E))) j≤2*(L.length:Int) := by
    induction L with
    | nil => simp [DistributedReserve.payList,multiplicity]
    | cons k l ih =>
      rw [List.flatMap_cons,DistributedReserve.payList,List.map_append,mult_append]
      change multiplicity (DistributedReserve.payList (o:=o) (payer o a) (block o E k)) j +
        multiplicity (DistributedReserve.payList (o:=o) (payer o a) (l.flatMap (block o E))) j ≤ _
      rw [payment_block]
      have x := one_block_bound o a E j
      simp only [List.length_cons,Int.natCast_succ]
      omega
  unfold entrances
  simpa only [List.length_finRange] using aux (List.finRange m)

theorem exit_good (D : Fin d→Nat) : Good (exitTable (m:=m) o E D) := by
  intro j; unfold exitTable; split <;> omega

theorem exit_finite (D : Fin d→Nat) (h : Nat) (hd : ∀j,D j≤h) :
    FiniteTable (exitTable (m:=m) o E D) := by
  refine ⟨E+h,fun j late=>?_⟩
  unfold exitTable
  rw [if_neg (fun eq=>by have := hd (copyOf o j.src); omega)]

theorem exit_support (D : Fin d→Nat) (j : Edge (rank d m))
    (ne : ¬(d≤j.src.val∧j.dst=srcHub o)) : exitTable o E D j=0 := by
  unfold exitTable; rw [if_neg (fun q=>ne ⟨q.1,q.2.1⟩)]

#print axioms incoming_exact
#print axioms payment_bound
end SFTDimension.PrepaidPorts.Board
