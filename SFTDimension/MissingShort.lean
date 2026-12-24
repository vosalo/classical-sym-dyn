import SFTDimension.MissingCounts

/-!
# Recovering short orbits at a gap

The generic edge bijection in Bipartite enumerates tiles. At a proper
divisor of a gap we can instead search vertices for a positive first step
and a positive remaining path count. Each selected path is forced, so the
first edge has copy number zero. This also applies to every suffix.
-/
namespace SFTDimension.MissingPeriod

open Bipartite PeriodBound OrbitCount
variable {d n j : Nat} {A : Mat d d} {u v : Fin d}

private def Sole (e : Arrow A) : Prop :=
  ∀ f : Arrow A, f.src = e.src → f.dst = e.dst → f = e

private theorem forced {e : Arrow (A.pow (n+1))} (h : Sole e)
    (t : Tile A (A.pow n)) (hs : t.left.src = e.src) (ht : t.right.dst = e.dst) :
    t = unpack (factor A n) e := by
  rw [← h (pack (factor A n) t) hs ht,unpack_pack]

private theorem suffix {e : Arrow (A.pow (n+1))} (h : Sole e) :
    Sole (unpack (factor A n) e).right := by
  intro f hs ht
  let t := unpack (factor A n) e
  have eq := forced h ⟨t.left,f,t.ok.trans hs.symm⟩ (fields (factor A n) e).1
    (ht.trans (fields (factor A n) e).2)
  exact congrArg Tile.right eq

/-- All indices used for searching are vertices. -/
def entry (A : Mat d d) (n : Nat) (i k : Fin d) : Nat :=
  (accumulate (materialize A) n).1[i.val][k.val]

theorem entry_eq (A : Mat d d) (n : Nat) (i k : Fin d) :
    entry A n i k = mult (A.pow n) i k := by
  rw [entry,accumulate_spec]
  simp only [materialize,Vector.getElem_ofFn]

def chooseNext (A : Mat d d) (n : Nat) (u v : Fin d) : Option (Fin d) :=
  let B := (accumulate (materialize A) n).1
  (List.finRange d).find? fun k => decide (0 < mult A u k ∧ 0 < B[k.val][v.val])

private theorem choice (e : Arrow (A.pow (n+1))) :
    ∃ k, chooseNext A n e.src e.dst = some k ∧
      0 < mult A e.src k ∧ 0 < mult (A.pow n) k e.dst := by
  rw [chooseNext,accumulate_spec]
  simp only [materialize,Vector.getElem_ofFn]
  let ok := fun k => decide (0 < mult A e.src k ∧ 0 < mult (A.pow n) k e.dst)
  cases eq : (List.finRange d).find? ok with
  | none =>
    let t := unpack (factor A n) e
    have starts : t.left.src = e.src := (fields _ _).1
    have ends : t.right.dst = e.dst := (fields _ _).2
    exfalso
    apply List.find?_eq_none.mp eq t.left.dst (List.mem_finRange _)
    apply decide_eq_true
    constructor
    · rw [← starts]
      exact Nat.zero_lt_of_lt t.left.copy.isLt
    · rw [t.ok,← ends]
      exact Nat.zero_lt_of_lt t.right.copy.isLt
  | some k =>
    have selected := List.find?_some eq
    exact ⟨k,rfl,of_decide_eq_true selected⟩

/-- Search each remaining length, taking copy zero at each selected step. -/
def recover (A : Mat d d) : Nat → Fin d → Fin d → List (Arrow A)
  | 0, _, _ => []
  | n+1, u, v =>
    match chooseNext A n u v with
    | none => []
    | some k =>
      if h : 0 < mult A u k then ⟨u,k,⟨0,h⟩⟩ :: recover A n k v else []

private theorem recover_spec (e : Arrow (A.pow n)) (h : Sole e) (a : Arrow A) :
    recover A n e.src e.dst = (List.range n).map (expand A n e a) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨k,pick,left,right⟩ := choice e
    let t : Tile A (A.pow n) := ⟨⟨e.src,k,⟨0,left⟩⟩,⟨k,e.dst,⟨0,right⟩⟩,rfl⟩
    have eq := forced h t rfl rfl
    have rem := suffix h
    rw [← eq] at rem
    rw [recover,pick,List.range_succ_eq_map,List.map_cons,List.map_map]
    simp only [dif_pos left,Function.comp_def,expand,← eq]
    exact congrArg (List.cons t.left) (ih _ rem)

theorem recover_word (hn : 0 < n) (small : mult (A.pow n) v v ≤ 1)
    (c : Fin (mult (A.pow n) v v)) :
    recover A n v v = (List.range n).map (fun i : Nat => (point A hn v c).word i) := by
  let e : Arrow (A.pow n) := ⟨v,v,c⟩
  have sole : Sole e := by
    rintro ⟨s,t,b⟩ hs ht
    change s = v at hs
    change t = v at ht
    subst s t
    rw [show b = c by omega]
  obtain ⟨a,agree⟩ := point_expansion hn c
  exact (recover_spec e sole a).trans (List.map_congr_left fun i hi =>
    (agree i (List.mem_range.mp hi)).symm)

private theorem read_word (hn : 0 < n) {x : Point A} (hx : x.shift n = x)
    (f : Nat → Arrow A) (hf : ∀ i, i < n → f i = x.word i) :
    OrbitCount.read n f = some x := by
  have closed : Closed n f := by
    refine ⟨hn,fun i => ?_⟩
    rw [hf _ i.isLt,hf _ (Nat.mod_lt _ hn),x.next]
    by_cases last : i.val+1 = n
    · have eq := congrArg (fun y : Point A => y.word 0) hx
      simp only [Point.shift, Int.add_zero] at eq
      rw [last,Nat.mod_self,Int.natCast_zero,show (i.val:Int)+1=n by omega,eq]
    · rw [Nat.mod_eq_of_lt (by omega : i.val+1 < n), Int.natCast_succ]
  rw [OrbitCount.read,dif_pos closed]
  apply congrArg some
  apply window_eq hn (Walk.shift_repeat _ _) hx
  intro i
  rw [Walk.symbol _ _ _ i.isLt]
  change f (i.val%n) = _
  rw [Nat.mod_eq_of_lt i.isLt,hf _ i.isLt]

/-- At most one returned point per vertex. -/
def shortAt (A : Mat d d) (n : Nat) (v : Fin d) : List (Point A) :=
  if entry A n v v = 0 then []
  else
    match recover A n v v with
    | [] => []
    | a :: xs => (OrbitCount.read n (fun i => (a :: xs)[i]?.getD a)).toList

private theorem empty {α : Type} {m : Nat} (hm : m = 0) (f : Fin m → α) :
    (List.finRange m).map f = [] := by
  subst m
  rfl

private theorem single {α : Type} {m : Nat} (hm : m ≤ 1) (c : Fin m) (f : Fin m → α) :
    (List.finRange m).map f = [f c] := by
  have eq : m = 1 := Nat.le_antisymm hm (Nat.zero_lt_of_lt c.isLt)
  subst m
  have z : c = 0 := by apply Fin.ext; change c.val = 0; omega
  rw [z]
  rfl

theorem shortAt_eq (hn : 0 < n) (small : mult (A.pow n) v v ≤ 1) :
    shortAt A n v = (List.finRange (mult (A.pow n) v v)).map (point A hn v) := by
  rw [shortAt,entry_eq]
  by_cases zero : mult (A.pow n) v v = 0
  · rw [if_pos zero,empty zero]
  let c : Fin (mult (A.pow n) v v) := ⟨0,Nat.pos_of_ne_zero zero⟩
  let x := point A hn v c
  rw [if_neg zero,single small c]
  have edges := recover_word hn small c
  cases eq : recover A n v v with
  | nil =>
    have lengths := congrArg List.length (eq.symm.trans edges)
    simp only [List.length_map,List.length_range,List.length_nil] at lengths
    omega
  | cons a xs =>
    have read := read_word hn (x:=x) (Walk.shift_repeat _ _)
      (fun i => (a::xs)[i]?.getD a) (by
        intro i hi
        dsimp only
        rw [← eq,edges,List.getElem?_map,List.getElem?_range hi]
        rfl)
    simp only [read]
    rfl

/-- Under the gap promise this list agrees with the full unranking,
while the computation never enumerates parallel copies. -/
def shortFixed (A : Mat d d) (n : Nat) :=
  (List.finRange d).flatMap (shortAt A n)

theorem shortFixed_eq (miss : ¬ ∃ x : Point A, Least x j) (dv : n ∣ j) (lt : n < j)
    (hn : 0 < n) : shortFixed A n = fixedPoints A hn := by
  have eq : shortAt A n = fun v =>
      (List.finRange (mult (A.pow n) v v)).map (point A hn v) :=
    funext fun v => shortAt_eq hn (diagonal_le_one miss dv lt v)
  rw [shortFixed,eq]
  rfl

/-- Test the finite window of a point already known to be fixed by j/2. -/
def isDyadic (j : Nat) (x : Point A) :=
  (List.range (j+1)).any fun k =>
    dyadic j k && decide (Window (j/2) (x.shift k) x) && leastTest k x

/-- All short dyadic points, including every phase. -/
def shortPoints (A : Mat d d) (j : Nat) :=
  (shortFixed A (j/2)).filter (isDyadic j)

private theorem half_eq (miss : ¬ ∃ x : Point A, Least x j) (hj : 0 < j) (even : 2 ∣ j) :
    shortFixed A (j/2) = fixedPoints A (n:=j/2) (by omega) :=
  shortFixed_eq miss (Nat.div_dvd_of_dvd even) (Nat.div_lt_self hj (by decide)) _

theorem mem_shortPoints (miss : ¬ ∃ x : Point A, Least x j) (hj : 0 < j) (even : 2 ∣ j)
    (x : Point A) :
    x ∈ shortPoints A j ↔ ∃ a : Nat, 0 < a ∧ 2^a ∣ j ∧ Least x (j/2^a) := by
  rw [shortPoints,half_eq miss hj even,List.mem_filter,mem_fixedPoints]
  simp only [isDyadic,List.any_eq_true,List.mem_range,Bool.and_eq_true,decide_eq_true_iff]
  constructor
  · rintro ⟨fixed,k,_,⟨dy,w⟩,test⟩
    obtain ⟨a,ha,dv,eq⟩ := (dyadic_iff hj).mp dy
    have pos := Nat.div_pos (Nat.le_of_dvd hj dv) (Nat.pow_pos (by decide : 0 < 2))
    have ret := window_eq (by omega) (shift_period fixed k) fixed w
    subst k
    exact ⟨a,ha,dv,(least_iff pos ret).mp test⟩
  · rintro ⟨a,ha,dv,least⟩
    have dy := (dyadic_iff hj).mpr ⟨a,ha,dv,rfl⟩
    exact ⟨(ExchangeList.least_dvd least).mpr (dyadic_dvd hj even dy),
      j/2^a,Nat.lt_succ_of_le (Nat.div_le_self _ _),⟨dy,by rw [least.2.1]; exact fun _ => rfl⟩,
      (least_iff least.1 least.2.1).mpr least⟩

theorem shortPoints_nodup (miss : ¬ ∃ x : Point A, Least x j) (hj : 0 < j) (even : 2 ∣ j) :
    (shortPoints A j).Nodup := by
  rw [shortPoints,half_eq miss hj even]
  exact List.Pairwise.filter _ (fixedPoints_nodup A _)

theorem shortPoints_size (miss : ¬ ∃ x : Point A, Least x j) (hj : 0 < j) (even : 2 ∣ j) :
    (shortPoints A j).length ≤ d := by
  rw [shortPoints,half_eq miss hj even]
  apply Nat.le_trans (List.length_filter_le _ _)
  rw [fixedPoints_size]
  exact trace_le miss (Nat.div_dvd_of_dvd even) (Nat.div_lt_self hj (by decide))

end SFTDimension.MissingPeriod
