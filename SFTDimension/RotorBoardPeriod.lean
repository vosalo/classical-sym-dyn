import SFTDimension.PhysicalCountdown
import SFTDimension.SignedTimeCost

/-! A diagonal duration table with one copy per nonzero duration has
exactly one orbit for each active chain. Unused levels are transient,
not hidden periodic orbits. -/
namespace SFTDimension.RotorBoard
open Rectangle UnitPhase Bipartite Signed Signed.Countdown PhysicalCountdown OrbitCount PeriodBound
noncomputable section
variable {d H : Nat} (pos : 0<H) (D : Fin d→Nat)

def r (i j : Fin d) (h : Fin H) : Nat := if i=j ∧ h.val+1=D i then 1 else 0
abbrev G := graph pos (r (H:=H) D)
abbrev Nm := Name (r (H:=H) D)
abbrev Ed := edge (r (H:=H) D)

theorem name_info (a : Nm (H:=H) D) :
    a.1=a.2.1 ∧ a.2.2.1.val+1=D a.1 ∧ a.2.2.2.val=0 := by
  have p := a.2.2.2.isLt
  simp only [r] at p
  split at p <;> rename_i h
  · exact ⟨h.1,h.2,by omega⟩
  · omega

theorem name_unique {a b : Nm (H:=H) D} (h : a.1=b.1) : a=b := by
  obtain ⟨i,j,k,n⟩:=a
  obtain ⟨i',j',k',n'⟩:=b
  change i=i' at h
  subst i'
  obtain ⟨e,f,g⟩:=name_info D (⟨i,j,k,n⟩ : Nm D)
  obtain ⟨e',f',g'⟩:=name_info D (⟨i,j',k',n'⟩ : Nm D)
  change i=j at e; change i=j' at e'
  subst j; subst j'
  have ke : k=k' := Fin.ext (by dsimp only at f f'; omega)
  subst k'
  have ne : n=n' := Fin.ext (by dsimp only at g g'; omega)
  subst n'; rfl

theorem edge_extra (a : Nm (H:=H) D) : (Ed D a).extra+1=D a.1 := (name_info D a).2.1

def nm (i : Fin d) (hi : 0<D i) (hle : D i≤H) : Nm (H:=H) D :=
  ⟨i,i,⟨D i-1,by omega⟩,⟨0,by unfold r; rw [if_pos ⟨rfl,by change D i-1+1=D i; omega⟩]; decide⟩⟩

theorem adj_letter {p q : Phase (Ed (H:=H) D)} (h : Adj p q) : p.letter=q.letter := by
  rcases h with ⟨h,_⟩|⟨_,_,h⟩
  · exact h
  · apply name_unique D
    change p.letter.1=q.letter.2.1 at h
    exact h.trans (name_info D q.letter).1.symm

theorem next_unique {p q s : Phase (Ed (H:=H) D)} (h : Adj p q) (g : Adj p s) : q=s := by
  have eq := (adj_letter D h).symm.trans (adj_letter D g)
  apply Phase.ext eq
  have b := p.bound
  have bq := q.bound
  have bs := s.bound
  have pq := adj_letter D h
  have ps := adj_letter D g
  rw [←pq] at bq; rw [←ps] at bs
  rcases h with ⟨_,h⟩|⟨h,h',_⟩ <;> rcases g with ⟨_,g⟩|⟨g,g',_⟩ <;> omega

theorem prev_unique {p q s : Phase (Ed (H:=H) D)} (h : Adj p s) (g : Adj q s) : p=q := by
  have eq := (adj_letter D h).trans (adj_letter D g).symm
  apply Phase.ext eq
  have eq' := congrArg (fun a => (Ed D a).extra) eq
  change (Ed D p.letter).extra = (Ed D q.letter).extra at eq'
  rcases h with ⟨_,h⟩|⟨h,h',_⟩ <;> rcases g with ⟨_,g⟩|⟨g,g',_⟩ <;> omega

theorem seq_eq_zero (x y : Seq (Ed (H:=H) D)) (e : x.word 0=y.word 0) : x=y := by
  apply Seq.ext
  funext t
  have f (k : Nat) : x.word k=y.word k := by
    induction k with
    | zero=>exact e
    | succ k ih=>
      have xh:=x.next k
      have yh:=y.next k
      rw [←ih] at yh
      exact next_unique D xh yh
  have b (k : Nat) : x.word (-(k:Int))=y.word (-(k:Int)) := by
    induction k with
    | zero=>simpa using e
    | succ k ih=>
      have xh:=x.next (-((k+1:Nat):Int))
      have yh:=y.next (-((k+1:Nat):Int))
      rw [show -((k+1:Nat):Int)+1=-(k:Int) by omega] at xh yh
      rw [←ih] at yh
      exact prev_unique D xh yh
  cases t with
  | ofNat k=>exact f k
  | negSucc k=>exact b (k+1)

def seqShift (x : Seq (Ed (H:=H) D)) (t : Int) : Seq (Ed (H:=H) D) where
  word i:=x.word (i+t)
  next i:=by simpa only [Int.add_right_comm i 1 t] using x.next (i+t)

theorem toPoint_shift (x : Seq (Ed (H:=H) D)) (t : Int) :
    toPoint pos (r D) (seqShift D x t)=(toPoint pos (r D) x).shift t := by
  apply Point.ext; funext i; simp [toPoint,seqShift,Point.shift,Int.add_comm]

def pure (a : Nm (H:=H) D) (t : Int) : Seq (Ed (H:=H) D) where
  word i:=⟨a,((i+t)%((Ed D a).extra+1:Int)).toNat,by
    have h := Int.emod_lt_of_pos (i+t) (show 0<((Ed D a).extra+1:Int) by omega)
    omega⟩
  next i:=by
    let m : Int := (Ed D a).extra+1
    have hm : 0<m := by dsimp [m]; omega
    have lo:=Int.emod_nonneg (i+t) (by omega : m≠0)
    have hi:=Int.emod_lt_of_pos (i+t) hm
    have eq: (i+1+t)%m=((i+t)%m+1)%m := by
      rw [show i+1+t=1+(i+t) by omega,←Int.add_emod_emod 1 (i+t),Int.add_comm 1]
    change Adj ⟨a,((i+t)%m).toNat,_⟩ ⟨a,((i+1+t)%m).toNat,_⟩
    by_cases h : (i+t)%m+1=m
    · right
      refine ⟨?_,?_,(name_info D a).1⟩
      · change ((i+t)%m).toNat=(Ed D a).extra
        dsimp [m] at h lo hi ⊢; omega
      · change ((i+1+t)%m).toNat=0
        rw [eq,h,Int.emod_self]; rfl
    · left
      refine ⟨rfl,?_⟩
      change ((i+1+t)%m).toNat=((i+t)%m).toNat+1
      rw [eq,Int.emod_eq_of_lt (by omega) (by omega)]
      omega

def point (a : Nm (H:=H) D) (t : Int) : Point (G pos D) := toPoint pos (r D) (pure D a t)

theorem point_shift (a : Nm (H:=H) D) (t s : Int) :
    (point pos D a t).shift s=point pos D a (t+s) := by
  apply Point.ext; funext i
  simp only [point,Point.shift,toPoint]
  apply congrArg (phaseArrow pos (r D))
  apply Phase.ext
  · rfl
  · change ((s+i+t)%_).toNat=((i+(t+s))%_).toNat
    rw [show s+i+t=i+(t+s) by omega]

theorem point_phase (a : Nm (H:=H) D) (t s : Int) :
    point pos D a t=point pos D a s ↔ t%(D a.1:Int)=s%(D a.1:Int) := by
  have len:=edge_extra D a
  have m : ((Ed D a).extra+1:Int) = (D a.1:Int) := by omega
  constructor
  · intro eq
    have e:=congrArg (toSeq pos (r D)) eq
    change toSeq pos (r D) (toPoint pos (r D) (pure D a t))=toSeq pos (r D) (toPoint pos (r D) (pure D a s)) at e
    rw [seq_point,seq_point] at e
    have v:=congrArg (fun z : Seq (Ed D)=> (z.word 0).offset) e
    change ((0+t)%_).toNat=((0+s)%_).toNat at v
    rw [Int.zero_add,Int.zero_add,m] at v
    have h : 0<D a.1 := by omega
    have ht:=Int.emod_nonneg t (show (D a.1:Int)≠0 by omega)
    have hs:=Int.emod_nonneg s (show (D a.1:Int)≠0 by omega)
    omega
  · intro eq
    apply congrArg (toPoint pos (r D))
    apply Seq.ext; funext i
    apply Phase.ext
    · rfl
    · change ((i+t)%_).toNat=((i+s)%_).toNat
      rw [m,←Int.add_emod_emod i t,eq,Int.add_emod_emod]

theorem point_least (a : Nm (H:=H) D) (t : Int) : Least (point pos D a t) (D a.1) := by
  have info:=name_info D a
  refine ⟨by omega,?_,?_⟩
  · rw [point_shift,point_phase,Int.add_emod_right]
  · intro k hk hkn e
    rw [point_shift,point_phase,Int.emod_eq_emod_iff_emod_sub_eq_zero,
      show t+(k:Int)-t=k by omega,Int.emod_eq_of_lt (by omega) (by omega)] at e
    omega

theorem classify (x : Point (G pos D)) : ∃ a : Nm (H:=H) D, ∃ t : Int, x=point pos D a t := by
  let z:=toSeq pos (r D) x
  let p:=z.word 0
  have h:=p.bound
  change p.offset ≤ (Ed D p.letter).extra at h
  have e : z=pure D p.letter p.offset := by
    apply seq_eq_zero D
    apply Phase.ext
    · rfl
    · change p.offset=((0+(p.offset:Int))%((Ed D p.letter).extra+1:Int)).toNat
      rw [Int.zero_add,Int.emod_eq_of_lt (by omega) (by omega)]
      omega
  refine ⟨p.letter,p.offset,?_⟩
  calc
    x = toPoint pos (r D) z := (point_seq pos (r D) x).symm
    _ = toPoint pos (r D) (pure D p.letter p.offset) := congrArg (toPoint pos (r D)) e
  -- A single choice of the phase at time zero witnesses classification.

theorem point_chain (a : Nm (H:=H) D) (t s : Int) :
    chain pos ((point pos D a t).word s).src=a.1 := by
  change chain pos (phaseArrow pos (r D) ((pure D a t).word s)).src=a.1
  rw [phase_src]
  unfold phaseSrc
  split
  · simp [pure,(name_info D a).1]
  · simp [pure]

theorem least_unique {x : Point (G pos D)} {i j : Nat} (h : Least x i) (g : Least x j) : i=j := by
  by_cases q:i<j
  · exact False.elim (g.2.2 i h.1 q h.2.1)
  · by_cases q':j<i
    · exact False.elim (h.2.2 j g.1 q' g.2.1)
    · omega

theorem least_chain_period (x : Point (G pos D)) {n : Nat} (h : Least x n) :
    D (chain pos (x.word 0).src)=n := by
  obtain ⟨a,t,rfl⟩:=classify pos D x
  rw [point_chain]
  exact least_unique pos D (point_least pos D a t) h

theorem same_chain (inj : ∀ i j, 0<D i → D i=D j → i=j)
    {x y : Point (G pos D)} {n : Nat} (hx : Least x n) (hy : Least y n) :
    Same x y := by
  obtain ⟨a,t,rfl⟩:=classify pos D x
  obtain ⟨b,s,rfl⟩:=classify pos D y
  have e := (least_unique pos D (point_least pos D a t) hx).trans
    (least_unique pos D hy (point_least pos D b s))
  have p := (point_least pos D a t).1
  have eq:=name_unique D (inj a.1 b.1 p e)
  subst b
  exact ⟨s-t,by rw [point_shift,show t+(s-t)=s by omega]⟩

theorem count_le_one (inj : ∀ i j, 0<D i → D i=D j → i=j) (n : Nat) :
    count (G pos D) n≤1 := by
  by_cases ht : count (G pos D) n≤1
  · exact ht
  exfalso
  have h : 1<count (G pos D) n := by omega
  let i:Fin (count (G pos D) n):=⟨0,by omega⟩
  let j:Fin (count (G pos D) n):=⟨1,h⟩
  have e:=disjoint i j (same_chain pos D inj (least i) (least j))
  have z:=congrArg Fin.val e
  change 0=1 at z
  omega

theorem count_eq_one (inj : ∀ i j, 0<D i → D i=D j → i=j)
    (i : Fin d) (hi : 0<D i) (hle : D i≤H) : count (G pos D) (D i)=1 := by
  have p := (positive_iff (A:=G pos D) (n:=D i)).mpr ⟨point pos D (nm D i hi hle) 0,point_least pos D (nm D i hi hle) 0⟩
  have q:=count_le_one pos D inj (D i)
  omega

end
end SFTDimension.RotorBoard
