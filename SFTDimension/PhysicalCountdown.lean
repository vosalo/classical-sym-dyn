import SFTDimension.PrivateUnit
import SFTDimension.SignedCountdown
import SFTDimension.SignedLocal

/-! Arbitrary nonnegative duration tables have a common reflected countdown
clock. Keeping precisely the numbered departure and deterministic ticks gives
a time-one chart from their actual private subdivision. The inverse uses
only past letters. -/
namespace SFTDimension.PhysicalCountdown
open Rectangle UnitPhase Bipartite Signed.Countdown
noncomputable section

variable {d H : Nat} (pos : 0 < H)
variable (r : Fin d → Fin d → Fin H → Nat)

abbrev Name := Σ i : Fin d, Σ j : Fin d, Σ h : Fin H, Fin (r i j h)

def edge (a : Name r) : Edge d := ⟨a.2.1,a.1,a.2.2.1.val⟩

def entries (u v : Index d H) : Nat :=
  if level pos u=0 then r (chain pos v) (chain pos u) (TwoTailBoundary.second pos v)
  else if chain pos u=chain pos v ∧ level pos v+1=level pos u then 1 else 0

def graph := Signed.matrix (entries pos r)

@[simp] theorem mult_graph (u v : Index d H) :
    mult (graph pos r) u v = entries pos r u v := Signed.mult_matrix _ _ _

def table : Table d := fun i j h => if hh : h < H then (r i j ⟨h,hh⟩ : Int) else 0

theorem signed_clock : Signed.integral (graph pos r) = clock pos (table r) := by
  apply Signed.LateShear.zmat_ext
  intro u v
  rw [clock_entry]
  change (graph pos r (unitVec u)) v = _
  rw [graph,Signed.matrix,Mat.fromRows_unit]
  unfold entries table
  rw [dif_pos (level_lt pos v)]
  by_cases z : level pos u=0
  · simp [z]
  · rw [if_neg z,if_neg z]
    split <;> rfl

def depart (a : Name r) : Arrow (graph pos r) :=
  ⟨base pos a.2.1,coord a.1 a.2.2.1,⟨a.2.2.2.val,by simp [entries]⟩⟩

def tick (u : Index d H) (h : 0 < level pos u) : Arrow (graph pos r) :=
  ⟨u,coord (chain pos u) ⟨level pos u-1,by have := level_lt pos u; omega⟩,
    ⟨0,by rw [mult_graph,entries,if_neg (Nat.ne_of_gt h)]; simp [show level pos u-1+1=level pos u by omega]⟩⟩

theorem arrow_ext {a c : Arrow (graph pos r)} (src : a.src=c.src)
    (dst : a.dst=c.dst) (copy : a.copy.val=c.copy.val) : a=c := by
  rcases a with ⟨i,j,k⟩
  rcases c with ⟨l,m,n⟩
  change i=l at src; change j=m at dst
  subst l; subst m
  have e : k=n := Fin.ext copy
  subst n; rfl

theorem tick_exact (e : Arrow (graph pos r)) (h : 0<level pos e.src) :
    tick pos r e.src h=e := by
  have bound := e.copy.isLt
  simp [entries,Nat.ne_of_gt h] at bound
  have a : chain pos e.src=chain pos e.dst ∧ level pos e.dst+1=level pos e.src := by
    split at bound <;> rename_i hh
    · exact hh
    · omega
  have z : e.copy.val=0 := by simp [a] at bound; omega
  apply arrow_ext pos r
  · rfl
  · apply equal_of_coords pos
    · simpa [tick] using a.1
    · change level pos (coord _ _) = _; simp; omega
  · exact z.symm

def readName (e : Arrow (graph pos r)) (h : level pos e.src=0) : Name r :=
  ⟨chain pos e.dst,chain pos e.src,TwoTailBoundary.second pos e.dst,
    ⟨e.copy.val,by simpa [entries,h] using e.copy.isLt⟩⟩

theorem depart_read (e : Arrow (graph pos r)) (h : level pos e.src=0) :
    depart pos r (readName pos r e h)=e := by
  apply arrow_ext pos r
  · apply equal_of_coords pos <;> simp [depart,readName,h]
  · exact TwoTailBoundary.pair_split pos _
  · rfl

theorem depart_inj : Function.Injective (depart pos r) := by
  intro a c h
  rcases a with ⟨i,j,k,n⟩
  rcases c with ⟨u,v,w,m⟩
  have ei : i=u := by simpa [depart] using congrArg (fun x : Arrow (graph pos r) => chain pos x.dst) h
  have ej : j=v := by simpa [depart] using congrArg (fun x : Arrow (graph pos r) => chain pos x.src) h
  have ek : k=w := by apply Fin.ext; simpa [depart] using congrArg (fun x : Arrow (graph pos r) => level pos x.dst) h
  subst u; subst v; subst w
  have eqk : n.val=m.val := congrArg (fun e=>e.copy.val) h
  rw [Fin.ext eqk]

@[simp] theorem depart_level (a : Name r) : level pos (depart pos r a).src = 0 := by simp [depart]
@[simp] theorem depart_chain (a : Name r) : chain pos (depart pos r a).src = a.2.1 := by simp [depart]

/-- The state before and after the unit at the current offset. -/
def phaseSrc (p : Phase (edge r)) : Index d H :=
  if h : p.offset=0 then base pos p.letter.2.1 else
    coord p.letter.1 ⟨p.letter.2.2.1.val+1-p.offset,by have := p.letter.2.2.1.isLt; omega⟩

def phaseDst (p : Phase (edge r)) : Index d H :=
  coord p.letter.1 ⟨p.letter.2.2.1.val-p.offset,by have := p.letter.2.2.1.isLt; omega⟩

def phaseArrow (p : Phase (edge r)) : Arrow (graph pos r) :=
  if h : p.offset=0 then depart pos r p.letter else
    tick pos r (phaseSrc pos r p) (by
      have hb := p.bound; change p.offset≤p.letter.2.2.1.val at hb
      simp [phaseSrc,h]; omega)

theorem phase_src (p : Phase (edge r)) : (phaseArrow pos r p).src=phaseSrc pos r p := by
  unfold phaseArrow phaseSrc; split <;> rfl

theorem phase_dst (p : Phase (edge r)) : (phaseArrow pos r p).dst=phaseDst r p := by
  unfold phaseArrow
  have h := p.bound
  change p.offset≤p.letter.2.2.1.val at h
  split
  next z => simp [depart,phaseDst,z]
  next z =>
    unfold tick
    apply equal_of_coords pos <;> simp [phaseSrc,phaseDst,z]
    omega

def toPoint (x : Seq (edge r)) : Point (graph pos r) where
  word i := phaseArrow pos r (x.word i)
  next i := by
    rw [phase_dst,phase_src]
    rcases x.next i with ⟨h,k⟩ | ⟨h,k,hj⟩
    · have hp := (x.word (i+1)).bound
      change (x.word (i+1)).offset≤(x.word (i+1)).letter.2.2.1.val at hp
      have z : (x.word (i+1)).offset≠0 := by omega
      apply equal_of_coords pos
      · simp [phaseDst,phaseSrc,←h,k]
      · simp [phaseDst,phaseSrc,k]; rw [←h]
    · change (x.word i).offset=(x.word i).letter.2.2.1.val at h
      change (x.word i).letter.1=(x.word (i+1)).letter.2.1 at hj
      apply equal_of_coords pos <;> simp [phaseDst,phaseSrc,h,k,hj]

def starts (x : Point (graph pos r)) : Starts (Name r) :=
  fun i a => x.word i=depart pos r a

theorem next_tick (x : Point (graph pos r)) (i : Int) (h : 0<level pos (x.word i).src) :
    level pos (x.word (i+1)).src=level pos (x.word i).src-1 ∧
    chain pos (x.word (i+1)).src=chain pos (x.word i).src := by
  rw [←x.next]
  have z := tick_exact pos r (x.word i) h
  rw [←z]
  simp [tick]

theorem src_after (x : Point (graph pos r)) {i : Int} {a : Name r}
    (h : starts pos r x i a) (k : Nat) (hk : k≤a.2.2.1.val) :
    level pos (x.word (i+1+k)).src=a.2.2.1.val-k ∧
    chain pos (x.word (i+1+k)).src=a.1 := by
  induction k with
  | zero =>
    simp only [Int.natCast_zero,Int.add_zero,Nat.sub_zero]
    rw [←x.next,show x.word i=depart pos r a from h]
    simp [depart]
  | succ k ih =>
    have he := ih (by omega)
    have v := next_tick pos r x (i+1+k) (by rw [he.1]; omega)
    rw [show i+1+((k+1:Nat):Int)=i+1+(k:Int)+1 by omega,v.1,v.2,he.1,he.2]
    exact ⟨by omega,rfl⟩

theorem next_start (x : Point (graph pos r)) {i : Int} {a : Name r}
    (h : starts pos r x i a) : ∃ c, starts pos r x (i+(edge r a).len) c := by
  have q := (src_after pos r x h a.2.2.1.val (Nat.le_refl _)).1
  rw [Nat.sub_self] at q
  have e : i+1+(a.2.2.1.val:Int)=i+(edge r a).len := by
    unfold edge Edge.len; simp; omega
  rw [e] at q
  exact ⟨readName pos r _ q,(depart_read pos r _ q).symm⟩

theorem none_inside (x : Point (graph pos r)) {i j : Int} {a c : Name r}
    (h : starts pos r x i a) (lt : i<j) (hi : j<i+(edge r a).len) :
    ¬ starts pos r x j c := by
  intro q
  let k := (j-i-1).toNat
  have bound : k≤a.2.2.1.val := by unfold k; change j<i+((a.2.2.1.val:Int)+1) at hi; omega
  have v := (src_after pos r x h k bound).1
  rw [show i+1+(k:Int)=j by unfold k; omega, show x.word j=depart pos r c from q,depart_level] at v
  change j<i+((a.2.2.1.val:Int)+1) at hi
  unfold k at v; omega

theorem reaches_base (x : Point (graph pos r)) (i : Int) (k : Nat)
    (h : level pos (x.word i).src=k) : level pos (x.word (i+k)).src=0 := by
  induction k generalizing i with
  | zero => simpa using h
  | succ k ih =>
    have v := (next_tick pos r x i (by omega)).1
    rw [h] at v
    simpa [show i+1+(k:Int)=i+((k+1:Nat):Int) by omega] using
      ih (i+1) (by omega)

theorem cover_after (x : Point (graph pos r)) {i : Int} {a : Name r}
    (h : starts pos r x i a) (k : Nat) :
    ∃ j c, starts pos r x j c ∧ j≤i+k ∧ i+k<j+(edge r c).len := by
  induction k with
  | zero => exact ⟨i,a,h,by omega,by have := (edge r a).pos; omega⟩
  | succ k ih =>
    obtain ⟨j,c,hj,lo,hi⟩ := ih
    by_cases v : i+((k+1:Nat):Int)< j+(edge r c).len
    · exact ⟨j,c,hj,by omega,v⟩
    · obtain ⟨t,ht⟩ := next_start pos r x hj
      exact ⟨_,t,ht,by omega,by have := (edge r t).pos; omega⟩

theorem tiled (x : Point (graph pos r)) : Tiled (edge r) (starts pos r x) where
  cover t := by
    let i := t-(H:Int)
    let k := level pos (x.word i).src
    have e : level pos (x.word (i+k)).src=0 := reaches_base pos r x i k rfl
    have lo : i+(k:Int)≤t := by dsimp only [i,k]; have := level_lt pos (x.word (t-(H:Int))).src; omega
    let a := readName pos r _ e
    have h : starts pos r x (i+k) a := (depart_read pos r _ e).symm
    obtain ⟨j,c,hc,l,u⟩ := cover_after pos r x h (t-(i+k)).toNat
    exact ⟨j,c,hc,by omega,by omega⟩
  sep := by
    intro i a j c h q
    by_cases eq : i=j
    · subst j
      exact .inl ⟨rfl,depart_inj pos r (h.symm.trans q)⟩
    by_cases lo : i<j
    · by_cases hi : j<i+(edge r a).len
      · exact False.elim (none_inside pos r x h lo hi q)
      · exact .inr (.inl (by omega))
    · by_cases hi : i<j+(edge r c).len
      · exact False.elim (none_inside pos r x q (by omega) hi h)
      · exact .inr (.inr (by omega))
  join := by
    intro i a j c h q hj
    have v := (src_after pos r x h a.2.2.1.val (Nat.le_refl _)).2
    rw [show i+1+(a.2.2.1.val:Int)=j by change i+(a.2.2.1.val+1:Int)=j at hj; omega,
      show x.word j=depart pos r c from q,depart_chain] at v
    exact v.symm

def toSeq (x : Point (graph pos r)) : Seq (edge r) := fromStarts (tiled pos r x)

theorem starts_toSeq (x : Point (graph pos r)) :
    UnitPhase.starts (toSeq pos r x)=starts pos r x := starts_from _

theorem starts_toPoint (x : Seq (edge r)) :
    starts pos r (toPoint pos r x)=UnitPhase.starts x := by
  funext i a
  apply propext
  change phaseArrow pos r (x.word i)=depart pos r a ↔ x.word i=first (edge r) a
  constructor
  · intro h
    have src := congrArg (fun e : Arrow (graph pos r)=>level pos e.src) h
    change level pos (phaseArrow pos r (x.word i)).src=level pos (depart pos r a).src at src
    rw [phase_src,depart_level] at src
    have hb := (x.word i).bound
    change (x.word i).offset≤(x.word i).letter.2.2.1.val at hb
    have z : (x.word i).offset=0 := by unfold phaseSrc at src; split at src <;> simp_all <;> omega
    have nm : (x.word i).letter=a := depart_inj pos r (by simpa [phaseArrow,z] using h)
    exact Phase.ext nm z
  · rintro e
    simp [e,first,phaseArrow]

theorem seq_point (x : Seq (edge r)) : toSeq pos r (toPoint pos r x)=x := by
  have h := starts_toPoint pos r x
  have z := starts_toSeq pos r (toPoint pos r x)
  rw [h] at z
  calc
    toSeq pos r (toPoint pos r x) = fromStarts (starts_tiled (toSeq pos r (toPoint pos r x))) := (from_starts _).symm
    _ = fromStarts (starts_tiled x) := by
      generalize starts_tiled (toSeq pos r (toPoint pos r x))=h1
      generalize starts_tiled x=h2
      revert h1 h2
      rw [z]
      intro h1 h2; rfl
    _ = x := from_starts _

theorem point_seq (x : Point (graph pos r)) : toPoint pos r (toSeq pos r x)=x := by
  apply Point.ext; funext i
  let p := (toSeq pos r x).word i
  have hc : starts pos r x (i-p.offset) p.letter := at_covers (tiled pos r x) i
  change phaseArrow pos r p=x.word i
  by_cases z : p.offset=0
  · have eq : i-(p.offset:Int)=i := by omega
    rw [eq] at hc
    exact (by simpa [phaseArrow,z,starts] using hc.symm)
  · have hb := p.bound
    change p.offset≤p.letter.2.2.1.val at hb
    have e := src_after pos r x hc (p.offset-1) (by omega)
    rw [show i-(p.offset:Int)+1+((p.offset-1:Nat):Int)=i by omega] at e
    have positive : 0<level pos (x.word i).src := by omega
    have eq : phaseSrc pos r p=(x.word i).src := by
      apply equal_of_coords pos
      · simp [phaseSrc,z,e.2]
      · simp [phaseSrc,z,e.1]; omega
    unfold phaseArrow; rw [dif_neg z]
    have hp : 0 < level pos (phaseSrc pos r p) := eq ▸ positive
    have same : tick pos r (phaseSrc pos r p) hp = tick pos r (x.word i).src positive := by congr
    exact same.trans (tick_exact pos r _ positive)

theorem phases_local (x y : Point (graph pos r)) (i j : Int)
    (agree : ∀ k : Int,-(H:Int)≤k→k≤0→x.word (i+k)=y.word (j+k)) :
    (toSeq pos r x).word i=(toSeq pos r y).word j := by
  apply phase_local (tiled pos r x) (tiled pos r y) H (fun a=>Nat.le_of_lt a.2.2.1.isLt)
  intro k lo hi a
  unfold starts
  rw [agree k lo hi]

#print axioms point_seq
#print axioms seq_point
end
end SFTDimension.PhysicalCountdown
