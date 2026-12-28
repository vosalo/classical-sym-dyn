import SFTDimension.UnitPhase
import SFTDimension.SignedLocal

/-! A complete named renewal shift, at the original unit clock, admits
a shared countdown presentation. No private interior path name is
needed: it suffices to remember the name of the departure and the
remaining countdown. -/
namespace SFTDimension.RenewalCountdown
open Rectangle UnitPhase Bipartite
noncomputable section

variable {b : Nat} (r : Fin (b+1) → Nat)

abbrev Name := Σ j : Fin (b+1), Fin (r j)

def edge (a : Name r) : Edge 1 := ⟨0,0,a.1.val⟩

def entries (i j : Fin (b+1)) : Nat :=
  if i.val=0 then r j else if i.val=j.val+1 then 1 else 0

def graph := Signed.matrix (entries r)

@[simp] theorem mult_graph (i j : Fin (b+1)) :
    mult (graph r) i j=entries r i j := Signed.mult_matrix _ _ _

def depart (a : Name r) : Arrow (graph r) :=
  ⟨0,a.1,⟨a.2.val,by simp [entries]⟩⟩

def tick (j : Fin (b+1)) (h : 0<j.val) : Arrow (graph r) :=
  ⟨j,⟨j.val-1,by omega⟩,⟨0,by
    rw [mult_graph,entries,if_neg (Nat.ne_of_gt h)]
    change 0 < if j.val=j.val-1+1 then 1 else 0
    rw [if_pos (by omega : j.val=j.val-1+1)]
    omega⟩⟩

theorem arrow_ext {a c : Arrow (graph r)} (src : a.src=c.src)
    (dst : a.dst=c.dst) (copy : a.copy.val=c.copy.val) : a=c := by
  rcases a with ⟨i,j,k⟩
  rcases c with ⟨l,m,n⟩
  change i=l at src; change j=m at dst
  subst l; subst m
  have e : k=n := Fin.ext copy
  subst n; rfl

theorem tick_exact (e : Arrow (graph r)) (h : 0<e.src.val) :
    tick r e.src h=e := by
  have bound := e.copy.isLt
  simp [entries,Nat.ne_of_gt h] at bound
  have a : e.src.val=e.dst.val+1 := by split at bound <;> omega
  have z : e.copy.val=0 := by simp [a] at bound; omega
  apply arrow_ext r
  · rfl
  · apply Fin.ext; change e.src.val-1=e.dst.val; omega
  · exact z.symm

def readName (e : Arrow (graph r)) (h : e.src.val=0) : Name r :=
  ⟨e.dst,⟨e.copy.val,by simpa [entries,h] using e.copy.isLt⟩⟩

theorem depart_read (e : Arrow (graph r)) (h : e.src.val=0) :
    depart r (readName r e h)=e := by
  rcases e with ⟨i,j,k⟩
  have zero : i=0 := Fin.ext h
  subst i
  rfl

theorem read_depart (a : Name r) :
    readName r (depart r a) rfl = a := by cases a; rfl

theorem depart_inj : Function.Injective (depart r) := by
  intro a c h
  -- Use the endpoint and copy coordinate rather than dependent congruence.
  rcases a with ⟨j,k⟩
  rcases c with ⟨l,m⟩
  have eqj : j=l := congrArg Arrow.dst h
  subst l
  have eqk : k.val=m.val := congrArg (fun e=>e.copy.val) h
  rw [Fin.ext eqk]

/-- At offset zero emit the named departure; at a positive offset emit
the uniquely determined countdown unit. -/
def phaseArrow (p : Phase (edge r)) : Arrow (graph r) :=
  if h : p.offset=0 then depart r p.letter else
    tick r ⟨p.letter.1.val+1-p.offset,by have := p.bound; change p.offset≤p.letter.1.val at this; have := p.letter.1.isLt; omega⟩
      (by change 0<p.letter.1.val+1-p.offset; have := p.bound; change p.offset≤p.letter.1.val at this; omega)

theorem phase_src (p : Phase (edge r)) :
    (phaseArrow r p).src.val=if p.offset=0 then 0 else p.letter.1.val+1-p.offset := by
  unfold phaseArrow; split <;> rfl

theorem phase_dst (p : Phase (edge r)) :
    (phaseArrow r p).dst.val=p.letter.1.val-p.offset := by
  unfold phaseArrow
  have h := p.bound
  change p.offset≤p.letter.1.val at h
  split
  · simp_all [depart]
  · change p.letter.1.val+1-p.offset-1=p.letter.1.val-p.offset
    omega

def toPoint (x : Seq (edge r)) : Point (graph r) where
  word i := phaseArrow r (x.word i)
  next i := by
    apply Fin.ext
    rw [phase_dst,phase_src]
    rcases x.next i with ⟨h,k⟩ | ⟨h,k,_⟩
    · simp [←h,k]
    · change (x.word i).offset=(x.word i).letter.1.val at h
      simp [h,k]

def starts (x : Point (graph r)) : Starts (Name r) :=
  fun i a => x.word i=depart r a

theorem next_tick (x : Point (graph r)) (i : Int) (h : 0<(x.word i).src.val) :
    (x.word (i+1)).src.val=(x.word i).src.val-1 := by
  rw [←x.next]
  have z := tick_exact r (x.word i) h
  rw [←z]
  rfl

/-- After a departure of length d, the following d-1 positions
have positive countdown; the next departure lies exactly d units later. -/
theorem src_after (x : Point (graph r)) {i : Int} {a : Name r}
    (h : starts r x i a) (k : Nat) (hk : k≤a.1.val) :
    (x.word (i+1+k)).src.val=a.1.val-k := by
  induction k with
  | zero =>
    simp only [Int.natCast_zero,Int.add_zero,Nat.sub_zero]
    rw [←x.next,h]
    rfl
  | succ k ih =>
    rw [show i+1+((k+1:Nat):Int)=i+1+(k:Int)+1 by omega,
      next_tick r x _ (by rw [ih (by omega)]; omega),ih (by omega)]
    omega

theorem next_start (x : Point (graph r)) {i : Int} {a : Name r}
    (h : starts r x i a) : ∃ c, starts r x (i+(edge r a).len) c := by
  have q := src_after r x h a.1.val (Nat.le_refl _)
  rw [Nat.sub_self] at q
  have e : i+1+(a.1.val:Int)=i+(edge r a).len := by
    unfold edge Edge.len; simp; omega
  rw [e] at q
  exact ⟨readName r _ q,(depart_read r _ q).symm⟩

theorem none_inside (x : Point (graph r)) {i j : Int} {a c : Name r}
    (h : starts r x i a) (lt : i<j) (hi : j<i+(edge r a).len) :
    ¬ starts r x j c := by
  intro q
  let k := (j-i-1).toNat
  have bound : k≤a.1.val := by unfold k; change j<i+((a.1.val:Int)+1) at hi; omega
  have v := src_after r x h k bound
  rw [show i+1+(k:Int)=j by unfold k; omega, q] at v
  change 0=a.1.val-k at v
  change j<i+((a.1.val:Int)+1) at hi
  unfold k at v; omega

theorem reaches_hub (x : Point (graph r)) (i : Int) (k : Nat)
    (h : (x.word i).src.val=k) : (x.word (i+k)).src.val=0 := by
  induction k generalizing i with
  | zero => simpa using h
  | succ k ih =>
    have v := next_tick r x i (by omega)
    rw [h] at v
    simpa [show i+1+(k:Int)=i+((k+1:Nat):Int) by omega] using
      ih (i+1) (by omega)

theorem cover_after (x : Point (graph r)) {i : Int} {a : Name r}
    (h : starts r x i a) (k : Nat) :
    ∃ j c, starts r x j c ∧ j≤i+k ∧ i+k<j+(edge r c).len := by
  induction k with
  | zero => exact ⟨i,a,h,by omega,by have := (edge r a).pos; omega⟩
  | succ k ih =>
    obtain ⟨j,c,hj,lo,hi⟩ := ih
    by_cases v : i+((k+1:Nat):Int)< j+(edge r c).len
    · exact ⟨j,c,hj,by omega,v⟩
    · obtain ⟨t,ht⟩ := next_start r x hj
      exact ⟨_,t,ht,by omega,by have := (edge r t).pos; omega⟩

theorem tiled (x : Point (graph r)) : Tiled (edge r) (starts r x) where
  cover t := by
    let i := t-(b:Int)
    let k := (x.word i).src.val
    have e : (x.word (i+k)).src.val=0 := reaches_hub r x i k rfl
    have lo : i+(k:Int)≤t := by unfold i k; have := (x.word (t-(b:Int))).src.isLt; omega
    let a := readName r _ e
    have h : starts r x (i+k) a := (depart_read r _ e).symm
    obtain ⟨j,c,hc,l,u⟩ := cover_after r x h (t-(i+k)).toNat
    exact ⟨j,c,hc,by omega,by omega⟩
  sep := by
    intro i a j c h q
    by_cases eq : i=j
    · subst j
      exact .inl ⟨rfl,depart_inj r (h.symm.trans q)⟩
    by_cases lo : i<j
    · by_cases hi : j<i+(edge r a).len
      · exact False.elim (none_inside r x h lo hi q)
      · exact .inr (.inl (by omega))
    · by_cases hi : i<j+(edge r c).len
      · exact False.elim (none_inside r x q (by omega) hi h)
      · exact .inr (.inr (by omega))
  join := by intros; rfl

def toSeq (x : Point (graph r)) : Seq (edge r) := fromStarts (tiled r x)

theorem starts_toSeq (x : Point (graph r)) :
    UnitPhase.starts (toSeq r x)=starts r x := starts_from _

theorem starts_toPoint (x : Seq (edge r)) :
    starts r (toPoint r x)=UnitPhase.starts x := by
  funext i a
  apply propext
  change phaseArrow r (x.word i)=depart r a ↔ x.word i=first (edge r) a
  constructor
  · intro h
    have src := congrArg (fun e : Arrow (graph r)=>e.src.val) h
    change (phaseArrow r (x.word i)).src.val=0 at src
    rw [phase_src] at src
    change (if (x.word i).offset=0 then 0 else (x.word i).letter.1.val+1-(x.word i).offset)=0 at src
    have hb := (x.word i).bound
    change (x.word i).offset≤(x.word i).letter.1.val at hb
    have z : (x.word i).offset=0 := by split at src <;> omega
    have nm : (x.word i).letter=a := depart_inj r (by simpa [phaseArrow,z] using h)
    exact Phase.ext nm z
  · rintro e
    simp [e,first,phaseArrow]

theorem seq_point (x : Seq (edge r)) : toSeq r (toPoint r x)=x := by
  have h := starts_toPoint r x
  have z := starts_toSeq r (toPoint r x)
  rw [h] at z
  calc
    toSeq r (toPoint r x) = fromStarts (starts_tiled (toSeq r (toPoint r x))) := (from_starts _).symm
    _ = fromStarts (starts_tiled x) := by
      generalize starts_tiled (toSeq r (toPoint r x))=h1
      generalize starts_tiled x=h2
      revert h1 h2
      rw [z]
      intro h1 h2; rfl
    _ = x := from_starts _

theorem point_seq (x : Point (graph r)) : toPoint r (toSeq r x)=x := by
  apply Point.ext; funext i
  let p := (toSeq r x).word i
  have hc : starts r x (i-p.offset) p.letter := at_covers (tiled r x) i
  change phaseArrow r p=x.word i
  by_cases z : p.offset=0
  · have eq : i-(p.offset:Int)=i := by omega
    rw [eq] at hc
    exact (by simpa [phaseArrow,z,starts] using hc.symm)
  · have hb := p.bound
    change p.offset≤p.letter.1.val at hb
    have e := src_after r x hc (p.offset-1) (by omega)
    rw [show i-(p.offset:Int)+1+((p.offset-1:Nat):Int)=i by omega] at e
    have pos : 0<(x.word i).src.val := by omega
    have eq : (phaseArrow r p).src=(x.word i).src := by
      apply Fin.ext; rw [phase_src,if_neg z,e]; omega
    apply arrow_ext r eq
    · have h := congrArg Arrow.dst (tick_exact r (x.word i) pos)
      change ⟨(x.word i).src.val-1,_⟩=(x.word i).dst at h
      apply Fin.ext
      rw [phase_dst,← h]; change p.letter.1.val-p.offset=(x.word i).src.val-1
      omega
    · have h := congrArg (fun e => e.copy.val) (tick_exact r (x.word i) pos)
      change 0=(x.word i).copy.val at h
      unfold phaseArrow; rw [dif_neg z]
      exact h

theorem phases_local (x y : Point (graph r)) (i j : Int)
    (agree : ∀ k : Int,-(b:Int)≤k→k≤0→x.word (i+k)=y.word (j+k)) :
    (toSeq r x).word i=(toSeq r y).word j := by
  apply phase_local (tiled r x) (tiled r y) b (fun a=>Nat.le_of_lt_succ a.1.isLt)
  intro k lo hi a
  unfold starts
  rw [agree k lo hi]

/-- Actual block isomorphism with ANY named phase presentation of the
same duration fibres. This includes the private unit graph via its
one-step phase incidence chart. -/
def block (N : UnitPhase.Names (edge r)) : BlockIso N.graph (graph r) where
  act x := toPoint r (N.toSeq x)
  inv x := N.toPoint (toSeq r x)
  left x := by rw [seq_point,N.point_seq]
  right x := by rw [N.seq_point,point_seq]
  m := 0
  n := b+1
  forward := by
    intro x y i j agree
    change phaseArrow r ((N.toSeq x).word i)=phaseArrow r ((N.toSeq y).word j)
    apply congrArg (phaseArrow r)
    change N.read (x.word i).src=N.read (y.word j).src
    have h := agree 0 (by omega) (by omega)
    simpa using congrArg (fun e => N.read e.src) h
  backward := by
    intro x y i j agree
    have h := phases_local r x y i j (fun k lo hi=>agree k (by omega) (by omega))
    have q := phases_local r x y (i+1) (j+1) (by
      intro k lo hi; rw [Int.add_assoc,Int.add_assoc]; exact agree (1+k) (by omega) (by omega))
    change N.letter _ _ ((toSeq r x).next i)=N.letter _ _ ((toSeq r y).next j)
    have same {a c u v : Phase (edge r)} (f : a=u) (g : c=v) 
        (ha : Adj a c) (hu : Adj u v) : N.letter a c ha=N.letter u v hu := by
      subst u; subst v; rfl
    exact same h q _ _

#print axioms seq_point
#print axioms point_seq
#print axioms block
end
end SFTDimension.RenewalCountdown
