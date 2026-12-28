import SFTDimension.Tiling
import SFTDimension.Partition

/-! A time-one finite symbol presentation of weighted tilings.
A symbol remembers the named tile and the offset within it. Starts and
phase sequences determine each other, with no choice of time origin. -/
namespace SFTDimension.UnitPhase
open Rectangle
noncomputable section
open Classical
variable {d : Nat} {α β : Type} {E : α → Edge d} {F : β → Edge d}

@[ext] structure Phase (E : α → Edge d) where
  letter : α
  offset : Nat
  bound : offset ≤ (E letter).extra

def first (E : α → Edge d) (a : α) : Phase E := ⟨a,0,by omega⟩

def Adj (p q : Phase E) : Prop :=
  (p.letter = q.letter ∧ q.offset = p.offset+1) ∨
    (p.offset = (E p.letter).extra ∧ q.offset = 0 ∧
      (E p.letter).dst = (E q.letter).src)

@[ext] structure Seq (E : α → Edge d) where
  word : Int → Phase E
  next : ∀ i, Adj (word i) (word (i+1))

def Local (r : Nat) (f : Seq E → Seq F) :=
  ∀ x y i j, (∀ k : Int, -(r:Int) ≤ k → k ≤ r →
    x.word (i+k) = y.word (j+k)) → (f x).word i = (f y).word j

variable {X : Starts α}

/-- A tiling determines a unique covering phase at each time. -/
def Covers (X : Starts α) (t : Int) (p : Phase E) :=
  X (t-p.offset) p.letter

theorem cover_exists (h : Tiled E X) (t : Int) : ∃ p : Phase E, Covers X t p := by
  obtain ⟨i,a,ha,lo,hi⟩ := h.cover t
  refine ⟨⟨a,(t-i).toNat,by unfold Edge.len at hi; omega⟩,?_⟩
  unfold Covers
  rw [show t-((t-i).toNat:Int)=i by omega]
  exact ha

theorem cover_unique (h : Tiled E X) {t : Int} {p q : Phase E}
    (hp : Covers X t p) (hq : Covers X t q) : p=q := by
  have a := p.bound
  have b := q.bound
  rcases h.sep hp hq with ⟨e,f⟩ | e | e
  · apply Phase.ext
    · exact f
    · omega
  · unfold Edge.len at e; omega
  · unfold Edge.len at e; omega

def phaseAt (h : Tiled E X) (t : Int) : Phase E := Classical.choose (cover_exists h t)

theorem at_covers (h : Tiled E X) (t : Int) : Covers X t (phaseAt h t) :=
  Classical.choose_spec (cover_exists h t)

theorem at_eq (h : Tiled E X) (t : Int) {p : Phase E} (hp : Covers X t p) :
    phaseAt h t = p := cover_unique h (at_covers h t) hp

def fromStarts (h : Tiled E X) : Seq E where
  word := phaseAt h
  next i := by
    let p := phaseAt h i
    have hc := at_covers h i
    change X (i-p.offset) p.letter at hc
    by_cases last : p.offset = (E p.letter).extra
    · obtain ⟨a,ha,link⟩ := h.next hc
      have step : phaseAt h (i+1) = first E a := by
        apply at_eq
        unfold Covers first
        dsimp
        rw [show i+1-0 = i-(p.offset:Int)+(E p.letter).len by unfold Edge.len; omega]
        exact ha
      change Adj p (phaseAt h (i+1))
      rw [step]
      exact .inr ⟨last,rfl,link⟩
    · let q : Phase E := ⟨p.letter,p.offset+1,by have := p.bound; omega⟩
      have step : phaseAt h (i+1) = q := by
        apply at_eq
        unfold Covers q
        rw [show i+1-(↑(p.offset+1):Int)=i-p.offset by omega]
        exact hc
      change Adj p (phaseAt h (i+1))
      rw [step]
      exact .inl ⟨rfl,rfl⟩

def starts (x : Seq E) : Starts α := fun i a => x.word i=first E a

theorem prev (x : Seq E) (i : Int) (a : α) (k : Nat) (hk : k+1 ≤ (E a).extra)
    (h : x.word (i+1)=⟨a,k+1,hk⟩) :
    x.word i=⟨a,k,by omega⟩ := by
  have nx := x.next i
  rw [h] at nx
  rcases nx with ⟨he,ho⟩ | ⟨_,ho,_⟩
  · apply Phase.ext
    · exact he
    · change k+1=(x.word i).offset+1 at ho
      exact Nat.add_right_cancel ho.symm
  · change k+1=0 at ho
    omega

theorem succPhase (x : Seq E) (i : Int) (a : α) (k : Nat) (hk : k+1 ≤ (E a).extra)
    (h : x.word i=⟨a,k,by omega⟩) :
    x.word (i+1)=⟨a,k+1,hk⟩ := by
  have nx := x.next i
  rw [h] at nx
  rcases nx with ⟨he,ho⟩ | ⟨ho,_,_⟩
  · apply Phase.ext
    · exact he.symm
    · exact ho
  · change k=(E a).extra at ho
    omega

theorem start_of_phase (x : Seq E) (i : Int) (p : Phase E) (h : x.word i=p) :
    starts x (i-p.offset) p.letter := by
  obtain ⟨a,k,hk⟩ := p
  induction k generalizing i with
  | zero =>
    simpa [starts,first] using h
  | succ k ih =>
    have hp : x.word (i-1)=⟨a,k,by omega⟩ := by
      apply prev x (i-1) a k hk
      rwa [show i-1+1=i by omega]
    have hs := ih (i-1) (by omega) hp
    change starts x (i-(k+1:Nat)) a
    rwa [show i-(↑(k+1):Int)=i-1-k by omega]

theorem phase_of_start (x : Seq E) {i : Int} {a : α} (h : starts x i a)
    (k : Nat) (hk : k ≤ (E a).extra) :
    x.word (i+k)=⟨a,k,hk⟩ := by
  induction k with
  | zero =>
    simpa [starts,first] using h
  | succ k ih =>
    rw [show i+(↑(k+1):Int)=i+k+1 by omega]
    exact succPhase x (i+k) a k hk (ih (by omega))

theorem start_cover_phase (x : Seq E) {i t : Int} {a : α}
    (h : starts x i a) (lo : i ≤ t) (hi : t < i+(E a).len) :
    x.word t=⟨a,(t-i).toNat,by unfold Edge.len at hi; omega⟩ := by
  have e := phase_of_start x h (t-i).toNat (by unfold Edge.len at hi; omega)
  rwa [show i+((t-i).toNat:Int)=t by omega] at e

theorem starts_tiled (x : Seq E) : Tiled E (starts x) where
  cover t := by
    let p := x.word t
    have hp := p.bound
    exact ⟨t-p.offset,p.letter,start_of_phase x t p rfl,by omega,by unfold Edge.len; omega⟩
  sep := by
    intro i a j b ha hb
    by_cases e : i ≤ j
    · by_cases s : i+(E a).len ≤ j
      · exact .inr (.inl s)
      · have h := start_cover_phase x ha e (by omega : j<i+(E a).len)
        have eq := hb.symm.trans h
        have l := congrArg Phase.letter eq
        have k := congrArg Phase.offset eq
        exact .inl ⟨by simp [first] at k; omega,l.symm⟩
    · by_cases s : j+(E b).len ≤ i
      · exact .inr (.inr s)
      · have h := start_cover_phase x hb (by omega : j≤i) (by omega : i<j+(E b).len)
        have eq := ha.symm.trans h
        have l := congrArg Phase.letter eq
        have k := congrArg Phase.offset eq
        exact .inl ⟨by simp [first] at k; omega,l⟩
  join := by
    intro i a j b ha hb hj
    have h := phase_of_start x ha (E a).extra (Nat.le_refl _)
    have nx := x.next (i+(E a).extra)
    rw [h,show i+(E a).extra+1=j by unfold Edge.len at hj; omega,hb] at nx
    rcases nx with ⟨_,off⟩ | ⟨_,_,lk⟩
    · simp [first] at off
    · exact lk

theorem starts_from (h : Tiled E X) : starts (fromStarts h)=X := by
  funext i a
  apply propext
  constructor
  · intro he
    have hc := at_covers h i
    change phaseAt h i=first E a at he
    rw [he] at hc
    simpa [Covers,first] using hc
  · intro ha
    exact at_eq h i (by simpa [Covers,first] using ha)

theorem from_starts (x : Seq E) : fromStarts (starts_tiled x)=x := by
  apply Seq.ext
  funext i
  change phaseAt (starts_tiled x) i = x.word i
  apply at_eq
  exact start_of_phase x i (x.word i) rfl

/-- Agreement of starts over a bounded past window determines the phase. -/
theorem phase_local {Y : Starts α} (hx : Tiled E X) (hy : Tiled E Y)
    (L : Nat) (bound : ∀ a, (E a).extra ≤ L) (i j : Int)
    (agree : ∀ k : Int, -(L:Int) ≤ k → k ≤ 0 → ∀ a, X (i+k) a ↔ Y (j+k) a) :
    (fromStarts hx).word i=(fromStarts hy).word j := by
  let p := phaseAt hx i
  have hp := p.bound
  have hl := bound p.letter
  have hc := at_covers hx i
  change X (i-p.offset) p.letter at hc
  have he : Y (j-p.offset) p.letter := by
    simpa only [Int.sub_eq_add_neg] using
      (agree (-(p.offset:Int)) (by omega) (by omega) p.letter).mp (by
        simpa only [Int.sub_eq_add_neg] using hc)
  exact (at_eq hy j he).symm

/-- A finite radius code on starts lifts to a phase code, with only the
target's maximum extra length added to its radius. -/
def lift (f : TilingIso E F) (x : Seq E) : Seq F :=
  fromStarts (f.good (starts_tiled x))

theorem lift_starts (f : TilingIso E F) (x : Seq E) :
    starts (lift f x) = f.act (starts x) := starts_from _

theorem lift_left (f : TilingIso E F) (x : Seq E) :
    lift f.flip (lift f x)=x := by
  have he : starts (lift f.flip (lift f x)) = starts x := by
    rw [lift_starts,lift_starts]
    exact f.left (starts_tiled x)
  calc
    lift f.flip (lift f x) = fromStarts (starts_tiled (lift f.flip (lift f x))) := (from_starts _).symm
    _ = fromStarts (starts_tiled x) := by
      generalize starts_tiled (lift f.flip (lift f x)) = h1
      generalize starts_tiled x = h2
      revert h1 h2
      rw [he]
      intro h1 h2
      rfl
    _ = x := from_starts x

theorem lift_local (f : TilingIso E F) (L : Nat) (bound : ∀ b, (F b).extra ≤ L) :
    Local (f.m+L) (lift f) := by
  intro x y i j agree
  apply phase_local _ _ L bound
  intro k lo hi a
  apply f.forward
  intro l llo lhi b
  unfold starts
  rw [Int.add_assoc,Int.add_assoc,agree (k+l) (by omega) (by omega)]

end
end SFTDimension.UnitPhase

namespace SFTDimension.UnitPhase
open Rectangle Bipartite Williams
noncomputable section
open Classical
variable {d : Nat} {α β : Type} {E : α → Edge d} {F : β → Edge d}

/-- A finite enumeration of individual unit phases. Its incidence graph is
the edge graph of the ordinary private subdivision. -/
structure Names (E : α → Edge d) where
  size : Nat
  read : Fin size → Phase E
  name : Phase E → Fin size
  left : ∀ i, name (read i)=i
  right : ∀ p, read (name p)=p

theorem Names.read_inj (N : Names E) : Function.Injective N.read :=
  fun i j h => (N.left i).symm.trans ((congrArg N.name h).trans (N.left j))

def Names.ofList (l : List (Phase E)) (distinct : l.Nodup)
    (all : ∀ p, p ∈ l) : Names E where
  size := l.length
  read := l.get
  name p := Classical.choose (List.get_of_mem (all p))
  right p := Classical.choose_spec (List.get_of_mem (all p))
  left i := by
    let j := Classical.choose (List.get_of_mem (all (l.get i)))
    change j=i
    have eq : l.get j=l.get i := Classical.choose_spec (List.get_of_mem (all (l.get i)))
    have ne := List.pairwise_iff_getElem.mp distinct
    apply Fin.ext
    by_cases h : j.val < i.val
    · exact absurd eq (ne _ _ j.isLt i.isLt h)
    by_cases h : i.val < j.val
    · exact absurd eq.symm (ne _ _ i.isLt j.isLt h)
    omega

def Names.graph (N : Names E) : Mat N.size N.size :=
  inc fun i j => Adj (N.read i) (N.read j)

theorem Names.incidence (N : Names E) (x : Arrow N.graph) :
    Adj (N.read x.src) (N.read x.dst) := by
  have h := x.copy.isLt
  have eq := mult_inc (fun i j => Adj (N.read i) (N.read j)) x.src x.dst
  change mult N.graph x.src x.dst = _ at eq
  have lt := Nat.lt_of_lt_of_eq h eq
  split at lt
  · assumption
  · omega

def Names.toSeq (N : Names E) (x : Point N.graph) : Seq E where
  word i := N.read (x.word i).src
  next i := by
    rw [←x.next]
    exact N.incidence _

def Names.letter (N : Names E) (p q : Phase E) (h : Adj p q) : Arrow N.graph :=
  ⟨N.name p,N.name q,⟨0,by unfold Names.graph; rw [mult_inc,N.right,N.right,if_pos h]; omega⟩⟩

def Names.toPoint (N : Names E) (x : Seq E) : Point N.graph where
  word i := N.letter _ _ (x.next i)
  next _ := rfl

theorem Names.seq_point (N : Names E) (x : Seq E) : N.toSeq (N.toPoint x)=x := by
  apply Seq.ext
  funext i
  exact N.right _

theorem Names.arrow_eq (N : Names E) {x y : Arrow N.graph}
    (hs : x.src=y.src) (ht : x.dst=y.dst) : x=y := by
  obtain ⟨i,j,k⟩ := x
  obtain ⟨a,b,c⟩ := y
  change i=a at hs
  change j=b at ht
  subst a; subst b
  have eq : mult N.graph i j=1 := by
    have h := N.incidence ⟨i,j,k⟩
    rw [Names.graph,mult_inc,if_pos h]
  have e : k=c := by
    apply Fin.ext
    have h := k.isLt
    have g := c.isLt
    omega
  rw [e]

theorem Names.point_seq (N : Names E) (x : Point N.graph) : N.toPoint (N.toSeq x)=x := by
  apply Point.ext
  funext i
  apply N.arrow_eq
  · exact N.left _
  · exact (N.left _).trans (x.next i).symm


def liftBlock (N : Names E) (M : Names F) (f : TilingIso E F) :
    Point N.graph → Point M.graph :=
  M.toPoint ∘ lift f ∘ N.toSeq

theorem liftBlock_local (N : Names E) (M : Names F) (f : TilingIso E F)
    (L : Nat) (bound : ∀ a, (F a).extra ≤ L) :
    SFTDimension.Local (f.m+L+1) (liftBlock N M f) := by
  intro x y i j agree
  have left := lift_local f L bound (N.toSeq x) (N.toSeq y) i j (fun k lo hi => by
    change N.read (x.word (i+k)).src = N.read (y.word (j+k)).src
    rw [agree k (by omega) (by omega)])
  have right := lift_local f L bound (N.toSeq x) (N.toSeq y) (i+1) (j+1) (fun k lo hi => by
    change N.read (x.word (i+1+k)).src = N.read (y.word (j+1+k)).src
    rw [Int.add_assoc,Int.add_assoc,agree (1+k) (by omega) (by omega)])
  apply M.arrow_eq
  · exact congrArg M.name left
  · exact congrArg M.name right

/-- Every weighted tiling isomorphism gives a genuine time-one block
conjugacy of the phase incidence matrices. -/
def blockIso (N : Names E) (M : Names F) (f : TilingIso E F)
    (L K : Nat) (le : ∀ a, (E a).extra ≤ L) (lf : ∀ b, (F b).extra ≤ K) :
    BlockIso N.graph M.graph where
  act := liftBlock N M f
  inv := liftBlock M N f.flip
  left x := by unfold liftBlock; simp only [Function.comp_apply,M.seq_point,lift_left,N.point_seq]
  right y := by
    unfold liftBlock
    simp only [Function.comp_apply,N.seq_point]
    have eq := lift_left f.flip (M.toSeq y)
    change lift f (lift f.flip (M.toSeq y)) = M.toSeq y at eq
    rw [eq,M.point_seq]
  m := f.m+K+1
  n := f.n+L+1
  forward := liftBlock_local N M f K lf
  backward := liftBlock_local M N f.flip L le

theorem blockIso_starts (N : Names E) (M : Names F) (f : TilingIso E F)
    (L K : Nat) (le : ∀ a, (E a).extra ≤ L) (lf : ∀ b, (F b).extra ≤ K)
    (x : Point N.graph) :
    starts (M.toSeq ((blockIso N M f L K le lf).act x)) =
      f.act (starts (N.toSeq x)) := by
  change starts (M.toSeq (M.toPoint (lift f (N.toSeq x)))) = _
  rw [M.seq_point,lift_starts]

end
end SFTDimension.UnitPhase

namespace SFTDimension.UnitPhase
open Rectangle
noncomputable section
open Classical
variable {d : Nat} {α : Type} {E : α → Edge d}

/-- Finite names can be supplied by any covering list, without requiring
the caller to prove that its enumeration has no repetitions. -/
private theorem distinct_cover (l : List α) :
    ∃ k : List α, k.Nodup ∧ ∀ a, a ∈ k ↔ a ∈ l := by
  induction l with
  | nil => exact ⟨[],by simp,by simp⟩
  | cons a l ih =>
    obtain ⟨k,nd,eq⟩ := ih
    by_cases h : a ∈ k
    · refine ⟨k,nd,fun b => ?_⟩
      simp only [List.mem_cons]
      constructor
      · intro hb; exact .inr ((eq b).mp hb)
      · rintro (rfl | hb)
        · exact h
        · exact (eq b).mpr hb
    · refine ⟨a::k,List.nodup_cons.mpr ⟨h,nd⟩,fun b => ?_⟩
      simp only [List.mem_cons,eq]

def Names.fromCover (l : List (Phase E)) (all : ∀ a, a ∈ l) : Names E :=
  let k := Classical.choose (distinct_cover l)
  let h := Classical.choose_spec (distinct_cover l)
  Names.ofList k h.1 (fun p => (h.2 p).mpr (all p))

def phases (l : List α) (E : α → Edge d) : List (Phase E) :=
  l.flatMap fun a => (List.finRange ((E a).extra+1)).map fun k =>
    ⟨a,k.val,by have := k.isLt; omega⟩

theorem mem_phases (l : List α) (all : ∀ a, a ∈ l) (p : Phase E) :
    p ∈ phases l E := by
  refine List.mem_flatMap.mpr ⟨p.letter,all _,?_⟩
  exact List.mem_map.mpr ⟨⟨p.offset,by have := p.bound; omega⟩,List.mem_finRange _,by cases p; rfl⟩

def Names.fromLetters (l : List α) (all : ∀ a, a ∈ l) : Names E :=
  Names.fromCover (phases l E) (mem_phases l all)

/-- Finite support is enough for the letter and phase alphabets, with no
essentiality or positive lower bound assumed. -/
def letters (A : Counts d) (L : Nat) : List (Letter A) :=
  (List.finRange d).flatMap fun i =>
    (List.finRange d).flatMap fun j =>
      (List.range (L+1)).flatMap fun k =>
        (List.finRange (A ⟨i,j,k⟩).toNat).map fun a =>
          ⟨⟨i,j,k⟩,a.val,by have := a.isLt; omega⟩

theorem letter_bound {A : Counts d} {L : Nat}
    (h : ∀ e, L < e.extra → A e=0) (a : Letter A) :
    a.edge.extra ≤ L := by
  by_cases ht : a.edge.extra ≤ L
  · exact ht
  · have ha := a.ok
    rw [h _ (by omega)] at ha
    omega

theorem mem_letters {A : Counts d} {L : Nat} (h : ∀ e, L < e.extra → A e=0)
    (a : Letter A) : a ∈ letters A L := by
  have k := letter_bound h a
  obtain ⟨⟨i,j,k'⟩,n,ok⟩ := a
  refine List.mem_flatMap.mpr ⟨i,List.mem_finRange _,?_⟩
  refine List.mem_flatMap.mpr ⟨j,List.mem_finRange _,?_⟩
  refine List.mem_flatMap.mpr ⟨k',List.mem_range.mpr (by simpa using Nat.lt_succ_of_le k),?_⟩
  refine List.mem_map.mpr ⟨⟨n,by omega⟩,List.mem_finRange _,rfl⟩

def finiteNames (A : Counts d) (L : Nat) (h : ∀ e, L < e.extra → A e=0) :
    Names (@Letter.edge d A) :=
  Names.fromLetters (letters A L) (mem_letters h)

end
end SFTDimension.UnitPhase
