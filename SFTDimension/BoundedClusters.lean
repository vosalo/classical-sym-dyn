import SFTDimension.MarkerToken

/-! Exact bounded-cluster token exchange. True bonds join neighboring time
cuts. A token at the terminal marked cut of a finite cluster can be
transferred to its initial marked cut, preserving the base and marks. -/
namespace SFTDimension.BoundedClusters

def right (b : Int → Bool) (i : Int) : Nat → Int
  | 0 => i
  | n+1 => if b i then right b (i+1) n else i

def reflect (b : Int → Bool) : Int → Bool := fun i => b (-i-1)
def left (b : Int → Bool) (i : Int) (n : Nat) : Int := -right (reflect b) (-i) n

def Bounded (b : Int → Bool) (n : Nat) : Prop :=
  ∀ i, (∃ d : Nat, d ≤ n ∧ b (i+d) = false) ∧
       (∃ d : Nat, d ≤ n ∧ b (i-d-1) = false)

theorem right_spec (b : Int → Bool) (i : Int) (n d : Nat)
    (hd : d ≤ n) (hb : b (i+d) = false) :
    i ≤ right b i n ∧ right b i n ≤ i+d ∧ b (right b i n)=false ∧
      (∀ j, i ≤ j → j < right b i n → b j = true) := by
  induction n generalizing i d with
  | zero =>
    have ed : d=0 := by omega
    subst d
    simp [right] at hb ⊢
    exact ⟨hb,by omega⟩
  | succ n ih =>
    cases hi : b i with
    | false =>
      simp only [right,hi,Bool.false_eq_true,if_false]
      exact ⟨by omega,by omega,True.intro,fun j hj hj' => by omega⟩
    | true =>
      have dp : 0 < d := by
        by_cases he : d=0
        · subst d
          simp [hi] at hb
        · omega
      obtain ⟨a,c,e,f⟩ := ih (i+1) (d-1) (by omega) (by
        rwa [show i+1+↑(d-1)=i+↑d by omega])
      simp only [right,hi,if_true]
      refine ⟨by omega,by omega,e,?_⟩
      intro j hj hj'
      by_cases ji : j=i
      · simpa [ji] using hi
      · exact f j (by omega) hj'

theorem bounded_right {b : Int → Bool} {n : Nat} (h : Bounded b n) (i : Int) :
    i ≤ right b i n ∧ right b i n ≤ i+n ∧ b (right b i n)=false ∧
      (∀ j, i ≤ j → j < right b i n → b j=true) := by
  obtain ⟨d,hd,hb⟩ := (h i).1
  obtain ⟨a,c,e,f⟩ := right_spec b i n d hd hb
  exact ⟨a,by omega,e,f⟩

theorem bounded_left {b : Int → Bool} {n : Nat} (h : Bounded b n) (i : Int) :
    i-↑n ≤ left b i n ∧ left b i n ≤ i ∧ b (left b i n-1)=false ∧
      (∀ j, left b i n ≤ j → j < i → b j=true) := by
  obtain ⟨d,hd,hb⟩ := (h i).2
  obtain ⟨a,c,e,f⟩ := right_spec (reflect b) (-i) n d hd (by
    simpa [reflect,show -(-i+↑d)-1=i-↑d-1 by omega] using hb)
  unfold left
  refine ⟨by omega,by omega,by simpa [reflect] using e,?_⟩
  intro j hj hj'
  have t := f (-j-1) (by omega) (by omega)
  simpa [reflect,show -(-j-1)-1=j by omega] using t

def Span (b : Int → Bool) (l r : Int) : Prop :=
  l ≤ r ∧ b (l-1)=false ∧ b r=false ∧ ∀ j, l ≤ j → j < r → b j=true

theorem span {b : Int → Bool} {n : Nat} (h : Bounded b n) (i : Int) :
    Span b (left b i n) (right b i n) := by
  obtain ⟨_,hl,bl,tl⟩ := bounded_left h i
  obtain ⟨hr,_,br,tr⟩ := bounded_right h i
  refine ⟨by omega,bl,br,?_⟩
  intro j a c
  by_cases e : j<i
  · exact tl j a e
  · exact tr j (by omega) c

theorem span_unique {b : Int → Bool} {l r l' r' i : Int}
    (a : Span b l r) (c : Span b l' r')
    (hl : l ≤ i) (hr : i ≤ r) (hl' : l' ≤ i) (hr' : i ≤ r') : l=l' ∧ r=r' := by
  obtain ⟨_,al,ar,at'⟩ := a
  obtain ⟨_,cl,cr,ct⟩ := c
  constructor
  · by_cases ne : l=l'
    · exact ne
    exfalso
    by_cases h : l<l'
    · have e := at' (l'-1) (by omega) (by omega)
      rw [cl] at e
      contradiction
    · have e := ct (l-1) (by omega) (by omega)
      rw [al] at e
      contradiction
  · by_cases ne : r=r'
    · exact ne
    exfalso
    by_cases h : r<r'
    · have e := ct r (by omega) (by omega)
      rw [ar] at e
      contradiction
    · have e := at' r' (by omega) (by omega)
      rw [cr] at e
      contradiction

theorem same_cluster {b : Int → Bool} {n : Nat} (h : Bounded b n) {i j : Int}
    (a : left b i n ≤ j) (c : j ≤ right b i n) :
    left b i n=left b j n ∧ right b i n=right b j n :=
  span_unique (span h i) (span h j) a c (bounded_left h j).2.1 (bounded_right h j).1

theorem right_of_stop {b : Int → Bool} {n : Nat} {i : Int}
    (e : b i=false) : right b i n=i := by
  obtain ⟨a,c,_,_⟩ := right_spec b i n 0 (by omega) (by simpa using e)
  omega

theorem left_of_stop {b : Int → Bool} {n : Nat} {i : Int}
    (e : b (i-1)=false) : left b i n=i := by
  obtain ⟨a,c,_,_⟩ := right_spec (reflect b) (-i) n 0 (by omega) (by simpa [reflect] using e)
  unfold left
  omega

def Starts (b mark : Int → Bool) (i : Int) : Bool := mark i && !(b (i-1))
def Ends (b mark : Int → Bool) (i : Int) : Bool := mark i && !(b i)

def Consistent (b mark : Int → Bool) (n : Nat) : Prop :=
  ∀ i, mark (left b i n)=mark (right b i n)

structure Word (α β : Type) where
  bond : Int → Bool
  mark : Int → Bool
  base : Int → α
  token : Int → Option β

variable {α β : Type}

def AtEnd (w : Word α β) := ∀ i, (w.token i).isSome = Ends w.bond w.mark i
def AtStart (w : Word α β) := ∀ i, (w.token i).isSome = Starts w.bond w.mark i

def forward (n : Nat) (w : Word α β) : Word α β :=
  {w with token := fun i => if Starts w.bond w.mark i then w.token (right w.bond i n) else none}

def backward (n : Nat) (w : Word α β) : Word α β :=
  {w with token := fun i => if Ends w.bond w.mark i then w.token (left w.bond i n) else none}

theorem start_end {b m : Int → Bool} {n : Nat} (h : Bounded b n)
    (hc : Consistent b m n) {i : Int} (hs : Starts b m i=true) :
    Ends b m (right b i n)=true := by
  obtain ⟨hm,hb⟩ := Bool.and_eq_true_iff.mp hs
  have st : b (i-1)=false := by simpa using hb
  have l := left_of_stop (n:=n) st
  have e := hc i
  rw [l,hm] at e
  simp [Ends,← e,(bounded_right h i).2.2.1]

theorem end_start {b m : Int → Bool} {n : Nat} (h : Bounded b n)
    (hc : Consistent b m n) {i : Int} (hs : Ends b m i=true) :
    Starts b m (left b i n)=true := by
  obtain ⟨hm,hb⟩ := Bool.and_eq_true_iff.mp hs
  have st : b i=false := by simpa using hb
  have r := right_of_stop (n:=n) st
  have e := hc i
  rw [r,hm] at e
  simp [Starts,e,(bounded_left h i).2.2.1]

theorem forward_start {w : Word α β} {n : Nat} (h : Bounded w.bond n)
    (hc : Consistent w.bond w.mark n) (he : AtEnd w) : AtStart (forward n w) := by
  intro i
  change (if Starts w.bond w.mark i then w.token (right w.bond i n) else none).isSome = Starts w.bond w.mark i
  cases e : Starts w.bond w.mark i with
  | false => simp
  | true => simp [he _,start_end h hc e]

theorem backward_end {w : Word α β} {n : Nat} (h : Bounded w.bond n)
    (hc : Consistent w.bond w.mark n) (hs : AtStart w) : AtEnd (backward n w) := by
  intro i
  change (if Ends w.bond w.mark i then w.token (left w.bond i n) else none).isSome = Ends w.bond w.mark i
  cases e : Ends w.bond w.mark i with
  | false => simp
  | true => simp [hs _,end_start h hc e]

theorem backward_forward {w : Word α β} {n : Nat} (h : Bounded w.bond n)
    (hc : Consistent w.bond w.mark n) (he : AtEnd w) : backward n (forward n w)=w := by
  cases w with
  | mk b m a t =>
    unfold forward backward
    simp only
    congr 1
    funext i
    cases e : Ends b m i with
    | false =>
      have eq := he i
      change (t i).isSome=Ends b m i at eq
      rw [e] at eq
      cases hi : t i <;> simp_all
    | true =>
      have s := end_start h hc e
      have st : b i=false := by
        have y := (Bool.and_eq_true_iff.mp e).2
        simpa using y
      have ri := right_of_stop (n:=n) st
      have same := same_cluster (show Bounded b n from h) (i:=i) (j:=left b i n) (by omega)
        (by have := (bounded_left (show Bounded b n from h) i).2.1; have := (bounded_right (show Bounded b n from h) i).1; omega)
      simp [s,← same.2,ri]

theorem forward_backward {w : Word α β} {n : Nat} (h : Bounded w.bond n)
    (hc : Consistent w.bond w.mark n) (hs : AtStart w) : forward n (backward n w)=w := by
  cases w with
  | mk b m a t =>
    unfold forward backward
    simp only
    congr 1
    funext i
    cases e : Starts b m i with
    | false =>
      have eq := hs i
      change (t i).isSome=Starts b m i at eq
      rw [e] at eq
      cases hi : t i <;> simp_all
    | true =>
      have s := start_end h hc e
      have st : b (i-1)=false := by
        have y := (Bool.and_eq_true_iff.mp e).2
        simpa using y
      have li := left_of_stop (n:=n) st
      have same := same_cluster (show Bounded b n from h) (i:=i) (j:=right b i n)
        (by have := (bounded_left (show Bounded b n from h) i).2.1; have := (bounded_right (show Bounded b n from h) i).1; omega) (by omega)
      simp [s,← same.1,li]


theorem right_translate (b c : Int → Bool) (i j : Int) (n : Nat)
    (h : ∀ k : Int, 0 ≤ k → k ≤ n → b (i+k)=c (j+k)) :
    right b i n-i=right c j n-j := by
  induction n generalizing i j with
  | zero => simp [right]
  | succ n ih =>
    have e := h 0 (by omega) (by omega)
    simp only [Int.add_zero] at e
    cases t : c j with
    | false => simp [right,e,t]
    | true =>
      have x := ih (i+1) (j+1) (fun k a d => by
        simpa [Int.add_assoc] using h (1+k) (by omega) (by omega))
      simp only [right,e,t,if_true]
      omega

theorem left_translate (b c : Int → Bool) (i j : Int) (n : Nat)
    (h : ∀ k : Int, -(↑n: Int)-1 ≤ k → k ≤ -1 → b (i+k)=c (j+k)) :
    left b i n-i=left c j n-j := by
  have x := right_translate (reflect b) (reflect c) (-i) (-j) n (fun k a d => by
    simpa [reflect, show -(-i+k)-1=i+(-k-1) by omega,
      show -(-j+k)-1=j+(-k-1) by omega] using h (-k-1) (by omega) (by omega))
  unfold left
  omega

def shift (w : Word α β) (k : Int) : Word α β :=
  ⟨fun i => w.bond (i+k),fun i => w.mark (i+k),
   fun i => w.base (i+k),fun i => w.token (i+k)⟩

theorem forward_shift (w : Word α β) (n : Nat) (k : Int) :
    forward n (shift w k) = shift (forward n w) k := by
  unfold forward shift
  simp only
  congr 1
  funext i
  have r := right_translate (fun i => w.bond (i+k)) w.bond i (i+k) n (fun t _ _ =>
    congrArg w.bond (by omega : i+t+k=i+k+t))
  have b : Starts (fun i => w.bond (i+k)) (fun i => w.mark (i+k)) i =
      Starts w.bond w.mark (i+k) := by
    simp [Starts,show i-1+k=i+k-1 by omega]
  rw [b,show right (fun i => w.bond (i+k)) i n+k=right w.bond (i+k) n by omega]

theorem backward_shift (w : Word α β) (n : Nat) (k : Int) :
    backward n (shift w k) = shift (backward n w) k := by
  unfold backward shift
  simp only
  congr 1
  funext i
  have r := left_translate (fun i => w.bond (i+k)) w.bond i (i+k) n (fun t _ _ =>
    congrArg w.bond (by omega : i+t+k=i+k+t))
  have b : Ends (fun i => w.bond (i+k)) (fun i => w.mark (i+k)) i =
      Ends w.bond w.mark (i+k) := rfl
  rw [b,show left (fun i => w.bond (i+k)) i n+k=left w.bond (i+k) n by omega]

/-- Symmetric radius n+1 suffices for both physical token moves.
All base and mark letters are unchanged, and the token output depends
only on the indicated bond, mark and token window. -/
theorem forward_local {w v : Word α β} {n : Nat} {i j : Int}
    (h : Bounded w.bond n)
    (hb : ∀ k : Int, -(↑n: Int)-1 ≤ k → k ≤ n → w.bond (i+k)=v.bond (j+k))
    (hm : w.mark i=v.mark j)
    (ht : ∀ k : Int, -(↑n: Int) ≤ k → k ≤ n → w.token (i+k)=v.token (j+k)) :
    (forward n w).token i=(forward n v).token j := by
  have q := hb (-1) (by omega) (by omega)
  rw [show i+(-1)=i-1 by omega,show j+(-1)=j-1 by omega] at q
  have sb : Starts w.bond w.mark i=Starts v.bond v.mark j := by simp [Starts,hm,q]
  have r := right_translate w.bond v.bond i j n (fun k a b => hb k (by omega) b)
  obtain ⟨a,b,_,_⟩ := bounded_right h i
  have t := ht (right w.bond i n-i) (by omega) (by omega)
  rw [show i+(right w.bond i n-i)=right w.bond i n by omega,
      show j+(right w.bond i n-i)=right v.bond j n by omega] at t
  simp [forward,sb,t]

theorem backward_local {w v : Word α β} {n : Nat} {i j : Int}
    (h : Bounded w.bond n)
    (hb : ∀ k : Int, -(↑n: Int)-1 ≤ k → k ≤ n → w.bond (i+k)=v.bond (j+k))
    (hm : w.mark i=v.mark j)
    (ht : ∀ k : Int, -(↑n: Int) ≤ k → k ≤ n → w.token (i+k)=v.token (j+k)) :
    (backward n w).token i=(backward n v).token j := by
  have q := hb 0 (by omega) (by omega)
  simp only [Int.add_zero] at q
  have sb : Ends w.bond w.mark i=Ends v.bond v.mark j := by simp [Ends,hm,q]
  have r := left_translate w.bond v.bond i j n (fun k a b => hb k a (by omega))
  obtain ⟨a,b,_,_⟩ := bounded_left h i
  have t := ht (left w.bond i n-i) (by omega) (by omega)
  rw [show i+(left w.bond i n-i)=left w.bond i n by omega,
      show j+(left w.bond i n-i)=left v.bond j n by omega] at t
  simp [backward,sb,t]

end SFTDimension.BoundedClusters
