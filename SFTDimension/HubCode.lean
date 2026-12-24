import SFTDimension.HubReturns

/-!
Length-preserving substitutions of first-return words. A substitution
through length L acts on the subshift with all gaps at most L. This
covers the entire shift when L is at least the graph order and covers
all n-periodic points when L is n.
-/

namespace SFTDimension.Hub
open Bipartite
variable {d e L n : Nat} {A : Mat d d} {B : Mat e e}
variable {H : Hub A} {K : Hub B} {x y : Point A} {a i : Int}

def Bounded (H : Hub A) (x : Point A) (L : Nat) : Prop :=
  ∀ {a : Int} {n : Nat}, H.Gap x a n → n ≤ L

theorem bounded_order (H : Hub A) (x : Point A) (h : d ≤ L) : H.Bounded x L :=
  fun {_ _} g => Nat.le_trans g.bound h

theorem bounded_period (H : Hub A) (hn : 0 < n) (p : x.shift n = x) : H.Bounded x n := by
  intro a m g
  have eq := congrArg (fun z : Point A => z.word a) p
  change x.word (↑n+a) = x.word a at eq
  apply Nat.le_of_not_gt
  intro lt
  apply g.inside (a+n) (by omega) (by omega)
  rw [Hit,Int.add_comm,eq]
  exact g.first

theorem Gap.transfer {z : Point B} (g : H.Gap x a n)
    (h : ∀ j, H.Hit x j ↔ K.Hit z j) : K.Gap z a n :=
  ⟨g.pos,(h _).mp g.first,(h _).mp g.last,fun j l r hj => g.inside j l r ((h _).mpr hj)⟩

theorem Gap.at_start (g : H.Gap x a n) (lo : a ≤ i) (hi : i < a+n) :
    H.Hit x i ↔ i = a := by
  constructor
  · intro h
    exact Int.le_antisymm (Int.le_of_not_gt fun lt => g.inside i lt hi h) lo
  · rintro rfl
    exact g.first

structure Code (H : Hub A) (K : Hub B) (L : Nat) where
  send : ∀ n : Nat, n ≤ L → H.Return n → K.Return n

namespace Code
variable (f : H.Code K L)

private theorem exists_letter (p : H.Bounded x L) (i : Int) :
    ∃ w : Arrow B, ∀ {a : Int} {n : Nat} (g : H.Gap x a n), a ≤ i → i < a+n →
      w = (f.send n (p g) g.segment).val.word (i-a) := by
  obtain ⟨b,m,h,bl,br⟩ := H.cover x i
  refine ⟨(f.send m (p h) h.segment).val.word (i-b),?_⟩
  intro a n g al ar
  obtain ⟨rfl,rfl⟩ := h.unique g bl br al ar
  rfl

noncomputable def letter (p : H.Bounded x L) (i : Int) : Arrow B :=
  Classical.choose (f.exists_letter p i)

theorem letter_eq (p : H.Bounded x L) (g : H.Gap x a n) (lo : a ≤ i) (hi : i < a+n) :
    f.letter p i = (f.send n (p g) g.segment).val.word (i-a) :=
  Classical.choose_spec (f.exists_letter p i) g lo hi

theorem letter_hit (p : H.Bounded x L) (i : Int) :
    H.Hit x i ↔ (f.letter p i).src = K.vertex := by
  obtain ⟨a,n,g,lo,hi⟩ := H.cover x i
  rw [f.letter_eq p g lo hi, g.at_start lo hi]
  have h := (f.send n (p g) g.segment).property.gap.at_start
    (i := i-a) (by omega) (by omega)
  exact (show i = a ↔ i-a = 0 by omega).trans h.symm

noncomputable def act (p : H.Bounded x L) : Point B where
  word := f.letter p
  next i := by
    obtain ⟨a,n,g,lo,hi⟩ := H.cover x i
    rw [f.letter_eq p g lo hi, Point.next,show i-a+1 = i+1-a by omega]
    by_cases h : i+1 < a+n
    · rw [f.letter_eq p g (by omega : a ≤ i+1) h]
    · have eq : i+1 = a+n := by omega
      rw [eq,show a+↑n-a=(n:Int) by omega, (f.letter_hit p _).mp g.last]
      simpa only [Hit,Int.zero_add] using (f.send n (p g) g.segment).property.gap.last

theorem hit (p : H.Bounded x L) (i : Int) :
    H.Hit x i ↔ K.Hit (f.act p) i := f.letter_hit p i

theorem bounded (p : H.Bounded x L) : K.Bounded (f.act p) L :=
  fun {_ _} g => p (g.transfer (fun j => (f.hit p j).symm))

theorem gap (p : H.Bounded x L) (g : H.Gap x a n) :
    K.Gap (f.act p) a n := g.transfer (f.hit p)

theorem segment (p : H.Bounded x L) (g : H.Gap x a n) :
    (f.gap p g).segment = f.send n (p g) g.segment := by
  apply return_eq
  intro j lo hi
  rw [Gap.symbol _ _ lo hi]
  change f.letter p (a+j) = _
  rw [f.letter_eq p g (by omega : a ≤ a+j) (by omega),show a+j-a=j by omega]

theorem recover (b : K.Code H L)
    (left : ∀ n (h : n ≤ L) u, b.send n h (f.send n h u) = u) (p : H.Bounded x L) :
    b.act (f.bounded p) = x := by
  apply Point.ext
  funext i
  obtain ⟨a,n,g,lo,hi⟩ := H.cover x i
  change b.letter (f.bounded p) i = _
  rw [b.letter_eq (f.bounded p) (f.gap p g) lo hi,f.segment p g,left,
      g.symbol _ (by omega) (by omega),show a+(i-a)=i by omega]

theorem injective (inj : ∀ n (h : n ≤ L), Function.Injective (f.send n h))
    {p : H.Bounded x L} {q : H.Bounded y L} (eq : f.act p = f.act q) : x = y := by
  apply Point.ext
  funext i
  obtain ⟨a,n,g,lo,hi⟩ := H.cover x i
  have h : H.Gap y a n := g.transfer (by intro j; rw [f.hit p,f.hit q,eq])
  have same {z z' : Point B} (hz : K.Gap z a n) (hz' : K.Gap z' a n)
      (e : z = z') : hz.segment = hz'.segment := by subst z'; rfl
  have w := same (f.gap p g) (f.gap q h) eq
  rw [f.segment,f.segment] at w
  have u := inj n (p g) w
  have z := congrArg (fun v : H.Return n => v.val.word (i-a)) u
  change g.segment.val.word (i-a) = h.segment.val.word (i-a) at z
  rwa [g.symbol _ (by omega) (by omega),h.symbol _ (by omega) (by omega),
    show a+(i-a)=i by omega] at z

/-- The gap containing the center and both of its boundaries are visible
in a window of radius d. -/
theorem local_word (p : H.Bounded x L) (q : H.Bounded y L) (i j : Int)
    (agree : ∀ k : Int, -(d:Int) ≤ k → k ≤ d → x.word (i+k) = y.word (j+k)) :
    (f.act p).word i = (f.act q).word j := by
  obtain ⟨a,n,g,lo,hi⟩ := H.cover x i
  have len := g.bound
  have same (t : Int) (l : 0 ≤ t) (r : t ≤ n) :
      x.word (a+t) = y.word (j-i+a+t) := by
    have := agree (a+t-i) (by omega) (by omega)
    rwa [show i+(a+t-i)=a+t by omega,show j+(a+t-i)=j-i+a+t by omega] at this
  have h : H.Gap y (j-i+a) n := by
    refine ⟨g.pos,?_,?_,?_⟩
    · have := same 0 (by omega) (by omega)
      simp only [Int.add_zero] at this
      rw [Hit,←this]
      exact g.first
    · rw [Hit,←same _ (by omega) (by omega)]
      exact g.last
    · intro t l r
      have z := same (t-(j-i+a)) (by omega) (by omega)
      rw [show j-i+a+(t-(j-i+a))=t by omega] at z
      rw [Hit,←z]
      exact g.inside _ (by omega) (by omega)
  have he : g.segment = h.segment := by
    apply return_eq
    intro k l r
    rw [g.symbol _ l r,h.symbol _ l r]
    exact same k l (by omega)
  change f.letter p i = f.letter q j
  rw [f.letter_eq p g lo hi,f.letter_eq q h (by omega : j-i+a ≤ j) (by omega),
      he,show j-(j-i+a)=i-a by omega]

theorem period (p : H.Bounded x L) (per : x.shift n = x) :
    (f.act p).shift n = f.act p := by
  apply Point.ext
  funext i
  apply f.local_word p p (n+i) i
  intro k _ _
  rw [Int.add_assoc]
  exact congrArg (fun z : Point A => z.word (i+k)) per

end Code
end SFTDimension.Hub
