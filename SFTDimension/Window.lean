import SFTDimension.Partition
import SFTDimension.Steps

/-! A common presentation by adjoining neighboring observations. -/
namespace SFTDimension.Williams
open Classical
noncomputable section

variable {X Y : Type} {P Q : Part X}

private theorem finite_image (l : List Y) (p : Y → Prop) :
    ∃ L : List Y, L.Nodup ∧ ∀ y, y ∈ L ↔ y ∈ l ∧ p y := by
  induction l with
  | nil => exact ⟨[],by simp,by simp⟩
  | cons y l ih =>
    obtain ⟨L,h,e⟩ := ih
    by_cases b : p y ∧ y ∉ L
    · refine ⟨y::L,List.nodup_cons.mpr ⟨b.2,h⟩,fun z => ?_⟩
      by_cases yz : z = y
      · simp [yz,b.1]
      · simp [yz,e]
    · refine ⟨L,h,fun z => ?_⟩
      by_cases yz : z = y
      · subst z
        simp only [List.mem_cons, true_or, true_and]
        exact ⟨fun g => ((e _).mp g).2,fun g => byContradiction (fun u => b ⟨g,u⟩)⟩
      · simp [yz,e]

private theorem label_inj (l : List Y) (h : l.Nodup) {i j : Fin l.length}
    (eq : l.get i = l.get j) : i = j := by
  have pair : ∀ i j : Nat, ∀ hi : i < l.length, ∀ hj : j < l.length,
      i < j → l[i] ≠ l[j] := by
    intro i j hi hj lt
    exact (List.pairwise_iff_getElem.mp h) i j hi hj lt
  apply Fin.ext
  exact Nat.le_antisymm (Nat.le_of_not_gt (fun lt =>
    pair _ _ j.isLt i.isLt lt eq.symm)) (Nat.le_of_not_gt (fun lt =>
    pair _ _ i.isLt j.isLt lt eq))

theorem name_partition (f : X → Int → Y) (l : List Y) (all : ∀ x t, f x t ∈ l) :
    ∃ P : Part X, ∀ x y i j, P.obs x i = P.obs y j ↔ f x i = f y j := by
  obtain ⟨L,nd,e⟩ := finite_image l (fun y => ∃ x t, f x t = y)
  have pick (x : X) (t : Int) : ∃ i : Fin L.length, L.get i = f x t :=
    List.get_of_mem ((e _).mpr ⟨all x t,x,t,rfl⟩)
  let c := fun x t => (pick x t).choose
  have dec (x t) : L.get (c x t) = f x t := (pick x t).choose_spec
  have onto (i : Fin L.length) : ∃ x t, c x t = i := by
    obtain ⟨x,t,hx⟩ := ((e _).mp (List.get_mem L i)).2
    exact ⟨x,t,label_inj L nd ((dec x t).trans hx)⟩
  refine ⟨⟨L.length,c,onto⟩,fun x y i j => ?_⟩
  change c x i = c y j ↔ _
  rw [← dec x i,← dec y j]
  exact ⟨congrArg L.get,label_inj L nd⟩

theorem adjoin (P : Part X) {k : Nat} (f : X → Int → Fin k) (s : Int) :
    ∃ Q : Part X, Split P Q f s := by
  let l := (List.finRange P.size).flatMap (fun i => (List.finRange k).map (fun j => (i,j)))
  obtain ⟨Q,h⟩ := name_partition (fun x i => (P.obs x i, f x (i+s))) l (by
    intro x t
    exact List.mem_flatMap.mpr ⟨_,List.mem_finRange (P.obs x t),
      List.mem_map.mpr ⟨_,List.mem_finRange (f x (t+s)),rfl⟩⟩)
  exact ⟨Q,fun x y i j => (h x y i j).trans (by simp only [Prod.mk.injEq])⟩


theorem Split.markov {f : X → Int → Y} {s : Int} (hs : s = 1 ∨ s = -1)
    (mp : P.Markov) (kf : Known P f) (h : Split P Q f s) : Q.Markov := by
  intro x y i j eq
  obtain ⟨mid,near⟩ := (h x y i j).mp eq
  obtain ⟨z,left,right⟩ := mp x y i j mid
  refine ⟨z,fun t ht => (h _ _ _ _).mpr ⟨left t ht,?_⟩,
            fun t ht => (h _ _ _ _).mpr ⟨right t ht,?_⟩⟩
  · rw [Int.add_assoc]
    by_cases c : t+s ≤ 0
    · exact kf _ _ _ _ (left _ c)
    · have : t = 0 := by omega
      subst t
      simp only [Int.zero_add]
      exact (kf _ _ _ _ (right s (by omega))).trans near.symm
  · rw [Int.add_assoc]
    by_cases c : 0 ≤ t+s
    · exact kf _ _ _ _ (right _ c)
    · have : t = 0 := by omega
      subst t
      simp only [Int.zero_add]
      exact (kf _ _ _ _ (left s (by omega))).trans near

/-- The state consists of the central P name and the Q window.
Conventionally Q is a coarser observable than P. -/
def Window (P Q R : Part X) (r : Nat) : Prop :=
  ∀ x y i j, R.obs x i = R.obs y j ↔ P.obs x i = P.obs y j ∧
    ∀ t : Int, -(r:Int) ≤ t → t ≤ r → Q.obs x (i+t) = Q.obs y (j+t)

/-- The one-step matrix calculation is used in each direction. -/
def SplitRule (X : Type) : Prop :=
  ∀ {k : Nat} {P Q : Part X} {f : X → Int → Fin k} {s : Int},
    s = 1 ∨ s = -1 → P.Markov → Known P f → Split P Q f s → Steps P.mat Q.mat 1

theorem refine_window (rule : SplitRule X) (mp : P.Markov) (kn : Known P Q.obs) (r : Nat) :
    ∃ R : Part X, R.Markov ∧ Steps P.mat R.mat (2*r) ∧ Window P Q R r := by
  induction r with
  | zero =>
    refine ⟨P,mp,.refl _,fun x y i j => ⟨fun h => ⟨h,?_⟩,fun h => h.1⟩⟩
    intro t l u
    have : t = 0 := by omega
    subst t
    simpa using kn x y i j h
  | succ r ih =>
    obtain ⟨R,mr,sr,w⟩ := ih
    let past := fun x (i : Int) => Q.obs x (i + -(r:Int))
    let future := fun x (i : Int) => Q.obs x (i + r)
    have kp : Known R past :=
      fun x y i j h => ((w _ _ _ _).mp h).2 _ (by omega) (by omega)
    obtain ⟨L,sl⟩ := adjoin R past (-1)
    have ml := Split.markov (.inr rfl) mr kp sl
    have kl : Known L future := fun x y i j h =>
      ((w _ _ _ _).mp ((sl _ _ _ _).mp h).1).2 _ (by omega) (by omega)
    obtain ⟨D,sd⟩ := adjoin L future 1
    rw [show 2*(r+1)=2*r+1+1 by omega]
    refine ⟨D,Split.markov (.inl rfl) ml kl sd,
      (sr.trans (rule (.inr rfl) mr kp sl)).trans (rule (.inl rfl) ml kl sd),?_⟩
    intro x y i j
    rw [sd,sl,w]
    unfold past future
    constructor
    · rintro ⟨⟨⟨e,inside⟩,l⟩,u⟩
      refine ⟨e,fun t lo hi => ?_⟩
      by_cases a : t < -(r:Int)
      · rwa [show i+t = i + -1 + -(r:Int) by omega,show j+t = j + -1 + -(r:Int) by omega]
      by_cases b : (r:Int) < t
      · rwa [show i+t = i + 1 + r by omega,show j+t = j + 1 + r by omega]
      exact inside t (by omega) (by omega)
    · rintro ⟨e,inside⟩
      refine ⟨⟨⟨e,fun t lo hi => inside _ (by omega) (by omega)⟩,?_⟩,?_⟩
      · rw [Int.add_assoc,Int.add_assoc]
        exact inside _ (by omega) (by omega)
      · rw [Int.add_assoc,Int.add_assoc]
        exact inside _ (by omega) (by omega)


def Reads (P Q : Part X) (r : Nat) : Prop :=
  ∀ x y i j, (∀ t : Int, -(r:Int) ≤ t → t ≤ r → P.obs x (i+t) = P.obs y (j+t)) →
      Q.obs x i = Q.obs y j

theorem rename (rule : SplitRule X) (mp : P.Markov)
    (e : ∀ x y i j, Q.obs x i = Q.obs y j ↔ P.obs x i = P.obs y j) :
    Steps P.mat Q.mat 1 := by
  let f : X → Int → Fin 1 := fun _ _ => 0
  exact rule (f:=f) (s:=1) (.inl rfl) mp (fun _ _ _ _ _ => rfl)
    (fun x y i j => (e x y i j).trans ⟨fun h => ⟨h,rfl⟩,fun h => h.1⟩)

/-- The P window of radius m reads the central Q name. The Q window
of radius m+n reads the entire P window. Adjoining this second window
to the first changes nothing beyond a renaming of states. -/
theorem common (rule : SplitRule X) {m n : Nat} (mp : P.Markov) (mq : Q.Markov)
    (forward : Reads P Q m) (backward : Reads Q P n) : Steps P.mat Q.mat (6*m+4*n+1) := by
  obtain ⟨R,mr,sr,wr⟩ := refine_window rule mp (Q:=P) (fun _ _ _ _ h => h) m
  have kr : Known R Q.obs := fun x y i j h => forward x y i j ((wr x y i j).mp h).2
  obtain ⟨S,_,ss,ws⟩ := refine_window rule mq (Q:=Q) (fun _ _ _ _ h => h) (m+n)
  obtain ⟨D,md,sd,wd⟩ := refine_window rule mr kr (m+n)
  rw [show 6*m+4*n+1=2*m+2*(m+n)+1+2*(m+n) by omega]
  refine ((sr.trans sd).trans (rename (Q:=S) rule md ?_)).trans ss.symm
  intro x y i j
  rw [ws,wd,wr]
  constructor
  · rintro ⟨_,u⟩
    refine ⟨⟨backward x y i j (fun t l h => u t (by omega) (by omega)),?_⟩,u⟩
    intro t l h
    apply backward
    intro k lo hi
    rw [Int.add_assoc,Int.add_assoc]
    exact u _ (by omega) (by omega)
  · rintro ⟨_,u⟩
    exact ⟨by simpa using u 0 (by omega) (by omega),u⟩

end
end SFTDimension.Williams

