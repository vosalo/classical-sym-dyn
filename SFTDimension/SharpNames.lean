import SFTDimension.PeriodNames
import SFTDimension.WindowSeparation
import SFTDimension.Little

/-!
Sharpness of the one-period test, even for embeddings of the full
three-shift in the full five-shift. Two special input words, each
with middle symbol 2, have uniformly 0 and uniformly 1 off the center.
Each special middle symbol is marked 3 in the first embedding. The
second embedding marks them 3 and 4 respectively. Forgetting the
marks gives a common one-symbol left inverse.
-/
namespace SFTDimension.SharpNames
open Bipartite RenameSG TranspositionGraph PeriodNames
noncomputable section
open Classical

abbrev X := Little.full 3
abbrev Y := Little.full 5
variable {m n : Nat}

def xletter (a : Fin 3) : Arrow X := ⟨0,0,a⟩
def yletter (a : Fin 5) : Arrow Y := ⟨0,0,a⟩

theorem input_lt (e : Arrow X) : e.copy.val < 3 := by
  have i : e.src = 0 := by omega
  have j : e.dst = 0 := by omega
  exact Nat.lt_of_lt_of_eq e.copy.isLt (by rw [i,j]; rfl)

def plain (e : Arrow X) : Arrow Y :=
  yletter ⟨e.copy.val,Nat.lt_trans (input_lt e) (by omega)⟩

def erase (e : Arrow Y) : Arrow X :=
  xletter ⟨min e.copy.val 2,by omega⟩

theorem plain_lt (e : Arrow X) : (plain e).copy.val < 3 := input_lt e

theorem erase_plain (e : Arrow X) : erase (plain e) = e := by
  obtain ⟨i,j,k⟩ := e
  have a : i = 0 := by omega
  have b : j = 0 := by omega
  subst i
  subst j
  have hk : k.val < 3 := k.isLt
  have he : (⟨min k.val 2,by omega⟩ : Fin 3) = k := Fin.ext (by simp; omega)
  exact congrArg xletter he

def mark (m : Nat) (a : Fin 3) (x : Point X) (i : Int) : Prop :=
  x.word i = xletter 2 ∧
  ∀ k : Int, -(m:Int) ≤ k → k ≤ m → k ≠ 0 → x.word (i+k) = xletter a

theorem mark_iff {x y : Point X} {i j : Int} (a : Fin 3)
    (h : ∀ k : Int, -(m:Int) ≤ k → k ≤ m → x.word (i+k) = y.word (j+k)) :
    mark m a x i ↔ mark m a y j := by
  have zero : x.word i = y.word j := by simpa using h 0 (by omega) (by omega)
  unfold mark
  rw [zero]
  exact and_congr_right fun _ => ⟨fun p k l r hk => (h k l r).symm.trans (p k l r hk),
    fun p k l r hk => (h k l r).trans (p k l r hk)⟩

def writeMark (m : Nat) (b : Fin 5) (x : Point X) : Point Y where
  word i := if mark m 0 x i then yletter 3 else
            if mark m 1 x i then yletter b else plain (x.word i)
  next _ := Subsingleton.elim _ _

theorem local_write (m : Nat) (b : Fin 5) : Local m (writeMark m b) := by
  intro x y i j h
  have zero : x.word i = y.word j := by simpa using h 0 (by omega) (by omega)
  simp only [writeMark,mark_iff 0 h,mark_iff 1 h,zero]

theorem unmark {b : Fin 5} (hb : b = 3 ∨ b = 4) (x : Point X) (i : Int) :
    erase ((writeMark m b x).word i) = x.word i := by
  simp only [writeMark]
  split
  next h => rw [h.1]; rfl
  next =>
    split
    next h => rw [h.1]; rcases hb with rfl | rfl <;> rfl
    next => exact erase_plain _

theorem embedding {b : Fin 5} (hb : b = 3 ∨ b = 4) :
    Function.Injective (writeMark m b) := by
  intro x y e
  apply Point.ext
  funext i
  rw [← unmark (m:=m) hb x i,e,unmark hb]

def sample (a : Fin 3) : Point X where
  word k := if k = 0 then xletter 2 else xletter a
  next _ := Subsingleton.elim _ _

theorem center (a : Fin 3) : mark m a (sample a) 0 :=
  ⟨by simp [sample],fun k _ _ hk => by simp [sample,hk]⟩

theorem second (hm : 0 < m) : ¬ mark m 0 (sample 1) 0 := by
  intro h
  have he := h.2 1 (by omega) (by omega) (by omega)
  exact (by decide : xletter 1 ≠ xletter 0) (by simpa [sample] using he)

theorem no_common (hm : 0 < m) : ¬ Common (writeMark m 3) (writeMark m 4) := by
  rintro ⟨g,h⟩
  have e (a : Fin 3) : g.p.act ((writeMark m 3 (sample a)).word 0) =
      (writeMark m 4 (sample a)).word 0 :=
    congrArg (fun z : Point Y => z.word 0) (h (sample a))
  have p := e 0
  have q := e 1
  simp only [writeMark,if_pos (center (m:=m) 0)] at p
  simp only [writeMark,if_neg (second hm),if_pos (center (m:=m) 1)] at q
  exact (by decide : yletter 3 ≠ yletter 4) (p.symm.trans q)

def exchange : Relabel Y :=
  let t := swap (yletter 3) (yletter 4) rfl rfl
  ⟨⟨t.edge,t.edge,t.twice,t.twice⟩,t.src,t.dst⟩

theorem exchange_plain (e : Arrow X) : exchange.p.act (plain e) = plain e := by
  have lt := plain_lt e
  have ne3 : plain e ≠ yletter 3 := by
    intro he
    rw [he] at lt
    exact (by decide : ¬ (yletter 3).copy.val < 3) lt
  have ne4 : plain e ≠ yletter 4 := by
    intro he
    rw [he] at lt
    exact (by decide : ¬ (yletter 4).copy.val < 3) lt
  simp only [exchange,swap,if_neg ne3,if_neg ne4]

theorem shorter (hm : 0 < m) (hn : 0 < n) (small : n < 2*(2*m+1))
    (x : Point X) (per : x.shift (n:Int) = x) :
    ∃ g : Relabel Y, (code g).act (writeMark m 3 x) = writeMark m 4 x := by
  by_cases seen : ∃ i, mark m 0 x i
  · obtain ⟨i,p⟩ := seen
    have none (j : Int) : ¬ mark m 1 x j := by
      intro q
      apply WindowSeparation.apart hm hn small x per i j (xletter 0) p.2
      intro k lo hi
      by_cases h : k = 0
      · rw [h,Int.add_zero,q.1]
        decide
      · rw [q.2 k lo hi h]
        decide
    refine ⟨⟨⟨id,id,fun _ => rfl,fun _ => rfl⟩,fun _ => rfl,fun _ => rfl⟩,?_⟩
    apply Point.ext
    funext j
    change (writeMark m 3 x).word j = _
    simp only [writeMark,if_neg (none j)]
  · refine ⟨exchange,?_⟩
    apply Point.ext
    funext j
    change exchange.p.act ((writeMark m 3 x).word j) = _
    have no : ¬ mark m 0 x j := fun h => seen ⟨j,h⟩
    simp only [writeMark,if_neg no]
    split
    · rfl
    · exact exchange_plain _

/-- All smaller periods together fail to detect the conflict, even with
two injective maps and fixed alphabet sizes. -/
theorem sharp (hm : 0 < m) :
    ∃ F G : Point X → Point Y, Local m F ∧ Local m G ∧ Function.Injective F ∧
      Function.Injective G ∧ ¬ Common F G ∧
      ∀ n : Nat, 0 < n → n < 2*(2*m+1) → ∀ x : Point X, x.shift (n:Int) = x →
        ∃ g : Relabel Y, (code g).act (F x) = G x :=
  ⟨writeMark m 3,writeMark m 4,local_write _ _,local_write _ _,
    embedding (.inl rfl),embedding (.inr rfl),no_common hm,fun _ => shorter hm⟩

end
end SFTDimension.SharpNames
