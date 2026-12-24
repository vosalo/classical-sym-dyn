import SFTDimension.LoopTracking

/-!
Two successive scales in the exact endpoint argument.

At the finer scale the vertices of a sampled path are rounded. Its
increments give a word W, with the same endpoint as the polynomial D.
At the coarser scale, contract the prefixes of D W⁻¹ through a common
substitution grid. Only unrounded paths need be continuous. The two
uses of small edge elimination are separated by a change of alphabet.
-/
namespace SFTDimension.RoundedMesh
open LayerSymbol LayerSymbol.Laws LoopShortening LoopTracking

variable {A G : Type} [Mul G] [One G] [Inv G] [Laws G]
  {C S : Control G} {ρ : A → G} {τ : Nat → A → G}
  {a b d : G} {B L n j k r : Nat} {P : A → Prop} {w : Word A}

theorem close_symm (h : Near C n a b) : Near C n b a := by
  have t := C.inv h
  rw [inv_mul,inv_inv] at t
  exact t

theorem close_add (h : Near C n a b) (g : Near C k b d) : Near C (n+k) a d := by
  have t := C.mul h g
  rw [assoc,←assoc b,right_inv,one_mul] at t
  exact t

theorem close_self (C : Control G) (a : G) : Near C 0 a a := by
  rw [Near,left_inv]
  exact C.one

/-- At each scale, membership in the deep integral group and a
uniform bound on the error are the only properties required of
rounding. The elimination lemma is used only at radius four. -/
structure Scale (C : Control G) (ρ : A → G) (P : A → Prop) (B : Nat) where
  deep : G → Prop
  grid : G → Prop
  unit : grid 1
  incl : ∀ {x}, grid x → deep x
  mul : ∀ {x y}, grid x → grid y → grid (x*y)
  inv : ∀ {x}, grid x → grid x⁻¹
  round : G → G
  fixed : ∀ {x}, grid x → round x = x
  inside : ∀ {x}, deep x → grid (round x)
  error : ∀ {x}, deep x → Near C 1 x (round x)
  eliminate : ∀ {x}, grid x → C.ball 4 x →
    ∃ word : Word A, word.length ≤ B ∧ (∀ t ∈ word, P t.1) ∧ read ρ word = x

namespace Scale
variable (F : Scale C ρ P B)

omit [Laws G] in
theorem one : F.round 1 = 1 := F.fixed F.unit

theorem join (x : F.deep a) (y : F.deep b) (p : Near C 2 a b) :
    ∃ v : Word A, v.length ≤ B ∧ (∀ t ∈ v, P t.1) ∧ F.round a * read ρ v = F.round b := by
  have h := close_add (close_add (close_symm (F.error x)) p) (F.error y)
  obtain ⟨v,l,g,e⟩ := F.eliminate (F.mul (F.inv (F.inside x)) (F.inside y)) h
  exact ⟨v,l,g,by rw [e,←assoc,right_inv,one_mul]⟩

/-- This assumption is only about the exact unrounded substitution.
For each fixed prefix a late grid suffices. -/
structure Shrink (S : Scale C ρ (fun _ => True) B) (P : A → Prop) where
  act : Nat → Nat → G → G
  unit : ∀ m i, act m i 1 = 1
  zero : ∀ m, 0 < m → ∀ x, S.grid x → act m 0 x = 1
  endAt : ∀ m, 0 < m → ∀ x, S.grid x → act m m x = x
  mul : ∀ m i, i ≤ m → ∀ x y, S.grid x → S.grid y →
    act m i (x*y) = act m i x * act m i y
  closed : ∀ m i, i ≤ m → ∀ x, S.grid x → S.deep (act m i x)
  slow : ∀ x, S.grid x → Late (fun m => ∀ i, i < m → Near C 1 (act m (i+1) x) (act m i x))
  letters : ∀ t : A × Bool, P t.1 → S.grid (letter ρ t)
  short : ∀ m i, i ≤ m → ∀ t : A × Bool, P t.1 → C.ball 1 (act m i (letter ρ t))

namespace Shrink
variable {F : Scale C ρ (fun _ => True) B} (H : F.Shrink P)
include H

omit [Laws G] in
theorem member (p : ∀ t ∈ w, P t.1) : F.grid (read ρ w) := by
  induction w with
  | nil => exact F.unit
  | cons a w ih =>
    exact F.mul (H.letters _ (p a List.mem_cons_self))
      (ih (fun t ht => p _ (List.mem_cons_of_mem _ ht)))

omit [Laws G] in
theorem prefixes (p : ∀ t ∈ w, P t.1) (i : Nat) : F.grid (read ρ (w.take i)) :=
  H.member (fun t h => p t (List.mem_of_mem_take h))

theorem step (p : ∀ t ∈ w, P t.1) {i m s : Nat} (hi : i < w.length) (hs : s ≤ m) :
    Near C 1 (H.act m s (read ρ (w.take i))) (H.act m s (read ρ (w.take (i+1)))) := by
  have ht := p _ (List.getElem_mem hi)
  have e : read ρ [w[i]] = letter ρ w[i] := by rw [LoopShortening.read,LoopShortening.read,mul_one]
  rw [Near,List.take_succ_eq_append_getElem hi,read_append,e,
    H.mul _ _ hs _ _ (H.prefixes p i) (H.letters _ ht),←assoc,left_inv,one_mul]
  exact H.short _ _ hs _ ht

theorem make (p : ∀ t ∈ w, P t.1) (e : read ρ w = 1) :
    ∃ m, Nonempty (Mesh ρ B m w) := by
  obtain ⟨s,hs⟩ := Late.finite (n:=w.length+1) (fun i _ => H.slow _ (H.prefixes p i))
  let m := s+1
  have pos : 0 < m := Nat.succ_pos _
  have g := hs m (Nat.le_succ s)
  let V := fun t i => F.round (H.act m t (read ρ (w.take i)))
  refine ⟨m,⟨⟨V,pos,?_,?_,?_,?_,?_,?_⟩⟩⟩
  · intro i _
    dsimp [V]
    rw [H.zero _ pos _ (H.prefixes p i),F.one]
  · intro i _
    dsimp [V]
    rw [H.endAt _ pos _ (H.prefixes p i),F.fixed (H.prefixes p i)]
  · intro t _
    change F.round (H.act m t 1) = 1
    rw [H.unit,F.one]
  · intro t _
    dsimp [V]
    rw [List.take_length,e,H.unit,F.one]
  · intro t _ lt i hi
    have le := Nat.le_of_lt lt
    have z := H.step p hi le
    obtain ⟨x,l,_,q⟩ := F.join (H.closed _ _ le _ (H.prefixes p i))
      (H.closed _ _ le _ (H.prefixes p (i+1))) (C.mono (by decide : 1 ≤ 2) z)
    exact ⟨x,l,q⟩
  · intro t lt i _ hi
    have y := close_add (g i (by omega) t lt) (H.step p hi (Nat.le_of_lt lt))
    obtain ⟨x,l,_,q⟩ := F.join (H.closed _ _ lt _ (H.prefixes p i))
      (H.closed _ _ (Nat.le_of_lt lt) _ (H.prefixes p (i+1))) y
    exact ⟨x,l,q⟩

end Shrink

/-- All prefix products equal the selected rounded vertices. This is
stronger than just bounding the individual increments. -/
theorem follow (target : Nat → G) (start : target 0 = 1)
    (deep : ∀ i, i ≤ n → F.deep (target i))
    (near : ∀ i, i < n → Near C 2 (target i) (target (i+1))) :
    ∃ l : List (Word A), l.length = n ∧
      (∀ v ∈ l, v.length ≤ B) ∧ (∀ t ∈ l.flatten, P t.1) ∧
      ∀ i, i ≤ n → read ρ (l.take i).flatten = F.round (target i) := by
  induction n with
  | zero =>
    refine ⟨[],rfl,by simp,by simp,?_⟩
    intro i hi
    rw [show i = 0 by omega,start,F.one]
    rfl
  | succ n ih =>
    obtain ⟨l,len,p,q,e⟩ := ih (fun i h => deep _ (by omega)) (fun i h => near _ (by omega))
    obtain ⟨v,u,r,j⟩ := F.join (deep n (by omega)) (deep _ (Nat.le_refl _)) (near n (by omega))
    refine ⟨l++[v],by simp [len],?_,?_,?_⟩
    · intro a ha
      rcases List.mem_append.mp ha with h|h
      · exact p a h
      · rwa [List.mem_singleton.mp h]
    · intro t h
      simp only [List.flatten_append,List.flatten_cons,List.flatten_nil,List.append_nil] at h
      exact (List.mem_append.mp h).elim (q t) (r t)
    · intro i hi
      by_cases it : i ≤ n
      · rw [List.take_append_of_le_length (by omega : i ≤ l.length),e i it]
      have h := e n (Nat.le_refl _)
      rw [List.take_of_length_le (by omega : l.length ≤ n)] at h
      rw [List.take_of_length_le (by simp [len]; omega : (l++[v]).length ≤ i),
        List.flatten_append,List.flatten_cons,List.flatten_nil,List.append_nil,read_append,h,j,
        show i = n+1 by omega]

end Scale

variable {T : Control G} {atom : G → Prop}

/-- Only the contraction of individual prefixes, rounding, small
increment elimination and local analytic estimates are input. There
is no assumed mesh, global factorization of the correction, or
chosen factorization of the sampled increments. -/
theorem track (F : Scale S ρ P L) (coarse : Scale T ρ (fun _ => True) B)
    (shrink : coarse.Shrink P) (hb : 0 < B)
    (p : Local C atom ρ τ B j k) (a : ∀ g, atom g → atom g⁻¹)
    (incl : ∀ x, S.ball 1 x → C.ball r x)
    (target : Nat → G) (start : target 0 = 1)
    (deep : ∀ i, i ≤ n → F.deep (target i))
    (near : ∀ i, i < n → Near S 2 (target i) (target (i+1)))
    (last : F.grid (target n))
    (D : Word A) (pd : ∀ t ∈ D, P t.1) (d : read ρ D = target n)
    (fixed : Late (fun N => cuts τ D N = read ρ D)) :
    ∃ X, Track C atom target n (1+k) (r+1+L*j) X (target n)⁻¹ := by
  obtain ⟨l,len,b,pw,q⟩ := F.follow target start deep near
  have endEq := q n (Nat.le_refl _)
  rw [List.take_of_length_le (Nat.le_of_eq len),F.fixed last] at endEq
  have z : ∀ t ∈ D ++ rev l.flatten, P t.1 := by
    intro t ht
    rcases List.mem_append.mp ht with h|h
    · exact pd t h
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp h)
      exact pw u hu
  obtain ⟨m,⟨M⟩⟩ := shrink.make z (by rw [read_append,read_rev,endEq,d,right_inv])
  have ht := exact_track (L:=L) (r:=r) p a D l M hb fixed
    (fun _ hi => b _ (List.getElem_mem hi)) target (by
      intro i hi
      have g : i ≤ n := by omega
      rw [q i g]
      exact incl _ (F.error (deep _ g)))
  obtain ⟨N,h⟩ := ht
  have fin := h N (Nat.le_refl _)
  rw [len,d] at fin
  exact ⟨_,fin⟩

end SFTDimension.RoundedMesh
