import SFTDimension.PrefixBufferedMesh
import SFTDimension.RoundedMesh

/-! Prefix-controlled rounded scales.  The width and the number of
roots may both vary; the only quantitative parameter used in mesh
tracking is the uniform prefix radius of a local elimination. -/
namespace SFTDimension.PrefixRoundedMesh
open LayerSymbol LayerSymbol.Laws LoopTracking LoopShortening
open PrefixBufferedMesh
open RoundedMesh (close_symm close_add close_self)
variable {A G : Type} [Mul G] [One G] [Inv G] [Laws G]
  {S T C : Control G} {atom : G→Prop} {ρ : A→G} {τ : Nat→A→G}
  {P : A→Prop} {k n r j : Nat}
  {w : Word A} {a b : G}
set_option linter.unusedVariables false

structure Scale (S C : Control G) (atom : G→Prop) (ρ : A→G) (τ : Nat→A→G)
    (P : A→Prop) (k : Nat) where
  deep : G→Prop
  grid : G→Prop
  unit : grid 1
  incl : ∀{x},grid x→deep x
  mul : ∀{x y},grid x→grid y→grid (x*y)
  inv : ∀{x},grid x→grid x⁻¹
  round : G→G
  fixed : ∀{x},grid x→round x=x
  inside : ∀{x},deep x→grid (round x)
  error : ∀{x},deep x→Near S 1 x (round x)
  eliminate : ∀{x},grid x→S.ball 4 x→
    ∃ word : Word A,Edge C atom τ k word ∧ (∀ t∈word,P t.1) ∧ read ρ word=x

namespace Scale
variable (F : Scale S C atom ρ τ P k)

omit [Laws G] in
theorem one : F.round 1=1 := F.fixed F.unit

theorem join (x : F.deep a) (y : F.deep b) (p : Near S 2 a b) :
    ∃ v : Word A,Edge C atom τ k v ∧ (∀ t∈v,P t.1) ∧ F.round a*read ρ v=F.round b := by
  have h := close_add (close_add (close_symm (F.error x)) p) (F.error y)
  obtain ⟨v,l,g,e⟩ := F.eliminate (F.mul (F.inv (F.inside x)) (F.inside y)) h
  exact ⟨v,l,g,by rw [e,←assoc,right_inv,one_mul]⟩

structure Shrink (S : Scale T C atom ρ τ (fun _=>True) k) (P : A→Prop) where
  act : Nat→Nat→G→G
  unit : ∀m i,act m i 1=1
  zero : ∀m,0<m→∀x,S.grid x→act m 0 x=1
  endAt : ∀m,0<m→∀x,S.grid x→act m m x=x
  mul : ∀m i,i≤m→∀x y,S.grid x→S.grid y→act m i (x*y)=act m i x*act m i y
  closed : ∀m i,i≤m→∀x,S.grid x→S.deep (act m i x)
  slow : ∀x,S.grid x→Late (fun m=>∀i,i<m→Near T 1 (act m (i+1) x) (act m i x))
  letters : ∀t : A×Bool,P t.1→S.grid (letter ρ t)
  short : ∀m i,i≤m→∀t : A×Bool,P t.1→T.ball 1 (act m i (letter ρ t))
  topEdge : ∀t : A×Bool,P t.1→Edge C atom τ k [t]

namespace Shrink
variable {F : Scale T C atom ρ τ (fun _=>True) k} (H : F.Shrink P)
include H

omit [Laws G] in
theorem member (p : ∀t∈w,P t.1) : F.grid (read ρ w) := by
  induction w with
  | nil => exact F.unit
  | cons a w ih =>
    exact F.mul (H.letters _ (p a List.mem_cons_self))
      (ih (fun t ht=>p _ (List.mem_cons_of_mem _ ht)))

omit [Laws G] in
theorem prefixes (p : ∀t∈w,P t.1) (i : Nat) : F.grid (read ρ (w.take i)) :=
  H.member (fun t h=>p t (List.mem_of_mem_take h))

theorem step (p : ∀t∈w,P t.1) {i m s : Nat} (hi : i<w.length) (hs : s≤m) :
    Near T 1 (H.act m s (read ρ (w.take i))) (H.act m s (read ρ (w.take (i+1)))) := by
  have ht := p _ (List.getElem_mem hi)
  have e : read ρ [w[i]]=letter ρ w[i] := by rw [LoopShortening.read,LoopShortening.read,mul_one]
  rw [Near,List.take_succ_eq_append_getElem hi,read_append,e,
    H.mul _ _ hs _ _ (H.prefixes p i) (H.letters _ ht),←assoc,left_inv,one_mul]
  exact H.short _ _ hs _ ht

theorem make (p : ∀t∈w,P t.1) (e : read ρ w=1) :
    ∃ m,Nonempty (Mesh C atom ρ τ k m w) := by
  obtain ⟨s,hs⟩ := Late.finite (n:=w.length+1) (fun i _=>H.slow _ (H.prefixes p i))
  let m := s+1
  have pos : 0<m := Nat.succ_pos _
  have g := hs m (Nat.le_succ s)
  let V := fun t i=>F.round (H.act m t (read ρ (w.take i)))
  refine ⟨m,⟨⟨V,pos,?_,?_,?_,?_,?_,?_,?_⟩⟩⟩
  · intro i _
    dsimp [V]
    rw [H.zero _ pos _ (H.prefixes p i),F.one]
  · intro i _
    dsimp [V]
    rw [H.endAt _ pos _ (H.prefixes p i),F.fixed (H.prefixes p i)]
  · intro t _
    change F.round (H.act m t 1)=1
    rw [H.unit,F.one]
  · intro t _
    dsimp [V]
    rw [List.take_length,e,H.unit,F.one]
  · intro t _ lt i hi
    have le := Nat.le_of_lt lt
    have z := H.step p hi le
    obtain ⟨x,l,_,q⟩ := F.join (H.closed _ _ le _ (H.prefixes p i))
      (H.closed _ _ le _ (H.prefixes p (i+1))) (T.mono (by decide : 1≤2) z)
    exact ⟨x,l,q⟩
  · intro t lt i _ hi
    have y := close_add (g i (by omega) t lt) (H.step p hi (Nat.le_of_lt lt))
    obtain ⟨x,l,_,q⟩ := F.join (H.closed _ _ lt _ (H.prefixes p i))
      (H.closed _ _ (Nat.le_of_lt lt) _ (H.prefixes p (i+1))) y
    exact ⟨x,l,q⟩
  · intro i hi
    rw [single,List.getElem?_eq_getElem hi]
    exact H.topEdge _ (p _ (List.getElem_mem hi))

end Shrink

theorem follow (target : Nat→G) (start : target 0=1)
    (deep : ∀ i,i≤n→F.deep (target i))
    (near : ∀ i,i<n→Near S 2 (target i) (target (i+1))) :
    ∃ l : List (Word A),l.length=n ∧ (∀ v∈l,Edge C atom τ k v) ∧
      (∀ t∈l.flatten,P t.1) ∧
      ∀ i,i≤n→read ρ (l.take i).flatten=F.round (target i) := by
  induction n with
  | zero =>
    refine ⟨[],rfl,by simp,by simp,?_⟩
    intro i hi
    rw [show i=0 by omega,start,F.one]
    rfl
  | succ n ih =>
    obtain ⟨l,len,p,q,e⟩ := ih (fun i h=>deep _ (by omega)) (fun i h=>near _ (by omega))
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
      by_cases it : i≤n
      · rw [List.take_append_of_le_length (by omega : i≤l.length)]
        exact e i it
      · have x := e n (Nat.le_refl _)
        rw [List.take_of_length_le (Nat.le_of_eq len)] at x
        rw [List.take_of_length_le (by simp [len]; omega : (l++[v]).length≤i),
          List.flatten_append,List.flatten_cons,List.flatten_nil,List.append_nil,read_append,x,j,
          show i=n+1 by omega]

end Scale

theorem track (F : Scale S C atom ρ τ P k) (coarse : Scale T C atom ρ τ (fun _=>True) k)
    (shrink : coarse.Shrink P)
    (conv : ∀ a,C.lim (fun N=>τ N a) (ρ a))
    (comm : ∀p v : Word A,read ρ v=1→
      Late (fun N=>Walk atom (C.ball j) 1 (LayerSymbol.bracket (cuts τ p N) (cuts τ v N))))
    (a : ∀g,atom g→atom g⁻¹) (incl : ∀ x,S.ball 1 x→C.ball r x)
    (target : Nat→G) (start : target 0=1)
    (deep : ∀ i,i≤n→F.deep (target i))
    (near : ∀ i,i<n→Near S 2 (target i) (target (i+1)))
    (last : F.grid (target n))
    (D : Word A) (pd : ∀t∈D,P t.1) (d : read ρ D=target n)
    (fixed : Late (fun N=>cuts τ D N=read ρ D)) :
    ∃ X,Track C atom target n (max (1+(k+k+(k+k))) (1+j)) (r+1+k) X (target n)⁻¹ := by
  obtain ⟨l,len,b,pw,q⟩ := F.follow target start deep near
  have endEq := q n (Nat.le_refl _)
  rw [List.take_of_length_le (Nat.le_of_eq len),F.fixed last] at endEq
  have z : ∀t∈D++rev l.flatten,P t.1 := by
    intro t ht
    rcases List.mem_append.mp ht with h|h
    · exact pd t h
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp h)
      exact pw u hu
  obtain ⟨m,⟨M⟩⟩ := shrink.make z (by rw [read_append,read_rev,endEq,d,right_inv])
  have ht := PrefixBufferedMesh.exact_track (r:=r) conv comm a D l M fixed
    (fun _ hi=>(b _ (List.getElem_mem hi)).1) target (by
      intro i hi
      have g : i≤n := by omega
      rw [q i g]
      exact incl _ (F.error (deep _ g)))
  obtain ⟨N,h⟩ := ht
  have fin := h N (Nat.le_refl _)
  rw [len,d] at fin
  exact ⟨_,fin⟩

#print axioms track
end SFTDimension.PrefixRoundedMesh
