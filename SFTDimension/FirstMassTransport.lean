import SFTDimension.MarkedBorderMass

/-! First-return mass is invariant under the actual positive row
expansions that never remove a hub visit. Expand each named bundle back
to its constituent word. Parsing is injective, preserves duration
exactly, and cannot introduce an internal hub cut. This proves the
needed inequality directly at the level of named finite words without
using any correspondence with periodic tilings. -/
namespace SFTDimension.ReturnPathMass
open Rectangle
variable {d : Nat} {A : Counts d} {o u : Fin d}

def Until (o : Fin d) (u : Fin d) : List (Letter A)→Prop
  | [] => u=o
  | a::w => u≠o ∧ a.edge.src=u ∧ Until o a.edge.dst w

def Return (o : Fin d) : List (Letter A)→Prop
  | [] => False
  | a::w => a.edge.src=o ∧ Until o a.edge.dst w

theorem Until.walk {w : List (Letter A)} (h : Until o u w) : Walk u o w := by
  induction w generalizing u with
  | nil => exact h
  | cons a w ih => exact ⟨h.2.1,ih h.2.2⟩

theorem Until.of_parts {l : List (Letter A)} {y : Letter A}
    (walk : Walk u o (l++[y]))
    (noHub : ∀ a∈l,a.edge.src≠o ∧ a.edge.dst≠o) (ys : y.edge.src≠o) :
    Until o u (l++[y]) := by
  induction l generalizing u with
  | nil =>
    change y.edge.src=u ∧ y.edge.dst=o at walk
    exact ⟨fun eq=>ys (walk.1.trans eq),walk.1,walk.2⟩
  | cons a l ih =>
    have as := (noHub a (by simp)).1
    have ws : a.edge.src=u ∧ Walk a.edge.dst o (l++[y]) := walk
    exact ⟨fun eq=>as (ws.1.trans eq),ws.1,
      ih ws.2 (fun b hb=>noHub b (by simp [hb]))⟩

theorem Until.to_parts {w : List (Letter A)} (h : Until o u w) (ne : u≠o) :
    ∃ (l : List (Letter A)) (y : Letter A), w=l++[y] ∧
      (∀ a∈l,a.edge.src≠o ∧ a.edge.dst≠o) ∧ y.edge.src≠o := by
  induction w generalizing u with
  | nil => exact False.elim (ne h)
  | cons a w ih =>
    by_cases empty : w=[]
    · subst w
      exact ⟨[],a,rfl,by simp,fun eq=>ne (h.2.1.symm.trans eq)⟩
    · have ad : a.edge.dst≠o := by
        cases w with
        | nil => exact False.elim (empty rfl)
        | cons b w => exact h.2.2.1
      obtain ⟨l,y,shape,m,ys⟩ := ih h.2.2 ad
      refine ⟨a::l,y,by rw [shape];rfl,?_,ys⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl|hb
      · exact ⟨fun eq=>ne (h.2.1.symm.trans eq),ad⟩
      · exact m b hb

theorem first_iff_return {w : List (Letter A)} : FirstOrLoop o w ↔ Return o w := by
  constructor
  · intro h
    rcases h with f | ⟨a,rfl,src,dst⟩
    · obtain ⟨_,walk,x,y,l,z,c,xs,ys⟩ := f
      subst w
      exact ⟨walk.1,Until.of_parts walk.2 c ys⟩
    · exact ⟨src,dst⟩
  · intro q
    cases w with
    | nil => exact False.elim q
    | cons a w =>
      by_cases empty : w=[]
      · subst w
        exact Or.inr ⟨a,rfl,q.1,q.2⟩
      · have ad : a.edge.dst≠o := by
          cases w with
          | nil => exact False.elim (empty rfl)
          | cons b w => exact q.2.1
        obtain ⟨l,y,z,m,ys⟩ := q.2.to_parts ad
        exact Or.inl ⟨by simp,⟨q.1,q.2.walk⟩,a,y,l,
          congrArg (List.cons a) z,m,ad,ys⟩

variable (c : Letter A)

def bundleWord : Bundle c→List (Letter A)
  | .single x _ => [x]
  | .pair y _ => [c,y]

def expandWord (w : List (Letter (changed c))) : List (Letter A) :=
  w.flatMap (fun x=>bundleWord c (decode c x))

theorem bundleWord_length (b : Bundle c) :
    length (bundleWord c b)=b.edge.extra+1 := by
  cases b <;> simp [bundleWord,length,Bundle.edge] <;> omega

theorem expandWord_length (w : List (Letter (changed c))) :
    length (expandWord c w)=length w := by
  induction w with
  | nil => rfl
  | cons z w ih =>
    unfold expandWord at *
    rw [List.flatMap_cons,length_append,bundleWord_length,decode_edge,ih]
    rfl

theorem bundleWord_prefix_inj (b b' : Bundle c) (u v : List (Letter A))
    (eq : bundleWord c b ++ u=bundleWord c b' ++ v) :
    b=b' ∧ u=v := by
  cases b with
  | single x ne =>
    cases b' with
    | single x' ne' => simp [bundleWord] at eq; obtain ⟨rfl,rfl⟩ := eq; exact ⟨rfl,rfl⟩
    | pair y link =>
      simp [bundleWord] at eq
      exact False.elim (ne eq.1)
  | pair y link =>
    cases b' with
    | single x ne =>
      simp [bundleWord] at eq
      exact False.elim (ne eq.1.symm)
    | pair y' link' => simp [bundleWord] at eq; obtain ⟨rfl,rfl⟩ := eq; exact ⟨rfl,rfl⟩

theorem expandWord_injective (good : Good A) : Function.Injective (expandWord c) := by
  intro u v eq
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons z v =>
      unfold expandWord at eq
      rw [List.flatMap_cons] at eq
      cases h : decode c z <;> simp [h,bundleWord] at eq
  | cons z u ih =>
    cases v with
    | nil =>
      unfold expandWord at eq
      rw [List.flatMap_cons] at eq
      cases h : decode c z <;> simp [h,bundleWord] at eq
    | cons z' v =>
      have e : bundleWord c (decode c z) ++ expandWord c u =
          bundleWord c (decode c z') ++ expandWord c v := eq
      obtain ⟨a,b⟩ := bundleWord_prefix_inj c _ _ _ _ e
      have zz := congrArg (encode good) a
      rw [encode_decode good,encode_decode good] at zz
      rw [zz,ih b]

theorem until_bundle (notHub : c.edge.dst≠o) {b : Bundle c} {w : List (Letter A)}
    (src : b.edge.src=u) (us : u≠o) (tail : Until o b.edge.dst w) :
    Until o u (bundleWord c b ++ w) := by
  cases b with
  | single x ne => exact ⟨us,src,tail⟩
  | pair y link =>
    exact ⟨us,src,notHub,link.symm,tail⟩

theorem Until.expand (notHub : c.edge.dst≠o) {w : List (Letter (changed c))}
    (h : Until o u w) : Until o u (expandWord c w) := by
  induction w generalizing u with
  | nil => exact h
  | cons z w ih =>
    let b := decode c z
    have es : b.edge = z.edge := decode_edge c z
    apply until_bundle c notHub (b:=b) (w:=expandWord c w)
    · rw [es]; exact h.2.1
    · exact h.1
    · rw [es]; exact ih h.2.2

theorem Return.expand (notHub : c.edge.dst≠o) {w : List (Letter (changed c))}
    (h : Return o w) : Return o (expandWord c w) := by
  cases w with
  | nil => exact False.elim h
  | cons z w =>
    have tail := Until.expand c notHub h.2
    have es := decode_edge c z
    unfold expandWord
    rw [List.flatMap_cons]
    cases b : decode c z with
    | single x ne =>
      rw [b] at es
      change x.edge=z.edge at es
      exact ⟨by rw [es]; exact h.1,by rw [es]; exact tail⟩
    | pair y link =>
      rw [b] at es
      have src : c.edge.src=z.edge.src := by simpa [Bundle.edge] using congrArg (fun e : Edge d=>e.src) es
      have dst : y.edge.dst=z.edge.dst := by simpa [Bundle.edge] using congrArg (fun e : Edge d=>e.dst) es
      exact ⟨src.trans h.1,notHub,link.symm,by rw [dst]; exact tail⟩

end SFTDimension.ReturnPathMass

namespace SFTDimension.ReturnPathMass
open Rectangle Lean.Grind Semiring Std AnalyticMatrix
variable {d : Nat} {A B : Counts d} {o : Fin d}
variable {K : Type} [CommRing K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {s M : K}
set_option linter.unusedSectionVars false

theorem FullFirstMassBound.changed (ret : FullFirstMassBound A o s M)
    (good : Good A) (c : Letter A) (notHub : c.edge.dst≠o) :
    FullFirstMassBound (changed c) o s M := by
  intro R nd h
  have nd' : (R.map (expandWord c)).Nodup :=
    List.pairwise_map.mpr (nd.imp (fun ne eq=>ne (expandWord_injective c good eq)))
  have fst : ∀ w∈R.map (expandWord c),FirstOrLoop o w := by
    intro w hw
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
    exact first_iff_return.mpr (Return.expand c notHub (first_iff_return.mp (h _ hv)))
  have bound := ret _ nd' fst
  rw [List.map_map] at bound
  simpa only [Function.comp_def,expandWord_length] using bound

/-- A finite selected positive route that never removes the hub
preserves the full named mass bound. No numerical SFT enumeration
or hypothesis about the other shift enters this argument. -/
theorem FullFirstMassBound.route {ok : Edge d→Prop}
    (ret : FullFirstMassBound A o s M) (r : RestrictedDrain.Route ok A B)
    (hub : ∀ i,ok i→i.dst≠o) : FullFirstMassBound B o s M := by
  apply r.invariant (Q:=fun X=>FullFirstMassBound X o s M) ret
  intro X i good a ne pos bound
  let c : Letter X := ⟨i,0,pos⟩
  exact bound.changed good c (hub i a)

#print axioms first_iff_return
#print axioms expandWord_injective
#print axioms Return.expand
#print axioms FullFirstMassBound.route
end SFTDimension.ReturnPathMass

namespace SFTDimension.MarkedBorder
open Rectangle CoreSchedule Lean.Grind Semiring Std AnalyticMatrix
open ReturnPathMass hiding Path
variable {K : Type} [CommRing K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]

/-- The post-sweep full chart estimate needs only the original full
first-return mass bound. All requirements on the new chart follow
from the actual positive route. -/
theorem variable_drain_col_bound_actual
    {c h n E t : Nat} {X : State c} {v : Fin c} {D : Fin X.rank→Nat}
    (g : CoreExtract.Mark X v D h n E t) (clr : Cleared v X h) (hn : h≤n)
    (L : Fin X.rank→Nat) (H : Nat) (bound : ∀ i,L i≤H)
    (s u M a b e x : K) (sp : 0<s) (hs : s≤1) (up : 0≤u) (hu : u≤1)
    (ap : 0≤a) (bp : 0≤b) (ep : 0≤e) (xp : 0≤x) (mp : 0≤M)
    (bud₁ : u^(h+1)*M≤s^(2*(E+1))*a)
    (bud₂ : u^(n+1)*M≤s^(2*(E+1)+h)*b)
    (budExit : M≤s^(E+1)*x)
    (budEntry : ∀ j,u^(L j+1)*M≤s^(E+D j+1)*e)
    (ret : FullFirstMassBound X.table (X.hub v) s M) :
    ∃ B, RestrictedDrain.Route (Entry (X.hub v) L) X.table B ∧
      Retiming.Passage (X.hub v) X.table B ∧ IsolateShort.FiniteTable B ∧
      (∀ i, Entry (X.hub v) L i→B i=0) ∧
      (∀ i, ¬Entry (X.hub v) L i→X.table i≤B i) ∧
      (∀ i : Edge X.rank, i.src≠X.hub v→B i=X.table i) ∧
      FullFirstMassBound B (X.hub v) s M ∧
      NormBound (s*u) (s*u+(a+b)+(x+(e+M))) (fun i j=>fullAdj B j i) := by
  obtain ⟨B,rt,pass,fin,zero,lower,same,result⟩ :=
    variable_drain_col_bound g clr hn L H bound s u M a b e x sp hs up hu ap bp ep xp mp
      bud₁ bud₂ budExit budEntry ret
  have ret' := ret.route rt (fun i q=>q.2.1)
  exact ⟨B,rt,pass,fin,zero,lower,same,ret',result ret'⟩

#print axioms variable_drain_col_bound_actual
end SFTDimension.MarkedBorder
