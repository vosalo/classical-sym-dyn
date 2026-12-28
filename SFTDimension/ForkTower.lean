import SFTDimension.ForkLayers

/-! A cyclic extension of a reducible section. The phase-zero section
is represented with zero rows and columns away from that phase. No
primitivity, recurrence, or non-emptiness of the section is needed. -/
namespace SFTDimension.Shear
open Bipartite PeriodBound OrbitCount Topology Cyclic
variable {d e a b p : Nat} {A : Mat d d} {B : Mat e e} {C : Mat a a} {D : Mat b b}

namespace Layers
variable (h : Layers A p)

def clock (h : Layers A p) : Clock A p where
  phase x := h.color (x.word 0).src
  bounds x := ⟨Int.natCast_nonneg _,Int.ofNat_lt.mpr (h.bound _)⟩
  step x := by
    simp only [Point.shift, Int.add_zero]
    rw [← show (x.word 0).dst = (x.word 1).src by simpa using x.next 0,
      h.step _ _ (Nat.zero_lt_of_lt (x.word 0).copy.isLt),
      Int.natCast_emod,Int.natCast_add,Int.natCast_one]
  origin x y e := by rw [e]

theorem within (c : Bipartite.Arrow h.base) :
    h.color c.src = 0 ∧ h.color c.dst = 0 ∧ mult h.base c.src c.dst = mult (A.pow p) c.src c.dst := by
  have pos : 0 < mult h.base c.src c.dst := Nat.zero_lt_of_lt c.copy.isLt
  have he : mult h.base c.src c.dst = if h.color c.src = 0 ∧ h.color c.dst = 0 then mult (A.pow p) c.src c.dst else 0 := by
    simp [base,BridgeTransport.mult_mask]
  rw [he] at pos ⊢
  split at pos
  next v => exact ⟨v.1,v.2,if_pos v⟩
  next => omega

def lift (h : Layers A p) (c : Bipartite.Arrow h.base) : Bipartite.Arrow (A.pow p) :=
  ⟨c.src,c.dst,⟨c.copy.val,by rw [← (h.within c).2.2]; exact c.copy.isLt⟩⟩

theorem lift_injective : Function.Injective h.lift := by
  rintro ⟨s,t,u⟩ ⟨s',t',v⟩ eq
  have left : s = s' := congrArg Arrow.src eq
  have right : t = t' := congrArg Arrow.dst eq
  subst s' t'
  have e : u = v := Fin.ext (congrArg (fun z => z.copy.val) eq)
  rw [e]

private theorem lift_exists (c : Bipartite.Arrow (A.pow p))
    (start : h.color c.src = 0) (stop : h.color c.dst = 0) :
    ∃ a : Bipartite.Arrow h.base, h.lift a = c := by
  exact ⟨⟨c.src,c.dst,⟨c.copy.val,by rw [base,BridgeTransport.mult_mask]; simp [start,stop]⟩⟩,rfl⟩

def includeEdges (h : Layers A p) (x : Point h.base) : Point (A.pow p) where
  word i := h.lift (x.word i)
  next i := x.next i

def embed (h : Layers A p) (x : Point h.base) : Point A :=
  concatenate h.pos (h.includeEdges x)

theorem embed_injective : Function.Injective h.embed := by
  intro x y he
  have same := concatenate_injective h.pos he
  apply Point.ext
  funext i
  exact h.lift_injective (congrArg (fun z : Point (A.pow p) => z.word i) same)

theorem embed_time (x : Point h.base) : h.embed (x.shift 1) = (h.embed x).shift p :=
  concatenate_time h.pos (h.includeEdges x)

theorem embed_continuous : Continuous h.embed := by
  have localRule : Local 0 h.includeEdges := by
    intro x y i j agree
    apply congrArg h.lift
    simpa using agree 0 (by omega) (by omega)
  exact fun U hu => continuous_of_local localRule _ (concatenate_continuous h.pos U hu)

private theorem concatenate_start (hp : 0 < p) (y : Point (A.pow p)) :
    ((concatenate hp y).word 0).src = (y.word 0).src := by
  cases p with
  | zero => omega
  | succ n =>
    change (MissingPeriod.expand A (n+1) (y.word (0/↑(n+1 : Nat)))
      (unpack (MissingPeriod.factor A n) (y.word (0/↑(n+1 : Nat)+1))).left
      (0%↑(n+1 : Nat) : Int).toNat).src = _
    rw [Int.zero_ediv,Int.zero_emod,Int.toNat_zero]
    exact (fields (MissingPeriod.factor A n) _).1

theorem embed_phase (x : Point h.base) : h.clock.phase (h.embed x) = 0 := by
  change (h.color ((concatenate h.pos (h.includeEdges x)).word 0).src : Int) = 0
  rw [concatenate_start]
  exact Int.ofNat_eq_zero.mpr (h.within (x.word 0)).1

private theorem concatenate_match (hp : 0 < p) (y : Point (A.pow p)) (x : Point A)
    (matchesAll : ∀ i a t, t < p → MissingPeriod.expand A p (y.word i) a t =
      x.word (p*i+(t:Int))) : concatenate hp y = x := by
  apply Point.ext
  funext z
  cases p with
  | zero => omega
  | succ n =>
    let m : Int := ↑(n+1 : Nat)
    have pos : 0 < m := Int.ofNat_lt.mpr hp
    have lo := Int.emod_nonneg z (by omega : m ≠ 0)
    have hi := Int.emod_lt_of_pos z pos
    change MissingPeriod.expand A (n+1) (y.word (z/m))
      (unpack (MissingPeriod.factor A n) (y.word (z/m+1))).left (z%m).toNat = _
    rw [matchesAll _ _ _ (by change _ < n+1; omega),Int.toNat_of_nonneg lo,
      show (↑(n+1:Nat):Int) * (z/m) + z%m = z from Int.mul_ediv_add_emod z m]

theorem embed_range (x : Point A) (base : h.clock.phase x = 0) : ∃ y, h.embed y = x := by
  let s (i : Int) := (x.word (p*i)).src
  have verts (i : Int) : h.color (s i) = 0 := by
    have u := h.clock.shift x (p*i)
    rw [base,Int.zero_add,Int.mul_emod_right] at u
    simpa [clock,Point.shift,s] using u
  have edges (i : Int) : ∃ c : Bipartite.Arrow h.base,
      (h.lift c).src = s i ∧ (h.lift c).dst = s (i+1) ∧
        ∀ a t, t < p →
          MissingPeriod.expand A p (h.lift c) a t = x.word (p*i+(t:Int)) := by
    let w : Walk A (s i) (s (i+1)) p := {
      edge t := x.word (p*i+(t:Int))
      start := by simp [s]
      stop := by simp [s,Int.mul_add]
      next t _ := by rw [Int.natCast_succ,← Int.add_assoc]; exact x.next _ }
    obtain ⟨e,hs,ht,matchEdge⟩ := MissingPeriod.expand_surjective w
    obtain ⟨c,eq⟩ := h.lift_exists e (by rw [hs,verts]) (by rw [ht,verts])
    refine ⟨c,?_⟩
    rw [eq]
    exact ⟨hs,ht,matchEdge⟩
  let y : Point h.base := {
    word i := Classical.choose (edges i)
    next i := ((Classical.choose_spec (edges i)).2.1).trans
      (Classical.choose_spec (edges (i+1))).1.symm }
  exact ⟨y,concatenate_match h.pos (h.includeEdges y) x
    (fun i => (Classical.choose_spec (edges i)).2.2)⟩
end Layers

/-- The extension half of Cyclic.Tower works without a primitive return. -/
structure Section (A : Mat d d) (C : Mat a a) (p : Nat) extends Clock A p where
  embed : Point C → Point A
  inj : Function.Injective embed
  cont : Continuous embed
  time : ∀ x, embed (x.shift 1) = (embed x).shift p
  zero : ∀ x, phase (embed x) = 0
  onto : ∀ x, phase x = 0 → ∃ y, embed y = x

def Layers.sectionOf (h : Layers A p) : Section A h.base p :=
  ⟨h.clock,h.embed,h.embed_injective,h.embed_continuous,
    h.embed_time,h.embed_phase,h.embed_range⟩

private theorem cont_comp {F : Point A → Point B} {G : Point B → Point C}
    (h : Continuous F) (g : Continuous G) : Continuous (fun x => G (F x)) :=
  fun U ho => h _ (g U ho)

/-- Selecting the translation time by a locally constant coordinate is
continuous, even when it depends on the argument. -/
private theorem cont_retime {F : Point A → Point B} (h : Continuous F)
    (t : Point A → Int) (ht : ∀ x y, x.word 0 = y.word 0 → t x = t y) :
    Continuous (fun x => (F x).shift (t x)) := by
  intro U hu x hx
  obtain ⟨r,hr⟩ := h _ ((translation B (t x)).forward U hu) x hx
  refine ⟨r,fun y hy => ?_⟩
  change U ((F y).shift (t y))
  rw [← ht x y (hy 0 (by simp))]
  exact hr y hy

/-- An injective continuous coordinate system on a compact shift
detects continuity of maps into its domain. -/
private theorem cont_cancel {F : Point A → Point B} {G : Point B → Point C}
    (g : Continuous G) (inj : Function.Injective G)
    (h : Continuous (fun x => G (F x))) : Continuous F := by
  intro U hu x hx
  let V (i : Int) (z : Point B) := U z ∨ (G z).word i ≠ (G (F x)).word i
  have ho (i : Int) : Open (V i) := by
    intro z hz
    rcases hz with h | h
    · obtain ⟨r,hr⟩ := hu z h
      exact ⟨r,fun w hw => .inl (hr w hw)⟩
    · obtain ⟨r,hr⟩ := g _ (open_coordinate i ((G z).word i)) z rfl
      exact ⟨r,fun w hw => .inr (fun he => h ((hr w hw).symm.trans he))⟩
  have cover (z : Point B) : ∃ i, V i z := by
    by_cases e : z = F x
    · exact ⟨0,.inl (e.symm ▸ hx)⟩
    apply Classical.byContradiction
    intro no
    apply e
    apply inj
    apply Point.ext
    funext i
    exact Classical.byContradiction fun ne => no ⟨i,.inr ne⟩
  obtain ⟨l,hl⟩ := compact V ho cover
  let W (y : Point C) := ∀ i ∈ l, y.word i = (G (F x)).word i
  have hw : Open W :=
    (finite_basis _).mpr fun _ hy => ⟨l,fun _ e i hi => (e i hi).symm.trans (hy i hi)⟩
  obtain ⟨r,hr⟩ := h W hw x (fun _ _ => rfl)
  refine ⟨r,fun y hy => ?_⟩
  obtain ⟨i,hi,yes|no⟩ := hl (F y)
  · exact yes
  · exact (no (hr y hy i hi)).elim

namespace Section

variable (S : Section A C p) (T : Section B D p)

noncomputable def base (S : Section A C p) (x : Point A) : Point C :=
  Classical.choose (S.onto _ (S.rewind x))

theorem base_embed (x : Point A) : S.embed (S.base x) = x.shift (-S.phase x) :=
  Classical.choose_spec (S.onto _ (S.rewind x))

theorem base_continuous : Continuous S.base := by
  apply cont_cancel S.cont S.inj
  simp only [S.base_embed]
  exact cont_retime (F:=@id (Point A)) (fun _ h => h) _
    (fun x y e => congrArg Neg.neg (S.origin x y e))

theorem reconstruct (x : Point A) : (S.embed (S.base x)).shift (S.phase x) = x := by
  rw [S.base_embed,shift_add,Int.add_left_neg,shift_zero]

theorem components (x : Point C) (i : Int) (lo : 0 ≤ i) (hi : i < p) :
    S.phase ((S.embed x).shift i) = i ∧ S.base ((S.embed x).shift i) = x := by
  have e : S.phase ((S.embed x).shift i) = i := by
    rw [S.shift,S.zero,Int.zero_add,Int.emod_eq_of_lt lo hi]
  refine ⟨e,S.inj ?_⟩
  rw [S.base_embed,e,shift_add,Int.add_right_neg,shift_zero]

theorem at_zero (x : Point C) : S.base (S.embed x) = x := by
  apply S.inj
  rw [S.base_embed,S.zero,Int.neg_zero,shift_zero]

noncomputable def extend (S : Section A C p) (T : Section B D p)
    (F : Point C → Point D) (x : Point A) : Point B :=
  (T.embed (F (S.base x))).shift (S.phase x)

theorem extend_continuous {F : Point C → Point D} (h : Continuous F) :
    Continuous (S.extend T F) :=
  cont_retime (cont_comp (cont_comp S.base_continuous h) T.cont) S.phase S.origin

theorem extend_left {F : Point C → Point D} {G : Point D → Point C}
    (left : ∀ x, G (F x) = x) (x : Point A) : T.extend S G (S.extend T F x) = x := by
  obtain ⟨lo,hi⟩ := S.bounds x
  obtain ⟨e,g⟩ := T.components (F (S.base x)) _ lo hi
  unfold extend
  rw [e,g,left,S.reconstruct]

theorem extend_commutes {F : Point C → Point D} (hf : Commutes F) :
    Commutes (S.extend T F) := by
  intro x
  obtain ⟨lo,hi⟩ := S.bounds x
  by_cases lt : S.phase x + 1 < p
  · have c := S.components (S.base x) (S.phase x + 1) (by omega) lt
    rw [← shift_add,S.reconstruct] at c
    unfold extend
    rw [c.1,c.2,shift_add]
  · have eq : S.phase x + 1 = p := by omega
    have e : x.shift 1 = S.embed ((S.base x).shift 1) := by
      rw [S.time,← eq,← shift_add,S.reconstruct]
    unfold extend
    rw [e,S.at_zero,S.zero,shift_zero,hf,T.time,shift_add,eq]

include S T in
theorem extend_conjugacy (h : Conjugate C D) : Conjugate A B := by
  obtain ⟨F⟩ := h
  exact ⟨⟨S.extend T F.act,T.extend S F.inv,S.extend_left T F.left,
    T.extend_left S F.right,S.extend_continuous T F.forward,
    T.extend_continuous S F.backward,S.extend_commutes T F.time⟩⟩

end Section

theorem tower_up (c : Layers A p) (t : Layers B p) (h : Strong c.base t.base) : Strong A B := by
  apply AllSFT.conjugate_iff.mp
  exact c.sectionOf.extend_conjugacy t.sectionOf (AllSFT.conjugate_iff.mpr h)

#print axioms tower_up
end SFTDimension.Shear
