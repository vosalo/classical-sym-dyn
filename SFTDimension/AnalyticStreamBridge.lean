import SFTDimension.AnalyticJointError
import SFTDimension.RectPhysical

/-! The exact analytic monomial trace acts on the same integral streams
as the physical-rectangle word algebra. -/
namespace SFTDimension.AnalyticStreamBridge
open Lean.Grind Semiring Std AnalyticMatrix AnalyticRoots LoopTracking
open SeriesInverse SeriesDeterminant LayerSymbol.Poly
open Stream.SeriesSlot
attribute [local instance] Semiring.natCast Ring.intCast
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {d a : Nat} {r : {x : K // 0≤x}}

theorem readW_reverse (w : W (Fin d)) : OrderedWordEndpoint.readW r w⁻¹=
    (OrderedWordEndpoint.readW r w)⁻¹ := by
  have eq : OrderedWordEndpoint.readW r (w⁻¹*w)=OrderedWordEndpoint.readW r (1:W (Fin d)) :=
    OrderedWordEndpoint.readW_eq_of_act (fun v => rev_act w v)
  change OrderedWordEndpoint.readW r w⁻¹ * OrderedWordEndpoint.readW r w=1 at eq
  exact LayerSymbol.inv_unique eq

/-- An elementary atom of the analytic model is literally a single
signed integer monomial word, including its sign and its degree. -/
theorem atom_word {g : Unit K d r} (h : SignedAtom a g) :
    ∃ i j p s, i≠j ∧ a≤p ∧ OrderedWordEndpoint.readW r (.e i j p s)=g := by
  obtain ⟨i,j,ne,p,ap,s,rfl⟩ := h
  exact ⟨i,j,p,s,ne,ap,by rw [OrderedWordEndpoint.readW,dif_neg ne]⟩

/-- Reindex polynomial syntax by the actual finite coordinate
bijection of the stream presentation. -/
def streamWord : W (Fin (d+2)) → Stream.Word d
  | .one => 1
  | .e i j p s => .e (position i) (position j) p s
  | .mul u v => .mul (streamWord u) (streamWord v)

def vector (x : Stream.Board d) : V (Fin (d+2)) :=
  fun i n => Stream.code x (position i) n

theorem vector_inj : Function.Injective (vector (d:=d)) := by
  intro x y e
  apply Stream.inj
  funext j n
  exact (pos_number j) ▸ congrFun (congrFun e (number j)) n

theorem streamWord_act (w : W (Fin (d+2))) (v : V (Stream.Idx d)) (i : Fin (d+2)) (n : Nat) :
    (streamWord w).act v (position i) n =
      w.act (fun i n => v (position i) n) i n := by
  induction w generalizing v i n with
  | one => rfl
  | e p q j s =>
    have injPos : ∀ {i j : Fin (d+2)}, position i = position j ↔ i=j :=
      fun {i j} => ⟨fun h=>by simpa only [number_pos] using congrArg number h,congrArg _⟩
    simp [streamWord,W.act,injPos]
  | mul u w iu iw =>
    change (streamWord u).act ((streamWord w).act v) (position i) n =
      u.act (w.act _) i n
    rw [iu]
    congr 1
    funext j k
    exact iw _ _ _

theorem streamWord_vector (w : W (Fin (d+2))) (x : Stream.Board d) :
    vector ((Stream.run (streamWord w)).f x) = w.act (vector x) := by
  funext i n
  unfold vector
  rw [Stream.run_code,streamWord_act]

theorem streamWord_delayed (w : W (Fin (d+2))) (h : DelaySort.Delayed a w) :
    DelaySort.Delayed a (streamWord w) := by
  induction h with
  | one => exact .one
  | e i j p s hp => exact .e _ _ _ _ hp
  | mul _ _ ih ih' => exact .mul ih ih'


theorem cast_int_inj {x y : Int} (h : (x:K)=(y:K)) : x=y := by
  by_cases e : x=y
  · exact e
  have nz : x-y≠0 := by omega
  have q := AnalyticSpareBounds.int_magnitude_ge_one_generic (K:=K) (x-y) nz
  have z : ((x-y:Int):K)=0 := by rw [Ring.intCast_sub,h]; grind
  rw [z,SeriesDeterminant.mag_zero] at q
  have := OrderedRing.zero_lt_one (R:=K)
  grind

/-- Faithfulness also in the direction needed to transfer exact
analytic endpoint equalities back to dimension presentation operators. -/
theorem act_eq_of_readW {w z : W (Fin (d+2))}
    (h : OrderedWordEndpoint.readW r w = OrderedWordEndpoint.readW r z) :
    ∀ v, w.act v=z.act v := by
  intro v
  have f := OrderedWordEndpoint.readW_action (r:=r) w (fun _=>v)
  have g := OrderedWordEndpoint.readW_action (r:=r) z (fun _=>v)
  rw [h,g] at f
  funext i n
  apply cast_int_inj (K:=K)
  exact (congrFun (congrFun (congrFun f i) 0) n).symm

theorem physical_word_eq {w z : W (Fin (d+2))}
    (h : OrderedWordEndpoint.readW r w = OrderedWordEndpoint.readW r z) :
    Stream.run (streamWord w)=Stream.run (streamWord z) := by
  apply SFTDimension.Precision.auto_ext
  intro x
  apply vector_inj
  rw [streamWord_vector,streamWord_vector,act_eq_of_readW h]

/-- Every delayed word in an analytic trace can be fed with no change
of delay into the physical-embedding theorem. Its readW matrix
determines the exact stream operation. -/
theorem physical_word {w : W (Fin (d+2))} {e h : Nat} {B : SFTDimension.Whitehead.Space}
    {l : SFTDimension.Whitehead.Hom (Stream.Board e) B}
    (D : Stream.Physical.Embedding d e l) (late : DelaySort.Delayed (2*h) w) :
    SFTDimension.Shear.Word (Stream.Physical.Supports D.m) l h
      (Stream.Physical.Embedding.cost (streamWord w))
      (D.lifted (Stream.run (streamWord w)).f) :=
  D.physical (streamWord_delayed w late)


/-- The synchronized trace can be relabelled entirely in signed
monomial syntax; an occurrence is kept with its actual side, position,
degree and sign. -/
inductive WordSequence (d a : Nat) :
    W (Fin d) → W (Fin d) → List (W (Fin d) × W (Fin d)) → Prop where
  | start : WordSequence d a 1 1 [(1,1)]
  | left {u v l i j p s} : WordSequence d a u v l → i≠j → a≤p →
      WordSequence d a ((.e i j p s)*u) v (l++[((.e i j p s)*u,v)])
  | right {u v l i j p s} : WordSequence d a u v l → i≠j → a≤p →
      WordSequence d a u ((.e i j p s)*v) (l++[(u,(.e i j p s)*v)])

def readPair (r : {x : K // 0≤x}) (p : W (Fin d) × W (Fin d)) :
    Unit K d r × Unit K d r :=
  (OrderedWordEndpoint.readW r p.1,OrderedWordEndpoint.readW r p.2)

theorem sequence_words {u v : Unit K d r}
    {l : List (Unit K d r × Unit K d r)}
    (h : AnalyticJointError.Sequence a u v l) :
    ∃ U V words, WordSequence d a U V words ∧
      words.map (readPair r)=l ∧ readPair r (U,V)=(u,v) := by
  induction h with
  | start => exact ⟨1,1,[(1,1)],.start,rfl,rfl⟩
  | move _ step ih =>
    obtain ⟨U,V,words,seq,eq,uv⟩ := ih
    have eU := congrArg Prod.fst uv
    have eV := congrArg Prod.snd uv
    change OrderedWordEndpoint.readW r U=_ at eU
    change OrderedWordEndpoint.readW r V=_ at eV
    cases step with
    | left g =>
      obtain ⟨i,j,p,s,ne,late,eg⟩ := atom_word g
      refine ⟨_,_,_,seq.left (s:=s) ne late,?_ ,?_⟩
      · rw [List.map_append,eq]
        congr 1
        change [(OrderedWordEndpoint.readW r (.e i j p s)*OrderedWordEndpoint.readW r U,
          OrderedWordEndpoint.readW r V)]=_
        rw [eg,eU,eV]
      · change (OrderedWordEndpoint.readW r (.e i j p s)*OrderedWordEndpoint.readW r U,
          OrderedWordEndpoint.readW r V)=_
        rw [eg,eU,eV]
    | right g =>
      obtain ⟨i,j,p,s,ne,late,eg⟩ := atom_word g
      refine ⟨_,_,_,seq.right (s:=s) ne late,?_ ,?_⟩
      · rw [List.map_append,eq]
        congr 1
        change [(OrderedWordEndpoint.readW r U,
          OrderedWordEndpoint.readW r (.e i j p s)*OrderedWordEndpoint.readW r V)]=_
        rw [eg,eU,eV]
      · change (OrderedWordEndpoint.readW r U,
          OrderedWordEndpoint.readW r (.e i j p s)*OrderedWordEndpoint.readW r V)=_
        rw [eg,eU,eV]


theorem WordSequence.delayed {U V : W (Fin d)} {l : List (W (Fin d) × W (Fin d))}
    (h : WordSequence d a U V l) :
    DelaySort.Delayed a U ∧ DelaySort.Delayed a V ∧
      ∀ p∈l, DelaySort.Delayed a p.1 ∧ DelaySort.Delayed a p.2 := by
  induction h with
  | start => exact ⟨.one,.one,fun p hp=>by
      obtain rfl := List.mem_singleton.mp hp
      exact ⟨.one,.one⟩⟩
  | @left u v l i j p s h ne le ih =>
    have u := DelaySort.Delayed.mul (.e i j p s le) ih.1
    refine ⟨u,ih.2.1,fun p hp=>?_⟩
    rcases List.mem_append.mp hp with g|g
    · exact ih.2.2 p g
    · obtain rfl := List.mem_singleton.mp g
      exact ⟨u,ih.2.1⟩
  | @right u v l i j p s h ne le ih =>
    have v := DelaySort.Delayed.mul (.e i j p s le) ih.2.1
    refine ⟨ih.1,v,fun p hp=>?_⟩
    rcases List.mem_append.mp hp with g|g
    · exact ih.2.2 p g
    · obtain rfl := List.mem_singleton.mp g
      exact ⟨ih.1,v⟩

open AnalyticJointError
open IntegralRounding (magnitude)

/-- The finite supply stop is available directly on named signed
polynomial words. Their readings are the exact analytic pair vertices,
so all previously proved presentation envelopes apply to them. -/
theorem word_supply_stop {F H : M K d} {u v : Unit K d r} {E : K}
    (pf : Polynomial F) (pi : AllIntegral F)
    (h : Trace F H a E u v) :
    ∃ U V words N, WordSequence d a U V words ∧ readPair r (U,V)=(u,v) ∧
      ∀ p ∈ words,
        let Z := presentation F (readPair r p).1 (readPair r p).2
        AllIntegral Z ∧ SeriesDeterminant.Delayed a (sub Z F) ∧
          (∀ i j n, N≤n → Z i j n=0) ∧
          ∀ i j n, magnitude (sub Z H i j n)*r.val^n≤E := by
  obtain ⟨l,N,seq,stop⟩ := h.finite_supply_stop pf pi
  obtain ⟨U,V,words,sw,rl,uv⟩ := sequence_words seq
  refine ⟨U,V,words,N,sw,uv,fun p hp=>stop _ ?_⟩
  rw [←rl]
  exact List.mem_map.mpr ⟨p,hp,rfl⟩

end SFTDimension.AnalyticStreamBridge
