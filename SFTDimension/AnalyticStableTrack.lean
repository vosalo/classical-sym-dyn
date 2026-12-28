import SFTDimension.AnalyticTrackBridge
import SFTDimension.OrderedScaleFeasibility

/-! Exact two-spare tracking in the concrete series matrix model.
The original comparison and both meshes are constructed in the original
rank. Only the exact finite monomial walk takes place in stabilized
rank; no assumption that Gaussian elimination preserves spare slots
is made. -/
namespace SFTDimension.AnalyticStableTrack
open Lean.Grind Semiring Std SeriesInverse SeriesDeterminant AnalyticMatrix AnalyticRoots
open LoopTracking LoopShortening RoundedMesh LayerSymbol LayerSymbol.Laws
open IntegralRounding (sum sum_zero sum_pick)
attribute [local instance] Semiring.natCast Ring.intCast
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {d a : Nat} {r : {x : K // 0≤x}}

def appendSlot (A : M K d) : M K (d+1) :=
  Fin.lastCases (Fin.lastCases (unit K) (fun _=>fun _=>0))
    (fun i=>Fin.lastCases (fun _=>0) (A i))

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] in
@[simp] theorem appendSlot_cc (A : M K d) (i j : Fin d) :
    appendSlot A i.castSucc j.castSucc=A i j := by simp [appendSlot]
omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] in
@[simp] theorem appendSlot_cl (A : M K d) (i : Fin d) :
    appendSlot A i.castSucc (Fin.last d)=(fun _=>0) := by simp [appendSlot]
omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] in
@[simp] theorem appendSlot_lc (A : M K d) (i : Fin d) :
    appendSlot A (Fin.last d) i.castSucc=(fun _=>0) := by simp [appendSlot]
omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] in
@[simp] theorem appendSlot_ll (A : M K d) :
    appendSlot A (Fin.last d) (Fin.last d)=unit K := by simp [appendSlot]

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] in
theorem appendSlot_I : appendSlot (AnalyticMatrix.I : M K d)=AnalyticMatrix.I := by
  funext i j n
  cases i using Fin.lastCases <;> cases j using Fin.lastCases <;> simp [AnalyticMatrix.I,identity]
  · rename_i i; simp [show Fin.last d≠i.castSucc from fun h=>by have := congrArg Fin.val h; simp at this; omega]
  · rename_i i; simp [show i.castSucc≠Fin.last d from fun h=>by have := congrArg Fin.val h; simp at this; omega]
  · simp [Fin.castSucc_inj]

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] in
theorem appendSlot_compose (A B : M K d) :
    appendSlot (compose A B)=compose (appendSlot A) (appendSlot B) := by
  funext i j n
  cases i using Fin.lastCases <;> cases j using Fin.lastCases
  all_goals unfold compose
  · rw [appendSlot_ll,sum]
    rw [sum_zero _ (fun k=>by rw [appendSlot_lc,zero_left])]
    rw [appendSlot_ll,appendSlot_ll,mul_unit,AddCommMonoid.zero_add]
  · rw [appendSlot_lc,sum]
    rw [sum_zero _ (fun k=>by rw [appendSlot_lc,zero_left])]
    rw [appendSlot_ll,appendSlot_lc,SeriesInverse.comm,zero_left,AddCommMonoid.zero_add]
  · rw [appendSlot_cl,sum]
    rw [sum_zero _ (fun k=>by rw [appendSlot_cl,SeriesInverse.comm,zero_left])]
    rw [appendSlot_cl,zero_left,AddCommMonoid.zero_add]
  · rw [appendSlot_cc,sum]
    simp only [appendSlot_cc,appendSlot_cl,zero_left,add_zero]

theorem appendSlot_norm {A : M K d} {b : K} (b1 : 1≤b) (h : NormBound r.val b A) :
    NormBound r.val b (appendSlot A) := by
  intro n i
  cases i using Fin.lastCases
  · change sum _ _ ≤ b
    rw [sum]
    rw [sum_zero _ (fun k=>by rw [appendSlot_lc,AnalyticMatrix.mass_zero])]
    rw [appendSlot_ll,AddCommMonoid.zero_add]
    exact IsPreorder.le_trans _ _ _ (AnalyticMatrix.mass_unit r.val n) b1
  · change sum _ _ ≤ b
    rw [sum]
    simp only [appendSlot_cc,appendSlot_cl,AnalyticMatrix.mass_zero,add_zero]
    exact h n _

omit [LT K] [LawfulOrderLT K] [OrderedRing K] in
theorem appendSlot_sub_norm {A B : M K d} {b : K}
    (bp : 0≤b) (h : NormBound r.val b (sub A B)) :
    NormBound r.val b (sub (appendSlot A) (appendSlot B)) := by
  intro n i
  cases i using Fin.lastCases
  · change sum _ _ ≤ b
    apply IsPreorder.le_trans _ _ _ _ bp
    rw [sum_zero]
    · exact IsPreorder.le_refl _
    intro j
    cases j using Fin.lastCases
    · have e : (sub (appendSlot A) (appendSlot B)) (Fin.last d) (Fin.last d) = (fun _=>0) := by
        funext q; unfold sub add neg; simp [appendSlot_ll]; grind
      rw [e,AnalyticMatrix.mass_zero]
    · rename_i j
      have e : (sub (appendSlot A) (appendSlot B)) (Fin.last d) j.castSucc = (fun _=>0) := by
        funext q; unfold sub add neg; simp [appendSlot_lc]; grind
      rw [e,AnalyticMatrix.mass_zero]
  · rename_i i
    have e (j : Fin d) : (sub (appendSlot A) (appendSlot B)) i.castSucc j.castSucc=sub A B i j := by
      funext q; simp [sub,add,neg]
    have z : (sub (appendSlot A) (appendSlot B)) i.castSucc (Fin.last d)=(fun _=>0) := by
      funext q; simp [sub,add,neg]; grind
    change sum _ _ ≤ b
    rw [sum]
    simp only [e,z,AnalyticMatrix.mass_zero,add_zero]
    exact h n i

def appendUnit (x : Unit K d r) : Unit K (d+1) r where
  f := appendSlot x.f
  g := appendSlot x.g
  left := by rw [←appendSlot_compose,x.left,appendSlot_I]
  right := by rw [←appendSlot_compose,x.right,appendSlot_I]
  bounded := by
    obtain ⟨b,hb,hf,hg⟩ := x.bounded
    exact ⟨b+1,by grind,appendSlot_norm (by grind) (norm_mono hf (by grind)),
      appendSlot_norm (by grind) (norm_mono hg (by grind))⟩

theorem appendUnit_one : appendUnit (1 : Unit K d r)=1 := AnalyticMatrix.Unit.ext appendSlot_I
theorem appendUnit_mul (x y : Unit K d r) : appendUnit (x*y)=appendUnit x*appendUnit y :=
  AnalyticMatrix.Unit.ext (appendSlot_compose x.f y.f)
theorem appendUnit_inv (x : Unit K d r) : appendUnit x⁻¹=(appendUnit x)⁻¹ := AnalyticMatrix.Unit.ext rfl

theorem appendUnit_ball {x : Unit K d r} {δ : K} (dp : 0≤δ) (j : Nat)
    (h : SymBall δ j x) : SymBall δ j (appendUnit x) := by
  refine ⟨?_,?_⟩
  · change NormBound r.val (rad δ j) (sub (appendSlot x.f) AnalyticMatrix.I)
    rw [←appendSlot_I]
    exact appendSlot_sub_norm (rad_nonneg dp j) h.1
  · change NormBound r.val (rad δ j) (sub (appendSlot x.g) AnalyticMatrix.I)
    rw [←appendSlot_I]
    exact appendSlot_sub_norm (rad_nonneg dp j) h.2

theorem cast_ne_last (i : Fin d) : i.castSucc≠Fin.last d := by
  intro e; have h := congrArg Fin.val e; simp at h; omega

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] in
theorem appendSlot_shear (i j : Fin d) (x : Nat → K) :
    appendSlot (shear i j x)=shear i.castSucc j.castSucc x := by
  funext u v n
  cases u using Fin.lastCases <;> cases v using Fin.lastCases
  · simp [shear,add,sparse,AnalyticMatrix.I,identity,Ne.symm (cast_ne_last i)]
    exact (Semiring.add_zero _).symm
  · rename_i v; simp [shear,add,sparse,AnalyticMatrix.I,identity,Ne.symm (cast_ne_last i),
      Ne.symm (cast_ne_last v)]
    grind
  · rename_i u; simp [shear,add,sparse,AnalyticMatrix.I,identity,Ne.symm (cast_ne_last j),cast_ne_last u]
    grind
  · simp [shear,add,sparse,AnalyticMatrix.I,identity,Fin.castSucc_inj]

variable {δ : K}
def appendLetter (u : Alphabet K d a r δ) : Alphabet K (d+1) a r δ :=
  ⟨⟨u.factor.target.castSucc,u.factor.source.castSucc,
    fun eq=>u.factor.ne (Fin.castSucc_inj.mp eq),u.factor.label⟩,u.cheap⟩

theorem appendUnit_full (u : Alphabet K d a r δ) :
    appendUnit (fullRoot u)=fullRoot (appendLetter u) :=
  AnalyticMatrix.Unit.ext (appendSlot_shear u.factor.target u.factor.source u.factor.label)

theorem appendUnit_cut (u : Alphabet K d a r δ) (N : Nat) :
    appendUnit (cutRoot N u)=cutRoot N (appendLetter u) :=
  AnalyticMatrix.Unit.ext (appendSlot_shear u.factor.target u.factor.source (cutLabel N u.factor.label))

def stable (x : Unit K d r) : Unit K (d+2) r := appendUnit (appendUnit x)
def stableLetter (u : Alphabet K d a r δ) : Alphabet K (d+2) a r δ := appendLetter (appendLetter u)

theorem stable_one : stable (1 : Unit K d r)=1 := by rw [stable,appendUnit_one,appendUnit_one]
theorem stable_mul (x y : Unit K d r) : stable (x*y)=stable x*stable y := by
  rw [stable,appendUnit_mul,appendUnit_mul]; rfl
theorem stable_inv (x : Unit K d r) : stable x⁻¹=(stable x)⁻¹ := by
  rw [stable,appendUnit_inv,appendUnit_inv]; rfl

theorem stable_full (u : Alphabet K d a r δ) : stable (fullRoot u)=fullRoot (stableLetter u) := by
  rw [stable,appendUnit_full,appendUnit_full]; rfl
theorem stable_cut (u : Alphabet K d a r δ) (N : Nat) :
    stable (cutRoot N u)=cutRoot N (stableLetter u) := by
  rw [stable,appendUnit_cut,appendUnit_cut]; rfl

theorem stable_ball {x : Unit K d r} (dp : 0≤δ) (j : Nat)
    (h : SymBall δ j x) : SymBall δ j (stable x) :=
  appendUnit_ball dp j (appendUnit_ball dp j h)

theorem stable_read (ρ : S → Unit K d r) (w : Word S) :
    stable (LoopShortening.read ρ w)=LoopShortening.read (stable ∘ ρ) w := by
  induction w with
  | nil => exact stable_one
  | cons u w ih =>
    rw [LoopShortening.read,LoopShortening.read,stable_mul,ih]
    obtain ⟨u,b⟩ := u
    cases b
    · rfl
    · exact congrArg (fun z=>z*LoopShortening.read (stable ∘ ρ) w) (stable_inv (ρ u))

theorem stable_full_read (w : Word (Alphabet K d a r δ)) :
    stable (LoopShortening.read fullRoot w) = LoopShortening.read (fullRoot ∘ stableLetter) w := by
  rw [stable_read]
  have e : (fun u : Alphabet K d a r δ=>stable (fullRoot u)) = (fullRoot ∘ stableLetter) := funext stable_full
  change LoopShortening.read (fun u : Alphabet K d a r δ=>stable (fullRoot u)) w= _
  rw [e]

theorem stable_cut_read (w : Word (Alphabet K d a r δ)) (N : Nat) :
    stable (cuts cutRoot w N)=cuts (fun N=>cutRoot N ∘ stableLetter) w N := by
  change stable (LoopShortening.read (cutRoot N) w)=LoopShortening.read (cutRoot N ∘ stableLetter) w
  rw [stable_read]
  have e : (fun u : Alphabet K d a r δ=>stable (cutRoot N u)) = (cutRoot N ∘ stableLetter) := funext (fun u=>stable_cut u N)
  change LoopShortening.read (fun u : Alphabet K d a r δ=>stable (cutRoot N u)) w= _
  rw [e]

theorem supported_first : AnalyticTrackBridge.Supported (stableLetter (d:=d) (a:=a) (r:=r) (δ:=δ))
    (Fin.last d).castSucc := by
  intro u
  change u.factor.target.castSucc.castSucc≠(Fin.last d).castSucc ∧
    u.factor.source.castSucc.castSucc≠(Fin.last d).castSucc
  exact ⟨fun h=>cast_ne_last _ (Fin.castSucc_inj.mp h),fun h=>cast_ne_last _ (Fin.castSucc_inj.mp h)⟩

theorem supported_second : AnalyticTrackBridge.Supported (stableLetter (d:=d) (a:=a) (r:=r) (δ:=δ))
    (Fin.last (d+1)) := by
  intro u
  exact ⟨cast_ne_last _,cast_ne_last _⟩

theorem stable_local (arch : Arch K) (dp : 0<δ) (rp : 0<r.val) (lt : r.val<1) (B : Nat) :
    Local (A:=Alphabet K d a r δ) (control (d:=d+2) (r:=r) δ dp) (SignedAtom a) (fullRoot ∘ stableLetter)
      (fun N=>cutRoot N ∘ stableLetter) B 1 (max (4*B*1) 2) :=
  AnalyticTrackBridge.local_twoSpare stableLetter arch dp (cast_ne_last (Fin.last d))
    supported_first supported_second rp lt B

/-- Mesh transport to the rank with two reserved coordinates. No new
rounding in the larger rank is performed. -/
def stable_mesh {B m : Nat} {w : Word (Alphabet K d a r δ)} (P : Mesh fullRoot B m w) :
    Mesh (fullRoot ∘ stableLetter) B m w where
  V i j := stable (P.V i j)
  positive := P.positive
  bottom i h := by rw [P.bottom i h,stable_one]
  top i h := by rw [P.top i h,stable_full_read]
  left i h := by rw [P.left i h,stable_one]
  right i h := by rw [P.right i h,stable_one]
  horizontal t tp tm i hi := by
    obtain ⟨x,ℓ,eq⟩ := P.horizontal t tp tm i hi
    refine ⟨x,ℓ,?_⟩
    rw [←stable_full_read,←stable_mul,eq]
  diagonal t ht i ip hi := by
    obtain ⟨x,ℓ,eq⟩ := P.diagonal t ht i ip hi
    refine ⟨x,ℓ,?_⟩
    rw [←stable_full_read,←stable_mul,eq]

theorem stable_near (dp : 0<δ) {j : Nat} {x y : Unit K d r}
    (h : Near (control δ dp) j x y) :
    Near (control δ dp) j (stable x) (stable y) := by
  change SymBall δ j ((stable x)⁻¹*(stable y))
  rw [←stable_inv,←stable_mul]
  exact stable_ball (by grind) j h

/-- Exact tracking through two extra slots, using both meshes in the
original rank. The endpoint word is a finite polynomial word supplied
at the finer scale. -/
theorem track {S T : Control (Unit K d r)} {P : Alphabet K d a r δ → Prop}
    {B L n : Nat}
    (F : Scale S fullRoot P L) (coarse : Scale T fullRoot (fun _=>True) B)
    (shrink : coarse.Shrink P) (hb : 0<B)
    (arch : Arch K) (dp : 0<δ) (rp : 0<r.val) (lt : r.val<1)
    (incl : ∀ x, S.ball 1 x→SymBall δ 1 x)
    (target : Nat → Unit K d r) (start : target 0=1)
    (deep : ∀ i, i≤n → F.deep (target i))
    (near : ∀ i, i<n → Near S 2 (target i) (target (i+1)))
    (last : F.grid (target n))
    (D : Word (Alphabet K d a r δ)) (pd : ∀ t∈D, P t.1)
    (eq : LoopShortening.read fullRoot D=target n) (fixed : FiniteWord D) :
    ∃ X, Track (control δ dp) (SignedAtom a) (stable ∘ target) n
      (1+max (4*B*1) 2) (1+1+L*1) X (stable (target n))⁻¹ := by
  obtain ⟨l,len,b,pw,q⟩ := F.follow target start deep near
  have endEq := q n (Nat.le_refl _)
  rw [List.take_of_length_le (Nat.le_of_eq len),F.fixed last] at endEq
  have z : ∀ t ∈ D ++ LoopShortening.rev l.flatten, P t.1 := by
    intro t ht
    rcases List.mem_append.mp ht with h|h
    · exact pd t h
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp h)
      exact pw u hu
  obtain ⟨m,⟨M⟩⟩ := shrink.make z (by rw [read_append,read_rev,endEq,eq,right_inv])
  have Dfix : Late (fun N=>cuts (fun N=>cutRoot N ∘ stableLetter) D N=
      LoopShortening.read (fullRoot ∘ stableLetter) D) := by
    apply (finiteWord_exact fixed).imp
    intro N e
    rw [←stable_cut_read,←stable_full_read,e]
  have round (i : Nat) (hi : i≤l.length) :
      Near (control δ dp) 1 ((stable ∘ target) i)
        (LoopShortening.read (fullRoot ∘ stableLetter) (l.take i).flatten) := by
    rw [←stable_full_read]
    change Near (control δ dp) 1 (stable (target i))
      (stable (LoopShortening.read fullRoot (l.take i).flatten))
    have gi : i≤n := by omega
    rw [q i gi]
    exact stable_near dp (incl _ (F.error (deep _ gi)))
  have ht := exact_track (L:=L) (r:=1) (stable_local (a:=a) arch dp rp lt B)
    (fun _ h=>h.inverse) D l (stable_mesh M) hb Dfix
    (fun _ hi=>b _ (List.getElem_mem hi)) (stable ∘ target) round
  obtain ⟨N,h⟩ := ht
  have fin := h N (Nat.le_refl _)
  rw [len,←stable_full_read,eq] at fin
  exact ⟨_,fin⟩

/-- Concrete simultaneous-scale tracking. All analytic inputs, including
the two-spare local estimates and actual integral rounding, are now
theorems. Only the sampled analytic path and a finite endpoint word
are data. The coefficient field is an arbitrary ordered field with
Archimedean and integral-floor inputs. -/
theorem concrete_track {b n : Nat} {ε ε' δ' : K}
    (Fl : IntegralRounding.Floor K) (arch : Arch K)
    (P : OrderedScale.Params d a r.val ε δ) (Q : OrderedScale.Params d b r.val ε' δ')
    (dp : 0<δ) (ab : a+a≤b) (l : δ'≤δ) (short : δ'≤ε) (incl : ε'≤δ)
    (target : Nat → Unit K (d+1) r) (start : target 0=1)
    (deep : ∀ i, i≤n → DeepSL (b+b) (target i))
    (near : ∀ i, i<n → Near (control ε' Q.ep) 2 (target i) (target (i+1)))
    (last : GridSL (b+b) (target n))
    (D : Word (Alphabet K (d+1) a r δ)) (pd : ∀ t∈D, OrderedScale.FineLetter b δ' t.1)
    (eq : LoopShortening.read fullRoot D=target n) (fixed : FiniteWord D) :
    ∃ X, Track (control δ dp) (SignedAtom a) (stable ∘ target) n
      (1+max (4*((d+1)*(d+1)+4*(d+1))*1) 2)
      (1+1+((d+1)*(d+1)+4*(d+1))*1) X (stable (target n))⁻¹ :=
  track (OrderedScale.fineScale Fl Q (by omega) l) (OrderedScale.scale Fl P) (OrderedScale.sharedShrink Fl arch P ab short) (by omega)
    arch dp P.rp P.rl (fun _ g=>OrderedScale.ball_one_mono incl g) target start deep near last D pd eq fixed

end SFTDimension.AnalyticStableTrack
