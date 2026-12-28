import SFTDimension.PerronPathLift
import SFTDimension.AnalyticJointError

/-! Concatenation and fixed right translation of uniformly continuous
bounded paths of actual series units. The endpoint agreement is exact. -/
namespace SFTDimension.PerronPathJoin
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open PerronPathLift AnalyticJointError
open IntegralRounding (magnitude)
open AddCommMonoid (zero_add)
open LayerSymbol.Laws
attribute [local instance] Semiring.natCast Ring.intCast
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {d h : Nat} {ρ : K} {r : {x : K // 0≤x}}

/-- Right translation changes the absolute norm bound and modulus by
at most a fixed bound on the translating unit and its inverse. -/
theorem right_translate (arch : Arch K) {L : K → Unit K d r} (H : UniformAbs L)
    (u : Unit K d r) : UniformAbs (fun s=>L s*u) := by
  obtain ⟨B,Bp,Bu,Bv⟩ := u.bounded
  obtain ⟨C,Cp,Cf⟩ := H.bounded
  constructor
  · refine ⟨C*B,OrderedRing.mul_nonneg Cp Bp,fun s hs=>?_⟩
    have hb := Cf s hs
    change NormBound r.val (C*B) (compose (L s).f u.f) ∧
      NormBound r.val (C*B) (compose u.g (L s).g)
    exact ⟨norm_mul r.property Bp hb.1 Bu,
      norm_mono (norm_mul r.property Cp Bv hb.2) (by grind)⟩
  · intro ε ep
    obtain ⟨e,he,eb⟩ := arch.small ε ep B Bp
    obtain ⟨η,ηp,M⟩ := H.uniform e he
    refine ⟨η,ηp,fun s t hs ht st=>?_⟩
    have q := M s t hs ht st
    change NormBound r.val ε (sub (compose (L t).f u.f) (compose (L s).f u.f)) ∧
      NormBound r.val ε (sub (compose u.g (L t).g) (compose u.g (L s).g))
    rw [←mul_sub_left,←mul_sub_right]
    exact ⟨norm_mono (norm_mul r.property Bp q.1 Bu) (by grind),
      norm_mono (norm_mul r.property (by grind) Bv q.2) eb⟩

/-- Common parametrization with the first path on the first half and
second on the second half. -/
def join (L R : K → Unit K d r) (s : K) : Unit K d r :=
  if s+s≤1 then L (s+s) else R (s+s-1)

omit [DecidableLE K] in
theorem left_param {s : K} (hs : OnInterval s) (h : s+s≤1) : OnInterval (s+s) :=
  ⟨by have := hs.1; grind,h⟩

omit [DecidableLE K] in
theorem right_param {s : K} (hs : OnInterval s) (h : ¬s+s≤1) : OnInterval (s+s-1) :=
  ⟨by grind,by have := hs.2; grind⟩

theorem join_zero (L R : K → Unit K d r) : join L R 0=L 0 := by
  unfold join
  have t := OrderedRing.zero_le_one (R:=K)
  rw [zero_add,if_pos t]

theorem join_one (L R : K → Unit K d r) : join L R 1=R 1 := by
  unfold join
  have p := OrderedRing.zero_lt_one (R:=K)
  rw [if_neg (by grind),show (1:K)+1-1=1 by grind]

theorem join_prop (L R : K → Unit K d r) (P : Unit K d r → Prop)
    (lf : ∀ s, OnInterval s → P (L s)) (rf : ∀ s, OnInterval s → P (R s)) :
    ∀ s, OnInterval s → P (join L R s) := by
  intro s hs
  unfold join
  split
  · rename_i h; exact lf _ (left_param hs h)
  · rename_i h; exact rf _ (right_param hs h)

theorem sub_triangle {A B C : M K d} {x y : K}
    (AB : NormBound r.val x (sub A B)) (BC : NormBound r.val y (sub B C)) :
    NormBound r.val (x+y) (sub A C) := by
  have eq : sub A C=add (sub A B) (sub B C) := by
    funext i j n; unfold sub add neg; grind
  rw [eq]; exact norm_add r.property AB BC

theorem sub_reverse {A B : M K d} {x : K} (AB : NormBound r.val x (sub A B)) :
    NormBound r.val x (sub B A) := by
  have eq : sub B A=neg (sub A B) := by
    funext i j n; unfold sub add neg; grind
  rw [eq]; exact norm_neg AB

theorem mag_double (s t : K) : magnitude ((t+t)-(s+s))=2*magnitude (t-s) := by
  rw [show (t+t)-(s+s)=(2:K)*(t-s) by grind,mag_mul]
  unfold magnitude
  have p := OrderedRing.zero_le_one (R:=K)
  rw [if_pos (by grind : (0:K)≤2)]

theorem cross_magnitudes {s t : K} (sh : s+s≤1) (th : ¬t+t≤1) :
    magnitude (1-(s+s))≤2*magnitude (t-s) ∧ magnitude (t+t-1)≤2*magnitude (t-s) := by
  unfold magnitude
  rw [if_pos (by grind : 0≤1-(s+s)),if_pos (by grind : 0≤t-s),if_pos (by grind : 0≤t+t-1)]
  constructor <;> grind

/-- The two mixed-half differences are split at the agreed endpoint. -/
theorem join_abs (arch : Arch K) {L R : K → Unit K d r}
    (l : UniformAbs L) (u : UniformAbs R) (atEq : L 1=R 0) : UniformAbs (join L R) := by
  constructor
  · obtain ⟨B,bp,bd⟩ := l.bounded
    obtain ⟨C,cp,cd⟩ := u.bounded
    refine ⟨B+C,by grind,?_⟩
    apply join_prop L R (fun x=> NormBound r.val (B+C) x.f ∧ NormBound r.val (B+C) x.g)
    · intro s hs
      exact ⟨norm_mono (bd s hs).1 (by grind),norm_mono (bd s hs).2 (by grind)⟩
    · intro s hs
      exact ⟨norm_mono (cd s hs).1 (by grind),norm_mono (cd s hs).2 (by grind)⟩
  · intro ε ep
    obtain ⟨a,ap,ae⟩ := arch.small ε ep 2 (by have := OrderedRing.zero_le_one (R:=K); grind)
    obtain ⟨b,bp,bl⟩ := l.uniform a ap
    obtain ⟨c,cp,cr⟩ := u.uniform a ap
    let m := if b≤c then b else c
    have mp : 0<m := by unfold m; split <;> grind
    have mb : m≤b := by unfold m; split <;> grind
    have mc : m≤c := by unfold m; split <;> grind
    obtain ⟨η,ηp,ηm⟩ := arch.small m mp 2 (by have := OrderedRing.zero_le_one (R:=K); grind)
    have ae' : a≤ε := by grind
    have one : OnInterval (1:K) := ⟨OrderedRing.zero_le_one,by grind⟩
    have zero : OnInterval (0:K) := ⟨by grind,OrderedRing.zero_le_one⟩
    have dist (s t : K) (near : magnitude (t-s)≤η) : 2*magnitude (t-s)≤m := by
      exact IsPreorder.le_trans _ _ _
        (OrderedRing.mul_le_mul_of_nonneg_left near (by have := OrderedRing.zero_le_one (R:=K); grind)) ηm
    have cross (s t : K) (hs : OnInterval s) (ht : OnInterval t) (sh : s+s≤1) (th : ¬t+t≤1)
        (st : magnitude (t-s)≤η) : NormBound r.val ε (sub (R (t+t-1)).f (L (s+s)).f) ∧
          NormBound r.val ε (sub (R (t+t-1)).g (L (s+s)).g) := by
      have ⟨j,k⟩ := cross_magnitudes sh th
      have Lnear := bl (s+s) 1 (left_param hs sh) one (by have := dist s t st; grind)
      have Rnear := cr 0 (t+t-1) zero (right_param ht th) (by
        rw [show t+t-1-0=t+t-1 by grind]; have := dist s t st; grind)
      rw [atEq] at Lnear
      exact ⟨norm_mono (sub_triangle Rnear.1 Lnear.1) (show a+a≤ε by grind only),
        norm_mono (sub_triangle Rnear.2 Lnear.2) (show a+a≤ε by grind only)⟩
    refine ⟨η,ηp,fun s t hs ht st=>?_⟩
    unfold join
    by_cases sh : s+s≤1 <;> by_cases th : t+t≤1
    · rw [if_pos sh,if_pos th]
      have q := bl _ _ (left_param hs sh) (left_param ht th) (by rw [mag_double]; have := dist s t st; grind)
      exact ⟨norm_mono q.1 ae',norm_mono q.2 ae'⟩
    · rw [if_pos sh,if_neg th]
      exact cross s t hs ht sh th st
    · rw [if_neg sh,if_pos th]
      have ts : magnitude (s-t)≤η := by
        rw [show s-t= -(t-s) by grind,SeriesInverse.mag_neg]; exact st
      have q := cross t s ht hs th sh ts
      exact ⟨sub_reverse q.1,sub_reverse q.2⟩
    · rw [if_neg sh,if_neg th]
      have q := cr _ _ (right_param hs sh) (right_param ht th) (by
        rw [show (t+t-1)-(s+s-1)=(t+t)-(s+s) by grind,mag_double]; have := dist s t st; grind)
      exact ⟨norm_mono q.1 ae',norm_mono q.2 ae'⟩

#print axioms right_translate
#print axioms join_abs
end SFTDimension.PerronPathJoin
