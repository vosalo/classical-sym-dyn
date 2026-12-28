import SFTDimension.FlexLayer

/-! A moving flag certificate. Only the quotient scalars are specified.
The ambient operator can use arbitrary compatible or incompatible
projections. Earlier spaces need not carry saturated integral bases. -/
namespace SFTDimension.ClockTrace.Flex.Frame
open Lean.Grind Semiring OrderGraph OrderGraph.RationalCoordinate
open OrderGraph.FibreOperations OrderGraph.LocalizedCornerReadout
open OrderGraph.CoordinateClearance Signed FilteredRadical ShortLayer
open OrderGraph.Normalization (zero plus scale minus)
variable {n m K : Nat} {T : Setup n} {a : RingQ T} {p q s : Node m (count T)}
local notation "E" => End.encoding m
variable {A B : Lat m} {g h : Gauge m} {F G : U (End m)}
variable {u : Arrow (End.encoding m) p q} {v : Arrow (End.encoding m) p s}

variable {D b : Nat} {S : End m} {W V : Lat m}

structure LayerData (A W V : Lat m) (g : Gauge m) (S : End m) (K D b : Nat) where
  t : Rat
  r : Rat
  positive : 0<t
  nonneg : 0≤r
  budget : t≤((2*D*b:Nat):Rat)*r
  extend : ∀ x,W x→V x
  proper : ∃ x, ¬ W x
  quotient : ∀ x,V x→W (minus (S x) (scale t⁻¹ x))
  earlier : Generated A W g (((2*K:Nat):Rat)*r)
  outside : ∀ z,A z→¬W z→r≤g.len z
  short : Generated A V g ((K:Rat)*t)

structure Calibrated (A : Lat m) (g : Gauge m) (S : End m) (K D b : Nat) where
  f : Nat → Lat m
  len : Nat
  bound : len ≤ m
  space : ∀ i, Normalization.Space (f i)
  first : ∀ x, f 0 x → x=zero
  last : ∀ x, f len x
  layer : ∀ i, i<len → LayerData A (f i) (f (i+1)) g S K D b

theorem LayerData.lower (z : LayerData A W V g S K D b)
    (l : Super.Closed A) (hw : Normalization.Space W)
    (d : 0<m) (k : 0<K) {x : VecQ m} (hx : A x) (vx : V x) (nx : ¬W x) :
    1 ≤ ((gap m K * D * b:Nat):Rat)*g.len (S x) := by
  let y := scale (-z.t) (minus (S x) (scale z.t⁻¹ x))
  have hy : W y := hw.mul _ (z.quotient x vx)
  have e : scale z.t (S x)=minus x y := by
    funext j
    simp only [scale,minus,y]
    have := Rat.mul_inv_cancel _ (Rat.ne_of_gt z.positive)
    grind
  exact normalized_lower d k z.positive z.budget
    (z.earlier.separation l hw z.nonneg z.outside hx nx hy) _ e

def ontoLayer (S : End m) (W : Lat m) := ∀ y,W y→∃ x,W x ∧ S x=y

theorem LayerData.onto (z : LayerData A W V g S K D b)
    (hv : Normalization.Space V) (w : ontoLayer S W) : ontoLayer S V := by
  intro y hy
  let v := scale z.t y
  have h : V v := hv.mul _ hy
  have e : scale z.t⁻¹ v=y := by
    funext i; simp only [v,scale,←mul_assoc,Rat.inv_mul_cancel _ (Rat.ne_of_gt z.positive),one_mul]
  have err := z.quotient v h
  rw [e] at err
  obtain ⟨x,hx,t⟩ := w _ err
  refine ⟨minus v x,hv.sub h (z.extend x hx),?_⟩
  rw [S.lin.sub,t]; funext i; simp only [minus]; grind

theorem Calibrated.short_lower (z : Calibrated A g S K D b) (l : Super.Closed A)
    (d : 0<m) (k : 0<K) :
    Spanned A K (preGauge g S) ∧ Lower A (gap m K*D*b) (preGauge g S) := by
  let B (i : Nat) := (m+1)^i*K
  have go (i) (hi : i≤z.len) :
      ontoLayer S (z.f i) ∧ Generated A (z.f i) (preGauge g S) (B i:Rat) ∧
      ∀ x,z.f i x→A x→x≠zero→1≤((gap m K*D*b:Nat):Rat)*g.len (S x) := by
    induction i with
    | zero =>
      refine ⟨?_,?_,?_⟩
      · intro y h; rw [z.first y h]; exact ⟨zero,(z.space 0).zero,S.lin.zero⟩
      · intro Z h _ x a; rw [z.first x a]; exact h.zero
      · intro x a _ ne; exact (ne (z.first x a)).elim
    | succ i ih =>
      obtain ⟨o,j,a⟩ := ih (by omega)
      let t := z.layer i hi
      refine ⟨t.onto (z.space _) o,?_,?_⟩
      · have e : B (i+1)=(m+1)*B i := by
          unfold B; rw [Nat.pow_succ]; ac_rfl
        have u : K ≤ B i := by
          simpa [B] using Nat.mul_le_mul_right K (show 1≤(m+1)^i from Nat.pow_pos (by omega))
        rw [e]
        apply Generated.step l (z.space i) (z.space _) t.extend t.proper u S t.positive j t.short
        intro x hx
        obtain ⟨y,hy,sy⟩ := o _ (t.quotient x hx)
        refine ⟨y,hy,?_⟩
        rw [sy]; funext r; simp only [plus,minus]; grind
      · intro x vx hx ne
        by_cases w : z.f i x
        · exact a x w hx ne
        · exact t.lower l (z.space _) d k hx vx w
  obtain ⟨_,u,f⟩ := go z.len (Nat.le_refl _)
  have le : B z.len ≤ radius m K :=
    Nat.mul_le_mul_right K (Nat.pow_le_pow_right (by omega) z.bound)
  exact ⟨Generated.finish z.last (u.weaken (Rat.natCast_le_natCast.mpr le)),
    fun x=>f x (z.last x)⟩

theorem pre_control (u : Controlled (T:=T) p K g)
    (time : S*(E).time p=(E).time p*S)
    (mark : ∀ i,S*(E).mark p i=(E).mark p i*S) :
    Controlled (T:=T) p K (preGauge g S) := by
  have aux (t : End m) (comm : S*t=t*S) (h : controls K g t) :
      controls K (preGauge g S) t := by
    intro x; change g.len ((S*t) x)≤_
    rw [comm]; exact h (S x)
  exact ⟨aux _ time u.time,fun i=>aux _ (mark i) (u.mark i)⟩

#print axioms Calibrated.short_lower
end SFTDimension.ClockTrace.Flex.Frame
