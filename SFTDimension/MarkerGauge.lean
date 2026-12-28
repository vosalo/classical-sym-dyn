import SFTDimension.FiniteTimeLocalization

/-! Arithmetic of redistributing one prime factor between marked vertices.
The input weights are integer prime valuations of positive return counts.
Absent return types are omitted. Zero-weight closed walks are invariant
under a gauge change with nonnegative resulting weights. -/
namespace SFTDimension.MarkerGauge

def indicator (x : Int) : Int := if 0 < x then 1 else 0
def lower (x : Int) : Int := x-indicator x

theorem layer_edge (a b x y : Int) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (rel : a-b=x-y) :
    0 ≤ a-indicator x+indicator y ∧
    (a-indicator x+indicator y)-b=lower x-lower y := by
  unfold lower indicator
  by_cases hx : 0<x <;> by_cases hy : 0<y <;> simp [hx,hy] <;> omega

theorem layer_departure (a b x : Int) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (rel : a-b=x) : 0 ≤ a-indicator x ∧ a-indicator x-b=lower x := by
  unfold lower indicator
  by_cases hx : 0<x <;> simp [hx] <;> omega

theorem layer_arrival (a b x : Int) (ha : 0 ≤ a)
    (rel : a-b= -x) :
    0 ≤ a+indicator x ∧ a+indicator x-b= -(lower x) := by
  unfold lower indicator
  by_cases hx : 0<x <;> simp [hx] <;> omega

theorem exit_positive (a b x y : Int) (hb : 0 ≤ b)
    (rel : a-b=x-y) (hx : 0<x) (hy : y≤0) : 0<a := by omega

theorem depart_positive (a b x : Int) (hb : 0≤b) (rel : a-b=x) (hx : 0<x) :
    0<a := by omega

theorem lower_zero (x : Int) (h : x=0) : lower x=0 := by simp [lower,indicator,h]

theorem lower_nonpos (x : Int) (h : x≤0) : lower x=x := by
  simp [lower,indicator,show ¬ 0<x by omega]

theorem lower_pos (x : Int) (h : 0<x) : lower x=x-1 := by simp [lower,indicator,h]

private theorem mono_prefix (v : Nat → Int) (n k : Nat)
    (h : ∀ i, i<n → v i ≤ v (i+1)) (hk : k≤n) : v 0 ≤ v k := by
  induction k with
  | zero => omega
  | succ k ih => have := ih (by omega); have := h k (by omega); omega

private theorem mono_suffix (v : Nat → Int) (n k : Nat)
    (h : ∀ i, i<n → v i ≤ v (i+1)) (hk : k≤n) : v k ≤ v n := by
  have x := mono_prefix (fun i => v (k+i)) (n-k) (n-k)
    (fun i hi => by
      have := h (k+i) (by omega)
      simpa [Nat.add_assoc] using this) (by omega)
  simpa [show k+(n-k)=n by omega] using x

/-- On a closed walk all of whose source-side weights vanish, both
nonnegative target weights and the potential variation vanish. -/
theorem zero_cycle (v a b : Nat → Int) (n : Nat) (close : v n=v 0)
    (zero : ∀ k, k<n → a k=0) (pos : ∀ k, k<n → 0≤b k)
    (rel : ∀ k, k<n → a k-b k=v k-v (k+1)) :
    (∀ k, k≤n → v k=v 0) ∧ (∀ k, k<n → b k=0) := by
  have h (k : Nat) (hk : k<n) : v k≤v (k+1) := by
    have := zero k hk
    have := pos k hk
    have := rel k hk
    omega
  have c (k : Nat) (hk : k≤n) : v k=v 0 := by
    have := mono_prefix v n k h hk
    have := mono_suffix v n k h hk
    omega
  refine ⟨c,fun k hk => ?_⟩
  have x := rel k hk
  rw [zero k hk,c k (by omega),c (k+1) (by omega)] at x
  omega

/-- Thus one positive layer neither creates nor removes any zero
cycles, even if it changes which individual edges have weight zero. -/
theorem layer_zero_cycle_iff (v a : Nat → Int) (n : Nat) (close : v n=v 0)
    (h : ∀ k, k<n → 0≤a k)
    (g : ∀ k, k<n → 0≤a k-indicator (v k)+indicator (v (k+1))) :
    (∀ k, k<n → a k=0) ↔
    (∀ k, k<n → a k-indicator (v k)+indicator (v (k+1))=0) := by
  let c (k : Nat) := a k-indicator (v k)+indicator (v (k+1))
  have cl : indicator (v n)=indicator (v 0) := congrArg indicator close
  constructor
  · intro z
    exact (zero_cycle (fun k => indicator (v k)) a c n cl z g
      (fun k _ => by dsimp [c]; omega)).2
  · intro z
    exact (zero_cycle (fun k => -indicator (v k)) c a n
      (by dsimp; rw [cl]) z h (fun k _ => by dsimp [c]; omega)).2

/-! The finite bound on the number of consecutive bad returns is a
pigeonhole theorem, not an assumption of topological sorting. -/
def CycleCondition {V : Type} (bad : V → V → Prop) (x : V → Int) : Prop :=
  ∀ (v : Nat→V) (n : Nat), 0<n → v n=v 0 →
    (∀ k, k<n → bad (v k) (v (k+1))) → x (v 0)=0

theorem active_path_bound {V : Type} (l : List V) (all : ∀ v, v∈l)
    {bad : V→V→Prop} {x : V→Int} (h : CycleCondition bad x)
    (v : Nat→V) (n : Nat) (p : ∀ k, k<n → bad (v k) (v (k+1)))
    (active : ∀ k, k≤n → x (v k) ≠ 0) : n<l.length := by
  by_cases le : n<l.length
  · exact le
  · obtain ⟨i,j,ij,jl,e⟩ := FiniteTimeLocalization.repeats_bounded l v (fun k _ => all _)
    have z := h (fun k => v (i+k)) (j-i) (by omega)
      (by simpa [show i+(j-i)=j by omega] using e.symm)
      (fun k hk => by
        have := p (i+k) (by omega)
        simpa [Nat.add_assoc] using this)
    exact False.elim (active i (by omega) (by simpa using z))

end SFTDimension.MarkerGauge
