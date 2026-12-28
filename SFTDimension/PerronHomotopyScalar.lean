import SFTDimension.PerronPathLift

/-! Bounded Lipschitz functions on the closed interval, over the ordered
coefficient field. No compactness or completeness axiom is used. -/
namespace SFTDimension.PerronHomotopyScalar
open Lean.Grind Semiring Std SeriesInverse SeriesDeterminant AnalyticMatrix
open PerronPathLift Field.IsOrdered
open IntegralRounding (magnitude sum sum_zero sum_add)
attribute [local instance] Semiring.natCast Ring.intCast
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]

def Lip (f : K → K) : Prop :=
  ∃ B C, 0≤B ∧ 0≤C ∧
    (∀ s, OnInterval s → magnitude (f s)≤B) ∧
    ∀ s t, OnInterval s → OnInterval t →
       magnitude (f t-f s)≤C*magnitude (t-s)

theorem mag_zero' : magnitude (0:K)=0 := by unfold magnitude; rw [if_pos (by grind)]
omit [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem mag_of_nonneg {a : K} (ha : 0≤a) : magnitude a=a := if_pos ha
theorem mag_sub (a b : K) : magnitude (a-b)≤magnitude a+magnitude b := by
  rw [show a-b=a+(-b) by grind]
  exact mag_neg b ▸ mag_add a (-b)

theorem Lip.const (c : K) : Lip (fun _=>c) := by
  refine ⟨magnitude c,0,mag_nonneg _,by grind,fun _ _=>IsPreorder.le_refl _,?_⟩
  intro s t _ _
  rw [show c-c=0 by grind,zero_mul,mag_zero']; exact IsPreorder.le_refl _

theorem Lip.parameter : Lip (fun s : K => s) := by
  refine ⟨1,1,by grind,by grind,fun s hs=>?_,fun s t _ _=>?_⟩
  · rw [mag_of_nonneg hs.1]; exact hs.2
  · rw [one_mul]; exact IsPreorder.le_refl _

theorem Lip.add {f g : K → K} (hf : Lip f) (hg : Lip g) :
    Lip (fun s=>f s+g s) := by
  obtain ⟨B,C,b,c,fb,fc⟩ := hf
  obtain ⟨D,E,d,e,gb,gc⟩ := hg
  refine ⟨B+D,C+E,by grind,by grind,fun s hs=>?_,fun s t hs ht=>?_⟩
  · exact IsPreorder.le_trans _ _ _ (mag_add _ _) (OrderedAdd.add_le_add (fb s hs) (gb s hs))
  · rw [show f t+g t-(f s+g s)=(f t-f s)+(g t-g s) by grind,
      right_distrib]
    exact IsPreorder.le_trans _ _ _ (mag_add _ _) (OrderedAdd.add_le_add (fc s t hs ht) (gc s t hs ht))

theorem Lip.neg {f : K → K} (hf : Lip f) : Lip (fun s=> -f s) := by
  obtain ⟨B,C,b,c,fb,fc⟩ := hf
  refine ⟨B,C,b,c,fun s hs=>?_,fun s t hs ht=>?_⟩
  · rw [mag_neg]; exact fb s hs
  · rw [show -f t- -f s= -(f t-f s) by grind,mag_neg]; exact fc s t hs ht

theorem Lip.sub {f g : K → K} (hf : Lip f) (hg : Lip g) :
    Lip (fun s=>f s-g s) := by
  have q := hf.add hg.neg
  exact (show (fun s=>f s+ -g s)=(fun s=>f s-g s) by funext s; grind) ▸ q

theorem Lip.mul {f g : K → K} (hf : Lip f) (hg : Lip g) :
    Lip (fun s=>f s*g s) := by
  obtain ⟨B,C,b,c,fb,fc⟩ := hf
  obtain ⟨D,E,d,e,gb,gc⟩ := hg
  have nn : 0≤C*D+B*E := by
    have := OrderedRing.mul_nonneg c d
    have := OrderedRing.mul_nonneg b e
    grind
  refine ⟨B*D,C*D+B*E,OrderedRing.mul_nonneg b d,nn,fun s hs=>?_,fun s t hs ht=>?_⟩
  · rw [mag_mul]
    exact IsPreorder.le_trans _ _ _ (OrderedRing.mul_le_mul_of_nonneg_right (fb s hs) (mag_nonneg _))
      (OrderedRing.mul_le_mul_of_nonneg_left (gb s hs) b)
  · rw [show f t*g t-f s*g s=(f t-f s)*g s+f t*(g t-g s) by grind]
    apply IsPreorder.le_trans _ _ _ (mag_add _ _) ?_
    rw [mag_mul,mag_mul,right_distrib]
    apply OrderedAdd.add_le_add
    · have h := OrderedRing.mul_le_mul_of_nonneg_right (fc s t hs ht) (mag_nonneg (g s))
      have h' := OrderedRing.mul_le_mul_of_nonneg_left (gb s hs) (OrderedRing.mul_nonneg c (mag_nonneg (t-s)))
      have eq : C*magnitude (t-s)*D=C*D*magnitude (t-s) := by grind
      rw [←eq]; exact IsPreorder.le_trans _ _ _ h h'
    · have h := OrderedRing.mul_le_mul_of_nonneg_right (fb t ht) (mag_nonneg (g t-g s))
      have h' := OrderedRing.mul_le_mul_of_nonneg_left (gc s t hs ht) b
      have eq : B*(E*magnitude (t-s))=B*E*magnitude (t-s) := by grind
      rw [←eq]; exact IsPreorder.le_trans _ _ _ h h'

theorem Lip.pow {f : K → K} (hf : Lip f) (n : Nat) : Lip (fun s=>f s^n) := by
  induction n with
  | zero => simpa only [pow_zero] using Lip.const (1:K)
  | succ n ih => simpa only [pow_succ] using ih.mul hf

theorem Lip.sum {d : Nat} (f : Fin d → K → K) (h : ∀ i, Lip (f i)) :
    Lip (fun s=>sum d (fun i=>f i s)) := by
  induction d with
  | zero => exact Lip.const 0
  | succ d ih =>
    change Lip (fun s=>IntegralRounding.sum d (fun i=>f i.castSucc s)+f (Fin.last d) s)
    exact (ih (fun i=>f i.castSucc) (fun i=>h i.castSucc)).add (h (Fin.last d))

theorem Lip.inv {f : K → K} (hf : Lip f) {m : K} (mp : 0<m)
    (lower : ∀ s, OnInterval s → m≤f s) : Lip (fun s=> (f s)⁻¹) := by
  obtain ⟨B,C,b,c,fb,fc⟩ := hf
  have mp' : 0<m⁻¹ := inv_pos_iff.mpr mp
  have mn : m≠0 := by grind
  have fb' (s : K) (hs : OnInterval s) : 0<f s := by have := lower s hs; grind
  have fi (s : K) (hs : OnInterval s) : 0<(f s)⁻¹ := inv_pos_iff.mpr (fb' s hs)
  have fne (s : K) (hs : OnInterval s) : f s≠0 := by have := fb' s hs; grind
  have bound (s : K) (hs : OnInterval s) : magnitude ((f s)⁻¹)≤m⁻¹ := by
    rw [mag_of_nonneg (show 0≤(f s)⁻¹ by have := fi s hs; grind)]
    have q := OrderedRing.mul_le_mul_of_nonneg_right (lower s hs) (show 0≤(f s)⁻¹ by have := fi s hs; grind)
    rw [Field.mul_inv_cancel (fne s hs)] at q
    have p := OrderedRing.mul_le_mul_of_nonneg_left q (show 0≤m⁻¹ by grind)
    rw [←mul_assoc,show m⁻¹*m=(1:K) by rw [CommSemiring.mul_comm,Field.mul_inv_cancel mn]] at p
    grind
  have cn := OrderedRing.mul_nonneg c (OrderedRing.mul_nonneg (show 0≤m⁻¹ by grind) (show 0≤m⁻¹ by grind))
  refine ⟨m⁻¹,C*(m⁻¹*m⁻¹),by grind,cn,bound,?_⟩
  intro s t hs ht
  have eq : (f t)⁻¹-(f s)⁻¹= (f s-f t)*((f s)⁻¹*(f t)⁻¹) := by
    have q := Field.mul_inv_cancel (fne s hs)
    have p := Field.mul_inv_cancel (fne t ht)
    grind
  rw [eq,mag_mul,mag_mul]
  have z : magnitude (f s-f t)=magnitude (f t-f s) := by
    rw [show f s-f t= -(f t-f s) by grind,mag_neg]
  rw [z]
  have p := OrderedRing.mul_le_mul_of_nonneg_right (fc s t hs ht)
      (OrderedRing.mul_nonneg (mag_nonneg ((f s)⁻¹)) (mag_nonneg ((f t)⁻¹)))
  have p' := OrderedRing.mul_le_mul_of_nonneg_right (bound s hs) (mag_nonneg ((f t)⁻¹))
  have q := OrderedRing.mul_le_mul_of_nonneg_left (bound t ht) (show 0≤m⁻¹ by grind)
  have q' := OrderedRing.mul_le_mul_of_nonneg_left (IsPreorder.le_trans _ _ _ p' q)
      (OrderedRing.mul_nonneg c (mag_nonneg (t-s)))
  have eq' : C*magnitude (t-s)*(m⁻¹*m⁻¹)=C*(m⁻¹*m⁻¹)*magnitude (t-s) := by grind
  rw [←eq']
  exact IsPreorder.le_trans _ _ _ p q'

theorem affine_lower (u : K) (up : 0<u) :
    ∃ m : K, 0<m ∧ ∀ s, OnInterval s → m≤1-s+s*u := by
  let m := if u≤1 then u else 1
  refine ⟨m,by unfold m; split <;> grind,?_⟩
  intro s hs
  unfold m
  split
  · next le =>
    have t := OrderedRing.mul_nonneg (show 0≤1-s by have := hs.2; grind)
       (show 0≤1-u by grind)
    grind
  · next le =>
    have t := OrderedRing.mul_nonneg hs.1 (show 0≤u-1 by grind)
    grind

theorem Lip.affine (u : K) : Lip (fun s => 1-s+s*u) :=
  (Lip.const (1:K)).sub Lip.parameter |>.add (Lip.parameter.mul (Lip.const u))

theorem Lip.affineInv (u : K) (up : 0<u) :
    Lip (fun s => (1-s+s*u)⁻¹) := by
  obtain ⟨m,mp,hm⟩ := affine_lower u up
  exact (Lip.affine u).inv mp hm

end SFTDimension.PerronHomotopyScalar
