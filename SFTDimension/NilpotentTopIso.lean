import SFTDimension.BetweenLattices

/-!
For bounded nilpotent additive operators, isomorphisms on the top
quotients K_s/(K_{s-1}+N K_{s+1}) detect isomorphisms of the entire
module, without any freeness, rank, or rationalization assumptions.
All quotient statements are written using explicit representatives.
Moreover, top-surjectivity alone lifts on EACH kernel K_s.

This abstract lemma supplies the lift step in the split-model
recognition part of the arithmetic algorithm.
-/
namespace SFTDimension.NilpotentTopIso

open Lean.Grind BetweenLattices AddCommMonoid AddCommGroup
variable {V W : Type} [IntModule V] [IntModule W]
variable {J : V → V} {N : W → W} {f : V → W} {t : Nat}

def Ker (J : V → V) (s : Nat) (x : V) : Prop := iter J s x = 0

def Lower (J : V → V) (s : Nat) (x : V) : Prop :=
  ∃ u v, Ker J (s-1) u ∧ Ker J (s+1) v ∧ x = u + J v

def TopSurj (J : V → V) (N : W → W) (f : V → W) (t : Nat) : Prop :=
  ∀ s, 0 < s → s ≤ t → ∀ y, Ker N s y →
   ∃ x u v, Ker J s x ∧ Ker N (s-1) u ∧ Ker N (s+1) v ∧ y = f x + (u + N v)

def TopInj (J : V → V) (N : W → W) (f : V → W) (t : Nat) : Prop :=
  ∀ s, 0 < s → s ≤ t → ∀ x, Ker J s x → Lower N s (f x) → Lower J s x

theorem power_zero (lin : Additive J) (i : Nat) : iter J i 0 = 0 :=
  (lin.power i).zero

theorem Ker.mono (lin : Additive J) {s r : Nat} {x : V}
    (h : Ker J s x) (le : s ≤ r) : Ker J r x := by
  have eq : r = s+(r-s) := by omega
  unfold Ker at *
  rw [eq,iter_add,h,power_zero lin]

theorem Ker.shift (lin : Additive J) {s i : Nat} {x : V}
    (h : Ker J s x) : Ker J (s-i) (iter J i x) := by
  unfold Ker
  rw [←iter_add]
  exact h.mono lin (by omega)

theorem Ker.plus (lin : Additive J) {s : Nat} {x y : V}
    (hx : Ker J s x) (hy : Ker J s y) : Ker J s (x+y) := by
  unfold Ker at *
  rw [lin.power s _ _,hx,hy,zero_add]

theorem Ker.minus (lin : Additive J) {s : Nat} {x y : V}
    (hx : Ker J s x) (hy : Ker J s y) : Ker J s (x + -y) := by
  unfold Ker at *
  rw [lin.power s _ _,(lin.power s).neg, hx,hy]
  grind

omit [IntModule V] [IntModule W] in
theorem commute_iter (comm : ∀ x, f (J x) = N (f x)) (i : Nat) (x : V) :
    f (iter J i x) = iter N i (f x) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [iter,iter,comm,ih]

theorem Ker.map (lin : Additive f) (comm : ∀ x, f (J x) = N (f x))
    {s : Nat} {x : V} (h : Ker J s x) : Ker N s (f x) := by
  unfold Ker at *
  rw [←commute_iter comm,h,lin.zero]

/-- Every shifted kernel vector lifts with its annihilating bound. -/
theorem lift_shift (jlin : Additive J) (nlin : Additive N) (flin : Additive f)
    (comm : ∀ x, f (J x) = N (f x))
    (nil : ∀ y, Ker N t y) (top : TopSurj J N f t)
    (fuel s i : Nat) (hs : s ≤ t) (y : W)
    (hy : Ker N s y) (long : s+t ≤ fuel + 2*i+1) :
    ∃ x, Ker J (s-i) x ∧ f x = iter N i y := by
  induction fuel generalizing s i y with
  | zero =>
    have le : s ≤ i := by omega
    exact ⟨0,power_zero jlin _,by rw [flin.zero,hy.mono nlin le]⟩
  | succ fuel ih =>
    by_cases small : s ≤ i
    · exact ⟨0,power_zero jlin _,by rw [flin.zero,hy.mono nlin small]⟩
    obtain ⟨a,u,v,ha,hu,hv,eq⟩ := top s (by omega) hs y hy
    have hv' : Ker N (min t (s+1)) v := by
      rcases Nat.le_total t (s+1) with hi|hi
      · rw [Nat.min_eq_left hi]; exact nil v
      · rw [Nat.min_eq_right hi]; exact hv
    obtain ⟨b,hb,eb⟩ := ih (s-1) i (by omega) u hu (by omega)
    obtain ⟨c,hc,ec⟩ := ih (min t (s+1)) (i+1) (by omega) v hv' (by omega)
    refine ⟨iter J i a + (b+c), (ha.shift jlin).plus jlin ((hb.mono jlin (by omega)).plus jlin (hc.mono jlin (by omega))), ?_⟩
    rw [flin _ _,flin _ _,commute_iter comm,eb,ec,eq,nlin.power i _ _,nlin.power i _ _,turn]
    rfl

theorem lift_kernel (jlin : Additive J) (nlin : Additive N) (flin : Additive f)
    (comm : ∀ x, f (J x) = N (f x)) (nil : ∀ y, Ker N t y)
    (top : TopSurj J N f t) {s : Nat} (hs : s ≤ t) (y : W) (hy : Ker N s y) :
    ∃ x, Ker J s x ∧ f x = y := by
  have h := lift_shift jlin nlin flin comm nil top (2*t) s 0 hs y hy (by omega)
  simpa [iter] using h

/-- Adjust a top-kernel decomposition to lie entirely in the
kernel of f. Crucial point: lift on K_s, not merely on the whole
target. -/
theorem kernel_lower (jlin : Additive J) (nlin : Additive N) (flin : Additive f)
    (comm : ∀ x, f (J x) = N (f x)) (nil : ∀ y, Ker N t y)
    (surj : TopSurj J N f t) (inj : TopInj J N f t)
    {s : Nat} (hs : 0 < s) (ht : s ≤ t) {x : V}
    (hx : Ker J s x) (fx : f x = 0) :
    ∃ u v, Ker J (s-1) u ∧ Ker J (s+1) v ∧ f u = 0 ∧ f v = 0 ∧ x = u + J v := by
  have lo : Lower N s (f x) := ⟨0,0,power_zero nlin _,power_zero nlin _,by rw [fx,nlin.zero,zero_add]⟩
  obtain ⟨u,v,hu,hv,eq⟩ := inj s hs ht x hx lo
  have fv : Ker N s (f v) := by
    have e : iter N (s-1) (f x) = iter N (s-1) 0 :=
      congrArg (fun z => iter N (s-1) z) fx
    have hu' : iter N (s-1) (f u) = 0 := Ker.map flin comm hu
    rw [eq,flin _ _,comm,nlin.power (s-1) _ _,hu',zero_add,turn,power_zero nlin] at e
    change iter N (s-1+1) (f v) = 0 at e
    simpa [show s-1+1=s by omega] using e
  obtain ⟨w,hw,ew⟩ := lift_kernel jlin nlin flin comm nil surj ht (f v) fv
  have hw' : Ker J (s-1) (J w) := by
    unfold Ker
    rw [turn]
    change iter J (s-1+1) w = 0
    simpa [show s-1+1=s by omega] using hw
  refine ⟨u+J w,v + -w,hu.plus jlin hw',(hv.minus jlin (hw.mono jlin (by omega))),?_,?_,?_⟩
  · rw [flin _ _,comm,ew]
    rw [eq,flin _ _,comm] at fx
    exact fx
  · rw [flin _ _,flin.neg,ew]
    grind
  · rw [jlin _ _,jlin.neg]
    grind

theorem kill_shift (jlin : Additive J) (nlin : Additive N) (flin : Additive f)
    (comm : ∀ x, f (J x) = N (f x))
    (jnil : ∀ x, Ker J t x) (nnil : ∀ y, Ker N t y)
    (surj : TopSurj J N f t) (inj : TopInj J N f t)
    (fuel s i : Nat) (hs : s ≤ t) (x : V)
    (hx : Ker J s x) (fx : f x = 0) (long : s+t ≤ fuel + 2*i+1) :
    iter J i x = 0 := by
  induction fuel generalizing s i x with
  | zero => exact hx.mono jlin (by omega)
  | succ fuel ih =>
    by_cases small : s ≤ i
    · exact hx.mono jlin small
    obtain ⟨u,v,hu,hv,fu,fv,eq⟩ := kernel_lower jlin nlin flin comm nnil surj inj (by omega) hs hx fx
    have hv' : Ker J (min t (s+1)) v := by
      rcases Nat.le_total t (s+1) with hi|hi
      · rw [Nat.min_eq_left hi]; exact jnil v
      · rw [Nat.min_eq_right hi]; exact hv
    rw [eq,jlin.power i _ _,turn,ih (s-1) i (by omega) u hu fu (by omega),zero_add]
    exact ih (min t (s+1)) (i+1) (by omega) v hv' fv (by omega)

/-- Top quotients detect isomorphism even over nonprincipal orders. -/
theorem bijective_of_tops (jlin : Additive J) (nlin : Additive N) (flin : Additive f)
    (comm : ∀ x, f (J x) = N (f x)) (jnil : ∀ x, Ker J t x) (nnil : ∀ y, Ker N t y)
    (surj : TopSurj J N f t) (inj : TopInj J N f t) :
    Function.Injective f ∧ Function.Surjective f := by
  constructor
  · intro x y he
    have z : f (x + -y) = 0 := by rw [flin _ _,flin.neg,he]; grind
    have h := kill_shift jlin nlin flin comm jnil nnil surj inj (2*t) t 0 (by omega)
      (x + -y) (jnil _) z (by omega)
    change x + -y = 0 at h
    grind
  · intro y
    obtain ⟨x,_,e⟩ := lift_kernel jlin nlin flin comm nnil surj (Nat.le_refl t) y (nnil y)
    exact ⟨x,e⟩


/-- A bijection commuting with the operators is a bijection on each
kernel and on each of the top quotients. -/
theorem tops_of_bijective (nlin : Additive N) (flin : Additive f)
    (comm : ∀ x, f (J x) = N (f x))
    (inj : Function.Injective f) (surj : Function.Surjective f) :
    TopSurj J N f t ∧ TopInj J N f t := by
  have lift (s : Nat) (y : W) (hy : Ker N s y) : ∃ x, Ker J s x ∧ f x = y := by
    obtain ⟨x, e⟩ := surj y
    refine ⟨x,?_,e⟩
    apply inj
    rw [commute_iter comm,e,flin.zero]
    exact hy
  constructor
  · intro s _ _ y hy
    obtain ⟨x,hx,e⟩ := lift s y hy
    exact ⟨x,0,0,hx,power_zero nlin _,power_zero nlin _,by rw [nlin.zero,zero_add,add_zero,e]⟩
  · intro s _ _ x _ lo
    obtain ⟨u,v,hu,hv,eq⟩ := lo
    obtain ⟨a,ha,ea⟩ := lift _ u hu
    obtain ⟨b,hb,eb⟩ := lift _ v hv
    refine ⟨a,b,ha,hb,inj ?_⟩
    rw [flin _ _,comm,ea,eb]
    exact eq

theorem bijective_iff_top (jlin : Additive J) (nlin : Additive N) (flin : Additive f)
    (comm : ∀ x, f (J x) = N (f x)) (jnil : ∀ x, Ker J t x) (nnil : ∀ y, Ker N t y) :
    (Function.Injective f ∧ Function.Surjective f) ↔ TopSurj J N f t ∧ TopInj J N f t :=
  ⟨fun h => tops_of_bijective nlin flin comm h.1 h.2,
    fun h => bijective_of_tops jlin nlin flin comm jnil nnil h.1 h.2⟩

end SFTDimension.NilpotentTopIso
