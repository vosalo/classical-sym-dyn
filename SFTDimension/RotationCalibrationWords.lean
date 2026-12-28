import SFTDimension.RelativeFiniteCover

/-! Explicit polynomial calibration words for the isolated orbit of
length m. The left multiplier is already trivial in the relative
word quotient to arbitrarily high precision. The right multiplier
has the same ordinary jet, but at the layer m-1 its relative class is
the cyclic generator. No assertion of exact cyclic order is assumed. -/
namespace SFTDimension.LayerSymbol.Poly.Rotation
open Laws
variable {J : Type} [DecidableEq J]

def sh (p : Nat) (f : Nat → Int) (d : Nat) := if p≤d then f (d-p) else 0

@[simp] theorem sh_zero (f : Nat → Int) (d : Nat) : sh 0 f d=f d := by
  simp [sh]
theorem sh_add (p : Nat) (f g : Nat → Int) (d : Nat) :
    sh p (fun e=>f e+g e) d=sh p f d+sh p g d := by
  unfold sh; split <;> simp
theorem sh_sub (p : Nat) (f g : Nat → Int) (d : Nat) :
    sh p (fun e=>f e-g e) d=sh p f d-sh p g d := by
  unfold sh; split <;> simp
theorem sh_sh (p q : Nat) (f : Nat → Int) (d : Nat) :
    sh p (sh q f) d=sh (p+q) f d := by
  unfold sh
  by_cases h : p+q≤d
  · rw [if_pos (by omega),if_pos (by omega),if_pos h,show d-p-q=d-(p+q) by omega]
  · rw [if_neg h]
    by_cases h' : p≤d
    · rw [if_pos h',if_neg (by omega)]
    · rw [if_neg h']

def diff (m : Nat) (f : Nat → Int) := fun d=>f d-sh m f d

def relation (a : J) (m : Nat) (v : V J) : V J :=
  fun i d=>if i=a then diff m (v i) d else v i d

@[simp] theorem relation_self (a : J) (m : Nat) (v : V J) (d : Nat) :
    relation a m v a d=diff m (v a) d := by simp [relation]

theorem relation_other {a b : J} (ne : b≠a) (m : Nat) (v : V J) (d : Nat) :
    relation a m v b d=v b d := by simp [relation,ne]

theorem ep (i j : J) (ij : i≠j) (p : Nat) (v : V J) (d : Nat) :
    (E i j p).act v i d=v i d+sh p (v j) d := by simp [epos,ij,sh]
theorem em (i j : J) (ij : i≠j) (p : Nat) (v : V J) (d : Nat) :
    (E i j p)⁻¹.act v i d=v i d-sh p (v j) d := by simp [eneg,ij,sh]
theorem ep_other (i j : J) (ij : i≠j) {l : J} (ne : l≠i)
    (p : Nat) (v : V J) (d : Nat) :
    (E i j p).act v l d=v l d := by simp [epos,ij,ne]
theorem em_other (i j : J) (ij : i≠j) {l : J} (ne : l≠i)
    (p : Nat) (v : V J) (d : Nat) :
    (E i j p)⁻¹.act v l d=v l d := by simp [eneg,ij,ne]

def geom (m p : Nat) : Nat → (Nat → Int) → Nat → Int
  | 0,_,_ => 0
  | r+1,f,d => sh p f d+geom m (p+m) r f d

def geomWord (i j : J) (m p : Nat) : Nat → W J
  | 0 => 1
  | r+1 => E i j p * geomWord i j m (p+m) r

theorem geom_telescope (m p r : Nat) (f : Nat → Int) (d : Nat) :
    diff m (geom m p r f) d=sh p f d-sh (p+m*r) f d := by
  induction r generalizing p with
  | zero => simp [geom,diff,sh]
  | succ r ih =>
    simp only [diff,geom] at *
    rw [sh_add,sh_sh]
    have h := ih (p+m)
    rw [show p+m*(r+1)=p+m+m*r by simp [Nat.mul_succ]; omega]
    rw [show m+p=p+m by omega]
    omega

theorem geom_other (i j : J) (ij : i≠j) {l : J} (ne : l≠i) (m p r : Nat)
    (v : V J) (d : Nat) :
    (geomWord i j m p r).act v l d=v l d := by
  induction r generalizing p with
  | zero => rfl
  | succ r ih => simp only [geomWord,act_mul,ep_other i j ij ne,ih]

theorem geom_self (i j : J) (ij : i≠j) (m p r : Nat) (v : V J) (d : Nat) :
    (geomWord i j m p r).act v i d=v i d+geom m p r (v j) d := by
  induction r generalizing p with
  | zero => simp [geomWord,geom]
  | succ r ih =>
    simp only [geomWord,act_mul,ep i j ij,ih,geom,
      show (geomWord i j m (p+m) r).act v j=v j from
        funext (geom_other i j ij ij.symm m (p+m) r v)]
    omega

structure Pair (a : J) (m : Nat) where
  left : W J
  right : W J
  intertwine : ∀ v, left.act (relation a m v)=relation a m (right.act v)

def Pair.mul {a : J} {m : Nat} (P Q : Pair a m) : Pair a m :=
  ⟨P.left*Q.left,P.right*Q.right,fun v=>by
    simp only [act_mul,Q.intertwine,P.intertwine]⟩

def Pair.inv {a : J} {m : Nat} (P : Pair a m) : Pair a m :=
  ⟨P.left⁻¹,P.right⁻¹,fun v=>by
    have e := P.intertwine (P.right⁻¹.act v)
    rw [act_rev] at e
    rw [←e,rev_act]⟩

def upperWord (T : Triple J) (m p r : Nat) : W J :=
  E T.a T.b p * (E T.a T.b (p+m*r))⁻¹

def lowerWord (T : Triple J) (m p : Nat) : W J :=
  E T.b T.a p * (E T.b T.a (p+m))⁻¹

theorem upperWord_act (T : Triple J) (m p r : Nat) (v : V J) (d : Nat) :
    (upperWord T m p r).act v T.a d=v T.a d+sh p (v T.b) d-sh (p+m*r) (v T.b) d := by
  simp only [upperWord,act_mul,ep _ _ T.ab,em _ _ T.ab,
    show (E T.a T.b (p+m*r))⁻¹.act v T.b=v T.b from
      funext (em_other _ _ T.ab T.ab.symm _ _)]
  omega

theorem lowerWord_act (T : Triple J) (m p : Nat) (v : V J) (d : Nat) :
    (lowerWord T m p).act v T.b d=v T.b d+sh p (v T.a) d-sh (p+m) (v T.a) d := by
  simp only [lowerWord,act_mul,ep _ _ T.ab.symm,em _ _ T.ab.symm,
    show (E T.b T.a (p+m))⁻¹.act v T.a=v T.a from
      funext (em_other _ _ T.ab.symm T.ab _ _)]
  omega

def upper (T : Triple J) (m p r : Nat) : Pair T.a m where
  left := upperWord T m p r
  right := geomWord T.a T.b m p r
  intertwine v := by
    funext l d
    by_cases h:l=T.a
    · subst l
      rw [upperWord_act,relation_self,relation_self,
        show relation T.a m v T.b=v T.b from funext (relation_other T.ab.symm _ _),
        show (geomWord T.a T.b m p r).act v T.a=(fun d=>v T.a d+geom m p r (v T.b) d) from
          funext (geom_self _ _ T.ab _ _ _ _)]
      unfold diff
      rw [sh_add]
      have h := geom_telescope m p r (v T.b) d
      unfold diff at h
      dsimp only
      omega
    · simp only [relation_other h,upperWord,act_mul,ep_other _ _ T.ab h,
        em_other _ _ T.ab h,geom_other _ _ T.ab h]

def lower (T : Triple J) (m p : Nat) : Pair T.a m where
  left := E T.b T.a p
  right := lowerWord T m p
  intertwine v := by
    funext l d
    by_cases h:l=T.b
    · subst l
      rw [ep _ _ T.ab.symm,relation_other T.ab.symm,relation_other T.ab.symm,lowerWord_act,
        show relation T.a m v T.a=diff m (v T.a) from funext (relation_self _ _ _)]
      unfold diff
      rw [sh_sub,sh_sh]
      omega
    · simp only [ep_other _ _ T.ab.symm h,lowerWord,act_mul]
      by_cases z:l=T.a
      · subst l
        simp only [relation_self,show (E T.b T.a p).act ((E T.b T.a (p+m))⁻¹.act v) T.a=v T.a from
          funext (fun k=>by rw [ep_other _ _ T.ab.symm T.ab,em_other _ _ T.ab.symm T.ab])]
      · simp only [relation_other z,ep_other _ _ T.ab.symm h,em_other _ _ T.ab.symm h]

def s (T : Triple J) : W J := E T.a T.b 0*(E T.b T.a 0)⁻¹*E T.a T.b 0

def rawLeft (T : Triple J) (m : Nat) : W J :=
  s T * E T.b T.a (m-1) * (E T.a T.b 1)⁻¹

def rawRight (T : Triple J) (m : Nat) : W J :=
  E T.b T.a 1 * s T * E T.b T.a (m-1)

theorem s_a (T : Triple J) (v : V J) (d : Nat) : (s T).act v T.a d=v T.b d := by
  simp only [s,act_mul,ep _ _ T.ab,em _ _ T.ab.symm,ep_other _ _ T.ab T.ab.symm,
    em_other _ _ T.ab.symm T.ab,sh_zero]
  omega

theorem s_b (T : Triple J) (v : V J) (d : Nat) : (s T).act v T.b d= -v T.a d := by
  simp only [s,act_mul,ep_other _ _ T.ab T.ab.symm,em _ _ T.ab.symm,ep _ _ T.ab,sh_zero]
  omega

theorem s_other (T : Triple J) {l : J} (ha:l≠T.a) (hb:l≠T.b)
    (v : V J) (d : Nat) : (s T).act v l d=v l d := by
  simp only [s,act_mul,ep_other _ _ T.ab ha,em_other _ _ T.ab.symm hb]

theorem rawLeft_a (T : Triple J) {m : Nat} (hm:0<m) (v : V J) (d : Nat) :
    (rawLeft T m).act v T.a d=sh (m-1) (v T.a) d+diff m (v T.b) d := by
  simp only [rawLeft,act_mul,s_a,ep _ _ T.ab.symm,em_other _ _ T.ab T.ab.symm,
    show (E T.a T.b 1)⁻¹.act v T.a=(fun d=>v T.a d-sh 1 (v T.b) d) from
      funext (em _ _ T.ab _ _),sh_sub,sh_sh,diff,show m-1+1=m by omega]
  omega

theorem rawLeft_b (T : Triple J) (m : Nat) (v : V J) (d : Nat) :
    (rawLeft T m).act v T.b d= -v T.a d+sh 1 (v T.b) d := by
  simp only [rawLeft,act_mul,s_b,ep_other _ _ T.ab.symm T.ab,em _ _ T.ab]
  omega

theorem rawRight_a (T : Triple J) (m : Nat) (v : V J) (d : Nat) :
    (rawRight T m).act v T.a d=sh (m-1) (v T.a) d+v T.b d := by
  simp only [rawRight,act_mul,ep_other _ _ T.ab.symm T.ab,s_a,ep _ _ T.ab.symm]
  omega

theorem rawRight_b (T : Triple J) {m : Nat} (hm:0<m) (v : V J) (d : Nat) :
    (rawRight T m).act v T.b d= -(diff m (v T.a) d)+sh 1 (v T.b) d := by
  simp only [rawRight,act_mul,ep _ _ T.ab.symm,s_b,ep_other _ _ T.ab.symm T.ab,
    show (s T).act ((E T.b T.a (m-1)).act v) T.a=(fun d=>v T.b d+sh (m-1) (v T.a) d) from
      funext (fun d=>by rw [s_a,ep _ _ T.ab.symm]),sh_add,sh_sh,diff,show 1+(m-1)=m by omega]
  omega

def raw (T : Triple J) {m : Nat} (hm:0<m) : Pair T.a m where
  left := rawLeft T m
  right := rawRight T m
  intertwine v := by
    funext l d
    by_cases h:l=T.a
    · subst l
      rw [rawLeft_a T hm,relation_self,
        show relation T.a m v T.a=diff m (v T.a) from funext (relation_self _ _ _),
        show relation T.a m v T.b=v T.b from funext (relation_other T.ab.symm _ _),
        show (rawRight T m).act v T.a=(fun d=>sh (m-1) (v T.a) d+v T.b d) from
          funext (rawRight_a T m v)]
      unfold diff; rw [sh_sub,sh_sh,sh_add,sh_sh,show m+(m-1)=m-1+m by omega]
      dsimp only
      omega
    · by_cases hb:l=T.b
      · subst l
        rw [relation_other T.ab.symm,rawLeft_b,rawRight_b T hm,relation_self,
          show relation T.a m v T.b=v T.b from funext (relation_other T.ab.symm _ _)]
      · simp only [rawLeft,rawRight,act_mul,s_other T h hb,ep_other _ _ T.ab.symm hb,
          em_other _ _ T.ab h,relation_other h]

def norm (T : Triple J) (m r : Nat) : Pair T.a m :=
  ((((upper T m 0 r).mul (lower T m 0).inv).mul (upper T m 0 r)).mul
    (lower T m (m-1))).mul (upper T m 1 r).inv

def highPair (T : Triple J) {m : Nat} (hm:0<m) (r : Nat) : Pair T.a m :=
  (raw T hm).mul (norm T m r).inv

theorem geom_high {n : Nat} (i j : J) (m p r : Nat) (h:n<p) :
    Rel n false (geomWord i j m p r) 1 := by
  induction r generalizing p with
  | zero => exact .r _
  | succ r ih =>
    exact .join (.mul (.high _ _ _ h) (ih (p+m) (by omega))) (.exactEq fun _=>rfl)

theorem geom_low {n : Nat} (i j : J) (m p r : Nat) (h:n<m) (hr:0<r) :
    Rel n false (geomWord i j m p r) (E i j p) := by
  cases r
  · omega
  · exact .join (.mul (.r _) (geom_high i j m (p+m) _ (by omega))) (.exactEq fun _=>rfl)

theorem upper_high {n : Nat} (T : Triple J) (m p r : Nat) (h:n<m*r) :
    Rel n false (upper T m p r).left (E T.a T.b p) := by
  exact .join (.mul (.r _) ((Rel.high (n:=n) (extra:=false) T.a T.b (p+m*r) (by omega)).neg)) (.exactEq fun _=>rfl)

theorem norm_left_high {n : Nat} (T : Triple J) (m r : Nat) (h:n<m*r) :
    Rel n false (norm T m r).left (rawLeft T m) := by
  exact .mul (.mul (.mul (.mul (upper_high T m 0 r h) (.r _)) (upper_high T m 0 r h))
    (.r _)) ((upper_high T m 1 r h).neg)

theorem high_left {n m : Nat} (T : Triple J) (hm:0<m) (r : Nat) (h:n<m*r) :
    Rel n false (highPair T hm r).left 1 := by
  exact .join (.mul (.r _) (norm_left_high T m r h).neg)
    (.exactEq (act_rev (rawLeft T m)))

theorem norm_compare {n : Nat} (T : Triple J) (m r : Nat) (h:n<m) (hr:0<r) :
    Rel n false (norm T m r).left (norm T m r).right := by
  have H (p : Nat) : Rel n false (upper T m p r).left (upper T m p r).right :=
    .join (upper_high T m p r (by
      cases r with
      | zero=>omega
      | succ r=>rw [Nat.mul_succ];omega)) (geom_low _ _ m p r h hr).sym
  have K (p : Nat) : Rel n false (lower T m p).left (lower T m p).right :=
    .sym (.join (.mul (.r _) ((Rel.high (n:=n) (extra:=false) T.b T.a (p+m) (by omega)).neg)) (.exactEq fun _=>rfl))
  exact .mul (.mul (.mul (.mul (H 0) (K 0).neg) (H 0)) (K (m-1))) (H 1).neg

theorem rel_inj {a : J} {m n : Nat} (hm:0<m) {u v : V J}
    (h:Same n (relation a m u) (relation a m v)) : Same n u v := by
  intro l d hd
  induction d using Nat.strongRecOn with
  | ind d ih =>
    have e := h l d hd
    by_cases he:l=a
    · subst l
      simp only [relation_self,diff] at e
      by_cases h':m≤d
      · have e' := ih (d-m) (by omega) (by omega)
        simp only [sh,if_pos h',e'] at e; omega
      · simp only [sh,if_neg h'] at e; omega
    · simpa only [relation_other he] using e

theorem high_right {n m : Nat} (T : Triple J) (hm:0<m) (r : Nat) (h:n<m*r) :
    ∀ v, Same n ((highPair T hm r).right.act v) v := by
  intro v
  apply rel_inj (a:=T.a) hm
  rw [←(highPair T hm r).intertwine]
  exact agree (high_left T hm r h) _

#print axioms raw
#print axioms norm
#print axioms high_left
#print axioms high_right

theorem sh_neg (p : Nat) (f : Nat→Int) (d : Nat) :
    sh p (fun e=>-f e) d= -sh p f d := by unfold sh; split <;> simp

/-- Actual Weyl-word conjugation, exact on all integer streams. -/
theorem s_upper (T : Triple J) (p : Nat) (v : V J) :
    (s T * (E T.a T.b p)⁻¹).act v=(E T.b T.a p * s T).act v := by
  funext l d
  by_cases a:l=T.a
  · subst l; rw [act_mul,act_mul,s_a,em_other _ _ T.ab T.ab.symm,
      ep_other _ _ T.ab.symm T.ab,s_a]
  · by_cases b:l=T.b
    · subst l; rw [act_mul,act_mul,s_b,em _ _ T.ab,ep _ _ T.ab.symm,s_b,
        show (s T).act v T.a=v T.b from funext (s_a _ _)]
      omega
    · rw [act_mul,act_mul,s_other T a b,em_other _ _ T.ab a,
        ep_other _ _ T.ab.symm b,s_other T a b]

/-- At the truncation just below t^m, the unnormalized rotor
has relative defect the inverse of the cyclic-layer generator. -/
theorem raw_class (T : Triple J) (m : Nat) :
    pr (m-1) false (rawLeft T m) =
      (c (m-1) T.a T.b)⁻¹ * pr (m-1) false (rawRight T m) := by
  let n:=m-1
  let h:=pr n false (E T.b T.a n)
  let u:=pr n false (E T.a T.b 1)
  let w:=pr n false (s T)
  let g:=c n T.a T.b
  have hc : bracket h u = g := sameC (spares T) T.ab.symm T.ab
  have gc : g*w=w*g:=ccentral (spares T) T.ab _
  have gu : g*u=u*g:=ccentral (spares T) T.ab _
  have ex : h*u⁻¹ = g⁻¹*(u⁻¹*h) := by
    rw [exchange h u⁻¹,neg_comm (by rw [hc]; exact gu),hc]
  have hw : w*u⁻¹=pr n false (E T.b T.a 1)*w :=
    (pe.mpr (.exactEq (s_upper T 1)))
  change (w*h)*u⁻¹=g⁻¹*((pr n false (E T.b T.a 1)*w)*h)
  rw [assoc,ex,←assoc,←passInv gc,assoc,←assoc w,hw]

/-- Left high precision may be chosen independently of the period.
The concrete right word still carries exactly the positive cyclic
generator at layer m-1. Orientation: left module action is t⁻¹. -/
theorem high_class (T : Triple J) {m r : Nat} (hm:0<m) (hr:0<r) :
    pr (m-1) false (highPair T hm r).right=c (m-1) T.a T.b := by
  have e := (pe.mpr (norm_compare T m r (by omega : m-1<m) hr))
  have nh : m-1<m*r := by
    cases r with
    | zero=>omega
    | succ r=>rw [Nat.mul_succ];omega
  have l := pe.mpr (high_left T hm r nh)
  let n:=m-1
  change pr n false (rawLeft T m) * (pr n false (norm T m r).left)⁻¹=1 at l
  change pr n false (rawRight T m) * (pr n false (norm T m r).right)⁻¹=_
  rw [raw_class T m,assoc] at l
  rw [←e]
  apply cancelL (c:=(c n T.a T.b)⁻¹)
  rw [l,left_inv]

/-- A representative of the cyclic generator built from one actual
isolated-cycle rotation, up to subsequent interpretation of the
left action on the dimension module. -/
theorem high_rep (T : Triple J) {m n : Nat} (hm:0<m) :
    ∃ P : Pair T.a m,
      Rel n false P.left 1 ∧
      (∀ v, Same n (P.right.act v) v) ∧
      pr (m-1) false P.right=c (m-1) T.a T.b := by
  let r:=n+1
  have h:n<m*r := by
    have e : 1*r≤m*r :=Nat.mul_le_mul_right r hm
    simp only [Nat.one_mul] at e
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self n) e
  exact ⟨highPair T hm r,high_left T hm r h, high_right T hm r h,
    high_class T hm (by omega)⟩

#print axioms high_class
#print axioms high_rep
end SFTDimension.LayerSymbol.Poly.Rotation
