import SFTDimension.RelativeStableClass

/-! Presentation bridge for the stable elementary congruence kernel.
The monomial Steinberg presentation is deliberately weaker than exact
polynomial matrix equality. Polynomial homotopy invariance and the
truncated K2 order remain separate explicit hypotheses.
-/
namespace SFTDimension.StableSteinberg
open LayerSymbol LayerSymbol.Poly RelativeStableClass RelativeFiniteCover
open PerronAppendWord

variable {J : Type} [DecidableEq J]

/-- A word from the constant coefficient ring. -/
def Const : W J → Prop
  | .one => True
  | .e _ _ p _ => p=0
  | .mul x y => Const x ∧ Const y

/-- A monomial version of the Steinberg relations. `cut = none`
means the polynomial ring, `some n` retains degrees ≤ n. The flag
`constants` allows killing precisely the exact constant words. -/
inductive SR (cut : Option Nat) (constants : Bool) : W J → W J → Prop where
  | r (x) : SR cut constants x x
  | assoc (x y z : W J) : SR cut constants ((x*y)*z) (x*(y*z))
  | one_mul (x : W J) : SR cut constants (1*x) x
  | mul_one (x : W J) : SR cut constants (x*1) x
  | diag (i : J) (p : Nat) (s : Bool) : SR cut constants (.e i i p s) 1
  | inverse (i j : J) (p : Nat) (s : Bool) : SR cut constants (.e i j p s * .e i j p (!s)) 1
  | commute (i j k l : J) (p q : Nat) (s t : Bool)
      (ij : i≠j) (kl : k≠l) (il : i≠l) (jk : j≠k) :
      SR cut constants (.e i j p s * .e k l q t) (.e k l q t * .e i j p s)
  | chain (i j k : J) (p q : Nat) (s t : Bool)
      (ij : i≠j) (jk : j≠k) (ik : i≠k) :
      SR cut constants (.e i j p s * .e j k q t)
        (.e i k (p+q) (xor s t) * (.e j k q t * .e i j p s))
  | high (i j : J) (p : Nat) (s : Bool) (n : Nat)
      (c : cut=some n) (hp : n<p) : SR cut constants (.e i j p s) 1
  | const {x : W J} : constants=true → Const x →
      (∀ v, x.act v=v) → SR cut constants x 1
  | sym {x y : W J} : SR cut constants x y → SR cut constants y x
  | trans {x y z : W J} : SR cut constants x y → SR cut constants y z → SR cut constants x z
  | mul {x y u v : W J} : SR cut constants x y → SR cut constants u v → SR cut constants (x*u) (y*v)

/-- The presented relations remain true when only additional high
roots are deleted. -/
theorem SR.lower {cut : Option Nat} {b : Bool} {x y : W J}
    (h : SR cut b x y) (n : Nat) (hc : ∀ k, cut=some k → n≤k) : SR (some n) b x y := by
  induction h with
  | r x => exact .r x
  | assoc x y z => exact .assoc x y z
  | one_mul x => exact .one_mul x
  | mul_one x => exact .mul_one x
  | diag i p s => exact .diag i p s
  | inverse i j p s => exact .inverse i j p s
  | commute i j k l p q s t ij kl il jk => exact .commute i j k l p q s t ij kl il jk
  | chain i j k p q s t ij jk ik => exact .chain i j k p q s t ij jk ik
  | high i j p s k c hp => exact .high i j p s n rfl (by have := hc k c; omega)
  | const e C H => exact .const e C H
  | sym _ ih => exact .sym ih
  | trans _ _ ih ih' => exact .trans ih ih'
  | mul _ _ ih ih' => exact .mul ih ih'

theorem SR.toRel {b : Bool} {x y : W J} {n : Nat} (h : SR (some n) b x y) :
    Rel n false x y := by
  induction h with
  | r x => exact .r x
  | assoc x y z => exact .exactEq fun _=>rfl
  | one_mul x => exact .exactEq fun _=>rfl
  | mul_one x => exact .exactEq fun _=>rfl
  | diag i p s =>
    apply Rel.exactEq
    intro v; funext a d; simp [W.act]
  | inverse i j p s => exact .exactEq (act_rev (.e i j p s))
  | commute i j k l p q s t ij kl il jk =>
    apply Rel.exactEq; intro v; funext a d
    simp only [W.act,ij,kl,ne_eq,not_false_eq_true]
    grind
  | chain i j k p q s t ij jk ik =>
    apply Rel.exactEq; intro v; funext a d
    cases s <;> cases t <;> simp only [W.act,ij,jk,ik,ne_eq,not_false_eq_true,
      Bool.false_xor,Bool.true_xor,Bool.not_false,Bool.not_true,if_true] <;> grind
  | high i j p s k c hp =>
    have e : n=k := Option.some.inj c
    subst k
    cases s
    · exact .high i j p hp
    · exact ((Rel.high (extra:=false) i j p hp).neg).join (.exactEq fun _=>rfl)
  | const e C H => exact .exactEq H
  | sym _ ih => exact .sym ih
  | trans _ _ ih ih' => exact .join ih ih'
  | mul _ _ ih ih' => exact .mul ih ih'

/-- The same monomial root tree with reindexed coordinates. -/
def reindex {K : Type} (f : J → K) : W J → W K
  | .one => 1
  | .e i j p s => .e (f i) (f j) p s
  | .mul x y => reindex f x * reindex f y

omit [DecidableEq J] in
theorem reindex_comp {K L : Type} (f : J → K) (g : K → L) (x : W J) :
    reindex g (reindex f x)=reindex (g∘f) x := by
  induction x with
  | one => rfl
  | e => rfl
  | mul x y hx hy => simp only [reindex,hx,hy]

omit [DecidableEq J] in
theorem reindex_congr {K : Type} {f g : J→K} (h : ∀ i, f i=g i) (x : W J) :
    reindex f x=reindex g x := by
  induction x with
  | one => rfl
  | e => simp only [reindex,h]
  | mul x y hx hy => simp only [reindex,hx,hy]

omit [DecidableEq J] in
theorem reindex_id (x : W J) : reindex id x=x := by
  induction x with
  | one => rfl
  | e => rfl
  | mul x y hx hy => change reindex id x * reindex id y=x*y; rw [hx,hy]

theorem reindex_in {K : Type} [DecidableEq K] (f : J→K) (inj : Function.Injective f)
    (x : W J) (v : V K) (a : J) (d : Nat) :
    (reindex f x).act v (f a) d = x.act (fun i=>v (f i)) a d := by
  induction x generalizing v a d with
  | one => rfl
  | e i j p s =>
    simp only [reindex, W.act,ne_eq,inj.eq_iff]
  | mul x y hx hy =>
    change (reindex f x).act ((reindex f y).act v) (f a) d = x.act (y.act (fun i=>v (f i))) a d
    rw [hx]
    have h : (fun i=>(reindex f y).act v (f i)) = y.act (fun i=>v (f i)) :=
      funext fun i=>funext (hy v i)
    rw [h]

omit [DecidableEq J] in
theorem reindex_out {K : Type} [DecidableEq K] (f : J→K) (x : W J) (v : V K)
    {a : K} (ha : ∀ i : J, f i≠a) (d : Nat) : (reindex f x).act v a d = v a d := by
  induction x generalizing v with
  | one => rfl
  | e i j p s => simp [reindex,W.act,Ne.symm (ha i)]
  | mul x y hx hy => rw [reindex,act_mul,hx,hy]

theorem reindex_exact {K : Type} [DecidableEq K] (f : J→K) (inj : Function.Injective f)
    {x y : W J} (h : ∀ v, x.act v = y.act v) : ∀ v, (reindex f x).act v=(reindex f y).act v := by
  classical
  intro v; funext a d
  by_cases e : ∃ i, f i=a
  · obtain ⟨i,rfl⟩:=e
    rw [reindex_in f inj,reindex_in f inj,h]
  · have hh : ∀ i : J, f i≠a := fun i f=>e ⟨i,f⟩
    rw [reindex_out f x v hh,reindex_out f y v hh]


/-- The classical homotopy-invariance input at the level of stable
Steinberg words. All coordinates range over Nat, so no unstable-rank
claim occurs. This is equivalent to saying that the kernel of the
polynomial Steinberg map is the image of its constant kernel. -/
def PolynomialHomotopy : Prop := ∀ x y : W Nat,
  (∀ v, x.act v=y.act v) → SR none true x y

/-- The concrete monomial presentation of the truncated stable group
with the exact constant kernel killed. -/
def stSetoid (n : Nat) : Setoid (W Nat) :=
  ⟨SR (some n) true,SR.r,SR.sym,SR.trans⟩

abbrev StClass (n : Nat) := Quotient (stSetoid n)

def stCls (n : Nat) (w : W Nat) : StClass n := Quotient.mk _ w

theorem stCls_eq {n : Nat} {x y : W Nat} :
    stCls n x=stCls n y ↔ SR (some n) true x y := ⟨Quotient.exact,fun h=> @Quotient.sound _ (stSetoid n) _ _ h⟩

def JetAny (n : Nat) (x : W J) : Prop := ∀ v,Same n (x.act v) v

def stIsHigh (n : Nat) : StClass n → Prop := Quotient.lift (JetAny n) (fun _ _ h=>by
  apply propext
  constructor
  · intro j v a p hp
    exact (agree (SR.toRel h) v a p hp).symm.trans (j v a p hp)
  · intro j v a p hp
    exact (agree (SR.toRel h) v a p hp).trans (j v a p hp))

abbrev StHigh (n : Nat) := {w : StClass n // stIsHigh n w}

/-- Injective reindexing preserves equality in the ordinary relative
quotient when supplied the polynomial homotopy theorem. -/
theorem liftRel (H : PolynomialHomotopy) {d n : Nat} {x y : W (Fin d)}
    (h : Rel n false x y) :
    SR (some n) true (reindex Fin.val x) (reindex Fin.val y) := by
  induction h with
  | exactEq e =>
    exact (H _ _ (reindex_exact Fin.val (fun _ _ h=>Fin.ext h) e)).lower n (by simp)
  | high i j p hp => exact .high i.val j.val p false n rfl hp
  | swap _ _ _ _ _ e _ => contradiction
  | sym _ ih => exact .sym ih
  | join _ _ hx hy => exact .trans hx hy
  | mul _ _ hx hy => exact .mul hx hy

theorem reindex_append {d : Nat} (x : W (Fin d)) :
    reindex Fin.val (appendW x) = reindex Fin.val x := by
  induction x with
  | one => rfl
  | e => rfl
  | mul x y hx hy => simp only [appendW,reindex,hx,hy]

def compare (H : PolynomialHomotopy) (d n : Nat) : Class d n → StClass n :=
  Quotient.lift (fun r : Rep d => stCls n (reindex Fin.val r.2)) (fun _ _ e=>by
    induction e with
    | same h => exact stCls_eq.mpr (liftRel H h)
    | append x => exact congrArg (stCls n) (reindex_append x).symm
    | refl => rfl
    | sym _ ih => exact ih.symm
    | trans _ _ ih ih' => exact ih.trans ih')

/-- The high jet predicate agrees, not just one direction, under
inclusion into the infinite board. -/
theorem jet_iff {d n : Nat} {x : W (Fin d)} :
    Jet n x ↔ JetAny n (reindex Fin.val x) := by
  constructor
  · intro h v a p hp
    by_cases e : a<d
    · have inj : Function.Injective (@Fin.val d) := fun _ _ h=>Fin.ext h
      let i : Fin d:=⟨a,e⟩
      change (reindex Fin.val x).act v i.val p=v i.val p
      rw [reindex_in Fin.val inj]
      exact h (fun i=>v i.val) i p hp
    · exact reindex_out Fin.val x v (fun i e'=>e (by have hi := i.isLt; omega)) p
  · intro h v a p hp
    let ext : V Nat:=fun i=>if e : i<d then v ⟨i,e⟩ else fun _=>0
    have E := h ext a.val p hp
    rw [reindex_in Fin.val (fun _ _ h=>Fin.ext h)] at E
    have eq : (fun i : Fin d=>ext i.val)=v := by
      funext i k; simp [ext,i.isLt]
    rw [eq] at E
    simpa [ext,a.isLt] using E

theorem compare_high (H : PolynomialHomotopy) {d n : Nat} (q : Class d n) :
    isHigh q ↔ stIsHigh n (compare H d n q) := by
  refine Quotient.inductionOn q ?_
  intro x
  exact jet_iff

def compareHigh (H : PolynomialHomotopy) {d n : Nat} (q : HighClass d n) : StHigh n :=
  ⟨compare H d n q.val,(compare_high H q.val).mp q.property⟩

/-- A raw infinite-board word uses finitely many indices. -/
def bound : W Nat → Nat
  | .one => 0
  | .e i j _ _ => max i j + 1
  | .mul x y => max (bound x) (bound y)

theorem reindex_local {f : Nat→Nat} (x : W Nat)
    (h : ∀ i, i<bound x → f i=i) : reindex f x=x := by
  induction x with
  | one => rfl
  | e i j p s =>
    have I : i<bound (.e i j p s) := by change i<max i j + 1; omega
    have J : j<bound (.e i j p s) := by change j<max i j + 1; omega
    change W.e (f i) (f j) p s=W.e i j p s
    rw [h i I,h j J]
  | mul x y hx hy =>
    change reindex f x * reindex f y=x*y
    rw [hx (fun i hi=>h i (by simp [bound]; omega)),hy (fun i hi=>h i (by simp [bound]; omega))]

/-- A word from the stable board can be represented at a finite rank
of the form d+s, for any base d. This concerns actual words. -/
theorem finite_word (d : Nat) (x : W Nat) :
    ∃ (s : Nat) (w : W (Fin (d+s))), reindex Fin.val w=x := by
  let s := bound x+1
  let f : Nat→Fin (d+s) := fun i=>⟨i%(d+s),Nat.mod_lt _ (by dsimp [s]; omega)⟩
  refine ⟨s,reindex f x,?_⟩
  rw [reindex_comp]
  apply reindex_local
  intro i hi
  change i%(d+s)=i
  exact Nat.mod_eq_of_lt (by dsimp [s]; omega)

/-- The surjection to the *explicit* stable Steinberg quotient's high
fibre. No assumption of exactness of finite rank inclusions. -/
theorem compareHigh_onto (H : PolynomialHomotopy) (d n : Nat) :
    ∀ q : StHigh n, ∃ p : HighClass d n, compareHigh H p=q := by
  intro q
  have J := q.property
  have E : ∃ p : HighClass d n,(compareHigh H p).val=q.val := by
    revert J
    refine Quotient.inductionOn q.val ?_
    intro x j
    obtain ⟨s,w,e⟩:=finite_word d x
    have j' : Jet n w := jet_iff.mpr (e.symm ▸ j)
    exact ⟨⟨cls n s w,j'⟩,congrArg (stCls n) e⟩
  obtain ⟨p,h⟩:=E
  exact ⟨p,Subtype.ext h⟩

/-- What remains of K2's order theorem: the high fibre of the
truncated stable Steinberg group, quotiented by the exact *constant*
kernel, has at least the prescribed factorial many classes. -/
structure K2Order (n : Nat) where
  map : StHigh n → Fin (RelativeCardinality.size n)
  onto : ∀ i, ∃ q, map q=i

def order_to_surjection (H : PolynomialHomotopy) (K : K2Order n) (d : Nat) : Surjection d n :=
  ⟨fun p=>K.map (compareHigh H p),fun i=>by
    obtain ⟨q,h⟩:=K.onto i
    obtain ⟨p,e⟩:=compareHigh_onto H d n q
    exact ⟨p,by change K.map (compareHigh H p)=i; rw [e,h]⟩⟩

theorem fullOrder_of_K2 (H : PolynomialHomotopy) (T : Triple (Fin d)) (n : Nat)
    (orders : ∀ k, 0<k → k≤n → Nonempty (K2Order k)) : RelativeRankDescent.StableFullOrder T n := by
  apply fullOrder_of_surjection
  intro k kp kn
  obtain ⟨o⟩:=orders k kp kn
  exact ⟨order_to_surjection H o d⟩

#print axioms SR.toRel
#print axioms compare
#print axioms jet_iff
#print axioms finite_word
#print axioms compareHigh_onto
#print axioms fullOrder_of_K2


/-- Reindexing through an inclusion has a left inverse on each finite
rank. -/
def clip {m : Nat} (hm : 0<m) (i : Nat) : Fin m := ⟨i%m,Nat.mod_lt _ hm⟩

theorem clip_val {m : Nat} (hm : 0<m) (i : Fin m) : clip hm i.val=i := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt i.isLt

theorem clip_inj_lt {m i j : Nat} (hm : 0<m) (hi : i<m) (hj : j<m) (e : clip hm i=clip hm j) : i=j := by
  have E := congrArg Fin.val e
  simpa [clip,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] using E

theorem clip_word_id {m : Nat} (hm : 0<m) (x : W (Fin m)) :
    reindex (clip hm) (reindex Fin.val x)=x := by
  rw [reindex_comp]
  calc
    reindex (clip hm ∘ Fin.val) x = reindex id x := reindex_congr (clip_val hm) x
    _ = x := reindex_id x

theorem restrict_word_id {m : Nat} (hm : 0<m) (x : W Nat) (hx : bound x ≤ m) :
    reindex Fin.val (reindex (clip hm) x)=x := by
  rw [reindex_comp]
  apply reindex_local
  intro i hi
  exact Nat.mod_eq_of_lt (by omega)

/-- Exact full-stream equality reflects through the finite board.
In particular this lemma does not replace exact equality by a jet. -/
theorem reflect_exact {m : Nat} {x y : W (Fin m)}
    (h : ∀ v, (reindex Fin.val x).act v=(reindex Fin.val y).act v) :
    ∀ v, x.act v=y.act v := by
  intro v; funext a p
  let ext : V Nat := fun i=>if e : i<m then v ⟨i,e⟩ else fun _=>0
  have E := congrArg (fun z : V Nat=>z a.val p) (h ext)
  change (reindex Fin.val x).act ext a.val p=(reindex Fin.val y).act ext a.val p at E
  rw [reindex_in Fin.val (fun _ _ h=>Fin.ext h),reindex_in Fin.val (fun _ _ h=>Fin.ext h)] at E
  have eq : (fun i : Fin m=>ext i.val)=v := by
    funext i k; simp [ext,i.isLt]
  rw [eq] at E
  exact E

/-- Every proof in the stable monomial presentation fits in some
finite board. The embedding uses only identity padding; no additional
relative relations are imposed in the finite board. -/
theorem finite_rel {n : Nat} {b : Bool} {x y : W Nat} (h : SR (some n) b x y) :
    ∃ B, ∀ m (hm : 0<m), B≤m → Rel n false (reindex (clip hm) x) (reindex (clip hm) y) := by
  induction h with
  | r x => exact ⟨0,fun _ _ _=>.r _⟩
  | assoc x y z => exact ⟨0,fun _ _ _=>.exactEq fun _=>rfl⟩
  | one_mul x => exact ⟨0,fun _ _ _=>.exactEq fun _=>rfl⟩
  | mul_one x => exact ⟨0,fun _ _ _=>.exactEq fun _=>rfl⟩
  | diag i p s => exact ⟨0,fun _ _ _=>SR.toRel (b:=b) (.diag _ p s)⟩
  | inverse i j p s => exact ⟨0,fun _ _ _=>SR.toRel (b:=b) (.inverse _ _ p s)⟩
  | commute i j k l p q s t ij kl il jk =>
    refine ⟨max (max i j) (max k l)+1,fun m hm hB=>?_⟩
    have I : i<m := by omega
    have J : j<m := by omega
    have K : k<m := by omega
    have L : l<m := by omega
    exact SR.toRel (b:=b) (.commute _ _ _ _ p q s t
      (fun e=>ij (clip_inj_lt hm I J e)) (fun e=>kl (clip_inj_lt hm K L e))
      (fun e=>il (clip_inj_lt hm I L e)) (fun e=>jk (clip_inj_lt hm J K e)))
  | chain i j k p q s t ij jk ik =>
    refine ⟨max (max i j) k+1,fun m hm hB=>?_⟩
    have I : i<m := by omega
    have J : j<m := by omega
    have K : k<m := by omega
    exact SR.toRel (b:=b) (.chain _ _ _ p q s t (fun e=>ij (clip_inj_lt hm I J e))
      (fun e=>jk (clip_inj_lt hm J K e)) (fun e=>ik (clip_inj_lt hm I K e)))
  | high i j p s k c hp => exact ⟨0,fun _ _ _=>SR.toRel (b:=b) (.high _ _ p s k c hp)⟩
  | const e C H =>
    rename_i x
    refine ⟨bound x,fun m hm hB=>.exactEq ?_⟩
    apply reflect_exact
    rw [restrict_word_id hm x hB]
    exact H
  | sym _ ih =>
    obtain ⟨B,h⟩:=ih
    exact ⟨B,fun m hm Bm=>(h m hm Bm).sym⟩
  | trans _ _ ih ih' =>
    obtain ⟨B,h⟩:=ih
    obtain ⟨C,g⟩:=ih'
    exact ⟨max B C,fun m hm le=>(h m hm (by omega)).join (g m hm (by omega))⟩
  | mul _ _ ih ih' =>
    obtain ⟨B,h⟩:=ih
    obtain ⟨C,g⟩:=ih'
    exact ⟨max B C,fun m hm le=>(h m hm (by omega)).mul (g m hm (by omega))⟩

/-- Padding a representative up to an absolute board index. -/
def padTo {d s : Nat} (x : W (Fin (d+s))) : (u : Nat) → s≤u → W (Fin (d+u))
  | 0,h => by
    have e : s=0 := by omega
    exact e ▸ x
  | u+1,h => if e : s=u+1 then e ▸ x else appendW (padTo x u (by omega))

theorem padTo_eq {d s : Nat} (x : W (Fin (d+s))) : padTo x s (Nat.le_refl s)=x := by
  cases s
  · rfl
  · simp [padTo]

theorem padTo_stable {d n s : Nat} (x : W (Fin (d+s))) (u : Nat) (h : s≤u) :
    StableEq d n ⟨s,x⟩ ⟨u,padTo x u h⟩ := by
  induction u with
  | zero =>
    have : s=0 := by omega
    subst s
    rw [padTo_eq]
    exact .refl _
  | succ u ih =>
    rw [padTo]
    split
    · rename_i e; subst s; exact .refl _
    · exact .trans (ih (by omega)) (.append _)

theorem padTo_reindex {d s : Nat} (x : W (Fin (d+s))) (u : Nat) (h : s≤u) :
    reindex Fin.val (padTo x u h)=reindex Fin.val x := by
  induction u with
  | zero =>
    have : s=0 := by omega
    subst s
    rw [padTo_eq]
  | succ u ih =>
    rw [padTo]
    split
    · rename_i e; subst s; rfl
    · rw [reindex_append]
      exact ih (by omega)

/-- The presented stable relation implies the original stable
relation even without any external homotopy theorem. -/
theorem reflect_compare {d n s t : Nat} {x : W (Fin (d+s))} {y : W (Fin (d+t))}
    (h : SR (some n) true (reindex Fin.val x) (reindex Fin.val y)) :
    StableEq d n ⟨s,x⟩ ⟨t,y⟩ := by
  obtain ⟨B,f⟩:=finite_rel h
  let u := max (max s t) B + 1
  have hm : 0<d+u := by dsimp [u]; omega
  have hu : B≤d+u := by dsimp [u]; omega
  have hs : s≤u := by dsimp [u]; omega
  have ht : t≤u := by dsimp [u]; omega
  have e := f (d+u) hm hu
  rw [←padTo_reindex x u hs,←padTo_reindex y u ht,clip_word_id hm,clip_word_id hm] at e
  exact .trans (padTo_stable x u hs) (.trans (.same e) (.sym (padTo_stable y u ht)))

theorem compare_inj (H : PolynomialHomotopy) (d n : Nat) : Function.Injective (compare H d n) := by
  intro p q eq
  revert eq
  refine Quotient.inductionOn p ?_
  intro x
  refine Quotient.inductionOn q ?_
  intro y eq
  apply Quotient.sound
  exact reflect_compare (stCls_eq.mp eq)

theorem compareHigh_inj (H : PolynomialHomotopy) {d n : Nat} :
    Function.Injective (@compareHigh H d n) := by
  intro x y e
  apply Subtype.ext
  exact compare_inj H d n (congrArg Subtype.val e)

#print axioms reflect_exact
#print axioms finite_rel
#print axioms reflect_compare
#print axioms compare_inj
#print axioms compareHigh_inj

end SFTDimension.StableSteinberg
