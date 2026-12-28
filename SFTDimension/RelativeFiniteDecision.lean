import SFTDimension.RelativeFiniteCover
import SFTDimension.WeightedNormalCertificate

/-! A fully finite verifier for relative-word certificates and a total
readout (conditional on the full-order theorem) of the relative
congruence class of a supplied integral polynomial word. No search in
shift spaces is involved. The enumerators here are not run. -/
namespace SFTDimension.RelativeFiniteDecision
open Lean.Grind Semiring Std AnalyticMatrix
open LayerSymbol LayerSymbol.Poly RelativeFiniteCover
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false

variable {d n : Nat}

/-- A conservative degree bound on the polynomial matrix of a word. -/
def bound : W (Fin d) → Nat
  | .one => 0
  | .e _ _ p _ => p
  | .mul x y => bound x+bound y

theorem bounded (x : W (Fin d)) {v : V (Fin d)} {a : Nat}
    (h : ∀ i j, a<j → v i j=0) :
    ∀ i j, a+bound x<j → x.act v i j=0 := by
  induction x generalizing v a with
  | one => exact fun i j hj=>h i j (by simpa [bound] using hj)
  | e i j p s =>
    intro i' j' b
    change a+p<j' at b
    simp [W.act,h _ _ (by omega : a<j'),h j (j'-p) (by omega)]
  | mul x y hx hy =>
    intro i j hj
    exact hx (a:=a+bound y) (hy h) i j (by simp [bound] at hj;omega)

theorem coeff_bounded (x : W (Fin d)) (i j : Fin d) (k : Nat) (h : bound x<k) :
    x.act (unit j) i k=0 :=
  bounded x (v:=unit j) (a:=0) (fun i l hp=>by simp [unit,show l ≠ 0 by omega]) i k
    (by simpa using h)

def coeffCheck (n : Nat) (x y : W (Fin d)) : Bool :=
  (List.finRange d).all (fun i=>(List.finRange d).all
    (fun j=>(List.range (n+1)).all (fun k=>x.act (unit j) i k == y.act (unit j) i k)))

theorem coeffCheck_iff (n : Nat) (x y : W (Fin d)) :
    coeffCheck n x y=true ↔ ∀ i j k, k≤n → x.act (unit j) i k=y.act (unit j) i k := by
  simp only [coeffCheck,List.all_eq_true,List.mem_finRange,true_implies,List.mem_range,beq_iff_eq]
  exact ⟨fun h i j k hk=>h i j k (by omega),fun h i j k hk=>h i j k (by omega)⟩

private def radius : {x : Rat // 0≤x} := ⟨0,by decide⟩

theorem prefix_ext {x y : W (Fin d)}
    (h : ∀ i j k, k≤n → x.act (unit j) i k=y.act (unit j) i k) :
    ∀ v, Same n (x.act v) (y.act v) := by
  have H : SeriesDeterminant.Prefix (n+1) (OrderedWordEndpoint.readW radius x).f
      (OrderedWordEndpoint.readW radius y).f := by
    intro i j k hk
    rw [WeightedNormalCertificate.readW_coeff,WeightedNormalCertificate.readW_coeff,h i j k (by omega)]
  intro v i k hk
  let C := OrderedWordEndpoint.columns (K:=Rat) (fun _ : Fin d=>v)
  have f := SeriesDeterminant.compose_prefix (L:=C) (L':=C) H (fun _ _ _ _=>rfl)
  rw [OrderedWordEndpoint.readW_action,OrderedWordEndpoint.readW_action] at f
  exact Rat.intCast_inj.mp (f i i k (by omega))

theorem coeffCheck_spec (n : Nat) (x y : W (Fin d)) :
    coeffCheck n x y=true ↔ ∀ v, Same n (x.act v) (y.act v) :=
  ⟨fun h=>prefix_ext ((coeffCheck_iff _ _ _).mp h),
    fun h=>(coeffCheck_iff _ _ _).mpr (fun i j k hk=>h (unit j) i k hk)⟩

def exactCheck (x y : W (Fin d)) : Bool := coeffCheck (max (bound x) (bound y)) x y

theorem exactCheck_iff (x y : W (Fin d)) :
    exactCheck x y=true ↔ ∀ v, x.act v=y.act v := by
  constructor
  · intro h
    have H := (coeffCheck_iff _ _ _).mp h
    intro v
    funext i k
    have e : ∀ i j l, l≤k → x.act (unit j) i l=y.act (unit j) i l := by
      intro i j l hl
      by_cases ok : l≤max (bound x) (bound y)
      · exact H i j l ok
      · rw [coeff_bounded x i j l (by omega),coeff_bounded y i j l (by omega)]
    exact prefix_ext (n:=k) e v i k (by omega)
  · intro h
    exact (coeffCheck_iff _ _ _).mpr (fun i j k _=>congrFun (congrFun (h (unit j)) i) k)

/-- Finite proof objects for `Rel n false`. Joins need not have
syntactically identical middle words: polynomial equality suffices. -/
inductive Cert (d : Nat) where
  | exact (x y : W (Fin d))
  | high (i j : Fin d) (p : Nat)
  | sym (c : Cert d)
  | join (c e : Cert d)
  | mul (c e : Cert d)

mutual
def Cert.src : Cert d → W (Fin d)
  | .exact x _ => x
  | .high i j p => E i j p
  | .sym c => c.dst
  | .join c _ => c.src
  | .mul c e => c.src*e.src

def Cert.dst : Cert d → W (Fin d)
  | .exact _ y => y
  | .high _ _ _ => 1
  | .sym c => c.src
  | .join _ e => e.dst
  | .mul c e => c.dst*e.dst

end

def Cert.valid (n : Nat) : Cert d → Bool
  | .exact x y => exactCheck x y
  | .high _ _ p => decide (n<p)
  | .sym c => c.valid n
  | .join c e => c.valid n && e.valid n && exactCheck c.dst e.src
  | .mul c e => c.valid n && e.valid n

theorem Cert.sound {c : Cert d} (h : c.valid n=true) : Rel n false c.src c.dst := by
  induction c with
  | exact x y => exact .exactEq ((exactCheck_iff _ _).mp h)
  | high i j p => exact .high i j p (of_decide_eq_true h)
  | sym c ih => exact (ih h).sym
  | join c e hc he =>
    simp only [Cert.valid,Bool.and_eq_true] at h
    exact (hc h.1.1).join ((Rel.exactEq ((exactCheck_iff _ _).mp h.2)).join (he h.1.2))
  | mul c e hc he =>
    simp only [Cert.valid,Bool.and_eq_true] at h
    exact .mul (hc h.1) (he h.2)

theorem Cert.complete {x y : W (Fin d)} (h : Rel n false x y) :
    ∃ c : Cert d, c.src=x ∧ c.dst=y ∧ c.valid n=true := by
  induction h with
  | exactEq eq =>
    exact ⟨.exact _ _,rfl,rfl,(exactCheck_iff _ _).mpr eq⟩
  | high i j p hp => exact ⟨.high i j p,rfl,rfl,decide_eq_true hp⟩
  | swap _ _ _ _ _ h _ => contradiction
  | sym e ih =>
    obtain ⟨c,rfl,rfl,hc⟩ := ih
    exact ⟨.sym c,rfl,rfl,hc⟩
  | join e f ie if' =>
    obtain ⟨c,ec,fc,hc⟩ := ie
    obtain ⟨g,eg,fg,hg⟩ := if'
    exact ⟨.join c g,ec,fg,by
      simp only [Cert.valid,Bool.and_eq_true,hc,hg,true_and]
      apply (exactCheck_iff _ _).mpr
      rw [fc,eg]
      exact fun _=>rfl⟩
  | mul e f ie if' =>
    obtain ⟨c,ec,fc,hc⟩ := ie
    obtain ⟨g,eg,fg,hg⟩ := if'
    exact ⟨.mul c g,by simp [Cert.src,ec,eg],by simp [Cert.dst,fc,fg],by simp [Cert.valid,hc,hg]⟩

theorem rel_iff {x y : W (Fin d)} :
    Rel n false x y ↔ ∃ c : Cert d, c.valid n=true ∧
      exactCheck c.src x=true ∧ exactCheck c.dst y=true := by
  constructor
  · intro h
    obtain ⟨c,rfl,rfl,hc⟩ := Cert.complete h
    exact ⟨c,hc,(exactCheck_iff _ _).mpr fun _=>rfl,(exactCheck_iff _ _).mpr fun _=>rfl⟩
  · intro ⟨c,hc,hx,hy⟩
    exact (Rel.exactEq ((exactCheck_iff _ _).mp hx)).sym.join
      ((Cert.sound hc).join (.exactEq ((exactCheck_iff _ _).mp hy)))

#print axioms exactCheck_iff
#print axioms rel_iff
end SFTDimension.RelativeFiniteDecision

namespace SFTDimension.RelativeFiniteDecision
open LayerSymbol LayerSymbol.Poly RelativeFiniteCover
variable {d n : Nat}

def binary {α β : Type} (f : α → α → β) (xs : List α) : List β :=
  xs.flatMap (fun x=>xs.map (f x))

theorem mem_binary {α β : Type} {f : α → α → β} {xs : List α} {x y : α}
    (hx : x∈xs) (hy : y∈xs) : f x y∈binary f xs :=
  List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr ⟨y,hy,rfl⟩⟩

def rootList (d b : Nat) : List (Fin d × Fin d × Nat) :=
  (List.finRange d).flatMap (fun i=>(List.finRange d).flatMap (fun j=>
    (List.range (b+1)).map (fun p=>(i,j,p))))

theorem mem_roots (i j : Fin d) (p b : Nat) (h : p≤b) : (i,j,p)∈rootList d b :=
  List.mem_flatMap.mpr ⟨i,List.mem_finRange _,List.mem_flatMap.mpr
    ⟨j,List.mem_finRange _,List.mem_map.mpr ⟨p,List.mem_range.mpr (by omega),rfl⟩⟩⟩

def wordAtoms (d b : Nat) : List (W (Fin d)) :=
  1 :: (rootList d b).flatMap (fun r=>[W.e r.1 r.2.1 r.2.2 false,W.e r.1 r.2.1 r.2.2 true])

def allWords (d : Nat) : Nat → List (W (Fin d))
  | 0 => wordAtoms d 0
  | b+1 => wordAtoms d (b+1) ++ binary W.mul (allWords d b)

def wordCost : W (Fin d) → Nat
  | .one => 0
  | .e _ _ p _ => p
  | .mul x y => max (wordCost x) (wordCost y)+1

theorem mem_atoms (i j : Fin d) (p b : Nat) (s : Bool) (hp : p≤b) :
    W.e i j p s∈wordAtoms d b := by
  apply List.mem_cons_of_mem
  apply List.mem_flatMap.mpr
  refine ⟨(i,j,p),mem_roots _ _ _ _ hp,?_⟩
  cases s <;> simp

theorem mem_words (x : W (Fin d)) (b : Nat) (h : wordCost x≤b) : x∈allWords d b := by
  induction x generalizing b with
  | one => cases b <;> simp [allWords,wordAtoms,show (W.one : W (Fin d))=1 from rfl]
  | e i j p s =>
    cases b with
    | zero => exact mem_atoms i j p 0 s h
    | succ b => exact List.mem_append.mpr (.inl (mem_atoms i j p (b+1) s h))
  | mul x y hx hy =>
    cases b with
    | zero => simp [wordCost] at h
    | succ b =>
      exact List.mem_append.mpr (.inr (mem_binary (f:=W.mul) (hx b (by simp [wordCost] at h;omega))
        (hy b (by simp [wordCost] at h;omega))))

def certAtoms (d b : Nat) : List (Cert d) :=
  binary Cert.exact (allWords d b) ++ (rootList d b).map (fun r=>Cert.high r.1 r.2.1 r.2.2)

def allCerts (d : Nat) : Nat → List (Cert d)
  | 0 => certAtoms d 0
  | b+1 => certAtoms d (b+1) ++ (allCerts d b).map Cert.sym ++
      binary Cert.join (allCerts d b) ++ binary Cert.mul (allCerts d b)

def certCost : Cert d → Nat
  | .exact x y => max (wordCost x) (wordCost y)
  | .high _ _ p => p
  | .sym c => certCost c + 1
  | .join c e => max (certCost c) (certCost e)+1
  | .mul c e => max (certCost c) (certCost e)+1

theorem mem_certExact (x y : W (Fin d)) (b : Nat) (h : max (wordCost x) (wordCost y)≤b) :
    Cert.exact x y∈certAtoms d b :=
  List.mem_append.mpr (.inl (mem_binary (f:=Cert.exact) (mem_words x b (by omega))
    (mem_words y b (by omega))))

theorem mem_certHigh (i j : Fin d) (p b : Nat) (h : p≤b) :
    Cert.high i j p∈certAtoms d b :=
  List.mem_append.mpr (.inr (List.mem_map.mpr ⟨(i,j,p),mem_roots _ _ _ _ h,rfl⟩))

theorem mem_certs (c : Cert d) (b : Nat) (h : certCost c≤b) : c∈allCerts d b := by
  induction c generalizing b with
  | exact x y =>
    cases b with
    | zero => exact mem_certExact x y 0 h
    | succ b => simp only [allCerts,List.mem_append]; exact .inl (.inl (.inl (mem_certExact x y _ h)))
  | high i j p =>
    cases b with
    | zero => exact mem_certHigh i j p 0 h
    | succ b => simp only [allCerts,List.mem_append]; exact .inl (.inl (.inl (mem_certHigh i j p _ h)))
  | sym c ih =>
    cases b with
    | zero => simp [certCost] at h
    | succ b =>
      simp only [allCerts,List.mem_append]
      exact .inl (.inl (.inr (List.mem_map.mpr ⟨c,ih b (by simp [certCost] at h;omega),rfl⟩)))
  | join c e hc he =>
    cases b with
    | zero => simp [certCost] at h
    | succ b =>
      simp only [allCerts,List.mem_append]
      exact .inl (.inr (mem_binary (f:=Cert.join) (hc b (by simp [certCost] at h;omega))
        (he b (by simp [certCost] at h;omega))))
  | mul c e hc he =>
    cases b with
    | zero => simp [certCost] at h
    | succ b =>
      simp only [allCerts,List.mem_append]
      exact .inr (mem_binary (f:=Cert.mul) (hc b (by simp [certCost] at h;omega))
        (he b (by simp [certCost] at h;omega)))

/-- Total unbounded search when a mathematical termination theorem is
provided; no proof selection appears in the returned natural number. -/
def least (test : Nat → Bool) (h : ∃ n,test n=true) (i : Nat)
    (past : ∀ j,j<i → test j≠true) : {k // test k=true} :=
  if ok : test i=true then ⟨i,ok⟩ else
    least test h (i+1) (by
      intro j hj
      by_cases eq : j=i
      · exact eq ▸ ok
      · exact past j (by omega))
termination_by Classical.choose h - i
decreasing_by
  have gt : i < Classical.choose h := by
    have e := Classical.choose_spec h
    by_cases q : Classical.choose h=i
    · exact (ok (q ▸ e)).elim
    by_cases lt : Classical.choose h<i
    · exact (past _ lt e).elim
    omega
  omega

/-- Find a certificate in the explicit finite grammar. The proof of
existence is used only for termination. -/
def findCert (P : Cert d → Bool) (h : ∃ c,P c=true) : {c // P c=true} :=
  let test := fun b=>(allCerts d b).any P
  have ht : ∃ b,test b=true := by
    obtain ⟨c,hc⟩ := h
    exact ⟨certCost c,List.any_eq_true.mpr ⟨c,mem_certs c _ (by omega),hc⟩⟩
  let k := least test ht 0 (by intros;omega)
  let o := (allCerts d k.val).find? P
  have ho : o.isSome=true := List.find?_isSome.mpr (List.any_eq_true.mp k.property)
  ⟨o.get ho, List.find?_some (Option.some_get ho).symm⟩

end SFTDimension.RelativeFiniteDecision

namespace SFTDimension.RelativeFiniteDecision
open LayerSymbol LayerSymbol.Poly RelativeFiniteCover
variable {d n : Nat}

/-- Every high representative is computable by the generic verified
finite certificate grammar. Termination follows from `high_rep`. -/
def highCertificate (T : Triple (Fin d)) (k N : Nat) :
    {c : Cert d // c.valid (k+1)=true ∧ coeffCheck N c.src 1=true ∧
        exactCheck c.dst (symbol T (k+1))=true} :=
  let P := fun (c : Cert d)=> c.valid (k+1) && (coeffCheck N c.src 1 &&
    exactCheck c.dst (symbol T (k+1)))
  have ht : ∃ c,P c=true := by
    obtain ⟨w,j,r⟩ := high_rep T (k+1) N (by omega)
    obtain ⟨c,ec,fc,hc⟩ := Cert.complete r
    refine ⟨c,?_⟩
    simp only [P,Bool.and_eq_true]
    exact ⟨hc,by rw [ec]; exact (coeffCheck_spec _ _ _).mpr j,
      by rw [fc];exact (exactCheck_iff _ _).mpr fun _=>rfl⟩
  let c := findCert P ht
  ⟨c.val,by simpa only [P,Bool.and_eq_true] using c.property⟩

def computableFamily (T : Triple (Fin d)) (N : Nat) : Family T N :=
  ⟨fun k=>(highCertificate T k N).val.src,
    fun k=>(coeffCheck_spec _ _ _).mp (highCertificate T k N).property.2.1,
    fun k=> (Cert.sound (highCertificate T k N).property.1).join
      (.exactEq ((exactCheck_iff _ _).mp (highCertificate T k N).property.2.2))⟩

def digits : (m : Nat) → List (Digits m)
  | 0 => [.nil]
  | k+1 => (List.finRange (k+2)).flatMap (fun a=>(digits k).map (Digits.push a))

theorem mem_digits (v : Digits m) : v∈digits m := by
  induction v with
  | nil => simp [digits]
  | push a v ih =>
    exact List.mem_flatMap.mpr ⟨a,List.mem_finRange _,List.mem_map.mpr ⟨v,ih,rfl⟩⟩

def isZero : Digits m → Bool
  | .nil => true
  | .push a v => (a.val == 0) && isZero v

theorem isZero_iff (v : Digits m) : isZero v=true ↔ v=zeroDigits m := by
  induction v with
  | nil => exact ⟨fun _=>rfl,fun _=>rfl⟩
  | @push k a v ih =>
    constructor
    · intro h
      simp only [isZero,Bool.and_eq_true,beq_iff_eq,ih] at h
      have e : a=0 := Fin.ext h.1
      rw [e,h.2,zeroDigits]
    · intro h
      rw [h]
      have aux : ∀ m,isZero (zeroDigits m)=true := by
        intro m
        induction m with
        | zero => rfl
        | succ k ih => simp [zeroDigits,isZero,ih]
      exact aux _

variable {T : Triple (Fin d)} {N : Nat}

/-- Every high-jet word has a computably obtained readout with actual
relative certificate. The output need not be unique if the full cyclic
order theorem has not been supplied. -/
def readout (F : Family T N) (m : Nat) (le : m≤N) (x : W (Fin d)) (h : Jet N x) :
    {v : Digits m // Rel m false x (RelativeFiniteCover.read F v)} :=
  let Q := fun (c : Cert d) (v : Digits m)=>exactCheck c.dst (RelativeFiniteCover.read F v)
  let P := fun (c : Cert d)=> c.valid m && (exactCheck c.src x &&
    (digits m).any (Q c))
  have ht : ∃ c,P c=true := by
    obtain ⟨v,hv⟩ := cover F h m le
    obtain ⟨c,ec,fc,hc⟩ := Cert.complete hv
    refine ⟨c,?_⟩
    simp only [P,Bool.and_eq_true,List.any_eq_true]
    exact ⟨hc,by rw [ec];exact (exactCheck_iff _ _).mpr fun _=>rfl,
      v,mem_digits v,by unfold Q;rw [fc];exact (exactCheck_iff _ _).mpr fun _=>rfl⟩
  let c := findCert P ht
  have hc : c.val.valid m=true ∧ exactCheck c.val.src x=true ∧ (digits m).any (Q c.val)=true := by
    simpa only [P,Bool.and_eq_true] using c.property
  let o := (digits m).find? (Q c.val)
  have ho : o.isSome=true := List.find?_isSome.mpr (List.any_eq_true.mp hc.2.2)
  let v := o.get ho
  have hv : Q c.val v=true := List.find?_some (Option.some_get ho).symm
  ⟨v,(Rel.exactEq ((exactCheck_iff _ _).mp hc.2.1)).sym.join
    ((Cert.sound hc.1).join (.exactEq ((exactCheck_iff _ _).mp hv)))⟩

/-- At fixed rank, with an elementary input word supplied, this Boolean
always terminates (even without FullOrder). Its correctness as a joint
acceptance/rejection test requires precisely the stated lower bound. -/
def accept (T : Triple (Fin d)) (n : Nat) (x : W (Fin d)) (h : Jet n x) : Bool :=
  isZero (readout (computableFamily T n) n (Nat.le_refl _) x h).val

theorem accept_iff (T : Triple (Fin d)) (n : Nat) (x : W (Fin d)) (h : Jet n x)
    (order : RelativeRankDescent.FullOrder T n) :
    accept T n x h=true ↔ Rel n false x 1 :=
  (isZero_iff _).trans (zero_iff (computableFamily T n) n order
    (readout (computableFamily T n) n (Nat.le_refl _) x h).property).symm

/-- The extra high-jet input hypothesis is effectively checkable and
is necessary for normality. -/
def decideNormal (T : Triple (Fin d)) (n : Nat) (x : W (Fin d)) : Bool :=
  if h : coeffCheck n x 1=true then accept T n x ((coeffCheck_spec _ _ _).mp h) else false

theorem decideNormal_iff (T : Triple (Fin d)) (n : Nat) (x : W (Fin d))
    (order : RelativeRankDescent.FullOrder T n) :
    decideNormal T n x=true ↔ Rel n false x 1 := by
  unfold decideNormal
  split
  · exact accept_iff _ _ _ _ order
  · rename_i h
    exact ⟨fun e=>by contradiction,fun r=>False.elim (h ((coeffCheck_spec _ _ _).mpr (agree r)))⟩

/-- Positive answers are sound without any cyclic order assumption. -/
theorem decideNormal_sound (T : Triple (Fin d)) (n : Nat) (x : W (Fin d)) :
    decideNormal T n x=true → Rel n false x 1 := by
  unfold decideNormal
  split
  · intro h
    unfold accept at h
    have e := (isZero_iff _).mp h
    have cert := (readout (computableFamily T n) n (Nat.le_refl _) x
      ((coeffCheck_spec n x (1:W (Fin d))).mp (by assumption))).property
    rw [e] at cert
    exact cert.join (read_zero _ _)
  · intro h; contradiction

#print axioms computableFamily
#print axioms decideNormal_iff
#print axioms decideNormal_sound
end SFTDimension.RelativeFiniteDecision
