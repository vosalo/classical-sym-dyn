import SFTDimension.SignedCharacter
import SFTDimension.LocalDecision

/-!
Computing the signed character from a single presented isomorphism.
The subgroup-basis lemma proves existence. The program itself searches
for a valid lag reduction and never needs to recognize an entire basis.
There is no a priori runtime bound in this implementation.
-/
namespace SFTDimension.Signed.Effective
open LocalDecision
variable {d e f k : Nat} {A : ZMat d d} {B : ZMat e e} {R : ZMat d e} {S : ZMat e d}

private theorem eq_iff (P Q : ZMat d e) :
    (∀ i j, P.entry i j = Q.entry i j) ↔ P = Q := by
  constructor
  · intro h
    have e : P.entry = Q.entry := funext fun i => funext (h i)
    exact P.expand.symm.trans ((congrArg ZMat.ofRows e).trans Q.expand)
  · rintro rfl i j
    rfl

instance : DecidableEq (ZMat d e) :=
  fun P Q => decidable_of_iff _ (eq_iff P Q)

instance : Decidable (IntegralSE A B R S k) :=
  decidable_of_iff (A.mul R = R.mul B ∧ B.mul S = S.mul A ∧ R.mul S = A.iter k ∧
    S.mul R = B.iter k) (by
      constructor
      · rintro ⟨p,q,r,s⟩
        exact ⟨fun x => congrArg (fun M => ZMat.act M x) p,fun x => congrArg (fun M => ZMat.act M x) q,
          fun x => congrArg (fun M => ZMat.act M x) r,fun x => congrArg (fun M => ZMat.act M x) s⟩
      · intro h
        exact ⟨ZMat.ext (funext h.forward),ZMat.ext (funext h.backward),
          ZMat.ext (funext h.rs), ZMat.ext (funext h.sr)⟩)

def box (n d e : Nat) : List (ZMat d e) :=
  (vectors (vectors ((List.range (2*n+1)).map (fun i : Nat => (i:Int)-n)) e) d).map ZMat.ofRows

private theorem finite_maximum {α : Type} (l : List α) (f : α → Nat) :
    ∃ b, ∀ i ∈ l, f i ≤ b := by
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons a l ih =>
    obtain ⟨b,h⟩ := ih
    refine ⟨b+f a,?_⟩
    intro i hi
    rcases List.mem_cons.mp hi with rfl|u
    · omega
    · have := h i u
      omega

private theorem mem {α : Type} {l : List α} (g : Fin d → α) (h : ∀ i, g i ∈ l) :
    g ∈ vectors l d := by
  induction d with
  | zero =>
    rw [vectors,List.mem_singleton]
    funext i; exact Fin.elim0 i
  | succ d ih =>
    rw [vectors,List.mem_flatMap]
    refine ⟨g 0,h _,List.mem_map.mpr ⟨fun i => g i.succ,ih _ (fun i => h _),?_⟩⟩
    funext i; cases i using Fin.cases <;> simp

private theorem eventually (M : ZMat d e) : ∃ b, ∀ n ≥ b, M ∈ box n d e := by
  obtain ⟨b,h⟩ := finite_maximum ((List.finRange d).flatMap (fun i =>
    (List.finRange e).map (fun j => M.entry i j))) Int.natAbs
  refine ⟨b,fun n hn => ?_⟩
  unfold box
  refine List.mem_map.mpr ⟨M.entry,mem _ (fun i => mem _ (fun j => ?_)),M.expand⟩
  have t := h (M.entry i j) (List.mem_flatMap.mpr ⟨i,List.mem_finRange _,List.mem_map.mpr
    ⟨j,List.mem_finRange _,rfl⟩⟩)
  refine List.mem_map.mpr ⟨(M.entry i j+n).toNat,List.mem_range.mpr (by omega),?_⟩
  dsimp only
  omega

structure Trial (d e : Nat) where
  m : Nat
  U : ZMat d m
  V : ZMat m d
  W : ZMat m e
  Z : ZMat e m

def trials (n d e : Nat) : List (Trial d e) :=
  (List.range (n+1)).flatMap fun m => (box n d m).flatMap fun U =>
    (box n m d).flatMap fun V => (box n m e).flatMap fun W =>
      (box n e m).map fun Z => ⟨m,U,V,W,Z⟩

theorem exhaustive (t : Trial d e) : ∃ n, t ∈ trials n d e := by
  obtain ⟨m,U,V,W,Z⟩ := t
  obtain ⟨a,ha⟩ := eventually U
  obtain ⟨b,hb⟩ := eventually V
  obtain ⟨c,hc⟩ := eventually W
  obtain ⟨z,hz⟩ := eventually Z
  refine ⟨a+b+c+z+m,List.mem_flatMap.mpr ⟨m,List.mem_range.mpr (by omega),?_⟩⟩
  refine List.mem_flatMap.mpr ⟨U,ha _ (by omega),List.mem_flatMap.mpr ⟨V,hb _ (by omega),?_⟩⟩
  exact List.mem_flatMap.mpr ⟨W,hc _ (by omega),List.mem_map.mpr ⟨Z,hz _ (by omega),rfl⟩⟩

private def pick {α : Type} (f : Nat → Option α) (h : ∃ b, (f b).isSome)
    (n : Nat) (past : ∀ i, i < n → (f i).isSome = false) : {x // ∃ i, f i = some x} :=
  match e : f n with
  | some x => ⟨x,n,e⟩
  | none => pick f h (n+1) (by
      intro i hi
      by_cases a : i = n
      · rw [a,e]; rfl
      · exact past i (by omega))
termination_by Classical.choose h - n
decreasing_by
  have ht := Classical.choose_spec h
  have hn : n < Classical.choose h := by
    rcases Nat.lt_trichotomy n (Classical.choose h) with a|a|a
    · exact a
    · rw [← a,e] at ht; contradiction
    · rw [past _ a] at ht; contradiction
  omega

def Good (A : ZMat d d) (B : ZMat e e) (R : ZMat d e) (S : ZMat e d)
    (k : Nat) (t : Trial d e) :=
  t.U.mul t.V = A ∧ t.U.mul t.W = R ∧ t.Z.mul t.V = S ∧
  IntegralSE (t.V.mul t.U) B t.W t.Z k

instance {t : Trial d e} : Decidable (Good A B R S k t) := by
  unfold Good
  infer_instance

def shorten (h : IntegralSE A B R S (k+1)) : {t : Trial d e // Good A B R S k t} :=
  let check := fun t => decide (Good A B R S k t)
  let find := fun n => (trials n d e).find? check
  have term : ∃ n, (find n).isSome := by
    obtain ⟨m,U,V,W,Z,a,b,c,g⟩ := h.shorten
    let t : Trial d e := ⟨m,U,V,W,Z⟩
    obtain ⟨n,ht⟩ := exhaustive t
    refine ⟨n,?_⟩
    cases hf : find n with
    | some => rfl
    | none =>
      have bad := List.find?_eq_none.mp (show (trials n d e).find? check = none from hf) t ht
      exact False.elim (bad (decide_eq_true (show Good A B R S k t from ⟨a,b,c,g⟩)))
  let s := pick find term 0 (fun _ g => (Nat.not_lt_zero _ g).elim)
  ⟨s.val,by
    obtain ⟨n,hn⟩ := s.property
    have ok : check s.val = true := List.find?_some (show (trials n d e).find? check = some s.val from hn)
    exact of_decide_eq_true ok⟩

def toWalk : {d e : Nat} → {A : ZMat d d} → {B : ZMat e e} →
    {R : ZMat d e} → {S : ZMat e d} → (k : Nat) → IntegralSE A B R S k →
    Walk A B R 0
  | _,_,A,B,R,S,0,h => .edge R (S.mul A)
      (ZMat.ext (funext fun x => congrArg A.act (h.rs x)))
      (ZMat.ext (funext fun x => (h.forward _).trans (congrArg B.act (h.sr x))))
  | _,_,_,_,R,S,1,h => .edge R S (ZMat.ext (funext h.rs)) (ZMat.ext (funext h.sr))
  | _,_,_,_,_,_,k+2,h =>
    let s := shorten h
    let t := s.val
    let tail := toWalk (k+1) s.property.2.2.2
    s.property.2.1 ▸ ((Walk.edge t.U t.V s.property.1 rfl).comp tail :
      Walk _ _ (t.U.mul t.W) 0)
termination_by _ _ _ _ _ _ k _ => k

variable {X : Mat d d} {Y : Mat e e} {P : Mat d e} {Q : Mat e d} {l n : Nat}

/-- Input includes finite data X, Y, P, Q, k, l and the four ordinary
shift-equivalence identities at lag k+l. The forward delay is k. -/
def representative (h : SE X Y P Q (k+l)) :
    Walk (integral X) (integral Y) (integral P) k :=
  (delay (integral X) k).comp (toWalk _ (of_positive h))

def character (h : SE X Y P Q (k+l)) (n : Nat) := (representative h).value n

theorem computed (h : SE X Y P Q (k+l)) (hn : 0 < n) :
    character h n = chi h.iso n :=
  (chi_read h.iso (representative h) (map_rep P h.forward k) hn).symm

def test (h : SE X Y P Q (k+l)) := passes (representative h)

theorem exact_feasibility (h : SE X Y P Q (k+l)) (ha : Primitive X) (hd : 1 < d) :
    test h = true ↔ Feasible (OrbitCount.count X) (chi h.iso) :=
  passes_iff _ _ (map_rep P h.forward k) ha hd

theorem obstruction (h : SE X Y P Q (k+l)) (no : test h = false) :
    ¬ Path X Y h.iso.act := by
  intro p
  have yes : test h = true := path_passes _ _ (map_rep P h.forward k) p
  rw [no] at yes
  contradiction

end SFTDimension.Signed.Effective
