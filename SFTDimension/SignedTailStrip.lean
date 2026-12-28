import SFTDimension.SignedCountdownRight
import SFTDimension.SignedLift
import SFTDimension.TransportRangeAlgebra

/-! Removal and addition of a finite nilpotent countdown tail using
literal zero-row (sink) projections. A backwards strip records its
actual inverse-time delay and the forward matrix represents the
identity on the original board. -/
namespace SFTDimension.Signed.TailStrip
open RelationTail Countdown.RightRoot ProtectedFactors

variable {d a : Nat}

def zeroMat (d e : Nat) : ZMat d e := ⟨fun _ _=>0,fun _ _ _=>rfl⟩

@[simp] theorem zeroMat_act (x : Vec d) : zeroMat d a x=fun _=>0 := rfl

@[simp] theorem ext_ll (A : ZMat d d) (U : ZMat d a) (K : ZMat a a) (i j : Fin d) :
    (extension A U K).entry (left i) (left j)=A.entry i j := by
  unfold ZMat.entry extension; simp
@[simp] theorem ext_lr (A : ZMat d d) (U : ZMat d a) (K : ZMat a a) (i : Fin d) (h : Fin a) :
    (extension A U K).entry (left i) (right h)=U.entry i h := by
  unfold ZMat.entry extension; simp
@[simp] theorem ext_rl (A : ZMat d d) (U : ZMat d a) (K : ZMat a a) (h : Fin a) (i : Fin d) :
    (extension A U K).entry (right h) (left i)=0 := by
  unfold ZMat.entry extension; simp
@[simp] theorem ext_rr (A : ZMat d d) (U : ZMat d a) (K : ZMat a a) (h t : Fin a) :
    (extension A U K).entry (right h) (right t)=K.entry h t := by
  unfold ZMat.entry extension; simp

@[simp] theorem ext_first (A : ZMat d d) (U : ZMat d a) (K : ZMat a a) (x : Vec (d+a)) :
    first (extension A U K x)=A (first x) := by
  change first (join (A (first x)) (fun h=>U (first x) h+K (last x) h))=_
  exact first_join _ _

/-- The remaining entrance arrows go only to indices at least k. -/
def enterFrom (U : ZMat d a) (k : Nat) : ZMat d a where
  act x h := if k≤h.val then U x h else 0
  add x y h := by split <;> simp [U.add]

@[simp] theorem enter_entry (U : ZMat d a) (k : Nat) (i : Fin d) (h : Fin a) :
    (enterFrom U k).entry i h=if k≤h.val then U.entry i h else 0 := rfl

/-- Edges down to already deleted tail slots are removed. -/
def clockFrom (a : Nat) (k : Nat) : ZMat a a := ZMat.ofRows fun h t=>if k≤t.val ∧ h.val=t.val+1 then 1 else 0

@[simp] theorem from_entry (k : Nat) (h t : Fin a) :
    (clockFrom a k).entry h t=if k≤t.val ∧ h.val=t.val+1 then 1 else 0 := ZMat.entry_ofRows _ _ _

def stage (A : ZMat d d) (U : ZMat d a) (k : Nat) : ZMat (d+a) (d+a) := extension A (enterFrom U k) (clockFrom a k)

def pad (A : ZMat d d) (a : Nat) : ZMat (d+a) (d+a) := extension A (zeroMat d a) (zeroMat a a)

theorem stage_zero (A : ZMat d d) (U : ZMat d a) : stage A U 0=extension A U (tailClock a) := by
  unfold stage
  have en : enterFrom U 0=U := by apply ZMat.ext; funext x h; simp [enterFrom]
  have cl : clockFrom a 0=tailClock a := by apply LateShear.zmat_ext; intro h t; simp
  rw [en,cl]

theorem stage_full (A : ZMat d d) (U : ZMat d a) : stage A U a=pad A a := by
  unfold stage pad
  have en : enterFrom U a=zeroMat d a := by
    apply ZMat.ext; funext x h; simp [enterFrom,zeroMat,show ¬a≤h.val by omega]
  have cl : clockFrom a a=zeroMat a a := by
    apply LateShear.zmat_ext; intro h t
    rw [from_entry]
    change (if a≤t.val ∧ h.val=t.val+1 then 1 else 0)=0
    simp [show ¬a≤t.val by omega]
  rw [en,cl]

@[simp] theorem erase_act (q : Fin d) (v : Vec d) (i : Fin d) : erase q v i=if i=q then 0 else v i := rfl

theorem erase_left (A : ZMat d d) (q : Fin d) (sink : ∀ j,A.entry q j=0) :
    (integral (erase q)).mul A=A := by
  apply LateShear.zmat_ext
  intro i j
  change A (erase q (unitVec i)) j=A.entry i j
  by_cases q' : i=q
  · subst i
    have e : erase q (unitVec q)=fun _=>0 := by
      funext t
      by_cases eq:t=q
      · rw [erase_act,if_pos eq]
      · simp [unitVec,eq,Ne.symm eq]
    rw [e,ZMat.zero,sink]
  · have e : erase q (unitVec i)=unitVec i := by
      funext t; by_cases eq:t=q
      · subst t; simp [unitVec,q']
      · rw [erase_act,if_neg eq]
    rw [e]; rfl

@[simp] theorem erase_right_entry (A : ZMat d d) (q i j : Fin d) :
    (A.mul (integral (erase q))).entry i j=if j=q then 0 else A.entry i j := rfl

theorem stage_sink (A : ZMat d d) (U : ZMat d a) (k : Fin a) (j : Fin (d+a)) :
    (stage A U k.val).entry (right k) j=0 := by
  cases j using Fin.addCases
  · simp [stage]
  · rename_i h
    simp only [stage,ext_rr,from_entry]
    have he : ¬(k.val≤h.val ∧ k.val=h.val+1) := by omega
    rw [if_neg he]

theorem stage_next (A : ZMat d d) (U : ZMat d a) (k : Fin a) :
    (stage A U k.val).mul (integral (erase (right k)))=stage A U (k.val+1) := by
  apply LateShear.zmat_ext
  intro i j
  rw [erase_right_entry]
  cases i using Fin.addCases <;> cases j using Fin.addCases
  · rename_i i j
    have ne : left j ≠ right k := by intro e; have h:=congrArg (fun z : Fin (d+a)=>z.val) e; simp at h; omega
    simp [stage,ne]
  · rename_i i h
    have eq : right (d:=d) h=right k ↔ h=k := by
      constructor <;> intro e
      · apply Fin.ext; have q:=congrArg (fun z : Fin (d+a)=>z.val) e; simp at q; omega
      · rw [e]
    simp only [stage,ext_lr,enter_entry,eq]
    by_cases q : h=k
    · subst h; simp [show ¬k.val+1≤k.val by omega]
    · rw [if_neg q]
      have e : h.val≠k.val := by intro eq; exact q (Fin.ext eq)
      by_cases hh : k.val≤h.val
      · rw [if_pos hh,if_pos (by omega)]
      · rw [if_neg hh,if_neg (by omega)]
  · simp [stage]
  · rename_i h t
    have eq : right (d:=d) t=right k ↔ t=k := by
      constructor <;> intro e
      · apply Fin.ext; have q:=congrArg (fun z : Fin (d+a)=>z.val) e; simp at q; omega
      · rw [e]
    simp only [stage,ext_rr,from_entry,eq]
    by_cases q : t=k
    · subst t; simp [show ¬k.val+1≤k.val by omega]
    · rw [if_neg q]
      have e : t.val≠k.val := by intro eq; exact q (Fin.ext eq)
      by_cases hh : k.val≤t.val
      · simp only [show (k.val≤t.val ∧ h.val=t.val+1)↔(k.val+1≤t.val ∧ h.val=t.val+1) by omega]
      · rw [if_neg (by omega),if_neg (by omega)]

def stripStep (A : ZMat d d) (U : ZMat d a) (k : Fin a) :
    Walk (stage A U k.val) (stage A U (k.val+1)) (integral (erase (right k))) 0 :=
  .edge _ _ (erase_left _ _ (stage_sink A U k)) (stage_next A U k)

def addStep (A : ZMat d d) (U : ZMat d a) (k : Fin a) :
    Walk (stage A U (k.val+1)) (stage A U k.val) (stage A U k.val) 1 :=
  .back _ _ (erase_left _ _ (stage_sink A U k)) (stage_next A U k)

theorem value_cast {d e k l : Nat} {A : ZMat d d} {B : ZMat e e} {R : ZMat d e}
    (eq : k=l) (w : Walk A B R k) (n : Nat) :
    (eq ▸ w : Walk A B R l).value n=w.value n := by subst l; rfl

/-- Both directions of tail removal, with an explicit row-product
calibration on the retained board. -/
theorem strip_from (A : ZMat d d) (U : ZMat d a) (k : Nat) (le : k≤a) :
    ∃ (R S : ZMat (d+a) (d+a))
      (w : Walk (stage A U k) (stage A U a) R 0)
      (v : Walk (stage A U a) (stage A U k) S (a-k)),
      (∀ x, first (R x)=first x ∧ ∀ h : Fin a,last (R x) h = if h.val<k then last x h else 0) ∧
      (∀ x,first (S x)=A.iter (a-k) (first x)) ∧
      ∀ n : Nat,0<n → w.value n=0∧v.value n=0 := by
  induction h : a-k using Nat.strongRecOn generalizing k with
  | ind tot ih=>
    subst tot
    by_cases eq:k=a
    · subst k
      rw [Nat.sub_self]
      refine ⟨integral (Mat.id _),integral (Mat.id _),.nil _,.nil _,?_,?_,?_⟩
      · intro x; refine ⟨rfl,fun h=>?_⟩; rw [if_pos h.isLt]; rfl
      · intro x; rfl
      · intro n hn; simp [Walk.value]
    · have lt : k<a := by omega
      let q : Fin a := ⟨k,lt⟩
      obtain ⟨R,S,w,v,hr,hs,costs⟩ := ih (a-(k+1)) (by omega) (k+1) (by omega) rfl
      let P : ZMat (d+a) (d+a) := integral (erase (right q))
      let f : Walk (stage A U k) (stage A U a) (P.mul R) 0 := (stripStep A U q).comp w
      have delay : a-(k+1)+1=a-k := by omega
      let g : Walk (stage A U a) (stage A U k) (S.mul (stage A U k)) (a-k) := delay ▸ (v.comp (addStep A U q))
      refine ⟨P.mul R,S.mul (stage A U k),f,g,?_,?_,?_⟩
      · intro x
        change first (R (erase (right q) x))=first x ∧ _
        rw [(hr _).1]
        refine ⟨?_,fun h=>?_⟩
        · funext i
          change erase (right q) x (left i)=x (left i)
          have ne : left i≠right q := by intro e; have he:=congrArg (fun z : Fin (d+a)=>z.val) e; simp at he; omega
          rw [erase_act,if_neg ne]
        · change last (R (erase (right q) x)) h = _
          rw [(hr _).2]
          by_cases hlt : h.val<k
          · rw [if_pos hlt,if_pos (by omega)]
            change erase (right q) x (right h)=x (right h)
            have ne : right (d:=d) h≠right q := by intro e; have he:=congrArg (fun z : Fin (d+a)=>z.val) e; simp at he; change _=k at he; omega
            rw [erase_act,if_neg ne]
          · rw [if_neg hlt]
            by_cases hle : h.val<k+1
            · rw [if_pos hle]
              change erase (right q) x (right h)=0
              have eq : h=q := Fin.ext (by change h.val=k; omega)
              rw [eq,erase_act,if_pos rfl]
            · rw [if_neg hle]
      · intro x
        change first (stage A U k (S x)) = _
        rw [stage,ext_first,hs,←delay]
        rfl
      · intro n hn
        have e := erase_cost (stage A U k) (right q) hn (Or.inl (stage_sink A U q))
        have old := costs n hn
        constructor
        · change (cost (integral (erase (right q))) (stage A U k) n+w.value n)%n=0
          rw [e,old.1]; simp
        · -- `g` differs from the composition only by the delay equality.
          have back : (v.comp (addStep A U q)).value n=0 := by
            change (v.value n+(n-cost (integral (erase (right q))) (stage A U k) n)%n)%n=0
            rw [e,old.2]; simp
          exact (value_cast delay _ n).trans back

#print axioms strip_from
end SFTDimension.Signed.TailStrip
