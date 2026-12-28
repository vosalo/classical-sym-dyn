import SFTDimension.BoundaryMultiplicity

/-!
Relative conjugacy obstruction for marked two-vertex shifts. Look at
points whose visit schedule is precisely all nonnegative times.
With a unique marked self-loop, such points consist of one incoming
arrow and a semi-infinite unmarked loop word. The abstract finite
fiber count forces an arithmetic restriction on any hub-preserving
conjugacy, even if it is allowed to act arbitrarily on the deletion.
-/
namespace SFTDimension.MarkerBoundary
open Bipartite BoundaryMultiplicity
noncomputable section

abbrev Collar (A : Mat 2 2) :=
  {x : Point A // ∀ i : Int, (x.word i).src = if i<0 then 1 else 0}

variable (A : Mat 2 2) (one : mult A 0 0 = 1)

/-- The single entrance at -1, arbitrary unmarked past before that,
and the fixed future at the marked vertex. -/
def word (x : Model (mult A 1 0) (mult A 1 1)) (i : Int) : Arrow A :=
  if h : 0 ≤ i then ⟨0,0,⟨0,by omega⟩⟩
  else if i = -1 then ⟨1,0,x.1⟩
  else ⟨1,1,x.2 (-i-2).toNat⟩

theorem word_src (x : Model (mult A 1 0) (mult A 1 1)) (i : Int) :
    (word A one x i).src = if i<0 then 1 else 0 := by
  unfold word
  split
  · simp [show ¬ i<0 by omega]
  · have h : i<0 := by omega
    split <;> simp_all

theorem word_dst (x : Model (mult A 1 0) (mult A 1 1)) (i : Int) :
    (word A one x i).dst = if i+1<0 then 1 else 0 := by
  unfold word
  split
  · simp [show ¬ i+1<0 by omega]
  · split
    · simp [show ¬ i+1<0 by omega]
    · simp [show i+1<0 by omega]

def encode (x : Model (mult A 1 0) (mult A 1 1)) : Collar A :=
  ⟨⟨word A one x,fun i => (word_dst A one x i).trans (word_src A one x (i+1)).symm⟩,
    word_src A one x⟩

theorem src (x : Collar A) (i : Int) :
    (x.val.word i).src = if i<0 then 1 else 0 := x.property i

theorem dst (x : Collar A) (i : Int) :
    (x.val.word i).dst = if i+1<0 then 1 else 0 :=
  (x.val.next i).trans (x.property (i+1))

def copy (x : Collar A) (i : Int) {s t : Fin 2}
    (hs : (x.val.word i).src=s) (ht : (x.val.word i).dst=t) : Fin (mult A s t) :=
  ⟨(x.val.word i).copy.val,by simpa only [hs,ht] using (x.val.word i).copy.isLt⟩

def decode (x : Collar A) : Model (mult A 1 0) (mult A 1 1) :=
  (copy A x (-1) (by simp [src]) (by simp [dst]),
   fun k => copy A x (-(k:Int)-2)
      (by rw [src,if_pos (by omega)]) (by rw [dst,if_pos (by omega)]))

private theorem arrow_eq {x y : Arrow A}
    (hs : x.src=y.src) (ht : x.dst=y.dst) (hc : x.copy.val=y.copy.val) : x=y := by
  cases x with
  | mk s t c =>
    cases y with
    | mk s' t' c' =>
      dsimp at hs ht hc
      subst s'; subst t'
      exact congrArg (Arrow.mk s t) (Fin.ext hc)

theorem left (x : Model (mult A 1 0) (mult A 1 1)) :
    decode A (encode A one x) = x := by
  apply Prod.ext
  · apply Fin.ext
    simp [decode,copy,encode,word]
  · funext k
    apply Fin.ext
    change (word A one x (-(k:Int)-2)).copy.val = (x.2 k).val
    rw [word,dif_neg (by omega : ¬ 0≤ -(k:Int)-2),if_neg (by omega : (-(k:Int)-2) ≠ -1)]
    change (x.2 (-(-(k:Int)-2)-2).toNat).val = (x.2 k).val
    rw [show (-(-(k:Int)-2)-2).toNat=k by omega]

theorem right (x : Collar A) : encode A one (decode A x) = x := by
  apply Subtype.ext
  apply Point.ext
  funext i
  apply arrow_eq A
  · exact (word_src A one _ i).trans (src A x i).symm
  · exact (word_dst A one _ i).trans (dst A x i).symm
  · change (word A one (decode A x) i).copy.val=(x.val.word i).copy.val
    by_cases hi : 0≤i
    · rw [word,dif_pos hi]
      have h := (copy A x i (s:=0) (t:=0)
        (by rw [src,if_neg (by omega)]) (by rw [dst,if_neg (by omega)])).isLt
      change (x.val.word i).copy.val < mult A 0 0 at h
      rw [one] at h
      change 0 = (x.val.word i).copy.val
      omega
    · rw [word,dif_neg hi]
      by_cases hj : i = -1
      · rw [if_pos hj]; subst i; rfl
      · rw [if_neg hj]
        have eq : -(((-i-2).toNat:Nat):Int)-2=i := by omega
        exact congrArg (fun j => (x.val.word j).copy.val) eq

end
noncomputable section
variable {A B : Mat 2 2}
/-- Preservation of the exact marked vertex times, not just its return counts. -/
def Preserves (F : BlockIso A B) : Prop :=
  ∀ (x : Point A) (i : Int), ((F.act x).word i).src=0 ↔ (x.word i).src=0

theorem flip_preserves {F : BlockIso A B} (h : Preserves F) :
    Preserves F.flip := by
  intro x i
  have eq := h (F.inv x) i
  rw [F.right] at eq
  exact eq.symm

def restrict (F : BlockIso A B) (h : Preserves F) (x : Collar A) : Collar B :=
  ⟨F.act x.val,by
    intro i
    by_cases hi : i<0
    · rw [if_pos hi]
      have ne : ((F.act x.val).word i).src ≠ 0 := by
        intro z
        have q := (h x.val i).mp z
        rw [src,if_pos hi] at q
        exact (by decide : (1:Fin 2) ≠ 0) q
      omega
    · rw [if_neg hi]
      apply (h x.val i).mpr
      rw [src,if_neg hi]⟩

theorem restrict_left (F : BlockIso A B) (h : Preserves F) (x : Collar A) :
    restrict F.flip (flip_preserves h) (restrict F h x) = x := by
  apply Subtype.ext
  exact F.left x.val

theorem restrict_right (F : BlockIso A B) (h : Preserves F) (x : Collar B) :
    restrict F h (restrict F.flip (flip_preserves h) x) = x := by
  apply Subtype.ext
  exact F.right x.val

def recast {a r s : Nat} (e : r=s) (x : Model a r) : Model a s :=
  (x.1,fun j => Fin.cast e (x.2 j))

@[simp] theorem recast_cancel {a r s : Nat} (e : r=s) (x : Model a r) :
    recast e.symm (recast e x) = x := by
  cases e
  rfl

variable (ha : mult A 0 0 = 1) (hb : mult B 0 0 = 1)
variable (hr : mult B 1 1 = mult A 1 1)

def boundaryIso (F : BlockIso A B) (h : Preserves F) :
    BoundaryIso (mult A 1 0) (mult B 1 0) (mult A 1 1) where
  act x := recast hr (decode B (restrict F h (encode A ha x)))
  inv y := decode A (restrict F.flip (flip_preserves h)
    (encode B hb (recast hr.symm y)))
  left x := by simp only [recast_cancel,right,restrict_left,left]
  right y := by simp only [right,restrict_right,left,recast_cancel]

/-- At sufficiently remote past positions all inputs that differ
only in the entrance arrow give the same output deletion letter. -/
theorem forgets (F : BlockIso A B) (h : Preserves F) :
    Forgets (boundaryIso ha hb hr F h) F.m := by
  intro i j x k hk
  let p := -(k:Int)-2
  have eq : (F.act (encode A ha (i,x)).val).word p =
      (F.act (encode A ha (j,x)).val).word p := by
    apply F.forward
    intro t ht1 ht2
    have low : p+t < -1 := by dsimp [p]; omega
    change word A ha (i,x) (p+t) = word A ha (j,x) (p+t)
    rw [word,dif_neg (by omega : ¬ 0≤p+t),if_neg (by omega : p+t ≠ -1),
      word,dif_neg (by omega : ¬ 0≤p+t),if_neg (by omega : p+t ≠ -1)]
  apply Fin.ext
  exact congrArg (fun z : Arrow B => z.copy.val) eq

include ha hb hr in
/-- The arithmetic obstruction at unit time, with the actual block radius.
The same unmarked loop multiplicity is the only deletion hypothesis. -/
theorem entrance_dvd (F : BlockIso A B) (h : Preserves F)
    (pos : 0 < mult A 1 1) :
    mult A 1 0 ∣ mult B 1 0 * (mult A 1 1)^F.m :=
  BoundaryMultiplicity.dvd _ (forgets ha hb hr F h) (fun _ => ⟨0,pos⟩)

end
end SFTDimension.MarkerBoundary
