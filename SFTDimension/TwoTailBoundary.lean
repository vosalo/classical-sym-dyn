import SFTDimension.MarkerBoundary

/-! A collar with arbitrary loops on both sides. Pair the infinite left
and right tails into a single alphabet of size r*s. -/
namespace SFTDimension.TwoTailBoundary
open Bipartite BoundaryMultiplicity
noncomputable section

def pair {r s : Nat} (a : Fin r) (b : Fin s) : Fin (r*s) :=
  ⟨s*a.val+b.val,by
    have le := Nat.mul_le_mul_left s (Nat.succ_le_of_lt a.isLt)
    rw [Nat.mul_succ,Nat.mul_comm s r] at le
    have := b.isLt
    omega⟩

def first {r s : Nat} (hs : 0<s) (x : Fin (r*s)) : Fin r :=
  ⟨x.val/s,(Nat.div_lt_iff_lt_mul hs).mpr x.isLt⟩

def second {r s : Nat} (hs : 0<s) (x : Fin (r*s)) : Fin s :=
  ⟨x.val%s,Nat.mod_lt _ hs⟩

@[simp] theorem first_pair {r s : Nat} (hs : 0<s) (a : Fin r) (b : Fin s) :
    first hs (pair a b) = a := by
  apply Fin.ext
  change (s*a.val+b.val)/s = a.val
  rw [Nat.mul_add_div hs,Nat.div_eq_of_lt b.isLt,Nat.add_zero]

@[simp] theorem second_pair {r s : Nat} (hs : 0<s) (a : Fin r) (b : Fin s) :
    second hs (pair a b) = b := by
  apply Fin.ext
  change (s*a.val+b.val)%s=b.val
  rw [Nat.mul_add_mod,Nat.mod_eq_of_lt b.isLt]

@[simp] theorem pair_split {r s : Nat} (hs : 0<s) (x : Fin (r*s)) :
    pair (first hs x) (second hs x) = x := by
  apply Fin.ext
  exact Nat.div_add_mod _ _

variable (A : Mat 2 2) (hs : 0<mult A 0 0)

abbrev Both (A : Mat 2 2) := Model (mult A 1 0) (mult A 1 1 * mult A 0 0)

def word (x : Both A) (i : Int) : Arrow A :=
  if 0 ≤ i then ⟨0,0,second hs (x.2 i.toNat)⟩
  else if i = -1 then ⟨1,0,x.1⟩
  else ⟨1,1,first hs (x.2 (-i-2).toNat)⟩

theorem word_src (x : Both A) (i : Int) :
    (word A hs x i).src = if i<0 then 1 else 0 := by
  unfold word
  split
  · simp [show ¬ i<0 by omega]
  · have h : i<0 := by omega
    split <;> simp_all

theorem word_dst (x : Both A) (i : Int) :
    (word A hs x i).dst = if i+1<0 then 1 else 0 := by
  unfold word
  split
  · simp [show ¬ i+1<0 by omega]
  · split
    · simp [show ¬ i+1<0 by omega]
    · simp [show i+1<0 by omega]

def encode (x : Both A) : MarkerBoundary.Collar A :=
  ⟨⟨word A hs x,fun i => (word_dst A hs x i).trans (word_src A hs x (i+1)).symm⟩,
    word_src A hs x⟩

def decode (x : MarkerBoundary.Collar A) : Both A :=
  (MarkerBoundary.copy A x (-1) (by simp [MarkerBoundary.src]) (by simp [MarkerBoundary.dst]),
   fun k => pair
     (MarkerBoundary.copy A x (-(k:Int)-2)
      (by rw [MarkerBoundary.src,if_pos (by omega)]) (by rw [MarkerBoundary.dst,if_pos (by omega)]))
     (MarkerBoundary.copy A x (k:Int)
      (by rw [MarkerBoundary.src,if_neg (by omega)]) (by rw [MarkerBoundary.dst,if_neg (by omega)])))

theorem left (x : Both A) : decode A (encode A hs x) = x := by
  apply Prod.ext
  · apply Fin.ext
    simp [decode,MarkerBoundary.copy,encode,word]
  · funext k
    unfold decode
    change pair _ _ = x.2 k
    have h₁ : MarkerBoundary.copy A (encode A hs x) (-(k:Int)-2)
      (by rw [MarkerBoundary.src,if_pos (by omega)]) (by rw [MarkerBoundary.dst,if_pos (by omega)])
      = first hs (x.2 k) := by
      apply Fin.ext
      change (word A hs x (-(k:Int)-2)).copy.val = _
      rw [word,if_neg (by omega : ¬ 0≤ -(k:Int)-2),if_neg (by omega : (-(k:Int)-2) ≠ -1)]
      rw [show (-(-(k:Int)-2)-2).toNat=k by omega]
    have h₂ : MarkerBoundary.copy A (encode A hs x) (k:Int)
      (by rw [MarkerBoundary.src,if_neg (by omega)]) (by rw [MarkerBoundary.dst,if_neg (by omega)])
      = second hs (x.2 k) := by
      apply Fin.ext
      change (word A hs x (k:Int)).copy.val = _
      rw [word,if_pos (by omega : 0≤(k:Int)),Int.toNat_natCast]
    rw [h₁,h₂,pair_split]

private theorem arrows_eq {x y : Arrow A}
    (hs : x.src=y.src) (ht : x.dst=y.dst) (hc : x.copy.val=y.copy.val) : x=y := by
  cases x with
  | mk s t c =>
    cases y with
    | mk s' t' c' =>
      dsimp at hs ht hc
      subst s'; subst t'
      exact congrArg (Arrow.mk s t) (Fin.ext hc)

theorem right (x : MarkerBoundary.Collar A) : encode A hs (decode A x) = x := by
  apply Subtype.ext
  apply Point.ext
  funext i
  apply arrows_eq A
  · exact (word_src A hs _ i).trans (MarkerBoundary.src A x i).symm
  · exact (word_dst A hs _ i).trans (MarkerBoundary.dst A x i).symm
  · change (word A hs (decode A x) i).copy.val = (x.val.word i).copy.val
    by_cases hi : 0≤i
    · rw [word,if_pos hi]
      change (second hs (pair _ _)).val = _
      rw [second_pair]
      exact congrArg (fun j => (x.val.word j).copy.val) (by omega : (i.toNat:Int)=i)
    · rw [word,if_neg hi]
      by_cases hj : i = -1
      · rw [if_pos hj]; subst i; rfl
      · rw [if_neg hj]
        change (first hs (pair _ _)).val = _
        rw [first_pair]
        exact congrArg (fun j => (x.val.word j).copy.val) (by omega : -(((-i-2).toNat:Nat):Int)-2=i)

variable {A}
variable {B : Mat 2 2} (ht : 0<mult B 0 0)
variable (hr : mult B 1 1 * mult B 0 0 = mult A 1 1 * mult A 0 0)

def boundaryIso (F : BlockIso A B) (h : MarkerBoundary.Preserves F) :
    BoundaryIso (mult A 1 0) (mult B 1 0) (mult A 1 1 * mult A 0 0) where
  act x := MarkerBoundary.recast hr (decode B (MarkerBoundary.restrict F h (encode A hs x)))
  inv y := decode A (MarkerBoundary.restrict F.flip (MarkerBoundary.flip_preserves h)
    (encode B ht (MarkerBoundary.recast hr.symm y)))
  left x := by
    rw [MarkerBoundary.recast_cancel,right,MarkerBoundary.restrict_left,left]
  right y := by
    rw [right,MarkerBoundary.restrict_right,left,MarkerBoundary.recast_cancel]

/-- At sufficiently remote paired output coordinates both tails ignore
the single entrance. This gives divisibility by a power of the product
of the two loop multiplicities. -/
theorem forgets (F : BlockIso A B) (h : MarkerBoundary.Preserves F) :
    Forgets (boundaryIso hs ht hr F h) F.m := by
  intro i j x k hk
  let p := -(k:Int)-2
  have eq₁ : (F.act (encode A hs (i,x)).val).word p =
      (F.act (encode A hs (j,x)).val).word p := by
    apply F.forward
    intro t ht1 ht2
    have low : p+t < -1 := by dsimp [p]; omega
    change word A hs (i,x) (p+t) = word A hs (j,x) (p+t)
    rw [word,if_neg (by omega : ¬ 0≤p+t),if_neg (by omega : p+t ≠ -1),
      word,if_neg (by omega : ¬ 0≤p+t),if_neg (by omega : p+t ≠ -1)]
  have eq₂ : (F.act (encode A hs (i,x)).val).word (k:Int) =
      (F.act (encode A hs (j,x)).val).word (k:Int) := by
    apply F.forward
    intro t ht1 ht2
    have hi : 0≤(k:Int)+t := by omega
    change word A hs (i,x) ((k:Int)+t) = word A hs (j,x) ((k:Int)+t)
    rw [word,if_pos hi,word,if_pos hi]
  apply Fin.ext
  change _ * ((F.act (encode A hs (i,x)).val).word p).copy.val +
      ((F.act (encode A hs (i,x)).val).word (k:Int)).copy.val =
      _ * ((F.act (encode A hs (j,x)).val).word p).copy.val +
      ((F.act (encode A hs (j,x)).val).word (k:Int)).copy.val
  rw [eq₁,eq₂]

include hs ht hr in
theorem entrance_dvd (F : BlockIso A B) (h : MarkerBoundary.Preserves F)
    (pos : 0 < mult A 1 1) :
    mult A 1 0 ∣ mult B 1 0 * (mult A 1 1 * mult A 0 0)^F.m :=
  BoundaryMultiplicity.dvd _ (forgets hs ht hr F h) (fun _ => ⟨0,Nat.mul_pos pos hs⟩)

end
end SFTDimension.TwoTailBoundary
