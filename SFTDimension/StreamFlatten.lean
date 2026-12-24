import SFTDimension.StreamExactWords

/-!
# Using the output of the physical cuts as input to the precision lift

The previously marked and dummy positions become two ordinary
coordinates. This is just an isomorphism of the finite free modules.
It preserves the action on the quotient and the word obstruction.
-/
namespace SFTDimension.Stream.SeriesSlot
open Whitehead PresentationModel Precision LayerSymbol DirectCut Shear Recut Interpolate

variable {d n k l h p q : Nat} {U V : Auto (Board d)} {W : Space}

def number : Idx d → Fin (d+2)
  | .a => ⟨0,by omega⟩
  | .b => ⟨1,by omega⟩
  | .old i => ⟨i.val + 2,by omega⟩

def position (i : Fin (d+2)) : Idx d :=
  if _ : i.val = 0 then .a else if _ : i.val = 1 then .b else .old ⟨i.val-2,by omega⟩

theorem number_pos (i : Fin (d+2)) : number (position i) = i := by
  apply Fin.ext
  unfold position
  split
  · simp only [number]; omega
  split <;> simp only [number] <;> omega

theorem pos_number (i : Idx d) : position (number i) = i := by
  cases i with
  | a => rfl
  | b => rfl
  | old i =>
    unfold position
    rw [dif_neg (by simp [number]),dif_neg (by simp [number])]
    rfl

def pack (d : Nat) : Hom (Board d) (M (d+2)) where
  fn z := bundle fun i => proj (position i) z
  add x y := by
    apply PresentationModel.ext
    intro t; funext i
    exact code_add x y (position i) t
  time x := by
    apply PresentationModel.ext
    intro t; funext i
    have e := (proj (position i)).time x
    cases t with
    | zero => exact congrArg (fun z : T => z.atN 0 0) e
    | succ t => exact congrArg (fun z : T => z.atN (t+1) 0) e

def unpackAt (x : M (d+2)) : Board d :=
  (bundle (fun i => get (number (.old i)) x),get (number .a) x,get (number .b) x)

theorem codeUnpack (x : M (d+2)) (i : Idx d) (t : Nat) :
    code (unpackAt x) i t = x.atN t (number i) := by
  cases i <;> rfl

def unpack (d : Nat) : Hom (M (d+2)) (Board d) where
  fn := unpackAt
  add x y := by
    apply inj
    funext i n
    rw [code_add,codeUnpack,codeUnpack,codeUnpack]
    rfl
  time x := by
    apply inj
    funext i n
    rw [codeUnpack]
    change _ = (proj i ((Board d).t (unpackAt x))).atN n 0
    rw [Hom.time]
    cases n with
    | zero => rfl
    | succ n => exact (codeUnpack x i n).symm

theorem unpackPack (z : Board d) : unpack d (pack d z) = z := by
  apply inj; funext i n
  change code (unpackAt _) _ _ = _
  rw [codeUnpack]
  change code z (position (number i)) n = _
  rw [pos_number]

theorem packUnpack (x : M (d+2)) : pack d (unpack d x) = x := by
  apply PresentationModel.ext
  intro t; funext i
  change code (unpackAt x) (position i) t = _
  rw [codeUnpack,number_pos]

def packed (U : Auto (Board d)) : Auto (M (d+2)) where
  f := (pack d).comp (U.f.comp (unpack d))
  g := (pack d).comp (U.g.comp (unpack d))
  left z := by simp only [Hom.comp_fn,unpackPack,U.left,packUnpack]
  right z := by simp only [Hom.comp_fn,unpackPack,U.right,packUnpack]

theorem packedMul (U V : Auto (Board d)) : packed (U.comp V) = (packed U).comp (packed V) := by
  apply auto_ext
  intro z; simp only [packed,Auto.comp,Hom.comp_fn,unpackPack]

theorem packedNormal (a : Normal T h U) : Normal T h (packed U) := by
  induction a with
  | one =>
    rw [show packed (ident (Board d)) = ident _ from auto_ext packUnpack]
    exact .one
  | root u v zero eq =>
    exact .root ((pack d).comp u) (v.comp (unpack d))
      (by intro x; simp only [Hom.comp_fn,unpackPack,zero])
      (by intro x; simp only [packed,Hom.comp_fn,eq,Hom.add,packUnpack])
  | mul _ _ i j => rw [packedMul]; exact i.mul j

theorem packedDelay (a : Delayed h U.f) : Delayed h (packed U).f := by
  intro x
  have e := map_cong (pack d) (a (unpack d x))
  rw [packUnpack] at e
  exact e

def packedPres (P : Presentation (Board d) W) : Presentation (M (d+2)) W where
  F := (pack d).comp (P.F.comp (unpack d))
  π := P.π.comp (unpack d)
  inj := by
    intro x y he
    have e := congrArg (unpack d).fn he
    simp only [Hom.comp_fn,unpackPack] at e
    simpa only [packUnpack] using congrArg (pack d).fn (P.inj e)
  onto := by
    intro x; obtain ⟨z,e⟩ := P.onto x
    exact ⟨pack d z,by rw [Hom.comp_fn,unpackPack,e]⟩
  exactAt x := by
    rw [Hom.comp_fn,P.exactAt]
    constructor
    · rintro ⟨y,e⟩
      exact ⟨pack d y,by simp only [Hom.comp_fn,unpackPack,e,packUnpack]⟩
    · rintro ⟨z,e⟩
      refine ⟨unpack d z,?_⟩
      simpa only [Hom.comp_fn,unpackPack] using congrArg (unpack d).fn e
  normalized x := by
    have e := map_cong (pack d) (P.normalized (unpack d x))
    rw [packUnpack] at e
    exact e

theorem letterNormal (i j : Idx d) (hp : h ≤ p) : Normal T h (letter i j p) := by
  rw [letter]
  split
  · exact .one
  next ij =>
    apply Normal.root (ins i) ((T.power (p-h)).comp (proj j))
      (fun z => by rw [Hom.comp_fn,proj_zero ij,Hom.zero])
    intro z
    change z + ins i (T.power p (proj j z)) = z + ins i (T.power h (T.power (p-h) (proj j z)))
    rw [←DirectCut.power_add,Nat.add_sub_of_le hp]

theorem wordNormal {u : Word d} (e : Poly.DelaySort.Delayed h u) : Normal T h (run u) := by
  induction e with
  | one => exact .one
  | e i j p s hp =>
    cases s
    · exact letterNormal i j hp
    · exact (letterNormal i j hp).inv
  | mul _ _ i j => exact .mul i j

theorem wordZero (u : Word d) : Normal T 0 (run u) := by
  apply wordNormal
  induction u with
  | one => exact .one
  | e i j p s => exact .e i j p s (Nat.zero_le _)
  | mul _ _ i j => exact .mul i j

theorem packedBack (e : EqualAt n U V) : Elementary T (packed U).g := by
  obtain ⟨u,_,rfl,_,_⟩ := e
  exact (packedNormal (wordZero u)).inv.elementary

theorem packedSame (hh : 1 ≤ h) (e : EqualAt (h-1) U V) :
    Same h (padded T (packed U)) (padded T (packed V)) := by
  have residual := packedNormal e.apart
  rw [packedMul,show h-1+1 = h by omega] at residual
  have sv : Same h (padded T (packed V)) (padded T (packed V)) := by
    obtain ⟨_,v,_,rfl,_⟩ := e
    exact ((packedNormal (wordZero v)).samePadded.endpoints h).1
  have p := residual.samePadded.mul sv
  have last : ((packed U).comp (packed V.inv)).comp (packed V) = packed U :=
    auto_ext (fun x => congrArg (packed U).f.fn ((packed V).left x))
  rw [show (padded T ((packed U).comp (packed V.inv))).comp (padded T (packed V)) =
      padded T (((packed U).comp (packed V.inv)).comp (packed V)) from rfl,last] at p
  exact p

theorem packedLink {P Q : Presentation (Board d) W}
    (old : ∀ x, U.f (P.F x) = Q.F (V.f x)) :
    ∀ x, (packed U).f ((packedPres P).F x) = (packedPres Q).F ((packed V).f x) := by
  intro x
  simp only [packed,packedPres,Hom.comp_fn,unpackPack,old]

theorem packedAct {P Q : Presentation (Board d) W}
    (act : ∀ x, Q.π (U.f x) = P.π x) :
    ∀ x, (packedPres Q).π ((packed U).f x) = (packedPres P).π x := by
  intro x
  simp only [packed,packedPres,Hom.comp_fn,unpackPack,act]

theorem packedJet {P Q : Presentation (Board d) W}
    (jet : ∀ x, Cong h (U.f (P.F x)) (Q.F (V.f x))) :
    ∀ x, Cong h ((packed U).f ((packedPres P).F x)) ((packedPres Q).F ((packed V).f x)) := by
  intro x
  simp only [packed,packedPres,Hom.comp_fn,unpackPack]
  exact map_cong (pack d) (jet _)

end SFTDimension.Stream.SeriesSlot
