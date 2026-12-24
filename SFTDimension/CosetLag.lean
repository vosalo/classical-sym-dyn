import SFTDimension.LagModulus

/-!
Each finite image row can be lifted to a genuine shift equivalence at
an explicit total lag. We use both orientations of a generator.
-/
namespace SFTDimension.CosetLag
open Signed Signed.Effective OrbitCount FiniteImage JointSigned FilteredDecision
open Topology ArithMixReduce

variable {d e : Nat} {X : Mat d d} {Y : Mat e e}

def lag (t : Data X Y) : Nat := t.k + t.l

def back (s : Data X X) : Data X X :=
  ⟨s.Q,s.P,s.l,s.k,by rw [Nat.add_comm]; exact s.h.flip⟩

theorem back_act (s : Data X X) : (back s).iso.act = s.iso.flip.act := rfl
theorem back_lag (s : Data X X) : lag (back s) = lag s := Nat.add_comm _ _

theorem comp_lag (s : Data X X) (t : Data X Y) : lag (comp s t) = lag s + lag t := by
  change s.k+t.k+(s.l+t.l) = s.k+s.l+(t.k+t.l)
  omega

def price : List (Data X X) → Nat
  | [] => 0
  | s :: l => max (lag s) (price l)

theorem price_le (s : Data X X) {gs : List (Data X X)} (h : s ∈ gs) :
    lag s ≤ price gs := by
  induction gs with
  | nil => contradiction
  | cons g gs ih =>
    rw [price]
    rcases List.mem_cons.mp h with rfl|u
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih u) (Nat.le_max_right _ _)

def read (gs : List (Data X X)) (a : Coset.Letter) : Data X X :=
  let z := gs[a.1]?.getD (ident X)
  if a.2 then back z else z

def replay (t : Data X Y) (gs : List (Data X X)) : List Coset.Letter → Data X Y
  | [] => t
  | a :: w => comp (read gs a) (replay t gs w)

variable (t : Data X Y) (gs : List (Data X X))

theorem letter (a : Coset.Letter) (h : a ∈ (t.coset gs).alphabet) :
    lag (read gs a) ≤ price gs ∧ ∀ i, Data.Gap X i →
      signed i a.2 (Decision.Table.digit ((t.coset gs).vector a) i) % i =
      chi (read gs a).iso i := by
  have ha := ((t.coset gs).mem_alphabet a).mp h
  simp only [Data.coset,List.length_map] at ha
  have vr : (t.coset gs).vector a = gs[a.1].row := by
    simp [Coset.vector,Data.coset,ha]
  simp only [vr,read,List.getElem?_eq_getElem ha,Option.getD_some]
  constructor
  · split
    · rw [back_lag]; exact price_le _ (List.getElem_mem _)
    · exact price_le _ (List.getElem_mem _)
  intro i g
  have sm := chi_bound gs[a.1].iso (n:=i) (by have := g.1; omega)
  rw [Data.read _ g.1 g.2.1,signed]
  split
  · rw [Nat.mod_eq_of_lt sm,chi_ext _ _ (back_act _) (by omega),Data.inverse _ _ g.1]
  · exact Nat.mod_eq_of_lt sm

theorem replay_spec (w : List Coset.Letter) (hw : w ⊆ (t.coset gs).alphabet) :
    lag (replay t gs w) ≤ lag t + w.length * price gs ∧
    Agrees (counts X) (count X) (t.coset gs) w (chi (replay t gs w).iso) := by
  induction w with
  | nil =>
    refine ⟨by simp [replay],fun i hi lo _ => ?_⟩
    change Decision.Table.digit t.row i % i = chi t.iso i
    rw [t.read hi lo,Nat.mod_eq_of_lt (chi_bound _ (by omega))]
  | cons a w ih =>
    obtain ⟨l,hu⟩ := ih (fun _ hm => hw (List.mem_cons_of_mem _ hm))
    obtain ⟨p,hv⟩ := letter t gs a (hw (List.mem_cons_self ..))
    rw [replay]
    constructor
    · rw [comp_lag,List.length_cons,Nat.succ_mul]
      omega
    intro i hi lo z
    rw [chi_ext _ _ (comp_act _ _) (by omega),Coset.total,chi_comp _ _ (by omega),
        Nat.add_mod,hu i hi lo z,hv i ⟨hi,lo,z⟩,Nat.add_comm]

def cost : Nat := lag t + (volume (moduli (counts X)) - 1) * price gs

def representatives : List (Data X Y) :=
  ((t.coset gs).lifts (moduli (counts X))).map fun p => replay t gs p.2

theorem price_bound {s : Data X Y} (h : s ∈ representatives t gs) :
    lag s ≤ cost t gs := by
  obtain ⟨⟨q,w⟩,mem,rfl⟩ := List.mem_map.mp h
  obtain ⟨hw,_,hl⟩ := ((t.coset gs).system (moduli (counts X))).witness mem
  exact Nat.le_trans (replay_spec t gs w hw).1
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ hl) _)

/-- It suffices to cover all simultaneous missing-period characters. -/
def Covers : Prop := ∀ U : Iso X Y, ∃ w, w ⊆ (t.coset gs).alphabet ∧
  Agrees (counts X) (count X) (t.coset gs) w (chi U)

theorem of_image (h : Image X Y [t.coset gs]) : Covers t gs := by
  intro U
  obtain ⟨C,hC,w,hw,e⟩ := (image_iff_arithmetic.mp h).all U
  obtain rfl := List.mem_singleton.mp hC
  exact ⟨w,hw,e⟩

theorem representative (h : Covers t gs) (U : Iso X Y) :
    ∃ s ∈ representatives t gs, DenseImage.Agree U s.iso := by
  obtain ⟨w,hw,ag⟩ := h U
  let C := t.coset gs
  let ms := moduli (counts X)
  let r := (C.system ms).eval w
  have hr : r ∈ keys (C.lifts ms) := (C.exact_lifts ms r).mpr ⟨w,hw,rfl⟩
  obtain ⟨v,hv⟩ := mem_keys.mp hr
  obtain ⟨j,e,_⟩ := (C.system ms).witness hv
  have pre : (FiniteImage.table (counts X) [C]).Prefix (count X) := stored _
  have g : Agrees (counts X) (count X) C v (chi U) :=
    (matches_iff pre C v _).mp (by rw [e]; exact (matches_iff pre C w _).mpr ag)
  refine ⟨replay t gs v,List.mem_map.mpr ⟨(r,v),hv,rfl⟩,?_⟩
  intro i hi
  exact (g i hi.1 hi.2.1 hi.2.2).symm.trans
    ((replay_spec t gs v j).2 i hi.1 hi.2.1 hi.2.2)

def pass (s : Data X Y) : Bool := screen X Y s.P s.Q s.k s.l == some true

theorem pass_iff (x : Primitive X) (y : Primitive Y) (s : Data X Y) :
    pass s = true ↔ Compatible s.iso := by
  rw [pass,beq_iff_eq,accepts x y]
  have p := periodicMatch_iff (count X) (chi s.iso) (fun _ h => chi_bound s.iso (by omega))
  exact ⟨fun ⟨_,m⟩ => p.mp m,fun m => ⟨s.h,p.mpr m⟩⟩

def select : Option (Data X Y) := (representatives t gs).find? pass

theorem select_sound {s : Data X Y} (ok : select t gs = some s)
    (x : Primitive X) (y : Primitive Y) : lag s ≤ cost t gs ∧ Compatible s.iso :=
  ⟨price_bound t gs (List.mem_of_find?_eq_some ok),
    (pass_iff x y s).mp (List.find?_some ok)⟩

theorem select_iff (x : Primitive X) (y : Primitive Y) (h : Covers t gs) :
    (select t gs).isSome = true ↔ ∃ U : Iso X Y, Compatible U := by
  constructor
  · intro yes
    obtain ⟨s,hs⟩ := Option.isSome_iff_exists.mp yes
    exact ⟨s.iso,(select_sound t gs hs x y).2⟩
  rintro ⟨U,u⟩
  obtain ⟨z,act⟩ := Data.covers U
  have v : Compatible z.iso := by
    obtain ⟨p,hp,f⟩ := u
    exact ⟨p,hp,fun i hi hz => (chi_ext _ _ act (by omega)).trans (f i hi hz)⟩
  obtain ⟨s,mem,a⟩ := representative t gs h z.iso
  rw [select,List.find?_isSome]
  exact ⟨s,mem,(pass_iff x y s).mpr (same_compatible x y z s a v)⟩

theorem explicit_iff (x : Primitive X) (y : Primitive Y) (h : Covers t gs) :
    bounded X Y (cost t gs) = true ↔ ∃ U : Iso X Y, Compatible U := by
  refine ⟨fun b => (LagModulus.eventual x y).mp ⟨_,b⟩,fun a => ?_⟩
  obtain ⟨s,hs⟩ := Option.isSome_iff_exists.mp ((select_iff t gs x y h).mpr a)
  have hp : pass s = true := List.find?_some hs
  exact (bounded_iff x y _).mpr ⟨s.P,s.Q,s.k,s.l,(select_sound t gs hs x y).1,
    beq_iff_eq.mp hp⟩

/-- Only one-sided coverage is needed. A packet has no obligations about
realization or elementary paths. -/
def Coverage : Packet X Y → Prop
  | none => ¬ Nonempty (Iso X Y)
  | some (s,l) => Covers s l

theorem coverage {r : Packet X Y} (v : Verified X Y r) : Coverage r := by
  cases v with
  | empty no => exact no
  | seed F s hs p t gs enc =>
    exact of_image t gs (DenseImage.image p t gs _ enc (FilteredOrbit.dense F s hs))

def budget : Packet X Y → Nat
  | none => 0
  | some (s,l) => cost s l

theorem packet_iff {r : Packet X Y} (x : Primitive X) (y : Primitive Y) (v : Coverage r) :
    bounded X Y (budget r) = true ↔ ∃ U : Iso X Y, Compatible U := by
  cases r with
  | none =>
    exact ⟨fun b => (LagModulus.eventual x y).mp ⟨_,b⟩,
      fun ⟨U,_⟩ => (show ¬ Nonempty (Iso X Y) from v) ⟨U⟩ |>.elim⟩
  | some p => exact explicit_iff p.1 p.2 x y v

structure Source where
  make : ∀ {i j : Nat} (A : Mat i i) (B : Mat j j), Primitive A → Primitive B → Packet A B
  exactRows : ∀ {i j : Nat} (A : Mat i i) (B : Mat j j) (x : Primitive A) (y : Primitive B),
    Coverage (make A B x y)

def fromArithmetic (r : ConjugacyFront.Arithmetic) : Source where
  make := r.make
  exactRows A B x y := coverage (r.valid A B x y)

def Source.atPair (R : Source) (A : Mat d d) (B : Mat e e) : Nat :=
  if x : isPrimitive A = true then
    if y : isPrimitive B = true then
      budget (R.make A B (isPrimitive_iff.mp x) (isPrimitive_iff.mp y))
    else 0
  else 0

theorem Source.atPair_iff (R : Source) (x : Primitive X) (y : Primitive Y) :
    bounded X Y (R.atPair X Y) = true ↔ ∃ U : Iso X Y, Compatible U := by
  rw [atPair,dif_pos (isPrimitive_iff.mpr x),dif_pos (isPrimitive_iff.mpr y)]
  exact packet_iff x y (R.exactRows X Y x y)

open ArithMixMod ArithMixDescent
def Source.box (R : Source) (i j c : Nat) : Nat :=
  (0 :: (candidates (c+1) i i).flatMap fun A =>
    (candidates (c+1) j j).map (R.atPair A)).max (by simp)

theorem Source.box_le (R : Source) {c : Nat} (a : cap X ≤ c) (b : cap Y ≤ c) :
    R.atPair X Y ≤ R.box d e c := by
  have h : R.atPair X Y ∈ 0 :: (candidates (c+1) d d).flatMap fun A =>
      (candidates (c+1) e e).map (R.atPair A) :=
    List.mem_cons_of_mem 0 (List.mem_flatMap.mpr
      ⟨X,mem_box fun i j => Nat.le_trans (le_cap X i j) a,
        List.mem_map.mpr ⟨Y,mem_box fun i j => Nat.le_trans (le_cap Y i j) b,rfl⟩⟩)
  exact List.le_max_of_mem h

def Source.limit (R : Source) : LagModulus.Limit where
  lag := R.box
  valid A B x y a b c := by
    obtain ⟨U,p⟩ := strong_iff_path.mp (AllSFT.conjugate_iff.mp c)
    exact LagModulus.mono x y ((R.atPair_iff x y).mpr ⟨U,path_compatible (U:=U) p⟩)
      (R.box_le a b)

end SFTDimension.CosetLag

